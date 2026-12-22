import Target
import Mathlib.Tactic

namespace Reflexivity

noncomputable def project (p : Pt66) : Pt66 :=
  (-p.1 / p.2, (1 - p.1) / p.2)

theorem project_preserves_turn_scaled {p q r : Pt66}
    (pNonzero : p.2 ≠ 0) (qNonzero : q.2 ≠ 0) (rNonzero : r.2 ≠ 0) :
    turn66 (project p) (project q) (project r) * (p.2 * q.2 * r.2) = turn66 p q r := by
  simp only [project, turn66]
  field_simp
  ring

theorem project_preserves_turn_sign {p q r : Pt66}
    (pPositive : 0 < p.2) (qPositive : 0 < q.2) (rPositive : 0 < r.2) :
    0 < turn66 (project p) (project q) (project r) ↔ 0 < turn66 p q r := by
  rw [← project_preserves_turn_scaled pPositive.ne' qPositive.ne' rPositive.ne']
  exact (mul_pos_iff_of_pos_right (mul_pos (mul_pos pPositive qPositive) rPositive)).symm

noncomputable def functional (c : ℝ) (p : Pt66) : ℝ :=
  p.1 + c * p.2

theorem cut_equation {t x : Pt66} {c : ℝ} (tNonzero : t.2 ≠ 0) (xNonzero : x.2 ≠ 0) :
    turn66 (0,0) t x - c * turn66 t (1,0) x =
      t.2 * x.2 * (functional c (project x) - functional c (project t)) := by
  simp only [turn66, functional, project]
  field_simp
  ring

theorem reflection_equation (p : Pt66) :
    project (1-p.1, p.2) = (-(project p).2, -(project p).1) := by
  simp only [project, neg_div, neg_neg]
  congr 1
  ring_nf

theorem first_coordinate_distinct {p q : Pt66}
    (pNonzero : p.2 ≠ 0) (qNonzero : q.2 ≠ 0) (turn : turn66 (0,0) p q ≠ 0) :
    (project p).1 ≠ (project q).1 := by
  have equation := cut_equation (c := 0) pNonzero qNonzero
  change turn66 (0,0) p q - 0 * turn66 p (1,0) q =
      p.2 * q.2 * ((project q).1 + 0 * (project q).2 -
        ((project p).1 + 0 * (project p).2)) at equation
  intro same
  simp [same] at equation
  exact turn equation

theorem second_coordinate_distinct {p q : Pt66}
    (pNonzero : p.2 ≠ 0) (qNonzero : q.2 ≠ 0) (turn : turn66 (1,0) p q ≠ 0) :
    (project p).2 ≠ (project q).2 := by
  have equation : turn66 (1,0) p q = p.2*q.2*((project q).2 - (project p).2) := by
    simp only [project, turn66]
    field_simp
    ring
  intro same
  simp [same] at equation
  exact turn equation

theorem shared_cut_strict_coordinates {c d ah bh ax bx : ℝ}
    (dPositive : 0 < d) (parameters : d < c)
    (atLower : ah+c*bh < ax+c*bx) (atUpper : ax+d*bx < ah+d*bh) :
    bh < bx ∧ ax < ah := by
  have strictB : bh < bx := by
    by_contra! opposite
    have product := mul_nonneg (sub_nonneg.mpr parameters.le) (sub_nonneg.mpr opposite)
    linarith
  have product := mul_pos dPositive (sub_pos.mpr strictB)
  constructor
  · exact strictB
  · linarith

theorem shared_cut_parameter_order {c d ah bh pivotA bt : ℝ}
    (below : bh < bt)
    (atLower : ah+c*bh < pivotA+c*bt) (atUpper : pivotA+d*bt < ah+d*bh) :
    d < c := by
  by_contra! opposite
  have product := mul_nonneg (sub_nonneg.mpr opposite) (sub_nonneg.mpr below.le)
  linarith

example : 0 < turn66 (project (35,323)) (project (117,435)) (project (-384,228)) := by
  apply (project_preserves_turn_sign (p := (35,323)) (q := (117,435)) (r := (-384,228))
    (by norm_num) (by norm_num) (by norm_num)).2
  norm_num [turn66]

end Reflexivity

#print axioms Reflexivity.project_preserves_turn_sign
#print axioms Reflexivity.cut_equation
#print axioms Reflexivity.shared_cut_strict_coordinates
