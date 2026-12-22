import Target
import Mathlib.Tactic

namespace Reflexivity

noncomputable def raySlope (h p : Pt66) : ℝ :=
  (p.2 - h.2) / (h.1 - p.1)

/-- The middle point's ray rank is compared to its chord using positive weights. -/
theorem turn_eq_weighted_ray_differences {a b c h : Pt66}
    (ab : a.1 < b.1) (bc : b.1 < c.1) (ch : c.1 < h.1) :
    turn66 a b c =
      (b.1 - a.1) * (h.1 - c.1) * (raySlope h c - raySlope h b) +
      (c.1 - b.1) * (h.1 - a.1) * (raySlope h a - raySlope h b) := by
  have ah := (ab.trans (bc.trans ch)).ne'
  have bh := (bc.trans ch).ne'
  have ch' := ch.ne'
  unfold turn66 raySlope
  field_simp
  ring

/-- A middle point below the chord cannot have the greatest ray slope, and
one above the chord cannot have the least ray slope. -/
theorem middle_ray_rank {a b c h : Pt66}
    (ab : a.1 < b.1) (bc : b.1 < c.1) (ch : c.1 < h.1) :
    (0 < turn66 a b c → raySlope h b < max (raySlope h a) (raySlope h c)) ∧
    (turn66 a b c < 0 → min (raySlope h a) (raySlope h c) < raySlope h b) := by
  rw [turn_eq_weighted_ray_differences ab bc ch]
  have left := mul_pos (sub_pos.mpr ab) (sub_pos.mpr ch)
  have right := mul_pos (sub_pos.mpr bc) (sub_pos.mpr (ab.trans (bc.trans ch)))
  constructor
  · intro turn
    by_contra! order
    have ca := sub_nonpos.mpr ((le_max_right _ _).trans order)
    have aa := sub_nonpos.mpr ((le_max_left _ _).trans order)
    exact (not_le_of_gt turn) (add_nonpos (mul_nonpos_of_nonneg_of_nonpos left.le ca)
      (mul_nonpos_of_nonneg_of_nonpos right.le aa))
  · intro turn
    by_contra! order
    have ca := sub_nonneg.mpr (order.trans (min_le_right _ _))
    have aa := sub_nonneg.mpr (order.trans (min_le_left _ _))
    exact (not_lt_of_ge (add_nonneg (mul_nonneg left.le ca) (mul_nonneg right.le aa))) turn

noncomputable def secant (a b : Pt66) : ℝ :=
  (b.2 - a.2) / (b.1 - a.1)

noncomputable def dividedTurn (a b c : Pt66) : ℝ :=
  (secant b c - secant a b) / (c.1 - a.1)

theorem turn_eq_positive_factor_mul_dividedTurn {a b c : Pt66}
    (ab : a.1 < b.1) (bc : b.1 < c.1) :
    turn66 a b c = (b.1 - a.1) * (c.1 - b.1) * (c.1 - a.1) * dividedTurn a b c := by
  have hab := ab.ne'
  have hbc := bc.ne'
  have hac := (ab.trans bc).ne'
  unfold turn66 dividedTurn secant
  field_simp
  ring

theorem dividedTurn_signs {a b c : Pt66} (ab : a.1 < b.1) (bc : b.1 < c.1) :
    (0 < turn66 a b c ↔ 0 < dividedTurn a b c) ∧
    (turn66 a b c < 0 ↔ dividedTurn a b c < 0) := by
  have factor := mul_pos (mul_pos (sub_pos.mpr ab) (sub_pos.mpr bc))
    (sub_pos.mpr (ab.trans bc))
  rw [turn_eq_positive_factor_mul_dividedTurn ab bc]
  refine ⟨mul_pos_iff_of_pos_left factor, ⟨?_, mul_neg_of_pos_of_neg factor⟩⟩
  intro product
  exact lt_of_not_ge fun nonnegative => (not_lt_of_ge (mul_nonneg factor.le nonnegative)) product

/-- For four increasing abscissas, the middle two divided turns interpolate the
first and last. The weights are determined by the successive gaps. -/
theorem four_divided_turns_interpolate {a b c d : Pt66}
    (ab : a.1 < b.1) (bc : b.1 < c.1) (cd : c.1 < d.1) :
    (d.1 - a.1) * dividedTurn a b d =
      (c.1 - a.1) * dividedTurn a b c + (d.1 - c.1) * dividedTurn b c d ∧
    (d.1 - a.1) * dividedTurn a c d =
      (b.1 - a.1) * dividedTurn a b c + (d.1 - b.1) * dividedTurn b c d := by
  have hab := ab.ne'
  have hbc := bc.ne'
  have hcd := cd.ne'
  have hac := (ab.trans bc).ne'
  have hbd := (bc.trans cd).ne'
  have had := (ab.trans (bc.trans cd)).ne'
  unfold dividedTurn secant
  constructor <;> field_simp <;> ring

/-- The oriented triples in lexicographic order have at most one sign switch. -/
theorem four_divided_turns_monotone {a b c d : Pt66}
    (ab : a.1 < b.1) (bc : b.1 < c.1) (cd : c.1 < d.1) :
    (dividedTurn a b c ≤ dividedTurn a b d ∧
     dividedTurn a b d ≤ dividedTurn a c d ∧
     dividedTurn a c d ≤ dividedTurn b c d) ∨
    (dividedTurn b c d ≤ dividedTurn a c d ∧
     dividedTurn a c d ≤ dividedTurn a b d ∧
     dividedTurn a b d ≤ dividedTurn a b c) := by
  obtain ⟨first, second⟩ := four_divided_turns_interpolate ab bc cd
  have width := sub_pos.mpr (ab.trans (bc.trans cd))
  have step₁ : (d.1 - a.1) * (dividedTurn a b d - dividedTurn a b c) =
      (d.1 - c.1) * (dividedTurn b c d - dividedTurn a b c) := by
    linear_combination first
  have step₂ : (d.1 - a.1) * (dividedTurn a c d - dividedTurn a b d) =
      (c.1 - b.1) * (dividedTurn b c d - dividedTurn a b c) := by
    linear_combination second - first
  have step₃ : (d.1 - a.1) * (dividedTurn b c d - dividedTurn a c d) =
      (b.1 - a.1) * (dividedTurn b c d - dividedTurn a b c) := by
    linear_combination -second
  rcases le_total (dividedTurn a b c) (dividedTurn b c d) with forward | backward
  · have delta := sub_nonneg.mpr forward
    have advance {x y z : ℝ} (gap : 0 ≤ z)
        (step : (d.1 - a.1) * (y - x) =
          z * (dividedTurn b c d - dividedTurn a b c)) : x ≤ y := by
      apply sub_nonneg.mp
      exact nonneg_of_mul_nonneg_right (step.symm ▸ mul_nonneg gap delta) width
    exact Or.inl ⟨advance (sub_nonneg.mpr cd.le) step₁,
      advance (sub_nonneg.mpr bc.le) step₂, advance (sub_nonneg.mpr ab.le) step₃⟩
  · have delta := sub_nonpos.mpr backward
    have retreat {x y z : ℝ} (gap : 0 ≤ z)
        (step : (d.1 - a.1) * (y - x) =
          z * (dividedTurn b c d - dividedTurn a b c)) : y ≤ x := by
      apply sub_nonpos.mp
      exact nonpos_of_mul_nonpos_right (step.symm ▸ mul_nonpos_of_nonneg_of_nonpos gap delta) width
    exact Or.inr ⟨retreat (sub_nonneg.mpr ab.le) step₃,
      retreat (sub_nonneg.mpr bc.le) step₂, retreat (sub_nonneg.mpr cd.le) step₁⟩

example : turn66 (0, 0) (1, -1) (2, 1) = 3 ∧
    raySlope (4, -2) (1, -1) < max (raySlope (4, -2) (0, 0)) (raySlope (4, -2) (2, 1)) ∧
    turn66 (0, 0) (1, 2) (2, 1) = -3 ∧
    min (raySlope (4, -2) (0, 0)) (raySlope (4, -2) (2, 1)) < raySlope (4, -2) (1, 2) := by
  norm_num [turn66, raySlope]

example : dividedTurn (0, 0) (1, 0) (2, -1) = -1/2 ∧
    dividedTurn (0, 0) (1, 0) (3, 1) = 1/6 ∧
    dividedTurn (0, 0) (2, -1) (3, 1) = 5/6 ∧
    dividedTurn (1, 0) (2, -1) (3, 1) = 3/2 := by
  norm_num [dividedTurn, secant]

end Reflexivity

#print axioms Reflexivity.middle_ray_rank
#print axioms Reflexivity.dividedTurn_signs
#print axioms Reflexivity.four_divided_turns_monotone
