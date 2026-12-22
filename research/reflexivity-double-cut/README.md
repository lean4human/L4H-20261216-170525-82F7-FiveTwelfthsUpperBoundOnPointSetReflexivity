# Projective coordinates for the two cuts in the reflexivity reduction

For a hull edge with endpoints `(0,0)` and `(1,0)`, the coordinate map takes an upper-half-plane point `(x,y)` to `(-x/y,(1-x)/y)`. Lean proves that it preserves turn signs, that each projected coordinate is distinct when the corresponding hull endpoint and pair have nonzero turn, and that reflection across the perpendicular bisector of the hull edge exchanges and negates the two coordinates. [Lean proofs](DoubleCutCoordinates.lean)

The cut functional is linear in the projected coordinates. When the two cuts share an eliminated point, Lean verifies the strict inequalities that place it to the right and below the other points under the stated ordering hypotheses. The checked example uses three points from the reported radial-chain counterexample. The hard eleven-point types and their thirteen-point extensions still require certificates for the global reflexivity bound. [Two-cut argument and radial example](https://github.com/lean4human/L4H-20261216-170525-82F7-FiveTwelfthsUpperBoundOnPointSetReflexivity/issues/2#issuecomment-7897935795) · [Conditional reduction](https://github.com/lean4human/L4H-20261216-170525-82F7-FiveTwelfthsUpperBoundOnPointSetReflexivity/issues/2#issuecomment-7797886711)

For three points ordered left to right of the eliminated point, the turn determinant is a positively weighted sum of their slope differences from that point. A middle point below the chord cannot have the greatest slope, and one above the chord cannot have the least. For four increasing abscissas, the two middle second divided differences interpolate the first and last. The four divided differences are monotone in lexicographic triple order, and multiplying by their positive Vandermonde factors preserves their signs. Under general position the four turn signs can therefore switch at most once. The Lean examples cover both signs of the chord test and a four-point sequence with divided differences $-1/2, 1/6, 5/6, 3/2$. [Lean proofs](SharedCutRanks.lean) · [AlyciaBHZ’s rank-filter argument](https://github.com/lean4human/L4H-20261216-170525-82F7-FiveTwelfthsUpperBoundOnPointSetReflexivity/issues/2#issuecomment-7935401196)

AlyciaBHZ supplied the coordinate and double-cut argument. It develops the partition proof of ElonSG and the work of Ackerman, Aichholzer and Keszegh. The original Lean code and explanation are available under CC BY 4.0. [Ackerman, Aichholzer and Keszegh, Section 4](https://publications.ist.tugraz.at/files/publications/geometry/aak-iubrp-08.pdf#page=5)

From the topic root with the pinned Lean and Mathlib environment available, run the following.

```sh
cd lean/environment
lake env sh -eu -c '
  research=../../research/reflexivity-double-cut
  export LEAN_PATH="$research:$LEAN_PATH"
  lean --trust=0 --root=../targets/proposition \
    -o "$research/Target.olean" ../targets/proposition/Target.lean
  lean --trust=0 -DwarningAsError=true --root="$research" "$research/DoubleCutCoordinates.lean"
  lean --trust=0 -DwarningAsError=true --root="$research" "$research/SharedCutRanks.lean"
'
```
