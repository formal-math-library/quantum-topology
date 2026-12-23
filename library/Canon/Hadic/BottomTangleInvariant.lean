/-
The universal invariant of a bottom tangle for a ribbon Hopf algebra, ordinary or topological.
-/
import Canon.Hadic.UniversalInvariant

/-!
# The universal invariant of a bottom tangle

A ribbon Hopf algebra `A` with antipode `S`, universal R-matrix `R` and balancing element `κ`
attaches to every bottom tangle `T` with `n` components an element `J_T` of the completed tensor
power `A^{⊗̂ n}`.  It is read off a diagram of `T`: the two factors of `R`, or of its inverse, are
put on the two strands at each crossing and `κ` or its inverse at some minima and maxima, and the
elements on each component are multiplied.

The algebra is taken over a power series ring `k⟦X⟧`, with `h = X`, and the tensor powers are
completed `h`-adically.  An ordinary Hopf algebra over `k` is a `k⟦X⟧`-algebra on which `h` acts
as zero; its completed tensor powers are its tensor powers, and all sums are finite.

## Main definition

* `Hadic.bottomTangleInvariant k S R κ w n`: the universal invariant of the bottom tangle with
  `n` components drawn by the sliced word `w`.

The rule that decorates the diagram is written out in the definition; a word that is no diagram
of a bottom tangle with `n` components has the value `0`.  On diagrams of bottom
tangles the same lists of beads are met when each component is followed against its direction
from its left end point, as `Diagram.Sliced.bottomBeads` does.
-/

open PowerSeries Diagram Diagram.Sliced

namespace Hadic

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- The universal invariant `J_T` of the bottom tangle `T` with `n` components drawn by the sliced
word `w`, for a ribbon Hopf algebra `A` with antipode `S`, universal R-matrix `R = ∑ α ⊗ β` and
balancing element `κ`, the group-like element with `S² x = κ x κ⁻¹`: an element of the completed
tensor power `A^{⊗̂ n}`.  The `i`-th component is followed along its direction, upwards from its
right end point, and gets a label wherever it runs through a crossing, a maximum or a minimum.
At a crossing the two factors of a term of `R`, or of `R⁻¹` at a negative crossing, are put on
the two strands, the first factor on the strand that passes under and the second on the strand
that passes over, with `S` applied on a strand that is directed upwards; `κ` is put at a minimum
and `κ⁻¹` at a maximum through which the strand is directed from left to right, and `1` at the
other minima and maxima and on vertical lines.  Then `J_T = ∑ J(T₁) ⊗ ⋯ ⊗ J(Tₙ)`, where `J(Tᵢ)`
is the product of the labels of the `i`-th component, written from right to left in the order
in which they are met, and the sum runs over the terms of `R` and `R⁻¹` at all crossings.

The value depends on the Hopf algebra only through `S`, `R` and `κ`, and on the bottom tangle only
through its diagram `w`; it is `0` when `w` does not draw a bottom tangle with `n` components.

See more: habiro-unified-wrt p.15
See more: habiro-unified-wrt p.16
See more: habiro-le-unified-simple-lie p.19
Convention: α on the strand passing under, β on the one over; κ at a minimum, κ⁻¹ at a maximum run from left to right. A generalisation: any `S`, `R`, `κ`, inverses `Ring.inverse`; the source's case is a ribbon Hopf algebra's. `0` unless `w` draws an `n`-component bottom tangle. Ordinary: `X` acts as zero. -/
noncomputable def bottomTangleInvariant (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A) (κ : A)
    (w : List (List Elementary)) (n : ℕ) : completedPower k A n :=
  if IsBottomTangle w n then
    beadProduct k S R κ n <| (List.range n).map fun i =>
      ((orbit w (w.length - 1, false, 2 * i + 1)).flatMap fun g =>
        match pieceAt w g with
        | some (p, .crossPos, l) =>
          [Sum.inl ((g.1, p), Elementary.crossPos.over (g.2.1, l), false, !g.2.1)]
        | some (p, .crossNeg, l) =>
          [Sum.inl ((g.1, p), Elementary.crossNeg.over (g.2.1, l), true, !g.2.1)]
        | some (_, .max, 0) => [Sum.inr true]
        | some (_, .min, 0) => [Sum.inr false]
        | _ => []).reverse
  else 0

end Hadic
