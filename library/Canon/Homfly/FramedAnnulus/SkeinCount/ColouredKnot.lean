/-
Invariants of framed knots coloured by partitions, in the framed Homfly skein over any ring.
-/
import Canon.Homfly.IdempotentClosure
import Canon.Homfly.Satellite

/-!
# Coloured invariants of framed knots

A framed knot coloured by a partition is the knot decorated with a closed idempotent. Its value in
the skein of space is the invariant; here the skein may have any coefficients, such as series.

* `SkeinCount.IsColouredInvariant v s K μ h`: the element `h` of the coefficient ring
  is the invariant `H_μ(K)`.
-/

noncomputable section

namespace SkeinCount

open Homfly

variable {R : Type*} [CommRing R]

/-- The element `h` of the coefficient ring is the **coloured HOMFLY-PT invariant `H_μ(K)`** of the
framed knot `K`: decorated with the closed idempotent `W_μ` along a tube that follows the framing,
`K` is `h` times the empty link in the framed skein of space, where `L₊ - L₋ = (s - s⁻¹) L₀` and a
positive curl is the factor `v⁻¹`.

See more: ekholm-shende-colored-homflypt-counts p.4
See more: aiston-morton-idempotents-hecke p.25
Convention: over any commutative ring, stated as a relation; unnormalised, so the empty link has the value one; knots of the three-sphere lie in `ℝ³`, and `v⁻¹`, `s` are the source's `a`, `q ^ (1/2)`, so `s - s⁻¹` is meant to be invertible. -/
def IsColouredInvariant (v s : Rˣ) (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    (μ : YoungDiagram) (h : R) : Prop :=
  ∃ (E : Fin 1 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hE : IsTubularFamily K E)
    (W : ClosedSkein Annulus.region 1 v ((s : R) - ((s⁻¹ : Rˣ) : R))),
    Annulus.IsIdempotentClosure 1 v s μ W ∧
      ClosedSkein.pushMap hE.isEmbeddingFamily 1 v _ (fun _ => W) =
        h • ClosedSkein.mk 1 v _ (ClosedLink.empty Set.univ)

end SkeinCount
