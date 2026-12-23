/-
The knot complement theorem of Gordon and Luecke: statement.
-/
import Canon.Knot.Tame
import Canon.Knot.Ambient
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Knots in the 3-sphere are determined by their complements

Two tame knots in the 3-sphere whose complements are homeomorphic are carried onto each other by
a homeomorphism of the 3-sphere.  The 3-sphere is the unit sphere of Euclidean 4-space, a knot is
a subset of it, and the complement of a knot carries the subspace topology.
-/

open Metric

namespace Knot

/-- The knot complement theorem.  Let `K₁` and `K₂` be tame knots in the 3-sphere whose
complements are homeomorphic as topological spaces.  Then `K₁` and `K₂` are coarsely equivalent:
some homeomorphism of the 3-sphere onto itself, which need not preserve the orientation, maps
`K₁` onto `K₂`.

Catalogue: qt-thm-gordon-luecke-knot-complement-theorem
First proved or stated (we believe): Gordon, Luecke (1989), Knots are determined by their complements. -/
theorem coarseEquivalent_of_homeomorph_compl
    (K₁ K₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (h₁ : IsTame K₁) (h₂ : IsTame K₂) (h : Nonempty (↥K₁ᶜ ≃ₜ ↥K₂ᶜ)) :
    CoarseEquivalent K₁ K₂ :=
  sorry

end Knot
