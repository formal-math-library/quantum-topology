import Canon.Export.Invariant.AMUProperty
import Canon.Surface.Basic
import Canon.Surface.NielsenThurston
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The AMU property on the sphere with four marked points
-/

noncomputable section

open scoped Manifold ContDiff

namespace Export

/-- A pseudo-Anosov mapping class of the oriented sphere with four marked points has the AMU
property: at every large enough level some colouring of the points, preserved by the class, gives
it an image of infinite order in the quantum SU(2) representation, and at every large enough odd
level the same holds for the quantum SO(3) representation.

Catalogue: qt-thm-w-export-satisfiesamu-of-forall-istwistfunctional
Convention: `Export.SatisfiesAMU`: SU(2) level r has primitive 4r-th roots, colours 0..r-2; odd SO(3) level r 2r-th roots, even colours; orders are projective. No twist functionals are assumed: auxiliary to the proof, they exist at every level from some level on, so the claim without them is stronger. -/
theorem satisfiesAMU_four_punctures {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    (o : Manifold.Orientation (𝓡 2) M) (hM : Surface.IsOfType M 0 0 0) (P : Finset M)
    (hP : P.card = 4) (φ : Surface.Mod o (P : Set M)) (hφ : Surface.Mod.IsPseudoAnosov φ) :
    SatisfiesAMU o (P : Set M) φ := by
  sorry

end Export
