import Canon.Skein.Algebra

/-!
# The ground ring of a skein algebra

The statement that the scalars embed in the Kauffman bracket skein algebra of a surface.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- For an oriented smooth surface `F`, a commutative ring `R` and a unit `A` of `R`, the
structure map `r ↦ r • ∅` of the skein algebra of `F` is injective; equivalently the class of the
empty link is annihilated by no scalar other than zero.

Catalogue: qt-thm-w-export-injective-algebramap
Convention: the surface is Hausdorff and second countable, may have a boundary, and is thickened by the whole real line in place of an interval of heights. -/
theorem injective_algebraMap_skeinAlgebra {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F] [ChartedSpace H F]
    [IsManifold I ∞ F] (hF : Module.finrank ℝ E = 2) (o : Manifold.Orientation I F)
    (R : Type*) [CommRing R] (A : Rˣ) :
    Function.Injective (algebraMap R (Skein.SkeinModule (Skein.thickenedOrientation o) R A)) ∧
      (∀ r : R, algebraMap R (Skein.SkeinModule (Skein.thickenedOrientation o) R A) r =
        r • Skein.SkeinModule.mk (Skein.thickenedOrientation o) R A ∅) ∧
      ∀ r : R, r • Skein.SkeinModule.mk (Skein.thickenedOrientation o) R A ∅ = 0 → r = 0 :=
  sorry

end Export
