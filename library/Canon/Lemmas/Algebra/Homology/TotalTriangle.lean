import Canon.Lemmas.Algebra.Homology.DerivedCategory.Descend
import Canon.Lemmas.Algebra.Homology.TotalCone

/-!
# Total complexes of bicomplexes carry cone triangles to cone triangles

With the shift in the first index, the total complex satisfies
`CochainComplex.MapsConeTriangles`, so every totalisation of a complex-valued functor that
preserves quasi-isomorphisms descends by `CochainComplex.descend` to a triangulated functor.

## Main results

* the instance of `CochainComplex.MapsConeTriangles` for the total complex.
-/

universe v u

open CategoryTheory Limits ComplexShape

noncomputable section

namespace HomologicalComplex₂

attribute [local instance] HomologicalComplex₂.totalFunctorCommShift

variable {C : Type u} [Category.{v} C] [Abelian C]
  [∀ K : HomologicalComplex₂ C (up ℤ) (up ℤ), K.HasTotal (up ℤ)]

/-- **Total complexes carry cone triangles to cone triangles.** -/
instance : CochainComplex.MapsConeTriangles (totalFunctor C (up ℤ) (up ℤ) (up ℤ)) :=
  ⟨fun φ ↦ ⟨(mapTriangleTotalIso φ).symm⟩⟩

end HomologicalComplex₂
