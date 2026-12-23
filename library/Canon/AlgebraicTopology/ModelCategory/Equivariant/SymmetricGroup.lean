import Canon.AlgebraicTopology.ModelCategory.Equivariant.ModelStructure
import Canon.AlgebraicTopology.SimplicialSet.Pointed

universe u

open CategoryTheory HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

namespace PointedSSet

namespace modelCategoryQuillen

/-- The weak equivalences of pointed simplicial sets: the pointed maps `f : X ⟶ Y` whose
underlying map `X ⟶ Y` is a weak equivalence of simplicial sets. These are the `C = S∗` data of
the weak equivalences of pointed `Σₙ`-simplicial sets (underlying weak equivalences).
See more: Hovey–Shipley–Smith, Symmetric spectra, §5.2, unnumbered (paragraph preceding
Proposition 5.2.2).
Catalogue: ht-def-n-cofibration-n-fibration-and-weak-equivalence-of-pointed-n. -/
scoped instance categoryWithWeakEquivalences : CategoryWithWeakEquivalences PointedSSet.{u} :=
  ⟨MorphismProperty.inverseImage (fun _ _ f => SSet.IsWeakEquivalence f) (Under.forget _)⟩

/-- The fibrations of pointed simplicial sets: the pointed maps `f : X ⟶ Y` whose underlying map
`X ⟶ Y` is a Kan fibration (right lifting property against every horn inclusion
`Λ[n + 1, i] ⟶ Δ[n + 1]`). These are the `C = S∗` data of the `Σₙ`-fibrations (underlying Kan
fibrations).
See more: Hovey–Shipley–Smith, Symmetric spectra, §5.2, unnumbered (paragraph preceding
Proposition 5.2.2).
Catalogue: ht-def-n-cofibration-n-fibration-and-weak-equivalence-of-pointed-n. -/
scoped instance categoryWithFibrations : CategoryWithFibrations PointedSSet.{u} :=
  ⟨(fibrations SSet.{u}).inverseImage (Under.forget _)⟩

end modelCategoryQuillen

end PointedSSet
