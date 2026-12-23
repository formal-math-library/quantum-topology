import Canon.AlgebraicTopology.CharacteristicClass.Universal

open CategoryTheory Opposite

namespace HT.Witnesses.AlgebraicTopology.CharacteristicClass.Universal

/-- `(X, Y) ↦ Hⁿ(X, Y; ℚ)`, relative singular cohomology with rational coefficients, as a functor
on `TopPair` (the `A n` of the intended non-zero theory; the theory itself is not built). -/
noncomputable def ratA (n : ℤ) : TopPair.{0}ᵒᵖ ⥤ AddCommGrpCat.{0} :=
  (MorphismProperty.Arrow.forget _ _ _).op ⋙
    TopCat.relativeSingularCohomologyFunctor ℤ (ModuleCat.of ℤ ℚ) n ⋙
      forget₂ (ModuleCat ℤ) AddCommGrpCat

end HT.Witnesses.AlgebraicTopology.CharacteristicClass.Universal
