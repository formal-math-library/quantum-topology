import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.SymmetricMonoidal

namespace NFoldSymmMonProbe

open CategoryTheory

/-- Every 0-fold simplicial space in `DeltaGenerated.{0}` is a complete 0-fold Segal space. -/
theorem isCompleteSegalSpace_zeroFold (X : NFoldSimplicialObject 0 DeltaGenerated.{0}) :
    NFoldSimplicialObject.IsCompleteSegalSpace X :=
  ⟨⟨fun p => p.elim0, fun p => p.elim0⟩, fun p => p.elim0⟩

/-- Hence no 0-fold simplicial space in Delta-generated spaces of universe 0 carrying a symmetric
monoidal structure fails completeness:
a witness for the width in universe 0 must have `n ≥ 1`. -/
theorem not_exists_zeroFold_incomplete :
    ¬ ∃ X : NFoldSimplicialObject 0 DeltaGenerated.{0},
      Nonempty (NFoldSimplicialObject.SymmetricMonoidalStructure X) ∧
        ¬ NFoldSimplicialObject.IsCompleteSegalSpace X :=
  fun ⟨X, _, h⟩ => h (isCompleteSegalSpace_zeroFold X)

end NFoldSymmMonProbe
