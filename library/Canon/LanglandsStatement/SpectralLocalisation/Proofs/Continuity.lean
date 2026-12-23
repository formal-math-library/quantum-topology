import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.PerfectFibres
import Canon.LanglandsStatement.SpectralLocalisation.Proofs.Reduction

/-!
# Continuity of the right adjoints of evaluation

When the fibres over affine points of the maps `Maps(X_dR, W) × (X^I)_dR ⟶ W_{X^I}` have
compactly generated sheaves, the compact ones being the dualisable ones, the pullbacks `ev_I^*`
have right adjoints that preserve small colimits.  This is the continuity input of
`LanglandsStatement.spectralLocalisation_of_inputs`.

## Main results

* `LanglandsStatement.exists_cocontinuous_adjoint_evaluation`: the continuity.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat SSet Simplicial Opposite
open scoped Cardinal

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- **Continuity of the right adjoint of evaluation**, from perfection of its fibres over affine
points. -/
theorem exists_cocontinuous_adjoint_evaluation (I : SurjectionIndex.{u})
    (hf : ∀ (U : Prestack k) (u₀ : U ⟶ spreadPrestack X W (ULift.down I).carrier),
      (∃ y : (Prestack.dgPoints U : SSet.{u + 1}) _⦋0⦌, InfinityCat.IsStronglyInitial y) →
        let Z := Prestack.fibreProduct u₀ (restrictToTuple X W (ULift.down I).carrier)
        InfinityCat.IsCompactlyGenerated.{u} (Prestack.QCoh Z : SSet.{u + 1}) ∧
          ∀ x : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌, SSet.IsCardinalCompact.{u} ℵ₀ x ↔
            InfinityCat.IsDualisable (Prestack.qcohProj Z) x) :
    ∃ r : (⟨(sheavesWithTuples X W).obj I, quasicategory_sheavesWithTuples X W I⟩ :
          SSet.QCat.{u + 1}) ⟶
        ⟨(spreadSheaves X W).obj I, quasicategory_spreadSheaves X W I⟩,
      Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk
        ((evaluationTransformation X W).app I) :
          (⟨(spreadSheaves X W).obj I, quasicategory_spreadSheaves X W I⟩ :
            SSet.QCat.{u + 1}) ⟶
            ⟨(sheavesWithTuples X W).obj I, quasicategory_sheavesWithTuples X W I⟩) r) ∧
      SSet.PreservesSmallColimits.{u} r.hom := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  exact Prestack.exists_cocontinuous_pushforward_of_perfect_fibres
    (restrictToTuple X W (ULift.down I).carrier) hf _ _

end LanglandsStatement

end
