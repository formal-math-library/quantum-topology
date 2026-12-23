/-
The evaluation and coevaluation of the duality with the braiding reverse.
-/
import Canon.Lemmas.BraidedDualizability.ProductExtension.CentralProduct
import Canon.Lemmas.BraidedDualizability.ProductExtension.Scalars
import Canon.Lemmas.BraidedDualizability.BopDual.Swap

/-!
# Evaluations and coevaluations of a braided tensor category

The regular central functor of `A`, extended along a product, with the scalars on the other
side, makes the tensor category `A` a central algebra from `A ⊠ A.bop` to vector spaces and one
from vector spaces to `A.bop ⊠ A`.

* `BraidedDualizability.evaluation`, `BraidedDualizability.coevaluation`: the central algebras,
  with their monoidal comparisons with the regular central functor on pairs
  (`evaluationIso`, `coevaluationIso`).
-/

universe u

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor
open Functor.LaxMonoidal Functor.OplaxMonoidal

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal

variable {k : Type u} [Field k]

variable {A P : BrTensCat k}

/-- The regular central functor of `A` as a functor into the centre of the underlying tensor
category: `BrDual.regularPair A`, with its target read through `A.toTensCat`. -/
noncomputable abbrev regularPairs (A : BrTensCat k) :
    A.carrier × A.bop.carrier ⥤ Center A.toTensCat.carrier :=
  BrDual.regularPair A

/-- The regular central functor into the centre of the underlying tensor category is monoidal. -/
@[instance_reducible]
noncomputable def regularPairsMonoidal (A : BrTensCat k) : (regularPairs A).Monoidal :=
  BrDual.regularPairMonoidal A

attribute [local instance] regularPairsMonoidal

/-- The chosen extension of the regular central functor to a product `A ⊠ A.bop`. -/
noncomputable def regularExtension (π : BrTensCat.Product A A.bop P) :
    PairExtension π (regularPairs A) :=
  (nonempty_pairExtension π (regularPairs A)
    (PrTensorLemmas.isProdBraided_regularFunctor A.carrier)
    (PrTensorLemmas.isCocontinuousBilinear_regularFunctor k A.carrier A.isPrTensor)).some

/-- The evaluation: the tensor category `A` as a central algebra from a product of `A` and
`A.bop` to vector spaces, by the regular central functor and the scalars. -/
@[reducible]
noncomputable def evaluation (π : BrTensCat.Product A A.bop P) :
    CentralAlg P (BrTensCat.vect k) :=
  @centralAlgOfPair k _ P (BrTensCat.vect k) A.toTensCat
    (regularExtension π).functor
    { toMonoidal := inferInstance
      braided := (regularExtension π).map_braiding }
    (scalarFunctor A).functor inferInstance (scalarFunctor A).map_braiding
    (fun _ V => (scalarFunctor A).centralize _ V)
    (regularExtension π).isCocontinuousLinear
    (scalarFunctor A).isCocontinuousLinear

/-- On pairs the evaluation is the regular central functor of `A`. -/
noncomputable def evaluationIso (π : BrTensCat.Product A A.bop P) :
    π.functor ⋙ (evaluation π).left ≅ regularPairs A :=
  Functor.isoWhiskerLeft π.functor (PrTensorLemmas.sectLCompProdCompTensorIso _ _) ≪≫
    (regularExtension π).iso

/-- The comparison of the evaluation with the regular central functor is monoidal. -/
theorem isMonoidal_evaluationIso (π : BrTensCat.Product A A.bop P) :
    NatTrans.IsMonoidal (evaluationIso π).hom := by
  have := PrTensorLemmas.isMonoidal_sectLCompProdCompTensorIso (regularExtension π).functor
    (scalarFunctor A).functor rfl (fun _ _ => rfl)
  have := (regularExtension π).isMonoidal_iso
  dsimp only [evaluationIso, Iso.trans_hom, Functor.isoWhiskerLeft_hom]
  exact NatTrans.IsMonoidal.comp _ _

/-- The coevaluation: the tensor category `A` as a central algebra from vector spaces to a
product of `A.bop` and `A`, by the scalars and the regular central functor. -/
@[reducible]
noncomputable def coevaluation (ρ : BrTensCat.Product A.bop A P) :
    CentralAlg (BrTensCat.vect k) P :=
  @centralAlgOfPair k _ (BrTensCat.vect k) P A.toTensCat
    (scalarFunctor A).functor
    { toMonoidal := inferInstance
      braided := scalarFunctor_braided A }
    (regularExtension (A := A) (productBop ρ)).functor inferInstance
    (regularExtension (A := A) (productBop ρ)).map_braiding
    (centralize_scalarFunctor_left A _)
    (scalarFunctor A).isCocontinuousLinear
    (regularExtension (A := A) (productBop ρ)).isCocontinuousLinear

/-- On pairs the coevaluation is the regular central functor of `A`. -/
noncomputable def coevaluationIso (ρ : BrTensCat.Product A.bop A P) :
    (productBop ρ).functor ⋙ (coevaluation ρ).right ≅ regularPairs A :=
  Functor.isoWhiskerLeft (productBop ρ).functor
    (PrTensorLemmas.sectRCompProdCompTensorIso _ _) ≪≫
      (regularExtension (A := A) (productBop ρ)).iso

/-- The comparison of the coevaluation with the regular central functor is monoidal. -/
theorem isMonoidal_coevaluationIso (ρ : BrTensCat.Product A.bop A P) :
    NatTrans.IsMonoidal (coevaluationIso ρ).hom := by
  have := PrTensorLemmas.isMonoidal_sectRCompProdCompTensorIso (scalarFunctor A).functor
    (regularExtension (A := A) (productBop ρ)).functor rfl (fun _ _ => rfl)
  have := (regularExtension (A := A) (productBop ρ)).isMonoidal_iso
  dsimp only [coevaluationIso, Iso.trans_hom, Functor.isoWhiskerLeft_hom]
  exact NatTrans.IsMonoidal.comp _ _

end BraidedDualizability
