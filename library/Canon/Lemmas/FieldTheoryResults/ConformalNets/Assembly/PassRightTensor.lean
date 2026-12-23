/-
The right identity pass as an invertible 2-morphism.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.PassMonoidalRight
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.PassTensorHom
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.PassTransformations

/-!
# The right identity pass is an invertible 2-morphism

The right pass at a tensor product of sectors, as a morphism of sectors, follows the comparison of
vertical composites above as the tensor product of the two passes does: on vectors by the value of
the pass, on defects because the comparisons of right whiskers and of right identity sectors both
undo the splitting of composites with identities. Hence the right pass is monoidal, and with its
naturality an invertible 2-morphism when the gap units are real and the presentations positive.

## Main results

* `FieldTheoryResults.ConformalNets.Choices.passRight_tensor`: the equation of morphisms.
* `FieldTheoryResults.ConformalNets.Choices.passR_isTwoIso`: the 2-morphism.
-/

noncomputable section

open CategoryTheory ConformalNet VonNeumannAlgebra
open FieldTheoryResults.ConcreteTwoCategory (IsTwoIso)

namespace FieldTheoryResults.ConformalNets.Choices

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar
  FiniteNet.monoidalCategory FiniteNet.symmetricCategory DefectObj.monoidalCategory
  DefectObj.symmetricCategory SectorObj.monoidalCategory SectorObj.symmetricCategory

open SectorObj (upperFunctor lowerFunctor)

variable (C : Choices)

set_option maxHeartbeats 1600000 in
-- the Connes fusion makes the unification of instances slow
/-- **The right identity pass at a tensor product** is the tensor product of the passes, through
the comparisons of whiskers, of right identity sectors and of vertical composites. -/
theorem passRight_tensor (hab : C.rightFirst.IsPreserving ∧ C.rightSecond.IsPreserving)
    (hC : ∀ {A B N : FiniteNet} (D : Defect A B) (E : Defect B N),
      C.op.IsRealUnit B (C.leftGapUnit B) ∧
        C.op.IsPositive (C.leftGapUnit B) (C.presentation D E))
    (x y : SectorObj)
    (m : SectorObj.tensor (C.op.whiskerRightObj x (identityFunctor.obj x.tgt) rfl)
        (C.op.whiskerRightObj y (identityFunctor.obj y.tgt) rfl) ⟶
      C.op.whiskerRightObj (SectorObj.tensor x y) (identityFunctor.obj (x.tgt.tensor y.tgt)) rfl)
    (hm : C.op.splitWhiskerRight C.middleSplitting (H := x) (H' := y)
        (Y := identityFunctor.obj x.tgt) (Y' := identityFunctor.obj y.tgt) rfl rfl ≫ m =
      C.whiskerRightIdentitySplit x y)
    (w₁ : lowerFunctor.map m ≫ eqToHom (C.rightPass_above (SectorObj.tensor x y)) =
      eqToHom (Operations.tensor_vertComposable (C.rightPass_above x) (C.rightPass_above y)) ≫
        upperFunctor.map (C.rightUnitComparison (lowerFunctor.obj x) (lowerFunctor.obj y)))
    (k : SectorObj.tensor (C.op.vertObj (C.rightPass_below x))
        (C.op.vertObj (C.rightPass_below y)) ⟶
      C.op.vertObj (C.rightPass_below (SectorObj.tensor x y)))
    (w₂ : lowerFunctor.map (C.rightUnitComparison (upperFunctor.obj x) (upperFunctor.obj y)) ≫
        eqToHom (C.rightPass_below (SectorObj.tensor x y)) =
      eqToHom (Operations.tensor_vertComposable (C.rightPass_below x) (C.rightPass_below y)) ≫
        upperFunctor.map (𝟙 (SectorObj.tensor x y)))
    (hk : C.op.splitVert (C.rightPass_below x) (C.rightPass_below y) ≫ k =
      C.op.vertMap (Operations.tensor_vertComposable (C.rightPass_below x) (C.rightPass_below y))
        (C.rightPass_below (SectorObj.tensor x y))
        (C.rightUnitComparison (upperFunctor.obj x) (upperFunctor.obj y))
        (𝟙 (SectorObj.tensor x y)) w₂) :
    C.op.vertMap (Operations.tensor_vertComposable (C.rightPass_above x) (C.rightPass_above y))
        (C.rightPass_above (SectorObj.tensor x y)) m
        (C.rightUnitComparison (lowerFunctor.obj x) (lowerFunctor.obj y)) w₁ ≫
        (C.passRight (SectorObj.tensor x y)).hom =
      C.op.splitVert (C.rightPass_above x) (C.rightPass_above y) ≫
        SectorObj.tensorMap (C.passRight x).hom (C.passRight y).hom ≫ k := by
  obtain ⟨A, B, D, E, H⟩ := x
  obtain ⟨A', B', D', E', H'⟩ := y
  let T := SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩
  let cD := C.rightUnitComparison ⟨A, B, D⟩ ⟨A', B', D'⟩
  let cE := C.rightUnitComparison ⟨A, B, E⟩ ⟨A', B', E'⟩
  obtain ⟨im, hmu, -⟩ := C.whiskerRightComparison_spec ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩ m hm
  have ic : ∀ P Q, IsIso (C.rightUnitComparison P Q) := fun P Q => by
    let : (C.op.rightTwisting C.isRightTwist).pairFunctor.Braided := C.op.rightPairBraided
    exact (Operations.Twisting.isTwistHom_comparison
      (C.op.rightUnit_isTensorCompatible C.isRightTwist) P Q).isIso
  obtain ⟨hcDu, -⟩ := C.rightUnitComparison_boundary ⟨A, B, D⟩ ⟨A', B', D'⟩
  obtain ⟨-, hcEl⟩ := C.rightUnitComparison_boundary ⟨A, B, E⟩ ⟨A', B', E'⟩
  have hu : upperFunctor.map m = upperFunctor.map cD := by
    have : IsIso (C.op.splitTensor (X := ⟨A, B, D⟩) (Y := identityFunctor.obj B)
        (X' := ⟨A', B', D'⟩) (Y' := identityFunctor.obj B') rfl rfl) := IsGroupoid.all_isIso _
    exact (cancel_epi (C.op.splitTensor (X := ⟨A, B, D⟩) (Y := identityFunctor.obj B)
      (X' := ⟨A', B', D'⟩) (Y' := identityFunctor.obj B') rfl rfl)).1 (hmu.trans hcDu.symm)
  have hmE : lowerFunctor.map m = upperFunctor.map cE :=
    (Category.comp_id _).symm.trans (w₁.trans (Category.id_comp _))
  exact C.op.vertMap_comp_tensor (L := C.op.whiskerRight H (Defect.identity B))
    (K := C.op.rightUnit E) (M := C.op.rightUnit D) (N := H)
    (L' := C.op.whiskerRight H' (Defect.identity B')) (K' := C.op.rightUnit E')
    (M' := C.op.rightUnit D') (N' := H')
    (L'' := C.op.whiskerRight T.sector (Defect.identity (B.tensor B')))
    (K'' := C.op.rightUnit T.lower) (M'' := C.op.rightUnit T.upper) (N'' := T.sector)
    m cE cD (𝟙 T) im (ic _ _) (ic _ _) (IsIso.id T) hu
    (hcEl.trans (lowerFunctor.map_id T).symm)
    ⟨(C.rightPassIso_spec H).1, (C.rightPassIso_spec H).2.1⟩
    ⟨(C.rightPassIso_spec H').1, (C.rightPassIso_spec H').2.1⟩
    ⟨(C.rightPassIso_spec T.sector).1, (C.rightPassIso_spec T.sector).2.1⟩ k w₁ w₂ hk
    (fun hf _ hq _ hS _ hR _ hT₂ _ hT₁ z =>
      C.passRight_tensor_apply hab hC H H' m hm hmE hf hq hS hR hT₂ hT₁ z)

/-- **The right identity pass is an invertible 2-morphism.** -/
theorem passR_isTwoIso (hab : C.rightFirst.IsPreserving ∧ C.rightSecond.IsPreserving)
    (hC : ∀ {A B N : FiniteNet} (D : Defect A B) (E : Defect B N),
      C.op.IsRealUnit B (C.leftGapUnit B) ∧
        C.op.IsPositive (C.leftGapUnit B) (C.presentation D E))
    (b : C.op.VerticalBraiding) :
    IsTwoIso (C.operations C.middleSplitting b).passRSrc
      (C.operations C.middleSplitting b).passRTgt fun h => C.passRight h :=
  C.passR_isTwoIso_of_tensor C.middleSplitting b fun x y m _ hm w₁ w₂ k hk =>
    C.passRight_tensor hab hC x y m hm w₁ k w₂ hk

end FieldTheoryResults.ConformalNets.Choices

end
