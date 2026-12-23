/-
The partner of the regular boundary under the evaluation.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.BendTransport
import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop
import Canon.Lemmas.FusionFieldTheory.Dualizable.LevelOne
import Canon.Lemmas.FusionFieldTheory.Dualizable.RegularInvertible
import Canon.Lemmas.FusionFieldTheory.Dualizable.StandardPairing
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.FusionFieldTheory.Proofs.Dualizable.ReadingReflect

/-!
# The partner of the regular boundary under the evaluation

Let `C` be a finite tensor category. The regular boundary of `Cᵐᵒᵖ`, beside the identity of `C`
and followed by the evaluation of `C`, is the regular module category of `C` to vector spaces,
which is the left adjoint of the regular boundary of `C`. So the bending of the regular boundary
of `Cᵐᵒᵖ` is left adjoint to the regular boundary of `C`.

## Main results

* `FusionFieldTheory.Boundary.nonempty_equivalence_regularVect_evaluation`: the composite of
  bimodule categories.
* `FusionFieldTheory.Boundary.nonempty_adjunction_regularVect`: the adjunction in a reading.
* `FusionFieldTheory.Boundary.nonempty_iso_bendBefore_vectRegular`: the bending in a target.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat
  CobordismLow.DimensionTwo.DualPart HigherCat
open scoped MonoidalLeftAction MonoidalRightAction

noncomputable section

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

universe w w₁ v₁ u₁ u₂

section Algebra

variable {k : Type w} [Field k] {C E : FinTensorCat.{w, w, w + 1} k}

/-- A module category to vector spaces that is free of rank one is the regular one. -/
theorem nonempty_equivalence_regularVect_of_free {M : FinBimodCat k C (vect k)} (m : M.carrier)
    [(MonoidalLeftAction.actionRight C.carrier m).IsEquivalence] :
    Nonempty (Bicategory.Equivalence (regularVect C) M) := by
  obtain ⟨f, hf⟩ := Dualizable.exists_regularVect_hom m
  let o : (regularVect C).carrier := 𝟙_ C.carrier
  have : (MonoidalLeftAction.actionRight C.carrier o).IsEquivalence :=
    isEquivalence_actionRight_regularVect C
  let e : f.toFunctor.obj o ≅ m :=
    (hf (𝟙_ C.carrier)).some ≪≫ MonoidalLeftAction.actionUnitIso (C := C.carrier) m
  have := Functor.isEquivalence_of_iso ((Dualizable.actionRightImageIso f.toFunctor o).symm ≪≫
    (MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.mapIso e).symm
  have := Functor.isEquivalence_of_comp_left (MonoidalLeftAction.actionRight C.carrier o)
    f.toFunctor
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := exists_inverse_of_isEquivalence f this
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η.symm ε⟩

/-- **The regular boundary of `Cᵐᵒᵖ` bent by the evaluation.** Beside the regular bimodule
category of `C` and followed by the evaluation it is the regular module category of `C` to vector
spaces. -/
theorem nonempty_equivalence_regularVect_evaluation (P : FinTensorCat.Product C C.mop E)
    {TA : FinTensorCat.Product C (vect k) C} {Q : FinBimodCat k C E}
    (Z : ExternalProduct (regular C) (vectRegular C.mop) TA P Q)
    {L : FinBimodCat k C (vect k)} (c : Composite Q P.evaluation L) :
    Nonempty (Bicategory.Equivalence (regularVect C) L) := by
  obtain ⟨n, hn, -⟩ := Dualizable.exists_evaluation_transitive P
  let u : (vectRegular C.mop).carrier := 𝟙_ C.mop.carrier
  have : (MonoidalRightAction.actionLeft C.mop.carrier u).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ (leftUnitorNatIso C.mop.carrier).symm
      (Functor.isEquivalence_refl (C := C.mop.carrier))
  obtain ⟨l, hl⟩ := Dualizable.exists_actionRight_pairing_fst u Z n hn c
  exact nonempty_equivalence_regularVect_of_free l

attribute [local instance] FinTensorCat.rigidCategory

set_option backward.isDefEq.respectTransparency false in
/-- The dual of a bimodule category is free on the left on the duals of the right generators. -/
theorem isEquivalence_actionRight_dualOp {A B : FinTensorCat.{w, w, w + 1} k}
    {Z : FinBimodCat k A B} (g : Z.carrier)
    [(MonoidalRightAction.actionLeft B.carrier g).IsEquivalence] :
    (MonoidalLeftAction.actionRight B.carrier (D := Z.dualOp.carrier)
      (Opposite.op g)).IsEquivalence := by
  have : (opLeftDual B.carrier).IsEquivalence :=
    (leftDualEquivalence B.carrier).isEquivalence_functor
  let F : B.carrier ⥤ Z.carrierᵒᵖ :=
    (opLeftDual B.carrier).rightOp ⋙ (MonoidalRightAction.actionLeft B.carrier g).op
  exact Functor.isEquivalence_of_iso (F := F) (NatIso.ofComponents (fun a => Iso.refl _)
    fun {a a'} f => (Category.comp_id _).trans (Category.id_comp _).symm)

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] (R : Dualizable.TCReading k B)

/-- The regular module category to vector spaces is left adjoint to the regular boundary in every
reading. -/
theorem nonempty_adjunction_regularVect [PerfectField k] (hC : IsSeparable k C.carrier)
    (hs : ∀ S : C.carrier, Simple S → ∀ x : S ⟶ S, ∃ a : k, x = a • 𝟙 S) :
    Nonempty (Bicategory.Adjunction (R.one (regularVect C)) (R.one (vectRegular C))) := by
  have : IsSemisimple C.carrier := hC.2.1.toIsSemisimple
  have : IsSemisimple (vectRegular C).carrier := hC.2.1.toIsSemisimple
  have : IsSemisimple (vect k).carrier := FinTensorCat.isSeparable_vect.2.1.toIsSemisimple
  have : (vectRegular C).HasExactInternalHom :=
    ⟨(vectRegular C).isRightExactBilinear_ihomFunctor_of_projective fun X m _ =>
      projective_of_isSemisimple_of_isLocallyFinite k (X ⊙ₗ m)⟩
  obtain ⟨adj⟩ := (vectRegular C).dualOpDualPairing.nonempty_adjunction
  have := (vectRegular C).isSemisimple_dualOp
  obtain ⟨⟨adj'⟩, -⟩ :=
    Dualizable.nonempty_adjunction_and_swap_of_adjunction R hC hs adj (Or.inr hs)
  let o : (vectRegular C).carrier := 𝟙_ C.carrier
  have : (MonoidalRightAction.actionLeft C.carrier o).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ (leftUnitorNatIso C.carrier).symm
      (Functor.isEquivalence_refl (C := C.carrier))
  have := isEquivalence_actionRight_dualOp o
  obtain ⟨e⟩ := R.nonempty_iso_iff.2
    (nonempty_equivalence_regularVect_of_free (M := (vectRegular C).dualOp) (Opposite.op o))
  exact ⟨adj'.ofIsoLeft e.symm⟩

end Algebra

section Target

open scoped Bicategory

variable {T : SegalGamma ⥤ NUpleSimplicialSpace.{u₂} 2} {hT : IsSymmetricMonoidalComplete T}
  {k : Type} [Field k] (R : Dualizable.TCReading k (LabelBicat hT oneLabel))
  {C E : FinTensorCat.{0, 0, 1} k} (P : FinTensorCat.Product C C.mop E)
  {TA : FinTensorCat.Product C (vect k) C}
  {ux : TensorObj hT (R.pt C) (R.pt (vect k)) (R.pt C)}
  {wm : TensorObj hT (R.pt C) (R.pt C.mop) (R.pt E)}
  (jK : ∀ {Q : FinBimodCat k C E}, ExternalProduct (regular C) (vectRegular C.mop) TA P Q →
    Nonempty ((TensorObj.tensor ux wm).obj (R.one (regular C), R.one (vectRegular C.mop)) ≅
      R.one Q))

include jK in
/-- The regular boundary of `Cᵐᵒᵖ` beside the identity, followed by the evaluation, is the
regular module category to vector spaces. -/
theorem nonempty_iso_tensor_vectRegular_evaluation :
    Nonempty ((TensorObj.tensor ux wm).obj (𝟙 (R.pt C), R.one (vectRegular C.mop)) ≫
      R.one P.evaluation ≅ R.one (regularVect C)) := by
  obtain ⟨Q, ⟨Z⟩⟩ := exists_externalProduct (regular C) (vectRegular C.mop) TA P
  obtain ⟨L, ⟨c⟩⟩ := exists_composite Q P.evaluation
  obtain ⟨i⟩ := jK Z
  obtain ⟨j⟩ := R.nonempty_iso_iff.2 (nonempty_equivalence_regularVect_evaluation P Z c)
  exact ⟨Bicategory.whiskerRightIso ((TensorObj.tensor ux wm).mapIso
    (Iso.prod (R.unit C) (Iso.refl _)).symm ≪≫ i) _ ≪≫ R.comp c ≪≫ j.symm⟩

include jK in
/-- Bending the regular boundary of `Cᵐᵒᵖ` by the evaluation gives the regular module category to
vector spaces. -/
theorem nonempty_iso_bendBefore_vectRegular :
    Nonempty ((TensorObj.bendBefore ux.swap wm.swap (R.one P.evaluation)).obj
      (R.one (vectRegular C.mop)) ≅ R.one (regularVect C)) := by
  obtain ⟨i⟩ := nonempty_iso_tensor_vectRegular_evaluation R P jK
  let K := (Functor.const (R.pt (vect k) ⟶ R.pt C.mop)).obj (𝟙 (R.pt C))
  exact ⟨Bicategory.whiskerRightIso
    ((TensorObj.tensorSwap ux wm K (𝟭 _)).app (R.one (vectRegular C.mop))).symm _ ≪≫ i⟩

end Target

end FusionFieldTheory.Boundary
