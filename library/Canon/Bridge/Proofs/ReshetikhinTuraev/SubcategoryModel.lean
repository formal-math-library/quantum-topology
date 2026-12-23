/-
The unitary model of a modular subcategory.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.LevelModel
import Canon.Bridge.Proofs.TensorCat.FullSubcategory
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.ReshetikhinTuraev.RightRigid
import Canon.Lemmas.TensorCat.CentralizerModular
import Canon.Other.Proofs.Category.Ribbon.Subcategory
import Canon.Other.Proofs.Category.Unitary.MonoidalFunctor
import Canon.Other.Proofs.Lemmas.Category.Modular.MuegerCriterion
import Canon.Other.Proofs.Lemmas.Category.MuegerCentre.Image

/-!
# The unitary model of a modular subcategory

Let a unitary modular category with positive dimensions be a braided linear model of a modular
category `Q`, and let `P` be a modular subcategory of `Q`.  The preimage of `P` in the model is a
tensor subcategory: it inherits the dagger and the positive dimensions, and its Müger centre is
trivial as that of `P` is.  It is a unitary model of `P`.

## Main results

* `ReshetikhinTuraev.exists_unitaryEquivalence_of_isModularSubcategory`: the model.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

universe v u

namespace ReshetikhinTuraev

/-- A class closed under duals and isomorphisms pulls back along a braided functor to a class
closed under both duals. -/
theorem inverseImage_dual_mem {Q : Type u} [Category.{v} Q] [MonoidalCategory Q]
    [BraidedCategory Q] [RightRigidCategory Q] {U : Type 1} [Category.{0} U] [MonoidalCategory U]
    [RigidCategory U] [BraidedCategory U] (E : U ⥤ Q) [E.Braided] (P : ObjectProperty Q)
    (hiso : ∀ {X Y : Q}, (X ≅ Y) → P X → P Y) (hdual : ∀ X : Q, P X → P Xᘁ) :
    (∀ X : U, P.inverseImage E X → P.inverseImage E Xᘁ) ∧
      ∀ X : U, P.inverseImage E X → P.inverseImage E (ᘁX) := by
  refine ⟨fun X hX => ?_, fun X hX => ?_⟩
  · let p : ExactPairing (E.obj X) (E.obj Xᘁ) := Functor.Monoidal.mapExactPairing E X Xᘁ
    exact hiso (rightDualIso HasRightDual.exact p) (hdual _ hX)
  · have : ExactPairing X (ᘁX) := BraidedCategory.exactPairing_swap (ᘁX) X
    let p : ExactPairing (E.obj X) (E.obj (ᘁX)) := Functor.Monoidal.mapExactPairing E X (ᘁX)
    exact hiso (rightDualIso HasRightDual.exact p) (hdual _ hX)

/-- **The unitary model of a modular subcategory.** A modular subcategory of a category with a
unitary model with positive dimensions has such a model. -/
theorem exists_unitaryEquivalence_of_isModularSubcategory
    {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
    [BraidedCategory Q] [RightRigidCategory Q]
    {θ : 𝟭 Q ≅ 𝟭 Q} (hmod : TensorCat.IsModular ℂ θ)
    {U : Type 1} [Category.{0} U] [Abelian U] [Linear ℂ U] [MonoidalCategory U]
    [MonoidalPreadditive U] [MonoidalLinear ℂ U] [RigidCategory U] [BraidedCategory U]
    [Canon.RibbonCategory U] [Canon.IsModularCategory ℂ U]
    (hU : Canon.IsUnitary U) (hpU : Canon.HasPositiveDimensions U)
    (E : U ⥤ Q) [E.Braided] [E.IsEquivalence] [E.Additive] [E.Linear ℂ]
    (hpos : ∀ X : Q, Simple X → ∃ r : ℝ, 0 < r ∧ TensorCat.ribbonScalarDim ℂ θ X = r)
    (P : ObjectProperty Q) (hP : TensorCat.IsModularSubcategory ℂ θ P) [P.IsMonoidal]
    [r₀ : RightRigidCategory P.FullSubcategory] :
    TensorCat.IsModular ℂ (TensorCat.restrictTwist P θ) ∧
    ∃ (U₀ : Type 1) (_ : Category.{0} U₀) (_ : Abelian U₀) (_ : Linear ℂ U₀)
      (_ : MonoidalCategory U₀) (_ : MonoidalPreadditive U₀) (_ : MonoidalLinear ℂ U₀)
      (_ : RigidCategory U₀) (_ : BraidedCategory U₀) (_ : Canon.RibbonCategory U₀)
      (_ : Canon.IsModularCategory ℂ U₀) (F : U₀ ⥤ P.FullSubcategory) (_ : F.Braided),
      Canon.IsUnitary U₀ ∧ Canon.HasPositiveDimensions U₀ ∧
        F.IsEquivalence ∧ F.Additive ∧ F.Linear ℂ ∧
        ∀ X : P.FullSubcategory, Simple X → ∃ r : ℝ, 0 < r ∧
          TensorCat.ribbonScalarDim ℂ (TensorCat.restrictTwist P θ) X = r := by
  classical
  obtain ⟨hthick, hd, hm⟩ := (TensorCat.isModularSubcategory_iff_isThickMonoidal ℂ θ P).1 hP
  refine ⟨(TensorCat.isModular_iff_of_rightRigid ℂ _ r₀ _).1 hm, ?_⟩
  have hF : TensorCat.IsFusion ℂ Q := hmod.1.1
  have hsplit : ∀ X : Q, Simple X → Function.Bijective (algebraMap ℂ (End X)) := fun X hX =>
    (isSimpleObject_iff_simple_of_isSemisimple ℂ X).2 hX
  have hsimpleQ : ∀ X : P.FullSubcategory, Simple X → Simple X.obj := fun X hX =>
    (SemisimpleAbelian.simple_fullSubcategory_iff ℂ P X).1 hX
  have hiso : ∀ {X Y : Q}, (X ≅ Y) → P X → P Y := fun e => P.prop_of_iso e
  have : Canon.IsSemisimpleCategory U :=
    Canon.IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := U)
  let P' : ObjectProperty U := P.inverseImage E
  have : TensorCat.IsThickMonoidal P' := TensorCat.IsThickMonoidal.inverseImage E P
  obtain ⟨hr, hl⟩ := inverseImage_dual_mem E P hiso hd
  let S : Canon.TensorSubcategory U := Canon.TensorSubcategory.ofRetracts P' hr hl
  have hfus : Canon.IsFusionCategory ℂ S.prop.FullSubcategory := S.isFusionCategory ℂ
  have := Canon.IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := S.prop.FullSubcategory)
  have := Canon.IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := S.prop.FullSubcategory)
  have hpos₀ : Canon.HasPositiveDimensions S.prop.FullSubcategory := fun X hX => by
    obtain ⟨r, hr, he⟩ := hpU X.obj (S.simple_iff.1 hX)
    exact ⟨r, hr, S.prop.hom_ext he⟩
  have hcentre : Canon.HasTrivialMuegerCentre S.prop.FullSubcategory := by
    refine Canon.hasTrivialMuegerCentre_of_simple fun X hX hX' => ?_
    have : Simple X.obj := S.simple_iff.1 hX
    have hEX : Simple (E.obj X.obj) := (BraidRep.simple_map_iff E X.obj).2 this
    have hc : TensorCat.centralizer P (E.obj X.obj) := fun Y hY => by
      have h : Canon.Centralizes X.obj (E.objPreimage Y) :=
        (Canon.muegerCentre_iff.1 hX' ⟨E.objPreimage Y,
          hiso (E.objObjPreimageIso Y).symm hY⟩).map S.prop.ι
      exact (h.map E).of_iso_right (E.objObjPreimageIso Y)
    obtain ⟨e⟩ := hP.nonempty_iso_unit_of_centralizer ℂ θ hmod.1 hsplit P hEX X.property hc
    exact ⟨S.prop.isoMk (E.preimageIso (e ≪≫ Functor.Monoidal.εIso E))⟩
  have hdim : (∑ s : Canon.SimpleClass S.prop.FullSubcategory, Canon.qdim ℂ s.rep ^ 2) ≠ 0 := by
    choose r hr he using fun s : Canon.SimpleClass S.prop.FullSubcategory =>
      hpos₀.exists_qdim_eq s.rep
    simp only [he, ← Complex.ofReal_pow, ← Complex.ofReal_sum, ne_eq, Complex.ofReal_eq_zero]
    exact (Finset.sum_pos (fun s _ => pow_pos (hr s) 2)
      ⟨Canon.unitClass ℂ S.prop.FullSubcategory, Finset.mem_univ _⟩).ne'
  have hmod₀ : Canon.IsModularCategory ℂ S.prop.FullSubcategory :=
    ⟨(Canon.isUnit_sMatrix_iff ℂ).2 ⟨hdim, hcentre⟩⟩
  have hSP : ∀ X, S.prop X ↔ P (E.obj X) := fun _ => Iff.rfl
  let F : S.prop.FullSubcategory ⥤ P.FullSubcategory :=
    TensorCat.restrictSubcategory E hSP
  let iF : F.Braided := TensorCat.restrictSubcategoryBraided E hSP fun X Y =>
    Functor.LaxBraided.braided X.obj Y.obj
  refine ⟨S.prop.FullSubcategory, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hmod₀, F, iF, ?_,
    hpos₀, TensorCat.isEquivalence_restrictSubcategory E hSP fun Y hY =>
      ⟨E.objPreimage Y, hiso (E.objObjPreimageIso Y).symm hY, ⟨E.objObjPreimageIso Y⟩⟩,
    TensorCat.additive_restrictSubcategory E _, TensorCat.linear_restrictSubcategory E _,
    fun X hX => ?_⟩
  · obtain ⟨V⟩ := hU
    exact ⟨{ toMonoidalUnitaryStructure :=
               Canon.MonoidalUnitaryStructure.restrict V.toMonoidalUnitaryStructure S.prop
             dagger_braiding := fun X Y => S.prop.hom_ext (V.dagger_braiding X.obj Y.obj) }⟩
  · obtain ⟨r, hr, he⟩ := hpos X.obj (hsimpleQ X hX)
    refine ⟨r, hr, ?_⟩
    rw [TensorCat.ribbonScalarDim_eq_of_rightRigid ℂ r₀ (P.rightRigidFullSubcategory hd),
      TensorCat.ribbonScalarDim, TensorCat.endScalar_fullSubcategory,
      TensorCat.ribbonDim_restrictTwist_hom P θ hd]
    exact he

end ReshetikhinTuraev

end
