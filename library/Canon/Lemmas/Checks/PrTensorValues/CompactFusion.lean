/-
The compact objects of a multifusion category in the presentable setting form a multifusion one.
-/
import Canon.Lemmas.Checks.PrTensorValues.CompactObjects
import Canon.Lemmas.PrTensor.InternalHomAction
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Compact objects of multifusion categories in the presentable setting

In a multifusion category in the presentable setting the following are the same: compact objects,
compact projective objects, sums of finitely many simple objects, objects with a right dual, objects
with a left dual. These objects form a multifusion category.

## Main statements

* `Checks.PrFusion.isFinitelyPresentable_tfae`: the five descriptions of the compact objects.
* `Checks.PrFusion.isMultifusion_compact`: the compact objects form a multifusion category.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Remark 2.28.
-/

universe u

open CategoryTheory Limits MonoidalCategory Opposite PrTensor PrTensorLemmas

namespace Checks.PrFusion

variable {k : Type u} [Field k] {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A]

/-- A left adjoint functor whose right adjoint is linear and preserves small colimits preserves
compact projective objects. -/
theorem isCompactProjective_of_adjunction {L R : A ⥤ A} (adj : L ⊣ R) [R.Additive] [R.Linear k]
    [PreservesColimitsOfSize.{u, u} R] {a b : A} (ha : IsCompactProjective k a) (e : L.obj a ≅ b) :
    IsCompactProjective k b := by
  have : PreservesColimitsOfSize.{u, u} ((linearCoyoneda k A).obj (op a)) := ha
  obtain ⟨i⟩ := nonempty_linearCoyoneda_adjunction (A := A) k adj a
  exact preservesColimits_of_natIso (i.symm ≪≫ (linearCoyoneda k A).mapIso e.symm.op)

variable [MonoidalCategory A]

/-- The unit object is compact projective. -/
theorem isCompactProjective_unit (h : IsPrMultifusion k A) : IsCompactProjective k (𝟙_ A) := by
  obtain ⟨J, T, c, hT, ⟨hc⟩, ⟨e⟩⟩ := h.2.1 (𝟙_ A)
  have hfin : Module.Finite k (𝟙_ A ⟶ 𝟙_ A) := h.2.2.2
  have : Module.Finite k (c.pt ⟶ c.pt) := Module.Finite.equiv (Linear.homCongr k e e)
  obtain ⟨n, S, b, hS, hb, ⟨i⟩⟩ := TensorCat.exists_bicone_of_isColimit_cofan k Simple hc hT
    fun j => have := hT j; Simple.not_isZero _
  exact (isCompactProjective_iff_isFinitelyPresentable h.1.hasEnoughCompactProjectives h.2.1 _).2
    ((isFinitelyPresentable_iff_isSemisimpleObject h.1.hasEnoughCompactProjectives h.2.1 _).2
      ⟨n, S, b, hS, hb, ⟨e ≪≫ i⟩⟩)

/-- Two objects that are dual to each other are compact projective. -/
theorem isCompactProjective_of_exactPairing (h : IsPrMultifusion k A) (X Y : A)
    [ExactPairing X Y] : IsCompactProjective k X ∧ IsCompactProjective k Y := by
  have := h.1.monoidalPreadditiveB
  have := h.1.monoidalLinear
  have := h.1.preservesColimits_tensorLeft
  have := h.1.preservesColimits_tensorRight
  exact ⟨isCompactProjective_of_adjunction (tensorRightAdjunction X Y)
      (isCompactProjective_unit h) (λ_ X),
    isCompactProjective_of_adjunction (tensorLeftAdjunction X Y)
      (isCompactProjective_unit h) (ρ_ Y)⟩

/-- **Compact objects, compact projective objects, sums of finitely many simple objects and
dualizable objects are the same.** -/
theorem isFinitelyPresentable_tfae (h : IsPrMultifusion k A) (X : A) :
    List.TFAE [IsFinitelyPresentable.{u} X, IsCompactProjective k X,
      TensorCat.IsSemisimpleObject X, Nonempty (HasRightDual X), Nonempty (HasLeftDual X)] := by
  tfae_have 2 ↔ 1 :=
    isCompactProjective_iff_isFinitelyPresentable h.1.hasEnoughCompactProjectives h.2.1 X
  tfae_have 1 ↔ 3 :=
    isFinitelyPresentable_iff_isSemisimpleObject h.1.hasEnoughCompactProjectives h.2.1 X
  tfae_have 2 → 4 := h.1.hasRightDual_of_isCompactProjective X
  tfae_have 2 → 5 := h.1.hasLeftDual_of_isCompactProjective X
  tfae_have 4 → 2 := fun ⟨_⟩ => (isCompactProjective_of_exactPairing h X Xᘁ).1
  tfae_have 5 → 2 := fun ⟨_⟩ => (isCompactProjective_of_exactPairing h (ᘁX) X).2
  tfae_finish

/-- The compact objects are closed under the tensor product and contain the unit object. -/
theorem isMonoidal_compact (h : IsPrMultifusion k A) :
    (ObjectProperty.isFinitelyPresentable.{u} A).IsMonoidal where
  prop_unit := ((isFinitelyPresentable_tfae h _).out 0 1).2 (isCompactProjective_unit h)
  prop_tensor X Y hX hY := by
    have := h.1.monoidalPreadditiveB
    have := h.1.monoidalLinear
    have := h.1.preservesColimits_tensorLeft
    obtain ⟨_⟩ := ((isFinitelyPresentable_tfae h X).out 0 4).1 hX
    exact ((isFinitelyPresentable_tfae h _).out 0 1).2
      (isCompactProjective_of_adjunction (tensorLeftAdjunction (ᘁX) X)
        (((isFinitelyPresentable_tfae h Y).out 0 1).1 hY) (Iso.refl (X ⊗ Y)))

/-- The morphisms from the unit object to a simple object form a finite-dimensional space. -/
theorem finite_hom_unit_simple (h : IsPrMultifusion k A) (S : A) [Simple S] :
    Module.Finite k (𝟙_ A ⟶ S) := by
  obtain ⟨hcolim, ι, G, hG, hcl⟩ := h.1.hasEnoughCompactProjectives
  have : HasKernels A :=
    ⟨fun f => CompactGenerators.hasKernel (k := k) (G := G) ⟨hG, hcl⟩ f⟩
  by_cases! h0 : ∀ f : 𝟙_ A ⟶ S, f = 0
  · have : Subsingleton (𝟙_ A ⟶ S) := ⟨fun f g => (h0 f).trans (h0 g).symm⟩
    infer_instance
  · obtain ⟨f, hf⟩ := h0
    obtain ⟨J, T, c, hT, ⟨hc⟩, ⟨e⟩⟩ := h.2.1 (𝟙_ A)
    obtain ⟨j, hj⟩ : ∃ j, c.inj j ≫ e.inv ≫ f ≠ 0 := by
      by_contra! h
      refine hf ?_
      rw [← cancel_epi e.inv, comp_zero]
      exact Cofan.IsColimit.hom_ext hc _ _ fun j => by rw [h j, comp_zero]
    have := hT j
    have := isIso_of_hom_simple hj
    have hs : (inv (c.inj j ≫ e.inv ≫ f) ≫ c.inj j ≫ e.inv) ≫ f = 𝟙 S := by simp
    have : Module.Finite k (𝟙_ A ⟶ 𝟙_ A) := h.2.2.2
    exact Module.Finite.of_injective
      (Linear.rightComp k (𝟙_ A) (inv (c.inj j ≫ e.inv ≫ f) ≫ c.inj j ≫ e.inv))
      fun a b hab => by simpa [hs] using congrArg (· ≫ f) hab

/-- The morphisms between two compact objects form a finite-dimensional space. -/
theorem finite_hom (h : IsPrMultifusion k A) {X Y : A} (hX : IsFinitelyPresentable.{u} X)
    (hY : IsFinitelyPresentable.{u} Y) : Module.Finite k (X ⟶ Y) := by
  have := h.1.monoidalPreadditiveB
  have := h.1.monoidalLinear
  obtain ⟨_⟩ := ((isFinitelyPresentable_tfae h X).out 0 3).1 hX
  have hZ : IsFinitelyPresentable.{u} (Y ⊗ Xᘁ) :=
    (isMonoidal_compact h).prop_tensor Y Xᘁ hY
      (((isFinitelyPresentable_tfae h _).out 0 1).2 (isCompactProjective_of_exactPairing h X Xᘁ).2)
  obtain ⟨n, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := ((isFinitelyPresentable_tfae h _).out 0 2).1 hZ
  have (j : Fin n) : Module.Finite k (𝟙_ A ⟶ T j) := have := hT j; finite_hom_unit_simple h _
  let φ : (X ⟶ Y) →ₗ[k] (∀ j, 𝟙_ A ⟶ T j) :=
    { toFun := fun f j => tensorRightHomEquiv (𝟙_ A) X Xᘁ Y ((λ_ X).hom ≫ f) ≫ e.hom ≫ b.π j
      map_add' := fun f g => by
        funext j
        simp [tensorRightHomEquiv, MonoidalPreadditive.add_whiskerRight]
      map_smul' := fun r f => by
        funext j
        simp [tensorRightHomEquiv, MonoidalLinear.smul_whiskerRight] }
  refine Module.Finite.of_injective φ fun f g hfg => ?_
  have h₁ : tensorRightHomEquiv (𝟙_ A) X Xᘁ Y ((λ_ X).hom ≫ f) ≫ e.hom =
      tensorRightHomEquiv (𝟙_ A) X Xᘁ Y ((λ_ X).hom ≫ g) ≫ e.hom :=
    hb.isLimit.hom_ext fun ⟨j⟩ =>
      (Category.assoc _ _ _).trans ((congrFun hfg j).trans (Category.assoc _ _ _).symm)
  exact (cancel_epi (λ_ X).hom).1 ((tensorRightHomEquiv (𝟙_ A) X Xᘁ Y).injective
    ((cancel_mono e.hom).1 h₁))

/-- Every object of the category of compact objects has both duals. -/
theorem nonempty_rigidCategory_compact (h : IsPrMultifusion k A)
    [(ObjectProperty.isFinitelyPresentable.{u} A).IsMonoidal] :
    Nonempty (RigidCategory (ObjectProperty.isFinitelyPresentable.{u} A).FullSubcategory) := by
  let I := (ObjectProperty.isFinitelyPresentable.{u} A).ι
  have hr (X : (ObjectProperty.isFinitelyPresentable.{u} A).FullSubcategory) :
      Nonempty (HasRightDual X) := by
    obtain ⟨_⟩ := ((isFinitelyPresentable_tfae h X.obj).out 0 3).1 X.property
    let Y : (ObjectProperty.isFinitelyPresentable.{u} A).FullSubcategory :=
      ⟨X.objᘁ, ((isFinitelyPresentable_tfae h _).out 0 1).2
        (isCompactProjective_of_exactPairing h X.obj X.objᘁ).2⟩
    let _ : ExactPairing (I.obj X) (I.obj Y) := (HasRightDual.exact : ExactPairing X.obj X.objᘁ)
    exact ⟨{ rightDual := Y, exact := .ofFullyFaithful I X Y }⟩
  have hl (X : (ObjectProperty.isFinitelyPresentable.{u} A).FullSubcategory) :
      Nonempty (HasLeftDual X) := by
    obtain ⟨_⟩ := ((isFinitelyPresentable_tfae h X.obj).out 0 4).1 X.property
    let Y : (ObjectProperty.isFinitelyPresentable.{u} A).FullSubcategory :=
      ⟨ᘁX.obj, ((isFinitelyPresentable_tfae h _).out 0 1).2
        (isCompactProjective_of_exactPairing h (ᘁX.obj) X.obj).1⟩
    let _ : ExactPairing (I.obj Y) (I.obj X) := (HasLeftDual.exact : ExactPairing (ᘁX.obj) X.obj)
    exact ⟨{ leftDual := Y, exact := .ofFullyFaithful I Y X }⟩
  exact ⟨{ rightDual := fun X => (hr X).some, leftDual := fun X => (hl X).some }⟩

/-- **The compact objects of a multifusion category in the presentable setting form a multifusion
category.** -/
theorem isMultifusion_compact (h : IsPrMultifusion k A)
    [(ObjectProperty.isFinitelyPresentable.{u} A).IsMonoidal] :
    TensorCat.IsMultifusion k (ObjectProperty.isFinitelyPresentable.{u} A).FullSubcategory := by
  have hE := h.1.hasEnoughCompactProjectives
  have := h.1.monoidalPreadditiveB
  have := h.1.monoidalLinear
  have hss : TensorCat.IsSemisimple (ObjectProperty.isFinitelyPresentable.{u} A).FullSubcategory :=
    isSemisimple_compact hE h.2.1
  exact
    { isFiniteAbelian_compact hE h.2.1 h.2.2.1 fun _ _ => finite_hom h, hss with
      rigid := nonempty_rigidCategory_compact h
      monoidalPreadditiveB := inferInstance
      monoidalLinear := inferInstance }

end Checks.PrFusion
