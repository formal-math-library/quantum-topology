/-
Fusion categories in the presentable setting are the ind-completions of fusion categories.
-/
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.Checks.PrTensorValues.CompactFusion
import Canon.Lemmas.Checks.PrTensorValues.FiniteSemisimple
import Canon.Lemmas.TensorCat.SimpleUnit

/-!
# Fusion categories in the presentable setting as ind-completions

A tensor category in the presentable setting is multifusion exactly when it is the ind-completion of
a multifusion category, along a monoidal functor, and likewise for fusion categories. Over an
algebraically closed field these are the fusion categories in which the endomorphisms of the unit
object are the scalars.

## Main statements

* `Checks.PrFusion.isPrMultifusion_iff_isIndCompletion`: multifusion categories.
* `Checks.PrFusion.isPrFusion_iff_isIndCompletion`: fusion categories.
* `Checks.PrFusion.isPrFusion_iff_isIndCompletion_of_isAlgClosed`: fusion categories over an
  algebraically closed field.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Remark 2.28.
-/

universe u

open CategoryTheory Limits MonoidalCategory Opposite PrTensor PrTensorLemmas

namespace Checks.PrFusion

variable {k : Type u} [Field k] {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A]

/-- An ind-completion of a multifusion category, along a monoidal functor, is a multifusion category
in the presentable setting. -/
theorem isPrMultifusion_of_isIndCompletion (hA : IsPrTensor k A) {A₀ : Type (u + 1)}
    [Category.{u} A₀] [Preadditive A₀] [Linear k A₀] [MonoidalCategory A₀]
    [TensorCat.IsMultifusion k A₀] (I : A₀ ⥤ A) [I.Monoidal] [I.Additive] [I.Linear k]
    (hI : IsIndCompletion I) : IsPrMultifusion k A := by
  have := hasColimits_of_isLocallyPresentable hA.locallyPresentable
  have := hA.monoidalPreadditiveB
  have := hI.full
  have := hI.faithful
  obtain ⟨hE, hS, hn, -⟩ := (isFiniteSemisimple_iff_isDirectSumOfSimples k A).1
    ⟨A₀, inferInstance, inferInstance, inferInstance, I, inferInstance, inferInstance,
      inferInstance, inferInstance, hI⟩
  have hss (X : A₀) := TensorCat.IsSemisimple.isSemisimpleObject X
  have hK : HasKernels A₀ := by
    obtain ⟨a, ha⟩ := TensorCat.IsLocallyFinite.abelian (k := k) (C := A₀)
    subst ha
    infer_instance
  have hd (Y : A) : ∃ (J : Type u) (_ : SmallCategory J) (F : J ⥤ A₀) (c : Cocone (F ⋙ I)),
      Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ Y) := by
    obtain ⟨J, _, _, F, c, h⟩ := hI.exists_isColimit Y
    exact ⟨J, _, F, c, h⟩
  obtain ⟨n, T, -, hall⟩ := TensorCat.IsMultifusion.finite_simples (k := k) (C := A₀)
  obtain ⟨_⟩ := TensorCat.IsMultitensor.rigid (k := k) (C := A₀)
  let G (i : ULift.{u} (Fin n)) : A := I.obj (T i.down)
  have hG : (ObjectProperty.ofObj G).colimitsClosure (fun J : Cat.{u, u} => (J : Type u)) = ⊤ := by
    refine top_unique fun X _ => ?_
    obtain ⟨J, S, c, hS, ⟨hc⟩, ⟨e⟩⟩ := hS X
    have := isClosedUnderColimitsOfShape_colimitsClosure G (Discrete J)
    have hJ (j : J) : (ObjectProperty.ofObj G).colimitsClosure
        (fun J : Cat.{u, u} => (J : Type u)) (S j) := by
      have := hS j
      obtain ⟨S', hS', ⟨e₁⟩⟩ := exists_simple_iso_obj I hss hd (S j)
      obtain ⟨i, ⟨e₂⟩⟩ := hall S' hS'
      exact ObjectProperty.prop_of_iso _ (e₁ ≪≫ I.mapIso e₂).symm
        (ObjectProperty.le_colimitsClosure _ _ _ (ObjectProperty.ofObj_apply G ⟨i⟩))
    exact ObjectProperty.prop_of_iso _ e.symm
      (ObjectProperty.prop_of_isColimit _ hc fun j => hJ j.as)
  refine ⟨{ hA with
      hasEnoughCompactProjectives := hE
      hasRightDual_of_isCompactProjective :=
        nonempty_hasRightDual_of_colimitsClosure_eq_top k G hG fun i =>
          let _ := Functor.Monoidal.mapExactPairing I (T i.down) (T i.down)ᘁ
          ⟨{ rightDual := I.obj (T i.down)ᘁ }⟩
      hasLeftDual_of_isCompactProjective :=
        nonempty_hasLeftDual_of_colimitsClosure_eq_top k G hG fun i =>
          let _ := Functor.Monoidal.mapExactPairing I (ᘁ(T i.down)) (T i.down)
          ⟨{ leftDual := I.obj (ᘁ(T i.down)) }⟩ }, hS, hn, ?_⟩
  have : Module.Finite k (𝟙_ A₀ ⟶ 𝟙_ A₀) := TensorCat.IsLocallyFinite.finite_hom _ _
  let e : I.obj (𝟙_ A₀) ≅ 𝟙_ A := (Functor.Monoidal.εIso I).symm
  exact Module.Finite.of_surjective ((Linear.homCongr k e e).toLinearMap ∘ₗ I.mapLinearMap k)
    ((Linear.homCongr k e e).surjective.comp I.map_surjective)

/-- **A tensor category in the presentable setting is multifusion exactly when it is the
ind-completion of a multifusion category, along a monoidal functor.** -/
theorem isPrMultifusion_iff_isIndCompletion (hA : IsPrTensor k A) :
    IsPrMultifusion k A ↔
      ∃ (A₀ : Type (u + 1)) (_ : Category.{u} A₀) (_ : Preadditive A₀) (_ : Linear k A₀)
        (_ : MonoidalCategory A₀) (I : A₀ ⥤ A) (_ : I.Monoidal) (_ : I.Additive),
        I.Linear k ∧ TensorCat.IsMultifusion k A₀ ∧ IsIndCompletion I := by
  constructor
  · intro h
    have := isMonoidal_compact h
    have := h.1.monoidalPreadditiveB
    exact ⟨(ObjectProperty.isFinitelyPresentable.{u} A).FullSubcategory, inferInstance,
      inferInstance, inferInstance, inferInstance, (ObjectProperty.isFinitelyPresentable.{u} A).ι,
      inferInstance, inferInstance, inferInstance, isMultifusion_compact h,
      isIndCompletion_compact h.1.hasEnoughCompactProjectives⟩
  · rintro ⟨A₀, _, _, _, _, I, _, _, _, _, hI⟩
    exact isPrMultifusion_of_isIndCompletion hA I hI

/-- The unit object of an ind-completion of a multifusion category is simple exactly when the unit
object of the multifusion category is. -/
theorem simple_unit_iff (hA : IsPrTensor k A) {A₀ : Type (u + 1)} [Category.{u} A₀]
    [Preadditive A₀] [Linear k A₀] [MonoidalCategory A₀] [TensorCat.IsMultifusion k A₀] (I : A₀ ⥤ A)
    [I.Monoidal] [I.Additive] (hI : IsIndCompletion I) : Simple (𝟙_ A) ↔ Simple (𝟙_ A₀) := by
  have := hasColimits_of_isLocallyPresentable hA.locallyPresentable
  have := hI.full
  have := hI.faithful
  have hss (X : A₀) := TensorCat.IsSemisimple.isSemisimpleObject X
  have hK : HasKernels A₀ := by
    obtain ⟨a, ha⟩ := TensorCat.IsLocallyFinite.abelian (k := k) (C := A₀)
    subst ha
    infer_instance
  have hd (Y : A) : ∃ (J : Type u) (_ : SmallCategory J) (F : J ⥤ A₀) (c : Cocone (F ⋙ I)),
      Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ Y) := by
    obtain ⟨J, _, _, F, c, h⟩ := hI.exists_isColimit Y
    exact ⟨J, _, F, c, h⟩
  constructor
  · intro _
    obtain ⟨S, _, ⟨e⟩⟩ := exists_simple_iso_obj I hss hd (𝟙_ A)
    exact Simple.of_iso (I.preimageIso ((Functor.Monoidal.εIso I).symm ≪≫ e))
  · intro _
    have := simple_obj_of_simple I hss hd (𝟙_ A₀)
    exact Simple.of_iso (Functor.Monoidal.εIso I)

/-- **A tensor category in the presentable setting is a fusion category exactly when it is the
ind-completion of a multifusion category with simple unit object, along a monoidal functor.** -/
theorem isPrFusion_iff_isIndCompletion (hA : IsPrTensor k A) :
    IsPrFusion k A ↔
      ∃ (A₀ : Type (u + 1)) (_ : Category.{u} A₀) (_ : Preadditive A₀) (_ : Linear k A₀)
        (_ : MonoidalCategory A₀) (I : A₀ ⥤ A) (_ : I.Monoidal) (_ : I.Additive),
        I.Linear k ∧ TensorCat.IsMultifusion k A₀ ∧ Simple (𝟙_ A₀) ∧ IsIndCompletion I := by
  constructor
  · rintro ⟨-, h, hs⟩
    obtain ⟨A₀, _, _, _, _, I, _, _, hl, _, hI⟩ := (isPrMultifusion_iff_isIndCompletion hA).1 h
    exact ⟨A₀, _, _, _, _, I, ‹_›, ‹_›, hl, ‹_›, (simple_unit_iff (k := k) hA I hI).1 hs, hI⟩
  · rintro ⟨A₀, _, _, _, _, I, _, _, _, _, hs, hI⟩
    exact ⟨hA, isPrMultifusion_of_isIndCompletion hA I hI, (simple_unit_iff hA I hI).2 hs⟩

/-- **Over an algebraically closed field the fusion categories in the presentable setting are the
ind-completions of fusion categories, along monoidal functors.** -/
theorem isPrFusion_iff_isIndCompletion_of_isAlgClosed [IsAlgClosed k] (hA : IsPrTensor k A) :
    IsPrFusion k A ↔
      ∃ (A₀ : Type (u + 1)) (_ : Category.{u} A₀) (_ : Preadditive A₀) (_ : Linear k A₀)
        (_ : MonoidalCategory A₀) (I : A₀ ⥤ A) (_ : I.Monoidal) (_ : I.Additive),
        I.Linear k ∧ TensorCat.IsFusion k A₀ ∧ IsIndCompletion I := by
  rw [isPrFusion_iff_isIndCompletion hA]
  constructor
  · rintro ⟨A₀, _, _, _, _, I, _, _, hl, hm, hs, hI⟩
    have hK : HasKernels A₀ := by
      obtain ⟨a, ha⟩ := TensorCat.IsLocallyFinite.abelian (k := k) (C := A₀)
      subst ha
      infer_instance
    have : FiniteDimensional k (𝟙_ A₀ ⟶ 𝟙_ A₀) := TensorCat.IsLocallyFinite.finite_hom _ _
    have : Nontrivial (End (𝟙_ A₀)) := nontrivial_of_ne _ _ (id_nonzero (𝟙_ A₀))
    refine ⟨A₀, _, _, _, _, I, ‹_›, ‹_›, hl,
      { hm with unit_end := ⟨RingHom.injective _, fun f => ?_⟩ }, hI⟩
    obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k f
    exact ⟨c, (Algebra.algebraMap_eq_smul_one c).trans hc⟩
  · rintro ⟨A₀, _, _, _, _, I, _, _, hl, _, hI⟩
    exact ⟨A₀, _, _, _, _, I, ‹_›, ‹_›, hl, inferInstance, TensorCat.IsFusion.simple_unit k A₀, hI⟩

end Checks.PrFusion
