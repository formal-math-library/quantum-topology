import Canon.Lemmas.Algebra.Homology.BifunctorSplit
import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.Fibrant
import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.ComplexFunctor
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Localization.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# Internal Homs of complexes and exact sequences

Let `I` be a K-injective complex of injective objects. The internal Hom of complexes to `I` takes
degreewise split sequences to short exact ones, if tensor products of complexes respect
quasi-isomorphisms.

## Main results

* `CochainComplex.shortExact_internalHom`
-/

open CategoryTheory Limits Opposite MonoidalCategory ZeroObject

namespace HomologicalComplex

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasZeroObject C] {I : Type*} [AddMonoid I] [DecidableEq I] {c : ComplexShape I} [c.TensorSigns]
  [∀ X₁ X₂ : GradedObject I C, GradedObject.HasTensor X₁ X₂]
  [∀ X₁ X₂ X₃ : GradedObject I C, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject I C, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ X₁ X₂ X₃ X₄ : GradedObject I C, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]

/-- The tensor product of complexes is additive. -/
instance : MonoidalPreadditive (HomologicalComplex C c) := by
  have h₁ (K : HomologicalComplex C c) {L M : HomologicalComplex C c} (f : L ⟶ M) (p q n : I)
      (h : p + q = n) :
      ιTensorObj K L p q n h ≫ (K ◁ f).f n = K.X p ◁ f.f q ≫ ιTensorObj K M p q n h :=
    (ι_mapBifunctorMap _ _ _ _ _ _ _ _).trans (by simp)
  have h₂ {K L : HomologicalComplex C c} (f : K ⟶ L) (M : HomologicalComplex C c) (p q n : I)
      (h : p + q = n) :
      ιTensorObj K M p q n h ≫ (f ▷ M).f n = f.f p ▷ M.X q ≫ ιTensorObj L M p q n h :=
    (ι_mapBifunctorMap _ _ _ _ _ _ _ _).trans (by simp)
  constructor
  · exact hom_ext _ _ fun n ↦ mapBifunctor.hom_ext fun p q h ↦ (h₁ _ _ p q n h).trans (by simp)
  · exact hom_ext _ _ fun n ↦ mapBifunctor.hom_ext fun p q h ↦ (h₂ _ _ p q n h).trans (by simp)
  · refine fun f g ↦ hom_ext _ _ fun n ↦ mapBifunctor.hom_ext fun p q h ↦
      (h₁ _ _ p q n h).trans ?_
    rw [add_f_apply, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, ← h₁, ← h₁,
      add_f_apply, Preadditive.comp_add]
  · refine fun f g ↦ hom_ext _ _ fun n ↦ mapBifunctor.hom_ext fun p q h ↦
      (h₂ _ _ p q n h).trans ?_
    rw [add_f_apply, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, ← h₂, ← h₂,
      add_f_apply, Preadditive.comp_add]

end HomologicalComplex

namespace CategoryTheory.MonoidalClosed

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalClosed C]

/-- Internal Homs to a fixed object are additive. -/
instance (X : C) : (internalHom.flip.obj X).Additive where
  map_add {K L f g} := by
    change (pre (f.unop + g.unop)).app X = (pre f.unop).app X + (pre g.unop).app X
    apply uncurry_injective
    have h {A B : C} (u v : A ⟶ B ⟶[C] X) : uncurry (u + v) = uncurry u + uncurry v := by
      simp [uncurry_eq, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp]
    rw [h, uncurry_pre, uncurry_pre, uncurry_pre, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp]

end CategoryTheory.MonoidalClosed

namespace CochainComplex

variable {C : Type*} [Category* C] [Abelian C]

/-- A morphism of complexes is an epimorphism if all morphisms from acyclic complexes to its target
factor through it. -/
theorem epi_of_acyclic {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (h : ∀ (N : CochainComplex C ℤ) (a : N ⟶ L), N.Acyclic → ∃ b, b ≫ f = a) : Epi f := by
  let M := L⟦(-1 : ℤ)⟧
  let e : M⟦(1 : ℤ)⟧ ≅ L := (shiftFunctorCompIsoId _ (-1 : ℤ) 1 (neg_add_cancel 1)).app L
  have : Epi (mappingCone.triangleRotateShortComplex (𝟙 M)).g :=
    HomologicalComplex.epi_of_epi_f _ fun n ↦
      (mappingCone.triangleRotateShortComplexSplitting (𝟙 M) n).isSplitEpi_g.epi
  obtain ⟨b, hb⟩ := h _ ((mappingCone.triangleRotateShortComplex (𝟙 M)).g ≫ e.hom)
    (acyclic_mappingCone_id M)
  have : Epi (b ≫ f) := hb ▸ epi_comp' this (IsIso.epi_of_iso e.hom)
  exact epi_of_epi b f

variable [MonoidalCategory C] [MonoidalPreadditive C] [HasColimitsOfSize.{0, 0} C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} ((curriedTensor C).obj X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} ((curriedTensor C).flip.obj X)]

/-- Tensor products take degreewise split sequences to short exact ones. -/
theorem shortExact_tensorRight {S : ShortComplex (CochainComplex C ℤ)}
    (σ : ∀ p, (S.map (HomologicalComplex.eval _ _ p)).Splitting) (N : CochainComplex C ℤ) :
    (S.map (tensorRight N)).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    (HomologicalComplex.mapBifunctorSplitting₁ (ComplexShape.up ℤ) (curriedTensor C) S N σ
      n).shortExact

variable [(HomologicalComplex.quasiIso C (ComplexShape.up ℤ)).IsMonoidal]

/-- Tensor products with acyclic complexes are acyclic. -/
theorem acyclic_tensor (K : CochainComplex C ℤ) {N : CochainComplex C ℤ} (hN : N.Acyclic) :
    (K ⊗ N).Acyclic := fun n ↦ by
  have h := MorphismProperty.whiskerLeft_mem (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) K
    (0 : N ⟶ N) (quasiIso_of_acyclic _ hN hN)
  rw [MonoidalPreadditive.whiskerLeft_zero] at h
  have : QuasiIso (0 : K ⊗ N ⟶ K ⊗ N) := h
  exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
    (IsZero.of_epi_eq_zero _ (HomologicalComplex.homologyMap_zero (K ⊗ N) (K ⊗ N) n))

/-- Internal Homs to a fibrant complex take degreewise split sequences to short exact ones. -/
theorem shortExact_internalHom [MonoidalClosed (CochainComplex C ℤ)]
    {S : ShortComplex (CochainComplex C ℤ)}
    (σ : ∀ p, (S.map (HomologicalComplex.eval _ _ p)).Splitting) (I : CochainComplex C ℤ)
    [I.IsKInjective] (hI : ∀ n, Injective (I.X n)) :
    (S.op.map (MonoidalClosed.internalHom.flip.obj I)).ShortExact := by
  let e {N : CochainComplex C ℤ} (A : CochainComplex C ℤ) : (A ⊗ N ⟶ I) ≃ (N ⟶ (ihom A).obj I) :=
    (ihom.adjunction A).homEquiv N I
  have he {N A B : CochainComplex C ℤ} (a : A ⊗ N ⟶ I) (b : B ⟶ A) :
      e A a ≫ (MonoidalClosed.pre b).app I = e B (b ▷ N ≫ a) :=
    MonoidalClosed.curry_pre_app b a
  have hS := shortExact_tensorRight σ
  have : Mono (S.op.map (MonoidalClosed.internalHom.flip.obj I)).f := ⟨fun {N} a b h ↦ by
    have : Epi (S.g ▷ N) := (hS N).epi_g
    obtain ⟨a, rfl⟩ := (e S.X₃).surjective a
    obtain ⟨b, rfl⟩ := (e S.X₃).surjective b
    exact congrArg _ ((cancel_epi (S.g ▷ N)).1
      ((e S.X₂).injective ((he _ _).symm.trans (h.trans (he _ _)))))⟩
  have : Epi (S.op.map (MonoidalClosed.internalHom.flip.obj I)).g := by
    refine epi_of_acyclic _ fun N a hN ↦ ?_
    obtain ⟨a, rfl⟩ := (e S.X₁).surjective a
    have := rlp_of_isKInjective I hI (S.f ▷ N)
      ⟨(hS N).mono_f, quasiIso_of_acyclic _ (acyclic_tensor _ hN) (acyclic_tensor _ hN)⟩
    have sq : CommSq a (S.f ▷ N) (0 : I ⟶ 0) 0 := ⟨by simp⟩
    exact ⟨e S.X₂ sq.lift, (he _ _).trans (congrArg _ sq.fac_left)⟩
  refine .mk' ((ShortComplex.exact_iff_exact_up_to_refinements _).2 fun N a ha ↦ ?_)
    inferInstance inferInstance
  have := (hS N).epi_g
  obtain ⟨a, rfl⟩ := (e S.X₂).surjective a
  have h₀ : e S.X₁ (0 : S.X₁ ⊗ N ⟶ I) = 0 := by
    have := MonoidalClosed.curry_natural_left (0 : N ⟶ N) (0 : S.X₁ ⊗ N ⟶ I)
    rwa [comp_zero, zero_comp] at this
  have h : S.f ▷ N ≫ a = 0 := (e S.X₁).injective ((he _ _).symm.trans (ha.trans h₀.symm))
  exact ⟨N, 𝟙 N, inferInstance, e S.X₃ ((hS N).exact.desc a h), (Category.id_comp _).trans
    ((he _ _).trans (congrArg _ ((hS N).exact.g_desc _ h))).symm⟩

end CochainComplex
