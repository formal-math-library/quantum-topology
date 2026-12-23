import Canon.AlgebraicGeometry.RanSpace.Crystal.BaseChange

/-!
# Base change of module categories along the identity

The base change of a module category `ℳ` over `𝒞` along the identity of `𝒞` is `ℳ`, and every base
change along the identity is an equivalence.
-/

universe v₁ u₁ v u

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace ComplementaryLemmas.ModuleAction

open AlgebraicGeometry MonoidalLeftAction

variable {𝒞 : Type u₁} {ℳ ℳ' : Type u} [Category.{v₁} 𝒞] [MonoidalCategory 𝒞] [Category.{v} ℳ]
  [Category.{v} ℳ']

variable {A : MonoidalLeftAction 𝒞 ℳ} {A' : MonoidalLeftAction 𝒞 ℳ'}

/-- The base change of `ℳ` along the identity of `𝒞` is `ℳ`. -/
theorem isBaseChange_id (hA : IsCocomplete A) :
    IsBaseChange (𝟭 𝒞) A A (𝟭 ℳ) (Iso.refl _) where
  toIsLinear := isLinear_id A
  isCocomplete := hA
  exists_extension B hB H h hH := by
    refine ⟨H, h, H.leftUnitor, hH, fun M c => ?_⟩
    let _ := B
    change M ⊴ₗ 𝟙 _ ≫ (lineator h M c).hom = ((lineator h M c).hom ≫ H.map (𝟙 _)) ≫ 𝟙 _
    rw [actionHomRight_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
      Category.comp_id]
  existsUnique_map B hB H K h k hH hK σ hσ := by
    let _ := B
    refine ⟨{ app c := σ.app c, naturality _ _ g := σ.naturality g }, ⟨fun M c => ?_, rfl⟩, ?_⟩
    · have h1 : M ⊴ₗ σ.app c ≫ (lineator k M c).hom ≫ K.map (𝟙 _) =
        ((lineator h M c).hom ≫ H.map (𝟙 _)) ≫ σ.app (M ⊙ₗ c) := hσ M c
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
        Category.comp_id] at h1
      exact h1
    · rintro τ ⟨-, rfl⟩
      rfl

variable {F : ℳ ⥤ ℳ'} {e : (𝟭 𝒞).prod F ⋙ leftActionFunctor A' ≅ leftActionFunctor A ⋙ F}

theorem isLinearMap_id {H : ℳ ⥤ ℳ'}
    (h : (𝟭 𝒞).prod H ⋙ leftActionFunctor A' ≅ leftActionFunctor A ⋙ H) :
    IsLinearMap h h (𝟙 H) := fun M c => by
  change M ⊴ₗ 𝟙 _ ≫ (lineator h M c).hom = (lineator h M c).hom ≫ 𝟙 _
  rw [actionHomRight_id, Category.id_comp, Category.comp_id]

theorem IsLinearMap.comp {H K L : ℳ ⥤ ℳ'}
    {h : (𝟭 𝒞).prod H ⋙ leftActionFunctor A' ≅ leftActionFunctor A ⋙ H}
    {k : (𝟭 𝒞).prod K ⋙ leftActionFunctor A' ≅ leftActionFunctor A ⋙ K}
    {l : (𝟭 𝒞).prod L ⋙ leftActionFunctor A' ≅ leftActionFunctor A ⋙ L} {σ : H ⟶ K} {τ : K ⟶ L}
    (hσ : IsLinearMap h k σ) (hτ : IsLinearMap k l τ) : IsLinearMap h l (σ ≫ τ) := fun M c => by
  have h1 : M ⊴ₗ σ.app c ≫ (lineator k M c).hom = (lineator h M c).hom ≫ σ.app (M ⊙ₗ c) := hσ M c
  have h2 : M ⊴ₗ τ.app c ≫ (lineator l M c).hom = (lineator k M c).hom ≫ τ.app (M ⊙ₗ c) := hτ M c
  change M ⊴ₗ (σ.app c ≫ τ.app c) ≫ (lineator l M c).hom =
    (lineator h M c).hom ≫ σ.app (M ⊙ₗ c) ≫ τ.app (M ⊙ₗ c)
  rw [actionHomRight_comp, Category.assoc, h2, reassoc_of% h1]

theorem IsLinearMap.inv {H K : ℳ ⥤ ℳ'}
    {h : (𝟭 𝒞).prod H ⋙ leftActionFunctor A' ≅ leftActionFunctor A ⋙ H}
    {k : (𝟭 𝒞).prod K ⋙ leftActionFunctor A' ≅ leftActionFunctor A ⋙ K} {τ : H ≅ K}
    (hτ : IsLinearMap h k τ.hom) : IsLinearMap k h τ.inv := fun M c => by
  have h1 : M ⊴ₗ τ.hom.app c ≫ (lineator k M c).hom = (lineator h M c).hom ≫ τ.hom.app (M ⊙ₗ c) :=
    hτ M c
  change M ⊴ₗ τ.inv.app c ≫ (lineator h M c).hom = (lineator k M c).hom ≫ τ.inv.app (M ⊙ₗ c)
  rw [← cancel_mono (τ.hom.app (M ⊙ₗ c)), Category.assoc, ← h1, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id, ← actionHomRight_comp_assoc, Iso.inv_hom_id_app,
    actionHomRight_id, Category.id_comp]

/-- Linear functors out of a base change that become isomorphic after composition with `F` are
isomorphic. -/
theorem IsBaseChange.exists_iso {𝒩 : Type u} [Category.{v} 𝒩] {B : MonoidalLeftAction 𝒞 𝒩}
    (hF : IsBaseChange (𝟭 𝒞) A A' F e) (hB : IsCocomplete B) {H K : ℳ' ⥤ 𝒩}
    {h : (𝟭 𝒞).prod H ⋙ leftActionFunctor B ≅ leftActionFunctor A' ⋙ H}
    {k : (𝟭 𝒞).prod K ⋙ leftActionFunctor B ≅ leftActionFunctor A' ⋙ K}
    (hH : IsLinear (𝟭 𝒞) A' B H h) (hK : IsLinear (𝟭 𝒞) A' B K k) (s : F ⋙ H ≅ F ⋙ K)
    (hs : IsLinearMap (G := 𝟭 𝒞) (compLineator (G := 𝟭 𝒞) (G' := 𝟭 𝒞) e h)
      (compLineator (G := 𝟭 𝒞) (G' := 𝟭 𝒞) e k) s.hom) :
    Nonempty (H ≅ K) := by
  obtain ⟨τ, ⟨hτ, hτs⟩, -⟩ := hF.existsUnique_map B hB h k hH hK s.hom hs
  obtain ⟨τ', ⟨hτ', hτs'⟩, -⟩ := hF.existsUnique_map B hB k h hK hH s.inv hs.inv
  exact ⟨τ, τ', (hF.existsUnique_map B hB h h hH hH (𝟙 _) (isLinearMap_id _)).unique
      ⟨hτ.comp hτ', by rw [Functor.whiskerLeft_comp, hτs, hτs', Iso.hom_inv_id]⟩
      ⟨isLinearMap_id h, rfl⟩,
    (hF.existsUnique_map B hB k k hK hK (𝟙 _) (isLinearMap_id _)).unique
      ⟨hτ'.comp hτ, by rw [Functor.whiskerLeft_comp, hτs, hτs', Iso.inv_hom_id]⟩
      ⟨isLinearMap_id k, rfl⟩⟩

/-- Base change along the identity of `𝒞` is an equivalence. -/
theorem IsBaseChange.isEquivalence (hA : IsCocomplete A) (h : IsBaseChange (𝟭 𝒞) A A' F e) :
    F.IsEquivalence := by
  obtain ⟨H, k, t, hH, ht⟩ := h.exists_extension A hA (𝟭 ℳ) (Iso.refl _) (isLinear_id A)
  obtain ⟨τ⟩ := h.exists_iso h.isCocomplete (hH.comp h.toIsLinear) (isLinear_id A')
    (Functor.isoWhiskerRight t F)
    fun M c => by
      have h1 : M ⊴ₗ t.hom.app c ≫ 𝟙 _ =
        ((lineator k M (F.obj c)).hom ≫ H.map (lineator e M c).hom) ≫ t.hom.app (M ⊙ₗ c) := ht M c
      have h2 : M ⊴ₗ F.map (t.hom.app c) ≫ (lineator e M c).hom =
        (lineator e M (H.obj (F.obj c))).hom ≫ F.map (M ⊴ₗ t.hom.app c) :=
        lineator_naturality_right e M (t.hom.app c)
      change M ⊴ₗ F.map (t.hom.app c) ≫ 𝟙 _ ≫ (lineator e M c).hom =
        (((lineator e M (H.obj (F.obj c))).hom ≫ F.map (lineator k M (F.obj c)).hom) ≫
          F.map (H.map (lineator e M c).hom)) ≫ F.map (t.hom.app (M ⊙ₗ c))
      rw [Category.comp_id] at h1
      rw [Category.id_comp, h2, h1, F.map_comp, F.map_comp, Category.assoc, Category.assoc,
        Category.assoc]
  exact (CategoryTheory.Equivalence.mk F H t.symm τ).isEquivalence_functor

end ComplementaryLemmas.ModuleAction
