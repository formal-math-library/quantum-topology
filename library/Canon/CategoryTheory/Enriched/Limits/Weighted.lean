import Canon.CategoryTheory.Enriched.FunctorCategory
import Canon.CategoryTheory.Enriched.Tensored
import Mathlib.CategoryTheory.Enriched.Limits.HasConicalLimits

universe w u u₁ u₂ u₃ v₁ v₂

namespace CategoryTheory.Enriched

open MonoidalCategory Opposite

attribute [local instance] MonoidalClosed.enrichedCategorySelf

section Weighted

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  {D : Type u₂} [EnrichedCategory V D] {M : Type u₁} [EnrichedCategory V M]

structure WeightedCone (W : EnrichedFunctor V D V) (F : EnrichedFunctor V D M) where
  pt : M
  π (d : D) : W.obj d ⟶ (pt ⟶[V] F.obj d)
  naturality (d d' : D) : MonoidalClosed.uncurry (W.map d d') ≫ π d' =
    (π d ⊗ₘ F.map d d') ≫ eComp V pt (F.obj d) (F.obj d')

def WeightedCone.IsLimit {W : EnrichedFunctor V D V} {F : EnrichedFunctor V D M}
    (c : WeightedCone W F) : Prop :=
  ∀ (A : V) (m : M) (μ : ∀ d : D, A ⊗ W.obj d ⟶ (m ⟶[V] F.obj d)),
    (∀ d d' : D, (α_ A (W.obj d) (d ⟶[V] d')).hom ≫ A ◁ MonoidalClosed.uncurry (W.map d d') ≫
      μ d' = (μ d ⊗ₘ F.map d d') ≫ eComp V m (F.obj d) (F.obj d')) →
    ∃! g : A ⟶ (m ⟶[V] c.pt), ∀ d : D, (g ⊗ₘ c.π d) ≫ eComp V m c.pt (F.obj d) = μ d

class HasWeightedLimit (W : EnrichedFunctor V D V) (F : EnrichedFunctor V D M) : Prop where
  exists_isLimit : ∃ c : WeightedCone W F, c.IsLimit

noncomputable abbrev weightedLimit (W : EnrichedFunctor V D V) (F : EnrichedFunctor V D M)
    [h : HasWeightedLimit W F] : M :=
  h.exists_isLimit.choose.pt

variable [BraidedCategory V]

structure WeightedCocone (W : EnrichedFunctor V Dᵒᵖ V) (F : EnrichedFunctor V D M) where
  pt : M
  ι (d : D) : W.obj (op d) ⟶ (F.obj d ⟶[V] pt)
  naturality (d d' : D) : (β_ (W.obj (op d')) (d ⟶[V] d')).inv ≫
      MonoidalClosed.uncurry (W.map (op d') (op d)) ≫ ι d =
    (F.map d d' ⊗ₘ ι d') ≫ eComp V (F.obj d) (F.obj d') pt

def WeightedCocone.IsColimit {W : EnrichedFunctor V Dᵒᵖ V} {F : EnrichedFunctor V D M}
    (c : WeightedCocone W F) : Prop :=
  ∀ (A : V) (m : M) (ν : ∀ d : D, W.obj (op d) ⊗ A ⟶ (F.obj d ⟶[V] m)),
    (∀ d d' : D, (α_ (d ⟶[V] d') (W.obj (op d')) A).inv ≫
        ((β_ (W.obj (op d')) (d ⟶[V] d')).inv ≫
          MonoidalClosed.uncurry (W.map (op d') (op d))) ▷ A ≫ ν d =
      (F.map d d' ⊗ₘ ν d') ≫ eComp V (F.obj d) (F.obj d') m) →
    ∃! g : A ⟶ (c.pt ⟶[V] m), ∀ d : D, (c.ι d ⊗ₘ g) ≫ eComp V (F.obj d) c.pt m = ν d

class HasWeightedColimit (W : EnrichedFunctor V Dᵒᵖ V) (F : EnrichedFunctor V D M) : Prop where
  exists_isColimit : ∃ c : WeightedCocone W F, c.IsColimit

noncomputable abbrev weightedColimit (W : EnrichedFunctor V Dᵒᵖ V) (F : EnrichedFunctor V D M)
    [h : HasWeightedColimit W F] : M :=
  h.exists_isColimit.choose.pt

scoped notation "{" W ", " F "}ᵥ" => weightedLimit W F

scoped infixr:70 " ⋆ᵥ " => weightedColimit

end Weighted

abbrev HasConicalColimit (V : Type u) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
    {C : Type u₁} [Category.{v₁} C] [EnrichedOrdinaryCategory V C] {J : Type u₂}
    [Category.{v₂} J] (F : J ⥤ C) : Prop :=
  HasConicalLimit V F.op

section Complete

variable (V : Type u) [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  (M : Type u₁) [EnrichedCategory V M]

class HasWeightedLimits : Prop where
  hasWeightedLimit (D : Type w) [EnrichedCategory V D] (W : EnrichedFunctor V D V)
    (F : EnrichedFunctor V D M) : HasWeightedLimit W F

class HasWeightedColimits [BraidedCategory V] : Prop where
  hasWeightedColimit (D : Type w) [EnrichedCategory V D] (W : EnrichedFunctor V Dᵒᵖ V)
    (F : EnrichedFunctor V D M) : HasWeightedColimit W F

end Complete

section Bicomplete

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] {M : Type u₁} [EnrichedCategory V M]

def IsCotensor (v : V) (m c : M) (e : v ⟶ (c ⟶[V] m)) : Prop :=
  ∀ (A : V) (x : M) (μ : A ⊗ v ⟶ (x ⟶[V] m)),
    ∃! g : A ⟶ (x ⟶[V] c), (g ⊗ₘ e) ≫ eComp V x c m = μ

def IsTensor (v : V) (m t : M) (e : v ⟶ (m ⟶[V] t)) : Prop :=
  ∀ (A : V) (x : M) (μ : v ⊗ A ⟶ (m ⟶[V] x)),
    ∃! g : A ⟶ (t ⟶[V] x), (e ⊗ₘ g) ≫ eComp V m t x = μ

variable (V M) in
class Bicomplete : Prop where
  cotensored (v : V) (m : M) : ∃ (c : M) (e : v ⟶ (c ⟶[V] m)), IsCotensor v m c e
  tensored (v : V) (m : M) : ∃ (t : M) (e : v ⟶ (m ⟶[V] t)), IsTensor v m t e
  hasLimits : Limits.HasLimits (ForgetEnrichment V M)
  hasColimits : Limits.HasColimits (ForgetEnrichment V M)

end Bicomplete

section Comparison

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  {M : Type u₁} [EnrichedCategory V M]

theorem isTensor_iff_isIso_tensorComparison {v : V} {m t : M} (e : v ⟶ (m ⟶[V] t)) :
    IsTensor v m t e ↔ ∀ n : M, IsIso (tensorComparison V e n) := by
  have key : ∀ {A : V} {n : M} (g : A ⟶ (t ⟶[V] n)),
      g ≫ tensorComparison V e n = MonoidalClosed.curry ((e ⊗ₘ g) ≫ eComp V m t n) := by
    intro A n g
    rw [tensorComparison, ← MonoidalClosed.curry_natural_left, tensorHom_def', Category.assoc]
  simp only [isIso_iff_yoneda_map_bijective, Function.bijective_iff_existsUnique, key]
  constructor
  · intro h n A ψ
    simpa only [MonoidalClosed.curry_eq_iff] using h A n (MonoidalClosed.uncurry ψ)
  · intro h A n μ
    simpa only [MonoidalClosed.curry_injective.eq_iff] using h n A (MonoidalClosed.curry μ)

theorem isCotensor_iff_isIso_cotensorComparison [SymmetricCategory V] {v : V} {n p : M}
    (e : v ⟶ (p ⟶[V] n)) :
    IsCotensor v n p e ↔ ∀ m : M, IsIso (cotensorComparison V e m) := by
  have key : ∀ {A : V} {m : M} (g : A ⟶ (m ⟶[V] p)),
      g ≫ cotensorComparison V e m =
        MonoidalClosed.curry ((β_ v A).hom ≫ (g ⊗ₘ e) ≫ eComp V m p n) := by
    intro A m g
    rw [cotensorComparison, ← MonoidalClosed.curry_natural_left,
      BraidedCategory.braiding_naturality_right_assoc, tensorHom_def, Category.assoc]
  simp only [isIso_iff_yoneda_map_bijective, Function.bijective_iff_existsUnique, key]
  constructor
  · intro h m A ψ
    simpa only [MonoidalClosed.curry_eq_iff, Iso.eq_inv_comp] using
      h A m ((β_ v A).inv ≫ MonoidalClosed.uncurry ψ)
  · intro h A m μ
    simpa only [MonoidalClosed.curry_injective.eq_iff, Iso.cancel_iso_hom_left] using
      h m A (MonoidalClosed.curry ((β_ v A).hom ≫ μ))

end Comparison

section Copower

open Category

variable (V : Type u) [Category.{w} V] [MonoidalCategory V] {K : Type u₁} [Category.{v₁} K]
  [EnrichedOrdinaryCategory V K]
  (ht : ∀ (v : V) (m : K), ∃ (t : K) (e : v ⟶ (m ⟶[V] t)), IsTensor v m t e)

noncomputable def copowerObj (v : V) (m : K) : K := (ht v m).choose

noncomputable def copowerUnit (v : V) (m : K) : v ⟶ (m ⟶[V] copowerObj V ht v m) :=
  (ht v m).choose_spec.choose

lemma isTensor_copowerUnit (v : V) (m : K) :
    IsTensor v m (copowerObj V ht v m) (copowerUnit V ht v m) :=
  (ht v m).choose_spec.choose_spec

noncomputable def copowerDesc {v : V} {m x : K} (μ : v ⟶ (m ⟶[V] x)) :
    copowerObj V ht v m ⟶ x :=
  (eHomEquiv V).symm ((isTensor_copowerUnit V ht v m (𝟙_ V) x ((ρ_ v).hom ≫ μ)).exists.choose)

@[reassoc]
lemma copowerUnit_comp_eHomWhiskerLeft_copowerDesc {v : V} {m x : K} (μ : v ⟶ (m ⟶[V] x)) :
    copowerUnit V ht v m ≫ eHomWhiskerLeft V m (copowerDesc V ht μ) = μ := by
  have hg := (isTensor_copowerUnit V ht v m (𝟙_ V) x ((ρ_ v).hom ≫ μ)).exists.choose_spec
  rw [tensorHom_def, assoc] at hg
  simp only [copowerDesc, eHomWhiskerLeft, Equiv.apply_symm_apply]
  rw [rightUnitor_inv_naturality_assoc, hg, Iso.inv_hom_id_assoc]

lemma copower_hom_ext {v : V} {m x : K} {φ ψ : copowerObj V ht v m ⟶ x}
    (h : copowerUnit V ht v m ≫ eHomWhiskerLeft V m φ =
      copowerUnit V ht v m ≫ eHomWhiskerLeft V m ψ) : φ = ψ := by
  have e : ∀ χ : copowerObj V ht v m ⟶ x,
      (copowerUnit V ht v m ⊗ₘ eHomEquiv V χ) ≫ eComp V m _ x =
        (ρ_ v).hom ≫ copowerUnit V ht v m ≫ eHomWhiskerLeft V m χ := by
    intro χ
    rw [eHomWhiskerLeft, rightUnitor_inv_naturality_assoc, Iso.hom_inv_id_assoc,
      tensorHom_def, assoc]
  exact (eHomEquiv V).injective ((isTensor_copowerUnit V ht v m (𝟙_ V) x
    ((ρ_ v).hom ≫ copowerUnit V ht v m ≫ eHomWhiskerLeft V m φ)).unique (e φ)
    (by rw [e ψ, h]))

lemma copowerDesc_unique {v : V} {m x : K} (μ : v ⟶ (m ⟶[V] x)) (φ : copowerObj V ht v m ⟶ x)
    (h : copowerUnit V ht v m ≫ eHomWhiskerLeft V m φ = μ) : φ = copowerDesc V ht μ :=
  copower_hom_ext V ht (by rw [h, copowerUnit_comp_eHomWhiskerLeft_copowerDesc])

@[reassoc]
lemma copowerDesc_comp {v : V} {m x y : K} (μ : v ⟶ (m ⟶[V] x)) (h : x ⟶ y) :
    copowerDesc V ht μ ≫ h = copowerDesc V ht (μ ≫ eHomWhiskerLeft V m h) :=
  copowerDesc_unique V ht _ _ (by
    rw [eHomWhiskerLeft_comp, copowerUnit_comp_eHomWhiskerLeft_copowerDesc_assoc])

noncomputable def copowerMap {v v' : V} {m m' : K} (a : v ⟶ v') (g : m ⟶ m') :
    copowerObj V ht v m ⟶ copowerObj V ht v' m' :=
  copowerDesc V ht (a ≫ copowerUnit V ht v' m' ≫ eHomWhiskerRight V g _)

@[reassoc]
lemma copowerUnit_comp_eHomWhiskerLeft_copowerMap {v v' : V} {m m' : K} (a : v ⟶ v')
    (g : m ⟶ m') : copowerUnit V ht v m ≫ eHomWhiskerLeft V m (copowerMap V ht a g) =
      a ≫ copowerUnit V ht v' m' ≫ eHomWhiskerRight V g _ :=
  copowerUnit_comp_eHomWhiskerLeft_copowerDesc V ht _

@[reassoc]
lemma copowerMap_comp_copowerDesc {v v' : V} {m m' x : K} (a : v ⟶ v') (g : m ⟶ m')
    (μ : v' ⟶ (m' ⟶[V] x)) :
    copowerMap V ht a g ≫ copowerDesc V ht μ =
      copowerDesc V ht (a ≫ μ ≫ eHomWhiskerRight V g x) :=
  copowerDesc_unique V ht _ _ (by
    rw [eHomWhiskerLeft_comp, copowerUnit_comp_eHomWhiskerLeft_copowerMap_assoc,
      ← eHom_whisker_exchange, copowerUnit_comp_eHomWhiskerLeft_copowerDesc_assoc])

@[simp]
lemma copowerMap_id (v : V) (m : K) : copowerMap V ht (𝟙 v) (𝟙 m) = 𝟙 _ :=
  (copowerDesc_unique V ht _ _ (by
    rw [eHomWhiskerLeft_id, comp_id, id_comp, eHomWhiskerRight_id, comp_id])).symm

@[reassoc]
lemma copowerMap_comp {v v' v'' : V} {m m' m'' : K} (a : v ⟶ v') (a' : v' ⟶ v'') (g : m ⟶ m')
    (g' : m' ⟶ m'') :
    copowerMap V ht a g ≫ copowerMap V ht a' g' = copowerMap V ht (a ≫ a') (g ≫ g') :=
  (copowerMap_comp_copowerDesc V ht a g _).trans (by
    rw [copowerMap, eHomWhiskerRight_comp]
    simp only [assoc])

end Copower

section Kan

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] {C : Type u₂} [EnrichedCategory V C]
  {D : Type u₃} [EnrichedCategory V D] {M : Type u₁} [EnrichedCategory V M]

structure LanCocone (K : EnrichedFunctor V C D) (F : EnrichedFunctor V C M) (d : D) where
  pt : M
  ι (c : C) : (K.obj c ⟶[V] d) ⟶ (F.obj c ⟶[V] pt)
  naturality (c c' : C) : K.map c c' ▷ _ ≫ eComp V (K.obj c) (K.obj c') d ≫ ι c =
    (F.map c c' ⊗ₘ ι c') ≫ eComp V (F.obj c) (F.obj c') pt

def LanCocone.IsColimit {K : EnrichedFunctor V C D} {F : EnrichedFunctor V C M} {d : D}
    (s : LanCocone K F d) : Prop :=
  ∀ (A : V) (m : M) (ν : ∀ c : C, (K.obj c ⟶[V] d) ⊗ A ⟶ (F.obj c ⟶[V] m)),
    (∀ c c' : C, (α_ (c ⟶[V] c') (K.obj c' ⟶[V] d) A).inv ≫
        (K.map c c' ▷ _ ≫ eComp V (K.obj c) (K.obj c') d) ▷ A ≫ ν c =
      (F.map c c' ⊗ₘ ν c') ≫ eComp V (F.obj c) (F.obj c') m) →
    ∃! g : A ⟶ (s.pt ⟶[V] m), ∀ c : C, (s.ι c ⊗ₘ g) ≫ eComp V (F.obj c) s.pt m = ν c

class HasEnrichedLeftKanExtension (K : EnrichedFunctor V C D) (F : EnrichedFunctor V C M) :
    Prop where
  exists_isColimit (d : D) : ∃ s : LanCocone K F d, s.IsColimit

noncomputable def enrichedLeftKanExtensionObj (K : EnrichedFunctor V C D)
    (F : EnrichedFunctor V C M) [h : HasEnrichedLeftKanExtension K F] (d : D) : M :=
  (h.exists_isColimit d).choose.pt

private noncomputable def lanCocone (K : EnrichedFunctor V C D) (F : EnrichedFunctor V C M)
    [h : HasEnrichedLeftKanExtension K F] (d : D) : LanCocone K F d :=
  (h.exists_isColimit d).choose

noncomputable def enrichedLeftKanExtension (K : EnrichedFunctor V C D)
    (F : EnrichedFunctor V C M) [h : HasEnrichedLeftKanExtension K F] :
    EnrichedFunctor V D M :=
  have hext : ∀ (d : D) {A : V} {m : M} {g₁ g₂ : A ⟶ ((lanCocone K F d).pt ⟶[V] m)},
      (∀ c : C, ((lanCocone K F d).ι c ⊗ₘ g₁) ≫ eComp V (F.obj c) _ m =
        ((lanCocone K F d).ι c ⊗ₘ g₂) ≫ eComp V (F.obj c) _ m) → g₁ = g₂ := by
    intro d A m g₁ g₂ hg
    let s := lanCocone K F d
    refine ((h.exists_isColimit d).choose_spec A m
      (fun c ↦ (s.ι c ⊗ₘ g₁) ≫ eComp V (F.obj c) s.pt m) (fun c c' ↦ ?_)).unique
      (fun _ ↦ rfl) (fun c ↦ (hg c).symm)
    rw [whiskerRight_comp_tensorHom_assoc, Category.assoc, s.naturality c c',
      ← tensorHom_comp_whiskerRight, Category.assoc, ← associator_inv_naturality_assoc, e_assoc,
      ← tensorHom_comp_whiskerLeft, Category.assoc]
  have hmap : ∀ d d' : D,
      ∃! g : (d ⟶[V] d') ⟶ ((lanCocone K F d).pt ⟶[V] (lanCocone K F d').pt),
        ∀ c : C, ((lanCocone K F d).ι c ⊗ₘ g) ≫ eComp V _ _ _ =
          eComp V (K.obj c) d d' ≫ (lanCocone K F d').ι c := by
    intro d d'
    refine (h.exists_isColimit d).choose_spec _ _
      (fun c ↦ eComp V (K.obj c) d d' ≫ (lanCocone K F d').ι c) (fun c c' ↦ ?_)
    rw [comp_whiskerRight, Category.assoc, ← associator_inv_naturality_left_assoc,
      e_assoc_assoc, ← whisker_exchange_assoc, (lanCocone K F d').naturality c c',
      whiskerLeft_comp_tensorHom_assoc]
  have hι : ∀ (d d' : D) (c : C),
      ((lanCocone K F d).ι c ⊗ₘ (hmap d d').exists.choose) ≫ eComp V _ _ _ =
        eComp V (K.obj c) d d' ≫ (lanCocone K F d').ι c :=
    fun d d' c ↦ (hmap d d').exists.choose_spec c
  { obj := enrichedLeftKanExtensionObj K F
    map := fun d d' ↦ (hmap d d').exists.choose
    map_id := fun d ↦ by
      change eId V d ≫ (hmap d d).exists.choose = eId V (lanCocone K F d).pt
      refine hext d (fun c ↦ ?_)
      have hD : (K.obj c ⟶[V] d) ◁ eId V d ≫ eComp V (K.obj c) d d = (ρ_ _).hom := by
        rw [← cancel_epi (ρ_ _).inv]; simp only [e_comp_id, Iso.inv_hom_id]
      have hM : ∀ x y : M, (x ⟶[V] y) ◁ eId V y ≫ eComp V x y y = (ρ_ _).hom :=
        fun x y ↦ by rw [← cancel_epi (ρ_ _).inv]; simp only [e_comp_id, Iso.inv_hom_id]
      rw [← whiskerLeft_comp_tensorHom, Category.assoc, hι, reassoc_of% hD,
        tensorHom_def, Category.assoc, hM, rightUnitor_naturality]
    map_comp := fun d d' d'' ↦ by
      change eComp V d d' d'' ≫ (hmap d d'').exists.choose =
        ((hmap d d').exists.choose ⊗ₘ (hmap d' d'').exists.choose) ≫ eComp V _ _ _
      refine hext d (fun c ↦ ?_)
      rw [← whiskerLeft_comp_tensorHom, Category.assoc, hι]
      conv_rhs => rw [← tensorHom_comp_whiskerLeft, Category.assoc, ← e_assoc,
        associator_inv_naturality_assoc, tensorHom_comp_whiskerRight_assoc, hι,
        ← whiskerRight_comp_tensorHom, Category.assoc, hι, e_assoc_assoc] }

noncomputable def enrichedLeftKanExtensionUnit (K : EnrichedFunctor V C D)
    (F : EnrichedFunctor V C M) [HasEnrichedLeftKanExtension K F] (c : C) :
    𝟙_ V ⟶ (F.obj c ⟶[V] (enrichedLeftKanExtension K F).obj (K.obj c)) :=
  eId V (K.obj c) ≫ (lanCocone K F (K.obj c)).ι c

end Kan

end CategoryTheory.Enriched
