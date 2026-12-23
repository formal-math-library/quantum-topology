import Canon.AlgebraicGeometry.IndCoh.Pushforward
import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.Classes
import Mathlib.CategoryTheory.Functor.KanExtension.Basic

universe w u v u₁ v₁ u₂

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet
  Bicategory

namespace CategoryTheory

/-- The correspondence classes `vert = horiz = all maps` of a category with pullbacks.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.1.5, unnumbered
(diagram (0.9)).
Catalogue: ht-con-the-2-category-corr-schaft-proper-with-proper-maps-as-non-in. -/
abbrev CorrespondenceClasses.top (C : Type u) [Category.{v} C] [HasPullbacks C] :
    CorrespondenceClasses C where
  vert := ⊤
  horiz := ⊤

variable {C : Type u} [Category.{v} C]

/-- `Corr(C)^W_{vert;horiz}` (GR's `Corr^adm` without `adm ⊆ vert ∩ horiz` or 2-out-of-3): objects
of `C`, 1-morphisms the correspondences `X ← A → Y` with left leg in `K.horiz` and right leg in
`K.vert`, and 2-morphisms the maps of correspondences `h : A → A'` (over `X` and `Y`) with `h ∈ W`;
the bicategory structure is `CorrAdm.bicategory`. It is `Corr(C)^W_{all;all}` only for `K = top`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.1.5, unnumbered
(diagram (0.9)).
Catalogue: ht-con-the-2-category-corr-schaft-proper-with-proper-maps-as-non-in. -/
structure CorrAdm (K : CorrespondenceClasses C) (W : MorphismProperty C) where
  /-- The underlying object of `C`. -/
  obj : C

namespace CorrAdm

/-- A correspondence `X ← A → Y` of `C` with left leg in `K.horiz` and right leg in
`K.vert`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.1.5, unnumbered
(diagram (0.9)).
Catalogue: ht-con-the-2-category-corr-schaft-proper-with-proper-maps-as-non-in. -/
abbrev Hom₁ (K : CorrespondenceClasses C) (X Y : C) := Span K.horiz K.vert X Y

variable (K : CorrespondenceClasses C) (W : MorphismProperty C)

/-- The maps of correspondences `X ← A → Y` whose map of apexes lies in `W`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.1.5, unnumbered
(diagram (0.9)).
Catalogue: ht-con-the-2-category-corr-schaft-proper-with-proper-maps-as-non-in. -/
def hom₂Property (X Y : C) : MorphismProperty (Hom₁ K X Y) := fun _ _ h => W h.hom

/-- The 2-morphisms of `CorrAdm W` contain the identities and are closed under composition.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.1.5, unnumbered
(diagram (0.9)).
Catalogue: ht-con-the-2-category-corr-schaft-proper-with-proper-maps-as-non-in. -/
instance [W.IsMultiplicative] (X Y : C) : (hom₂Property K W X Y).IsMultiplicative where
  id_mem _ := W.id_mem _
  comp_mem _ _ hf hg := W.comp_mem _ _ hf hg

variable {K W} [W.IsMultiplicative] [W.IsStableUnderBaseChange] {X Y Z : C}

section

/-- The simp set of maps into and out of fibre products (a proof device).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.1.5, unnumbered.
Catalogue: ht-con-the-2-category-corr-schaft-proper-with-proper-maps-as-non-in. -/
local macro "lim_simp" : tactic =>
  `(tactic| simp only [pullback.map, limit.lift_π, limit.lift_π_assoc, PullbackCone.mk_π_app,
    Category.assoc, Category.comp_id, cospan_left, cospan_right, Span.Hom.hom_l, Span.Hom.hom_r])

set_option backward.isDefEq.respectTransparency false in
/-- `s ◁ η`, the map `A ×_Y B → A ×_Y B'` induced by `η : B → B'`, the base change of `η`
along `A ×_Y B' → B'`, hence in `W`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.1.5, unnumbered
(diagram (0.9)).
Catalogue: ht-con-the-2-category-corr-schaft-proper-with-proper-maps-as-non-in. -/
noncomputable def whiskerLeft₂ (s : Hom₁ K X Y) {t t' : Hom₁ K Y Z} (η : t ⟶ t') (hη : W η.hom) :
    (⟨s.comp t⟩ : WideSubcategory (hom₂Property K W X Z)) ⟶ ⟨s.comp t'⟩ :=
  ⟨{ hom := pullback.map s.r t.l s.r t'.l (𝟙 _) η.hom (𝟙 _) (by simp) (by simp),
      hom_l := by simp only [Span.comp_l]; lim_simp,
      hom_r := by simp only [Span.comp_r]; lim_simp },
    MorphismProperty.of_isPullback (IsPullback.of_bot (h₁₁ := pullback.snd s.r t.l)
      (by rw [show pullback.map s.r t.l s.r t'.l (𝟙 _) η.hom (𝟙 _) (by simp) (by simp) ≫
            pullback.fst s.r t'.l = pullback.fst s.r t.l by lim_simp, η.hom_l]
          exact (IsPullback.of_hasPullback s.r t.l).flip)
      (by lim_simp) (IsPullback.of_hasPullback s.r t'.l).flip) hη⟩

set_option backward.isDefEq.respectTransparency false in
/-- `η ▷ u`, the map `A ×_Y B → A' ×_Y B` induced by `η : A → A'`, the base change of `η`
along `A' ×_Y B → A'`, hence in `W`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.1.5, unnumbered
(diagram (0.9)).
Catalogue: ht-con-the-2-category-corr-schaft-proper-with-proper-maps-as-non-in. -/
noncomputable def whiskerRight₂ {s s' : Hom₁ K X Y} (η : s ⟶ s') (hη : W η.hom) (u : Hom₁ K Y Z) :
    (⟨s.comp u⟩ : WideSubcategory (hom₂Property K W X Z)) ⟶ ⟨s'.comp u⟩ :=
  ⟨{ hom := pullback.map s.r u.l s'.r u.l η.hom (𝟙 _) (𝟙 _) (by simp) (by simp),
      hom_l := by simp only [Span.comp_l]; lim_simp,
      hom_r := by simp only [Span.comp_r]; lim_simp },
    MorphismProperty.of_isPullback (IsPullback.of_bot (h₁₁ := pullback.fst s.r u.l)
      (by rw [show pullback.map s.r u.l s'.r u.l η.hom (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
            pullback.snd s'.r u.l = pullback.snd s.r u.l by lim_simp, η.hom_r]
          exact IsPullback.of_hasPullback s.r u.l)
      (by lim_simp) (IsPullback.of_hasPullback s'.r u.l)) hη⟩

/-- An isomorphism of correspondences as an invertible 2-morphism of `CorrAdm W`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.1.5, unnumbered
(diagram (0.9)).
Catalogue: ht-con-the-2-category-corr-schaft-proper-with-proper-maps-as-non-in. -/
noncomputable def admIso {s t : Hom₁ K X Y} (e : s ≅ t) :
    (⟨s⟩ : WideSubcategory (hom₂Property K W X Y)) ≅ ⟨t⟩ :=
  haveI : IsIso e.hom.hom := ⟨e.inv.hom, congrArg Span.Hom.hom e.hom_inv_id,
    congrArg Span.Hom.hom e.inv_hom_id⟩
  haveI : IsIso e.inv.hom := ⟨e.hom.hom, congrArg Span.Hom.hom e.inv_hom_id,
    congrArg Span.Hom.hom e.hom_inv_id⟩
  WideSubcategory.isoMk e (show W e.hom.hom from W.of_isIso _)
    (show W e.inv.hom from W.of_isIso _)

/-- Reduce an equation of 2-morphisms to the legs of its maps of apexes (a proof device).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.1.5, unnumbered.
Catalogue: ht-con-the-2-category-corr-schaft-proper-with-proper-maps-as-non-in. -/
local macro "corr_adm_coh" : tactic =>
  `(tactic| (
    intros; ext; (try simp only [whiskerLeft₂, whiskerRight₂, admIso,
      WideSubcategory.isoMk_hom, WideSubcategory.isoMk_inv])
    (repeat' apply (config := { synthAssignedInstances := false }) pullback.hom_ext)
    all_goals first
    | (simp only [admIso, whiskerLeft₂, whiskerRight₂, pullback.map, limit.lift_π,
        limit.lift_π_assoc, PullbackCone.mk_π_app, Category.assoc, Category.comp_id,
        Category.id_comp, cospan_left, cospan_right, Span.Hom.hom_l, Span.Hom.hom_r,
        Span.comp_hom, Span.id_hom, WideSubcategory.comp_def, WideSubcategory.id_def,
        WideSubcategory.isoMk_hom_hom, WideSubcategory.isoMk_inv_hom, pullback.lift_fst_snd,
        Corr.assocIso_hom_hom, Corr.assocIso_inv_hom, Corr.compIdIso_hom_hom,
        Corr.compIdIso_inv_hom, Corr.idCompIso_hom_hom, Corr.idCompIso_inv_hom,
        pullbackAssoc_inv_fst_fst,
        pullbackAssoc_inv_fst_fst_assoc, pullbackAssoc_inv_fst_snd, pullbackAssoc_inv_snd,
        pullbackAssoc_hom_fst, pullbackAssoc_hom_fst_assoc, pullbackAssoc_hom_snd_fst,
        pullbackAssoc_hom_snd_fst_assoc, pullbackAssoc_hom_snd_snd,
        pullbackAssoc_hom_snd_snd_assoc]; done)
    | (simp only [admIso, whiskerLeft₂, whiskerRight₂, pullback.map, limit.lift_π,
        limit.lift_π_assoc, PullbackCone.mk_π_app, Category.assoc, Category.comp_id,
        Category.id_comp, cospan_left, cospan_right, Span.Hom.hom_l, Span.Hom.hom_r,
        Span.comp_hom, Span.id_hom, WideSubcategory.comp_def, WideSubcategory.id_def,
        WideSubcategory.isoMk_hom_hom, WideSubcategory.isoMk_inv_hom, pullback.lift_fst_snd,
        Corr.assocIso_hom_hom, Corr.assocIso_inv_hom, Corr.compIdIso_hom_hom,
        Corr.compIdIso_inv_hom, Corr.idCompIso_hom_hom, Corr.idCompIso_inv_hom,
        pullback.condition]; done)
    | simp only [admIso, whiskerLeft₂, whiskerRight₂, pullback.map, limit.lift_π,
        limit.lift_π_assoc, PullbackCone.mk_π_app, Category.assoc, Category.comp_id,
        Category.id_comp, cospan_left, cospan_right, Span.Hom.hom_l, Span.Hom.hom_r,
        Span.comp_hom, Span.id_hom, WideSubcategory.comp_def, WideSubcategory.id_def,
        WideSubcategory.isoMk_hom_hom, WideSubcategory.isoMk_inv_hom, pullback.lift_fst_snd,
        Corr.assocIso_hom_hom, Corr.assocIso_inv_hom, Corr.compIdIso_hom_hom,
        Corr.compIdIso_inv_hom, Corr.idCompIso_hom_hom, Corr.idCompIso_inv_hom,
        ← pullback.condition]))

set_option backward.isDefEq.respectTransparency false in
/-- `CorrAdm W` is a bicategory: composition of correspondences by fibre product, 2-morphisms
the maps of correspondences in `W`, whiskering by `pullback.map`, the associator and unitors
those of `Corr` (isomorphisms, which lie in `W`).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.1.5, unnumbered
(diagram (0.9)).
Catalogue: ht-con-the-2-category-corr-schaft-proper-with-proper-maps-as-non-in. -/
noncomputable instance bicategory : Bicategory.{v, max u v} (CorrAdm K W) where
  Hom X Y := WideSubcategory (hom₂Property K W X.obj Y.obj)
  id X := ⟨Span.id X.obj⟩
  comp s t := ⟨s.obj.comp t.obj⟩
  homCategory _ _ := WideSubcategory.category _
  whiskerLeft s _ _ η := whiskerLeft₂ s.obj η.hom η.property
  whiskerRight η u := whiskerRight₂ η.hom η.property u.obj
  associator s t u := admIso (Corr.assocIso (K := K) s.obj t.obj u.obj)
  leftUnitor s := admIso (Corr.idCompIso (K := K) s.obj)
  rightUnitor s := admIso (Corr.compIdIso (K := K) s.obj)
  whiskerLeft_id := by intros; dsimp only [Span.comp, Span.id]; corr_adm_coh
  whiskerLeft_comp := by intros; dsimp only [Span.comp, Span.id]; corr_adm_coh
  id_whiskerLeft := by intros; dsimp only [Span.comp, Span.id]; corr_adm_coh
  comp_whiskerLeft := by intros; dsimp only [Span.comp, Span.id]; corr_adm_coh
  id_whiskerRight := by intros; dsimp only [Span.comp, Span.id]; corr_adm_coh
  comp_whiskerRight := by intros; dsimp only [Span.comp, Span.id]; corr_adm_coh
  whiskerRight_id := by intros; dsimp only [Span.comp, Span.id]; corr_adm_coh
  whiskerRight_comp := by intros; dsimp only [Span.comp, Span.id]; corr_adm_coh
  whisker_assoc := by intros; dsimp only [Span.comp, Span.id]; corr_adm_coh
  whisker_exchange := by intros; dsimp only [Span.comp, Span.id]; corr_adm_coh
  pentagon := by intros; dsimp only [Span.comp, Span.id]; corr_adm_coh
  triangle := by intros; dsimp only [Span.comp, Span.id]; corr_adm_coh

section NotationPlumbing

variable {a b c d : CorrAdm K W}

/-- Left whiskering in `CorrAdm W` is `whiskerLeft₂`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.1.5, unnumbered.
Catalogue: ht-con-the-2-category-corr-schaft-proper-with-proper-maps-as-non-in. -/
theorem whiskerLeft_def (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    f ◁ η = whiskerLeft₂ f.obj η.hom η.property := rfl

/-- Right whiskering in `CorrAdm W` is `whiskerRight₂`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.1.5, unnumbered.
Catalogue: ht-con-the-2-category-corr-schaft-proper-with-proper-maps-as-non-in. -/
theorem whiskerRight_def {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    η ▷ h = whiskerRight₂ η.hom η.property h.obj := rfl

/-- The associator of `CorrAdm W` is that of `Corr`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.1.5, unnumbered.
Catalogue: ht-con-the-2-category-corr-schaft-proper-with-proper-maps-as-non-in. -/
theorem associator_def (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    α_ f g h = admIso (Corr.assocIso (K := K) f.obj g.obj h.obj) := rfl

/-- The left unitor of `CorrAdm W` is that of `Corr`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.1.5, unnumbered.
Catalogue: ht-con-the-2-category-corr-schaft-proper-with-proper-maps-as-non-in. -/
theorem leftUnitor_def (f : a ⟶ b) :
    Bicategory.leftUnitor f = admIso (Corr.idCompIso (K := K) f.obj) := rfl

/-- The right unitor of `CorrAdm W` is that of `Corr`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.1.5, unnumbered.
Catalogue: ht-con-the-2-category-corr-schaft-proper-with-proper-maps-as-non-in. -/
theorem rightUnitor_def (f : a ⟶ b) :
    Bicategory.rightUnitor f = admIso (Corr.compIdIso (K := K) f.obj) := rfl

end NotationPlumbing

/-- Reduce an equation of 2-morphisms of `CorrAdm W` between images of `Corr K` to the legs of
its maps of apexes (a proof device).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.1.5, unnumbered.
Catalogue: ht-con-indcoh-as-a-functor-out-of-the-2-category-of-correspondences. -/
local macro "of_corr_coh" : tactic =>
  `(tactic| (
    intros
    (try simp only [Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id,
      Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id])
    apply InducedWideCategory.Hom.ext; apply Span.hom_ext
    simp only [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp,
      Category.comp_id, whiskerLeft_def, whiskerRight_def, associator_def, leftUnitor_def,
      rightUnitor_def, admIso, WideSubcategory.isoMk_hom_hom, WideSubcategory.comp_def,
      Span.comp_hom, Corr.id₂_iso, Corr.comp₂_iso, Corr.whiskerLeft_iso, Corr.whiskerRight_iso,
      Corr.associator_hom_iso, Corr.leftUnitor_hom_iso, Corr.rightUnitor_hom_iso, Iso.refl_hom,
      Iso.trans_hom, Iso.refl_inv, WideSubcategory.id_def, Span.id_hom]
    (repeat' apply (config := { synthAssignedInstances := false }) pullback.hom_ext)
    all_goals repeat (first | erw [Category.comp_id] | erw [Category.id_comp] |
      erw [WideSubcategory.comp_def] | erw [WideSubcategory.id_def] | erw [Span.id_hom] |
      erw [WideSubcategory.isoMk_hom_hom] | erw [InducedWideCategory.category_id_hom] |
      erw [Category.id_comp])
    all_goals (try rfl)
    all_goals first
    | (simp only [Corr.compCongr_hom_hom, Iso.refl_hom, Span.id_hom, whiskerLeft₂,
        whiskerRight₂, pullback.map, limit.lift_π, limit.lift_π_assoc, PullbackCone.mk_π_app,
        Category.assoc, Category.comp_id, Category.id_comp, cospan_left, cospan_right,
        Corr.assocIso_hom_hom, Corr.compIdIso_hom_hom, Corr.idCompIso_hom_hom,
        WideSubcategory.comp_def, WideSubcategory.id_def, Span.comp_hom, Span.id_hom,
        pullbackAssoc_hom_fst, pullbackAssoc_hom_snd_fst, pullbackAssoc_hom_snd_snd]; done)
    | (simp only [Corr.compCongr_hom_hom, Iso.refl_hom, Span.id_hom, whiskerLeft₂,
        whiskerRight₂, pullback.map, limit.lift_π, limit.lift_π_assoc, PullbackCone.mk_π_app,
        Category.assoc, Category.comp_id, Category.id_comp, cospan_left, cospan_right,
        Corr.assocIso_hom_hom, Corr.compIdIso_hom_hom, Corr.idCompIso_hom_hom,
        WideSubcategory.comp_def, WideSubcategory.id_def, Span.comp_hom, Span.id_hom,
        pullback.condition]; done)
    | simp only [Corr.compCongr_hom_hom, Iso.refl_hom, Span.id_hom, whiskerLeft₂,
        whiskerRight₂, pullback.map, limit.lift_π, limit.lift_π_assoc, PullbackCone.mk_π_app,
        Category.assoc, Category.comp_id, Category.id_comp, cospan_left, cospan_right,
        Corr.assocIso_hom_hom, Corr.compIdIso_hom_hom, Corr.idCompIso_hom_hom,
        WideSubcategory.comp_def, WideSubcategory.id_def, Span.comp_hom, Span.id_hom,
        ← pullback.condition]))

variable (K W) in
set_option backward.isDefEq.respectTransparency false in
/-- The inclusion `Corr(C)_{vert;horiz} → Corr(C)^W_{vert;horiz}` of the (2,1)-category of
correspondences (the codomain `CorrAdm K W` has only the `K`-correspondences as 1-morphisms):
the identity on objects and 1-morphisms, and an isomorphism of correspondences goes to the
invertible 2-morphism it is (`admIso`). For `K = top` and `W = properAlong cl` it is GR's
`Corr(Sch_aft) → Corr(Sch_aft)_proper`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.1.5, unnumbered
(functor (0.10)).
Catalogue: ht-con-indcoh-as-a-functor-out-of-the-2-category-of-correspondences. -/
noncomputable def ofCorr : Corr K ⥤ᵖ CorrAdm K W where
  obj X := ⟨X.obj⟩
  map s := ⟨s.of⟩
  map₂ η := (admIso (CoreHom.iso η)).hom
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  map₂_whisker_left := by of_corr_coh
  map₂_whisker_right := by of_corr_coh
  map₂_associator := by
    intros
    simp only [Iso.refl_hom, Iso.refl_inv, Bicategory.id_whiskerRight, Category.id_comp]
    erw [Bicategory.whiskerLeft_id, Category.comp_id, Category.comp_id]
    rfl
  map₂_left_unitor := by
    intros
    simp only [Iso.refl_hom, Bicategory.id_whiskerRight, Category.id_comp]
    rfl
  map₂_right_unitor := by
    intros
    simp only [Iso.refl_hom, Bicategory.whiskerLeft_id, Category.id_comp]
    rfl

end

end CorrAdm

end CategoryTheory

namespace AlgebraicGeometry

variable {S : Type u₁} [Category.{v₁} S] (K : CorrespondenceClasses S) (cl : S ⥤ Scheme.{u₂})
  [PreservesLimitsOfShape WalkingCospan cl]

/-- `properAlong cl` is stable under base change when `cl` preserves fibre products.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.1.5, unnumbered
(diagram (0.9)).
Catalogue: ht-con-the-2-category-corr-schaft-proper-with-proper-maps-as-non-in. -/
instance : (properAlong cl).IsStableUnderBaseChange where
  of_isPullback sq hg := show IsProper (cl.map _) from
    MorphismProperty.of_isPullback (P := @IsProper) (cl.map_isPullback sq) hg

/-- `Corr(Sch_aft)_proper`: correspondences of `Sch_aft` with legs in `K`, with the proper maps of
apexes `h : X₀₁ → X₀₁''` (`g'' ∘ h = g`, `f'' ∘ h = f`) as (non-invertible) 2-morphisms.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.1.5, unnumbered
(diagram (0.9)).
Catalogue: ht-con-the-2-category-corr-schaft-proper-with-proper-maps-as-non-in. -/
abbrev CorrProper := CorrAdm K (properAlong cl)

variable {K} in
/-- For proper `f : X → Y`, the proper 2-morphism `f : (Y ← X → Y) ⇒ id_Y`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.1.5, unnumbered
(functor (0.10)).
Catalogue: ht-con-indcoh-as-a-functor-out-of-the-2-category-of-correspondences. -/
def properCounit {X Y : S} (f : X ⟶ Y) (hl : K.horiz f) (hr : K.vert f) (hf : properAlong cl f) :
    ((⟨⟨X, f, f, hl, hr⟩⟩ : WideSubcategory (CorrAdm.hom₂Property K (properAlong cl) Y Y)) :
      (⟨Y⟩ : CorrProper K cl) ⟶ ⟨Y⟩) ⟶ 𝟙 (⟨Y⟩ : CorrProper K cl) :=
  InducedWideCategory.Hom.mk ⟨f, Category.comp_id f, Category.comp_id f⟩ hf

namespace IndCohTheory

variable (P : IndCohTheory.{w, u} S)

/-- The fibre products by which the correspondences with legs in `K` are composed are the
derived ones: every Cartesian square of a vertical map `f` and a horizontal map `g_Y` is
Tor-independent. For schemes this holds when the vertical maps, or the horizontal maps, are flat. It
fails for all correspondences: the derived self-intersection of a point of a line is not the point.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.1.4, unnumbered
(functor (0.8)).
Catalogue: ht-con-indcoh-as-a-functor-out-of-the-plain-category-of-corresponde. -/
def _root_.ComplementaryLemmas.IndCohTheory.HasDerivedPullbacks : Prop :=
  ∀ ⦃X' X Y' Y : S⦄ ⦃gX : X' ⟶ X⦄ ⦃f' : X' ⟶ Y'⦄ ⦃f : X ⟶ Y⦄ ⦃gY : Y' ⟶ Y⦄
    (sq : IsPullback gX f' f gY), K.vert f → K.horiz gY →
      ComplementaryLemmas.IndCohTheory.IsTorIndependent P sq

omit [PreservesLimitsOfShape WalkingCospan cl] in
/-- `IndCoh_{Corr(Sch_aft)} : Corr(Sch_aft) → DGCat_cont` (0.8): a pseudofunctor into `QCat` with
`X ↦ IndCoh(X)` (an equivalence) and `(X ←g A →f Y) ↦ f_*^IndCoh ∘ g^!` (an isomorphism), whose
compositor on `s ∘ t` is the base-change isomorphism (0.6)/(1.3) `B.bc` of the fibre-product
square; on `g = id` it is `f_*^IndCoh`, on `f = id` it is `g^!`, and restricted along the vertical
maps (resp. the opposite of the horizontal ones) it is `IndCoh_{Sch_aft}` (resp. `IndCoh^!`) as a
functor.

In the source `Sch_aft` is the ∞-category of derived schemes, correspondences are composed by
derived fibre products, and all correspondences are allowed. Here `Sch_aft` is an ordinary category
`S`, with its fibre products. So the functor is defined on the correspondences with `g` in a class
`K.horiz` and `f` in a class `K.vert` for which these fibre products are the derived ones (`hK`). If
`S` consists of derived schemes, these can be all `g` and the fibrations `f`: then every
correspondence is equivalent to one of them.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.1.4, unnumbered
(functor (0.8)).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.1.4, equation (0.8).
Catalogue: ht-con-indcoh-as-a-functor-out-of-the-plain-category-of-corresponde. -/
structure CorrFunctor (B : P.PushforwardBaseChange cl)
    (hK : ComplementaryLemmas.IndCohTheory.HasDerivedPullbacks K P) where
  /-- The functor. -/
  functor : Corr K ⥤ᵖ QCat.{u}
  /-- `Φ(X) ≃ IndCoh(X)`. -/
  objEquiv (X : S) : Bicategory.Equivalence (functor.obj ⟨X⟩) (P.indCohQCat X)
  /-- `Φ(X ←g A →f Y) ≃ f_*^IndCoh ∘ g^!`. -/
  mapIso {X Y : S} (s : CorrAdm.Hom₁ K X Y) :
    (objEquiv X).inv ≫ functor.map (X := ⟨X⟩) (Y := ⟨Y⟩) ⟨s⟩ ≫ (objEquiv Y).hom ≅
      P.shriek s.l ≫ P.push s.r
  /-- (0.6)/(1.3): on a composite `s ∘ t` realised by any pullback square `fst, snd` of the
  inner legs, `mapIso u` is the composite of `Φ`'s compositor (with the isomorphism of
  correspondences `u ≅ s ∘ t`), the unit of `objEquiv Y`, `mapIso s`, `mapIso t`, the base change
  `B.bc` of the square and the identification `u.l^! = fst^! ∘ s.l^!`, `u_r* = t.r_* ∘ snd_*`. -/
  mapIso_comp {X Y Z : S} (s : CorrAdm.Hom₁ K X Y) (t : CorrAdm.Hom₁ K Y Z)
      (u : CorrAdm.Hom₁ K X Z) {fst : u.apex ⟶ s.apex} {snd : u.apex ⟶ t.apex}
      (h : IsPullback fst snd s.r t.l) (hl : fst ≫ s.l = u.l) (hr : snd ≫ t.r = u.r) :
    mapIso u =
      whiskerLeftIso (objEquiv X).inv (whiskerRightIso
        (functor.map₂Iso (Core.isoMk (Corr.compIsoOfIsPullback u h hl hr).symm) ≪≫
          functor.mapComp (a := ⟨X⟩) (b := ⟨Y⟩) (c := ⟨Z⟩) ⟨s⟩ ⟨t⟩) (objEquiv Z).hom) ≪≫
      whiskerLeftIso (objEquiv X).inv (Bicategory.associator _ _ _) ≪≫
      (Bicategory.associator _ _ _).symm ≪≫
      whiskerLeftIso _ ((Bicategory.leftUnitor _).symm ≪≫
        whiskerRightIso (objEquiv Y).unit _) ≪≫
      whiskerLeftIso _ (Bicategory.associator _ _ _) ≪≫ (Bicategory.associator _ _ _).symm ≪≫
      whiskerRightIso (Bicategory.associator _ _ _) _ ≪≫
      whiskerRightIso (mapIso s) _ ≪≫ whiskerLeftIso (P.shriek s.l ≫ P.push s.r) (mapIso t) ≪≫
      Bicategory.associator (P.shriek s.l) (P.push s.r) (P.shriek t.l ≫ P.push t.r) ≪≫
      whiskerLeftIso (P.shriek s.l)
        (Bicategory.associator (P.push s.r) (P.shriek t.l) (P.push t.r)).symm ≪≫
      whiskerLeftIso (P.shriek s.l) (whiskerRightIso (B.bc h (hK h s.wr t.wl)) (P.push t.r)) ≪≫
      eqToIso (show P.shriek s.l ≫ ((P.shriek fst ≫ P.push snd) ≫ P.push t.r) =
          P.shriek u.l ≫ P.push u.r from by
        rw [← hl, ← hr]
        exact ObjectProperty.hom_ext _ (show P.indCoh.map s.l.op ≫ ((P.indCoh.map fst.op ≫
            P.pushMap snd) ≫ P.pushMap t.r) = P.indCoh.map (fst ≫ s.l).op ≫
            P.pushMap (snd ≫ t.r) by
          simp only [pushMap, op_comp, Functor.map_comp, Category.assoc, eqToHom_trans_assoc,
            eqToHom_refl, Category.id_comp]))

/-- `IndCoh_{Corr(Sch_aft)_proper} : Corr(Sch_aft)_proper → DGCat_cont` (0.10): values on
objects and 1-morphisms as for (0.8), and on the proper 2-morphism `f : (Y ← X → Y) ⇒ id_Y` the
counit of an adjunction `f_*^IndCoh ⊣ f^!`; its compositor is the base change `B.bc` as for
(0.8), so restricted along `Corr(Sch_aft) → Corr(Sch_aft)_proper` (`CorrAdm.ofCorr`) it is a
`CorrFunctor` (`toCorrFunctor`), and along the vertical maps and the opposite of the horizontal ones
it is `IndCoh_{Sch_aft}` and `IndCoh^!` as functors (§2.5). As for (0.8), the correspondences are
those with legs in classes `K` with derived fibre products.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.1.5, unnumbered
(functor (0.10)).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.1.5, equation (0.10).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.5.
Catalogue: ht-con-indcoh-as-a-functor-out-of-the-2-category-of-correspondences. -/
structure CorrProperFunctor (B : P.PushforwardBaseChange cl)
    (hK : ComplementaryLemmas.IndCohTheory.HasDerivedPullbacks K P) where
  /-- The functor. -/
  functor : CorrProper K cl ⥤ᵖ QCat.{u}
  /-- `Φ(X) ≃ IndCoh(X)`. -/
  objEquiv (X : S) : Bicategory.Equivalence (functor.obj ⟨X⟩) (P.indCohQCat X)
  /-- `Φ(X ←g A →f Y) ≃ f_*^IndCoh ∘ g^!`. -/
  mapIso {X Y : S} (s : CorrAdm.Hom₁ K X Y) :
    (objEquiv X).inv ≫ functor.map (X := ⟨X⟩) (Y := ⟨Y⟩) ⟨s⟩ ≫ (objEquiv Y).hom ≅
      P.shriek s.l ≫ P.push s.r
  /-- `Φ(f)`, read through `mapIso`, is the counit `f^! ≫ f_*^IndCoh ⟶ 𝟙` of `f_* ⊣ f^!`. -/
  counit {X Y : S} (f : X ⟶ Y) (hl : K.horiz f) (hr : K.vert f) (hf : properAlong cl f) :
    ∃ adj : Bicategory.Adjunction (P.push f) (P.shriek f), adj.counit =
      (mapIso ⟨X, f, f, hl, hr⟩).inv ≫ (objEquiv Y).inv ◁ ((functor.map₂
        (properCounit cl f hl hr hf) ≫ (functor.mapId ⟨Y⟩).hom) ▷ (objEquiv Y).hom) ≫
        (objEquiv Y).inv ◁ (Bicategory.leftUnitor _).hom ≫ (objEquiv Y).counit.hom
  /-- (0.6)/(1.3): on a composite `s ∘ t` realised by any pullback square `fst, snd` of the
  inner legs, `mapIso u` is the composite of `Φ`'s compositor (with the isomorphism of
  correspondences `u ≅ s ∘ t`), the unit of `objEquiv Y`, `mapIso s`, `mapIso t`, the base change
  `B.bc` of the square and the identification `u.l^! = fst^! ∘ s.l^!`, `u_r* = t.r_* ∘ snd_*`. -/
  mapIso_comp {X Y Z : S} (s : CorrAdm.Hom₁ K X Y) (t : CorrAdm.Hom₁ K Y Z)
      (u : CorrAdm.Hom₁ K X Z) {fst : u.apex ⟶ s.apex} {snd : u.apex ⟶ t.apex}
      (h : IsPullback fst snd s.r t.l) (hl : fst ≫ s.l = u.l) (hr : snd ≫ t.r = u.r) :
    mapIso u =
      whiskerLeftIso (objEquiv X).inv (whiskerRightIso
        (functor.map₂Iso (CorrAdm.admIso (Corr.compIsoOfIsPullback u h hl hr).symm) ≪≫
          functor.mapComp (a := ⟨X⟩) (b := ⟨Y⟩) (c := ⟨Z⟩) ⟨s⟩ ⟨t⟩) (objEquiv Z).hom) ≪≫
      whiskerLeftIso (objEquiv X).inv (Bicategory.associator _ _ _) ≪≫
      (Bicategory.associator _ _ _).symm ≪≫
      whiskerLeftIso _ ((Bicategory.leftUnitor _).symm ≪≫
        whiskerRightIso (objEquiv Y).unit _) ≪≫
      whiskerLeftIso _ (Bicategory.associator _ _ _) ≪≫ (Bicategory.associator _ _ _).symm ≪≫
      whiskerRightIso (Bicategory.associator _ _ _) _ ≪≫
      whiskerRightIso (mapIso s) _ ≪≫ whiskerLeftIso (P.shriek s.l ≫ P.push s.r) (mapIso t) ≪≫
      Bicategory.associator (P.shriek s.l) (P.push s.r) (P.shriek t.l ≫ P.push t.r) ≪≫
      whiskerLeftIso (P.shriek s.l)
        (Bicategory.associator (P.push s.r) (P.shriek t.l) (P.push t.r)).symm ≪≫
      whiskerLeftIso (P.shriek s.l) (whiskerRightIso (B.bc h (hK h s.wr t.wl)) (P.push t.r)) ≪≫
      eqToIso (show P.shriek s.l ≫ ((P.shriek fst ≫ P.push snd) ≫ P.push t.r) =
          P.shriek u.l ≫ P.push u.r from by
        rw [← hl, ← hr]
        exact ObjectProperty.hom_ext _ (show P.indCoh.map s.l.op ≫ ((P.indCoh.map fst.op ≫
            P.pushMap snd) ≫ P.pushMap t.r) = P.indCoh.map (fst ≫ s.l).op ≫
            P.pushMap (snd ≫ t.r) by
          simp only [pushMap, op_comp, Functor.map_comp, Category.assoc, eqToHom_trans_assoc,
            eqToHom_refl, Category.id_comp]))

/-- The restriction of `IndCoh_{Corr(Sch_aft)_proper}` along `Corr(Sch_aft) → Corr(Sch_aft)_proper`
(`CorrAdm.ofCorr`): `IndCoh_{Corr(Sch_aft)}` (0.8), with the same `objEquiv` and `mapIso`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §0.1.5, unnumbered
(functor (0.10)).
Catalogue: ht-con-indcoh-as-a-functor-out-of-the-2-category-of-correspondences. -/
noncomputable def CorrProperFunctor.toCorrFunctor {P : IndCohTheory.{w, u} S}
    {B : P.PushforwardBaseChange cl} {hK : ComplementaryLemmas.IndCohTheory.HasDerivedPullbacks K P}
    (Φ : P.CorrProperFunctor K cl B hK) : P.CorrFunctor K cl B hK where
  functor := (CorrAdm.ofCorr _ _).comp Φ.functor
  objEquiv := Φ.objEquiv
  mapIso := Φ.mapIso
  mapIso_comp {X Y Z} s t u _ _ h hl hr := by
    have h₂ : ((CorrAdm.ofCorr _ _).comp Φ.functor).map₂Iso
        (Core.isoMk (Corr.compIsoOfIsPullback u h hl hr).symm) ≪≫
        ((CorrAdm.ofCorr _ _).comp Φ.functor).mapComp (a := ⟨X⟩) (b := ⟨Y⟩) (c := ⟨Z⟩) ⟨s⟩ ⟨t⟩ =
        Φ.functor.map₂Iso (CorrAdm.admIso (Corr.compIsoOfIsPullback u h hl hr).symm) ≪≫
        Φ.functor.mapComp (a := ⟨X⟩) (b := ⟨Y⟩) (c := ⟨Z⟩) ⟨s⟩ ⟨t⟩ := by
      ext
      change Φ.functor.map₂ (CorrAdm.admIso (Corr.compIsoOfIsPullback u h hl hr).symm).hom ≫
        Φ.functor.map₂ (𝟙 _) ≫ (Φ.functor.mapComp _ _).hom = _
      rw [Φ.functor.map₂_id, Category.id_comp]
      rfl
    dsimp only
    rw [h₂]
    exact Φ.mapIso_comp s t u h hl hr

/-- `Υ_{Sch_aft} : QCoh*_{Sch_aft} → IndCoh^!_{Sch_aft}`: a natural transformation whose component
at `X` is, up to invertible homotopy, `F ↦ F ⊗ ω_X`, the action of `QCoh(X)` on `IndCoh(X)` on
`ω_X = p_X^! ω_pt`, where `Ψ_pt(ω_pt) ≃ O_pt` (`ω_pt = k`).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.8.
Catalogue: ht-con-the-natural-transformation-schaft-and-its-right-kan-extensio. -/
structure Upsilon [HasTerminal S] where
  /-- The natural transformation. -/
  app : P.qcoh ⟶ P.indCoh
  /-- The action of `QCoh(X)` on `IndCoh(X)`. -/
  action (X : S) : P.QCohAction X
  /-- `ω_pt`. -/
  dualizingPt : P.indCoh.obj (op (⊤_ S)) _⦋0⦌
  /-- `Ψ_pt(ω_pt) ≃ O_pt`. -/
  Ψ_dualizingPt : Nonempty (SSet.Truncated.HomotopyCategory.mk (V := (SSet.truncation 2).obj _)
    ((P.Ψ (⊤_ S)).app _ dualizingPt) ≅ SSet.Truncated.HomotopyCategory.mk (action (⊤_ S)).unit)
  /-- `Υ_X ≃ - ⊗ ω_X`. -/
  app_homotopy (X : S) : ∃ H : SSet.Homotopy (app.app (op X)) (lift (𝟙 _)
    (const ((P.indCoh.map (terminal.from X).op).app _ dualizingPt)) ≫ (action X).action.act),
    H.ComponentwiseInvertible

/-- The map of STRICT right Kan extensions along `ι.op` (any `ι : S ⥤ Pre`) induced by
`Υ_{Sch_aft}`: Mathlib's 1-categorical `rightKanExtension` in `Preᵒᵖ ⥤ SSet` (strict limits of
simplicial sets). It agrees with GR's `Υ_{PreStk_laft} : QCoh*_{PreStk} → IndCoh^!_{PreStk}`
(right Kan extensions of ∞-categories, homotopy limits) only for injectively fibrant diagrams;
the homotopy-correct right Kan extension of `IndCohTheory`'s functors is not in the library.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.8, unnumbered.
Catalogue: ht-con-right-kan-extension-of-from-schemes-to-prestacks-prestklaft. -/
noncomputable def Upsilon.prestack [HasTerminal S] {P : IndCohTheory.{w, u} S} (Υ : P.Upsilon)
    {Pre : Type*} [Category Pre] (ι : S ⥤ Pre) [ι.op.HasRightKanExtension P.qcoh]
    [ι.op.HasRightKanExtension P.indCoh] :
    ι.op.rightKanExtension P.qcoh ⟶ ι.op.rightKanExtension P.indCoh :=
  (ι.op.rightKanExtension P.indCoh).liftOfIsRightKanExtension
    (ι.op.rightKanExtensionCounit P.indCoh) _ (ι.op.rightKanExtensionCounit P.qcoh ≫ Υ.app)

end IndCohTheory

end AlgebraicGeometry
