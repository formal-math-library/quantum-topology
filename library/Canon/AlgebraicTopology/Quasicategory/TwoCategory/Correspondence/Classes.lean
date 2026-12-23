import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Bicategory.Span.Basic
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Assoc
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.CategoryTheory.Widesubcategory

universe v v' u u' w w' w''

open CategoryTheory Limits Opposite Bicategory

namespace CategoryTheory

/-- Classes `vert`, `horiz` of morphisms of `C` containing identities, closed under composition and
isomorphism, such that a vertical and a horizontal map with common target have a fibre product, the
base change of a horizontal map along a vertical one is horizontal, and the base change of a
vertical map along a horizontal one is vertical.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.1.1.
Catalogue: ht-def-admissible-triple-of-classes-of-1-morphisms-vert-horiz-adm. -/
structure CorrespondenceClasses (C : Type u) [Category.{v} C] where
  /-- The vertical maps `vert`. -/
  vert : MorphismProperty C
  /-- The horizontal maps `horiz`. -/
  horiz : MorphismProperty C
  /-- Vertical maps contain the identities and are closed under composition. -/
  [vert_isMultiplicative : vert.IsMultiplicative]
  /-- Horizontal maps contain the identities and are closed under composition. -/
  [horiz_isMultiplicative : horiz.IsMultiplicative]
  /-- Vertical maps are closed under isomorphism. -/
  [vert_respectsIso : vert.RespectsIso]
  /-- Horizontal maps are closed under isomorphism. -/
  [horiz_respectsIso : horiz.RespectsIso]
  /-- A horizontal and a vertical map with common target have a fibre product. -/
  [horiz_hasPullbacksAgainst : horiz.HasPullbacksAgainst vert]
  /-- The base change of a horizontal map along a vertical map is horizontal. -/
  [horiz_isStableUnderBaseChangeAgainst : horiz.IsStableUnderBaseChangeAgainst vert]
  /-- The base change of a vertical map along a horizontal map is vertical. -/
  [vert_isStableUnderBaseChangeAgainst : vert.IsStableUnderBaseChangeAgainst horiz]

attribute [instance] CorrespondenceClasses.vert_isMultiplicative
  CorrespondenceClasses.horiz_isMultiplicative CorrespondenceClasses.vert_respectsIso
  CorrespondenceClasses.horiz_respectsIso CorrespondenceClasses.horiz_hasPullbacksAgainst
  CorrespondenceClasses.horiz_isStableUnderBaseChangeAgainst
  CorrespondenceClasses.vert_isStableUnderBaseChangeAgainst

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- An admissible triple `(vert, horiz, adm)`: correspondence classes with a third class
`adm ⊆ vert ∩ horiz`. This class contains the identities, is closed under composition and
isomorphism, and is stable under base change along vertical and along horizontal maps.
It also has a cancellation property: if `f ≫ g` and `g` lie in `adm` then so does `f`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.1.1.
Catalogue: ht-def-admissible-triple-of-classes-of-1-morphisms-vert-horiz-adm. -/
structure AdmissibleTriple (C : Type u) [Category.{v} C] extends CorrespondenceClasses C where
  /-- The admissible maps `adm`. -/
  adm : MorphismProperty C
  /-- Admissible maps are vertical. -/
  adm_le_vert : adm ≤ vert
  /-- Admissible maps are horizontal. -/
  adm_le_horiz : adm ≤ horiz
  /-- Admissible maps contain the identities and are closed under composition. -/
  [adm_isMultiplicative : adm.IsMultiplicative]
  /-- Admissible maps are closed under isomorphism. -/
  [adm_respectsIso : adm.RespectsIso]
  /-- The base change of an admissible map along a vertical map is admissible. -/
  [adm_isStableUnderBaseChangeAgainst_vert : adm.IsStableUnderBaseChangeAgainst vert]
  /-- The base change of an admissible map along a horizontal map is admissible. -/
  [adm_isStableUnderBaseChangeAgainst_horiz : adm.IsStableUnderBaseChangeAgainst horiz]
  /-- 2-out-of-3 for `adm`: if `f ≫ g` and `g` are admissible, so is `f`. -/
  [adm_hasOfPostcompProperty : adm.HasOfPostcompProperty adm]

attribute [instance] AdmissibleTriple.adm_isMultiplicative AdmissibleTriple.adm_respectsIso
  AdmissibleTriple.adm_isStableUnderBaseChangeAgainst_vert
  AdmissibleTriple.adm_isStableUnderBaseChangeAgainst_horiz
  AdmissibleTriple.adm_hasOfPostcompProperty

/-- The defect of Cartesianness of a commutative square: the comparison map from its corner `P` to
the fibre product `X ×_Z Y` of the other two legs.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.4.1, unnumbered.
Catalogue: ht-def-defect-of-cartesianness-of-a-commutative-square. -/
noncomputable def CommSq.defect {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (sq : CommSq fst snd f g) [HasPullback f g] : P ⟶ pullback f g :=
  pullback.lift fst snd sq.w

/-- The (2,1)-category of correspondences `Corr(C)_{vert;horiz}`: its objects are those of `C`; its
bicategory structure is `Corr.bicategory`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.3.3.
See more: Gaitsgory–Rozenblyum, vol. I, Part III, Introduction, §1.2, unnumbered.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.3.3, unnumbered.
Catalogue: ht-def-1-category-of-correspondences. -/
structure Corr (K : CorrespondenceClasses C) where
  /-- The underlying object of `C`. -/
  obj : C

namespace Corr

variable {K : CorrespondenceClasses C}

/-- The composite of two correspondences is isomorphic to any correspondence built on another
pullback square of the inner legs.
See more: Gaitsgory–Rozenblyum, vol. I, Part III, Introduction, §1.2, unnumbered.
Catalogue: ht-def-1-category-of-correspondences. -/
@[simps!]
noncomputable def compIsoOfIsPullback {X Y Z : C} {s : Span K.horiz K.vert X Y}
    {t : Span K.horiz K.vert Y Z} (u : Span K.horiz K.vert X Z) {fst : u.apex ⟶ s.apex}
    {snd : u.apex ⟶ t.apex} (h : IsPullback fst snd s.r t.l) (hl : fst ≫ s.l = u.l)
    (hr : snd ≫ t.r = u.r) : s.comp t ≅ u :=
  Span.mkIso ((IsPullback.of_hasPullback _ _).isoIsPullback _ _ h)
    (by rw [Span.comp_l, ← hl]; exact IsPullback.isoIsPullback_hom_fst_assoc _ _ _ _ _)
    (by rw [Span.comp_r, ← hr]; exact IsPullback.isoIsPullback_hom_snd_assoc _ _ _ _ _)

/-- The simp set of `compCongr`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.3.3, unnumbered.
Catalogue: ht-def-1-category-of-correspondences. -/
local macro "compCongr_simp" : tactic =>
  `(tactic| simp only [
    Category.assoc, limit.lift_π, PullbackCone.mk_π_app, limit.lift_π_assoc, cospan_left,
    ← Span.comp_hom, Iso.hom_inv_id, Span.id_hom, Category.comp_id, Category.id_comp,
    cospan_right, Iso.inv_hom_id, Span.comp_l, Span.Hom.hom_l, Span.comp_r, Span.Hom.hom_r])

set_option backward.isDefEq.respectTransparency false in
/-- Composition of correspondences is functorial in isomorphisms of correspondences.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.3.3, unnumbered.
Catalogue: ht-def-1-category-of-correspondences. -/
@[simps!]
noncomputable def compCongr {X Y Z : C} {s s' : Span K.horiz K.vert X Y}
    {t t' : Span K.horiz K.vert Y Z} (e : s ≅ s') (e' : t ≅ t') : s.comp t ≅ s'.comp t' :=
  Span.mkIso
    { hom := pullback.map _ _ _ _ e.hom.hom e'.hom.hom (𝟙 Y)
        (by rw [Category.comp_id, Span.Hom.hom_r]) (by rw [Category.comp_id, Span.Hom.hom_l])
      inv := pullback.map _ _ _ _ e.inv.hom e'.inv.hom (𝟙 Y)
        (by rw [Category.comp_id, Span.Hom.hom_r]) (by rw [Category.comp_id, Span.Hom.hom_l])
      hom_inv_id := by apply pullback.hom_ext <;> compCongr_simp
      inv_hom_id := by apply pullback.hom_ext <;> compCongr_simp }
    (by compCongr_simp) (by compCongr_simp)

/-- The associator: the isomorphism of correspondences `(s ∘ t) ∘ u ≅ s ∘ (t ∘ u)` given by
`pullbackAssoc`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.3.3, unnumbered.
Catalogue: ht-def-1-category-of-correspondences. -/
@[simps!]
noncomputable def assocIso {W X Y Z : C} (s : Span K.horiz K.vert W X)
    (t : Span K.horiz K.vert X Y) (u : Span K.horiz K.vert Y Z) :
    (s.comp t).comp u ≅ s.comp (t.comp u) :=
  haveI : HasPullback (pullback.snd s.r t.l ≫ t.r) u.l :=
    inferInstanceAs (HasPullback (s.comp t).r u.l)
  haveI : HasPullback s.r (pullback.fst t.r u.l ≫ t.l) :=
    inferInstanceAs (HasPullback s.r (t.comp u).l)
  Span.mkIso (pullbackAssoc s.r t.l t.r u.l)
    (pullbackAssoc_hom_fst_assoc _ _ _ _ _) (pullbackAssoc_hom_snd_snd_assoc _ _ _ _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The left unitor: composing with the identity correspondence `X ← X → X`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.3.3, unnumbered.
Catalogue: ht-def-1-category-of-correspondences. -/
@[simps!]
noncomputable def idCompIso {X Y : C} (s : Span K.horiz K.vert X Y) :
    (Span.id X).comp s ≅ s :=
  Span.mkIso
    { hom := pullback.snd _ _
      inv := pullback.lift s.l (𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm)
      hom_inv_id := pullback.hom_ext
        (by rw [Category.assoc, pullback.lift_fst, Category.id_comp]
            exact pullback.condition.symm.trans (Category.comp_id _))
        (by rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp])
      inv_hom_id := pullback.lift_snd _ _ _ }
    pullback.condition.symm rfl

set_option backward.isDefEq.respectTransparency false in
/-- The right unitor: composing with the identity correspondence `Y ← Y → Y`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.3.3, unnumbered.
Catalogue: ht-def-1-category-of-correspondences. -/
@[simps!]
noncomputable def compIdIso {X Y : C} (s : Span K.horiz K.vert X Y) :
    s.comp (Span.id Y) ≅ s :=
  Span.mkIso
    { hom := pullback.fst _ _
      inv := pullback.lift (𝟙 _) s.r ((Category.id_comp _).trans (Category.comp_id _).symm)
      hom_inv_id := pullback.hom_ext
        (by rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp])
        (by rw [Category.assoc, pullback.lift_snd, Category.id_comp]
            exact pullback.condition.trans (Category.comp_id _)) 
      inv_hom_id := pullback.lift_fst _ _ _ }
    rfl pullback.condition

section

set_option allowUnsafeReducibility true in
attribute [local reducible] Span.comp Span.id

section NotationPlumbing

/-- `pullback.hom_ext` with the `HasPullback` instance found by unification (a proof device of the
coherence proofs).
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.3.3, unnumbered.
Catalogue: ht-def-1-category-of-correspondences. -/
private theorem pullback_hom_ext {X Y Z W : C} {f : X ⟶ Z} {g : Y ⟶ Z} {_ : HasPullback f g}
    {k l : W ⟶ pullback f g} (h₀ : k ≫ pullback.fst f g = l ≫ pullback.fst f g)
    (h₁ : k ≫ pullback.snd f g = l ≫ pullback.snd f g) : k = l :=
  pullback.hom_ext h₀ h₁

end NotationPlumbing

/-- The simp set of the coherence proofs.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.3.3, unnumbered.
Catalogue: ht-def-1-category-of-correspondences. -/
local macro "corr_simp" : tactic =>
  `(tactic| simp only [
    coreCategory_id_iso, compCongr_hom_hom, Iso.refl_hom, Span.id_hom, pullback.map_id,
    Category.id_comp, coreCategory_comp_iso, Iso.trans_hom, Span.comp_hom, limit.lift_π,
    PullbackCone.mk_π_app, Category.comp_id, Category.assoc, limit.lift_π_assoc, cospan_right,
    idCompIso, Core.isoMk_hom_iso, Core.isoMk_inv_iso, Iso.symm_hom, Span.mkIso_hom_hom,
    Span.mkIso_inv_hom, Span.Hom.hom_l, assocIso_hom_hom, assocIso_inv_hom,
    pullbackAssoc_inv_fst_fst, pullbackAssoc_hom_fst, pullbackAssoc_inv_fst_snd,
    pullbackAssoc_hom_snd_fst, pullbackAssoc_inv_snd, pullbackAssoc_hom_snd_snd_assoc,
    cospan_left, compIdIso, Span.Hom.hom_r, pullbackAssoc_inv_fst_fst_assoc,
    pullbackAssoc_hom_snd_snd, pullbackAssoc_hom_snd_fst_assoc, pullbackAssoc_hom_fst_assoc])

/-- `corr_simp` with the pullback square read from right to left.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.3.3, unnumbered.
Catalogue: ht-def-1-category-of-correspondences. -/
local macro "corr_simp_cond" : tactic =>
  `(tactic| simp only [
    coreCategory_id_iso, compCongr_hom_hom, Iso.refl_hom, Span.id_hom, pullback.map_id,
    Category.id_comp, coreCategory_comp_iso, Iso.trans_hom, Span.comp_hom, limit.lift_π,
    PullbackCone.mk_π_app, Category.comp_id, Category.assoc, limit.lift_π_assoc, cospan_right,
    idCompIso, Core.isoMk_hom_iso, Core.isoMk_inv_iso, Iso.symm_hom, Span.mkIso_hom_hom,
    Span.mkIso_inv_hom, Span.Hom.hom_l, assocIso_hom_hom, assocIso_inv_hom,
    pullbackAssoc_inv_fst_fst, pullbackAssoc_hom_fst, pullbackAssoc_inv_fst_snd,
    pullbackAssoc_hom_snd_fst, pullbackAssoc_inv_snd, pullbackAssoc_hom_snd_snd_assoc,
    cospan_left, compIdIso, Span.Hom.hom_r, pullbackAssoc_inv_fst_fst_assoc,
    pullbackAssoc_hom_snd_snd, pullbackAssoc_hom_snd_fst_assoc, pullbackAssoc_hom_fst_assoc,
    ← pullback.condition])

/-- `corr_simp` with the pullback square read from left to right.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.3.3, unnumbered.
Catalogue: ht-def-1-category-of-correspondences. -/
local macro "corr_simp_cond'" : tactic =>
  `(tactic| simp only [
    coreCategory_id_iso, compCongr_hom_hom, Iso.refl_hom, Span.id_hom, pullback.map_id,
    Category.id_comp, coreCategory_comp_iso, Iso.trans_hom, Span.comp_hom, limit.lift_π,
    PullbackCone.mk_π_app, Category.comp_id, Category.assoc, limit.lift_π_assoc, cospan_right,
    idCompIso, Core.isoMk_hom_iso, Core.isoMk_inv_iso, Iso.symm_hom, Span.mkIso_hom_hom,
    Span.mkIso_inv_hom, Span.Hom.hom_l, assocIso_hom_hom, assocIso_inv_hom,
    pullbackAssoc_inv_fst_fst, pullbackAssoc_hom_fst, pullbackAssoc_inv_fst_snd,
    pullbackAssoc_hom_snd_fst, pullbackAssoc_inv_snd, pullbackAssoc_hom_snd_snd_assoc,
    cospan_left, compIdIso, Span.Hom.hom_r, pullbackAssoc_inv_fst_fst_assoc,
    pullbackAssoc_hom_snd_snd, pullbackAssoc_hom_snd_fst_assoc, pullbackAssoc_hom_fst_assoc,
    pullback.condition])

/-- Reduce an equation of 2-cells to its components on the iterated pullbacks.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.3.3, unnumbered.
Catalogue: ht-def-1-category-of-correspondences. -/
local macro "corr_coh" : tactic =>
  `(tactic| (
    intros
    ext
    all_goals (try corr_simp)
    all_goals (repeat' apply pullback_hom_ext)
    all_goals first | (corr_simp; done) | (corr_simp_cond; done) | corr_simp_cond'))

set_option backward.isDefEq.respectTransparency false in
/-- `Corr K` is a locally groupoidal bicategory: 1-morphisms `X ⟶ Y` are the correspondences
`Span K.horiz K.vert X Y`, 2-morphisms are their isomorphisms (`Core`), composition is
`Span.comp`, the associator is `pullbackAssoc` and the unitors are the projections from the
pullbacks along identities.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.3.3.
See more: Gaitsgory–Rozenblyum, vol. I, Part III, Introduction, §1.2, unnumbered.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.3.3, unnumbered.
Catalogue: ht-def-1-category-of-correspondences. -/
noncomputable instance bicategory : Bicategory.{v, max u v} (Corr K) where
  Hom X Y := Core (Span K.horiz K.vert X.obj Y.obj)
  id X := ⟨Span.id X.obj⟩
  comp s t := ⟨s.of.comp t.of⟩
  homCategory X Y := (inferInstance : Groupoid (Core (Span K.horiz K.vert X.obj Y.obj))).toCategory
  whiskerLeft s _ _ η := CoreHom.mk (compCongr (Iso.refl s.of) (CoreHom.iso η))
  whiskerRight η t := CoreHom.mk (compCongr (CoreHom.iso η) (Iso.refl t.of))
  associator s t u := Core.isoMk (assocIso s.of t.of u.of)
  leftUnitor s := Core.isoMk (idCompIso s.of)
  rightUnitor s := Core.isoMk (compIdIso s.of)
  whiskerLeft_id := by corr_coh
  whiskerLeft_comp := by corr_coh
  id_whiskerLeft := by corr_coh
  comp_whiskerLeft := by corr_coh
  id_whiskerRight := by corr_coh
  comp_whiskerRight := by corr_coh
  whiskerRight_id := by corr_coh
  whiskerRight_comp := by corr_coh
  whisker_assoc := by corr_coh
  whisker_exchange := by corr_coh
  pentagon := by corr_coh
  triangle := by corr_coh

section NotationPlumbing

variable {a b c d : Corr K}

/-- Two 2-morphisms of `Corr K` agree if their maps of apexes agree.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.3.3, unnumbered.
Catalogue: ht-def-1-category-of-correspondences. -/
theorem hom₂_ext {X Y : Corr K} {s t : Core (Span K.horiz K.vert X.obj Y.obj)} {η θ : s ⟶ t}
    (h : (CoreHom.iso η).hom.hom = (CoreHom.iso θ).hom.hom) : η = θ :=
  Core.hom_ext (Span.hom_ext h)

/-- The identity 1-morphism of `Corr K` is the identity span.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.3.3, unnumbered.
Catalogue: ht-def-1-category-of-correspondences. -/
@[simp] theorem id_of (a : Corr K) : (𝟙 a : a ⟶ a).of = Span.id a.obj := rfl

/-- Composition of 1-morphisms of `Corr K` is `Span.comp`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.3.3, unnumbered.
Catalogue: ht-def-1-category-of-correspondences. -/
@[simp] theorem comp_of (f : a ⟶ b) (g : b ⟶ c) : (f ≫ g).of = f.of.comp g.of := rfl

/-- The identity 2-morphism is the identity isomorphism of spans.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.3.3, unnumbered.
Catalogue: ht-def-1-category-of-correspondences. -/
@[simp] theorem id₂_iso (f : a ⟶ b) : CoreHom.iso (𝟙 f) = Iso.refl f.of := rfl

/-- Vertical composition of 2-morphisms is composition of isomorphisms of spans.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.3.3, unnumbered.
Catalogue: ht-def-1-category-of-correspondences. -/
@[simp] theorem comp₂_iso {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    CoreHom.iso (η ≫ θ) = CoreHom.iso η ≪≫ CoreHom.iso θ := rfl

/-- Left whiskering is `compCongr` with the identity on the left.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.3.3, unnumbered.
Catalogue: ht-def-1-category-of-correspondences. -/
@[simp] theorem whiskerLeft_iso (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    CoreHom.iso (f ◁ η) = compCongr (Iso.refl f.of) (CoreHom.iso η) := rfl

/-- Right whiskering is `compCongr` with the identity on the right.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.3.3, unnumbered.
Catalogue: ht-def-1-category-of-correspondences. -/
@[simp] theorem whiskerRight_iso {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    CoreHom.iso (η ▷ h) = compCongr (CoreHom.iso η) (Iso.refl h.of) := rfl

/-- The associator is `assocIso`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.3.3, unnumbered.
Catalogue: ht-def-1-category-of-correspondences. -/
@[simp] theorem associator_hom_iso (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    CoreHom.iso (α_ f g h).hom = assocIso f.of g.of h.of := rfl

/-- The inverse associator is `assocIso` reversed.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.3.3, unnumbered.
Catalogue: ht-def-1-category-of-correspondences. -/
@[simp] theorem associator_inv_iso (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    CoreHom.iso (α_ f g h).inv = (assocIso f.of g.of h.of).symm := rfl

/-- The left unitor is `idCompIso`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.3.3, unnumbered.
Catalogue: ht-def-1-category-of-correspondences. -/
@[simp] theorem leftUnitor_hom_iso (f : a ⟶ b) : CoreHom.iso (λ_ f).hom = idCompIso f.of := rfl

/-- The inverse left unitor is `idCompIso` reversed.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.3.3, unnumbered.
Catalogue: ht-def-1-category-of-correspondences. -/
@[simp] theorem leftUnitor_inv_iso (f : a ⟶ b) :
    CoreHom.iso (λ_ f).inv = (idCompIso f.of).symm := rfl

/-- The right unitor is `compIdIso`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.3.3, unnumbered.
Catalogue: ht-def-1-category-of-correspondences. -/
@[simp] theorem rightUnitor_hom_iso (f : a ⟶ b) : CoreHom.iso (ρ_ f).hom = compIdIso f.of := rfl

/-- The inverse right unitor is `compIdIso` reversed.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.3.3, unnumbered.
Catalogue: ht-def-1-category-of-correspondences. -/
@[simp] theorem rightUnitor_inv_iso (f : a ⟶ b) :
    CoreHom.iso (ρ_ f).inv = (compIdIso f.of).symm := rfl

end NotationPlumbing

end

end Corr

/-- The homotopy category of the (2,1)-category `Corr K`: objects of `C`, morphisms isomorphism
classes of correspondences, composition by fibre product. This is not GR's `Corr(C)_{vert;horiz}`,
which keeps the invertible 2-morphisms (that is `Corr K`); functors out of `Corr K` into an ordinary
category factor through it.
See more: Gaitsgory–Rozenblyum, vol. I, Part III, Introduction, §1.2, unnumbered.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.3.3, unnumbered.
Catalogue: ht-def-1-category-of-correspondences. -/
structure HoCorr (K : CorrespondenceClasses C) where
  /-- The underlying object of `C`. -/
  obj : C

namespace HoCorr

variable {K : CorrespondenceClasses C}

open Corr

/-- `HoCorr K` is a category; the unit and associativity laws come from the unitors and the
associator of `Corr K`.
See more: Gaitsgory–Rozenblyum, vol. I, Part III, Introduction, §1.2, unnumbered.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §1.3.3, unnumbered.
Catalogue: ht-def-1-category-of-correspondences. -/
noncomputable instance category : Category.{max u v} (HoCorr K) where
  Hom X Y := Quotient (isIsomorphicSetoid (Span K.horiz K.vert X.obj Y.obj))
  id X := ⟦Span.id X.obj⟧
  comp := Quotient.map₂ Span.comp fun _ _ h _ _ h' =>
    h.elim fun e => h'.elim fun e' => ⟨compCongr e e'⟩
  id_comp := by
    rintro X Y ⟨s⟩
    exact Quotient.sound ⟨idCompIso s⟩
  comp_id := by
    rintro X Y ⟨s⟩
    exact Quotient.sound ⟨compIdIso s⟩
  assoc := by
    rintro W X Y Z ⟨s⟩ ⟨t⟩ ⟨u⟩
    exact Quotient.sound ⟨assocIso s t u⟩

end HoCorr

namespace Corr

variable {K : CorrespondenceClasses C}

section DefinitionObligations

/-- A 2-morphism of `Corr K` into a correspondence with monomorphic left leg is unique (a proof
device for the coherence laws of `vertFunctor`).
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.1, unnumbered.
Catalogue: ht-not-restrictions-adm-adm-of-a-bivariant-functor-adm-vert-horiz. -/
private theorem hom₂_eq_of_mono_l {X Y : Corr K} {s t : X ⟶ Y} (ht : Mono t.of.l) (η θ : s ⟶ t) :
    η = θ :=
  hom₂_ext ((cancel_mono t.of.l).1
    ((CoreHom.iso η).hom.hom_l.trans (CoreHom.iso θ).hom.hom_l.symm))

/-- A 2-morphism of `Corr K` into a correspondence with monomorphic right leg is unique (a proof
device for the coherence laws of `horizFunctor`).
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.1, unnumbered.
Catalogue: ht-not-restrictions-adm-adm-of-a-bivariant-functor-adm-vert-horiz. -/
private theorem hom₂_eq_of_mono_r {X Y : Corr K} {s t : X ⟶ Y} (ht : Mono t.of.r) (η θ : s ⟶ t) :
    η = θ :=
  hom₂_ext ((cancel_mono t.of.r).1
    ((CoreHom.iso η).hom.hom_r.trans (CoreHom.iso θ).hom.hom_r.symm))

end DefinitionObligations

/-- The vertical maps of a subclass `P ≤ vert` as correspondences `X ← X → Y`: the pseudofunctor
`C_P → Corr(C)_{vert;horiz}` out of the locally discrete bicategory of `C_P`, with `mapComp` the
isomorphism to the composite given by the pullback square of `f` along an identity.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.1, unnumbered.
Catalogue: ht-not-restrictions-adm-adm-of-a-bivariant-functor-adm-vert-horiz. -/
noncomputable def vertFunctor (P : MorphismProperty C) [P.IsMultiplicative] (hP : P ≤ K.vert) :
    LocallyDiscrete (WideSubcategory P) ⥤ᵖ Corr K :=
  LocallyDiscrete.mkPseudofunctor (fun X => ⟨X.obj⟩)
    (fun f => ⟨⟨_, 𝟙 _, f.1, K.horiz.id_mem _, hP _ f.2⟩⟩)
    (fun _ => Iso.refl _)
    (fun f g => Core.isoMk (compIsoOfIsPullback
      (s := ⟨_, 𝟙 _, f.1, K.horiz.id_mem _, hP _ f.2⟩)
      (t := ⟨_, 𝟙 _, g.1, K.horiz.id_mem _, hP _ g.2⟩) _ (IsPullback.of_id_fst (f := f.1))
      (Category.id_comp _) rfl).symm)
    (fun _ _ _ => hom₂_eq_of_mono_l (inferInstanceAs (Mono (𝟙 _))) _ _)
    (fun _ => hom₂_eq_of_mono_l (inferInstanceAs (Mono (𝟙 _))) _ _)
    (fun _ => hom₂_eq_of_mono_l (inferInstanceAs (Mono (𝟙 _))) _ _)

/-- The horizontal maps of a subclass `P ≤ horiz`, reversed, as correspondences `Y ← X → X`: the
pseudofunctor `(C_P)^op → Corr(C)_{vert;horiz}` out of the locally discrete bicategory of
`(C_P)^op`, with `mapComp` given by the pullback square of `g` along an identity.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.1, unnumbered.
Catalogue: ht-not-restrictions-adm-adm-of-a-bivariant-functor-adm-vert-horiz. -/
noncomputable def horizFunctor (P : MorphismProperty C) [P.IsMultiplicative] (hP : P ≤ K.horiz) :
    LocallyDiscrete (WideSubcategory P)ᵒᵖ ⥤ᵖ Corr K :=
  LocallyDiscrete.mkPseudofunctor (fun X => ⟨X.unop.obj⟩)
    (fun f => ⟨⟨_, f.unop.1, 𝟙 _, hP _ f.unop.2, K.vert.id_mem _⟩⟩)
    (fun _ => Iso.refl _)
    (fun f g => Core.isoMk (compIsoOfIsPullback
      (s := ⟨_, f.unop.1, 𝟙 _, hP _ f.unop.2, K.vert.id_mem _⟩)
      (t := ⟨_, g.unop.1, 𝟙 _, hP _ g.unop.2, K.vert.id_mem _⟩) _
      (IsPullback.of_id_snd (f := g.unop.1)) rfl (Category.id_comp _)).symm)
    (fun _ _ _ => hom₂_eq_of_mono_r (inferInstanceAs (Mono (𝟙 _))) _ _)
    (fun _ => hom₂_eq_of_mono_r (inferInstanceAs (Mono (𝟙 _))) _ _)
    (fun _ => hom₂_eq_of_mono_r (inferInstanceAs (Mono (𝟙 _))) _ _)

end Corr

namespace HoCorr

variable {K : CorrespondenceClasses C}

open Corr

/-- The 1-truncation of `Corr.vertFunctor`: the vertical maps of a subclass `P ≤ vert` as classes
of correspondences `X ← X → Y` in the homotopy category `HoCorr K`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.1, unnumbered.
Catalogue: ht-not-restrictions-adm-adm-of-a-bivariant-functor-adm-vert-horiz. -/
noncomputable def vertFunctor (P : MorphismProperty C) [P.IsMultiplicative] (hP : P ≤ K.vert) :
    WideSubcategory P ⥤ HoCorr K where
  obj X := ⟨X.obj⟩
  map f := ⟦(⟨_, 𝟙 _, f.1, K.horiz.id_mem _, hP _ f.2⟩ : Span K.horiz K.vert _ _)⟧
  map_id _ := rfl
  map_comp f g := (Quotient.sound (Nonempty.intro (compIsoOfIsPullback
    (s := ⟨_, 𝟙 _, f.1, K.horiz.id_mem _, hP _ f.2⟩)
    (t := ⟨_, 𝟙 _, g.1, K.horiz.id_mem _, hP _ g.2⟩) _ (IsPullback.of_id_fst (f := f.1))
    (Category.id_comp _) rfl))).symm

/-- The 1-truncation of `Corr.horizFunctor`: the horizontal maps of a subclass `P ≤ horiz`,
reversed, as classes of correspondences `Y ← X → X` in the homotopy category `HoCorr K`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.1, unnumbered.
Catalogue: ht-not-restrictions-adm-adm-of-a-bivariant-functor-adm-vert-horiz. -/
noncomputable def horizFunctor (P : MorphismProperty C) [P.IsMultiplicative] (hP : P ≤ K.horiz) :
    (WideSubcategory P)ᵒᵖ ⥤ HoCorr K where
  obj X := ⟨X.unop.obj⟩
  map f :=
    ⟦(⟨_, f.unop.1, 𝟙 _, hP _ f.unop.2, K.vert.id_mem _⟩ : Span K.horiz K.vert _ _)⟧
  map_id _ := rfl
  map_comp f g := (Quotient.sound (Nonempty.intro (compIsoOfIsPullback
    (s := ⟨_, f.unop.1, 𝟙 _, hP _ f.unop.2, K.vert.id_mem _⟩)
    (t := ⟨_, g.unop.1, 𝟙 _, hP _ g.unop.2, K.vert.id_mem _⟩) _
    (IsPullback.of_id_snd (f := g.unop.1)) rfl (Category.id_comp _)))).symm

end HoCorr

namespace CorrespondenceClasses

/-- A functor preserves correspondence classes if it maps vertical (horizontal) maps to vertical
(horizontal) maps and the fibre-product squares of the axioms to pullback squares.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.2-1.1.3, unnumbered.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.2, unnumbered.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §6.1.1.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §6.1.1, unnumbered.
Catalogue: ht-con-induced-functor-f-adm-vert-horiz-corr-c-adm-vert-horiz-corr.
Catalogue: ht-con-functor-of-correspondence-categories-induced-by-a-classes-co. -/
structure Preserves (K : CorrespondenceClasses C) (K' : CorrespondenceClasses D) (F : C ⥤ D) :
    Prop where
  map_vert {X Y : C} {f : X ⟶ Y} : K.vert f → K'.vert (F.map f)
  map_horiz {X Y : C} {f : X ⟶ Y} : K.horiz f → K'.horiz (F.map f)
  map_isPullback {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} :
    IsPullback fst snd f g → K.vert f → K.horiz g →
      IsPullback (F.map fst) (F.map snd) (F.map f) (F.map g)

end CorrespondenceClasses

namespace Corr

variable {K : CorrespondenceClasses C} {K' : CorrespondenceClasses D}

/-- The image `F X ← F A → F Y` of a correspondence under a class-preserving functor.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.2-1.1.3, unnumbered.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.2, unnumbered.
Catalogue: ht-con-induced-functor-f-adm-vert-horiz-corr-c-adm-vert-horiz-corr. -/
abbrev mapSpan (F : C ⥤ D) (hF : K.Preserves K' F) {X Y : C} (s : Span K.horiz K.vert X Y) :
    Span K'.horiz K'.vert (F.obj X) (F.obj Y) :=
  ⟨F.obj s.apex, F.map s.l, F.map s.r, hF.map_horiz s.wl, hF.map_vert s.wr⟩

/-- The image of an isomorphism of correspondences under a class-preserving functor.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.2-1.1.3, unnumbered.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.2, unnumbered.
Catalogue: ht-con-induced-functor-f-adm-vert-horiz-corr-c-adm-vert-horiz-corr. -/
@[simps!]
def mapSpanIso (F : C ⥤ D) (hF : K.Preserves K' F) {X Y : C} {s t : Span K.horiz K.vert X Y}
    (e : s ≅ t) : mapSpan F hF s ≅ mapSpan F hF t :=
  Span.mkIso (F.mapIso ⟨e.hom.hom, e.inv.hom, congrArg Span.Hom.hom e.hom_inv_id,
      congrArg Span.Hom.hom e.inv_hom_id⟩)
    ((F.map_comp _ _).symm.trans (congrArg F.map (Span.Hom.hom_l e.hom)))
    ((F.map_comp _ _).symm.trans (congrArg F.map (Span.Hom.hom_r e.hom)))

/-- A class-preserving functor commutes with composition of correspondences up to isomorphism.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.2-1.1.3, unnumbered.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.2, unnumbered.
Catalogue: ht-con-induced-functor-f-adm-vert-horiz-corr-c-adm-vert-horiz-corr. -/
noncomputable def mapCompIso (F : C ⥤ D) (hF : K.Preserves K' F) {X Y Z : C}
    (s : Span K.horiz K.vert X Y) (t : Span K.horiz K.vert Y Z) :
    (mapSpan F hF s).comp (mapSpan F hF t) ≅ mapSpan F hF (s.comp t) :=
  compIsoOfIsPullback _ (hF.map_isPullback (IsPullback.of_hasPullback s.r t.l) s.wr t.wl)
    (F.map_comp _ _).symm (F.map_comp _ _).symm

section DefinitionObligations

/-- Maps into the image of a fibre product of correspondences are determined by the two legs (a
proof device of the pseudofunctor laws of `Corr.map`).
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.2-1.1.3, unnumbered.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.2, unnumbered.
Catalogue: ht-con-induced-functor-f-adm-vert-horiz-corr-c-adm-vert-horiz-corr.
Catalogue: ht-con-functor-of-correspondence-categories-induced-by-a-classes-co. -/
private theorem map_hom_ext (F : C ⥤ D) (hF : K.Preserves K' F) {X Y Z : C}
    (s : Span K.horiz K.vert X Y) (t : Span K.horiz K.vert Y Z) {W : D}
    {k l : W ⟶ F.obj (pullback s.r t.l)}
    (h₀ : k ≫ F.map (pullback.fst s.r t.l) = l ≫ F.map (pullback.fst s.r t.l))
    (h₁ : k ≫ F.map (pullback.snd s.r t.l) = l ≫ F.map (pullback.snd s.r t.l)) : k = l :=
  (hF.map_isPullback (IsPullback.of_hasPullback s.r t.l) s.wr t.wl).hom_ext h₀ h₁

end DefinitionObligations

section

set_option allowUnsafeReducibility true in
attribute [local reducible] Span.comp Span.id

/-- The simp set of the pseudofunctor axioms.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.2-1.1.3, unnumbered.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.2, unnumbered.
Catalogue: ht-con-induced-functor-f-adm-vert-horiz-corr-c-adm-vert-horiz-corr.
Catalogue: ht-con-functor-of-correspondence-categories-induced-by-a-classes-co. -/
local macro "map_simp" : tactic =>
  `(tactic| simp only [
    comp_of, whiskerLeft_iso, mapSpanIso_hom_hom, compCongr_hom_hom, Iso.refl_hom, Span.id_hom,
    ← Functor.map_comp, limit.lift_π, PullbackCone.mk_π_app, Category.comp_id, mapCompIso,
    comp₂_iso, Core.isoMk_hom_iso, Core.isoMk_inv_iso, Iso.symm_symm_eq, Iso.trans_hom,
    Iso.symm_hom, Span.comp_hom, compIsoOfIsPullback_inv_hom, compIsoOfIsPullback_hom_hom,
    Category.assoc, IsPullback.isoIsPullback_hom_fst, IsPullback.isoIsPullback_inv_fst,
    IsPullback.isoIsPullback_hom_snd, IsPullback.isoIsPullback_inv_snd_assoc, whiskerRight_iso,
    IsPullback.isoIsPullback_inv_fst_assoc, IsPullback.isoIsPullback_inv_snd, associator_hom_iso,
    assocIso_hom_hom, pullbackAssoc_hom_fst, limit.lift_π_assoc, cospan_left,
    pullbackAssoc_hom_snd_fst, pullbackAssoc_hom_snd_snd, id_of, leftUnitor_hom_iso,
    idCompIso_hom_hom, Functor.map_id, Span.mkIso_hom_hom, rightUnitor_hom_iso, compIdIso_hom_hom])

set_option backward.isDefEq.respectTransparency false in
/-- The pseudofunctor `Corr(C)_{vert;horiz} → Corr(D)_{vert;horiz}` induced by a class- and
pullback-preserving functor, applying `F` to both legs and to isomorphisms of spans. The action on
the non-invertible admissible 2-morphisms of `Corr^adm`, and the hypothesis `F_adm : C_adm → D_adm`,
are not realised here. `Corr^adm` exists as `CategoryTheory.CorrAdm K W`, with the inclusion
`CorrAdm.ofCorr : Corr K ⥤ᵖ CorrAdm K W`, in `Canon.AlgebraicGeometry.IndCoh.Correspondence.Proper`,
which imports this module; it asks `W.IsStableUnderBaseChange`, stronger than the stability of `adm`
against `vert` and `horiz` that an `AdmissibleTriple` gives.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.2-1.1.3, unnumbered.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.2, unnumbered.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §6.1.1.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §6.1.1, unnumbered.
Catalogue: ht-con-induced-functor-f-adm-vert-horiz-corr-c-adm-vert-horiz-corr.
Catalogue: ht-con-functor-of-correspondence-categories-induced-by-a-classes-co. -/
noncomputable def map (F : C ⥤ D) (hF : K.Preserves K' F) : Corr K ⥤ᵖ Corr K' where
  obj X := ⟨F.obj X.obj⟩
  map s := ⟨mapSpan F hF s.of⟩
  map₂ η := CoreHom.mk (mapSpanIso F hF (CoreHom.iso η))
  map₂_id _ := hom₂_ext (F.map_id _)
  map₂_comp _ _ := hom₂_ext (F.map_comp _ _)
  mapId X := Core.isoMk (Span.mkIso (Iso.refl (F.obj X.obj))
    ((Category.id_comp _).trans (F.map_id _).symm) ((Category.id_comp _).trans (F.map_id _).symm))
  mapComp s t := Core.isoMk (mapCompIso F hF s.of t.of).symm
  map₂_whisker_left := by
    intros
    apply hom₂_ext
    apply map_hom_ext F hF
    all_goals map_simp
  map₂_whisker_right := by
    intros
    apply hom₂_ext
    apply map_hom_ext F hF
    all_goals map_simp
  map₂_associator := by
    intros
    apply hom₂_ext
    apply map_hom_ext F hF
    · map_simp
    · apply map_hom_ext F hF
      all_goals map_simp
  map₂_left_unitor := by
    intros
    apply hom₂_ext
    map_simp
  map₂_right_unitor := by
    intros
    apply hom₂_ext
    map_simp

end

variable {T : AdmissibleTriple C} {S : Type w} [Bicategory.{w', w''} S]
  (Φ : Corr T.toCorrespondenceClasses ⥤ᵖ S)

/-- `Φ := Φ^adm_{vert;horiz}|_{C_vert}`, the restriction to vertical maps of a pseudofunctor `Φ`
out of `Corr(C)_{vert;horiz}` into a bicategory `S`: the composite with the vertical inclusion.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.1, unnumbered.
Catalogue: ht-not-restrictions-adm-adm-of-a-bivariant-functor-adm-vert-horiz. -/
noncomputable def restrictVert : LocallyDiscrete (WideSubcategory T.vert) ⥤ᵖ S :=
  (vertFunctor T.vert le_rfl).comp Φ

/-- `Φ_! := Φ^adm_{vert;horiz}|_{(C_horiz)^op}`, the shriek restriction to reversed horizontal maps:
the composite of `Φ` with the horizontal inclusion. Being a pseudofunctor out of a locally discrete
bicategory, it uses only the invertible 2-morphisms of `S` (the (2,1)-analogue of GR's `S_{1-Cat}`).
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.1, unnumbered.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §6.1.2.
Catalogue: ht-not-restrictions-adm-adm-of-a-bivariant-functor-adm-vert-horiz.
Catalogue: ht-not-shriek-restriction-of-a-correspondence-category-functor-to-h. -/
noncomputable def restrictShriek : LocallyDiscrete (WideSubcategory T.horiz)ᵒᵖ ⥤ᵖ S :=
  (horizFunctor T.horiz le_rfl).comp Φ

/-- `Φ_adm := Φ|_{C_adm}`, the restriction to admissible maps, through `C_adm ⊆ C_vert`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.1, unnumbered.
Catalogue: ht-not-restrictions-adm-adm-of-a-bivariant-functor-adm-vert-horiz. -/
noncomputable def restrictAdm : LocallyDiscrete (WideSubcategory T.adm) ⥤ᵖ S :=
  (vertFunctor T.adm T.adm_le_vert).comp Φ

/-- `Φ^!_adm := Φ_!|_{(C_adm)^op}`, the shriek restriction to reversed admissible maps, through
`(C_adm)^op ⊆ (C_horiz)^op`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 8, §1.1.1, unnumbered.
Catalogue: ht-not-restrictions-adm-adm-of-a-bivariant-functor-adm-vert-horiz. -/
noncomputable def restrictAdmShriek : LocallyDiscrete (WideSubcategory T.adm)ᵒᵖ ⥤ᵖ S :=
  (horizFunctor T.adm T.adm_le_horiz).comp Φ

end Corr

end CategoryTheory
