import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.Extension
import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.Extension.Sanity
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

universe u

open CategoryTheory Limits Opposite Bicategory

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.Extension

/-- The poset of subsets of `X`, as an object of `Cat`. -/
abbrev powerset (X : Type u) : Cat.{u, u} := Cat.of (Set X)

section Cells

variable {X Y : Type u} {F G : powerset X ⟶ powerset Y}

/-- The value `F(S) ⊆ Y` of a functor of powersets. -/
abbrev app (F : powerset X ⟶ powerset Y) (S : Set X) : Set Y := F.toFunctor.obj S

/-- 2-morphisms between functors of powersets are unique. -/
theorem hom₂_eq (η θ : F ⟶ G) : η = θ := by
  ext S
  exact Subsingleton.elim (α := ULift (PLift (app F S ≤ app G S))) _ _

/-- The 2-morphism `F ⟶ G` of a pointwise inclusion. -/
def cellOfLE (h : ∀ S, app F S ≤ app G S) : F ⟶ G :=
  Cat.Hom₂.ofNatTrans
    { app := fun S => (homOfLE (h S) : app F S ⟶ app G S)
      naturality := fun _ _ _ => rfl }

/-- The isomorphism `F ≅ G` of a pointwise equality. -/
def isoOfLE (h₁ : ∀ S, app F S ≤ app G S)
    (h₂ : ∀ S, app G S ≤ app F S) : F ≅ G where
  hom := cellOfLE h₁
  inv := cellOfLE h₂
  hom_inv_id := hom₂_eq _ _
  inv_hom_id := hom₂_eq _ _

/-- A 2-morphism `F ⟶ G` is invertible as soon as `G ≤ F` pointwise. -/
theorem isIso_of_ge (η : F ⟶ G) (h : ∀ S, app G S ≤ app F S) : IsIso η :=
  ⟨cellOfLE h, hom₂_eq _ _, hom₂_eq _ _⟩

/-- A 2-morphism `F ⟶ G` is a pointwise inclusion. -/
theorem le_of_hom₂ (η : F ⟶ G) (S : Set X) : app F S ≤ app G S :=
  leOfHom (η.toNatTrans.app S)

end Cells

/-- The functor `S ↦ r(l⁻¹ S)` of a correspondence `X ←l Z →r Y` of sets. -/
def pullPush {X Y Z : Type u} (l : Z ⟶ X) (r : Z ⟶ Y) : powerset X ⟶ powerset Y :=
  (Monotone.functor (f := fun S : Set X => r '' (l ⁻¹' S))
    fun _ _ h => Set.image_mono (Set.preimage_mono h)).toCatHom

@[simp]
theorem pullPush_obj {X Y Z : Type u} (l : Z ⟶ X) (r : Z ⟶ Y) (S : Set X) :
    app (pullPush l r) S = r '' (l ⁻¹' S) := rfl

/-- Beck–Chevalley for sets: `g(f⁻¹ S) = r⁻¹(b S)` along a pullback square. -/
theorem image_preimage_of_isPullback {X₁ X₂ X₃ X₄ : Type u} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃}
    {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄} (h : IsPullback t l r b) (S : Set X₂) :
    l '' (t ⁻¹' S) = b ⁻¹' (r '' S) := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨t p, hp, by simpa using congrArg (fun f => f p) h.w⟩
  · rintro ⟨x, hx, hxy⟩
    obtain ⟨p, rfl, rfl⟩ := Types.exists_of_isPullback h x y hxy
    exact ⟨p, hx, rfl⟩

/-- Transport along a map of correspondences: `r(l⁻¹ S) ⊆ r'(l'⁻¹ S)` when `e ≫ l' = l`,
`e ≫ r' = r`. -/
theorem image_preimage_le_of_hom {X Y Z Z' : Type u} {l : Z ⟶ X} {r : Z ⟶ Y} {l' : Z' ⟶ X}
    {r' : Z' ⟶ Y} (e : Z ⟶ Z') (hl : e ≫ l' = l) (hr : e ≫ r' = r) (S : Set X) :
    r '' (l ⁻¹' S) ⊆ r' '' (l' ⁻¹' S) := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨e z, ?_, ?_⟩
  · change (e ≫ l') z ∈ S
    rwa [hl]
  · change (e ≫ r') z = r z
    rw [hr]

/-- Pull-push along a composite of correspondences is the composite of the pull-pushes. -/
theorem image_preimage_comp {X Y Z A B P : Type u} {sl : A ⟶ X} {sr : A ⟶ Y} {tl : B ⟶ Y}
    {tr : B ⟶ Z} {fst : P ⟶ A} {snd : P ⟶ B} (h : IsPullback fst snd sr tl) (S : Set X) :
    (snd ≫ tr) '' ((fst ≫ sl) ⁻¹' S) = tr '' (tl ⁻¹' (sr '' (sl ⁻¹' S))) := by
  rw [← image_preimage_of_isPullback h]
  ext z
  simp only [Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨snd p, ⟨p, hp, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, rfl⟩

variable (K : CorrespondenceClasses (Type u))

/-- The pull-push pseudofunctor `Corr(Set)_{vert;horiz} → Cat`: `X ↦ Set X`, a correspondence
`X ←l Z →r Y` to `S ↦ r(l⁻¹ S)`; its composition isomorphisms are Beck–Chevalley for the chosen
pullbacks. -/
noncomputable def corrPowerset : Corr K ⥤ᵖ Cat.{u, u} where
  obj X := powerset X.obj
  map s := pullPush s.of.l s.of.r
  map₂ η := cellOfLE (image_preimage_le_of_hom (CoreHom.iso η).hom.hom
    (CoreHom.iso η).hom.hom_l (CoreHom.iso η).hom.hom_r)
  map₂_id _ := hom₂_eq _ _
  map₂_comp _ _ := hom₂_eq _ _
  mapId X := isoOfLE (fun S => by rintro _ ⟨x, hx, rfl⟩; exact hx)
    (fun S x hx => ⟨x, hx, rfl⟩)
  mapComp s t := isoOfLE
    (fun S => (image_preimage_comp (IsPullback.of_hasPullback s.of.r t.of.l) S).le)
    (fun S => (image_preimage_comp (IsPullback.of_hasPullback s.of.r t.of.l) S).ge)
  map₂_whisker_left _ _ _ _ := hom₂_eq _ _
  map₂_whisker_right _ _ := hom₂_eq _ _
  map₂_associator _ _ _ := hom₂_eq _ _
  map₂_left_unitor _ := hom₂_eq _ _
  map₂_right_unitor _ := hom₂_eq _ _

section Functoriality

variable {X Y Z : Type u}

@[simp]
theorem app_comp (F : powerset X ⟶ powerset Y) (G : powerset Y ⟶ powerset Z) (S : Set X) :
    app (F ≫ G) S = app G (app F S) := rfl

@[simp]
theorem app_id (S : Set X) : app (𝟙 (powerset X)) S = S := rfl

variable {T : AdmissibleTriple (Type u)}

@[simp]
theorem app_restrictVert (f : X ⟶ Y) (hf : T.vert f) (S : Set X) :
    app ((Corr.restrictVert (corrPowerset T.toCorrespondenceClasses)).map (T.vert.locHom f hf))
      S = f '' ((𝟙 X) ⁻¹' S) := rfl

@[simp]
theorem app_restrictShriek (f : X ⟶ Y) (hf : T.horiz f) (S : Set Y) :
    app ((Corr.restrictShriek (corrPowerset T.toCorrespondenceClasses)).map
      (T.horiz.locHomOp f hf)) S = (𝟙 X) '' (f ⁻¹' S) := rfl

end Functoriality

@[simp]
theorem image_id' {X : Type u} (S : Set X) : (𝟙 X) '' S = S := Set.image_id S

@[simp]
theorem preimage_id' {X : Type u} (S : Set X) : (𝟙 X) ⁻¹' S = S := rfl

/-- GR's classes on sets: all maps vertical, horizontal and admissible. -/
def tripleAll : AdmissibleTriple (Type u) where
  vert := ⊤
  horiz := ⊤
  adm := ⊤
  adm_le_vert := le_rfl
  adm_le_horiz := le_rfl

/-- Co-admissible maps: the injections (the open embeddings of discrete spaces); maps both
admissible and co-admissible are injections. -/
def coAdmInj : CoAdmissibleClass (tripleAll.{u}) where
  coAdm := MorphismProperty.monomorphisms (Type u)
  coAdm_le_horiz := le_top
  horiz_hasOfPostcompProperty := ⟨fun _ _ _ _ => trivial⟩
  mono_of_adm_of_coAdm _ _ _ h := h.2

/-- The triple `(all, all, isom)`. -/
def tripleIsom : AdmissibleTriple (Type u) where
  vert := ⊤
  horiz := ⊤
  adm := MorphismProperty.isomorphisms (Type u)
  adm_le_vert := le_top
  adm_le_horiz := le_top

/-- All maps co-admissible for `(all, all, isom)`. -/
def coAdmAll : CoAdmissibleClass (tripleIsom.{u}) where
  coAdm := ⊤
  coAdm_le_horiz := le_rfl
  horiz_hasOfPostcompProperty := ⟨fun _ _ _ _ => trivial⟩
  coAdm_hasOfPostcompProperty := ⟨fun _ _ _ _ => trivial⟩
  mono_of_adm_of_coAdm _ _ f h := by
    have : IsIso f := h.1
    exact (inferInstance : Mono f)

/-- The pull-push pseudofunctor on correspondences of sets with all maps vertical and
co-admissible. -/
noncomputable abbrev corrPowersetAll : Corr coAdmAll.coAdmTriple.toCorrespondenceClasses ⥤ᵖ
    Cat.{u, u} :=
  corrPowerset _

/-- The bivariant assignment on sets (GR's case `V = H = ⊤`): `Φ(X) = Set X`, `Φ(f)` direct image,
`Φ^!(f)` inverse image, base change `β₁(α₀⁻¹ S) = α₁⁻¹(β₀ S)` for pullback squares. -/
theorem nonempty_bivariantAssignment_powerset :
    Nonempty (BivariantAssignment Cat.{u, u} (⊤ : MorphismProperty (Type u)) ⊤) :=
  CategoryTheory.ExtensionSanity.nonempty_bivariantAssignment_corr coAdmAll corrPowersetAll

/-- The pull-push pseudofunctor on correspondences of sets with injective left legs. -/
noncomputable abbrev corrPowersetInj : Corr coAdmInj.coAdmTriple.toCorrespondenceClasses ⥤ᵖ
    Cat.{u, u} :=
  corrPowerset _

/-- Direct image is left adjoint to inverse image along any map of sets. -/
def imageAdj {X Y : Type u} (f : X ⟶ Y) (g : powerset X ⟶ powerset Y)
    (g' : powerset Y ⟶ powerset X) (hg : ∀ S, app g S = f '' S) (hg' : ∀ S, app g' S = f ⁻¹' S) :
    g ⊣ g' where
  unit := cellOfLE fun S => by
    rw [app_comp, hg, hg']
    exact Set.subset_preimage_image f S
  counit := cellOfLE fun S => by
    rw [app_comp, hg, hg']
    exact Set.image_preimage_subset f S
  left_triangle := hom₂_eq _ _
  right_triangle := hom₂_eq _ _

/-- The extension to `adm ∩ co-adm` (injections) of the pull-push functor on sets: for an
injection `δ`, direct image `δ_*` is left adjoint to inverse image `δ*`, with unit the
isomorphism `S = δ⁻¹(δ S)` of `pullbackUnitIso`. -/
noncomputable def admExtension_powerset : coAdmInj.AdmExtension corrPowersetInj.{u} where
  adj δ _ := imageAdj δ _ _ (fun _ => rfl) (fun S => image_id' (δ ⁻¹' S))
  unit_eq _ _ := hom₂_eq _ _

@[simp]
theorem app_vertInj {X Y : Type u} (f : X ⟶ Y) (hf : tripleAll.vert f) (S : Set X) :
    app ((Corr.restrictVert corrPowersetInj).map (tripleAll.vert.locHom f hf)) S = f '' S := rfl

@[simp]
theorem app_starInj {X Y : Type u} (f : X ⟶ Y) (hf : coAdmInj.coAdm f) (S : Set Y) :
    app ((coAdmInj.starCoAdm corrPowersetInj).map (coAdmInj.coAdm.locHomOp f hf)) S =
      f ⁻¹' S := image_id' _

section Diagrams

open CoAdmissibleClass

variable {l : ℕ}

theorem triShape_eq {x y : TriShape l 0 0} (h : x.1 = y.1) : x = y :=
  Prod.ext h (Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
    (unop_injective (Subsingleton.elim (α := Fin 1) _ _)))

theorem triShape_hom_eq {x y : TriShape l 0 0} (a b : x ⟶ y) : a = b :=
  Prod.ext (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
    (Prod.ext (Subsingleton.elim _ _) (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))

variable (c : TriShape l 0 0 ⥤ Type u)

@[simp]
theorem map_endo_apply {x : TriShape l 0 0} (a : x ⟶ x) (p : c.obj x) : c.map a p = p := by
  rw [triShape_hom_eq a (𝟙 x), c.map_id]
  rfl

/-- The squares of a diagram along `[l]` (`m = n = 0`) with degenerate sides are Cartesian. -/
theorem isPullback_triShape {x y z t : TriShape l 0 0} (a : x ⟶ y) (b : x ⟶ z) (b' : y ⟶ t)
    (a' : z ⟶ t) (ha : x.1 = y.1) (ha' : z.1 = t.1) :
    IsPullback (c.map a) (c.map b) (c.map b') (c.map a') := by
  obtain rfl := triShape_eq ha
  obtain rfl := triShape_eq ha'
  obtain rfl : a = 𝟙 _ := triShape_hom_eq _ _
  obtain rfl : a' = 𝟙 _ := triShape_hom_eq _ _
  obtain rfl : b' = b := triShape_hom_eq _ _
  rw [c.map_id, c.map_id]
  exact IsPullback.of_id_fst

theorem isos_le : MorphismProperty.isomorphisms (Type u) ≤ tripleAll.adm ⊓ coAdmInj.coAdm :=
  fun _ _ f (_ : IsIso f) => ⟨trivial, (inferInstance : Mono f)⟩

/-- A map `α` of sets, read along `[l] = [1]`, satisfies GR's conditions (1)–(6) for
`(all, all, all)` and co-admissible injections. -/
theorem isTriDiagram_triShape : coAdmInj.IsTriDiagram c where
  coAdm_mem a h₁ _ := by
    obtain rfl := triShape_eq h₁
    rw [triShape_hom_eq a (𝟙 _), c.map_id]
    exact MorphismProperty.id_mem _ _
  vert_mem _ _ _ := trivial
  adm_mem _ _ _ := trivial
  isPullback a b b' a' ha _ _ ha' _ := isPullback_triShape c a b b' a' ha.1 ha'.1
  defect_nl a b b' a' ha _ _ ha' _ := isos_le _
    (ExtensionSanity.defectIn_isomorphisms (T := tripleAll) _ trivial trivial
      (isPullback_triShape c a b b' a' ha.1 ha'.1))
  defect_mn a b b' a' ha _ _ ha' _ := isos_le _
    (ExtensionSanity.defectIn_isomorphisms (T := tripleAll) _ trivial trivial
      (isPullback_triShape c a b b' a' ha.1 ha'.1))

/-- Inverse image along a map of sets. -/
def preimageF {X Y : Type u} (f : X ⟶ Y) : powerset Y ⟶ powerset X :=
  (Monotone.functor (f := fun S : Set Y => f ⁻¹' S) fun _ _ h => Set.preimage_mono h).toCatHom

/-- The functor `s` of a diagram along `[l]`: `s = Set ∘ c` on objects, inverse image `Φ!` along
`l`, its adjunction to direct image; the mates of the degenerate squares are invertible, whichever
extension `E` the cells come from. -/
noncomputable def triDiagramFunctor_triShape (E : coAdmInj.{u}.AdmExtension corrPowersetInj) :
    coAdmInj.TriDiagramFunctor E c (isTriDiagram_triShape c) where
  shriek a _ := preimageF (c.map a)
  adj a _ := imageAdj (c.map a) _ _ (fun _ => rfl) (fun _ => rfl)
  isIso_mate a b b' a' ha _ _ ha' _ := isIso_of_ge _ fun S => by
    obtain rfl := triShape_eq ha.1
    obtain rfl := triShape_eq ha'.1
    obtain rfl : a = 𝟙 _ := triShape_hom_eq _ _
    obtain rfl : a' = 𝟙 _ := triShape_hom_eq _ _
    obtain rfl : b' = b := triShape_hom_eq _ _
    change (c.map b') ⁻¹' ((𝟙 (c.obj _) : c.obj _ ⟶ c.obj _) '' ((c.map (𝟙 _)) ⁻¹' S)) ⊆
      (𝟙 (c.obj _) : c.obj _ ⟶ c.obj _) '' ((c.map (𝟙 _)) ⁻¹' ((c.map b') ⁻¹' S))
    simp only [c.map_id, image_id', preimage_id']
    exact le_rfl

end Diagrams

/-- `n ↦ ⌊n/2⌋`, a non-injective map of sets with finite fibres. -/
def halve : ℕ ⟶ ℕ := TypeCat.ofHom fun n => n / 2

/-- The diagram `c : [1]ᵒᵖ × [0] × [0]ᵒᵖ → Set` of the admissible map `halve : ℕ → ℕ`. -/
def halveDiagram : CoAdmissibleClass.TriShape 1 0 0 ⥤ Type :=
  CategoryTheory.Prod.fst _ _ ⋙ (ComposableArrows.mk₁ halve.op).leftOp

/-- The diagram of `halve` satisfies GR's conditions (1)–(6) for `(all, all, all)` and
co-admissible injections. -/
theorem isTriDiagram_halve : coAdmInj.IsTriDiagram halveDiagram :=
  isTriDiagram_triShape halveDiagram

/-- The functor `s` of the diagram of `halve`: `Set ℕ ⇄ Set ℕ` by direct image and inverse image
along `n ↦ ⌊n/2⌋`, with the adjunction `halve_* ⊣ halve⁻¹`. -/
noncomputable def triDiagramFunctor_halve (E : coAdmInj.{0}.AdmExtension corrPowersetInj) :
    coAdmInj.TriDiagramFunctor E halveDiagram isTriDiagram_halve :=
  triDiagramFunctor_triShape halveDiagram E

section Compatibility

variable {X Y : Type u}

theorem app_mono (F : powerset X ⟶ powerset Y) {S S' : Set X} (h : S ⊆ S') :
    app F S ⊆ app F S' :=
  leOfHom (F.toFunctor.map (homOfLE h : (S : Set X) ⟶ S'))

/-- A right adjoint of direct image is inverse image. -/
theorem app_rightAdjoint (f : X ⟶ Y) {g : powerset X ⟶ powerset Y} {r : powerset Y ⟶ powerset X}
    (hg : ∀ S, app g S = f '' S) (adj : g ⊣ r) (S : Set Y) : app r S = f ⁻¹' S := by
  apply le_antisymm
  · have := le_of_hom₂ adj.counit S
    change app g (app r S) ≤ S at this
    rw [hg] at this
    exact Set.image_subset_iff.1 this
  · refine (le_of_hom₂ adj.unit (f ⁻¹' S)).trans (app_mono r ?_)
    change app g (f ⁻¹' S) ⊆ S
    rw [hg]
    exact Set.image_preimage_subset f S

/-- A left adjoint of inverse image is direct image. -/
theorem app_leftAdjoint (f : X ⟶ Y) {l : powerset X ⟶ powerset Y} {r : powerset Y ⟶ powerset X}
    (hr : ∀ S, app r S = f ⁻¹' S) (adj : l ⊣ r) (S : Set X) : app l S = f '' S := by
  apply le_antisymm
  · refine (app_mono l (Set.subset_preimage_image f S)).trans ?_
    have := le_of_hom₂ adj.counit (f '' S)
    change app l (app r (f '' S)) ≤ f '' S at this
    rwa [hr] at this
  · have := le_of_hom₂ adj.unit S
    change S ≤ app r (app l S) at this
    rw [hr] at this
    exact Set.image_subset_iff.2 this

/-- The pull-push pseudofunctor on correspondences of sets with all maps vertical and
horizontal. -/
noncomputable abbrev corrPowersetTop : Corr tripleAll.{u}.toCorrespondenceClasses ⥤ᵖ Cat.{u, u} :=
  corrPowerset _

/-- `Ψ_vert`: direct image. -/
noncomputable abbrev psiVert : LocallyDiscrete (WideSubcategory tripleAll.{u}.vert) ⥤ᵖ Cat.{u, u} :=
  Corr.restrictVert corrPowersetTop

/-- `Ψ^!_horiz`: inverse image. -/
noncomputable abbrev psiHorizShriek :
    LocallyDiscrete (WideSubcategory tripleAll.{u}.horiz)ᵒᵖ ⥤ᵖ Cat.{u, u} :=
  Corr.restrictShriek corrPowersetTop

/-- The inclusion `C_P ⥤ C_Q` of wide subcategories, for `P ≤ Q`. -/
def wideIncl {C : Type*} [Category C] {P Q : MorphismProperty C} [P.IsMultiplicative]
    [Q.IsMultiplicative] (h : P ≤ Q) : WideSubcategory P ⥤ WideSubcategory Q where
  obj X := ⟨X.obj⟩
  map f := ⟨f.1, h _ f.2⟩

/-- `Ψ_adm`: direct image along admissible maps. -/
noncomputable abbrev psiAdm : LocallyDiscrete (WideSubcategory tripleAll.{u}.adm) ⥤ᵖ Cat.{u, u} :=
  (wideIncl tripleAll.adm_le_vert).toPseudofunctor.comp psiVert

/-- `Ψ^!_adm`: inverse image along admissible maps. -/
noncomputable abbrev psiAdmShriek :
    LocallyDiscrete (WideSubcategory tripleAll.{u}.adm)ᵒᵖ ⥤ᵖ Cat.{u, u} :=
  (wideIncl tripleAll.adm_le_horiz).op.toPseudofunctor.comp psiHorizShriek

/-- `θ : Ψ_adm → Ψ_vert|`, the identity. -/
noncomputable def thetaPowerset : Pseudofunctor.StrongTrans psiAdm.{u}
    ((wideIncl tripleAll.adm_le_vert).toPseudofunctor.comp psiVert) :=
  Pseudofunctor.StrongTrans.id _

/-- `θ' : Ψ^!_horiz| → Ψ^!_adm`, the identity. -/
noncomputable def thetaShriekPowerset : Pseudofunctor.StrongTrans
    ((wideIncl tripleAll.adm_le_horiz).op.toPseudofunctor.comp psiHorizShriek)
    psiAdmShriek.{u} :=
  Pseudofunctor.StrongTrans.id _


end Compatibility

end HT.Witnesses.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.Extension
