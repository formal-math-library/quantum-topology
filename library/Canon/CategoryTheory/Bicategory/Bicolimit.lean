import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Lax
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.PathCategory.Basic

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory

namespace CategoryTheory

section Diag

open Bicategory Lax

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- Closes the coherence goals of constant diagrams: unfold the structure cells, then the
`bicategory` normaliser. -/
local macro "coh" : tactic =>
  `(tactic| (intros; (try dsimp only [Lax.const_obj, Lax.const_map, Lax.const_map₂, Lax.const_mapId,
    Lax.const_mapComp]); first | done | bicategory |
      (simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.id_whiskerRight,
        Bicategory.whiskerLeft_id, Category.id_comp, Category.comp_id]; first | done | bicategory)))

/-- The constant diagram `Tr(x) : B ⥤ᴸ C` at `x`: every object goes to `x`, every 1-morphism to
`𝟙 x`, every 2-morphism to `𝟙 (𝟙 x)`, with invertible structure cells `𝟙 (𝟙 x)` and `λ_ (𝟙 x)`.
It factors through the point 2-category `X = LocallyDiscrete (Discrete PUnit)`.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 2.22.
Catalogue: qt-def-trace-category-x-and-trace-functor-tr-x. -/
@[simps]
abbrev Lax.const (B : Type u₁) [Bicategory.{w₁, v₁} B] (x : C) : B ⥤ᴸ C where
  obj _ := x
  map _ := 𝟙 x
  map₂ _ := 𝟙 (𝟙 x)
  mapId _ := 𝟙 (𝟙 x)
  mapComp _ _ := (λ_ (𝟙 x)).hom
  mapComp_naturality_left := by coh
  mapComp_naturality_right := by coh
  map₂_associator := by coh
  map₂_leftUnitor := by coh
  map₂_rightUnitor := by coh

namespace Lax.StrongTrans

/-- The hom-categories `Diag_B(C)(F, G)` of the (2,1)-category of diagrams of shape `B` in `C`:
objects are lax functors, 1-morphisms pseudonatural (strong) transformations composed by
Mathlib's `Lax.StrongTrans.categoryStruct`, and 2-morphisms modifications.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 2.21.
Catalogue: qt-def-2-category-of-lax-functors-diagrams. -/
@[simps! id_app comp_app]
scoped instance homCategory (F G : B ⥤ᴸ C) : Category (StrongTrans F G) where
  Hom η θ := LaxTrans.Modification η.toLax θ.toLax
  id η := .id η.toLax
  comp Γ Δ := Γ.vcomp Δ

/-- `Tr` on 1-morphisms: `f : x ⟶ y` goes to the trivial pseudonatural transformation
`Tr(x) ⟶ Tr(y)` with every component `f`, naturality `f ≫ 𝟙 ≅ 𝟙 ≫ f` given by the unitors.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 2.23.
Catalogue: qt-def-the-functor-tr-c-diag-d-c. -/
@[simps]
def constMap (B : Type u₁) [Bicategory.{w₁, v₁} B] {x y : C} (f : x ⟶ y) :
    StrongTrans (Lax.const B x) (Lax.const B y) where
  app _ := f
  naturality _ := Bicategory.rightUnitor f ≪≫ (Bicategory.leftUnitor f).symm
  naturality_naturality := by coh
  naturality_id := by coh
  naturality_comp := by coh

/-- `Tr` on 2-morphisms: `η : f ⟶ g` goes to the modification with every component `η`.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 2.23.
Catalogue: qt-def-the-functor-tr-c-diag-d-c. -/
@[simps]
def constMap₂ (B : Type u₁) [Bicategory.{w₁, v₁} B] {x y : C} {f g : x ⟶ y} (η : f ⟶ g) :
    LaxTrans.Modification (constMap B f).toLax (constMap B g).toLax where
  app _ := η
  naturality _ := by
    show η ▷ 𝟙 y ≫ ((ρ_ g).hom ≫ (λ_ g).inv) = ((ρ_ f).hom ≫ (λ_ f).inv) ≫ 𝟙 x ◁ η
    simp only [Bicategory.whiskerRight_id, Bicategory.id_whiskerLeft, Category.assoc,
      Iso.inv_hom_id_assoc]

variable {F G H I : B ⥤ᴸ C}

section Whisker

open scoped LaxTrans

/-- Left whiskering in `Diag_B(C)` of a strong transformation `η` and a modification `Γ`:
components `η_a ◁ Γ_a`, as in Mathlib's lax-transformation bicategory.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 2.21.
Catalogue: qt-def-2-category-of-lax-functors-diagrams. -/
@[simps]
def whiskerLeft (η : StrongTrans F G) {θ ι : StrongTrans G H} (Γ : θ ⟶ ι) :
    η.vComp θ ⟶ η.vComp ι where
  app a := η.app a ◁ Γ.app a
  naturality f := (LaxTrans.whiskerLeft η.toLax (LaxTrans.Hom.of Γ)).as.naturality f

/-- Right whiskering in `Diag_B(C)` of a modification `Γ` and a strong transformation `ι`:
components `Γ_a ▷ ι_a`.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 2.21.
Catalogue: qt-def-2-category-of-lax-functors-diagrams. -/
@[simps]
def whiskerRight {η θ : StrongTrans F G} (Γ : η ⟶ θ) (ι : StrongTrans G H) :
    η.vComp ι ⟶ θ.vComp ι where
  app a := Γ.app a ▷ ι.app a
  naturality f := (LaxTrans.whiskerRight (LaxTrans.Hom.of Γ) ι.toLax).as.naturality f

/-- The associator of `Diag_B(C)`: components `α_ (η_a) (θ_a) (ι_a)`.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 2.21.
Catalogue: qt-def-2-category-of-lax-functors-diagrams. -/
@[simps]
def associator (η : StrongTrans F G) (θ : StrongTrans G H) (ι : StrongTrans H I) :
    (η.vComp θ).vComp ι ≅ η.vComp (θ.vComp ι) where
  hom :=
    { app a := (α_ (η.app a) (θ.app a) (ι.app a)).hom
      naturality f := (LaxTrans.associator η.toLax θ.toLax ι.toLax).hom.as.naturality f }
  inv :=
    { app a := (α_ (η.app a) (θ.app a) (ι.app a)).inv
      naturality f := (LaxTrans.associator η.toLax θ.toLax ι.toLax).inv.as.naturality f }
  hom_inv_id := LaxTrans.Modification.ext <| funext fun _ => Iso.hom_inv_id _
  inv_hom_id := LaxTrans.Modification.ext <| funext fun _ => Iso.inv_hom_id _

/-- The left unitor of `Diag_B(C)`: components `λ_ (η_a)`.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 2.21.
Catalogue: qt-def-2-category-of-lax-functors-diagrams. -/
@[simps]
def leftUnitor (η : StrongTrans F G) : (StrongTrans.id F).vComp η ≅ η where
  hom :=
    { app a := (λ_ (η.app a)).hom
      naturality f := (LaxTrans.leftUnitor η.toLax).hom.as.naturality f }
  inv :=
    { app a := (λ_ (η.app a)).inv
      naturality f := (LaxTrans.leftUnitor η.toLax).inv.as.naturality f }
  hom_inv_id := LaxTrans.Modification.ext <| funext fun _ => Iso.hom_inv_id _
  inv_hom_id := LaxTrans.Modification.ext <| funext fun _ => Iso.inv_hom_id _

/-- The right unitor of `Diag_B(C)`: components `ρ_ (η_a)`.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 2.21.
Catalogue: qt-def-2-category-of-lax-functors-diagrams. -/
@[simps]
def rightUnitor (η : StrongTrans F G) : η.vComp (StrongTrans.id G) ≅ η where
  hom :=
    { app a := (ρ_ (η.app a)).hom
      naturality f := (LaxTrans.rightUnitor η.toLax).hom.as.naturality f }
  inv :=
    { app a := (ρ_ (η.app a)).inv
      naturality f := (LaxTrans.rightUnitor η.toLax).inv.as.naturality f }
  hom_inv_id := LaxTrans.Modification.ext <| funext fun _ => Iso.hom_inv_id _
  inv_hom_id := LaxTrans.Modification.ext <| funext fun _ => Iso.inv_hom_id _

end Whisker

/-- Proves a law of `Diag_B(C)` componentwise: extensionality of modifications, unfold the
components, then the corresponding law of `C`. -/
local macro "diag_law " t:term : tactic =>
  `(tactic| (intros; apply LaxTrans.Modification.ext; funext a; exact $t))

variable (B C) in
/-- `Diag_B(C)`: the bicategory of lax functors `B ⥤ᴸ C`, strong (pseudonatural) transformations
and modifications, a (2,1)-category when `C` is locally a groupoid. Scoped to
`Lax.StrongTrans`, like Mathlib's `Pseudofunctor` bicategory.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 2.21.
Catalogue: qt-def-2-category-of-lax-functors-diagrams. -/
scoped instance bicategory : Bicategory (B ⥤ᴸ C) where
  toCategoryStruct := categoryStruct
  homCategory := homCategory
  whiskerLeft η _ _ Γ := whiskerLeft η Γ
  whiskerRight Γ ι := whiskerRight Γ ι
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor
  whiskerLeft_id := by diag_law Bicategory.whiskerLeft_id _ _
  whiskerLeft_comp := by diag_law Bicategory.whiskerLeft_comp _ _ _
  id_whiskerLeft := by diag_law Bicategory.id_whiskerLeft _
  comp_whiskerLeft := by diag_law Bicategory.comp_whiskerLeft _ _ _
  id_whiskerRight := by diag_law Bicategory.id_whiskerRight _ _
  comp_whiskerRight := by diag_law Bicategory.comp_whiskerRight _ _ _
  whiskerRight_id := by diag_law Bicategory.whiskerRight_id _
  whiskerRight_comp := by diag_law Bicategory.whiskerRight_comp _ _ _
  whisker_assoc := by diag_law Bicategory.whisker_assoc _ _ _
  whisker_exchange := by diag_law Bicategory.whisker_exchange _ _
  pentagon := by diag_law Bicategory.pentagon _ _ _ _
  triangle := by diag_law Bicategory.triangle _ _

/-- Proves a law of `Tr` componentwise. -/
local macro "tr_law" : tactic =>
  `(tactic| (intros; apply LaxTrans.Modification.ext; funext a; simp only [
      homCategory_comp_app, homCategory_id_app, whiskerLeft_app, whiskerRight_app,
      associator_hom_app, associator_inv_app, leftUnitor_hom_app, leftUnitor_inv_app,
      rightUnitor_hom_app, rightUnitor_inv_app, constMap₂_app]; (try dsimp only [
      StrongTrans.vComp_app, StrongTrans.id_app, LaxTrans.vComp, LaxTrans.id,
      StrongTrans.toLax_app, categoryStruct_comp_app, categoryStruct_id_app, Lax.const_obj,
      Lax.const_map]); first | rfl | bicategory))

variable (B C) in
/-- `Tr : C → Diag_B(C)` as a pseudofunctor: `x ↦ Lax.const B x`, `f ↦ constMap B f`,
`η ↦ constMap₂ B η`, with identity unit and composition cells (`Tr(𝟙 x)` and `𝟙 (Tr x)` both have
components `𝟙 x`, and `Tr(f ≫ g)` and `Tr f ≫ Tr g` both have components `f ≫ g`).
See more: Cooke, Excision of skein categories and factorisation homology, Definition 2.23.
Catalogue: qt-def-the-functor-tr-c-diag-d-c. -/
@[simps! obj map map₂]
def constPseudofunctor : Pseudofunctor C (B ⥤ᴸ C) where
  obj x := Lax.const B x
  map f := constMap B f
  map₂ η := constMap₂ B η
  map₂_id := by tr_law
  map₂_comp := by tr_law
  mapId x :=
    { hom :=
        { app _ := 𝟙 (𝟙 x)
          naturality _ := show 𝟙 (𝟙 x) ▷ 𝟙 x ≫ ((λ_ (𝟙 x)).hom ≫ (ρ_ (𝟙 x)).inv) =
            ((ρ_ (𝟙 x)).hom ≫ (λ_ (𝟙 x)).inv) ≫ 𝟙 x ◁ 𝟙 (𝟙 x) by bicategory }
      inv :=
        { app _ := 𝟙 (𝟙 x)
          naturality _ := show 𝟙 (𝟙 x) ▷ 𝟙 x ≫ ((ρ_ (𝟙 x)).hom ≫ (λ_ (𝟙 x)).inv) =
            ((λ_ (𝟙 x)).hom ≫ (ρ_ (𝟙 x)).inv) ≫ 𝟙 x ◁ 𝟙 (𝟙 x) by bicategory }
      hom_inv_id := LaxTrans.Modification.ext <| funext fun _ => Category.comp_id _
      inv_hom_id := LaxTrans.Modification.ext <| funext fun _ => Category.comp_id _ }
  mapComp f g :=
    { hom :=
        { app _ := 𝟙 (f ≫ g)
          naturality _ := show 𝟙 (f ≫ g) ▷ 𝟙 _ ≫ ((α_ f g (𝟙 _)).hom ≫
              f ◁ ((ρ_ g).hom ≫ (λ_ g).inv) ≫ (α_ f (𝟙 _) g).inv ≫
              ((ρ_ f).hom ≫ (λ_ f).inv) ▷ g ≫ (α_ (𝟙 _) f g).hom) =
            ((ρ_ (f ≫ g)).hom ≫ (λ_ (f ≫ g)).inv) ≫ 𝟙 _ ◁ 𝟙 (f ≫ g) by bicategory }
      inv :=
        { app _ := 𝟙 (f ≫ g)
          naturality _ := show 𝟙 (f ≫ g) ▷ 𝟙 _ ≫ ((ρ_ (f ≫ g)).hom ≫ (λ_ (f ≫ g)).inv) =
            ((α_ f g (𝟙 _)).hom ≫ f ◁ ((ρ_ g).hom ≫ (λ_ g).inv) ≫ (α_ f (𝟙 _) g).inv ≫
              ((ρ_ f).hom ≫ (λ_ f).inv) ▷ g ≫ (α_ (𝟙 _) f g).hom) ≫ 𝟙 _ ◁ 𝟙 (f ≫ g) by
            bicategory }
      hom_inv_id := LaxTrans.Modification.ext <| funext fun _ => Category.comp_id _
      inv_hom_id := LaxTrans.Modification.ext <| funext fun _ => Category.comp_id _ }
  map₂_whisker_left := @fun _ _ _ f _ _ η => LaxTrans.Modification.ext <| funext fun _ =>
    show f ◁ η = 𝟙 _ ≫ f ◁ η ≫ 𝟙 _ by simp only [Category.id_comp, Category.comp_id]
  map₂_whisker_right η h := LaxTrans.Modification.ext <| funext fun _ =>
    show η ▷ h = 𝟙 _ ≫ η ▷ h ≫ 𝟙 _ by simp only [Category.id_comp, Category.comp_id]
  map₂_associator f g h := LaxTrans.Modification.ext <| funext fun _ =>
    show (α_ f g h).hom = 𝟙 _ ≫ 𝟙 _ ▷ h ≫ (α_ f g h).hom ≫ f ◁ 𝟙 _ ≫ 𝟙 _ by
      simp only [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp,
        Category.comp_id]
  map₂_left_unitor f := LaxTrans.Modification.ext <| funext fun _ =>
    show (λ_ f).hom = 𝟙 _ ≫ 𝟙 _ ▷ f ≫ (λ_ f).hom by
      simp only [Bicategory.id_whiskerRight, Category.id_comp]
  map₂_right_unitor f := LaxTrans.Modification.ext <| funext fun _ =>
    show (ρ_ f).hom = 𝟙 _ ≫ f ◁ 𝟙 _ ≫ (ρ_ f).hom by
      simp only [Bicategory.whiskerLeft_id, Category.id_comp]

end Lax.StrongTrans

open scoped Lax.StrongTrans in
/-- A bicolimit (2-colimit) of a diagram `X : B ⥤ᴸ C`: an object `pt` and a pseudo-cocone
`X ⟶ Tr(pt)` such that for every `Y` the functor `Γ_Y : (pt ⟶ Y) ⥤ Diag_B(C)(X, Tr(Y))`,
`f ↦ cocone ≫ Tr(f)`, `η ↦ cocone ◁ Tr(η)`, is an equivalence of categories: it is essentially
surjective (`essSurj`) and bijective on 2-morphisms (`bijective`). By the bicategorical
Yoneda lemma this is the source's pseudonatural equivalence `Hom_C(pt, −) ≃ Diag_B(C)(X, Tr(−))`.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 2.24.
Catalogue: qt-def-bicolimit. -/
structure Bicategory.Bicolimit (X : B ⥤ᴸ C) where
  /-- The bicolimit object `Bicolim(X)`. -/
  pt : C
  /-- The universal pseudo-cocone. -/
  cocone : StrongTrans X (Lax.const B pt)
  /-- `Γ_Y` is essentially surjective. -/
  essSurj (Y : C) (σ : StrongTrans X (Lax.const B Y)) :
    ∃ f : pt ⟶ Y, Nonempty (cocone.vComp (Lax.StrongTrans.constMap B f) ≅ σ)
  /-- `Γ_Y` is fully faithful. -/
  bijective (Y : C) (f g : pt ⟶ Y) : Function.Bijective fun η : f ⟶ g =>
    ((LaxTrans.whiskerLeft cocone.toLax (LaxTrans.Hom.of (Lax.StrongTrans.constMap₂ B η))).as :
      cocone.vComp (Lax.StrongTrans.constMap B f) ⟶ cocone.vComp (Lax.StrongTrans.constMap B g))

end Diag

namespace Bicategory

/-- The three objects `a`, `b`, `c` of the shape `D` (the source's `A`, `B`, `C`).
See more: Cooke, Excision of skein categories and factorisation homology, Definition 2.20.
Catalogue: qt-def-shape-2-category-d-of-the-truncated-bar-construction-diagram. -/
inductive TruncatedBarShape.Obj | a | b | c

/-- The generating 1-morphisms of `D`: `g₁ g₂ g₃ : a ⟶ b` and `f₁ f₂ : b ⟶ c`.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 2.20.
Catalogue: qt-def-shape-2-category-d-of-the-truncated-bar-construction-diagram. -/
inductive TruncatedBarShape.Gen : TruncatedBarShape.Obj → TruncatedBarShape.Obj → Type
  | g₁ : Gen .a .b
  | g₂ : Gen .a .b
  | g₃ : Gen .a .b
  | f₁ : Gen .b .c
  | f₂ : Gen .b .c

/-- The quiver of generating 1-morphisms of `D`.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 2.20.
Catalogue: qt-def-shape-2-category-d-of-the-truncated-bar-construction-diagram. -/
instance : Quiver TruncatedBarShape.Obj := ⟨TruncatedBarShape.Gen⟩

open TruncatedBarShape Quiver.Path in
/-- The 2-cells of `D`: identities and, in diagrammatic order, `κ₁ : g₁ ≫ f₂ ⟶ g₃ ≫ f₁`,
`κ₂ : g₁ ≫ f₁ ⟶ g₂ ≫ f₁` and `κ₃ : g₃ ≫ f₂ ⟶ g₂ ≫ f₂` (the source's `f₂∘g₁ → f₁∘g₃`, etc.).
See more: Cooke, Excision of skein categories and factorisation homology, Definition 2.20.
Catalogue: qt-def-shape-2-category-d-of-the-truncated-bar-construction-diagram. -/
inductive TruncatedBarShape.Cell : {x y : Obj} → Quiver.Path x y → Quiver.Path x y → Prop
  | refl {x y : Obj} (p : Quiver.Path x y) : Cell p p
  | κ₁ : Cell ((nil.cons Gen.g₁).cons Gen.f₂) ((nil.cons Gen.g₃).cons Gen.f₁)
  | κ₂ : Cell ((nil.cons Gen.g₁).cons Gen.f₁) ((nil.cons Gen.g₂).cons Gen.f₁)
  | κ₃ : Cell ((nil.cons Gen.g₃).cons Gen.f₂) ((nil.cons Gen.g₂).cons Gen.f₂)

/-- The 2-category `D` indexing the truncated bar construction: 1-morphisms are paths of
generators, 2-morphisms `p ⟶ q` are proofs of `Cell p q`. A diagram of shape `D` in `C` is a
lax functor `TruncatedBarShape ⥤ᴸ C`, an object of `Diag_D(C)`.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 2.20.
Catalogue: qt-def-shape-2-category-d-of-the-truncated-bar-construction-diagram. -/
def TruncatedBarShape : Type := Paths TruncatedBarShape.Obj

/-- The composition of 1-morphisms of `D`: concatenation of paths.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 2.20.
Catalogue: qt-def-shape-2-category-d-of-the-truncated-bar-construction-diagram. -/
instance : CategoryStruct TruncatedBarShape :=
  (Paths.categoryPaths TruncatedBarShape.Obj).toCategoryStruct

open TruncatedBarShape in
/-- The hom-categories of `D`: thin, `p ⟶ q` inhabited exactly when `Cell p q`.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 2.20.
Catalogue: qt-def-shape-2-category-d-of-the-truncated-bar-construction-diagram. -/
instance (x y : TruncatedBarShape) : Category (x ⟶ y) where
  Hom p q := PLift (Cell p q)
  id p := ⟨.refl p⟩
  comp h h' := ⟨by obtain ⟨h⟩ := h; obtain ⟨h'⟩ := h'; cases h <;> cases h' <;> constructor⟩

open TruncatedBarShape in
/-- The locally thin bicategory structure on `D`.
See more: Cooke, Excision of skein categories and factorisation homology, Definition 2.20.
Catalogue: qt-def-shape-2-category-d-of-the-truncated-bar-construction-diagram. -/
instance : Bicategory TruncatedBarShape where
  homCategory _ _ := inferInstance
  whiskerLeft h _ _ η := ⟨by
    obtain ⟨η⟩ := η
    cases η <;> first | exact .refl _ | (rcases h with _ | ⟨_, ⟨⟩⟩; constructor)⟩
  whiskerRight η h := ⟨by
    obtain ⟨η⟩ := η
    have hc : ∀ {w : Obj} (h : Quiver.Path Obj.c w), w = .c := fun h => by
      induction h with
      | nil => rfl
      | cons _ e ih => subst ih; cases e
    cases η
    · exact .refl _
    all_goals
      obtain rfl := hc h
      rcases h with _ | ⟨h', e⟩
      · constructor
      · cases e <;> cases hc h'⟩
  associator f g h := eqToIso (Quiver.Path.comp_assoc (V := Obj) f g h)
  leftUnitor f := eqToIso (Quiver.Path.nil_comp (V := Obj) f)
  rightUnitor f := { hom := ⟨.refl f⟩, inv := ⟨.refl f⟩, hom_inv_id := rfl, inv_hom_id := rfl }
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; rfl
  comp_whiskerLeft := by intros; rfl
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; rfl
  whiskerRight_comp := by intros; rfl
  whisker_assoc := by intros; rfl
  whisker_exchange := by intros; rfl
  pentagon := by intros; rfl
  triangle := by intros; rfl

open TruncatedBarShape Quiver.Path

/-- Generator data for a diagram of shape `D` in `C`: three objects, 1-morphisms
`g₁ g₂ g₃ : xa ⟶ xb`, `f₁ f₂ : xb ⟶ xc` and 2-cells `κ₁ : g₁ ≫ f₂ ⟶ g₃ ≫ f₁`,
`κ₂ : g₁ ≫ f₁ ⟶ g₂ ≫ f₁`, `κ₃ : g₃ ≫ f₂ ⟶ g₂ ≫ f₂` (the truncated bar construction's `G₁ G₂ G₃`,
`F₁ F₂` and `κ₁ κ₂ κ₃`).
See more: Cooke, Excision of skein categories and factorisation homology, Definitions 2.19–2.20.
Catalogue: qt-def-two-sided-bar-construction-truncated. -/
structure TruncatedBarShape.LaxData (C : Type u₂) [Bicategory.{w₂, v₂} C] where
  /-- The image of `a`. -/
  xa : C
  /-- The image of `b`. -/
  xb : C
  /-- The image of `c`. -/
  xc : C
  /-- The image of `g₁`. -/
  g₁ : xa ⟶ xb
  /-- The image of `g₂`. -/
  g₂ : xa ⟶ xb
  /-- The image of `g₃`. -/
  g₃ : xa ⟶ xb
  /-- The image of `f₁`. -/
  f₁ : xb ⟶ xc
  /-- The image of `f₂`. -/
  f₂ : xb ⟶ xc
  /-- The image of `κ₁`. -/
  κ₁ : g₁ ≫ f₂ ⟶ g₃ ≫ f₁
  /-- The image of `κ₂`. -/
  κ₂ : g₁ ≫ f₁ ⟶ g₂ ≫ f₁
  /-- The image of `κ₃`. -/
  κ₃ : g₃ ≫ f₂ ⟶ g₂ ≫ f₂

namespace TruncatedBarShape.LaxData

variable {C : Type u₂} [Bicategory.{w₂, v₂} C] (d : LaxData C)

/-- The image of an object of `D`.
See more: Cooke, Excision of skein categories and factorisation homology, Definitions 2.19–2.20.
Catalogue: qt-def-two-sided-bar-construction-truncated. -/
def obj : Obj → C
  | .a => d.xa
  | .b => d.xb
  | .c => d.xc

/-- The image of a generating 1-morphism of `D`.
See more: Cooke, Excision of skein categories and factorisation homology, Definitions 2.19–2.20.
Catalogue: qt-def-two-sided-bar-construction-truncated. -/
def gen : {x y : Obj} → Gen x y → (d.obj x ⟶ d.obj y)
  | _, _, .g₁ => d.g₁
  | _, _, .g₂ => d.g₂
  | _, _, .g₃ => d.g₃
  | _, _, .f₁ => d.f₁
  | _, _, .f₂ => d.f₂

/-- The image of a path of generators: `nil ↦ 𝟙`, `p.cons e ↦ mapPath p ≫ gen e`.
See more: Cooke, Excision of skein categories and factorisation homology, Definitions 2.19–2.20.
Catalogue: qt-def-two-sided-bar-construction-truncated. -/
def mapPath {x : Obj} : {y : Obj} → Quiver.Path x y → (d.obj x ⟶ d.obj y)
  | _, .nil => 𝟙 _
  | _, .cons p e => mapPath p ≫ d.gen e

/-- The composition cells `mapPath p ≫ mapPath q ⟶ mapPath (p.comp q)`: unitors and associators,
by recursion on `q`.
See more: Cooke, Excision of skein categories and factorisation homology, Definitions 2.19–2.20.
Catalogue: qt-def-two-sided-bar-construction-truncated. -/
def mapComp {x y : Obj} (p : Quiver.Path x y) : {z : Obj} → (q : Quiver.Path y z) →
    (d.mapPath p ≫ d.mapPath q ⟶ d.mapPath (p.comp q))
  | _, .nil => (ρ_ _).hom
  | _, .cons q e => ((α_ _ _ _).inv ≫ mapComp p q ▷ d.gen e :
      d.mapPath p ≫ (d.mapPath q ≫ d.gen e) ⟶ d.mapPath (p.comp q) ≫ d.gen e)

open Classical in
/-- The image of a 2-cell `p ⟶ q` of `D` between paths `a ⟶ c`: `κᵢ` goes to the supplied 2-cell,
conjugated by the left unitors of `𝟙 ≫ gᵢ`; any other cell is an identity.
See more: Cooke, Excision of skein categories and factorisation homology, Definitions 2.19–2.20.
Catalogue: qt-def-two-sided-bar-construction-truncated. -/
noncomputable def mapCellAC (p q : Quiver.Path Obj.a Obj.c) (η : Cell p q) :
    d.mapPath p ⟶ d.mapPath q :=
  if h₁ : p = (nil.cons Gen.g₁).cons Gen.f₂ ∧ q = (nil.cons Gen.g₃).cons Gen.f₁ then
    eqToHom (congrArg d.mapPath h₁.1) ≫
      ((λ_ d.g₁).hom ▷ d.f₂ ≫ d.κ₁ ≫ (λ_ d.g₃).inv ▷ d.f₁ :
        d.mapPath ((nil.cons Gen.g₁).cons Gen.f₂) ⟶ d.mapPath ((nil.cons Gen.g₃).cons Gen.f₁)) ≫
      eqToHom (congrArg d.mapPath h₁.2).symm
  else if h₂ : p = (nil.cons Gen.g₁).cons Gen.f₁ ∧ q = (nil.cons Gen.g₂).cons Gen.f₁ then
    eqToHom (congrArg d.mapPath h₂.1) ≫
      ((λ_ d.g₁).hom ▷ d.f₁ ≫ d.κ₂ ≫ (λ_ d.g₂).inv ▷ d.f₁ :
        d.mapPath ((nil.cons Gen.g₁).cons Gen.f₁) ⟶ d.mapPath ((nil.cons Gen.g₂).cons Gen.f₁)) ≫
      eqToHom (congrArg d.mapPath h₂.2).symm
  else if h₃ : p = (nil.cons Gen.g₃).cons Gen.f₂ ∧ q = (nil.cons Gen.g₂).cons Gen.f₂ then
    eqToHom (congrArg d.mapPath h₃.1) ≫
      ((λ_ d.g₃).hom ▷ d.f₂ ≫ d.κ₃ ≫ (λ_ d.g₂).inv ▷ d.f₂ :
        d.mapPath ((nil.cons Gen.g₃).cons Gen.f₂) ⟶ d.mapPath ((nil.cons Gen.g₂).cons Gen.f₂)) ≫
      eqToHom (congrArg d.mapPath h₃.2).symm
  else eqToHom (congrArg d.mapPath (by
    cases η <;> simp_all only [not_and, cons.injEq, heq_eq_eq, reduceCtorEq, and_false, and_true,
      and_self, not_false_eq_true, not_true_eq_false, implies_true]))

/-- The image of a 2-cell of `D`: only paths `a ⟶ c` carry non-identity cells.
See more: Cooke, Excision of skein categories and factorisation homology, Definitions 2.19–2.20.
Catalogue: qt-def-two-sided-bar-construction-truncated. -/
noncomputable def mapCell : {x y : Obj} → (p q : Quiver.Path x y) → Cell p q →
    (d.mapPath p ⟶ d.mapPath q)
  | .a, .c, p, q, η => d.mapCellAC p q η
  | .a, .a, _, _, η | .a, .b, _, _, η | .b, .a, _, _, η | .b, .b, _, _, η | .b, .c, _, _, η
  | .c, .a, _, _, η | .c, .b, _, _, η | .c, .c, _, _, η => eqToHom (congrArg _ (by cases η; rfl))

open Classical in
/-- `TruncatedBarShape.laxFunctorMk`: the lax functor `D ⥤ᴸ C` determined by generator data,
with `map` by recursion on paths and `map₂` by deciding the path pair (`Cell` is `Prop`-valued).
Its unit cells are identities and its composition cells are unitors and associators.
See more: Cooke, Excision of skein categories and factorisation homology, Definitions 2.19–2.20.
Catalogue: qt-def-two-sided-bar-construction-truncated. -/
noncomputable def _root_.CategoryTheory.Bicategory.TruncatedBarShape.laxFunctorMk :
    TruncatedBarShape ⥤ᴸ C where
  obj := d.obj
  map p := d.mapPath p
  map₂ {_ _ p q} η := if h : p = q then eqToHom (congrArg d.mapPath h) else d.mapCell p q η.down
  map₂_id p := by simp only [↓reduceDIte, eqToHom_refl]
  map₂_comp η θ := by
    obtain ⟨η⟩ := η; obtain ⟨θ⟩ := θ
    cases η <;> cases θ <;>
      simp only [↓reduceDIte, eqToHom_refl, Category.id_comp, Category.comp_id]
  mapId _ := 𝟙 _
  mapComp p q := d.mapComp p q
  mapComp_naturality_left := by
    rintro x y z f f' ⟨η⟩ g
    have hc : ∀ {w : Obj} (h : Quiver.Path Obj.c w), w = .c := fun h => by
      induction h with
      | nil => rfl
      | cons _ e ih => subst ih; cases e
    cases η
    · simp only [↓reduceDIte, eqToHom_refl, Category.comp_id, id_whiskerRight,
        Category.id_comp]
    all_goals
      rcases g with _ | ⟨g', e⟩
      · exact (Bicategory.rightUnitor_naturality _).symm
      · cases e <;> cases hc g'
  mapComp_naturality_right := by
    rintro x y z f g g' ⟨η⟩
    have key : ∀ {u u' : d.xa ⟶ d.xb} {v v' : d.xb ⟶ d.xc}
        (X : (𝟙 d.xa ≫ u) ≫ v ⟶ (𝟙 d.xa ≫ u') ≫ v'),
        ((α_ (𝟙 d.xa) (𝟙 d.xa ≫ u) v).inv ≫ ((α_ (𝟙 d.xa) (𝟙 d.xa) u).inv ≫
          (ρ_ (𝟙 d.xa)).hom ▷ u) ▷ v) ≫ X =
        𝟙 d.xa ◁ X ≫ ((α_ (𝟙 d.xa) (𝟙 d.xa ≫ u') v').inv ≫ ((α_ (𝟙 d.xa) (𝟙 d.xa) u').inv ≫
          (ρ_ (𝟙 d.xa)).hom ▷ u') ▷ v') := by
      intros; bicategory
    cases η
    · simp only [↓reduceDIte, eqToHom_refl, Category.comp_id, whiskerLeft_id,
        Category.id_comp]
    all_goals
      rcases f with _ | ⟨f', e⟩
      · exact key _
      · cases e
  map₂_associator f g h := by
    have key₀ : ∀ {u v w : Obj} {F : d.obj u ⟶ d.obj v} {G : d.obj v ⟶ d.obj w} {M}
        (X : F ≫ G ⟶ M) (E : M = M),
        X ▷ 𝟙 _ ≫ (ρ_ M).hom ≫ eqToHom E = (α_ F G (𝟙 _)).hom ≫ F ◁ (ρ_ G).hom ≫ X := by
      intros; rw [eqToHom_refl]; bicategory
    have key : ∀ {u v w s t : Obj} {F : d.obj u ⟶ d.obj v} {G : d.obj v ⟶ d.obj w}
        {H : d.obj w ⟶ d.obj s} {M₁ N₁ M₂ N₂} (X : F ≫ G ⟶ M₁) (Y : M₁ ≫ H ⟶ N₁) (E : N₁ = N₂)
        (Z : G ≫ H ⟶ M₂) (W : F ≫ M₂ ⟶ N₂)
        (_ : X ▷ H ≫ Y ≫ eqToHom E = (α_ F G H).hom ≫ F ◁ Z ≫ W) (k : d.obj s ⟶ d.obj t)
        (E' : N₁ ≫ k = N₂ ≫ k),
        X ▷ (H ≫ k) ≫ ((α_ M₁ H k).inv ≫ Y ▷ k) ≫ eqToHom E' =
          (α_ F G (H ≫ k)).hom ≫ F ◁ ((α_ G H k).inv ≫ Z ▷ k) ≫ ((α_ F M₂ k).inv ≫ W ▷ k) := by
      intro _ _ _ _ _ F G H M₁ N₁ M₂ N₂ X Y E Z W ih k E'
      subst E; rw [eqToHom_refl, Category.comp_id] at ih; rw [eqToHom_refl, Category.comp_id]
      calc _ = (α_ (F ≫ G) H k).inv ≫ (X ▷ H ≫ Y) ▷ k := by bicategory
        _ = _ := by rw [ih]; bicategory
    induction h with
    | nil => split_ifs with hP; exacts [key₀ _ _, absurd rfl hP]
    | cons h e ih =>
      split_ifs at ih ⊢ with hP hP'
      · exact key _ _ _ _ _ ih _ _
      all_goals exact absurd (Quiver.Path.comp_assoc _ _ _) ‹_›
  map₂_leftUnitor f := by
    have key₀ : ∀ {u : Obj} (E : 𝟙 (d.obj u) = 𝟙 (d.obj u)),
        eqToHom E = (λ_ (𝟙 _)).inv ≫ 𝟙 (𝟙 _) ▷ 𝟙 _ ≫ (ρ_ (𝟙 _)).hom := by
      intros; rw [eqToHom_refl]; bicategory
    have key : ∀ {u v w : Obj} {M N : d.obj u ⟶ d.obj v} (E : M = N) (W : 𝟙 _ ≫ M ⟶ N)
        (_ : eqToHom E = (λ_ M).inv ≫ 𝟙 (𝟙 _) ▷ M ≫ W) (k : d.obj v ⟶ d.obj w)
        (E' : M ≫ k = N ≫ k),
        eqToHom E' = (λ_ (M ≫ k)).inv ≫ 𝟙 (𝟙 _) ▷ (M ≫ k) ≫ ((α_ _ M k).inv ≫ W ▷ k) := by
      intro _ _ _ M N E W ih k E'
      subst E
      have hW : W = (λ_ M).hom := by
        simpa only [id_whiskerRight, Category.id_comp, Iso.hom_inv_id_assoc, eqToHom_refl,
          Category.comp_id] using congrArg ((λ_ M).hom ≫ ·) ih.symm
      subst hW; rw [eqToHom_refl]; bicategory
    induction f with
    | nil => split_ifs with hP; exacts [key₀ _, absurd rfl hP]
    | cons f e ih =>
      split_ifs at ih ⊢ with hP hP'
      · exact key _ _ ih _ _
      all_goals exact absurd (Quiver.Path.nil_comp (V := Obj) _).symm ‹_›
  map₂_rightUnitor f := by
    have key : ∀ {u v : Obj} {M : d.obj u ⟶ d.obj v} (E : M = M),
        eqToHom E = (ρ_ M).inv ≫ M ◁ 𝟙 (𝟙 _) ≫ (ρ_ M).hom := by
      intros; simp only [eqToHom_refl, whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]
    split_ifs with hP
    exacts [key _, absurd rfl hP]

end TruncatedBarShape.LaxData

end Bicategory

end CategoryTheory
