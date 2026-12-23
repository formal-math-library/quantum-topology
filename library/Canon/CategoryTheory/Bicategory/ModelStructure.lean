import Canon.CategoryTheory.Bicategory.Coherence
import Mathlib.CategoryTheory.Bicategory.Free
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

universe w v u w' v' u'

open CategoryTheory
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace CategoryTheory.Bicategory

/-- Transport of a left whiskering along equations of 1-morphisms. -/
theorem whiskerLeft_eqToHom_conj {C : Type*} [Bicategory C] {a b c : C} {X X' : a ⟶ b}
    (e : X = X') {Y Y' Z Z' : b ⟶ c} (eY : Y = Y') (eZ : Z = Z') (θ : Y' ⟶ Z') :
    X ◁ (eqToHom eY ≫ θ ≫ eqToHom eZ.symm) =
      eqToHom (by rw [e, eY]) ≫ X' ◁ θ ≫ eqToHom (by rw [e, eZ]) := by
  subst e eY eZ; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Transport of a right whiskering along equations of 1-morphisms. -/
theorem eqToHom_conj_whiskerRight {C : Type*} [Bicategory C] {a b c : C} {Y Y' Z Z' : a ⟶ b}
    (eY : Y = Y') (eZ : Z = Z') (θ : Y' ⟶ Z') {X X' : b ⟶ c} (e : X = X') :
    (eqToHom eY ≫ θ ≫ eqToHom eZ.symm) ▷ X =
      eqToHom (by rw [e, eY]) ≫ θ ▷ X' ≫ eqToHom (by rw [e, eZ]) := by
  subst e eY eZ; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Transport of an associator along equations of 1-morphisms. -/
theorem associator_eqToHom_conj {C : Type*} [Bicategory C] {a b c d : C} {X X' : a ⟶ b}
    {Y Y' : b ⟶ c} {Z Z' : c ⟶ d} (eX : X = X') (eY : Y = Y') (eZ : Z = Z') :
    (α_ X Y Z).hom = eqToHom (by rw [eX, eY, eZ]) ≫ (α_ X' Y' Z').hom ≫
      eqToHom (by rw [eX, eY, eZ]) := by
  subst eX eY eZ; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Transport of a left unitor along an equation of 1-morphisms. -/
theorem leftUnitor_eqToHom_conj {C : Type*} [Bicategory C] {a b : C} {X X' : a ⟶ b}
    (eX : X = X') :
    (λ_ X).hom = eqToHom (by rw [eX]) ≫ (λ_ X').hom ≫ eqToHom eX.symm := by
  subst eX; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Transport of a right unitor along an equation of 1-morphisms. -/
theorem rightUnitor_eqToHom_conj {C : Type*} [Bicategory C] {a b : C} {X X' : a ⟶ b}
    (eX : X = X') :
    (ρ_ X).hom = eqToHom (by rw [eX]) ≫ (ρ_ X').hom ≫ eqToHom eX.symm := by
  subst eX; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- A left whiskering conjugated by a right-whiskered isomorphism. -/
@[reassoc]
theorem conj_whiskerLeft {C : Type*} [Bicategory C] {a b c : C} {X X' : a ⟶ b} (i : X ≅ X')
    {Y Y' : b ⟶ c} (θ : Y ⟶ Y') :
    i.inv ▷ Y ≫ X ◁ θ ≫ i.hom ▷ Y' = X' ◁ θ := by
  rw [← whisker_exchange_assoc, inv_hom_whiskerRight, Category.comp_id]

/-- A right whiskering conjugated by a left-whiskered isomorphism. -/
@[reassoc]
theorem conj_whiskerRight {C : Type*} [Bicategory C] {a b c : C} {X X' : a ⟶ b} (θ : X ⟶ X')
    {Y Y' : b ⟶ c} (i : Y ≅ Y') :
    X ◁ i.inv ≫ θ ▷ Y ≫ X' ◁ i.hom = θ ▷ Y' := by
  rw [whisker_exchange_assoc, whiskerLeft_inv_hom, Category.comp_id]

/-- Conjugation of isomorphisms, inverted. -/
theorem conj_inv_of_hom {D : Type*} [Category D] {X Y X' Y' : D} (i : X ≅ X') (j : Y ≅ Y')
    (φ : X' ≅ Y') (ψ : X ≅ Y) (h : i.hom ≫ φ.hom = ψ.hom ≫ j.hom) :
    j.hom ≫ φ.inv ≫ i.inv = ψ.inv := by
  refine (Iso.hom_comp_eq_id ψ).1 ?_
  rw [← Category.assoc, ← h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]

/-- Lack's cofibrant replacement `B^c` of `B`: objects of `B`, bracketed words of 1-morphisms of
`B` as 1-morphisms, 2-morphisms of `B` between evaluations as 2-morphisms.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.88, prose.
Catalogue: qt-con-cofibrant-replacement. -/
def CofibrantReplacement (B : Type u) [Bicategory.{w, v} B] : Type u := B

namespace CofibrantReplacement

variable {B : Type u} [Bicategory.{w, v} B]

/-- A 1-morphism of `B^c`: a word of the free bicategory on the 1-morphisms of `B`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.88, prose.
Catalogue: qt-con-cofibrant-replacement. -/
structure Hom (X Y : B) where
  /-- The underlying bracketed word. -/
  word : FreeBicategory.Hom X Y
/-- The evaluation in `B` of a 1-morphism of `B^c`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.88, prose.
Catalogue: qt-con-cofibrant-replacement. -/
def Hom.eval {X Y : B} (f : Hom X Y) : X ⟶ Y :=
  FreeBicategory.liftHom (Prefunctor.id B) f.word
/-- The 1-morphisms of `B^c` are the words.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.88, prose.
Catalogue: qt-con-cofibrant-replacement. -/
instance quiver : Quiver (CofibrantReplacement B) := ⟨fun X Y => Hom (B := B) X Y⟩
/-- Identities and composites of `B^c` are the formal ones.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.88, prose.
Catalogue: qt-con-cofibrant-replacement. -/
instance categoryStruct : CategoryStruct.{max u v} (CofibrantReplacement B) where
  id X := Hom.mk (FreeBicategory.Hom.id (B := B) X)
  comp f g := Hom.mk (FreeBicategory.Hom.comp (Hom.word (B := B) f) (Hom.word (B := B) g))
/-- A 2-morphism of `B^c`: a 2-morphism of `B` between the evaluations.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.88, prose.
Catalogue: qt-con-cofibrant-replacement. -/
@[ext]
structure Hom₂ {X Y : CofibrantReplacement B} (f g : X ⟶ Y) where
  /-- The underlying 2-morphism of `B`. -/
  hom : Hom.eval (B := B) f ⟶ Hom.eval (B := B) g
/-- The hom-categories of `B^c` are those of `B` along evaluation.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.88, prose.
Catalogue: qt-con-cofibrant-replacement. -/
instance homCategory (X Y : CofibrantReplacement B) : Category.{w} (X ⟶ Y) where
  Hom f g := Hom₂ f g
  id f := Hom₂.mk (𝟙 _)
  comp η θ := Hom₂.mk (Hom₂.hom η ≫ Hom₂.hom θ)
  id_comp := by intros; exact Hom₂.ext (Category.id_comp _)
  comp_id := by intros; exact Hom₂.ext (Category.comp_id _)
  assoc := by intros; exact Hom₂.ext (Category.assoc _ _ _)
/-- The bicategory `B^c`: whiskerings, associators and unitors are those of `B`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.88, prose.
Catalogue: qt-con-cofibrant-replacement. -/
instance bicategory : Bicategory.{w, max u v} (CofibrantReplacement B) where
  homCategory := homCategory
  whiskerLeft {_ _ _} f {_ _} η := Hom₂.mk (Hom.eval (B := B) f ◁ Hom₂.hom η)
  whiskerRight {_ _ _} {_ _} η h := Hom₂.mk (Hom₂.hom η ▷ Hom.eval (B := B) h)
  associator f g h := Iso.mk
    (Hom₂.mk (α_ (Hom.eval (B := B) f) (Hom.eval (B := B) g) (Hom.eval (B := B) h)).hom)
    (Hom₂.mk (α_ (Hom.eval (B := B) f) (Hom.eval (B := B) g) (Hom.eval (B := B) h)).inv)
    (Hom₂.ext (α_ _ _ _).hom_inv_id) (Hom₂.ext (α_ _ _ _).inv_hom_id)
  leftUnitor f := Iso.mk (Hom₂.mk (λ_ (Hom.eval (B := B) f)).hom)
    (Hom₂.mk (λ_ (Hom.eval (B := B) f)).inv) (Hom₂.ext (λ_ _).hom_inv_id)
    (Hom₂.ext (λ_ _).inv_hom_id)
  rightUnitor f := Iso.mk (Hom₂.mk (ρ_ (Hom.eval (B := B) f)).hom)
    (Hom₂.mk (ρ_ (Hom.eval (B := B) f)).inv) (Hom₂.ext (ρ_ _).hom_inv_id)
    (Hom₂.ext (ρ_ _).inv_hom_id)
  whiskerLeft_id := by intros; exact Hom₂.ext (whiskerLeft_id _ _)
  whiskerLeft_comp := by intros; exact Hom₂.ext (whiskerLeft_comp _ _ _)
  id_whiskerLeft := by intros; exact Hom₂.ext (id_whiskerLeft _)
  comp_whiskerLeft := by intros; exact Hom₂.ext (comp_whiskerLeft _ _ _)
  id_whiskerRight := by intros; exact Hom₂.ext (id_whiskerRight _ _)
  comp_whiskerRight := by intros; exact Hom₂.ext (comp_whiskerRight _ _ _)
  whiskerRight_id := by intros; exact Hom₂.ext (whiskerRight_id _)
  whiskerRight_comp := by intros; exact Hom₂.ext (whiskerRight_comp _ _ _)
  whisker_assoc := by intros; exact Hom₂.ext (whisker_assoc _ _ _)
  whisker_exchange := by intros; exact Hom₂.ext (whisker_exchange _ _)
  pentagon := by intros; exact Hom₂.ext (pentagon _ _ _ _)
  triangle := by intros; exact Hom₂.ext (triangle _ _)
/-- Closes a coherence law of `counit`, whose structure isomorphisms are identities. -/
local macro "counit_law" : tactic => `(tactic| (intros; first
  | exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  | (show _ = 𝟙 _ ≫ 𝟙 _ ▷ _ ≫ _; rw [id_whiskerRight, Category.id_comp, Category.id_comp] <;> rfl)
  | (show _ = 𝟙 _ ≫ _ ◁ 𝟙 _ ≫ _; rw [whiskerLeft_id, Category.id_comp, Category.id_comp] <;> rfl)
  | (show _ = 𝟙 _ ≫ 𝟙 _ ▷ _ ≫ _ ≫ _ ◁ 𝟙 _ ≫ 𝟙 _; rw [id_whiskerRight, whiskerLeft_id,
      Category.id_comp, Category.id_comp, Category.id_comp, Category.comp_id] <;> rfl)
  | cat_disch))

/-- The counit `ε : B^c → B`, evaluating words: a strict homomorphism.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.88, prose.
Catalogue: qt-con-cofibrant-replacement. -/
def counit : StrictPseudofunctor (CofibrantReplacement B) B where
  obj X := X
  map f := Hom.eval (B := B) f
  map₂ η := Hom₂.hom η
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left := by counit_law
  map₂_whisker_right := by counit_law
  map₂_associator := by counit_law
  map₂_left_unitor := by counit_law
  map₂_right_unitor := by counit_law
  map_id _ := rfl
  mapId_eq_eqToIso _ := rfl
  map_comp _ _ := rfl
  mapComp_eq_eqToIso _ _ := rfl

variable {C : Type u'} [Bicategory.{w', v'} C]

/-- The strict homomorphism `B^c → C^c` that sends a word letterwise along `ψ` and a 2-morphism
`η` to `K η`, transported along `eval (ψ w) = K w`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.88, prose.
Catalogue: qt-con-cofibrant-replacement. -/
def liftWords (K : StrictPseudofunctor (CofibrantReplacement B) C)
    (ψ : ∀ {a b : B}, (a ⟶ b) → FreeBicategory.Hom (B := C) (K.obj a) (K.obj b))
    (h : ∀ {a b : CofibrantReplacement B} (u : a ⟶ b),
      Hom.eval (B := C) (Hom.mk (FreeBicategory.liftHom
        (⟨fun a => K.obj a, ψ⟩ : Prefunctor B (FreeBicategory C)) (Hom.word (B := B) u))) =
        K.map u) :
    StrictPseudofunctor (CofibrantReplacement B) (CofibrantReplacement C) where
  obj := K.obj
  map u := Hom.mk (FreeBicategory.liftHom
    (⟨fun a => K.obj a, ψ⟩ : Prefunctor B (FreeBicategory C)) (Hom.word (B := B) u))
  map₂ {_ _ u u'} η := Hom₂.mk (eqToHom (h u) ≫ K.map₂ η ≫ eqToHom (h u').symm)
  map₂_id u := Hom₂.ext (by
    change eqToHom (h u) ≫ K.map₂ (𝟙 u) ≫ eqToHom (h u).symm = 𝟙 _
    simp only [PrelaxFunctor.map₂_id, Category.id_comp, eqToHom_trans, eqToHom_refl])
  map₂_comp {_ _ u u' u''} η θ := Hom₂.ext (by
    change eqToHom (h u) ≫ K.map₂ (η ≫ θ) ≫ eqToHom (h u'').symm =
      (eqToHom (h u) ≫ K.map₂ η ≫ eqToHom (h u').symm) ≫
        (eqToHom (h u') ≫ K.map₂ θ ≫ eqToHom (h u'').symm)
    simp only [PrelaxFunctor.map₂_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp])
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left {_ _ _} u {v v'} η := Hom₂.ext (by
    change eqToHom (h (u ≫ v)) ≫ K.map₂ (u ◁ η) ≫ eqToHom (h (u ≫ v')).symm =
      𝟙 _ ≫ Hom.eval (B := C) _ ◁ (eqToHom (h v) ≫ K.map₂ η ≫ eqToHom (h v').symm) ≫ 𝟙 _
    rw [K.map₂_whisker_left, K.mapComp_eq_eqToIso, K.mapComp_eq_eqToIso,
      whiskerLeft_eqToHom_conj (h u) (h v) (h v')]
    simp only [eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
      Category.id_comp, Category.comp_id])
  map₂_whisker_right {_ _ _ u u'} η v := Hom₂.ext (by
    change eqToHom (h (u ≫ v)) ≫ K.map₂ (η ▷ v) ≫ eqToHom (h (u' ≫ v)).symm =
      𝟙 _ ≫ (eqToHom (h u) ≫ K.map₂ η ≫ eqToHom (h u').symm) ▷ Hom.eval (B := C) _ ≫ 𝟙 _
    rw [K.map₂_whisker_right, K.mapComp_eq_eqToIso, K.mapComp_eq_eqToIso,
      eqToHom_conj_whiskerRight (h u) (h u') _ (h v)]
    simp only [eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
      Category.id_comp, Category.comp_id])
  map₂_associator u v w := Hom₂.ext (by
    change eqToHom (h ((u ≫ v) ≫ w)) ≫ K.map₂ (α_ u v w).hom ≫ eqToHom (h (u ≫ v ≫ w)).symm =
      𝟙 _ ≫ 𝟙 _ ▷ _ ≫ (α_ (Hom.eval (B := C) _) _ _).hom ≫ _ ◁ 𝟙 _ ≫ 𝟙 _
    rw [K.map₂_associator, K.mapComp_eq_eqToIso, K.mapComp_eq_eqToIso, K.mapComp_eq_eqToIso,
      K.mapComp_eq_eqToIso]
    simp only [eqToIso.hom, eqToIso.inv, eqToHom_whiskerRight, whiskerLeft_eqToHom,
      id_whiskerRight, whiskerLeft_id, Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
      Category.id_comp, Category.comp_id]
    exact (associator_eqToHom_conj (h u) (h v) (h w)).symm)
  map₂_left_unitor {a _} u := Hom₂.ext (by
    change eqToHom (h (𝟙 a ≫ u)) ≫ K.map₂ (λ_ u).hom ≫ eqToHom (h u).symm =
      𝟙 _ ≫ 𝟙 _ ▷ _ ≫ (λ_ (Hom.eval (B := C) _)).hom
    rw [K.map₂_left_unitor, K.mapComp_eq_eqToIso, K.mapId_eq_eqToIso]
    simp only [eqToIso.hom, eqToHom_whiskerRight, id_whiskerRight, Category.assoc,
      eqToHom_trans_assoc, Category.id_comp]
    exact (leftUnitor_eqToHom_conj (h u)).symm)
  map₂_right_unitor {_ b} u := Hom₂.ext (by
    change eqToHom (h (u ≫ 𝟙 b)) ≫ K.map₂ (ρ_ u).hom ≫ eqToHom (h u).symm =
      𝟙 _ ≫ _ ◁ 𝟙 _ ≫ (ρ_ (Hom.eval (B := C) _)).hom
    rw [K.map₂_right_unitor, K.mapComp_eq_eqToIso, K.mapId_eq_eqToIso]
    simp only [eqToIso.hom, whiskerLeft_eqToHom, whiskerLeft_id, Category.assoc,
      eqToHom_trans_assoc, Category.id_comp]
    exact (rightUnitor_eqToHom_conj (h u)).symm)
  map_id _ := rfl
  mapId_eq_eqToIso _ := rfl
  map_comp _ _ := rfl
  mapComp_eq_eqToIso _ _ := rfl

/-- The action of `(−)^c` on a strict homomorphism `F : B → C`: letterwise on words, and `F` on
2-morphisms, transported along `eval (F^c w) = F (eval w)`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.88, prose.
Catalogue: qt-con-cofibrant-replacement. -/
def map (F : StrictPseudofunctor B C) :
    StrictPseudofunctor (CofibrantReplacement B) (CofibrantReplacement C) :=
  liftWords (counit.comp F) (fun g => .of (F.map g)) fun u => by
    obtain ⟨u⟩ := u
    change FreeBicategory.liftHom (𝟭q C) (FreeBicategory.liftHom
      (⟨fun a => F.obj a, fun g => .of (F.map g)⟩ : Prefunctor B (FreeBicategory C)) u) =
        F.map (FreeBicategory.liftHom (𝟭q B) u)
    induction u with
    | of _ => rfl
    | id a => exact (F.map_id a).symm
    | comp u v ihu ihv =>
      change _ ≫ _ = F.map (_ ≫ _)
      rw [ihu, ihv, F.map_comp]

variable (B) in
/-- The comultiplication `δ : B^c → (B^c)^c`: a letter `g` goes to the one-letter word on the
one-letter word `g`, and a 2-morphism to itself, transported along `eval (δ w) = w`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.88, prose.
Catalogue: qt-con-cofibrant-replacement. -/
def comul : StrictPseudofunctor (CofibrantReplacement B)
    (CofibrantReplacement (CofibrantReplacement B)) :=
  liftWords (StrictPseudofunctor.id (CofibrantReplacement B)) (fun g => .of (Hom.mk (.of g)))
    fun u => by
      obtain ⟨u⟩ := u
      change FreeBicategory.liftHom (𝟭q (CofibrantReplacement B)) (FreeBicategory.liftHom
        (⟨fun a => a, fun g => .of (Hom.mk (.of g))⟩ :
          Prefunctor B (FreeBicategory (CofibrantReplacement B))) u) = Hom.mk u
      induction u with
      | of _ => rfl
      | id _ => rfl
      | comp u v ihu ihv =>
        change _ ≫ _ = _
        rw [ihu, ihv]; rfl

/-- The comparison `eval (f̃ u) ≅ f (eval u)` for a word `u` over `B` and a homomorphism `f`, where
`f̃ u` applies `f` letter by letter; it is built from the structure isomorphisms of `f`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.89, prose.
Catalogue: qt-con-strictification-of-a-bicategory. -/
def evalMapIso (f : B ⥤ᵖ C) : {a b : B} → (u : FreeBicategory.Hom a b) →
    (FreeBicategory.liftHom (𝟭q C)
      (FreeBicategory.liftHom (f.toPrefunctor ⋙q FreeBicategory.of) u) ≅
      f.map (FreeBicategory.liftHom (𝟭q B) u))
  | _, _, .of _ => Iso.refl _
  | _, _, .id a => (f.mapId a).symm
  | _, _, .comp u v => whiskerRightIso (evalMapIso f u) _ ≪≫
      whiskerLeftIso _ (evalMapIso f v) ≪≫ (f.mapComp _ _).symm

end CofibrantReplacement

set_option linter.checkUnivs false in
/-- A strict 2-categorification `L(B)`: a strict 2-category with a strict homomorphism from `B`
through which every strict homomorphism from `B` to a strict 2-category factors uniquely.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.88, prose.
Catalogue: qt-con-strict-2-categorification-functor-l. -/
structure StrictCategorification.{w₁, v₁, u₁, w₀, v₀, u₀} (B : Type u₀)
    [Bicategory.{w₀, v₀} B] where
  /-- The objects of `L(B)`. -/
  obj : Type u₁
  /-- The bicategory structure of `L(B)`. -/
  [bicategory : Bicategory.{w₁, v₁} obj]
  /-- `L(B)` is a strict 2-category. -/
  [strict : Bicategory.Strict obj]
  /-- The unit `B → iL(B)`. -/
  unit : StrictPseudofunctor B obj
  /-- The factorization of a strict homomorphism through the unit. -/
  lift {C : Type u₁} [Bicategory.{w₁, v₁} C] [Bicategory.Strict C] :
    StrictPseudofunctor B C → StrictPseudofunctor obj C
  /-- The factorization composes with the unit to the given homomorphism. -/
  fac {C : Type u₁} [Bicategory.{w₁, v₁} C] [Bicategory.Strict C]
    (F : StrictPseudofunctor B C) : unit.comp (lift F) = F
  /-- The factorization is unique. -/
  uniq {C : Type u₁} [Bicategory.{w₁, v₁} C] [Bicategory.Strict C]
    (F : StrictPseudofunctor B C) (G : StrictPseudofunctor obj C) : unit.comp G = F → G = lift F

attribute [instance] StrictCategorification.bicategory StrictCategorification.strict

/-- The classical strictification st(B) `:= iL(B^c)`, realised as the explicit strict 2-category
of Appendix A.2 (`Strictification B`: paths of 1-morphisms of `B`, and 2-morphisms of `B` between
standard evaluations), with the zig-zag `B ← B^c → st(B)` whose left leg is
`CofibrantReplacement.counit` and right leg `ClassicalStrictification.rightLeg`. That the right
leg is the unit of a strict 2-categorification of `B^c` is a result, not part of the definition.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.89, prose.
Catalogue: qt-con-strictification-of-a-bicategory. -/
abbrev ClassicalStrictification (B : Type u) [Bicategory.{w, v} B] : Type u := Strictification B

namespace ClassicalStrictification

open CofibrantReplacement

variable {B : Type u} [Bicategory.{w, v} B]

/-- The hom-categories of the free bicategory on the underlying quiver of `B`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §A.2, prose.
Catalogue: qt-con-strictification-of-a-bicategory. -/
local instance freeHomCategory (a b : B) : Category (FreeBicategory.Hom a b) :=
  FreeBicategory.homCategory (B := B) a b

/-- The letters of a word, left to right: the path of 1-morphisms of `B` that it spells.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.89, prose.
Catalogue: qt-con-strictification-of-a-bicategory. -/
def flatten : {a b : FreeBicategory B} → (a ⟶ b) → Quiver.Path (V := B) a b
  | _, _, .of g => g.toPath
  | _, _, .id _ => .nil
  | _, _, .comp u v => (flatten u).comp (flatten v)

/-- The coherence 2-isomorphism of the free bicategory from a word to the standard bracketing of
its letters.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.89, prose.
Catalogue: qt-con-strictification-of-a-bicategory. -/
def flattenIso : {a b : FreeBicategory B} → (u : a ⟶ b) → (u ≅ Strictification.stdFree (flatten u))
  | _, _, .of _ => Iso.refl _
  | _, _, .id _ => Iso.refl _
  | _, _, .comp u v => by
    exact whiskerRightIso (B := FreeBicategory B) (flattenIso u) v ≪≫
      whiskerLeftIso (B := FreeBicategory B) (Strictification.stdFree (flatten u)) (flattenIso v) ≪≫
      (Strictification.stdFreeCompIso (flatten u) (flatten v)).symm

/-- The coherence 2-isomorphism `eval u ≅ stdEval (flatten u)` in `B`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.89, prose.
Catalogue: qt-con-strictification-of-a-bicategory. -/
def evalFlattenIso {a b : FreeBicategory B} (u : a ⟶ b) :
    FreeBicategory.liftHom (𝟭q B) u ≅ Strictification.stdEval (flatten u) :=
  (FreeBicategory.lift (𝟭q B)).map₂Iso (flattenIso u)

end ClassicalStrictification

end CategoryTheory.Bicategory

namespace CategoryTheory.FreeBicategory

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- Parallel 2-morphisms of the free bicategory evaluate to the same 2-morphism of `B`. -/
theorem lift_map₂_eq {a b : FreeBicategory B} {u v : a ⟶ b} (X Y : u ⟶ v) :
    (FreeBicategory.lift (𝟭q B)).map₂ X = (FreeBicategory.lift (𝟭q B)).map₂ Y :=
  congrArg _ (Subsingleton.elim X Y)

/-- Normalising a word from the empty path gives its letters. -/
theorem normalizeAux_nil {a b : B} (u : FreeBicategory.Hom a b) :
    FreeBicategory.normalizeAux Quiver.Path.nil u = ClassicalStrictification.flatten u := by
  induction u with
  | of g => rfl
  | id _ => rfl
  | comp u v ihu ihv => rw [FreeBicategory.normalizeAux_nil_comp, ihu, ihv]; rfl

/-- Words joined by a 2-morphism of the free bicategory have the same letters. -/
theorem flatten_eq_of_hom {a b : FreeBicategory B} {u u' : a ⟶ b} (c : u ⟶ u') :
    ClassicalStrictification.flatten u = ClassicalStrictification.flatten u' := by
  rw [← normalizeAux_nil, ← normalizeAux_nil]
  exact FreeBicategory.normalizeAux_congr Quiver.Path.nil c

end CategoryTheory.FreeBicategory

namespace CategoryTheory.Bicategory

namespace CofibrantReplacement

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u'} [Bicategory.{w', v'} C]

section evalMapIso

variable (f : B ⥤ᵖ C)

/-- `evalMapIso` of a composite word.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.89, prose.
Catalogue: qt-con-strictification-of-a-bicategory. -/
theorem evalMapIso_comp_hom {a b c : B} (u : FreeBicategory.Hom a b)
    (v : FreeBicategory.Hom b c) :
    (evalMapIso f (.comp u v)).hom = (evalMapIso f u).hom ▷ _ ≫ _ ◁ (evalMapIso f v).hom ≫
      (f.mapComp _ _).inv := rfl

/-- `evalMapIso` of the empty word.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.89, prose.
Catalogue: qt-con-strictification-of-a-bicategory. -/
theorem evalMapIso_id_hom (a : B) : (evalMapIso f (.id a)).hom = (f.mapId a).inv := rfl

/-- `evalMapIso` conjugates `f` of an associator to the associator.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.89, prose.
Catalogue: qt-con-strictification-of-a-bicategory. -/
theorem evalMapIso_associator {a b c d : B} (u : FreeBicategory.Hom a b)
    (v : FreeBicategory.Hom b c) (w : FreeBicategory.Hom c d) :
    (evalMapIso f (.comp (.comp u v) w)).hom ≫ f.map₂ (α_ (FreeBicategory.liftHom (𝟭q B) u)
      (FreeBicategory.liftHom (𝟭q B) v) (FreeBicategory.liftHom (𝟭q B) w)).hom =
      (α_ _ _ _).hom ≫ (evalMapIso f (.comp u (.comp v w))).hom := by
  simp only [evalMapIso_comp_hom, f.map₂_associator, comp_whiskerRight, whiskerLeft_comp,
    Category.assoc, FreeBicategory.liftHom.eq_3, Iso.inv_hom_id_assoc]
  rw [← whisker_exchange_assoc, inv_hom_whiskerRight_assoc, associator_naturality_right_assoc,
    associator_naturality_middle_assoc, associator_naturality_left_assoc]
  rfl

/-- `evalMapIso` conjugates `f` of a left unitor to the left unitor.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.89, prose.
Catalogue: qt-con-strictification-of-a-bicategory. -/
theorem evalMapIso_leftUnitor {a b : B} (u : FreeBicategory.Hom a b) :
    (evalMapIso f (.comp (.id a) u)).hom ≫
      f.map₂ (λ_ (FreeBicategory.liftHom (𝟭q B) u)).hom =
      (λ_ _).hom ≫ (evalMapIso f u).hom := by
  simp only [evalMapIso_comp_hom, evalMapIso_id_hom, f.map₂_left_unitor,
    Category.assoc]
  erw [Iso.inv_hom_id_assoc]
  rw [whisker_exchange_assoc, inv_hom_whiskerRight_assoc, leftUnitor_naturality]

/-- `evalMapIso` conjugates `f` of a right unitor to the right unitor.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.89, prose.
Catalogue: qt-con-strictification-of-a-bicategory. -/
theorem evalMapIso_rightUnitor {a b : B} (u : FreeBicategory.Hom a b) :
    (evalMapIso f (.comp u (.id b))).hom ≫
      f.map₂ (ρ_ (FreeBicategory.liftHom (𝟭q B) u)).hom =
      (ρ_ _).hom ≫ (evalMapIso f u).hom := by
  simp only [evalMapIso_comp_hom, evalMapIso_id_hom, f.map₂_right_unitor,
    Category.assoc]
  erw [Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
  exact rightUnitor_naturality _

/-- The inverse of `evalMapIso` of a composite word.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.89, prose.
Catalogue: qt-con-strictification-of-a-bicategory. -/
theorem evalMapIso_comp_inv {a b c : B} (u : FreeBicategory.Hom a b)
    (v : FreeBicategory.Hom b c) :
    (evalMapIso f (.comp u v)).inv = (f.mapComp _ _).hom ≫ _ ◁ (evalMapIso f v).inv ≫
      (evalMapIso f u).inv ▷ _ := by
  simp only [evalMapIso, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
    Category.assoc]

/-- `evalMapIso` conjugates `f` of a left whiskering to the left whiskering.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.89, prose.
Catalogue: qt-con-strictification-of-a-bicategory. -/
theorem evalMapIso_whiskerLeft {a b c : B} (u : FreeBicategory.Hom a b)
    {v v' : FreeBicategory.Hom b c}
    (η : FreeBicategory.liftHom (𝟭q B) v ⟶ FreeBicategory.liftHom (𝟭q B) v') :
    (evalMapIso f (.comp u v)).hom ≫ f.map₂ (FreeBicategory.liftHom (𝟭q B) u ◁ η) ≫
        (evalMapIso f (.comp u v')).inv =
      _ ◁ ((evalMapIso f v).hom ≫ f.map₂ η ≫ (evalMapIso f v').inv) := by
  simp only [evalMapIso_comp_hom, evalMapIso_comp_inv, f.map₂_whisker_left, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, ← whisker_exchange_assoc,
    hom_inv_whiskerRight, Category.comp_id, Category.assoc]

/-- `evalMapIso` conjugates `f` of a right whiskering to the right whiskering.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.89, prose.
Catalogue: qt-con-strictification-of-a-bicategory. -/
theorem evalMapIso_whiskerRight {a b c : B} {u u' : FreeBicategory.Hom a b}
    (η : FreeBicategory.liftHom (𝟭q B) u ⟶ FreeBicategory.liftHom (𝟭q B) u')
    (v : FreeBicategory.Hom b c) :
    (evalMapIso f (.comp u v)).hom ≫ f.map₂ (η ▷ FreeBicategory.liftHom (𝟭q B) v) ≫
        (evalMapIso f (.comp u' v)).inv =
      ((evalMapIso f u).hom ≫ f.map₂ η ≫ (evalMapIso f u').inv) ▷ _ := by
  simp only [evalMapIso_comp_hom, f.map₂_whisker_right, evalMapIso_comp_inv, Category.assoc,
    Iso.inv_hom_id_assoc, whisker_exchange_assoc, whiskerLeft_hom_inv_assoc, comp_whiskerRight]

/-- Pseudofunctor coherence: `evalMapIso` conjugates `f` of a coherence 2-morphism between words
over `B` to a coherence 2-morphism between the letterwise images.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.89, prose.
Catalogue: qt-con-strictification-of-a-bicategory. -/
theorem evalMapIso_lift {a b : FreeBicategory B} {u u' : a ⟶ b} (c : u ⟶ u') :
    ∃ d : FreeBicategory.liftHom (f.toPrefunctor ⋙q FreeBicategory.of) u ⟶
        FreeBicategory.liftHom (f.toPrefunctor ⋙q FreeBicategory.of) u',
      (evalMapIso f u).hom ≫ f.map₂ ((FreeBicategory.lift (𝟭q B)).map₂ c) ≫
        (evalMapIso f u').inv = (FreeBicategory.lift (𝟭q C)).map₂ d := by
  induction c using Quot.ind with | mk c => ?_
  induction c with
  | id u => exact ⟨𝟙 _, by erw [PrelaxFunctor.map₂_id, Category.id_comp, Iso.hom_inv_id]; rfl⟩
  | vcomp c₁ c₂ ih₁ ih₂ =>
    obtain ⟨d₁, h₁⟩ := ih₁
    obtain ⟨d₂, h₂⟩ := ih₂
    refine ⟨d₁ ≫ d₂, ?_⟩
    simp only [FreeBicategory.mk_vcomp, PrelaxFunctor.map₂_comp, ← h₁, ← h₂, Category.assoc,
      Iso.inv_hom_id_assoc]
  | whisker_left u c ih =>
    obtain ⟨d, h⟩ := ih
    induction d using Quot.ind with | mk d =>
    exact ⟨_ ◁ Quot.mk _ d, by erw [evalMapIso_whiskerLeft f u, h]; rfl⟩
  | whisker_right v c ih =>
    obtain ⟨d, h⟩ := ih
    induction d using Quot.ind with | mk d =>
    exact ⟨Quot.mk _ d ▷ _, by erw [evalMapIso_whiskerRight f _ v, h]; rfl⟩
  | associator u v w => exact ⟨(α_ _ _ _).hom, by
      rw [← Category.assoc]; erw [evalMapIso_associator f u v w, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]; rfl⟩
  | associator_inv u v w => exact ⟨(α_ _ _ _).inv,
      conj_inv_of_hom (evalMapIso f (.comp (.comp u v) w)) (evalMapIso f (.comp u (.comp v w)))
        (f.map₂Iso (α_ _ _ _)) (α_ _ _ _) (evalMapIso_associator f u v w)⟩
  | left_unitor u => exact ⟨(λ_ _).hom, by
      rw [← Category.assoc]; erw [evalMapIso_leftUnitor f u, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]; rfl⟩
  | left_unitor_inv u => exact ⟨(λ_ _).inv,
      conj_inv_of_hom (evalMapIso f (.comp (.id _) u)) (evalMapIso f u)
        (f.map₂Iso (λ_ _)) (λ_ _) (evalMapIso_leftUnitor f u)⟩
  | right_unitor u => exact ⟨(ρ_ _).hom, by
      rw [← Category.assoc]; erw [evalMapIso_rightUnitor f u, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]; rfl⟩
  | right_unitor_inv u => exact ⟨(ρ_ _).inv,
      conj_inv_of_hom (evalMapIso f (.comp u (.id _))) (evalMapIso f u)
        (f.map₂Iso (ρ_ _)) (ρ_ _) (evalMapIso_rightUnitor f u)⟩

end evalMapIso

end CofibrantReplacement

namespace ClassicalStrictification

variable {B : Type u} [Bicategory.{w, v} B]

attribute [local instance] freeHomCategory

/-- `evalFlattenIso` of a composite.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.89, prose.
Catalogue: qt-con-strictification-of-a-bicategory. -/
theorem evalFlattenIso_comp {a b c : FreeBicategory B} (u : a ⟶ b) (v : b ⟶ c) :
    evalFlattenIso (FreeBicategory.Hom.comp u v) = whiskerRightIso (evalFlattenIso u) _ ≪≫
      whiskerLeftIso _ (evalFlattenIso v) ≪≫ (Strictification.stdCompIso _ _).symm := by
  ext
  change (FreeBicategory.lift (𝟭q B)).map₂ ((flattenIso u).hom ▷ v ≫
    _ ◁ (flattenIso v).hom ≫ (Strictification.stdFreeCompIso _ _).inv) = _
  rw [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_whisker_left]
  simp only [FreeBicategory.lift_mapComp, Iso.refl_hom, Iso.refl_inv, Iso.trans_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom,
    evalFlattenIso, Strictification.stdCompIso, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv]
  erw [Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]
  rfl

/-- Conjugated by `evalFlattenIso`, a coherence 2-morphism is an identity.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.89, prose.
Catalogue: qt-con-strictification-of-a-bicategory. -/
theorem evalFlattenIso_conj {a b : FreeBicategory B} {u u' : a ⟶ b} (c : u ⟶ u') :
    (evalFlattenIso u).inv ≫ (FreeBicategory.lift (𝟭q B)).map₂ c ≫ (evalFlattenIso u').hom =
      eqToHom (congrArg Strictification.stdEval (FreeBicategory.flatten_eq_of_hom c)) := by
  have e := FreeBicategory.lift_map₂_eq ((flattenIso u).inv ≫ c ≫ (flattenIso u').hom)
    (eqToHom (congrArg Strictification.stdFree (FreeBicategory.flatten_eq_of_hom c)))
  simp only [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_eqToHom] at e
  exact e

/-- An `eqToHom` of st(B) is the `eqToHom` of `B` between standard evaluations.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.89, prose.
Catalogue: qt-con-strictification-of-a-bicategory. -/
theorem eqToHom_eq {a b : ClassicalStrictification B} {p q : a ⟶ b} (e : p = q) :
    eqToHom e = (eqToHom (congrArg Strictification.stdEval e) :
      Strictification.stdEval p ⟶ Strictification.stdEval q) := by
  cases e; rfl

end ClassicalStrictification

namespace CofibrantReplacement

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u'} [Bicategory.{w', v'} C]

/-- The strict homomorphism `f̃ : B^c → C^c` induced by a homomorphism `f : B → C`: letterwise on
words, and on 2-morphisms `f` conjugated by the comparison `eval (f̃ w) ≅ f (eval w)`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.89, prose.
Catalogue: qt-con-strictification-of-a-bicategory. -/
def mapPseudofunctor (f : B ⥤ᵖ C) :
    StrictPseudofunctor (CofibrantReplacement B) (CofibrantReplacement C) where
  obj X := f.obj X
  map u := Hom.mk (FreeBicategory.liftHom (f.toPrefunctor ⋙q FreeBicategory.of) u.word)
  map₂ {_ _ u u'} η :=
    Hom₂.mk ((evalMapIso f u.word).hom ≫ f.map₂ η.hom ≫ (evalMapIso f u'.word).inv)
  map₂_id u := Hom₂.ext (by
    change (evalMapIso f u.word).hom ≫ f.map₂ (𝟙 _) ≫ _ = 𝟙 _
    rw [PrelaxFunctor.map₂_id, Category.id_comp, Iso.hom_inv_id])
  map₂_comp η θ := Hom₂.ext (by
    change _ ≫ f.map₂ (η.hom ≫ θ.hom) ≫ _ = (_ ≫ _ ≫ _) ≫ (_ ≫ _ ≫ _)
    simp only [PrelaxFunctor.map₂_comp, Category.assoc, Iso.inv_hom_id_assoc])
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left {_ _ _} u {_ _} η := Hom₂.ext ((evalMapIso_whiskerLeft f u.word η.hom).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm)
  map₂_whisker_right η v := Hom₂.ext ((evalMapIso_whiskerRight f η.hom v.word).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm)
  map₂_associator u v w := Hom₂.ext (by
    change (evalMapIso f (.comp (.comp u.word v.word) w.word)).hom ≫ f.map₂ (α_ _ _ _).hom ≫
      (evalMapIso f (.comp u.word (.comp v.word w.word))).inv =
        𝟙 _ ≫ 𝟙 _ ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ 𝟙 _ ≫ 𝟙 _
    rw [← Category.assoc, evalMapIso_associator, Category.assoc, Iso.hom_inv_id,
      id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp, Category.id_comp,
      Category.comp_id])
  map₂_left_unitor u := Hom₂.ext (by
    change (evalMapIso f (.comp (.id _) u.word)).hom ≫ f.map₂ (λ_ _).hom ≫
      (evalMapIso f u.word).inv = 𝟙 _ ≫ 𝟙 _ ▷ _ ≫ (λ_ _).hom
    rw [← Category.assoc, evalMapIso_leftUnitor, Category.assoc, Iso.hom_inv_id,
      id_whiskerRight, Category.id_comp, Category.id_comp, Category.comp_id])
  map₂_right_unitor u := Hom₂.ext (by
    change (evalMapIso f (.comp u.word (.id _))).hom ≫ f.map₂ (ρ_ _).hom ≫
      (evalMapIso f u.word).inv = 𝟙 _ ≫ _ ◁ 𝟙 _ ≫ (ρ_ _).hom
    rw [← Category.assoc, evalMapIso_rightUnitor, Category.assoc, Iso.hom_inv_id,
      whiskerLeft_id, Category.id_comp, Category.id_comp, Category.comp_id])
  map_id _ := rfl
  mapId_eq_eqToIso _ := rfl
  map_comp _ _ := rfl
  mapComp_eq_eqToIso _ _ := rfl

end CofibrantReplacement

namespace ClassicalStrictification

open CofibrantReplacement

variable {B : Type u} [Bicategory.{w, v} B]

attribute [local instance] freeHomCategory

/-- The right leg `B^c → st(B)` of the zig-zag: a word goes to its letters, and a 2-morphism is
transported along the coherence isomorphisms `evalFlattenIso`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.89, prose.
Catalogue: qt-con-strictification-of-a-bicategory. -/
def rightLeg : StrictPseudofunctor (CofibrantReplacement B) (ClassicalStrictification B) where
  obj X := X
  map u := flatten u.word
  map₂ {_ _ u u'} η :=
    show Strictification.stdEval (flatten u.word) ⟶ Strictification.stdEval (flatten u'.word) from
      (evalFlattenIso u.word).inv ≫ η.hom ≫ (evalFlattenIso u'.word).hom
  map₂_id u := by
    change (evalFlattenIso u.word).inv ≫ 𝟙 _ ≫ (evalFlattenIso u.word).hom = 𝟙 _
    rw [Category.id_comp, Iso.inv_hom_id]
  map₂_comp η θ := by
    change _ ≫ (η.hom ≫ θ.hom) ≫ _ = (_ ≫ _ ≫ _) ≫ (_ ≫ _ ≫ _)
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left {_ _ _} u {v v'} η := by
    change (evalFlattenIso (.comp u.word v.word)).inv ≫ (Hom.eval u ◁ η.hom) ≫
        (evalFlattenIso (.comp u.word v'.word)).hom = 𝟙 _ ≫
          ((Strictification.stdCompIso (flatten u.word) (flatten v.word)).hom ≫
          (𝟙 _ ▷ _ ≫ _ ◁ ((evalFlattenIso v.word).inv ≫ η.hom ≫ (evalFlattenIso v'.word).hom)) ≫
          (Strictification.stdCompIso (flatten u.word) (flatten v'.word)).inv) ≫ 𝟙 _
    simp only [evalFlattenIso_comp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
      Category.assoc, Category.id_comp, Category.comp_id, id_whiskerRight, whiskerLeft_comp]
    erw [← whiskerLeft_comp_assoc, conj_whiskerLeft_assoc, whiskerLeft_comp_assoc]
  map₂_whisker_right {_ _ _ u u'} η v := by
    change (evalFlattenIso (.comp u.word v.word)).inv ≫ (η.hom ▷ Hom.eval v) ≫
        (evalFlattenIso (.comp u'.word v.word)).hom = 𝟙 _ ≫
          ((Strictification.stdCompIso (flatten u.word) (flatten v.word)).hom ≫
          (((evalFlattenIso u.word).inv ≫ η.hom ≫ (evalFlattenIso u'.word).hom) ▷ _ ≫
            _ ◁ 𝟙 _) ≫ (Strictification.stdCompIso (flatten u'.word) (flatten v.word)).inv) ≫ 𝟙 _
    simp only [evalFlattenIso_comp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
      Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_id, comp_whiskerRight]
    erw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, conj_whiskerRight_assoc,
      comp_whiskerRight_assoc, comp_whiskerRight_assoc]
  map₂_associator u v w := by
    simp only [Iso.refl_hom, Iso.refl_inv, id_whiskerRight, Category.id_comp,
      Strict.associator_eqToIso, eqToIso.hom]
    erw [whiskerLeft_id, Category.comp_id, Category.comp_id]
    rw [eqToHom_eq]
    exact evalFlattenIso_conj
      (Bicategory.associator (B := FreeBicategory B) u.word v.word w.word).hom
  map₂_left_unitor u := by
    simp only [Iso.refl_hom, id_whiskerRight, Category.id_comp, Strict.leftUnitor_eqToIso,
      eqToIso.hom]
    rw [eqToHom_eq]
    exact evalFlattenIso_conj (Bicategory.leftUnitor (B := FreeBicategory B) u.word).hom
  map₂_right_unitor u := by
    simp only [Iso.refl_hom, whiskerLeft_id, Category.id_comp, Strict.rightUnitor_eqToIso,
      eqToIso.hom]
    rw [eqToHom_eq]
    exact evalFlattenIso_conj (Bicategory.rightUnitor (B := FreeBicategory B) u.word).hom
  map_id _ := rfl
  mapId_eq_eqToIso _ := rfl
  map_comp _ _ := rfl
  mapComp_eq_eqToIso _ _ := rfl

/-- The factorisation `st(B) → C` of a strict homomorphism `G : B^c → C` into a strict 2-category
that sends every coherence 2-morphism of `B^c` to an identity: a path goes to `G` of its standard
bracketing.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.89, prose.
Catalogue: qt-con-strictification-of-a-bicategory. -/
def desc {C : Type*} [Bicategory C] [Bicategory.Strict C]
    (G : StrictPseudofunctor (CofibrantReplacement B) C)
    (hG : ∀ {a b : FreeBicategory B} {u u' : a ⟶ b} (c : u ⟶ u'),
      ∃ h : G.map (Hom.mk u) = G.map (Hom.mk u'),
        G.map₂ (Hom₂.mk (f := Hom.mk u) (g := Hom.mk u')
          ((FreeBicategory.lift (𝟭q B)).map₂ c)) = eqToHom h) :
    StrictPseudofunctor (ClassicalStrictification B) C :=
  StrictPseudofunctor.mk'' {
    obj := G.obj
    map p := G.map (Hom.mk (Strictification.stdFree p))
    map₂ {_ _ p p'} θ := G.map₂ (Hom₂.mk (f := Hom.mk (Strictification.stdFree p))
      (g := Hom.mk (Strictification.stdFree p')) θ)
    map₂_id _ := G.map₂_id _
    map₂_comp _ _ := G.map₂_comp _ _
    map_id a := G.map_id a
    map_comp p q := (hG (Strictification.stdFreeCompIso p q).hom).1.trans (G.map_comp _ _)
    map₂_whisker_left {_ _ _} p {q q'} θ := by
      obtain ⟨h₁, e₁⟩ := hG (Strictification.stdFreeCompIso p q).hom
      obtain ⟨h₂, e₂⟩ := hG (Strictification.stdFreeCompIso p q').inv
      have key : G.map₂ (Hom₂.mk (f := Hom.mk (Strictification.stdFree (p ≫ q)))
          (g := Hom.mk (Strictification.stdFree (p ≫ q'))) (p ◁ θ)) =
          G.map₂ (Hom₂.mk (f := Hom.mk (Strictification.stdFree (p ≫ q)))
              (g := Hom.mk (.comp (Strictification.stdFree p) (Strictification.stdFree q)))
              ((FreeBicategory.lift (𝟭q B)).map₂ (Strictification.stdFreeCompIso p q).hom) ≫
            Bicategory.whiskerLeft (B := CofibrantReplacement B)
              (Hom.mk (Strictification.stdFree p))
              (Hom₂.mk (f := Hom.mk (Strictification.stdFree q))
                (g := Hom.mk (Strictification.stdFree q')) θ) ≫
            Hom₂.mk (f := Hom.mk (.comp (Strictification.stdFree p) (Strictification.stdFree q')))
              (g := Hom.mk (Strictification.stdFree (p ≫ q')))
              ((FreeBicategory.lift (𝟭q B)).map₂ (Strictification.stdFreeCompIso p q').inv)) :=
        congrArg G.map₂ (Hom₂.ext (by
          change _ ≫ (𝟙 _ ▷ _ ≫ _) ≫ _ = _ ≫ _ ≫ _
          rw [id_whiskerRight, Category.id_comp]
          try rfl))
      refine key.trans ?_
      rw [G.map₂_comp, G.map₂_comp, G.map₂_whisker_left]
      simp only [e₁, e₂, G.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc,
        eqToHom_trans, eqToHom_trans_assoc]
    map₂_whisker_right {_ _ _ p p'} θ q := by
      obtain ⟨h₁, e₁⟩ := hG (Strictification.stdFreeCompIso p q).hom
      obtain ⟨h₂, e₂⟩ := hG (Strictification.stdFreeCompIso p' q).inv
      have key : G.map₂ (Hom₂.mk (f := Hom.mk (Strictification.stdFree (p ≫ q)))
          (g := Hom.mk (Strictification.stdFree (p' ≫ q))) (θ ▷ q)) =
          G.map₂ (Hom₂.mk (f := Hom.mk (Strictification.stdFree (p ≫ q)))
              (g := Hom.mk (.comp (Strictification.stdFree p) (Strictification.stdFree q)))
              ((FreeBicategory.lift (𝟭q B)).map₂ (Strictification.stdFreeCompIso p q).hom) ≫
            Bicategory.whiskerRight (B := CofibrantReplacement B)
              (Hom₂.mk (f := Hom.mk (Strictification.stdFree p))
                (g := Hom.mk (Strictification.stdFree p')) θ)
              (Hom.mk (Strictification.stdFree q)) ≫
            Hom₂.mk (f := Hom.mk (.comp (Strictification.stdFree p') (Strictification.stdFree q)))
              (g := Hom.mk (Strictification.stdFree (p' ≫ q)))
              ((FreeBicategory.lift (𝟭q B)).map₂ (Strictification.stdFreeCompIso p' q).inv)) :=
        congrArg G.map₂ (Hom₂.ext (by
          change _ ≫ (_ ≫ _ ◁ 𝟙 _) ≫ _ = _ ≫ _ ≫ _
          rw [whiskerLeft_id, Category.comp_id]
          try rfl))
      refine key.trans ?_
      rw [G.map₂_comp, G.map₂_comp, G.map₂_whisker_right]
      simp only [e₁, e₂, G.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc,
        eqToHom_trans, eqToHom_trans_assoc] }

variable {A : Type u'} [Bicategory.{w', v'} A]

/-- The strict homomorphism `st(f) := iL(f̃) : st(A) → st(B)` induced by a homomorphism `f`: the
factorisation of `f̃` followed by the right leg of `B`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.89, prose.
Catalogue: qt-con-strictification-of-a-bicategory. -/
def map (f : A ⥤ᵖ B) :
    StrictPseudofunctor (ClassicalStrictification A) (ClassicalStrictification B) :=
  desc ((mapPseudofunctor f).comp rightLeg) fun c => by
    obtain ⟨d, hd⟩ := CofibrantReplacement.evalMapIso_lift f c
    refine ⟨FreeBicategory.flatten_eq_of_hom d, ?_⟩
    rw [eqToHom_eq]
    refine Eq.trans ?_ (evalFlattenIso_conj d)
    change (evalFlattenIso _).inv ≫ ((evalMapIso f _).hom ≫ f.map₂ _ ≫
      (evalMapIso f _).inv) ≫ (evalFlattenIso _).hom = _
    rw [hd]

end ClassicalStrictification

/-- A pasting expression: 2-morphisms of `B` between evaluated bracketed words, pasted freely.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.88, prose.
Catalogue: qt-def-well-typed-pasting-diagram. -/
inductive PastingExpression (B : Type u) [Bicategory.{w, v} B] :
    FreeBicategory B → FreeBicategory B → Type (max u v w)
  /-- A single 2-morphism `θ : s ⇒ t` with bracketed boundary words. -/
  | cell {a b : FreeBicategory B} (s t : a ⟶ b) (θ : FreeBicategory.liftHom (Prefunctor.id B) s ⟶
      FreeBicategory.liftHom (Prefunctor.id B) t) : PastingExpression B a b
  /-- Vertical pasting, `D` above `E`. -/
  | vcomp {a b : FreeBicategory B} (D E : PastingExpression B a b) : PastingExpression B a b
  /-- Horizontal pasting, `D` then `E`. -/
  | hcomp {a b c : FreeBicategory B} (D : PastingExpression B a b) (E : PastingExpression B b c) :
      PastingExpression B a c

namespace PastingExpression

variable {B : Type u} [Bicategory.{w, v} B]

/-- The source word of a pasting expression.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.88, prose.
Catalogue: qt-def-well-typed-pasting-diagram. -/
def src : {a b : FreeBicategory B} → PastingExpression B a b → (a ⟶ b)
  | _, _, cell s _ _ => s
  | _, _, vcomp D _ => D.src
  | _, _, hcomp D E => D.src ≫ E.src
/-- The target word of a pasting expression.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.88, prose.
Catalogue: qt-def-well-typed-pasting-diagram. -/
def tgt : {a b : FreeBicategory B} → PastingExpression B a b → (a ⟶ b)
  | _, _, cell _ t _ => t
  | _, _, vcomp _ E => E.tgt
  | _, _, hcomp D E => D.tgt ≫ E.tgt
/-- Well-typed: at each vertical junction a constraint 2-morphism (one of the free bicategory,
built from associators and unitors) goes from the target word above to the source word below.
Diagrams are edge-labelled: each letter of a boundary word is one edge, and a 1-morphism of `B`
used as a letter is atomic. The junction test erases brackets and formal identities only; it does
not compose letters in `B` (the letter `f ≫ g` is one edge, not the two edges `f`, `g`) and does
not erase a letter `𝟙 a` of `B` (an edge labelled by an identity, not an empty boundary).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.2, p.88, prose.
Catalogue: qt-def-well-typed-pasting-diagram. -/
def WellTyped : {a b : FreeBicategory B} → PastingExpression B a b → Prop
  | _, _, cell _ _ _ => True
  | _, _, vcomp D E => D.WellTyped ∧ E.WellTyped ∧ Nonempty (D.tgt ⟶ E.src)
  | _, _, hcomp D E => D.WellTyped ∧ E.WellTyped

end PastingExpression

end CategoryTheory.Bicategory
