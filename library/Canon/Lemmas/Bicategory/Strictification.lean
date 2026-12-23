/-
Every bicategory is biequivalent to a strict 2-category.
-/
import Canon.HigherFusion.FusionTwo.Classification.GrayCat
import Canon.Lemmas.Bicategory.Whitehead
import Mathlib.CategoryTheory.Bicategory.Coherence

/-!
# Strictification of bicategories

A pseudofunctor `F : D ⥤ᵖ B` factors through the bicategory `F.LocalImage` with the objects and the
1-morphisms of `D` and the 2-morphisms of `B` between their images. It is strict when `D` is. With
`D` the free category on the 1-morphisms of `B` this gives a strict 2-category biequivalent to `B`,
whose spaces of 2-morphisms are those of `B`.

## Main statements

* `CategoryTheory.Pseudofunctor.exists_strict_isBiequivalence`: every bicategory is biequivalent to
  a strict 2-category.
* `HigherFusion.LinearTwoCat.exists_isBiequivalence`: every linear 2-category is linearly
  biequivalent to a strict one.
-/

universe w w₁ w₂ v₁ v₂ u u₁ u₂

open CategoryTheory Bicategory

namespace CategoryTheory.Pseudofunctor

variable {D : Type u₁} [Bicategory.{w₁, v₁} D] {B : Type u₂} [Bicategory.{w₂, v₂} B]

/-- The bicategory with the objects and the 1-morphisms of `D` and the 2-morphisms of `B` between
their images under `F`. -/
structure LocalImage (F : D ⥤ᵖ B) where
  /-- The object of `D`. -/
  obj : D

namespace LocalImage

section Whiskering

variable (F : D ⥤ᵖ B) {a b c d : D}

/-- Whiskering on the left of a 2-morphism between images. -/
def left (f : a ⟶ b) {g h : b ⟶ c} (η : F.map g ⟶ F.map h) : F.map (f ≫ g) ⟶ F.map (f ≫ h) :=
  (F.mapComp f g).hom ≫ F.map f ◁ η ≫ (F.mapComp f h).inv

/-- Whiskering on the right of a 2-morphism between images. -/
def right {f g : a ⟶ b} (η : F.map f ⟶ F.map g) (h : b ⟶ c) : F.map (f ≫ h) ⟶ F.map (g ≫ h) :=
  (F.mapComp f h).hom ≫ η ▷ F.map h ≫ (F.mapComp g h).inv

/-- Whiskering an identity on the left gives an identity. -/
theorem left_id (f : a ⟶ b) (g : b ⟶ c) : left F f (𝟙 (F.map g)) = 𝟙 _ := by
  simp [left]

/-- Whiskering on the left respects composition. -/
theorem left_comp (f : a ⟶ b) {g h i : b ⟶ c} (η : F.map g ⟶ F.map h) (θ : F.map h ⟶ F.map i) :
    left F f (η ≫ θ) = left F f η ≫ left F f θ := by
  simp [left]

/-- Whiskering on the left by an identity 1-morphism. -/
theorem id_left {f g : a ⟶ b} (η : F.map f ⟶ F.map g) :
    left F (𝟙 a) η = F.map₂ (λ_ f).hom ≫ η ≫ F.map₂ (λ_ g).inv := by
  simp [left, mapComp_id_left_inv, whisker_exchange_assoc]

/-- Whiskering on the left by a composite. -/
theorem comp_left (f : a ⟶ b) (g : b ⟶ c) {h h' : c ⟶ d} (η : F.map h ⟶ F.map h') :
    left F (f ≫ g) η =
      F.map₂ (α_ f g h).hom ≫ left F f (left F g η) ≫ F.map₂ (α_ f g h').inv := by
  have h := whisker_exchange_assoc (F.mapComp f g).hom η
    ((F.mapComp f g).inv ▷ F.map h' ≫ (F.mapComp (f ≫ g) h').inv)
  simp only [comp_whiskerLeft, Category.assoc, hom_inv_whiskerRight_assoc] at h
  simp [left, Whitehead.map₂_associator_inv', h]

/-- Whiskering an identity on the right gives an identity. -/
theorem id_right (f : a ⟶ b) (g : b ⟶ c) : right F (𝟙 (F.map f)) g = 𝟙 _ := by
  simp [right]

/-- Whiskering on the right respects composition. -/
theorem comp_right {f g h : a ⟶ b} (η : F.map f ⟶ F.map g) (θ : F.map g ⟶ F.map h) (i : b ⟶ c) :
    right F (η ≫ θ) i = right F η i ≫ right F θ i := by
  simp [right]

/-- Whiskering on the right by an identity 1-morphism. -/
theorem right_id {f g : a ⟶ b} (η : F.map f ⟶ F.map g) :
    right F η (𝟙 b) = F.map₂ (ρ_ f).hom ≫ η ≫ F.map₂ (ρ_ g).inv := by
  simp [right, mapComp_id_right_inv, ← whisker_exchange_assoc]

/-- Whiskering on the right by a composite. -/
theorem right_comp {f f' : a ⟶ b} (η : F.map f ⟶ F.map f') (g : b ⟶ c) (h : c ⟶ d) :
    right F η (g ≫ h) =
      F.map₂ (α_ f g h).inv ≫ right F (right F η g) h ≫ F.map₂ (α_ f' g h).hom := by
  have h := whisker_exchange_assoc η (F.mapComp g h).hom
    (F.map f' ◁ (F.mapComp g h).inv ≫ (F.mapComp f' (g ≫ h)).inv)
  simp only [whiskerRight_comp, Category.assoc, whiskerLeft_hom_inv_assoc] at h
  simp [right, Whitehead.map₂_associator_inv', h]

/-- The two whiskerings commute. -/
theorem right_left (f : a ⟶ b) {g g' : b ⟶ c} (η : F.map g ⟶ F.map g') (h : c ⟶ d) :
    right F (left F f η) h =
      F.map₂ (α_ f g h).hom ≫ left F f (right F η h) ≫ F.map₂ (α_ f g' h).inv := by
  simp [left, right, Whitehead.map₂_associator_inv']

/-- The interchange law. -/
theorem left_comp_right {f g : a ⟶ b} {h i : b ⟶ c} (η : F.map f ⟶ F.map g)
    (θ : F.map h ⟶ F.map i) : left F f θ ≫ right F η i = right F η h ≫ left F g θ := by
  simp [left, right, whisker_exchange_assoc]

/-- `F` respects whiskering on the left. -/
theorem left_map₂ (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    left F f (F.map₂ η) = F.map₂ (f ◁ η) := by
  simp [left]

/-- `F` respects whiskering on the right. -/
theorem right_map₂ {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    right F (F.map₂ η) h = F.map₂ (η ▷ h) := by
  simp [right]

/-- The image of the pentagon. -/
theorem map₂_pentagon {e : D} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    right F (F.map₂ (α_ f g h).hom) i ≫ F.map₂ (α_ f (g ≫ h) i).hom ≫
        left F f (F.map₂ (α_ g h i).hom) =
      F.map₂ (α_ (f ≫ g) h i).hom ≫ F.map₂ (α_ f g (h ≫ i)).hom := by
  rw [right_map₂, left_map₂, ← F.map₂_comp, ← F.map₂_comp, pentagon, F.map₂_comp]

/-- The image of the triangle. -/
theorem map₂_triangle (f : a ⟶ b) (g : b ⟶ c) :
    F.map₂ (α_ f (𝟙 b) g).hom ≫ left F f (F.map₂ (λ_ g).hom) = right F (F.map₂ (ρ_ f).hom) g := by
  rw [right_map₂, left_map₂, ← F.map₂_comp, triangle]

end Whiskering

variable {F : D ⥤ᵖ B}

/-- The 1-morphisms of `D`, with the 2-morphisms of `B` between their images. -/
abbrev Hom (a b : LocalImage F) : Type v₁ :=
  InducedCategory (F.obj a.obj ⟶ F.obj b.obj) fun f : a.obj ⟶ b.obj => F.map f

instance : CategoryStruct (LocalImage F) where
  Hom := Hom
  id a := 𝟙 a.obj
  comp {a b c} f g := CategoryStruct.comp (X := a.obj) (Y := b.obj) (Z := c.obj) f g

instance (a b : LocalImage F) : Category (a ⟶ b) := inferInstanceAs (Category (Hom a b))

/-- The 1-morphism of `D`. -/
abbrev hom {a b : LocalImage F} (f : a ⟶ b) : a.obj ⟶ b.obj := f

/-- The 2-morphism of `B`. -/
abbrev cell {a b : LocalImage F} {f g : a ⟶ b} (η : f ⟶ g) : F.map (hom f) ⟶ F.map (hom g) :=
  InducedCategory.Hom.hom η

/-- A 2-morphism is determined by the one of `B`. -/
theorem hom_ext {a b : LocalImage F} {f g : a ⟶ b} {η θ : f ⟶ g} (h : cell η = cell θ) : η = θ :=
  InducedCategory.hom_ext h

instance : Bicategory (LocalImage F) where
  whiskerLeft f _ _ η := InducedCategory.homMk (left F (hom f) (cell η))
  whiskerRight η h := InducedCategory.homMk (right F (cell η) (hom h))
  associator f g h := InducedCategory.isoMk (F.map₂Iso (α_ (hom f) (hom g) (hom h)))
  leftUnitor f := InducedCategory.isoMk (F.map₂Iso (λ_ (hom f)))
  rightUnitor f := InducedCategory.isoMk (F.map₂Iso (ρ_ (hom f)))
  whiskerLeft_id f g := hom_ext (left_id F (hom f) (hom g))
  whiskerLeft_comp f _ _ _ η θ := hom_ext (left_comp F (hom f) (cell η) (cell θ))
  id_whiskerLeft η := hom_ext (id_left F (cell η))
  comp_whiskerLeft f g _ _ η := hom_ext (comp_left F (hom f) (hom g) (cell η))
  id_whiskerRight f g := hom_ext (id_right F (hom f) (hom g))
  comp_whiskerRight η θ i := hom_ext (comp_right F (cell η) (cell θ) (hom i))
  whiskerRight_id η := hom_ext (right_id F (cell η))
  whiskerRight_comp η g h := hom_ext (right_comp F (cell η) (hom g) (hom h))
  whisker_assoc f _ _ η h := hom_ext (right_left F (hom f) (cell η) (hom h))
  whisker_exchange η θ := hom_ext (left_comp_right F (cell η) (cell θ))
  pentagon f g h i := hom_ext (map₂_pentagon F (hom f) (hom g) (hom h) (hom i))
  triangle f g := hom_ext (map₂_triangle F (hom f) (hom g))

/-- An equality of 1-morphisms of `D` gives an equality. -/
theorem isoMk_eqToIso {a b : LocalImage F} {f g : a ⟶ b} (h : f = g) :
    InducedCategory.isoMk (F.map₂Iso (eqToIso (congrArg hom h))) = eqToIso h := by
  subst h
  exact Iso.ext (hom_ext (F.map₂_id (hom f)))

/-- The bicategory is strict when `D` is. -/
instance [Bicategory.Strict D] : Bicategory.Strict (LocalImage F) where
  id_comp f := Category.id_comp (hom f)
  comp_id f := Category.comp_id (hom f)
  assoc f g h := Category.assoc (hom f) (hom g) (hom h)
  leftUnitor_eqToIso f := (congrArg (fun i => InducedCategory.isoMk (F.map₂Iso i))
    (Strict.leftUnitor_eqToIso (hom f))).trans (isoMk_eqToIso _)
  rightUnitor_eqToIso f := (congrArg (fun i => InducedCategory.isoMk (F.map₂Iso i))
    (Strict.rightUnitor_eqToIso (hom f))).trans (isoMk_eqToIso _)
  associator_eqToIso f g h := (congrArg (fun i => InducedCategory.isoMk (F.map₂Iso i))
    (Strict.associator_eqToIso (hom f) (hom g) (hom h))).trans (isoMk_eqToIso _)

variable (F) in
/-- The pseudofunctor to `B`, the identity on 2-morphisms. -/
def incl : LocalImage F ⥤ᵖ B where
  obj a := F.obj a.obj
  map f := F.map (hom f)
  map₂ η := cell η
  mapId a := F.mapId a.obj
  mapComp f g := F.mapComp (hom f) (hom g)
  map₂_associator f g h := F.map₂_associator (hom f) (hom g) (hom h)
  map₂_left_unitor f := F.map₂_left_unitor (hom f)
  map₂_right_unitor f := F.map₂_right_unitor (hom f)

/-- The inclusion is a biequivalence if `F` reaches every object and, between images, every
1-morphism up to isomorphism. -/
theorem isBiequivalence_incl (h₀ : ∀ b, ∃ a, F.obj a = b)
    (h₁ : ∀ (a b : D) (g : F.obj a ⟶ F.obj b), ∃ f : a ⟶ b, Nonempty (F.map f ≅ g)) :
    (incl F).IsBiequivalence := by
  refine ⟨fun b => ?_, fun a b => ?_⟩
  · obtain ⟨a, rfl⟩ := h₀ b
    exact ⟨⟨a⟩, ⟨Bicategory.Equivalence.id _⟩⟩
  · have : ((incl F).mapFunctor a b).EssSurj := ⟨fun g => h₁ a.obj b.obj g⟩
    have : ((incl F).mapFunctor a b).Full := ⟨fun η => ⟨InducedCategory.homMk η, rfl⟩⟩
    have : ((incl F).mapFunctor a b).Faithful := ⟨fun h => hom_ext h⟩
    exact {}

section Linear

variable (k : Type w) [Field k] [∀ a b : B, Preadditive (a ⟶ b)]

instance (a b : LocalImage F) : Preadditive (a ⟶ b) := inferInstanceAs (Preadditive (Hom a b))

variable [∀ a b : B, Linear k (a ⟶ b)]

instance (a b : LocalImage F) : Linear k (a ⟶ b) := inferInstanceAs (Linear k (Hom a b))

/-- The bicategory is linear when `B` is. -/
instance [Bicategory.LocallyLinear k B] : Bicategory.LocallyLinear k (LocalImage F) where
  homFinite a b := ⟨fun f g => by
    have := Bicategory.LocallyLinear.homFinite (k := k) (F.obj a.obj) (F.obj b.obj)
    have := this.finiteDimensional_hom (F.map (hom f)) (F.map (hom g))
    exact Module.Finite.equiv (InducedCategory.homLinearEquiv (R := k) (X := f) (Y := g)).symm⟩
  whiskerLeft_add f _ _ η θ := hom_ext (by
    change left F (hom f) (cell η + cell θ) = left F (hom f) (cell η) + left F (hom f) (cell θ)
    simp [left, Bicategory.LocallyLinear.whiskerLeft_add k])
  whiskerLeft_smul f _ _ r η := hom_ext (by
    change left F (hom f) (r • cell η) = r • left F (hom f) (cell η)
    simp [left, Bicategory.LocallyLinear.whiskerLeft_smul])
  add_whiskerRight η θ h := hom_ext (by
    change right F (cell η + cell θ) (hom h) = right F (cell η) (hom h) + right F (cell θ) (hom h)
    simp [right, Bicategory.LocallyLinear.add_whiskerRight k])
  smul_whiskerRight r η h := hom_ext (by
    change right F (r • cell η) (hom h) = r • right F (cell η) (hom h)
    simp [right, Bicategory.LocallyLinear.smul_whiskerRight])

/-- The inclusion is linear. -/
instance : (incl F).LocallyLinear k where
  map₂_add _ _ := rfl
  map₂_smul _ _ := rfl

end Linear

end LocalImage

variable (B) in
/-- The composition of strings of 1-morphisms, from the free category on the 1-morphisms. -/
def composeStrings : LocallyDiscrete (Paths B) ⥤ᵖ B :=
  (FreeBicategory.inclusion B).comp (FreeBicategory.lift (𝟭q B))

variable (B) in
/-- The strings of 1-morphisms, with the 2-morphisms between their composites, form a bicategory
biequivalent to the given one. -/
theorem isBiequivalence_strings : (LocalImage.incl (composeStrings B)).IsBiequivalence :=
  LocalImage.isBiequivalence_incl (fun b => ⟨⟨b⟩, rfl⟩)
    fun _ _ g => ⟨⟨Quiver.Hom.toPath g⟩, ⟨λ_ g⟩⟩

variable (B) in
/-- Every bicategory is biequivalent to a strict 2-category. -/
theorem exists_strict_isBiequivalence :
    ∃ (S : Type u₂) (_ : Bicategory.{w₂, max u₂ v₂} S) (_ : Bicategory.Strict S) (F : S ⥤ᵖ B),
      F.IsBiequivalence :=
  ⟨LocalImage (composeStrings B), inferInstance, inferInstance, _, isBiequivalence_strings B⟩

end CategoryTheory.Pseudofunctor

open CategoryTheory.Pseudofunctor

/-- Every linear 2-category is linearly biequivalent to a strict one. -/
theorem HigherFusion.LinearTwoCat.exists_isBiequivalence (k : Type w) [Field k] (B : Type u)
    [Bicategory.{u, u} B] [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
    [Bicategory.LocallyLinear k B] :
    ∃ (S : LinearTwoCat.{w, u} k) (F : S ⥤ᵖ B), F.IsBiequivalence ∧ F.LocallyLinear k :=
  ⟨⟨LocalImage (composeStrings B)⟩, _, isBiequivalence_strings B, inferInstance⟩
