/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Monoidal/Free/Basic.lean
  Copyright (c) 2021 Markus Himmel. Authors: Markus Himmel
-/
/-
The free symmetric monoidal category on a type, as a term model.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The term model of the free symmetric monoidal category on a type

For a type `G` of generating objects, `FreeSymmetricMonoidalCategory G` has as objects the formal
tensor words in the elements of `G` and a formal unit, and as morphisms the formal composites and
tensor products of identities, associators, unitors and symmetries, modulo the laws of a symmetric
monoidal category.  A function `G → D` into a symmetric monoidal category extends to a symmetric
monoidal functor `project`, strict on the nose.

The construction follows Mathlib's `FreeMonoidalCategory`, with one more generating morphism (the
symmetry) and five more laws (its naturality on both sides, the two hexagons, and involutivity).

## Main definitions

* `CategoryTheory.FreeSymmetricMonoidalCategory G`: the term model, a symmetric monoidal category.
* `CategoryTheory.FreeSymmetricMonoidalCategory.project f`: the symmetric monoidal functor
  extending `f : G → D`.
* `CategoryTheory.FreeSymmetricMonoidalCategory.Hom.inductionOn`: induction on morphisms.
-/

universe v' u u'

namespace CategoryTheory

open MonoidalCategory

/-- The objects of the free symmetric monoidal category on `G`: formal tensor words in the
elements of `G` and a formal unit. -/
inductive FreeSymmetricMonoidalCategory (G : Type u) : Type u
  | of : G → FreeSymmetricMonoidalCategory G
  | unit : FreeSymmetricMonoidalCategory G
  | tensor : FreeSymmetricMonoidalCategory G → FreeSymmetricMonoidalCategory G →
      FreeSymmetricMonoidalCategory G

namespace FreeSymmetricMonoidalCategory

variable {G : Type u}

/-- Formal composites and tensor products of identities, associators, unitors and symmetries. -/
inductive Hom : FreeSymmetricMonoidalCategory G → FreeSymmetricMonoidalCategory G → Type u
  | id (X) : Hom X X
  | α_hom (X Y Z : FreeSymmetricMonoidalCategory G) :
      Hom ((X.tensor Y).tensor Z) (X.tensor (Y.tensor Z))
  | α_inv (X Y Z : FreeSymmetricMonoidalCategory G) :
      Hom (X.tensor (Y.tensor Z)) ((X.tensor Y).tensor Z)
  | l_hom (X) : Hom (unit.tensor X) X
  | l_inv (X) : Hom X (unit.tensor X)
  | ρ_hom (X : FreeSymmetricMonoidalCategory G) : Hom (X.tensor unit) X
  | ρ_inv (X : FreeSymmetricMonoidalCategory G) : Hom X (X.tensor unit)
  | β (X Y : FreeSymmetricMonoidalCategory G) : Hom (X.tensor Y) (Y.tensor X)
  | comp {X Y Z} (f : Hom X Y) (g : Hom Y Z) : Hom X Z
  | whiskerLeft (X : FreeSymmetricMonoidalCategory G) {Y₁ Y₂} (f : Hom Y₁ Y₂) :
      Hom (X.tensor Y₁) (X.tensor Y₂)
  | whiskerRight {X₁ X₂} (f : Hom X₁ X₂) (Y : FreeSymmetricMonoidalCategory G) :
      Hom (X₁.tensor Y) (X₂.tensor Y)
  | tensor {W X Y Z} (f : Hom W Y) (g : Hom X Z) : Hom (W.tensor X) (Y.tensor Z)

/-- The laws of a symmetric monoidal category, as a relation on formal morphisms. -/
inductive HomEquiv : ∀ {X Y : FreeSymmetricMonoidalCategory G}, Hom X Y → Hom X Y → Prop
  | refl {X Y} (f : Hom X Y) : HomEquiv f f
  | symm {X Y} (f g : Hom X Y) : HomEquiv f g → HomEquiv g f
  | trans {X Y} {f g h : Hom X Y} : HomEquiv f g → HomEquiv g h → HomEquiv f h
  | comp {X Y Z} {f f' : Hom X Y} {g g' : Hom Y Z} :
      HomEquiv f f' → HomEquiv g g' → HomEquiv (f.comp g) (f'.comp g')
  | whiskerLeft (X) {Y Z} (f f' : Hom Y Z) :
      HomEquiv f f' → HomEquiv (f.whiskerLeft X) (f'.whiskerLeft X)
  | whiskerRight {Y Z} (f f' : Hom Y Z) (X) :
      HomEquiv f f' → HomEquiv (f.whiskerRight X) (f'.whiskerRight X)
  | tensor {W X Y Z} {f f' : Hom W X} {g g' : Hom Y Z} :
      HomEquiv f f' → HomEquiv g g' → HomEquiv (f.tensor g) (f'.tensor g')
  | tensorHom_def {X₁ Y₁ X₂ Y₂} (f : Hom X₁ Y₁) (g : Hom X₂ Y₂) :
      HomEquiv (f.tensor g) ((f.whiskerRight X₂).comp (g.whiskerLeft Y₁))
  | comp_id {X Y} (f : Hom X Y) : HomEquiv (f.comp (Hom.id _)) f
  | id_comp {X Y} (f : Hom X Y) : HomEquiv ((Hom.id _).comp f) f
  | assoc {X Y U V : FreeSymmetricMonoidalCategory G} (f : Hom X U) (g : Hom U V) (h : Hom V Y) :
      HomEquiv ((f.comp g).comp h) (f.comp (g.comp h))
  | id_tensorHom_id {X Y} : HomEquiv ((Hom.id X).tensor (Hom.id Y)) (Hom.id _)
  | tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : FreeSymmetricMonoidalCategory G}
      (f₁ : Hom X₁ Y₁) (f₂ : Hom X₂ Y₂) (g₁ : Hom Y₁ Z₁) (g₂ : Hom Y₂ Z₂) :
      HomEquiv ((f₁.tensor f₂).comp (g₁.tensor g₂)) ((f₁.comp g₁).tensor (f₂.comp g₂))
  | whiskerLeft_id (X Y) : HomEquiv ((Hom.id Y).whiskerLeft X) (Hom.id (X.tensor Y))
  | id_whiskerRight (X Y) : HomEquiv ((Hom.id X).whiskerRight Y) (Hom.id (X.tensor Y))
  | α_hom_inv {X Y Z} : HomEquiv ((Hom.α_hom X Y Z).comp (Hom.α_inv X Y Z)) (Hom.id _)
  | α_inv_hom {X Y Z} : HomEquiv ((Hom.α_inv X Y Z).comp (Hom.α_hom X Y Z)) (Hom.id _)
  | associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} (f₁ : Hom X₁ Y₁) (f₂ : Hom X₂ Y₂) (f₃ : Hom X₃ Y₃) :
      HomEquiv (((f₁.tensor f₂).tensor f₃).comp (Hom.α_hom Y₁ Y₂ Y₃))
        ((Hom.α_hom X₁ X₂ X₃).comp (f₁.tensor (f₂.tensor f₃)))
  | ρ_hom_inv {X} : HomEquiv ((Hom.ρ_hom X).comp (Hom.ρ_inv X)) (Hom.id _)
  | ρ_inv_hom {X} : HomEquiv ((Hom.ρ_inv X).comp (Hom.ρ_hom X)) (Hom.id _)
  | ρ_naturality {X Y} (f : Hom X Y) :
      HomEquiv ((f.whiskerRight unit).comp (Hom.ρ_hom Y)) ((Hom.ρ_hom X).comp f)
  | l_hom_inv {X} : HomEquiv ((Hom.l_hom X).comp (Hom.l_inv X)) (Hom.id _)
  | l_inv_hom {X} : HomEquiv ((Hom.l_inv X).comp (Hom.l_hom X)) (Hom.id _)
  | l_naturality {X Y} (f : Hom X Y) :
      HomEquiv ((f.whiskerLeft unit).comp (Hom.l_hom Y)) ((Hom.l_hom X).comp f)
  | pentagon {W X Y Z} :
      HomEquiv
        (((Hom.α_hom W X Y).whiskerRight Z).comp
          ((Hom.α_hom W (X.tensor Y) Z).comp ((Hom.α_hom X Y Z).whiskerLeft W)))
        ((Hom.α_hom (W.tensor X) Y Z).comp (Hom.α_hom W X (Y.tensor Z)))
  | triangle {X Y} :
      HomEquiv ((Hom.α_hom X unit Y).comp ((Hom.l_hom Y).whiskerLeft X))
        ((Hom.ρ_hom X).whiskerRight Y)
  | β_β {X Y} : HomEquiv ((Hom.β X Y).comp (Hom.β Y X)) (Hom.id _)
  | β_naturality_right (X) {Y Z} (f : Hom Y Z) :
      HomEquiv ((f.whiskerLeft X).comp (Hom.β X Z)) ((Hom.β X Y).comp (f.whiskerRight X))
  | β_naturality_left {X Y} (f : Hom X Y) (Z) :
      HomEquiv ((f.whiskerRight Z).comp (Hom.β Y Z)) ((Hom.β X Z).comp (f.whiskerLeft Z))
  | hexagon_forward {X Y Z} :
      HomEquiv ((Hom.α_hom X Y Z).comp ((Hom.β X (Y.tensor Z)).comp (Hom.α_hom Y Z X)))
        (((Hom.β X Y).whiskerRight Z).comp ((Hom.α_hom Y X Z).comp ((Hom.β X Z).whiskerLeft Y)))
  | hexagon_reverse {X Y Z} :
      HomEquiv ((Hom.α_inv X Y Z).comp ((Hom.β (X.tensor Y) Z).comp (Hom.α_inv Z X Y)))
        (((Hom.β Y Z).whiskerLeft X).comp ((Hom.α_inv X Z Y).comp ((Hom.β X Z).whiskerRight Y)))

/-- Two formal morphisms are identified when the laws of a symmetric monoidal category make
them equal. -/
instance setoidHom (X Y : FreeSymmetricMonoidalCategory G) : Setoid (Hom X Y) :=
  ⟨HomEquiv, ⟨HomEquiv.refl, HomEquiv.symm _ _, HomEquiv.trans⟩⟩

section

open FreeSymmetricMonoidalCategory.HomEquiv

instance category : Category.{u} (FreeSymmetricMonoidalCategory G) where
  Hom X Y := Quotient (FreeSymmetricMonoidalCategory.setoidHom X Y)
  id X := ⟦Hom.id X⟧
  comp := Quotient.map₂ Hom.comp (fun _ _ hf _ _ hg ↦ HomEquiv.comp hf hg)
  id_comp := by
    rintro X Y ⟨f⟩
    exact Quotient.sound (id_comp f)
  comp_id := by
    rintro X Y ⟨f⟩
    exact Quotient.sound (comp_id f)
  assoc := by
    rintro W X Y Z ⟨f⟩ ⟨g⟩ ⟨h⟩
    exact Quotient.sound (assoc f g h)

instance monoidalCategory : MonoidalCategory (FreeSymmetricMonoidalCategory G) where
  tensorObj X Y := FreeSymmetricMonoidalCategory.tensor X Y
  tensorHom := Quotient.map₂ Hom.tensor (fun _ _ hf _ _ hg ↦ HomEquiv.tensor hf hg)
  whiskerLeft X _ _ f := Quot.map (fun f ↦ Hom.whiskerLeft X f) (fun f f' ↦ .whiskerLeft X f f') f
  whiskerRight f Y := Quot.map (fun f ↦ Hom.whiskerRight f Y) (fun f f' ↦ .whiskerRight f f' Y) f
  tensorHom_def {W X Y Z} := by
    rintro ⟨f⟩ ⟨g⟩
    exact Quotient.sound (tensorHom_def _ _)
  id_tensorHom_id _ _ := Quot.sound id_tensorHom_id
  tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂} := by
    rintro ⟨f₁⟩ ⟨f₂⟩ ⟨g₁⟩ ⟨g₂⟩
    exact Quotient.sound (tensorHom_comp_tensorHom _ _ _ _)
  whiskerLeft_id X Y := Quot.sound (HomEquiv.whiskerLeft_id X Y)
  id_whiskerRight X Y := Quot.sound (HomEquiv.id_whiskerRight X Y)
  tensorUnit := FreeSymmetricMonoidalCategory.unit
  associator X Y Z :=
    ⟨⟦Hom.α_hom X Y Z⟧, ⟦Hom.α_inv X Y Z⟧, Quotient.sound α_hom_inv, Quotient.sound α_inv_hom⟩
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} := by
    rintro ⟨f₁⟩ ⟨f₂⟩ ⟨f₃⟩
    exact Quotient.sound (associator_naturality _ _ _)
  leftUnitor X := ⟨⟦Hom.l_hom X⟧, ⟦Hom.l_inv X⟧, Quotient.sound l_hom_inv, Quotient.sound l_inv_hom⟩
  leftUnitor_naturality {X Y} := by
    rintro ⟨f⟩
    exact Quotient.sound (l_naturality _)
  rightUnitor X :=
    ⟨⟦Hom.ρ_hom X⟧, ⟦Hom.ρ_inv X⟧, Quotient.sound ρ_hom_inv, Quotient.sound ρ_inv_hom⟩
  rightUnitor_naturality {X Y} := by
    rintro ⟨f⟩
    exact Quotient.sound (ρ_naturality _)
  pentagon _ _ _ _ := Quotient.sound pentagon
  triangle _ _ := Quotient.sound triangle

instance symmetricCategory : SymmetricCategory (FreeSymmetricMonoidalCategory G) where
  braiding X Y := ⟨⟦Hom.β X Y⟧, ⟦Hom.β Y X⟧, Quotient.sound β_β, Quotient.sound β_β⟩
  braiding_naturality_right X {Y Z} := by
    rintro ⟨f⟩
    exact Quotient.sound (β_naturality_right X f)
  braiding_naturality_left {X Y} := by
    rintro ⟨f⟩ Z
    exact Quotient.sound (β_naturality_left f Z)
  hexagon_forward _ _ _ := Quotient.sound hexagon_forward
  hexagon_reverse _ _ _ := Quotient.sound hexagon_reverse
  symmetry _ _ := Quotient.sound β_β

/-- The class of a formal morphism, as a morphism of the category. -/
abbrev homMk {X Y : FreeSymmetricMonoidalCategory G} (f : Hom X Y) : X ⟶ Y := ⟦f⟧

@[simp]
theorem tensor_eq_tensor {X Y : FreeSymmetricMonoidalCategory G} : X.tensor Y = X ⊗ Y :=
  rfl

@[simp]
theorem unit_eq_unit : FreeSymmetricMonoidalCategory.unit = 𝟙_ (FreeSymmetricMonoidalCategory G) :=
  rfl

/-- Induction on the morphisms of the free symmetric monoidal category: a property of morphisms
that holds for identities, associators, unitors and symmetries and is stable under composition
and whiskering holds for all morphisms. -/
theorem Hom.inductionOn {motive : {X Y : FreeSymmetricMonoidalCategory G} → (X ⟶ Y) → Prop}
    {X Y : FreeSymmetricMonoidalCategory G} (t : X ⟶ Y)
    (id : (X : FreeSymmetricMonoidalCategory G) → motive (𝟙 X))
    (α_hom : (X Y Z : FreeSymmetricMonoidalCategory G) → motive (α_ X Y Z).hom)
    (α_inv : (X Y Z : FreeSymmetricMonoidalCategory G) → motive (α_ X Y Z).inv)
    (l_hom : (X : FreeSymmetricMonoidalCategory G) → motive (λ_ X).hom)
    (l_inv : (X : FreeSymmetricMonoidalCategory G) → motive (λ_ X).inv)
    (ρ_hom : (X : FreeSymmetricMonoidalCategory G) → motive (ρ_ X).hom)
    (ρ_inv : (X : FreeSymmetricMonoidalCategory G) → motive (ρ_ X).inv)
    (β : (X Y : FreeSymmetricMonoidalCategory G) → motive (β_ X Y).hom)
    (comp : {X Y Z : FreeSymmetricMonoidalCategory G} → (f : X ⟶ Y) → (g : Y ⟶ Z) → motive f →
      motive g → motive (f ≫ g))
    (whiskerLeft : (X : FreeSymmetricMonoidalCategory G) →
      {Y Z : FreeSymmetricMonoidalCategory G} → (f : Y ⟶ Z) → motive f → motive (X ◁ f))
    (whiskerRight : {X Y : FreeSymmetricMonoidalCategory G} → (f : X ⟶ Y) →
      (Z : FreeSymmetricMonoidalCategory G) → motive f → motive (f ▷ Z)) :
    motive t := by
  induction t using Quotient.inductionOn with | _ f
  induction f with
  | id X => exact id X
  | α_hom X Y Z => exact α_hom X Y Z
  | α_inv X Y Z => exact α_inv X Y Z
  | l_hom X => exact l_hom X
  | l_inv X => exact l_inv X
  | ρ_hom X => exact ρ_hom X
  | ρ_inv X => exact ρ_inv X
  | β X Y => exact β X Y
  | comp f g hf hg => exact comp _ _ hf hg
  | whiskerLeft X f hf => exact whiskerLeft X _ hf
  | whiskerRight f X hf => exact whiskerRight _ X hf
  | @tensor W X Y Z f g hf hg =>
      have : homMk f ⊗ₘ homMk g = homMk f ▷ X ≫ Y ◁ homMk g :=
        Quotient.sound (HomEquiv.tensorHom_def f g)
      change motive (homMk f ⊗ₘ homMk g)
      rw [this]
      exact comp _ _ (whiskerRight _ _ hf) (whiskerLeft _ _ hg)

end

section Functor

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [SymmetricCategory D] (f : G → D)

/-- The value of `project f` on objects: a tensor word goes to the tensor product of the values
of `f` on its letters. -/
def projectObj : FreeSymmetricMonoidalCategory G → D
  | FreeSymmetricMonoidalCategory.of X => f X
  | FreeSymmetricMonoidalCategory.unit => 𝟙_ D
  | FreeSymmetricMonoidalCategory.tensor X Y => projectObj X ⊗ projectObj Y

/-- The value of `project f` on formal morphisms. -/
@[simp]
def projectMapAux :
    ∀ {X Y : FreeSymmetricMonoidalCategory G}, Hom X Y → (projectObj f X ⟶ projectObj f Y)
  | _, _, Hom.id _ => 𝟙 _
  | _, _, Hom.α_hom _ _ _ => (α_ _ _ _).hom
  | _, _, Hom.α_inv _ _ _ => (α_ _ _ _).inv
  | _, _, Hom.l_hom _ => (λ_ _).hom
  | _, _, Hom.l_inv _ => (λ_ _).inv
  | _, _, Hom.ρ_hom _ => (ρ_ _).hom
  | _, _, Hom.ρ_inv _ => (ρ_ _).inv
  | _, _, Hom.β _ _ => (β_ _ _).hom
  | _, _, Hom.comp f g => projectMapAux f ≫ projectMapAux g
  | _, _, Hom.whiskerLeft X p => projectObj f X ◁ projectMapAux p
  | _, _, Hom.whiskerRight p X => projectMapAux p ▷ projectObj f X
  | _, _, Hom.tensor f g => projectMapAux f ⊗ₘ projectMapAux g

set_option backward.isDefEq.respectTransparency false in
/-- The value of `project f` on formal morphisms respects the laws. -/
theorem projectMapAux_eq {X Y : FreeSymmetricMonoidalCategory G} {p q : Hom X Y}
    (h : HomEquiv p q) :
    projectMapAux f p = projectMapAux f q := by
  induction h with
  | refl => rfl
  | symm _ _ _ hfg' => exact hfg'.symm
  | trans _ _ hfg hgh => exact hfg.trans hgh
  | comp _ _ hf hg => dsimp only [projectMapAux]; rw [hf, hg]
  | whiskerLeft _ _ _ _ hf => dsimp only [projectMapAux, projectObj]; rw [hf]
  | whiskerRight _ _ _ _ hf => dsimp only [projectMapAux, projectObj]; rw [hf]
  | tensor _ _ hfg hfg' => dsimp only [projectMapAux]; rw [hfg, hfg']
  | tensorHom_def _ _ =>
      dsimp only [projectMapAux, projectObj]; rw [MonoidalCategory.tensorHom_def]
  | comp_id => dsimp only [projectMapAux]; rw [Category.comp_id]
  | id_comp => dsimp only [projectMapAux]; rw [Category.id_comp]
  | assoc => dsimp only [projectMapAux]; rw [Category.assoc]
  | id_tensorHom_id => dsimp only [projectMapAux]; rw [MonoidalCategory.id_tensorHom_id]; rfl
  | tensorHom_comp_tensorHom =>
      dsimp only [projectMapAux]; rw [MonoidalCategory.tensorHom_comp_tensorHom]
  | whiskerLeft_id =>
      dsimp only [projectMapAux, projectObj]
      rw [MonoidalCategory.whiskerLeft_id]
  | id_whiskerRight =>
      dsimp only [projectMapAux, projectObj]
      rw [MonoidalCategory.id_whiskerRight]
  | α_hom_inv => dsimp only [projectMapAux]; rw [Iso.hom_inv_id]
  | α_inv_hom => dsimp only [projectMapAux]; rw [Iso.inv_hom_id]
  | associator_naturality =>
      dsimp only [projectMapAux]; rw [MonoidalCategory.associator_naturality]
  | ρ_hom_inv => dsimp only [projectMapAux]; rw [Iso.hom_inv_id]
  | ρ_inv_hom => dsimp only [projectMapAux]; rw [Iso.inv_hom_id]
  | ρ_naturality =>
      dsimp only [projectMapAux, projectObj]
      rw [MonoidalCategory.rightUnitor_naturality]
  | l_hom_inv => dsimp only [projectMapAux]; rw [Iso.hom_inv_id]
  | l_inv_hom => dsimp only [projectMapAux]; rw [Iso.inv_hom_id]
  | l_naturality =>
      dsimp only [projectMapAux, projectObj]
      rw [MonoidalCategory.leftUnitor_naturality]
  | pentagon =>
      dsimp only [projectMapAux, projectObj]
      rw [MonoidalCategory.pentagon]
  | triangle =>
      dsimp only [projectMapAux, projectObj]
      rw [MonoidalCategory.triangle]
  | β_β =>
      dsimp only [projectMapAux, projectObj]
      rw [SymmetricCategory.symmetry]
  | β_naturality_right =>
      dsimp only [projectMapAux, projectObj]
      rw [BraidedCategory.braiding_naturality_right]
  | β_naturality_left =>
      dsimp only [projectMapAux, projectObj]
      rw [BraidedCategory.braiding_naturality_left]
  | hexagon_forward =>
      dsimp only [projectMapAux, projectObj]
      rw [BraidedCategory.hexagon_forward]
  | hexagon_reverse =>
      dsimp only [projectMapAux, projectObj]
      rw [BraidedCategory.hexagon_reverse]

/-- The functor `FreeSymmetricMonoidalCategory G ⥤ D` extending a function `f : G → D` into a
symmetric monoidal category: tensor words go to tensor products, and the formal structure
morphisms to those of `D`. -/
def project : FreeSymmetricMonoidalCategory G ⥤ D where
  obj := projectObj f
  map := Quotient.lift (projectMapAux f) fun _ _ h => projectMapAux_eq f h
  map_id _ := rfl
  map_comp := by rintro _ _ _ ⟨_⟩ ⟨_⟩; rfl

@[simp]
theorem project_obj_of (x : G) : (project f).obj (of x) = f x := rfl

@[simp]
theorem project_obj_unit : (project f).obj (𝟙_ (FreeSymmetricMonoidalCategory G)) = 𝟙_ D := rfl

@[simp]
theorem project_obj_tensor (X Y : FreeSymmetricMonoidalCategory G) :
    (project f).obj (X ⊗ Y) = (project f).obj X ⊗ (project f).obj Y := rfl

@[simp]
theorem project_map_whiskerLeft (X : FreeSymmetricMonoidalCategory G)
    {Y Z : FreeSymmetricMonoidalCategory G} (g : Y ⟶ Z) :
    (project f).map (X ◁ g) = (project f).obj X ◁ (project f).map g := by
  induction g using Quotient.inductionOn
  rfl

@[simp]
theorem project_map_whiskerRight {X Y : FreeSymmetricMonoidalCategory G} (g : X ⟶ Y)
    (Z : FreeSymmetricMonoidalCategory G) :
    (project f).map (g ▷ Z) = (project f).map g ▷ (project f).obj Z := by
  induction g using Quotient.inductionOn
  rfl

@[simp]
theorem project_map_associator_hom (X Y Z : FreeSymmetricMonoidalCategory G) :
    (project f).map (α_ X Y Z).hom =
      (α_ ((project f).obj X) ((project f).obj Y) ((project f).obj Z)).hom := rfl

@[simp]
theorem project_map_leftUnitor_hom (X : FreeSymmetricMonoidalCategory G) :
    (project f).map (λ_ X).hom = (λ_ ((project f).obj X)).hom := rfl

@[simp]
theorem project_map_rightUnitor_hom (X : FreeSymmetricMonoidalCategory G) :
    (project f).map (ρ_ X).hom = (ρ_ ((project f).obj X)).hom := rfl

@[simp]
theorem project_map_braiding_hom (X Y : FreeSymmetricMonoidalCategory G) :
    (project f).map (β_ X Y).hom = (β_ ((project f).obj X) ((project f).obj Y)).hom := rfl

/-- `project f` is strict monoidal: its structure isomorphisms are identities. -/
instance : (project f).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _
      μIso_hom_natural_left := fun g Z => by
        rw [project_map_whiskerRight]
        simp
      μIso_hom_natural_right := fun Z g => by
        rw [project_map_whiskerLeft]
        simp
      associativity := fun X Y Z => by
        rw [project_map_associator_hom]
        simp
      left_unitality := fun X => by
        rw [project_map_leftUnitor_hom]
        simp
      right_unitality := fun X => by
        rw [project_map_rightUnitor_hom]
        simp }

@[simp]
theorem project_ε : Functor.LaxMonoidal.ε (project f) = 𝟙 _ := rfl

@[simp]
theorem project_μ (X Y : FreeSymmetricMonoidalCategory G) :
    Functor.LaxMonoidal.μ (project f) X Y = 𝟙 _ := rfl

/-- `project f` is symmetric monoidal. -/
instance : (project f).Braided where
  braided X Y := by
    rw [project_map_braiding_hom, project_μ, project_μ]
    simp

end Functor

end FreeSymmetricMonoidalCategory

end CategoryTheory
