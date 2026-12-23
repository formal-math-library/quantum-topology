import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Free.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

universe v u

namespace CategoryTheory

open MonoidalCategory

/-- A *dual pair* `(X, Y, e, c)` in a monoidal category: `e : X ⊗ Y ⟶ 𝟙_`, `c : 𝟙_ ⟶ Y ⊗ X`
satisfying the triangle equations, i.e. Mathlib's `ExactPairing Y X`. The objects of `DualPair(M)`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition 1.3.
Catalogue: qt-def-morphism-of-dual-pairs-and-the-category-dualpair-m. -/
structure DualPair (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  /-- The left dualizable object `X`. -/ left : C
  /-- Its left dual `Y`. -/ right : C
  /-- `c = η_ Y X : 𝟙_ ⟶ Y ⊗ X`, `e = ε_ Y X : X ⊗ Y ⟶ 𝟙_` and the triangle equations. -/
  exact : ExactPairing right left

namespace DualPair

attribute [instance] DualPair.exact

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A *morphism of dual pairs* `(X₁, Y₁, e₁, c₁) ⟶ (X₂, Y₂, e₂, c₂)`: arrows `x : X₁ ⟶ X₂`,
`y : Y₁ ⟶ Y₂` with `e₂ ∘ (x ⊗ y) = e₁` and `c₂ = (y ⊗ x) ∘ c₁`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition 1.3.
Catalogue: qt-def-morphism-of-dual-pairs-and-the-category-dualpair-m. -/
@[ext]
structure Hom (P Q : DualPair C) where
  /-- `x : X₁ ⟶ X₂`. -/ left : P.left ⟶ Q.left
  /-- `y : Y₁ ⟶ Y₂`. -/ right : P.right ⟶ Q.right
  ev : (left ⊗ₘ right) ≫ ε_ Q.right Q.left = ε_ P.right P.left
  coev : η_ P.right P.left ≫ (right ⊗ₘ left) = η_ Q.right Q.left

/-- The category `DualPair(M)` of dual pairs, composition componentwise.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition 1.3.
Catalogue: qt-def-morphism-of-dual-pairs-and-the-category-dualpair-m. -/
instance : Category (DualPair C) where
  Hom := Hom
  id P := ⟨𝟙 _, 𝟙 _, by simp only [tensorHom_id, id_whiskerRight, Category.id_comp],
    by simp only [tensorHom_id, id_whiskerRight, Category.comp_id]⟩
  comp f g := ⟨f.left ≫ g.left, f.right ≫ g.right,
    by rw [← tensorHom_comp_tensorHom, Category.assoc, g.ev, f.ev],
    by rw [← tensorHom_comp_tensorHom, ← Category.assoc, f.coev, g.coev]⟩

end DualPair

/-- The letters `X`, `Y` of the binary words that are the objects of `Fd`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, pp. 9–10 (before Prop. 1.4).
Catalogue: qt-con-explicit-construction-of-the-free-monoidal-category-fd-on-a. -/
inductive FreeDualPair.Letter | x | y

/-- What is freely generated on the dual pair: a monoidal (`Fd`), braided (`Fbd`) or symmetric
(`Fsd`) monoidal category.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Remark 1.5.
Catalogue: qt-con-free-braided-and-free-symmetric-monoidal-categories-on-a-dua. -/
inductive FreeDualPair.Flavour | monoidal | braided | symmetric
  deriving DecidableEq

/-- The objects of the free `φ`-monoidal category on a dual pair: binary words in `X`, `Y`
(`I`, `X`, `Y`, `w₁ ⊗ w₂`), i.e. Mathlib's `FreeMonoidalCategory` on the two letters.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, pp. 9–10 (before Prop. 1.4).
Catalogue: qt-con-explicit-construction-of-the-free-monoidal-category-fd-on-a. -/
def FreeDualPair (_ : FreeDualPair.Flavour) : Type := FreeMonoidalCategory FreeDualPair.Letter

namespace FreeDualPair

local notation "W" => FreeMonoidalCategory Letter

open FreeMonoidalCategory (of tensor)

/-- Expressions in the generating morphisms `e : X ⊗ Y ⟶ I`, `c : I ⟶ Y ⊗ X`, the associators and
unitors and their inverses, and (`φ ≠ monoidal`) the braidings and their inverses, freely closed
under composition, whiskering and tensor product.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, pp. 9–10 (before Prop. 1.4).
Catalogue: qt-con-explicit-construction-of-the-free-monoidal-category-fd-on-a. -/
inductive Expr (φ : Flavour) : W → W → Type
  | id (A : W) : Expr φ A A
  | α_hom (A B D : W) : Expr φ ((A.tensor B).tensor D) (A.tensor (B.tensor D))
  | α_inv (A B D : W) : Expr φ (A.tensor (B.tensor D)) ((A.tensor B).tensor D)
  | l_hom (A : W) : Expr φ (FreeMonoidalCategory.unit.tensor A) A
  | l_inv (A : W) : Expr φ A (FreeMonoidalCategory.unit.tensor A)
  | ρ_hom (A : W) : Expr φ (A.tensor .unit) A
  | ρ_inv (A : W) : Expr φ A (A.tensor .unit)
  | ev : Expr φ ((of .x).tensor (of .y)) .unit
  | coev : Expr φ .unit ((of .y).tensor (of .x))
  | β_hom (h : φ ≠ .monoidal) (A B : W) : Expr φ (A.tensor B) (B.tensor A)
  | β_inv (h : φ ≠ .monoidal) (A B : W) : Expr φ (B.tensor A) (A.tensor B)
  | comp {A B D : W} (f : Expr φ A B) (g : Expr φ B D) : Expr φ A D
  | whiskerLeft (A : W) {B D : W} (f : Expr φ B D) : Expr φ (A.tensor B) (A.tensor D)
  | whiskerRight {A B : W} (f : Expr φ A B) (D : W) : Expr φ (A.tensor D) (B.tensor D)
  | tensor {A B A' B' : W} (f : Expr φ A B) (g : Expr φ A' B') : Expr φ (A.tensor A') (B.tensor B')

local infixr:80 " ≫ₑ " => Expr.comp
local notation "𝟙ₑ" => Expr.id

open Expr in
/-- The smallest congruence making the constraints natural and invertible, the monoidal axioms
hold, `e`, `c` satisfy the triangle equations of Def. 1.1, and (`φ ≠ monoidal`) the braiding is
natural, invertible and hexagonal, and (`φ = symmetric`) `β_{B,A} ∘ β_{A,B} = 1`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, pp. 9–10 (before Prop. 1.4).
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Remark 1.5.
Catalogue: qt-con-explicit-construction-of-the-free-monoidal-category-fd-on-a. -/
inductive Rel {φ : Flavour} : {A B : W} → Expr φ A B → Expr φ A B → Prop
  | refl {A B} (f : Expr φ A B) : Rel f f
  | symm {A B} {f g : Expr φ A B} : Rel f g → Rel g f
  | trans {A B} {f g h : Expr φ A B} : Rel f g → Rel g h → Rel f h
  | comp {A B D} {f f' : Expr φ A B} {g g' : Expr φ B D} : Rel f f' → Rel g g' →
      Rel (f ≫ₑ g) (f' ≫ₑ g')
  | whiskerLeft (A) {B D} {f f' : Expr φ B D} : Rel f f' → Rel (f.whiskerLeft A) (f'.whiskerLeft A)
  | whiskerRight {B D} {f f' : Expr φ B D} (A) : Rel f f' →
      Rel (f.whiskerRight A) (f'.whiskerRight A)
  | tensor {A B A' B'} {f f' : Expr φ A B} {g g' : Expr φ A' B'} : Rel f f' → Rel g g' →
      Rel (f.tensor g) (f'.tensor g')
  | tensorHom_def {A B A' B'} (f : Expr φ A B) (g : Expr φ A' B') :
      Rel (f.tensor g) (f.whiskerRight A' ≫ₑ g.whiskerLeft B)
  | comp_id {A B} (f : Expr φ A B) : Rel (f ≫ₑ 𝟙ₑ B) f
  | id_comp {A B} (f : Expr φ A B) : Rel (𝟙ₑ A ≫ₑ f) f
  | assoc {A B D E} (f : Expr φ A B) (g : Expr φ B D) (h : Expr φ D E) :
      Rel ((f ≫ₑ g) ≫ₑ h) (f ≫ₑ g ≫ₑ h)
  | id_tensorHom_id (A B) : Rel ((𝟙ₑ A).tensor (𝟙ₑ B)) (𝟙ₑ _)
  | tensorHom_comp_tensorHom {A₁ B₁ D₁ A₂ B₂ D₂} (f₁ : Expr φ A₁ B₁) (f₂ : Expr φ A₂ B₂)
      (g₁ : Expr φ B₁ D₁) (g₂ : Expr φ B₂ D₂) :
      Rel (f₁.tensor f₂ ≫ₑ g₁.tensor g₂) ((f₁ ≫ₑ g₁).tensor (f₂ ≫ₑ g₂))
  | whiskerLeft_id (A B) : Rel ((𝟙ₑ B).whiskerLeft A) (𝟙ₑ _)
  | id_whiskerRight (A B) : Rel ((𝟙ₑ A).whiskerRight B) (𝟙ₑ _)
  | α_hom_inv (A B D) : Rel (α_hom A B D ≫ₑ α_inv A B D) (𝟙ₑ _)
  | α_inv_hom (A B D) : Rel (α_inv A B D ≫ₑ α_hom A B D) (𝟙ₑ _)
  | α_naturality {A₁ A₂ A₃ B₁ B₂ B₃} (f₁ : Expr φ A₁ B₁) (f₂ : Expr φ A₂ B₂) (f₃ : Expr φ A₃ B₃) :
      Rel ((f₁.tensor f₂).tensor f₃ ≫ₑ α_hom B₁ B₂ B₃) (α_hom A₁ A₂ A₃ ≫ₑ f₁.tensor (f₂.tensor f₃))
  | ρ_hom_inv (A) : Rel (ρ_hom A ≫ₑ ρ_inv A) (𝟙ₑ _)
  | ρ_inv_hom (A) : Rel (ρ_inv A ≫ₑ ρ_hom A) (𝟙ₑ _)
  | ρ_naturality {A B} (f : Expr φ A B) : Rel (f.whiskerRight .unit ≫ₑ ρ_hom B) (ρ_hom A ≫ₑ f)
  | l_hom_inv (A) : Rel (l_hom A ≫ₑ l_inv A) (𝟙ₑ _)
  | l_inv_hom (A) : Rel (l_inv A ≫ₑ l_hom A) (𝟙ₑ _)
  | l_naturality {A B} (f : Expr φ A B) : Rel (f.whiskerLeft .unit ≫ₑ l_hom B) (l_hom A ≫ₑ f)
  | pentagon (A B D E) : Rel ((α_hom A B D).whiskerRight E ≫ₑ α_hom A (B.tensor D) E ≫ₑ
      (α_hom B D E).whiskerLeft A) (α_hom (A.tensor B) D E ≫ₑ α_hom A B (D.tensor E))
  | triangle (A B) : Rel (α_hom A .unit B ≫ₑ (l_hom B).whiskerLeft A) ((ρ_hom A).whiskerRight B)
  | zigzag_left : Rel (coev.whiskerLeft (of .x) ≫ₑ α_inv _ _ _ ≫ₑ ev.whiskerRight (of .x))
      (ρ_hom _ ≫ₑ l_inv _)
  | zigzag_right : Rel (coev.whiskerRight (of .y) ≫ₑ α_hom _ _ _ ≫ₑ ev.whiskerLeft (of .y))
      (l_hom _ ≫ₑ ρ_inv _)
  | β_hom_inv (h A B) : Rel (β_hom h A B ≫ₑ β_inv h A B) (𝟙ₑ _)
  | β_inv_hom (h A B) : Rel (β_inv h A B ≫ₑ β_hom h A B) (𝟙ₑ _)
  | β_naturality_right (h A) {B D} (f : Expr φ B D) :
      Rel (f.whiskerLeft A ≫ₑ β_hom h A D) (β_hom h A B ≫ₑ f.whiskerRight A)
  | β_naturality_left (h) {A B} (f : Expr φ A B) (D) :
      Rel (f.whiskerRight D ≫ₑ β_hom h B D) (β_hom h A D ≫ₑ f.whiskerLeft D)
  | hexagon_forward (h A B D) : Rel (α_hom A B D ≫ₑ β_hom h A (B.tensor D) ≫ₑ α_hom B D A)
      ((β_hom h A B).whiskerRight D ≫ₑ α_hom B A D ≫ₑ (β_hom h A D).whiskerLeft B)
  | hexagon_reverse (h A B D) : Rel (α_inv A B D ≫ₑ β_hom h (A.tensor B) D ≫ₑ α_inv D A B)
      ((β_hom h B D).whiskerLeft A ≫ₑ α_inv A D B ≫ₑ (β_hom h A D).whiskerRight B)
  | symmetry (h) (hs : φ = .symmetric) (A B) : Rel (β_hom h A B ≫ₑ β_hom h B A) (𝟙ₑ _)

/-- Expressions up to `Rel`: the morphisms of `FreeDualPair φ`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, pp. 9–10 (before Prop. 1.4).
Catalogue: qt-con-explicit-construction-of-the-free-monoidal-category-fd-on-a. -/
instance setoidExpr (φ : Flavour) (A B : W) : Setoid (Expr φ A B) := ⟨Rel, ⟨.refl, .symm, .trans⟩⟩

variable {φ : Flavour}

/-- `Fd` (and `Fbd`, `Fsd`) is a category: words and classes of expressions.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, pp. 9–10 (before Prop. 1.4).
Catalogue: qt-con-explicit-construction-of-the-free-monoidal-category-fd-on-a. -/
instance : Category.{0} (FreeDualPair φ) where
  Hom A B := Quotient (setoidExpr φ A B)
  id A := ⟦.id A⟧
  comp := Quotient.map₂ Expr.comp fun _ _ hf _ _ hg ↦ Rel.comp hf hg
  id_comp := by rintro A B ⟨f⟩; exact Quotient.sound (.id_comp f)
  comp_id := by rintro A B ⟨f⟩; exact Quotient.sound (.comp_id f)
  assoc := by rintro A B D E ⟨f⟩ ⟨g⟩ ⟨h⟩; exact Quotient.sound (.assoc f g h)

/-- The monoidal structure of `Fd` (`Fbd`, `Fsd`): tensor of words, generating constraints.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, pp. 9–10 (before Prop. 1.4).
Catalogue: qt-con-explicit-construction-of-the-free-monoidal-category-fd-on-a. -/
instance : MonoidalCategory (FreeDualPair φ) where
  tensorObj A B := tensor A B
  tensorHom := Quotient.map₂ Expr.tensor fun _ _ hf _ _ hg ↦ Rel.tensor hf hg
  whiskerLeft A _ _ f := Quot.map (Expr.whiskerLeft A) (fun _ _ ↦ Rel.whiskerLeft A) f
  whiskerRight f B := Quot.map (Expr.whiskerRight · B) (fun _ _ ↦ Rel.whiskerRight B) f
  tensorHom_def := by rintro _ _ _ _ ⟨f⟩ ⟨g⟩; exact Quotient.sound (.tensorHom_def f g)
  id_tensorHom_id A B := Quot.sound (.id_tensorHom_id A B)
  tensorHom_comp_tensorHom := by
    rintro _ _ _ _ _ _ ⟨f₁⟩ ⟨f₂⟩ ⟨g₁⟩ ⟨g₂⟩; exact Quotient.sound (.tensorHom_comp_tensorHom _ _ _ _)
  whiskerLeft_id A B := Quot.sound (.whiskerLeft_id A B)
  id_whiskerRight A B := Quot.sound (.id_whiskerRight A B)
  tensorUnit := FreeMonoidalCategory.unit
  associator A B D := ⟨⟦.α_hom A B D⟧, ⟦.α_inv A B D⟧, Quot.sound (.α_hom_inv ..),
    Quot.sound (.α_inv_hom ..)⟩
  associator_naturality := by
    rintro _ _ _ _ _ _ ⟨f₁⟩ ⟨f₂⟩ ⟨f₃⟩; exact Quotient.sound (.α_naturality _ _ _)
  leftUnitor A := ⟨⟦.l_hom A⟧, ⟦.l_inv A⟧, Quot.sound (.l_hom_inv A), Quot.sound (.l_inv_hom A)⟩
  leftUnitor_naturality := by rintro _ _ ⟨f⟩; exact Quotient.sound (.l_naturality f)
  rightUnitor A := ⟨⟦.ρ_hom A⟧, ⟦.ρ_inv A⟧, Quot.sound (.ρ_hom_inv A), Quot.sound (.ρ_inv_hom A)⟩
  rightUnitor_naturality := by rintro _ _ ⟨f⟩; exact Quotient.sound (.ρ_naturality f)
  pentagon A B D E := Quot.sound (.pentagon A B D E)
  triangle A B := Quot.sound (.triangle A B)

/-- The generating dual pair `(X, Y, e, c)` of `FreeDualPair φ`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, pp. 9–10 (before Prop. 1.4).
Catalogue: qt-con-explicit-construction-of-the-free-monoidal-category-fd-on-a. -/
def dualPair (φ : Flavour) : DualPair (FreeDualPair φ) where
  left := of .x
  right := of .y
  exact := ⟨⟦.coev⟧, ⟦.ev⟧, Quot.sound .zigzag_left, Quot.sound .zigzag_right⟩

/-- The braiding `β_{A,B}` of `Fbd` and `Fsd` (`φ ≠ monoidal`).
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Remark 1.5.
Catalogue: qt-con-free-braided-and-free-symmetric-monoidal-categories-on-a-dua. -/
@[instance_reducible]
def braidedCategory (h : φ ≠ .monoidal) : BraidedCategory (FreeDualPair φ) where
  braiding A B := ⟨⟦.β_hom h A B⟧, ⟦.β_inv h A B⟧, Quot.sound (.β_hom_inv ..),
    Quot.sound (.β_inv_hom ..)⟩
  braiding_naturality_right := by rintro A _ _ ⟨f⟩; exact Quotient.sound (.β_naturality_right h A f)
  braiding_naturality_left := by rintro _ _ ⟨f⟩ D; exact Quotient.sound (.β_naturality_left h f D)
  hexagon_forward A B D := Quot.sound (.hexagon_forward h A B D)
  hexagon_reverse A B D := Quot.sound (.hexagon_reverse h A B D)

/-- `Fbd` is braided.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Remark 1.5.
Catalogue: qt-con-free-braided-and-free-symmetric-monoidal-categories-on-a-dua. -/
instance : BraidedCategory (FreeDualPair .braided) := braidedCategory (by decide)

/-- `Fsd` is symmetric.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Remark 1.5.
Catalogue: qt-con-free-braided-and-free-symmetric-monoidal-categories-on-a-dua. -/
instance : SymmetricCategory (FreeDualPair .symmetric) where
  toBraidedCategory := braidedCategory (by decide)
  symmetry A B := Quot.sound (.symmetry (by decide) (by decide) A B)

section Induced

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The object part of the homomorphism that a dual pair `P` of `C` induces from the free
category: a binary word in `X`, `Y` is sent to the same word in `P.left`, `P.right`
(`X ↦ P.left`, `Y ↦ P.right`, `I ↦ 𝟙_ C`, `w₁ ⊗ w₂ ↦ ⟦w₁⟧ ⊗ ⟦w₂⟧`). It commutes with `⊗` and the
unit by definition, as the object map of a strict homomorphism does. This follows the
construction on p. 9 of the source.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Proposition 1.4 and the
construction after it, p. 9.
Catalogue: qt-con-explicit-construction-of-the-free-monoidal-category-fd-on-a. -/
def interpWord (P : DualPair C) : W → C
  | .of .x => P.left
  | .of .y => P.right
  | .unit => 𝟙_ C
  | .tensor A B => interpWord P A ⊗ interpWord P B

/-- The interpretation of an expression in a monoidal category `C` with a dual pair `P`: the
generators `e`, `c` go to the evaluation and coevaluation of `P`, each constraint to the
constraint of `C` at the interpreted words, composition, whiskering and tensor product to those
of `C`, and (`φ ≠ monoidal`) the braidings to the braidings `br` of `C`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Proposition 1.4 and the
construction after it, pp. 9–10; Remark 1.5, p. 10.
Catalogue: qt-con-explicit-construction-of-the-free-monoidal-category-fd-on-a. -/
def interpExpr (P : DualPair C) (br : φ ≠ .monoidal → BraidedCategory C) :
    {A B : W} → Expr φ A B → (interpWord P A ⟶ interpWord P B)
  | _, _, .id _ => 𝟙 _
  | _, _, .α_hom _ _ _ => (α_ _ _ _).hom
  | _, _, .α_inv _ _ _ => (α_ _ _ _).inv
  | _, _, .l_hom _ => (λ_ _).hom
  | _, _, .l_inv _ => (λ_ _).inv
  | _, _, .ρ_hom _ => (ρ_ _).hom
  | _, _, .ρ_inv _ => (ρ_ _).inv
  | _, _, .ev => ε_ P.right P.left
  | _, _, .coev => η_ P.right P.left
  | _, _, .β_hom h A B => ((br h).braiding (interpWord P A) (interpWord P B)).hom
  | _, _, .β_inv h A B => ((br h).braiding (interpWord P A) (interpWord P B)).inv
  | _, _, .comp f g => interpExpr P br f ≫ interpExpr P br g
  | _, _, .whiskerLeft A f => interpWord P A ◁ interpExpr P br f
  | _, _, .whiskerRight f D => interpExpr P br f ▷ interpWord P D
  | _, _, .tensor f g => interpExpr P br f ⊗ₘ interpExpr P br g

/-- The interpretation is well defined on the morphisms of `FreeDualPair φ`: related expressions
have equal interpretations (in a symmetric `C` when `φ = symmetric`). Each generating relation
of `Rel` is an axiom of a monoidal (braided, symmetric) category or a triangle equation of the
dual pair `P`. -/
theorem interpExpr_eq_of_rel (P : DualPair C) (br : φ ≠ .monoidal → BraidedCategory C)
    (sy : ∀ h : φ ≠ .monoidal, φ = .symmetric → ∀ X Y : C,
      ((br h).braiding X Y).hom ≫ ((br h).braiding Y X).hom = 𝟙 (X ⊗ Y))
    {A B : W} {f g : Expr φ A B} (h : Rel f g) :
    interpExpr P br f = interpExpr P br g := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp _ _ ih₁ ih₂ => exact congrArg₂ (· ≫ ·) ih₁ ih₂
  | whiskerLeft A _ ih => exact congrArg (interpWord P A ◁ ·) ih
  | whiskerRight A _ ih => exact congrArg (· ▷ interpWord P A) ih
  | tensor _ _ ih₁ ih₂ => exact congrArg₂ (· ⊗ₘ ·) ih₁ ih₂
  | tensorHom_def f g => exact tensorHom_def _ _
  | comp_id f => exact Category.comp_id _
  | id_comp f => exact Category.id_comp _
  | assoc f g h => exact Category.assoc _ _ _
  | id_tensorHom_id A B => exact id_tensorHom_id _ _
  | tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ => exact tensorHom_comp_tensorHom _ _ _ _
  | whiskerLeft_id A B => exact MonoidalCategory.whiskerLeft_id _ _
  | id_whiskerRight A B => exact id_whiskerRight _ _
  | α_hom_inv A B D => exact Iso.hom_inv_id _
  | α_inv_hom A B D => exact Iso.inv_hom_id _
  | α_naturality f₁ f₂ f₃ => exact associator_naturality _ _ _
  | ρ_hom_inv A => exact Iso.hom_inv_id _
  | ρ_inv_hom A => exact Iso.inv_hom_id _
  | ρ_naturality f => exact rightUnitor_naturality _
  | l_hom_inv A => exact Iso.hom_inv_id _
  | l_inv_hom A => exact Iso.inv_hom_id _
  | l_naturality f => exact leftUnitor_naturality _
  | pentagon A B D E => exact MonoidalCategory.pentagon _ _ _ _
  | triangle A B => exact MonoidalCategory.triangle _ _
  | zigzag_left => exact ExactPairing.coevaluation_evaluation P.right P.left
  | zigzag_right => exact ExactPairing.evaluation_coevaluation P.right P.left
  | β_hom_inv h A B => exact Iso.hom_inv_id _
  | β_inv_hom h A B => exact Iso.inv_hom_id _
  | β_naturality_right h A f => exact (br h).braiding_naturality_right _ _
  | β_naturality_left h f D => exact (br h).braiding_naturality_left _ _
  | hexagon_forward h A B D => exact (br h).hexagon_forward _ _ _
  | hexagon_reverse h A B D => exact (br h).hexagon_reverse _ _ _
  | symmetry h hs A B => exact sy h hs _ _

/-- The functor `FreeDualPair φ ⥤ C` given by the interpretation of words and of expressions in
a monoidal category `C` with a dual pair `P`, with braidings `br` when `φ ≠ monoidal`,
symmetric (`sy`) when `φ = symmetric`. The three printed cases are `DualPair.inducedFunctor`
(`Fd`), `DualPair.inducedBraidedFunctor` (`Fbd`) and `DualPair.inducedSymmetricFunctor` (`Fsd`).
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Proposition 1.4, p. 9;
Remark 1.5, p. 10.
Catalogue: qt-con-explicit-construction-of-the-free-monoidal-category-fd-on-a. -/
def interpFunctor (P : DualPair C) (br : φ ≠ .monoidal → BraidedCategory C)
    (sy : ∀ h : φ ≠ .monoidal, φ = .symmetric → ∀ X Y : C,
      ((br h).braiding X Y).hom ≫ ((br h).braiding Y X).hom = 𝟙 (X ⊗ Y)) :
    FreeDualPair φ ⥤ C where
  obj := interpWord P
  map {A B} f := Quotient.lift (interpExpr P br (A := A) (B := B))
    (fun _ _ h ↦ interpExpr_eq_of_rel P br sy h) f
  map_id _ := rfl
  map_comp := by rintro _ _ _ ⟨f⟩ ⟨g⟩; rfl

end Induced

end FreeDualPair

namespace DualPair

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The homomorphism `Fd → C` induced by a dual pair `P` of a monoidal category `C`: the image
of `P` under the bijection of Proposition 1.4, read from dual pairs to homomorphisms. On objects
it sends a binary word in `X`, `Y` to the same word in `P.left`, `P.right`; on morphisms it sends
`e`, `c` to the evaluation and coevaluation of `P` and each constraint of `Fd` to the constraint
of `C`.
* Strictness is carried by the construction and by no type: the object map commutes with `⊗`
  and the unit by definition and every constraint goes to the constraint, so the structure maps
  of a monoidal functor would be identities; that monoidal structure is not declared here
  (Mathlib has no class of strict monoidal functors).
* Not in this module: that this is the only such homomorphism taking the generating pair
  `FreeDualPair.dualPair` to `P`, the bijection itself and its naturality.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Proposition 1.4, p. 9.
Catalogue: qt-con-explicit-construction-of-the-free-monoidal-category-fd-on-a. -/
def inducedFunctor (P : DualPair C) : FreeDualPair .monoidal ⥤ C :=
  FreeDualPair.interpFunctor P (fun h ↦ absurd rfl h) (fun h ↦ absurd rfl h)

/-- The homomorphism `Fbd → C` induced by a dual pair `P` of a braided monoidal category `C`:
as `DualPair.inducedFunctor`, with each braiding of `Fbd` sent to the braiding of `C`.
Remark 1.5 (p. 10) states the universal property of `Fbd` and does not construct the
homomorphism; the construction is the one of Proposition 1.4 with the braidings added. The
uniqueness half is not in this module.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Remark 1.5, p. 10.
Catalogue: qt-con-free-braided-and-free-symmetric-monoidal-categories-on-a-dua. -/
def inducedBraidedFunctor [BraidedCategory C] (P : DualPair C) : FreeDualPair .braided ⥤ C :=
  FreeDualPair.interpFunctor P (fun _ ↦ inferInstance) (fun _ hs ↦ absurd hs (by decide))

/-- The homomorphism `Fsd → C` induced by a dual pair `P` of a symmetric monoidal category `C`:
as `DualPair.inducedFunctor`, with each braiding of `Fsd` sent to the braiding of `C`. This is
the functor used in Theorem 1.9 (p. 12), for any `C` and `P`.
Remark 1.5 (p. 10) gives the universal property of `Fsd`; only the existence of the induced
functor is provided here, and the uniqueness half is not in this module.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Remark 1.5, p. 10;
Theorem 1.9, p. 12.
Catalogue: qt-con-free-braided-and-free-symmetric-monoidal-categories-on-a-dua. -/
def inducedSymmetricFunctor [SymmetricCategory C] (P : DualPair C) :
    FreeDualPair .symmetric ⥤ C :=
  FreeDualPair.interpFunctor P (fun _ ↦ inferInstance)
    (fun _ _ X Y ↦ SymmetricCategory.symmetry X Y)

end DualPair

end CategoryTheory
