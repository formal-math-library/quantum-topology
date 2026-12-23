/-
The action of the points of an algebra on its modules.
-/
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Points of an algebra acting on modules

A morphism `a : 𝟙 ⟶ A` from the unit object of a monoidal category to an object `A`, a point
of `A`, gives for every morphism `l : A ⊗ M ⟶ M` an endomorphism of `M`, the action of the
point, and likewise for `r : M ⊗ A ⟶ M`.

* `Bimod.leftPoint l a`, `Bimod.rightPoint r a`: these endomorphisms.
* `Bimod.leftPoint_comp_leftPoint`, `Bimod.leftPoint_one`: for an associative unital action
  they compose as the points multiply.
* `Bimod.leftPoint_comp_rightPoint`: the two actions of a bimodule commute.
* `Bimod.leftPoint_comp_hom`, `Bimod.comp_hom_of_leftPoint`: a morphism respects the action of
  the points when it respects the action, and conversely when the points span the algebra.
* `Bimod.rightPoint_whiskerRight_comp`, `Bimod.comp_leftPoint_of_whiskerLeft`,
  `Bimod.comp_rightPoint_of_whiskerRight`: the actions of points on a quotient of `M ⊗ N`
  through which the middle actions agree.
* `Bimod.map_leftPoint_comp`, `Bimod.map_rightPoint_comp`: the image of the action of a point
  under a monoidal functor.
* `Bimod.leftPoint_comp_leftPoint_of_idempotents`, `Bimod.sum_leftPoint`: the actions of
  orthogonal idempotent points that add up to the unit are orthogonal idempotents that add up
  to the identity.
* `Bimod.diagonal_comp_mul`, `Bimod.whiskerLeft_diagonal_comp`,
  `Bimod.diagonal_whiskerRight_comp`: in an algebra spanned by orthogonal idempotent points,
  the morphism that sends each of these points to its square is a section of the
  multiplication that commutes with multiplication on both sides.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Point

variable {A M N : C}

/-- The endomorphism of `M` by which a point `a : 𝟙 ⟶ A` acts through `l : A ⊗ M ⟶ M`. -/
def leftPoint (l : A ⊗ M ⟶ M) (a : 𝟙_ C ⟶ A) : M ⟶ M :=
  (λ_ M).inv ≫ a ▷ M ≫ l

/-- The endomorphism of `M` by which a point `a : 𝟙 ⟶ A` acts through `r : M ⊗ A ⟶ M`. -/
def rightPoint (r : M ⊗ A ⟶ M) (a : 𝟙_ C ⟶ A) : M ⟶ M :=
  (ρ_ M).inv ≫ M ◁ a ≫ r

/-- The left action restricted to a point, in terms of the endomorphism by which the point
acts. -/
theorem whiskerRight_comp_eq_leftPoint (l : A ⊗ M ⟶ M) (a : 𝟙_ C ⟶ A) :
    a ▷ M ≫ l = (λ_ M).hom ≫ leftPoint l a := by
  rw [leftPoint, Iso.hom_inv_id_assoc]

/-- The right action restricted to a point, in terms of the endomorphism by which the point
acts. -/
theorem whiskerLeft_comp_eq_rightPoint (r : M ⊗ A ⟶ M) (a : 𝟙_ C ⟶ A) :
    M ◁ a ≫ r = (ρ_ M).hom ≫ rightPoint r a := by
  rw [rightPoint, Iso.hom_inv_id_assoc]

/-- Acting by the unit of the algebra is the identity. -/
theorem leftPoint_one {l : A ⊗ M ⟶ M} {one : 𝟙_ C ⟶ A} (hone : one ▷ M ≫ l = (λ_ M).hom) :
    leftPoint l one = 𝟙 M := by
  rw [leftPoint, hone, Iso.inv_hom_id]

/-- Acting by the unit of the algebra is the identity. -/
theorem rightPoint_one {r : M ⊗ A ⟶ M} {one : 𝟙_ C ⟶ A} (hone : M ◁ one ≫ r = (ρ_ M).hom) :
    rightPoint r one = 𝟙 M := by
  rw [rightPoint, hone, Iso.inv_hom_id]

/-- Acting by two points one after the other is acting by their product. -/
theorem leftPoint_comp_leftPoint {mul : A ⊗ A ⟶ A} {l : A ⊗ M ⟶ M}
    (hassoc : mul ▷ M ≫ l = (α_ A A M).hom ≫ A ◁ l ≫ l) (a b : 𝟙_ C ⟶ A) :
    leftPoint l b ≫ leftPoint l a = leftPoint l ((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b) ≫ mul) := by
  have h1 : l ≫ (λ_ M).inv ≫ a ▷ M = (λ_ (A ⊗ M)).inv ≫ a ▷ (A ⊗ M) ≫ A ◁ l := by
    rw [← whisker_exchange, leftUnitor_inv_naturality_assoc]
  have h2 : A ◁ l ≫ l = (α_ A A M).inv ≫ mul ▷ M ≫ l := by
    rw [hassoc, Iso.inv_hom_id_assoc]
  have h3 : (λ_ M).inv ≫ b ▷ M ≫ (λ_ (A ⊗ M)).inv ≫ a ▷ (A ⊗ M) ≫ (α_ A A M).inv =
      (λ_ M).inv ≫ ((λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ b ≫ a ▷ A) ▷ M := by
    monoidal
  unfold leftPoint
  rw [tensorHom_def']
  simp only [Category.assoc, comp_whiskerRight]
  rw [reassoc_of% h1, h2]
  simp only [comp_whiskerRight] at h3
  rw [reassoc_of% h3]

/-- Acting by two points one after the other is acting by their product. -/
theorem rightPoint_comp_rightPoint {mul : A ⊗ A ⟶ A} {r : M ⊗ A ⟶ M}
    (hassoc : M ◁ mul ≫ r = (α_ M A A).inv ≫ r ▷ A ≫ r) (a b : 𝟙_ C ⟶ A) :
    rightPoint r a ≫ rightPoint r b = rightPoint r ((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b) ≫ mul) := by
  have h1 : r ≫ (ρ_ M).inv ≫ M ◁ b = (ρ_ (M ⊗ A)).inv ≫ (M ⊗ A) ◁ b ≫ r ▷ A := by
    rw [whisker_exchange, rightUnitor_inv_naturality_assoc]
  have h2 : r ▷ A ≫ r = (α_ M A A).hom ≫ M ◁ mul ≫ r := by
    rw [hassoc, Iso.hom_inv_id_assoc]
  have h3 : (ρ_ M).inv ≫ M ◁ a ≫ (ρ_ (M ⊗ A)).inv ≫ (M ⊗ A) ◁ b ≫ (α_ M A A).hom =
      (ρ_ M).inv ≫ M ◁ ((λ_ (𝟙_ C)).inv ≫ a ▷ 𝟙_ C ≫ A ◁ b) := by
    monoidal
  unfold rightPoint
  rw [tensorHom_def]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [reassoc_of% h1, h2]
  simp only [MonoidalCategory.whiskerLeft_comp] at h3
  rw [reassoc_of% h3]

/-- The action of a point commutes with a morphism that respects the action. -/
theorem leftPoint_comp_hom {l : A ⊗ M ⟶ M} {l' : A ⊗ N ⟶ N} {f : M ⟶ N}
    (hf : l ≫ f = A ◁ f ≫ l') (a : 𝟙_ C ⟶ A) : leftPoint l a ≫ f = f ≫ leftPoint l' a := by
  unfold leftPoint
  rw [Category.assoc, Category.assoc, hf, ← whisker_exchange_assoc,
    leftUnitor_inv_naturality_assoc]

/-- The action of a point commutes with a morphism that respects the action. -/
theorem rightPoint_comp_hom {r : M ⊗ A ⟶ M} {r' : N ⊗ A ⟶ N} {f : M ⟶ N}
    (hf : r ≫ f = f ▷ A ≫ r') (a : 𝟙_ C ⟶ A) : rightPoint r a ≫ f = f ≫ rightPoint r' a := by
  unfold rightPoint
  rw [Category.assoc, Category.assoc, hf, whisker_exchange_assoc,
    rightUnitor_inv_naturality_assoc]

/-- The action of a point of an algebra commutes with the action: `a (x m) = (a x) m`. -/
theorem comp_leftPoint {mul : A ⊗ A ⟶ A} {l : A ⊗ M ⟶ M}
    (hassoc : mul ▷ M ≫ l = (α_ A A M).hom ≫ A ◁ l ≫ l) (a : 𝟙_ C ⟶ A) :
    l ≫ leftPoint l a = leftPoint mul a ▷ M ≫ l := by
  have h1 : l ≫ (λ_ M).inv ≫ a ▷ M = (λ_ (A ⊗ M)).inv ≫ a ▷ (A ⊗ M) ≫ A ◁ l := by
    rw [← whisker_exchange, leftUnitor_inv_naturality_assoc]
  have h2 : A ◁ l ≫ l = (α_ A A M).inv ≫ mul ▷ M ≫ l := by
    rw [hassoc, Iso.inv_hom_id_assoc]
  have h3 : (λ_ (A ⊗ M)).inv ≫ a ▷ (A ⊗ M) ≫ (α_ A A M).inv =
      (λ_ A).inv ▷ M ≫ a ▷ A ▷ M := by
    monoidal
  unfold leftPoint
  simp only [Category.assoc, comp_whiskerRight]
  rw [reassoc_of% h1, h2, reassoc_of% h3]

/-- The action of a point of an algebra and the action: `x (a m) = (x a) m`. -/
theorem whiskerLeft_leftPoint_comp {mul : A ⊗ A ⟶ A} {l : A ⊗ M ⟶ M}
    (hassoc : mul ▷ M ≫ l = (α_ A A M).hom ≫ A ◁ l ≫ l) (a : 𝟙_ C ⟶ A) :
    A ◁ leftPoint l a ≫ l = rightPoint mul a ▷ M ≫ l := by
  have h2 : A ◁ l ≫ l = (α_ A A M).inv ≫ mul ▷ M ≫ l := by
    rw [hassoc, Iso.inv_hom_id_assoc]
  have h3 : A ◁ (λ_ M).inv ≫ A ◁ a ▷ M ≫ (α_ A A M).inv = (ρ_ A).inv ▷ M ≫ (A ◁ a) ▷ M := by
    monoidal
  unfold leftPoint rightPoint
  simp only [Category.assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
  rw [h2, reassoc_of% h3]

/-- The action of a point of an algebra commutes with the action: `(m x) a = m (x a)`. -/
theorem comp_rightPoint {mul : A ⊗ A ⟶ A} {r : M ⊗ A ⟶ M}
    (hassoc : M ◁ mul ≫ r = (α_ M A A).inv ≫ r ▷ A ≫ r) (a : 𝟙_ C ⟶ A) :
    r ≫ rightPoint r a = M ◁ rightPoint mul a ≫ r := by
  have h1 : r ≫ (ρ_ M).inv ≫ M ◁ a = (ρ_ (M ⊗ A)).inv ≫ (M ⊗ A) ◁ a ≫ r ▷ A := by
    rw [whisker_exchange, rightUnitor_inv_naturality_assoc]
  have h2 : r ▷ A ≫ r = (α_ M A A).hom ≫ M ◁ mul ≫ r := by
    rw [hassoc, Iso.hom_inv_id_assoc]
  have h3 : (ρ_ (M ⊗ A)).inv ≫ (M ⊗ A) ◁ a ≫ (α_ M A A).hom =
      M ◁ (ρ_ A).inv ≫ M ◁ A ◁ a := by
    monoidal
  unfold rightPoint
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [reassoc_of% h1, h2, reassoc_of% h3]

/-- The action of a point of an algebra and the action: `(m a) x = m (a x)`. -/
theorem rightPoint_whiskerRight_comp_self {mul : A ⊗ A ⟶ A} {r : M ⊗ A ⟶ M}
    (hassoc : M ◁ mul ≫ r = (α_ M A A).inv ≫ r ▷ A ≫ r) (a : 𝟙_ C ⟶ A) :
    rightPoint r a ▷ A ≫ r = M ◁ leftPoint mul a ≫ r := by
  have h2 : r ▷ A ≫ r = (α_ M A A).hom ≫ M ◁ mul ≫ r := by
    rw [hassoc, Iso.hom_inv_id_assoc]
  have h3 : (ρ_ M).inv ▷ A ≫ (M ◁ a) ▷ A ≫ (α_ M A A).hom = M ◁ (λ_ A).inv ≫ M ◁ a ▷ A := by
    monoidal
  unfold leftPoint rightPoint
  simp only [Category.assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
  rw [h2, reassoc_of% h3]

/-- The right action of a point commutes with the left action of a bimodule. -/
theorem comp_rightPoint_of_middle {l : A ⊗ M ⟶ M} {B : C} {r : M ⊗ B ⟶ M}
    (hmid : l ▷ B ≫ r = (α_ A M B).hom ≫ A ◁ r ≫ l) (b : 𝟙_ C ⟶ B) :
    l ≫ rightPoint r b = A ◁ rightPoint r b ≫ l := by
  have h1 : l ≫ (ρ_ M).inv ≫ M ◁ b = (ρ_ (A ⊗ M)).inv ≫ (A ⊗ M) ◁ b ≫ l ▷ B := by
    rw [whisker_exchange, rightUnitor_inv_naturality_assoc]
  have h3 : (ρ_ (A ⊗ M)).inv ≫ (A ⊗ M) ◁ b ≫ (α_ A M B).hom =
      A ◁ (ρ_ M).inv ≫ A ◁ M ◁ b := by
    monoidal
  unfold rightPoint
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [reassoc_of% h1, hmid, reassoc_of% h3]

/-- The left action of a point commutes with the right action of a bimodule. -/
theorem comp_leftPoint_of_middle {l : A ⊗ M ⟶ M} {B : C} {r : M ⊗ B ⟶ M}
    (hmid : l ▷ B ≫ r = (α_ A M B).hom ≫ A ◁ r ≫ l) (a : 𝟙_ C ⟶ A) :
    r ≫ leftPoint l a = leftPoint l a ▷ B ≫ r := by
  have h1 : r ≫ (λ_ M).inv ≫ a ▷ M = (λ_ (M ⊗ B)).inv ≫ a ▷ (M ⊗ B) ≫ A ◁ r := by
    rw [← whisker_exchange, leftUnitor_inv_naturality_assoc]
  have h2 : A ◁ r ≫ l = (α_ A M B).inv ≫ l ▷ B ≫ r := by
    rw [hmid, Iso.inv_hom_id_assoc]
  have h3 : (λ_ (M ⊗ B)).inv ≫ a ▷ (M ⊗ B) ≫ (α_ A M B).inv =
      (λ_ M).inv ▷ B ≫ a ▷ M ▷ B := by
    monoidal
  unfold leftPoint
  simp only [Category.assoc, comp_whiskerRight]
  rw [reassoc_of% h1, h2, reassoc_of% h3]

/-- The left and the right actions of points on a bimodule commute. -/
theorem leftPoint_comp_rightPoint {l : A ⊗ M ⟶ M} {B : C} {r : M ⊗ B ⟶ M}
    (hmid : l ▷ B ≫ r = (α_ A M B).hom ≫ A ◁ r ≫ l) (a : 𝟙_ C ⟶ A) (b : 𝟙_ C ⟶ B) :
    leftPoint l a ≫ rightPoint r b = rightPoint r b ≫ leftPoint l a := by
  have h := rightPoint_comp_hom (comp_leftPoint_of_middle hmid a) b
  exact h.symm

/-- On a quotient of `M ⊗ N` through which the actions on the two inner sides agree, the
right action of a point on `M` is its left action on `N`. -/
theorem rightPoint_whiskerRight_comp {r : M ⊗ A ⟶ M} {l : A ⊗ N ⟶ N} {Q : C} {π : M ⊗ N ⟶ Q}
    (hbal : r ▷ N ≫ π = (α_ M A N).hom ≫ M ◁ l ≫ π) (a : 𝟙_ C ⟶ A) :
    rightPoint r a ▷ N ≫ π = M ◁ leftPoint l a ≫ π := by
  have h3 : (ρ_ M).inv ▷ N ≫ (M ◁ a) ▷ N ≫ (α_ M A N).hom = M ◁ (λ_ N).inv ≫ M ◁ a ▷ N := by
    monoidal
  unfold leftPoint rightPoint
  simp only [Category.assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
  rw [hbal, reassoc_of% h3]

/-- The left action of a point on a quotient of `M ⊗ N`, when the left action on the quotient
is induced by that on `M`. -/
theorem comp_leftPoint_of_whiskerLeft {l : A ⊗ M ⟶ M} {Q : C} {π : M ⊗ N ⟶ Q}
    {lQ : A ⊗ Q ⟶ Q} (hl : A ◁ π ≫ lQ = (α_ A M N).inv ≫ l ▷ N ≫ π) (a : 𝟙_ C ⟶ A) :
    π ≫ leftPoint lQ a = leftPoint l a ▷ N ≫ π := by
  have h1 : π ≫ (λ_ Q).inv ≫ a ▷ Q = (λ_ (M ⊗ N)).inv ≫ a ▷ (M ⊗ N) ≫ A ◁ π := by
    rw [← whisker_exchange, leftUnitor_inv_naturality_assoc]
  have h3 : (λ_ (M ⊗ N)).inv ≫ a ▷ (M ⊗ N) ≫ (α_ A M N).inv =
      (λ_ M).inv ▷ N ≫ a ▷ M ▷ N := by
    monoidal
  unfold leftPoint
  simp only [Category.assoc, comp_whiskerRight]
  rw [reassoc_of% h1, hl, reassoc_of% h3]

/-- The right action of a point on a quotient of `M ⊗ N`, when the right action on the
quotient is induced by that on `N`. -/
theorem comp_rightPoint_of_whiskerRight {r : N ⊗ A ⟶ N} {Q : C} {π : M ⊗ N ⟶ Q}
    {rQ : Q ⊗ A ⟶ Q} (hr : π ▷ A ≫ rQ = (α_ M N A).hom ≫ M ◁ r ≫ π) (a : 𝟙_ C ⟶ A) :
    π ≫ rightPoint rQ a = M ◁ rightPoint r a ≫ π := by
  have h1 : π ≫ (ρ_ Q).inv ≫ Q ◁ a = (ρ_ (M ⊗ N)).inv ≫ (M ⊗ N) ◁ a ≫ π ▷ A := by
    rw [whisker_exchange, rightUnitor_inv_naturality_assoc]
  have h3 : (ρ_ (M ⊗ N)).inv ≫ (M ⊗ N) ◁ a ≫ (α_ M N A).hom =
      M ◁ (ρ_ N).inv ≫ M ◁ N ◁ a := by
    monoidal
  unfold rightPoint
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [reassoc_of% h1, hr, reassoc_of% h3]

end Point

section Functor

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {A M : C} (F : C ⥤ C) [F.Monoidal]

/-- The image under a monoidal functor of the action of a point, for an action that the
functor respects: it is the action of the point that corresponds to the image of the point. -/
theorem map_leftPoint_comp {uA : F.obj A ⟶ A} {uM : F.obj M ⟶ M} {l : A ⊗ M ⟶ M}
    (hl : F.map l ≫ uM = δ F A M ≫ (uA ⊗ₘ uM) ≫ l) {a a' : 𝟙_ C ⟶ A}
    (ha : F.map a ≫ uA = η F ≫ a') : F.map (leftPoint l a) ≫ uM = uM ≫ leftPoint l a' := by
  have h1 : F.map (a ▷ M) ≫ δ F A M = δ F (𝟙_ C) M ≫ F.map a ▷ F.obj M :=
    (δ_natural_left F a M).symm
  have h2 : F.map (λ_ M).inv ≫ δ F (𝟙_ C) M ≫ η F ▷ F.obj M = (λ_ (F.obj M)).inv :=
    (Functor.OplaxMonoidal.left_unitality F M).symm
  unfold leftPoint
  rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, hl, reassoc_of% h1,
    whiskerRight_comp_tensorHom_assoc, ha, ← whiskerRight_comp_tensorHom_assoc,
    reassoc_of% h2, tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc]

/-- The image under a monoidal functor of the action of a point, for an action that the
functor respects: it is the action of the point that corresponds to the image of the point. -/
theorem map_rightPoint_comp {uA : F.obj A ⟶ A} {uM : F.obj M ⟶ M} {r : M ⊗ A ⟶ M}
    (hr : F.map r ≫ uM = δ F M A ≫ (uM ⊗ₘ uA) ≫ r) {a a' : 𝟙_ C ⟶ A}
    (ha : F.map a ≫ uA = η F ≫ a') : F.map (rightPoint r a) ≫ uM = uM ≫ rightPoint r a' := by
  have h1 : F.map (M ◁ a) ≫ δ F M A = δ F M (𝟙_ C) ≫ F.obj M ◁ F.map a :=
    (δ_natural_right F M a).symm
  have h2 : F.map (ρ_ M).inv ≫ δ F M (𝟙_ C) ≫ F.obj M ◁ η F = (ρ_ (F.obj M)).inv :=
    (Functor.OplaxMonoidal.right_unitality F M).symm
  unfold rightPoint
  rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, hr, reassoc_of% h1,
    whiskerLeft_comp_tensorHom_assoc, ha, ← whiskerLeft_comp_tensorHom_assoc,
    reassoc_of% h2, tensorHom_def, Category.assoc, ← rightUnitor_inv_naturality_assoc]

end Functor

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C] {A M N : C}

/-- The zero point acts on the left by zero. -/
theorem leftPoint_zero (l : A ⊗ M ⟶ M) : leftPoint l 0 = 0 := by
  rw [leftPoint, MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]

/-- The zero point acts on the right by zero. -/
theorem rightPoint_zero (r : M ⊗ A ⟶ M) : rightPoint r 0 = 0 := by
  rw [rightPoint, MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero]

/-- A sum of points acts on the left by the sum of the actions. -/
theorem leftPoint_sum (l : A ⊗ M ⟶ M) {J : Type*} (s : Finset J) (a : J → (𝟙_ C ⟶ A)) :
    leftPoint l (∑ j ∈ s, a j) = ∑ j ∈ s, leftPoint l (a j) := by
  simp only [leftPoint, sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum]

/-- A sum of points acts on the right by the sum of the actions. -/
theorem rightPoint_sum (r : M ⊗ A ⟶ M) {J : Type*} (s : Finset J) (a : J → (𝟙_ C ⟶ A)) :
    rightPoint r (∑ j ∈ s, a j) = ∑ j ∈ s, rightPoint r (a j) := by
  simp only [rightPoint, whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum]

variable {J : Type*} [Fintype J] {e : J → (𝟙_ C ⟶ A)} {c : J → (A ⟶ 𝟙_ C)}

/-- A left action is determined by the actions of points that span the algebra. -/
theorem eq_sum_leftPoint (hce : ∑ j, c j ≫ e j = 𝟙 A) (l : A ⊗ M ⟶ M) :
    l = ∑ j, c j ▷ M ≫ (λ_ M).hom ≫ leftPoint l (e j) := by
  calc l = (∑ j, c j ≫ e j) ▷ M ≫ l := by rw [hce, id_whiskerRight, Category.id_comp]
    _ = ∑ j, c j ▷ M ≫ (λ_ M).hom ≫ leftPoint l (e j) := by
        rw [sum_whiskerRight, Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun j _ => by
          rw [comp_whiskerRight, Category.assoc, whiskerRight_comp_eq_leftPoint]

/-- A right action is determined by the actions of points that span the algebra. -/
theorem eq_sum_rightPoint (hce : ∑ j, c j ≫ e j = 𝟙 A) (r : M ⊗ A ⟶ M) :
    r = ∑ j, M ◁ c j ≫ (ρ_ M).hom ≫ rightPoint r (e j) := by
  calc r = M ◁ (∑ j, c j ≫ e j) ≫ r := by
        rw [hce, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    _ = ∑ j, M ◁ c j ≫ (ρ_ M).hom ≫ rightPoint r (e j) := by
        rw [whiskerLeft_sum, Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun j _ => by
          rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
            whiskerLeft_comp_eq_rightPoint]

/-- A morphism that commutes with the left actions of points that span the algebra respects
the left action. -/
theorem comp_hom_of_leftPoint (hce : ∑ j, c j ≫ e j = 𝟙 A) {l : A ⊗ M ⟶ M} {l' : A ⊗ N ⟶ N}
    {f : M ⟶ N} (hf : ∀ j, leftPoint l (e j) ≫ f = f ≫ leftPoint l' (e j)) :
    l ≫ f = A ◁ f ≫ l' := by
  conv_lhs => rw [eq_sum_leftPoint hce l]
  conv_rhs => rw [eq_sum_leftPoint hce l']
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Category.assoc, Category.assoc, hf, ← leftUnitor_naturality_assoc,
      whisker_exchange_assoc]

/-- A morphism that commutes with the right actions of points that span the algebra respects
the right action. -/
theorem comp_hom_of_rightPoint (hce : ∑ j, c j ≫ e j = 𝟙 A) {r : M ⊗ A ⟶ M} {r' : N ⊗ A ⟶ N}
    {f : M ⟶ N} (hf : ∀ j, rightPoint r (e j) ≫ f = f ≫ rightPoint r' (e j)) :
    r ≫ f = f ▷ A ≫ r' := by
  conv_lhs => rw [eq_sum_rightPoint hce r]
  conv_rhs => rw [eq_sum_rightPoint hce r']
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Category.assoc, Category.assoc, hf, ← rightUnitor_naturality_assoc,
      ← whisker_exchange_assoc]

omit [MonoidalPreadditive C] in
/-- Two morphisms out of an object spanned by points are equal when they agree on the
points. -/
theorem hom_ext_of_points (hce : ∑ j, c j ≫ e j = 𝟙 A) {Z : C} {f f' : A ⟶ Z}
    (h : ∀ j, e j ≫ f = e j ≫ f') : f = f' := by
  rw [← Category.id_comp f, ← Category.id_comp f', ← hce, Preadditive.sum_comp,
    Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun j _ => by rw [Category.assoc, Category.assoc, h]

/-- Two morphisms out of the tensor square of an object spanned by points are equal when
they agree on the pairs of points. -/
theorem hom_ext_of_points_tensor (hce : ∑ j, c j ≫ e j = 𝟙 A) {Z : C} {f f' : A ⊗ A ⟶ Z}
    (h : ∀ i j, (e i ⊗ₘ e j) ≫ f = (e i ⊗ₘ e j) ≫ f') : f = f' := by
  have h1 : 𝟙 (A ⊗ A) = ∑ i, ∑ j, (c i ⊗ₘ c j) ≫ (e i ⊗ₘ e j) := by
    rw [← id_tensorHom_id, ← hce, sum_tensor]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tensor_sum]
    exact Finset.sum_congr rfl fun j _ => (tensorHom_comp_tensorHom _ _ _ _).symm
  rw [← Category.id_comp f, ← Category.id_comp f', h1, Preadditive.sum_comp,
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.sum_comp, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun j _ => by rw [Category.assoc, Category.assoc, h]

end Preadditive

section Idempotents

variable [Preadditive C] [MonoidalPreadditive C] {A M : C} {J : Type*} [DecidableEq J]
  {mul : A ⊗ A ⟶ A} {e : J → (𝟙_ C ⟶ A)}

/-- The left actions of orthogonal idempotent points are orthogonal idempotents. -/
theorem leftPoint_comp_leftPoint_of_idempotents
    (hmul : ∀ i j, (e i ⊗ₘ e j) ≫ mul = if i = j then (λ_ (𝟙_ C)).hom ≫ e i else 0)
    {l : A ⊗ M ⟶ M} (hassoc : mul ▷ M ≫ l = (α_ A A M).hom ≫ A ◁ l ≫ l) (i j : J) :
    leftPoint l (e i) ≫ leftPoint l (e j) = if i = j then leftPoint l (e i) else 0 := by
  rw [leftPoint_comp_leftPoint hassoc, hmul]
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, if_pos rfl, Iso.inv_hom_id_assoc]
  · rw [if_neg (Ne.symm h), if_neg h, comp_zero, leftPoint_zero]

/-- The right actions of orthogonal idempotent points are orthogonal idempotents. -/
theorem rightPoint_comp_rightPoint_of_idempotents
    (hmul : ∀ i j, (e i ⊗ₘ e j) ≫ mul = if i = j then (λ_ (𝟙_ C)).hom ≫ e i else 0)
    {r : M ⊗ A ⟶ M} (hassoc : M ◁ mul ≫ r = (α_ M A A).inv ≫ r ▷ A ≫ r) (i j : J) :
    rightPoint r (e i) ≫ rightPoint r (e j) = if i = j then rightPoint r (e i) else 0 := by
  rw [rightPoint_comp_rightPoint hassoc, hmul]
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, if_pos rfl, Iso.inv_hom_id_assoc]
  · rw [if_neg h, if_neg h, comp_zero, rightPoint_zero]

omit [MonoidalPreadditive C] in
/-- Left multiplication by an idempotent point, on the points. -/
theorem comp_leftPoint_mul
    (hmul : ∀ i j, (e i ⊗ₘ e j) ≫ mul = if i = j then (λ_ (𝟙_ C)).hom ≫ e i else 0)
    (i j : J) : e i ≫ leftPoint mul (e j) = if i = j then e i else 0 := by
  unfold leftPoint
  rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc, hmul]
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, if_pos rfl, Iso.inv_hom_id_assoc]
  · rw [if_neg (Ne.symm h), if_neg h, comp_zero]

omit [MonoidalPreadditive C] in
/-- Right multiplication by an idempotent point, on the points. -/
theorem comp_rightPoint_mul
    (hmul : ∀ i j, (e i ⊗ₘ e j) ≫ mul = if i = j then (λ_ (𝟙_ C)).hom ≫ e i else 0)
    (i j : J) : e i ≫ rightPoint mul (e j) = if i = j then e i else 0 := by
  unfold rightPoint
  rw [rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc, hmul]
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, if_pos rfl, unitors_equal, Iso.inv_hom_id_assoc]
  · rw [if_neg h, if_neg h, comp_zero]

variable [Fintype J] {c : J → (A ⟶ 𝟙_ C)}

omit [MonoidalPreadditive C] in
/-- Orthogonal idempotent points that span an algebra are central. -/
theorem leftPoint_mul_eq_rightPoint_mul (hce : ∑ j, c j ≫ e j = 𝟙 A)
    (hmul : ∀ i j, (e i ⊗ₘ e j) ≫ mul = if i = j then (λ_ (𝟙_ C)).hom ≫ e i else 0)
    (j : J) : leftPoint mul (e j) = rightPoint mul (e j) :=
  hom_ext_of_points hce fun i => by rw [comp_leftPoint_mul hmul, comp_rightPoint_mul hmul]

omit [DecidableEq J] in
/-- The left actions of the points of a decomposition of the unit add up to the identity. -/
theorem sum_leftPoint {one : 𝟙_ C ⟶ A} (hsum : ∑ j, e j = one) {l : A ⊗ M ⟶ M}
    (hone : one ▷ M ≫ l = (λ_ M).hom) : ∑ j, leftPoint l (e j) = 𝟙 M := by
  rw [← leftPoint_sum, hsum, leftPoint_one hone]

omit [DecidableEq J] in
/-- The right actions of the points of a decomposition of the unit add up to the identity. -/
theorem sum_rightPoint {one : 𝟙_ C ⟶ A} (hsum : ∑ j, e j = one) {r : M ⊗ A ⟶ M}
    (hone : M ◁ one ≫ r = (ρ_ M).hom) : ∑ j, rightPoint r (e j) = 𝟙 M := by
  rw [← rightPoint_sum, hsum, rightPoint_one hone]

omit [MonoidalPreadditive C] in
/-- The diagonal of an algebra spanned by orthogonal idempotent points is a section of the
multiplication. -/
theorem diagonal_comp_mul (hce : ∑ j, c j ≫ e j = 𝟙 A)
    (hmul : ∀ i j, (e i ⊗ₘ e j) ≫ mul = if i = j then (λ_ (𝟙_ C)).hom ≫ e i else 0)
    {s : A ⟶ A ⊗ A} (hs : ∀ j, e j ≫ s = (λ_ (𝟙_ C)).inv ≫ (e j ⊗ₘ e j)) : s ≫ mul = 𝟙 A :=
  hom_ext_of_points hce fun j => by
    rw [reassoc_of% hs j, hmul, if_pos rfl, Iso.inv_hom_id_assoc, Category.comp_id]

/-- The diagonal of an algebra spanned by orthogonal idempotent points commutes with
multiplication on the left. -/
theorem whiskerLeft_diagonal_comp (hce : ∑ j, c j ≫ e j = 𝟙 A)
    (hmul : ∀ i j, (e i ⊗ₘ e j) ≫ mul = if i = j then (λ_ (𝟙_ C)).hom ≫ e i else 0)
    {s : A ⟶ A ⊗ A} (hs : ∀ j, e j ≫ s = (λ_ (𝟙_ C)).inv ≫ (e j ⊗ₘ e j)) :
    A ◁ s ≫ (α_ A A A).inv ≫ mul ▷ A = mul ≫ s :=
  hom_ext_of_points_tensor hce fun i j => by
    have hc : 𝟙_ C ◁ (λ_ (𝟙_ C)).inv ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv ≫
        (λ_ (𝟙_ C)).hom ▷ 𝟙_ C = 𝟙 _ := by
      monoidal
    rw [tensorHom_comp_whiskerLeft_assoc, hs, ← whiskerLeft_comp_tensorHom_assoc,
      associator_inv_naturality_assoc, tensorHom_comp_whiskerRight, reassoc_of% hmul i j,
      hmul i j]
    by_cases h : i = j
    · subst h
      rw [if_pos rfl, ← whiskerRight_comp_tensorHom, reassoc_of% hc,
        Category.assoc, hs i, Iso.hom_inv_id_assoc]
    · rw [if_neg h, MonoidalPreadditive.zero_tensor, comp_zero, comp_zero, zero_comp]

/-- The diagonal of an algebra spanned by orthogonal idempotent points commutes with
multiplication on the right. -/
theorem diagonal_whiskerRight_comp (hce : ∑ j, c j ≫ e j = 𝟙 A)
    (hmul : ∀ i j, (e i ⊗ₘ e j) ≫ mul = if i = j then (λ_ (𝟙_ C)).hom ≫ e i else 0)
    {s : A ⟶ A ⊗ A} (hs : ∀ j, e j ≫ s = (λ_ (𝟙_ C)).inv ≫ (e j ⊗ₘ e j)) :
    s ▷ A ≫ (α_ A A A).hom ≫ A ◁ mul = mul ≫ s :=
  hom_ext_of_points_tensor hce fun i j => by
    have hc : (λ_ (𝟙_ C)).inv ▷ 𝟙_ C ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫
        𝟙_ C ◁ (λ_ (𝟙_ C)).hom = 𝟙 _ := by
      monoidal
    rw [tensorHom_comp_whiskerRight_assoc, hs, ← whiskerRight_comp_tensorHom_assoc,
      associator_naturality_assoc, tensorHom_comp_whiskerLeft, reassoc_of% hmul i j,
      hmul i j]
    by_cases h : i = j
    · subst h
      rw [if_pos rfl, ← whiskerLeft_comp_tensorHom, reassoc_of% hc,
        Category.assoc, hs i, Iso.hom_inv_id_assoc]
    · rw [if_neg h, MonoidalPreadditive.tensor_zero, comp_zero, comp_zero, zero_comp]

end Idempotents

end Bimod
