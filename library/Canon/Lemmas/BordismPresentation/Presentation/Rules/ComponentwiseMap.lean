/-
Componentwise isomorphisms of products in a symmetric monoidal category.
-/
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Componentwise isomorphisms of products

A componentwise datum between two lists of labels sends the first label to a position of the
second list, together with an element of the group of that label, and the other labels
recursively to the other positions.  In a symmetric monoidal category with objects for the labels
and actions of the groups it has a value between the products, and the values compose as the data
do.  The data do not mention the category, so one composite serves every interpretation.

## Main definitions

* `BordismPresentation.Componentwise.Ins h A B`: `B` is `A` with `h` inserted at a position.
* `BordismPresentation.Componentwise.Move G A B`: the data, with `Move.id` and `Move.comp`.
* `Componentwise.prod`, `Ins.value`, `Move.value`: products and values.

## Main results

* `BordismPresentation.Componentwise.Move.value_id`, `Move.value_comp`: the functor laws.
-/

universe v u w z

open CategoryTheory MonoidalCategory

noncomputable section

namespace BordismPresentation.Componentwise

variable {ι : Type z}

/-- `B` is `A` with `h` inserted at the recorded position. -/
inductive Ins (h : ι) : List ι → List ι → Type z
  /-- At the front. -/
  | head {A : List ι} : Ins h A (h :: A)
  /-- Further back. -/
  | skip {c : ι} {A B : List ι} (i : Ins h A B) : Ins h (c :: A) (c :: B)

variable (G : ι → Type w)

/-- A componentwise datum from `A` to `B`. -/
inductive Move : List ι → List ι → Type max w z
  /-- Between empty lists. -/
  | nil : Move [] []
  /-- The first label goes to a position with an element, the others to the other positions. -/
  | cons {h : ι} {A A' B : List ι} (g : G h) (i : Ins h A' B) (m : Move A A') : Move (h :: A) B

variable {G}

namespace Ins

/-- Two insertions in succession in the other order. -/
def exchange {h k : ι} : ∀ {A B C : List ι}, Ins h A B → Ins k B C →
    Σ B' : List ι, Ins k A B' × Ins h B' C
  | _, _, _, i, .head => ⟨_, .head, .skip i⟩
  | _, _, _, .head, .skip j => ⟨_, j, .head⟩
  | _, _, _, .skip i, .skip j => ⟨_, .skip (exchange i j).2.1, .skip (exchange i j).2.2⟩

/-- An insertion followed by one at the front. -/
theorem exchange_head {h k : ι} {A B : List ι} (i : Ins h A B) :
    i.exchange (k := k) .head = ⟨_, .head, .skip i⟩ := by
  cases i <;> rfl

/-- An insertion at the front followed by one further back. -/
theorem head_exchange_skip {h k : ι} {A B : List ι} (j : Ins k A B) :
    (Ins.head (h := h)).exchange j.skip = ⟨_, j, .head⟩ := rfl

/-- Two insertions further back. -/
theorem skip_exchange_skip {h k c : ι} {A B C : List ι} (i : Ins h A B) (j : Ins k B C) :
    (i.skip (c := c)).exchange j.skip =
      ⟨_, .skip (exchange i j).2.1, .skip (exchange i j).2.2⟩ := rfl

end Ins

namespace Move

/-- An insertion followed by a datum is a datum followed by an insertion. -/
def push {h : ι} : ∀ {A B C : List ι}, Ins h A B → Move G B C →
    G h × Σ A' : List ι, Move G A A' × Ins h A' C
  | _, _, _, .head, .cons g i m => (g, ⟨_, m, i⟩)
  | _, _, _, .skip j, .cons g i m =>
    ((push j m).1, ⟨_, .cons g ((push j m).2.2.2.exchange i).2.1 (push j m).2.2.1,
      ((push j m).2.2.2.exchange i).2.2⟩)

/-- The computation of `push` past a further label. -/
theorem push_skip_cons {h c : ι} {A B C D : List ι} (j : Ins h A B) (g : G c) (i : Ins c C D)
    (m : Move G B C) :
    Move.push (j.skip (c := c)) (.cons g i m) =
      ((push j m).1, ⟨_, .cons g ((push j m).2.2.2.exchange i).2.1 (push j m).2.2.1,
        ((push j m).2.2.2.exchange i).2.2⟩) := rfl

variable [∀ h, Monoid (G h)]

/-- The identity datum. -/
protected def id : ∀ A : List ι, Move G A A
  | [] => .nil
  | _ :: A => .cons 1 .head (Move.id A)

/-- The composite datum. -/
def comp : ∀ {A B C : List ι}, Move G A B → Move G B C → Move G A C
  | _, _, _, .nil, m => m
  | _, _, _, .cons g i m, m' =>
    .cons ((push i m').1 * g) (push i m').2.2.2 (comp m (push i m').2.2.1)

end Move

variable {E : Type u} [Category.{v} E] [MonoidalCategory E]

/-- The product of the objects of a list of labels. -/
@[implicit_reducible]
def prod (X : ι → E) : List ι → E
  | [] => 𝟙_ E
  | h :: A => X h ⊗ prod X A

variable [SymmetricCategory E] (X : ι → E)

/-- The exchange of the first two factors. -/
def swapHead (a b R : E) : a ⊗ b ⊗ R ⟶ b ⊗ a ⊗ R :=
  (α_ a b R).inv ≫ (β_ a b).hom ▷ R ≫ (α_ b a R).hom

/-- Exchanging twice. -/
@[reassoc]
theorem swapHead_swapHead (a b R : E) : swapHead a b R ≫ swapHead b a R = 𝟙 _ := by
  simp [swapHead, ← MonoidalCategory.comp_whiskerRight_assoc]

/-- The exchange is natural in the rest. -/
@[reassoc]
theorem swapHead_natural (a b : E) {R R' : E} (f : R ⟶ R') :
    a ◁ b ◁ f ≫ swapHead a b R' = swapHead a b R ≫ b ◁ a ◁ f := by
  simp only [swapHead, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right]

/-- The exchange is natural in the two factors. -/
@[reassoc]
theorem tensor_swapHead {a a' b b' R R' : E} (f : a ⟶ a') (g : b ⟶ b') (r : R ⟶ R') :
    (f ⊗ₘ (g ⊗ₘ r)) ≫ swapHead a' b' R' = swapHead a b R ≫ (g ⊗ₘ (f ⊗ₘ r)) := by
  simp only [swapHead, Category.assoc]
  rw [associator_inv_naturality_assoc, ← MonoidalCategory.tensorHom_id,
    tensorHom_comp_tensorHom_assoc, BraidedCategory.braiding_naturality, Category.comp_id,
    ← associator_naturality, ← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom_assoc,
    Category.id_comp]

/-- The two ways of bringing the third of three factors to the front agree. -/
@[reassoc]
theorem swapHead_yangBaxter (a b c R : E) :
    swapHead a b (c ⊗ R) ≫ b ◁ swapHead a c R ≫ swapHead b c (a ⊗ R) =
      a ◁ swapHead b c R ≫ swapHead a c (b ⊗ R) ≫ c ◁ swapHead a b R := by
  calc _ = 𝟙 _ ⊗≫ ((α_ a b c).inv ≫ (β_ a b).hom ▷ c ≫ (α_ b a c).hom ≫ b ◁ (β_ a c).hom ≫
        (α_ b c a).inv ≫ (β_ b c).hom ▷ a) ▷ R ⊗≫ 𝟙 _ := by
        simp only [swapHead]
        monoidal
    _ = _ := by
        simp only [swapHead]
        rw [show (α_ a b c).inv ≫ (β_ a b).hom ▷ c ≫ (α_ b a c).hom ≫ b ◁ (β_ a c).hom ≫
            (α_ b c a).inv ≫ (β_ b c).hom ▷ a =
            a ◁ (β_ b c).hom ≫ (α_ a c b).inv ≫ (β_ a c).hom ▷ b ≫ (α_ c a b).hom ≫
              c ◁ (β_ a b).hom ≫ (α_ c b a).inv by
          have := BraidedCategory.yang_baxter a b c
          rw [← cancel_mono (α_ c b a).hom]
          simpa [Category.assoc] using this]
        monoidal

/-- The value of an insertion. -/
def Ins.value {h : ι} : ∀ {A B : List ι}, Ins h A B → (X h ⊗ prod X A ⟶ prod X B)
  | _, _, .head => 𝟙 _
  | _, _, .skip (c := c) i => swapHead (X h) (X c) _ ≫ X c ◁ i.value

/-- **Two insertions in either order.** -/
theorem Ins.value_exchange {h k : ι} : ∀ {A B C : List ι} (i : Ins h A B) (j : Ins k B C),
    swapHead (X h) (X k) _ ≫ X k ◁ i.value X ≫ j.value X =
      X h ◁ (i.exchange j).2.1.value X ≫ (i.exchange j).2.2.value X
  | _, _, _, i, .head => by
    rw [Ins.exchange_head]
    simp [Ins.value]
  | _, _, _, .head, .skip j => by
    rw [Ins.head_exchange_skip]
    simp [Ins.value, swapHead_swapHead_assoc]
  | _, _, _, .skip (c := c) i, .skip j => by
    rw [Ins.skip_exchange_skip]
    simp only [Ins.value, whiskerLeft_comp, Category.assoc]
    dsimp only [prod]
    rw [swapHead_natural_assoc, swapHead_yangBaxter_assoc, ← whiskerLeft_comp,
      ← whiskerLeft_comp, Ins.value_exchange i j, whiskerLeft_comp]
    rw [← swapHead_natural_assoc]

variable (ρ : ∀ h, G h → (X h ⟶ X h))

/-- The value of a datum. -/
def Move.value : ∀ {A B : List ι}, Move G A B → (prod X A ⟶ prod X B)
  | _, _, .nil => 𝟙 _
  | _, _, .cons g i m => (ρ _ g ⊗ₘ m.value) ≫ i.value X

/-- An insertion followed by a datum. -/
theorem Move.value_push {h : ι} : ∀ {A B C : List ι} (i : Ins h A B) (m : Move G B C),
    i.value X ≫ m.value X ρ =
      (ρ h (Move.push i m).1 ⊗ₘ (Move.push i m).2.2.1.value X ρ) ≫
        (Move.push i m).2.2.2.value X
  | _, _, _, .head, .cons g i m => by simp [Move.push, Move.value, Ins.value]; rfl
  | _, _, _, .skip (c := c) j, .cons g i m => by
    rw [Move.push_skip_cons]
    simp only [Move.value, Ins.value, Category.assoc]
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, Move.value_push j m,
      show (ρ c g ⊗ₘ (ρ h (Move.push j m).1 ⊗ₘ (Move.push j m).2.2.1.value X ρ) ≫
          (Move.push j m).2.2.2.value X) =
        (ρ c g ⊗ₘ (ρ h (Move.push j m).1 ⊗ₘ (Move.push j m).2.2.1.value X ρ)) ≫
          X c ◁ (Move.push j m).2.2.2.value X by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id],
      Category.assoc, ← tensor_swapHead_assoc, Ins.value_exchange, ← id_tensorHom (X h),
      tensorHom_comp_tensorHom_assoc, Category.comp_id]

variable [∀ h, Monoid (G h)]

/-- The identity datum has the identity as value. -/
theorem Move.value_id (hρ : ∀ h, ρ h 1 = 𝟙 _) :
    ∀ A : List ι, (Move.id (G := G) A).value X ρ = 𝟙 _
  | [] => rfl
  | h :: A => by simp [Move.id, Move.value, Ins.value, hρ, Move.value_id hρ A, prod]

/-- **Values compose.** -/
theorem Move.value_comp (hρ : ∀ h (g g' : G h), ρ h (g' * g) = ρ h g ≫ ρ h g') :
    ∀ {A B C : List ι} (m : Move G A B) (m' : Move G B C),
    (m.comp m').value X ρ = m.value X ρ ≫ m'.value X ρ
  | _, _, _, .nil, m' => by simp [Move.comp, Move.value]
  | _, _, _, .cons g i m, m' => by
    simp only [Move.comp, Move.value, Category.assoc]
    rw [Move.value_push, tensorHom_comp_tensorHom_assoc, hρ, Move.value_comp hρ m]

end BordismPresentation.Componentwise
