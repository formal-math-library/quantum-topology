/-
Chains of adjoint monotone maps of `ℕ` and of `ℤ`, as adjunctions in the bicategory of categories.
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
import Mathlib.CategoryTheory.Category.GaloisConnection

/-!
# Chains of adjoints between ordered sets

A partially ordered set is a category, a monotone map is a functor, and an adjunction between two
monotone maps is a Galois connection.  In the bicategory `Cat` this gives 1-cells whose adjoints
can be computed by hand.  This file holds two families, for tests of notions about adjoints in a
bicategory.

* On `ℤ` the maps `n ↦ 2 n + k` and `n ↦ ⌊(n - k) / 2⌋` form a chain of adjoints which is
  infinite in both directions: `… ⊣ 2 n + k ⊣ ⌊(n - k) / 2⌋ ⊣ 2 n + k + 1 ⊣ …`.
* On `ℕ` the maps `natShift m`, where `natShift 0` is the successor and `natShift 1` the
  predecessor, form a chain `… ⊣ natShift 2 ⊣ natShift 1 ⊣ natShift 0` which ends on the right:
  the successor has no right adjoint, since it does not preserve the least element.

## Main definitions

* `CategoryTheory.Cat.monotoneHom h`: the 1-cell of `Cat` of a monotone map.
* `CategoryTheory.Cat.adjunctionOfGaloisConnection`: the adjunction in `Cat` of a Galois
  connection.
* `CategoryTheory.Cat.intDouble k`, `CategoryTheory.Cat.intHalf k`: the two families on `ℤ`.
* `CategoryTheory.Cat.natShift m`: the family on `ℕ`.
-/

universe u

open CategoryTheory

namespace CategoryTheory.Cat

variable {α β : Type u} [Preorder α] [Preorder β]

/-- The 1-cell of `Cat` between two preordered sets which a monotone map gives. -/
def monotoneHom {f : α → β} (h : Monotone f) : Cat.of α ⟶ Cat.of β :=
  h.functor.toCatHom

/-- The map of objects of a 1-cell of `Cat` between two preordered sets. -/
def objMap (F : Cat.of α ⟶ Cat.of β) : α → β :=
  F.toFunctor.obj

/-- The map of objects of the 1-cell of a monotone map `f` is `f`. -/
theorem objMap_monotoneHom {f : α → β} (h : Monotone f) : objMap (monotoneHom h) = f :=
  rfl

/-- A Galois connection gives an adjunction in the bicategory `Cat`. -/
def adjunctionOfGaloisConnection {l : α → β} {r : β → α} (gc : GaloisConnection l r) :
    Bicategory.Adjunction (monotoneHom gc.monotone_l) (monotoneHom gc.monotone_u) :=
  gc.adjunction.toCat

/-- An adjunction in `Cat` between two preordered sets is a Galois connection between the maps
of objects. -/
theorem galoisConnection_of_adjunction {F : Cat.of α ⟶ Cat.of β} {G : Cat.of β ⟶ Cat.of α}
    (adj : Bicategory.Adjunction F G) : GaloisConnection (objMap F) (objMap G) :=
  @Adjunction.gc α β _ _ F.toFunctor G.toFunctor (Adjunction.ofCat adj)

/-- A 2-cell of `Cat` between the 1-cells of two monotone maps `f ≤ g`. -/
def monotoneHom₂ {f g : α → β} (hf : Monotone f) (hg : Monotone g) (h : ∀ x, f x ≤ g x) :
    monotoneHom hf ⟶ monotoneHom hg :=
  NatTrans.toCatHom₂
    { app := fun x => homOfLE (h x)
      naturality := fun _ _ _ => Subsingleton.elim _ _ }

/-- A 2-cell of `Cat` between 1-cells of preordered sets is an inequality between the maps of
objects. -/
theorem objMap_le_of_hom₂ {F G : Cat.of α ⟶ Cat.of β} (η : F ⟶ G) (x : α) :
    objMap F x ≤ objMap G x :=
  leOfHom (η.toNatTrans.app x)

/-! ### The integers: a chain of adjoints which is infinite in both directions -/

/-- The map `n ↦ 2 n + k` of the integers is monotone. -/
theorem monotone_two_mul_add (k : ℤ) : Monotone fun n : ℤ => 2 * n + k :=
  fun _ _ h => by dsimp only; omega

/-- The map `n ↦ ⌊(n - k) / 2⌋` of the integers is monotone. -/
theorem monotone_sub_div_two (k : ℤ) : Monotone fun n : ℤ => (n - k) / 2 :=
  fun _ _ h => by dsimp only; omega

/-- The map `n ↦ 2 n + k` is left adjoint to `n ↦ ⌊(n - k) / 2⌋`. -/
theorem galoisConnection_double_half (k : ℤ) :
    GaloisConnection (fun n : ℤ => 2 * n + k) fun n : ℤ => (n - k) / 2 :=
  fun _ _ => by dsimp only; omega

/-- The map `n ↦ ⌊(n - k) / 2⌋` is left adjoint to `n ↦ 2 n + k + 1`. -/
theorem galoisConnection_half_double (k : ℤ) :
    GaloisConnection (fun n : ℤ => (n - k) / 2) fun n : ℤ => 2 * n + (k + 1) :=
  fun _ _ => by dsimp only; omega

/-- The map `n ↦ ⌊(n - (k - 1)) / 2⌋` is left adjoint to `n ↦ 2 n + k`. -/
theorem galoisConnection_half_pred_double (k : ℤ) :
    GaloisConnection (fun n : ℤ => (n - (k - 1)) / 2) fun n : ℤ => 2 * n + k :=
  fun _ _ => by dsimp only; omega

/-- The 1-cell `n ↦ 2 n + k` of `Cat` from the ordered set `ℤ` to itself. -/
def intDouble (k : ℤ) : Cat.of ℤ ⟶ Cat.of ℤ :=
  monotoneHom (monotone_two_mul_add k)

/-- The 1-cell `n ↦ ⌊(n - k) / 2⌋` of `Cat` from the ordered set `ℤ` to itself. -/
def intHalf (k : ℤ) : Cat.of ℤ ⟶ Cat.of ℤ :=
  monotoneHom (monotone_sub_div_two k)

/-- The adjunction `intDouble k ⊣ intHalf k`. -/
def intDoubleAdjunction (k : ℤ) : Bicategory.Adjunction (intDouble k) (intHalf k) :=
  adjunctionOfGaloisConnection (galoisConnection_double_half k)

/-- The adjunction `intHalf k ⊣ intDouble (k + 1)`. -/
def intHalfAdjunction (k : ℤ) : Bicategory.Adjunction (intHalf k) (intDouble (k + 1)) :=
  adjunctionOfGaloisConnection (galoisConnection_half_double k)

/-- The adjunction `intHalf (k - 1) ⊣ intDouble k`. -/
def intHalfPredAdjunction (k : ℤ) : Bicategory.Adjunction (intHalf (k - 1)) (intDouble k) :=
  adjunctionOfGaloisConnection (galoisConnection_half_pred_double k)

/-- The class of the 1-cells `intDouble k` and `intHalf k` of `Cat`. -/
inductive IsIntChain : ∀ ⦃x y : Cat.{0, 0}⦄, (x ⟶ y) → Prop
  | double (k : ℤ) : IsIntChain (intDouble k)
  | half (k : ℤ) : IsIntChain (intHalf k)

/-- Every 1-cell of the chain on `ℤ` has a left adjoint and a right adjoint in the chain. -/
theorem IsIntChain.exists_adjoints ⦃x y : Cat.{0, 0}⦄ (g : x ⟶ y) (h : IsIntChain g) :
    (∃ l : y ⟶ x, IsIntChain l ∧ Nonempty (Bicategory.Adjunction l g)) ∧
      ∃ r : y ⟶ x, IsIntChain r ∧ Nonempty (Bicategory.Adjunction g r) := by
  cases h with
  | double k =>
    exact ⟨⟨intHalf (k - 1), .half _, ⟨intHalfPredAdjunction k⟩⟩,
      ⟨intHalf k, .half _, ⟨intDoubleAdjunction k⟩⟩⟩
  | half k =>
    exact ⟨⟨intDouble k, .double _, ⟨intDoubleAdjunction k⟩⟩,
      ⟨intDouble (k + 1), .double _, ⟨intHalfAdjunction k⟩⟩⟩

/-- The 1-cell `n ↦ 2 n + k` is not an equivalence: no 1-cell followed by it is isomorphic to
the identity, since the odd or the even numbers are not among its values. -/
theorem isEmpty_comp_intDouble_iso (k : ℤ) (G : Cat.of ℤ ⟶ Cat.of ℤ) :
    IsEmpty (G ≫ intDouble k ≅ 𝟙 (Cat.of ℤ)) := by
  refine ⟨fun e => ?_⟩
  have h1 : 2 * objMap G (k + 1) + k ≤ k + 1 := objMap_le_of_hom₂ e.hom (k + 1)
  have h2 : k + 1 ≤ 2 * objMap G (k + 1) + k := objMap_le_of_hom₂ e.inv (k + 1)
  omega

/-- The 2-cell of `Cat` from `n ↦ 2 n + k` to `n ↦ 2 n + k + 1`. -/
def intDoubleHom (k : ℤ) : intDouble k ⟶ intDouble (k + 1) :=
  monotoneHom₂ _ _ fun n => by omega

/-- There is no 2-cell of `Cat` from `n ↦ 2 n + k + 1` to `n ↦ 2 n + k`. -/
theorem isEmpty_intDouble_succ_hom (k : ℤ) : IsEmpty (intDouble (k + 1) ⟶ intDouble k) := by
  refine ⟨fun η => ?_⟩
  have h : 2 * (0 : ℤ) + (k + 1) ≤ 2 * 0 + k := objMap_le_of_hom₂ η 0
  omega

/-! ### The natural numbers: a chain of adjoints which ends on the right -/

/-- The maps of the chain on `ℕ`.  For `m = 2 j` the map fixes the numbers below `j` and adds
one to the others; for `m = 2 j + 1` it fixes the numbers up to `j` and subtracts one from the
others.  So `natShiftFun 0` is the successor and `natShiftFun 1` is the predecessor. -/
def natShiftFun (m n : ℕ) : ℕ :=
  if m % 2 = 0 then (if n < m / 2 then n else n + 1) else if n ≤ m / 2 then n else n - 1

/-- `natShiftFun 0` is the successor. -/
theorem natShiftFun_zero (n : ℕ) : natShiftFun 0 n = n + 1 := by
  simp [natShiftFun]

/-- `natShiftFun 1` is the predecessor. -/
theorem natShiftFun_one (n : ℕ) : natShiftFun 1 n = n - 1 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [natShiftFun, h]
  · have h1 : ¬ n ≤ 0 := by omega
    simp [natShiftFun, h1]

/-- Each map of the chain is left adjoint to the one before it. -/
theorem galoisConnection_natShiftFun (m : ℕ) :
    GaloisConnection (natShiftFun (m + 1)) (natShiftFun m) := by
  intro a b
  unfold natShiftFun
  split_ifs <;> omega

/-- The 1-cell `natShiftFun m` of `Cat` from the ordered set `ℕ` to itself. -/
def natShift (m : ℕ) : Cat.of ℕ ⟶ Cat.of ℕ :=
  monotoneHom (galoisConnection_natShiftFun m).monotone_u

/-- The adjunction `natShift (m + 1) ⊣ natShift m`. -/
def natShiftAdjunction (m : ℕ) : Bicategory.Adjunction (natShift (m + 1)) (natShift m) :=
  adjunctionOfGaloisConnection (galoisConnection_natShiftFun m)

/-- The class of the 1-cells `natShift m` of `Cat`. -/
inductive IsNatChain : ∀ ⦃x y : Cat.{0, 0}⦄, (x ⟶ y) → Prop
  | mk (m : ℕ) : IsNatChain (natShift m)

/-- Every 1-cell of the chain on `ℕ` has a left adjoint in the chain. -/
theorem IsNatChain.exists_leftAdjoint ⦃x y : Cat.{0, 0}⦄ (g : x ⟶ y) (h : IsNatChain g) :
    ∃ l : y ⟶ x, IsNatChain l ∧ Nonempty (Bicategory.Adjunction l g) := by
  cases h with
  | mk m => exact ⟨natShift (m + 1), .mk _, ⟨natShiftAdjunction m⟩⟩

/-- The successor `natShift 0` has no right adjoint. -/
theorem isEmpty_adjunction_natShift_zero (G : Cat.of ℕ ⟶ Cat.of ℕ) :
    IsEmpty (Bicategory.Adjunction (natShift 0) G) := by
  refine ⟨fun adj => ?_⟩
  have h : objMap (natShift 0) 0 ≤ 0 :=
    (galoisConnection_of_adjunction adj 0 0).2 (Nat.zero_le _)
  have h1 : objMap (natShift 0) 0 = 1 := natShiftFun_zero 0
  rw [h1] at h
  exact absurd h (by decide)

/-- A right adjoint of the predecessor `natShift 1` has no right adjoint. -/
theorem isEmpty_adjunction_of_adjunction_natShift_one {G H : Cat.of ℕ ⟶ Cat.of ℕ}
    (adj : Bicategory.Adjunction (natShift 1) G) : IsEmpty (Bicategory.Adjunction G H) := by
  refine ⟨fun adj' => ?_⟩
  have h1 : objMap (natShift 1) 1 = 0 := natShiftFun_one 1
  have h2 : 1 ≤ objMap G 0 := (galoisConnection_of_adjunction adj 1 0).1 (le_of_eq h1)
  have h3 : objMap G 0 ≤ 0 := (galoisConnection_of_adjunction adj' 0 0).2 (Nat.zero_le _)
  exact absurd (h2.trans h3) (by decide)

end CategoryTheory.Cat
