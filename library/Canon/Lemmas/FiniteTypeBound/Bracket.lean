/-
Iterated commutators and products of them.
-/
import Mathlib.Algebra.Free
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Tactic.Ring

/-!
# Products of iterated commutators

A binary tree with letters at its leaves is read as an iterated commutator in any ring in which
the letters are given values. A list of such trees is read as the product of their commutators.
The universal value is the polynomial in non-commuting letters, an element of the monoid algebra
of words, which is a combination of rearrangements of all the letters.
-/

noncomputable section

namespace FiniteTypeBound

variable {A B : Type*} [Ring A] [Ring B]

/-- The letters at the leaves of a bracket tree, from left to right. -/
def leaves {α : Type*} : FreeMagma α → List α
  | .of a => [a]
  | .mul x y => leaves x ++ leaves y

/-- The letters at the leaves of a list of bracket trees, from left to right. -/
def allLeaves {α : Type*} (L : List (FreeMagma α)) : List α :=
  (L.map leaves).flatten

/-- A tree is a bracket when it is not a single letter. -/
def IsBracket {α : Type*} : FreeMagma α → Prop
  | .of _ => False
  | .mul _ _ => True

/-- The iterated commutator of a bracket tree in the values `ev` of its letters. -/
def bracketEval {α : Type*} (ev : α → A) : FreeMagma α → A
  | .of a => ev a
  | .mul x y => bracketEval ev x * bracketEval ev y - bracketEval ev y * bracketEval ev x

/-- The product of the iterated commutators of a list of bracket trees. -/
def slotsEval {α : Type*} (ev : α → A) (L : List (FreeMagma α)) : A :=
  (L.map (bracketEval ev)).prod

/-- A ring homomorphism commutes with the iterated commutators. -/
theorem map_bracketEval {α F : Type*} [FunLike F A B] [RingHomClass F A B] (φ : F) (ev : α → A) :
    ∀ T : FreeMagma α, φ (bracketEval ev T) = bracketEval (fun a => φ (ev a)) T
  | .of _ => rfl
  | .mul x y => by
    simp only [bracketEval, map_sub, map_mul, map_bracketEval φ ev x, map_bracketEval φ ev y]

/-- A ring homomorphism commutes with the products of iterated commutators. -/
theorem map_slotsEval {α F : Type*} [FunLike F A B] [RingHomClass F A B] (φ : F) (ev : α → A)
    (L : List (FreeMagma α)) : φ (slotsEval ev L) = slotsEval (fun a => φ (ev a)) L := by
  simp only [slotsEval, map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun T _ => map_bracketEval φ ev T

/-- An element that commutes with all the letters of a tree commutes with its commutator. -/
theorem commute_bracketEval {α : Type*} (ev : α → A) (z : A) :
    ∀ T : FreeMagma α, (∀ a ∈ leaves T, Commute z (ev a)) → Commute z (bracketEval ev T)
  | .of a, h => h a (by simp [leaves])
  | .mul x y, h => by
    have hx := commute_bracketEval ev z x fun a ha => h a (by simp [leaves, ha])
    have hy := commute_bracketEval ev z y fun a ha => h a (by simp [leaves, ha])
    exact (hx.mul_right hy).sub_right (hy.mul_right hx)

/-- If the letters fall into two classes of which each commutes with the other, the commutator of
a tree with letters of both classes is zero. -/
theorem bracketEval_eq_zero_of_mixed {α : Type*} (ev : α → A) (p : α → Prop)
    (hp : ∀ a b, p a → ¬ p b → Commute (ev a) (ev b)) :
    ∀ T : FreeMagma α, (∃ a ∈ leaves T, p a) → (∃ b ∈ leaves T, ¬ p b) → bracketEval ev T = 0
  | .of a, h₁, h₂ => by
    simp only [leaves, List.mem_singleton, exists_eq_left] at h₁ h₂
    exact absurd h₁ h₂
  | .mul x y, h₁, h₂ => by
    by_cases hx₁ : ∃ a ∈ leaves x, p a
    · by_cases hx₂ : ∃ b ∈ leaves x, ¬ p b
      · simp [bracketEval, bracketEval_eq_zero_of_mixed ev p hp x hx₁ hx₂]
      · by_cases hy₁ : ∃ a ∈ leaves y, p a
        · have hy₂ : ∃ b ∈ leaves y, ¬ p b := by
            obtain ⟨b, hb, hpb⟩ := h₂
            rcases List.mem_append.mp hb with hb | hb
            · exact absurd ⟨b, hb, hpb⟩ hx₂
            · exact ⟨b, hb, hpb⟩
          simp [bracketEval, bracketEval_eq_zero_of_mixed ev p hp y hy₁ hy₂]
        · push Not at hx₂ hy₁
          have : Commute (bracketEval ev x) (bracketEval ev y) :=
            commute_bracketEval ev _ y fun b hb =>
              (commute_bracketEval ev _ x fun a ha => (hp a b (hx₂ a ha) (hy₁ b hb)).symm).symm
          simp [bracketEval, this.eq]
    · by_cases hy₂ : ∃ b ∈ leaves y, ¬ p b
      · have hy₁ : ∃ a ∈ leaves y, p a := by
          obtain ⟨a, ha, hpa⟩ := h₁
          rcases List.mem_append.mp ha with ha | ha
          · exact absurd ⟨a, ha, hpa⟩ hx₁
          · exact ⟨a, ha, hpa⟩
        simp [bracketEval, bracketEval_eq_zero_of_mixed ev p hp y hy₁ hy₂]
      · push Not at hx₁ hy₂
        have : Commute (bracketEval ev x) (bracketEval ev y) :=
          commute_bracketEval ev _ y fun b hb =>
            (commute_bracketEval ev _ x fun a ha => hp b a (hy₂ b hb) (hx₁ a ha)).symm
        simp [bracketEval, this.eq]

/-- If one letter of a bracket has the value `1`, its commutator is zero. -/
theorem bracketEval_eq_zero_of_eq_one {α : Type*} (ev : α → A) :
    ∀ T : FreeMagma α, IsBracket T → (∃ a ∈ leaves T, ev a = 1) → bracketEval ev T = 0
  | .of _, h, _ => h.elim
  | .mul x y, _, ⟨a, ha, h1⟩ => by
    rcases List.mem_append.mp ha with ha | ha
    · cases x with
      | of c =>
        simp only [leaves, List.mem_singleton] at ha
        subst ha
        simp [bracketEval, h1]
      | mul x₁ x₂ =>
        have h0 := bracketEval_eq_zero_of_eq_one ev (.mul x₁ x₂) trivial ⟨a, ha, h1⟩
        rw [bracketEval, h0, zero_mul, mul_zero, sub_zero]
    · cases y with
      | of c =>
        simp only [leaves, List.mem_singleton] at ha
        subst ha
        simp [bracketEval, h1]
      | mul y₁ y₂ =>
        have h0 := bracketEval_eq_zero_of_eq_one ev (.mul y₁ y₂) trivial ⟨a, ha, h1⟩
        rw [bracketEval, h0, zero_mul, mul_zero, sub_zero]

/-- The product of a list of commutators is zero when one of them is. -/
theorem slotsEval_eq_zero {α : Type*} (ev : α → A) {L : List (FreeMagma α)} {T : FreeMagma α}
    (hT : T ∈ L) (h : bracketEval ev T = 0) : slotsEval ev L = 0 := by
  induction L with
  | nil => simp at hT
  | cons U L ih =>
    rw [slotsEval, List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hT with rfl | hT
    · rw [h, zero_mul]
    · rw [show (L.map (bracketEval ev)).prod = slotsEval ev L from rfl, ih hT, mul_zero]

/-! ### The polynomial in non-commuting letters -/

variable {α : Type*}

/-- The rational polynomials in non-commuting letters of a type. -/
abbrev WordAlgebra (α : Type*) : Type _ := MonoidAlgebra ℚ (FreeMonoid α)

/-- A letter as a polynomial in non-commuting letters. -/
def letterVal (a : α) : WordAlgebra α := MonoidAlgebra.single (FreeMonoid.of a) 1

/-- The polynomial in non-commuting letters of a list of bracket trees. -/
def slotsPoly (L : List (FreeMagma α)) : WordAlgebra α := slotsEval letterVal L

/-- The span of the words that are rearrangements of the word `l`. -/
def permSpan (l : List α) : Submodule ℚ (WordAlgebra α) :=
  Submodule.span ℚ {x | ∃ u : FreeMonoid α, u.toList.Perm l ∧ x = MonoidAlgebra.single u 1}

/-- Products of rearrangements are rearrangements of the concatenation. -/
theorem mul_mem_permSpan {l l' : List α} {x y : WordAlgebra α} (hx : x ∈ permSpan l)
    (hy : y ∈ permSpan l') : x * y ∈ permSpan (l ++ l') := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨u, hu, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨v, hv, rfl⟩
      refine Submodule.subset_span ⟨u * v, ?_, by simp⟩
      rw [FreeMonoid.toList_mul]
      exact hu.append hv
    · simp
    · intro a b _ _ ha hb
      rw [mul_add]
      exact add_mem ha hb
    · intro c a _ ha
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c ha
  · simp
  · intro a b _ _ ha hb
    rw [add_mul]
    exact add_mem ha hb
  · intro c a _ ha
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c ha

/-- Rearrangements of a word depend on its letters alone. -/
theorem permSpan_mono {l l' : List α} (h : l.Perm l') : permSpan l ≤ permSpan l' :=
  Submodule.span_mono fun _ ⟨u, hu, hx⟩ => ⟨u, hu.trans h, hx⟩

/-- The commutator of a tree is a combination of rearrangements of its leaves. -/
theorem bracketEval_mem_permSpan :
    ∀ T : FreeMagma α, bracketEval letterVal T ∈ permSpan (leaves T)
  | .of a => Submodule.subset_span ⟨FreeMonoid.of a, by simp [leaves], rfl⟩
  | .mul x y =>
    sub_mem (mul_mem_permSpan (bracketEval_mem_permSpan x) (bracketEval_mem_permSpan y))
      (permSpan_mono List.perm_append_comm
        (mul_mem_permSpan (bracketEval_mem_permSpan y) (bracketEval_mem_permSpan x)))

/-- The polynomial of a list of trees is a combination of rearrangements of all its leaves. -/
theorem slotsPoly_mem_permSpan (L : List (FreeMagma α)) :
    slotsPoly L ∈ permSpan (allLeaves L) := by
  induction L with
  | nil => exact Submodule.subset_span ⟨1, by simp [allLeaves], by simp [slotsPoly, slotsEval,
      MonoidAlgebra.one_def]⟩
  | cons T L ih =>
    simpa [slotsPoly, slotsEval, allLeaves] using mul_mem_permSpan (bracketEval_mem_permSpan T) ih

/-- Two linear maps that agree on all rearrangements of the leaves agree on the polynomial of a
list of bracket trees. -/
theorem eq_on_slotsPoly {M : Type*} [AddCommGroup M] [Module ℚ M] {f g : WordAlgebra α →ₗ[ℚ] M}
    {L : List (FreeMagma α)}
    (h : ∀ u : FreeMonoid α, u.toList.Perm (allLeaves L) →
      f (MonoidAlgebra.single u 1) = g (MonoidAlgebra.single u 1)) :
    f (slotsPoly L) = g (slotsPoly L) :=
  LinearMap.eqOn_span (R := ℚ) (by rintro _ ⟨u, hu, rfl⟩; exact h u hu) (slotsPoly_mem_permSpan L)

/-- The homomorphism from polynomials in non-commuting letters that gives the letters the values
`ev`. -/
def evalWords [Algebra ℚ A] (ev : α → A) : WordAlgebra α →ₐ[ℚ] A :=
  MonoidAlgebra.lift ℚ A (FreeMonoid α) (FreeMonoid.lift ev)

/-- The value of a word. -/
theorem evalWords_single [Algebra ℚ A] (ev : α → A) (u : FreeMonoid α) :
    evalWords ev (MonoidAlgebra.single u 1) = (u.toList.map ev).prod := by
  rw [evalWords, MonoidAlgebra.lift_single, one_smul, FreeMonoid.lift_apply]

/-- The value of the polynomial of a list of trees is the product of their commutators. -/
theorem evalWords_slotsPoly [Algebra ℚ A] (ev : α → A) (L : List (FreeMagma α)) :
    evalWords ev (slotsPoly L) = slotsEval ev L := by
  rw [slotsPoly, map_slotsEval]
  congr 1
  funext a
  rw [letterVal, evalWords_single]
  simp

end FiniteTypeBound

end
