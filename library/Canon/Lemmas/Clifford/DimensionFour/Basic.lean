/-
Supertraces on algebras with a Clifford family of four generators.
-/
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# Supertraces in Clifford dimension four

Let `γ` be a family of elements of a real algebra, of square `-1` and pairwise anticommuting.  The
products of at most `k` of them with elements that commute with all of them span the `k`th step
of the Clifford filtration.  A linear map `τ` with `τ (γ a * x) = -τ (x * γ a)` vanishes in
dimension four up to degree three, and on a product of two elements of degree two it sees only
the wedge product of their coefficients.
-/

open Finset

noncomputable section

namespace CliffordFour

variable {A : Type*} [Ring A] [Algebra ℝ A] {ι : Type*}

/-- The generators square to `-1` and anticommute pairwise. -/
structure IsCliffordFamily (γ : ι → A) : Prop where
  /-- Each generator has square `-1`. -/
  sq : ∀ a, γ a * γ a = -1
  /-- Two different generators anticommute. -/
  anticomm : ∀ {a b}, a ≠ b → γ a * γ b = -(γ b * γ a)

/-- The product of the generators indexed by a list. -/
def word (γ : ι → A) (l : List ι) : A := (l.map γ).prod

/-- The elements that commute with every generator. -/
def coefficients (γ : ι → A) : Subalgebra ℝ A := Subalgebra.centralizer ℝ (Set.range γ)

/-- An element is a coefficient when it commutes with every generator. -/
theorem mem_coefficients {γ : ι → A} {x : A} :
    x ∈ coefficients γ ↔ ∀ a, γ a * x = x * γ a := by
  simp [coefficients, Subalgebra.mem_centralizer_iff]

/-- A coefficient passes a generator. -/
theorem commute_of_mem {γ : ι → A} {x : A} (hx : x ∈ coefficients γ) (a : ι) :
    Commute x (γ a) :=
  (mem_coefficients.1 hx a).symm

/-- A coefficient passes a word. -/
theorem commute_word {γ : ι → A} {x : A} (hx : x ∈ coefficients γ) (l : List ι) :
    Commute x (word γ l) :=
  Commute.list_prod_right (l.map γ) x fun y hy => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hy
    exact commute_of_mem hx a

/-- The Clifford filtration: the span of words of length at most `k` times coefficients. -/
def filtration (γ : ι → A) (k : ℕ) : Submodule ℝ A :=
  Submodule.span ℝ {y | ∃ l x, l.length ≤ k ∧ x ∈ coefficients γ ∧ word γ l * x = y}

/-- A word times a coefficient lies in the step of its length. -/
theorem word_mul_mem_filtration {γ : ι → A} {k : ℕ} {l : List ι} {x : A} (hl : l.length ≤ k)
    (hx : x ∈ coefficients γ) : word γ l * x ∈ filtration γ k :=
  Submodule.subset_span ⟨l, x, hl, hx, rfl⟩

/-- Coefficients have degree zero. -/
theorem mem_filtration_zero {γ : ι → A} {x : A} (hx : x ∈ coefficients γ) :
    x ∈ filtration γ 0 := by
  simpa [word] using word_mul_mem_filtration (l := []) le_rfl hx

/-- The unit has degree zero. -/
theorem one_mem_filtration (γ : ι → A) : (1 : A) ∈ filtration γ 0 :=
  mem_filtration_zero (one_mem _)

/-- The filtration increases. -/
theorem filtration_mono (γ : ι → A) : Monotone (filtration γ) := fun _ _ h =>
  Submodule.span_mono fun _ ⟨l, x, hl, hx, e⟩ => ⟨l, x, hl.trans h, hx, e⟩

/-- The filtration is multiplicative. -/
theorem mul_mem_filtration {γ : ι → A} {i j : ℕ} {x y : A} (hx : x ∈ filtration γ i)
    (hy : y ∈ filtration γ j) : x * y ∈ filtration γ (i + j) := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x x' _ _ hx hx' => simpa [add_mul] using add_mem hx hx'
  | smul r x _ hx => simpa using Submodule.smul_mem _ r hx
  | mem x hx =>
    obtain ⟨l, c, hl, hc, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | zero => simp
    | add y y' _ _ hy hy' => simpa [mul_add] using add_mem hy hy'
    | smul r y _ hy => simpa using Submodule.smul_mem _ r hy
    | mem y hy =>
      obtain ⟨l', c', hl', hc', rfl⟩ := hy
      have e : word γ l * c * (word γ l' * c') = word γ (l ++ l') * (c * c') := by
        rw [show word γ (l ++ l') = word γ l * word γ l' by simp [word],
          mul_assoc, ← mul_assoc c, (commute_word hc l').eq, mul_assoc, mul_assoc]
      rw [e]
      exact word_mul_mem_filtration (by simp; omega) (mul_mem hc hc')

variable [DecidableEq ι]

omit [Algebra ℝ A] in
/-- A generator passes a word with one sign for each other letter. -/
theorem IsCliffordFamily.mul_word {γ : ι → A} (hγ : IsCliffordFamily γ) (b : ι) (l : List ι) :
    γ b * word γ l = (-1 : A) ^ l.countP (fun a => a != b) * (word γ l * γ b) := by
  induction l with
  | nil => simp [word]
  | cons a l ih =>
    have e : word γ (a :: l) = γ a * word γ l := by simp [word]
    have hc : Commute (γ a) ((-1 : A) ^ l.countP fun c => c != b) :=
      (Commute.neg_one_right (γ a)).pow_right _
    rcases eq_or_ne a b with rfl | hab
    · rw [List.countP_cons_of_neg (by simp), e]
      conv_lhs => rw [ih, ← mul_assoc, hc.eq]
      simp only [mul_assoc]
    · rw [List.countP_cons_of_pos (by simp [hab]), e, ← mul_assoc, hγ.anticomm hab.symm,
        neg_mul, mul_assoc, ih, ← mul_assoc, hc.eq, pow_succ]
      simp [mul_assoc]

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- A supertrace changes sign when a generator is moved cyclically. -/
def IsSupertrace (γ : ι → A) (τ : A →ₗ[ℝ] M) : Prop :=
  ∀ a x, τ (γ a * x) = -τ (x * γ a)

/-- A supertrace vanishes on a word that commutes with some generator, times a coefficient. -/
theorem IsSupertrace.word_mul_eq_zero {γ : ι → A} {τ : A →ₗ[ℝ] M} (hγ : IsCliffordFamily γ)
    (hτ : IsSupertrace γ τ) {l : List ι} {b : ι} (hb : Even (l.countP fun a => a != b)) {x : A}
    (hx : x ∈ coefficients γ) : τ (word γ l * x) = 0 := by
  have hc : γ b * (word γ l * x) = word γ l * x * γ b := by
    rw [← mul_assoc, hγ.mul_word b l, hb.neg_one_pow, one_mul, mul_assoc, mul_assoc,
      (commute_of_mem hx b).eq]
  have h := hτ b (γ b * (word γ l * x))
  rw [mul_assoc, ← hc, ← mul_assoc, hγ.sq, neg_one_mul, map_neg, neg_neg] at h
  exact (smul_eq_zero.1 (show (2 : ℝ) • τ (word γ l * x) = 0 by
    rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 h.symm)).resolve_left two_ne_zero

section Four

variable {γ : Fin 4 → A} {τ : A →ₗ[ℝ] M}

/-- In dimension four a word of at most three letters commutes with some generator. -/
theorem exists_even_countP {l : List (Fin 4)} (hl : l.length ≤ 3) :
    ∃ b, Even (l.countP fun a => a != b) := by
  simp only [Nat.even_iff]
  match l, hl with
  | [], _ => simp
  | [a], _ => revert a; decide
  | [a, c], _ => revert a c; decide
  | [a, c, e], _ => revert a c e; decide
  | _ :: _ :: _ :: _ :: _, h => simp at h

/-- **In dimension four a supertrace vanishes up to degree three.** -/
theorem IsSupertrace.eq_zero_of_mem (hγ : IsCliffordFamily γ) (hτ : IsSupertrace γ τ) {y : A}
    (hy : y ∈ filtration γ 3) : τ y = 0 := by
  induction hy using Submodule.span_induction with
  | zero => simp
  | add x x' _ _ hx hx' => simp [hx, hx']
  | smul r x _ hx => simp [hx]
  | mem x hx =>
    obtain ⟨l, c, hl, hc, rfl⟩ := hx
    obtain ⟨b, hb⟩ := exists_even_countP hl
    exact hτ.word_mul_eq_zero hγ hb hc

/-- The product of the four generators in their order. -/
def volume (γ : Fin 4 → A) : A := γ 0 * (γ 1 * (γ 2 * γ 3))

/-- The element of degree two with coefficients `F a b` at `γ a γ b`, `a < b`. -/
def twoForm (γ : Fin 4 → A) (F : Fin 4 → Fin 4 → A) : A :=
  γ 0 * γ 1 * F 0 1 + γ 0 * γ 2 * F 0 2 + γ 0 * γ 3 * F 0 3 + γ 1 * γ 2 * F 1 2
    + γ 1 * γ 3 * F 1 3 + γ 2 * γ 3 * F 2 3

/-- The coefficient of the volume in the wedge product of two two-forms. -/
def wedge {T : Type*} [Ring T] (F G : Fin 4 → Fin 4 → T) : T :=
  F 0 1 * G 2 3 - F 0 2 * G 1 3 + F 0 3 * G 1 2 + F 1 2 * G 0 3 - F 1 3 * G 0 2 + F 2 3 * G 0 1

/-- An element of degree two written as a sum over all pairs. -/
theorem IsCliffordFamily.twoForm_eq_sum (hγ : IsCliffordFamily γ) {F : Fin 4 → Fin 4 → A}
    (hF : ∀ a b, F b a = -F a b) :
    twoForm γ F = (2⁻¹ : ℝ) • ∑ a, ∑ b, γ a * γ b * F a b := by
  have hd : ∀ a, F a a = 0 := fun a =>
    (smul_eq_zero.1 (show (2 : ℝ) • F a a = 0 by
      rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 (hF a a))).resolve_left two_ne_zero
  have hs : ∀ a b, a ≠ b → γ b * γ a * F b a = γ a * γ b * F a b := by
    intro a b h
    rw [hγ.anticomm h.symm, hF a b, neg_mul_neg]
  simp only [Fin.sum_univ_four, hd, mul_zero, hs 0 1 (by decide), hs 0 2 (by decide),
    hs 0 3 (by decide), hs 1 2 (by decide), hs 1 3 (by decide), hs 2 3 (by decide), twoForm]
  module

/-- A two-form with coefficient entries has degree two. -/
theorem twoForm_mem_filtration {F : Fin 4 → Fin 4 → A} (hF : ∀ a b, F a b ∈ coefficients γ) :
    twoForm γ F ∈ filtration γ 2 := by
  have h : ∀ a b, γ a * γ b * F a b ∈ filtration γ 2 := fun a b => by
    simpa [word] using word_mul_mem_filtration (γ := γ) (l := [a, b]) le_rfl (hF a b)
  exact add_mem (add_mem (add_mem (add_mem (add_mem (h 0 1) (h 0 2)) (h 0 3)) (h 1 2)) (h 1 3))
    (h 2 3)

/-- The supertrace of a product of two pairs with a common letter vanishes. -/
theorem IsSupertrace.pair_mul_pair_eq_zero (hγ : IsCliffordFamily γ) (hτ : IsSupertrace γ τ)
    {a b c d : Fin 4} (h : ∃ e, [a, b, c, d].countP (fun k => k != e) % 2 = 0) {x y : A}
    (hx : x ∈ coefficients γ) (hy : y ∈ coefficients γ) :
    τ (γ a * γ b * x * (γ c * γ d * y)) = 0 := by
  obtain ⟨e, he⟩ := h
  have := hτ.word_mul_eq_zero hγ (l := [a, b, c, d]) (Nat.even_iff.2 he) (mul_mem hx hy)
  simpa [word, mul_assoc, (commute_of_mem hx _).left_comm] using this

omit [Algebra ℝ A] in
/-- The product of two pairs of generators with different letters is plus or minus the volume. -/
theorem IsCliffordFamily.pair_mul_pair (hγ : IsCliffordFamily γ) :
    γ 0 * γ 2 * (γ 1 * γ 3) = -volume γ ∧ γ 0 * γ 3 * (γ 1 * γ 2) = volume γ ∧
      γ 1 * γ 2 * (γ 0 * γ 3) = volume γ ∧ γ 1 * γ 3 * (γ 0 * γ 2) = -volume γ ∧
        γ 2 * γ 3 * (γ 0 * γ 1) = volume γ := by
  have h : ∀ {a b : Fin 4}, b < a → ∀ z, γ a * (γ b * z) = -(γ b * (γ a * z)) := by
    intro a b hab z
    rw [← mul_assoc, hγ.anticomm hab.ne', neg_mul, mul_assoc]
  have h' : ∀ {a b : Fin 4}, b < a → γ a * γ b = -(γ b * γ a) :=
    fun hab => hγ.anticomm hab.ne'
  simp (discharger := decide) [volume, mul_assoc, h, h']

/-- **The supertrace of a product of two elements of degree two is that of their wedge.** -/
theorem IsSupertrace.twoForm_mul_twoForm (hγ : IsCliffordFamily γ) (hτ : IsSupertrace γ τ)
    {F G : Fin 4 → Fin 4 → A} (hF : ∀ a b, F a b ∈ coefficients γ)
    (hG : ∀ a b, G a b ∈ coefficients γ) :
    τ (twoForm γ F * twoForm γ G) = τ (volume γ * wedge F G) := by
  obtain ⟨h02, h03, h12, h13, h23⟩ := hγ.pair_mul_pair
  have key : ∀ a b c d (i j k l : Fin 4), γ a * γ b * F i j * (γ c * γ d * G k l)
      = γ a * γ b * (γ c * γ d) * (F i j * G k l) := fun a b c d i j k l => by
    simp only [mul_assoc, (commute_of_mem (hF i j) _).left_comm]
  have h01 : γ 0 * γ 1 * (γ 2 * γ 3) = volume γ := mul_assoc _ _ _
  simp only [twoForm, add_mul, mul_add, map_add]
  simp (discharger := first | decide | apply hF | apply hG) only [hτ.pair_mul_pair_eq_zero hγ]
  simp only [key, h01, h02, h03, h12, h13, h23, wedge, neg_mul, map_neg, map_sub, map_add,
    mul_add, mul_sub, zero_add, add_zero]
  abel

end Four

end CliffordFour
