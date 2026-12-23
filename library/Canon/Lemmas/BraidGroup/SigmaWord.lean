import Canon.Topology.Knot.Braid.Word
import Canon.Topology.Knot.Braid.Permutation
import Mathlib.Algebra.Group.Int.TypeTags

/-!
Elementary facts on words in the Artin generators of `BraidGroup n`: the exponent sum
homomorphism to `ℤ`, the braid of a concatenated or inverted word, and the braid of a word that
uses a single positive letter. They serve tests of notions defined through `BraidGroup.ofWord`.
-/

namespace BraidGroup.SigmaWord

/-- Sending every Artin generator to `1 ∈ ℤ` respects every relator of `B_n`. -/
theorem exponentSum_respects (n : ℕ) : ∀ r ∈ (CoxeterMatrix.A (n - 1)).braidRelationsSet,
    FreeGroup.lift (fun _ : Fin (n - 1) => Multiplicative.ofAdd (1 : ℤ)) r = 1 := by
  rintro _ ⟨⟨i, j⟩, rfl⟩
  simp only [Function.uncurry_apply_pair, CoxeterMatrix.braidRelation, map_mul, map_inv,
    map_list_prod, List.map_map, Function.comp_def, FreeGroup.lift_apply_of, List.map_const',
    List.prod_replicate, CoxeterSystem.length_alternatingWord, (CoxeterMatrix.A _).symmetric i j,
    mul_inv_cancel]

/-- The exponent sum `B_n → ℤ`, the homomorphism sending every `σ_i` to `1`. -/
def exponentSum (n : ℕ) : BraidGroup n →* Multiplicative ℤ :=
  PresentedGroup.toGroup (exponentSum_respects n)

/-- The exponent sum of a generator is `1`. -/
theorem exponentSum_sigma {n : ℕ} (i : Fin (n - 1)) :
    exponentSum n (sigma i) = Multiplicative.ofAdd 1 :=
  PresentedGroup.toGroup.of (exponentSum_respects n)

/-- The braid of the empty word is trivial. -/
theorem ofWord_nil (n : ℕ) : ofWord n [] = 1 := rfl

/-- The braid of a word beginning with a letter is the letter's generator, or its inverse,
times the braid of the rest. -/
theorem ofWord_cons (n : ℕ) (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) :
    ofWord n (a :: w) = (if a.2 then sigma a.1 else (sigma a.1)⁻¹) * ofWord n w := by
  simp only [ofWord, List.map_cons, List.prod_cons]

/-- The braid of a concatenation of words is the product of their braids. -/
theorem ofWord_append (n : ℕ) (v w : List (Fin (n - 1) × Bool)) :
    ofWord n (v ++ w) = ofWord n v * ofWord n w := by
  simp only [ofWord, List.map_append, List.prod_append]

/-- The formal inverse of a word: the letters in reverse order, each with opposite exponent. -/
def invWord {n : ℕ} (w : List (Fin (n - 1) × Bool)) : List (Fin (n - 1) × Bool) :=
  (w.map fun a => (a.1, !a.2)).reverse

/-- The braid of the formal inverse of a word is the inverse braid. -/
theorem ofWord_invWord (n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    ofWord n (invWord w) = (ofWord n w)⁻¹ := by
  induction w with
  | nil => simp [invWord, ofWord]
  | cons a w ih =>
    have h : invWord (a :: w) = invWord w ++ [(a.1, !a.2)] := by
      simp [invWord]
    rw [h, ofWord_append, ih, ofWord_cons, ofWord_cons, ofWord_nil, mul_one, mul_inv_rev]
    rcases a with ⟨i, b⟩
    cases b <;> simp

/-- A letter lies in the formal inverse of a word exactly when the letter with opposite
exponent lies in the word. -/
theorem mem_invWord {n : ℕ} (w : List (Fin (n - 1) × Bool)) (i : Fin (n - 1)) (b : Bool) :
    (i, b) ∈ invWord w ↔ (i, !b) ∈ w := by
  simp only [invWord, List.mem_reverse, List.mem_map, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨j, c, hc, rfl, rfl⟩
    simpa using hc
  · intro h
    exact ⟨i, !b, h, rfl, by simp⟩

/-- A word all of whose letters are the positive letter `σ_i` represents the power of `σ_i`
whose exponent is the length of the word. -/
theorem ofWord_eq_pow_of_forall_eq (n : ℕ) (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool))
    (h : ∀ a ∈ w, a = (i, true)) : ofWord n w = sigma i ^ w.length := by
  induction w with
  | nil => simp [ofWord]
  | cons a w ih =>
    rw [ofWord_cons, ih fun b hb => h b (List.mem_cons_of_mem _ hb),
      h a List.mem_cons_self, List.length_cons, pow_succ']
    simp

/-- A word all of whose letters are the negative letter `σ_i⁻¹` represents the power of
`σ_i⁻¹` whose exponent is the length of the word. -/
theorem ofWord_eq_inv_pow_of_forall_eq (n : ℕ) (i : Fin (n - 1))
    (w : List (Fin (n - 1) × Bool)) (h : ∀ a ∈ w, a = (i, false)) :
    ofWord n w = (sigma i)⁻¹ ^ w.length := by
  induction w with
  | nil => simp [ofWord]
  | cons a w ih =>
    rw [ofWord_cons, ih fun b hb => h b (List.mem_cons_of_mem _ hb),
      h a List.mem_cons_self, List.length_cons, pow_succ']
    simp

/-- The exponent sum of a positive power of a generator is the exponent. -/
theorem toAdd_exponentSum_sigma_pow {n : ℕ} (i : Fin (n - 1)) (k : ℕ) :
    Multiplicative.toAdd (exponentSum n (sigma i ^ k)) = k := by
  simp [map_pow, exponentSum_sigma]

/-- The exponent sum of an integer power of a generator is the exponent. -/
theorem toAdd_exponentSum_sigma_zpow {n : ℕ} (i : Fin (n - 1)) (k : ℤ) :
    Multiplicative.toAdd (exponentSum n (sigma i ^ k)) = k := by
  simp [map_zpow, exponentSum_sigma]

/-- The permutation of the generator `σ_i` is the transposition of the strands `i`, `i + 1`. -/
theorem toPerm_sigma {n : ℕ} (i : Fin (n - 1)) :
    toPerm n (sigma i) = Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, by omega⟩ :=
  PresentedGroup.toGroup.of _

/-- In `B_3` the two Artin generators are different braids: their permutations differ. -/
theorem sigma_zero_ne_sigma_one : (sigma 0 : BraidGroup 3) ≠ sigma 1 := by
  intro h
  have h2 := congrArg (fun b => toPerm 3 b 0) h
  simp only [toPerm_sigma] at h2
  revert h2
  decide

end BraidGroup.SigmaWord
