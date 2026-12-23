import Canon.Lemmas.Complexity.CoordinateBound
import Canon.Lemmas.Complexity.NumberField.Coordinate
import Canon.Lemmas.JonesCounting.QueryReducible

/-!
# One question whose answer is a known multiple of the number

The simplest reduction by questions to a problem with values in a field `K` with a finite basis
over `ℚ` asks one question and divides the answer by a factor computed in polynomial time.
This file states it, and bounds the length of the word of such an answer when it is a monomial
in the members of a fixed finite list times a natural number.

* `Complexity.QueryReducible.of_scaled_question`: one question `q x`, written in polynomial
  time, and a factor `c x`, computed in polynomial time, with `c x * f a = g x` for the
  instances `a` with the word `q x`, reduce `g` to `f`.
* `Complexity.exists_length_coordinateCode_prod_mul_natCast_le`: the word of the product of `L`
  members of a finite list, times a natural number below `2 ^ e`, has at most `C * (L + e + 1)`
  letters.
-/

namespace Complexity

open PCode Computability

attribute [local instance] Complexity.instPCodeMachineLetter

section Question

variable {n : ℕ} {K : Type} [Field K] [Algebra ℚ K]

/-- **One question, one factor.** Let `q x` be a word computed in polynomial time that is the
word of an instance of a problem `f` with values in a field `K` with a finite basis `b` over
`ℚ`, let `c x` be an element of `K` computed in polynomial time with `c x * f a = g x` for
every instance `a` with the word `q x`, and let the words of the values of these instances be
no longer than a polynomial in the length of `x`. Then `g` is computed by questions to `f`. -/
theorem QueryReducible.of_scaled_question (b : Module.Basis (Fin n) ℚ K) {α : Type}
    {enc : α → List Γ'} {f : α → K} {g : List Bool → ℕ} {q : List Bool → List Γ'}
    (hq : PolyTime q) (hinst : ∀ x, ∃ a, enc a = q x) {c : List Bool → K}
    (hc : FieldPolyTime b c) (B : Polynomial ℕ)
    (hlen : ∀ x a, enc a = q x → (coordinateCode b (f a)).length ≤ B.eval x.length)
    (hval : ∀ x a, enc a = q x → c x * f a = g x) :
    QueryReducible g enc (coordinateCode b) f := by
  have hcoef : FieldListPolyTime b fun x : List Bool => [c x] :=
    hc.replicate (k := fun _ => 1) (polyTime_const _)
  obtain ⟨P, hP, hP'⟩ := exists_polyTime_post_of_linear b hcoef
  refine ⟨fun x => [q x], P, B, hq.cons (polyTime_const []), hP, fun x q' hq' => ?_,
    fun x a ha => hlen x a (List.mem_singleton.1 ha), fun x l hl => ?_⟩
  · rw [List.mem_singleton] at hq'
    rw [hq']
    exact hinst x
  · obtain ⟨a, rfl⟩ : ∃ a, l = [a] := List.length_eq_one_iff.1 (by
      simpa using congrArg List.length hl)
    have ha : enc a = q x := by simpa using hl
    refine hP' x [f a] (g x) ?_
    simp [hval x a ha]

end Question

section Length

variable {n : ℕ} {K : Type*} [Field K] [Algebra ℚ K]

/-- A natural number has the numerators of `1` multiplied by it, over the same denominator. -/
theorem CoordBounded.natCast_mul {b : Module.Basis (Fin n) ℚ K} {M k A : ℕ}
    (h1 : CoordBounded b M k A (1 : K)) (m : ℕ) : CoordBounded b M k (m * A) (m : K) := by
  have h := CoordBounded.sum (S := Finset.range m) (f := fun _ => (1 : K)) fun _ _ => h1
  simpa using h

/-- **The word of a monomial times a number is short.** For a finite list `F` of elements of a
field with a finite basis `b` over `ℚ` there is a constant `C` such that the word that writes,
in the basis `b`, the product of a list of `L` members of `F` times a natural number below
`2 ^ e` has at most `C * (L + e + 1)` letters. -/
theorem exists_length_coordinateCode_prod_mul_natCast_le (b : Module.Basis (Fin n) ℚ K)
    (F : List K) :
    ∃ C : ℕ, ∀ (w : List K) (m e : ℕ), (∀ f ∈ w, f ∈ F) → m < 2 ^ e →
      (coordinateCode b (w.prod * m)).length ≤ C * (w.length + e + 1) := by
  classical
  obtain ⟨M, A, hM, hF⟩ := exists_coordBounded b
    (F.toFinset ∪ {1} ∪ Finset.univ.image fun p : Fin n × Fin n => b p.1 * b p.2)
  have hG : ∀ j l, CoordBounded b M 1 A (b j * b l) := fun j l =>
    hF _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(j, l), Finset.mem_univ _, rfl⟩))
  have h1 : CoordBounded b M 1 A (1 : K) :=
    hF _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self 1)))
  set s : ℕ := n * n * (A * A) + A + M + n * n + 1 with hs
  have hlt : ∀ t : ℕ, t ≤ s → t < 2 ^ s := fun t ht => ht.trans_lt Nat.lt_two_pow_self
  refine ⟨2 * n * (4 * s + 3), fun w m e hw hm => ?_⟩
  have hprod := CoordBounded.list_prod hG h1 w fun f hf =>
    hF f (Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.2 (hw f hf))))
  have hall := hprod.mul hG (h1.natCast_mul m)
  have hA : n * n * ((n * n * (A * A)) ^ w.length * A * (m * A) * A) <
      2 ^ (s * (2 * w.length + 4) + e) := by
    have e2 : (n * n * (A * A)) ^ w.length ≤ 2 ^ (s * w.length) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (hlt _ (by omega)).le _
    have e3 : A ≤ 2 ^ s := (hlt A (by omega)).le
    have e4 : n * n ≤ 2 ^ s := (hlt _ (by omega)).le
    calc n * n * ((n * n * (A * A)) ^ w.length * A * (m * A) * A)
        ≤ 2 ^ s * (2 ^ (s * w.length) * 2 ^ s * (m * 2 ^ s) * 2 ^ s) := by gcongr
      _ < 2 ^ s * (2 ^ (s * w.length) * 2 ^ s * (2 ^ e * 2 ^ s) * 2 ^ s) := by
          have hpos : 0 < 2 ^ s * (2 ^ (s * w.length) * 2 ^ s * 2 ^ s * 2 ^ s) := by positivity
          have e5 : 2 ^ s * (2 ^ (s * w.length) * 2 ^ s * (m * 2 ^ s) * 2 ^ s) =
              (2 ^ s * (2 ^ (s * w.length) * 2 ^ s * 2 ^ s * 2 ^ s)) * m := by ring
          have e6 : 2 ^ s * (2 ^ (s * w.length) * 2 ^ s * (2 ^ e * 2 ^ s) * 2 ^ s) =
              (2 ^ s * (2 ^ (s * w.length) * 2 ^ s * 2 ^ s * 2 ^ s)) * 2 ^ e := by ring
          rw [e5, e6]
          exact Nat.mul_lt_mul_of_pos_left hm hpos
      _ ≤ 2 ^ (s * (2 * w.length + 4) + e) := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
          exact Nat.pow_le_pow_right (by norm_num) (by nlinarith [Nat.zero_le (s * w.length)])
  have hk : M ^ (2 * w.length + 1 + 1 + 1) < 2 ^ (s * (2 * w.length + 4) + e) := by
    calc M ^ (2 * w.length + 1 + 1 + 1) ≤ (2 ^ s) ^ (2 * w.length + 1 + 1 + 1) :=
          Nat.pow_le_pow_left (hlt M (by omega)).le _
      _ < 2 ^ (s * (2 * w.length + 4) + e) := by
          rw [← pow_mul]
          refine Nat.pow_lt_pow_right (by norm_num) ?_
          have : 0 < s := by omega
          nlinarith
  refine (hall.length_coordinateCode_le hM hA hk).trans ?_
  have h2 : s * (2 * w.length + 4) + e + 3 ≤ (4 * s + 3) * (w.length + e + 1) := by
    nlinarith [Nat.zero_le (s * e), Nat.zero_le (s * w.length), Nat.zero_le e,
      Nat.zero_le w.length]
  calc 2 * n * (s * (2 * w.length + 4) + e + 3) ≤ 2 * n * ((4 * s + 3) * (w.length + e + 1)) :=
        Nat.mul_le_mul_left _ h2
    _ = 2 * n * (4 * s + 3) * (w.length + e + 1) := by ring

end Length

end Complexity
