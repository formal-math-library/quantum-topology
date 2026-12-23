import Canon.BMW.MinusTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Consequences of the rules of the Markov trace on the Birman–Wenzl–Murakami algebras

What the rules of `BWMAlgebra.IsMarkovTrace` give: the value on scalars and on the inverse of a
crossing, invariance under the standard maps, the Markov property for the last crossing and the
last cup over a cap, and the value on every element of the algebra on at most two strands, so
that two Markov traces agree there.
-/

namespace BWMAlgebra

section rules

variable {K : Type*} [Field K] {r q : Kˣ}
  {tr tr' : ∀ n : ℕ, BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) n →ₗ[K] K}

/-- A Markov trace is the identity on scalars. -/
theorem IsMarkovTrace.map_algebraMap (h : IsMarkovTrace r q tr) (n : ℕ) (c : K) :
    tr n (algebraMap K (BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) n) c) = c := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h.map_one, smul_eq_mul, mul_one]

/-- A Markov trace does not change under the standard map of the tower. -/
theorem IsMarkovTrace.map_incl (h : IsMarkovTrace r q tr) (n : ℕ)
    (A : BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) (n + 1)) :
    tr (n + 2) (incl r (loopValue (r : K) q) ((q : K)⁻¹ - q) (Nat.le_succ (n + 1)) A) =
      tr (n + 1) A := by
  have hi1 : incl r (loopValue (r : K) q) ((q : K)⁻¹ - q) (Nat.le_succ (n + 1)) 1 = 1 :=
    _root_.map_one _
  have h1 := h.map_mul_mul n A 1 1 (Or.inr (Or.inr rfl))
  rw [hi1] at h1
  simpa only [mul_one, h.map_one] using h1

/-- The Markov property for the last crossing: `tr (A T) = tr A * (r / d)`. -/
theorem IsMarkovTrace.map_incl_mul_g (h : IsMarkovTrace r q tr) (n : ℕ)
    (A : BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) (n + 1)) :
    tr (n + 2) (incl r (loopValue (r : K) q) ((q : K)⁻¹ - q) (Nat.le_succ (n + 1)) A *
        (g (n := n + 2) r (loopValue (r : K) q) ((q : K)⁻¹ - q) (Fin.last n) :
          BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) (n + 2))) =
      tr (n + 1) A * ((r : K) / loopValue (r : K) q) := by
  have hi1 : incl r (loopValue (r : K) q) ((q : K)⁻¹ - q) (Nat.le_succ (n + 1)) 1 = 1 :=
    _root_.map_one _
  have h1 := h.map_mul_mul n A 1 _ (Or.inl rfl)
  rw [hi1] at h1
  simpa only [mul_one, h.map_g] using h1

/-- The Markov property for the last cup over a cap: `tr (A E) = tr A * (1 / d)`. -/
theorem IsMarkovTrace.map_incl_mul_e (h : IsMarkovTrace r q tr) (n : ℕ)
    (A : BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) (n + 1)) :
    tr (n + 2) (incl r (loopValue (r : K) q) ((q : K)⁻¹ - q) (Nat.le_succ (n + 1)) A *
        e (n := n + 2) r (loopValue (r : K) q) ((q : K)⁻¹ - q) (Fin.last n)) =
      tr (n + 1) A * (1 / loopValue (r : K) q) := by
  have hi1 : incl r (loopValue (r : K) q) ((q : K)⁻¹ - q) (Nat.le_succ (n + 1)) 1 = 1 :=
    _root_.map_one _
  have h1 := h.map_mul_mul n A 1 _ (Or.inr (Or.inl rfl))
  rw [hi1] at h1
  simpa only [mul_one, h.map_e] using h1

/-- The value of a Markov trace on the inverse of a crossing is `r⁻¹ / d`, when `q - q⁻¹` and
`d` are not zero. -/
theorem IsMarkovTrace.map_g_inv (h : IsMarkovTrace r q tr) (hq : (q : K) - (q : K)⁻¹ ≠ 0)
    (hd : loopValue (r : K) q ≠ 0) (n : ℕ) (i : Fin (n - 1)) :
    tr n (((g r (loopValue (r : K) q) ((q : K)⁻¹ - q) i)⁻¹ :
      (BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) n)ˣ) :
      BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) n) =
      (r : K)⁻¹ / loopValue (r : K) q := by
  rw [g_inv_eq, map_sub, map_smul, map_sub, h.map_g, h.map_e, h.map_one, smul_eq_mul]
  have h1 : loopValue (r : K) q - 1 = ((r : K) - (r : K)⁻¹) / ((q : K) - (q : K)⁻¹) := by
    unfold loopValue
    ring
  have h2 : ((q : K) - (q : K)⁻¹) * (loopValue (r : K) q - 1) = (r : K) - (r : K)⁻¹ := by
    rw [h1, mul_div_cancel₀ _ hq]
  have e1 : (r : K) / loopValue (r : K) q - ((q : K)⁻¹ - q) * (1 / loopValue (r : K) q - 1) =
      ((r : K) - ((q : K)⁻¹ - q) * (1 - loopValue (r : K) q)) / loopValue (r : K) q := by
    field_simp
  rw [e1, div_left_inj' hd]
  linear_combination (-1 : K) * h2

/-- The value of a Markov trace on the algebra on two strands. -/
theorem IsMarkovTrace.apply_two (h : IsMarkovTrace r q tr) (i : Fin (2 - 1)) (a b c : K) :
    tr 2 (a • (1 : BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) 2) +
        b • (g r (loopValue (r : K) q) ((q : K)⁻¹ - q) i :
          BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) 2) +
        c • e r (loopValue (r : K) q) ((q : K)⁻¹ - q) i) =
      a + b * ((r : K) / loopValue (r : K) q) + c * (1 / loopValue (r : K) q) := by
  rw [map_add, map_add, map_smul, map_smul, map_smul, h.map_one, h.map_g, h.map_e, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, mul_one]

/-- Two Markov traces agree on the algebras on at most two strands. -/
theorem IsMarkovTrace.eq_of_le_two (h : IsMarkovTrace r q tr) (h' : IsMarkovTrace r q tr')
    {n : ℕ} (hn : n ≤ 2) : tr n = tr' n := by
  refine LinearMap.ext fun x => ?_
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · obtain ⟨c, rfl⟩ := algebraMap_surjective_of_le_one r (loopValue (r : K) q)
      ((q : K)⁻¹ - q) (Nat.lt_succ_iff.1 h1) x
    rw [h.map_algebraMap, h'.map_algebraMap]
  · obtain rfl : n = 2 := le_antisymm hn h2
    obtain ⟨a, b, c, rfl⟩ := exists_eq_of_two r (loopValue (r : K) q) ((q : K)⁻¹ - q)
      ⟨0, by norm_num⟩ x
    rw [h.apply_two, h'.apply_two]

end rules

end BWMAlgebra
