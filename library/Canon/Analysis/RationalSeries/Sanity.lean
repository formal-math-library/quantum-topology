/-
Tests of the poles and values of rational functions given by their expansions at infinity.
-/
import Canon.Analysis.RationalSeries
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecificLimits.Normed
import Canon.Lemmas.FurtherNotions.MathlibLinks.RationalExpansion

/-!
# Tests of rational functions given by their expansions at infinity

The value does not depend on the polynomial used; `v/(u - a)` and `1/(u - a)²` have their single
pole and their values, and the series of the first converges to it for large `u`; the zero series
has no pole and a series that is not rational has every number as a pole.
`1/(u - a) + 1/(u - b)` has exactly the poles `a` and `b`; a sum has no pole outside the poles of
its terms, and a series of coordinate vectors has the poles of its coordinates.  A sequence with a
number that is no pole belongs to an element of Mathlib's field of rational functions.
-/

namespace RationalSeries.Sanity

open Polynomial LinearRecurrence

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {c : ℕ → V} {u : ℂ}

/-- The numerator is additive in the polynomial. -/
theorem numerator_add (g h : ℂ[X]) :
    numerator c (g + h) u = numerator c g u + numerator c h u := by
  unfold numerator
  rw [sum_add_index]
  · simp
  · intro n a b
    rw [add_smul]

/-- The numerator is linear in scalar multiples of the polynomial. -/
theorem numerator_C_mul (a : ℂ) (g : ℂ[X]) :
    numerator c (C a * g) u = a • numerator c g u := by
  unfold numerator
  rw [← smul_eq_C_mul, sum_smul_index _ _ _ fun k => by simp, Polynomial.sum, Polynomial.sum,
    Finset.smul_sum]
  simp only [mul_smul]

/-- The numerator of `g X` is that of `g` times `u`, plus the value of `g` on the sequence. -/
theorem numerator_mul_X (g : ℂ[X]) :
    numerator c (g * X) u = u • numerator c g u + starProd g c := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    have hs : starProd (p + q) c = starProd p c + starProd q c := by
      unfold starProd
      rw [sum_add_index]
      · simp
      · intro n a b
        rw [add_smul]
    rw [add_mul, numerator_add, hp, hq, numerator_add, hs, smul_add]
    abel
  | monomial k a =>
    rw [monomial_mul_X]
    unfold numerator starProd
    rw [sum_monomial_index _ _ (by simp), sum_monomial_index _ _ (by simp),
      sum_monomial_index _ _ (by simp), Finset.sum_range_succ, smul_add, Finset.smul_sum,
      Finset.smul_sum, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun r hr => ?_
      have hr' := Finset.mem_range.1 hr
      rw [show k + 1 - 1 - r = (k - 1 - r) + 1 by omega, pow_succ', mul_smul,
        smul_comm u a]
    · simp

/-- A multiple of a generating polynomial has that multiple of the numerator. -/
theorem numerator_mul {g : ℂ[X]} (hg : IsGeneratingPoly g c) (p : ℂ[X]) :
    numerator c (p * g) u = p.eval u • numerator c g u := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_mul, numerator_add, hp, hq, eval_add, add_smul]
  | monomial k a =>
    have key : numerator c (X ^ k * g) u = u ^ k • numerator c g u := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show X ^ (k + 1) * g = X ^ k * g * X by ring, numerator_mul_X, ih, hg k, add_zero,
          smul_smul, pow_succ']
    rw [← C_mul_X_pow_eq_monomial, mul_assoc, numerator_C_mul, key, smul_smul]
    simp

/-- The value is read with any generating polynomial that does not vanish at the point. -/
theorem value_eq {g : ℂ[X]} (hg : IsGeneratingPoly g c) (h0 : g.eval u ≠ 0) :
    value c u = (g.eval u)⁻¹ • numerator c g u := by
  have h : ∃ g : ℂ[X], IsGeneratingPoly g c ∧ g.eval u ≠ 0 := ⟨g, hg, h0⟩
  rw [value, dif_pos h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  generalize h.choose = e at h1 h2 ⊢
  have hkey : g.eval u • numerator c e u = e.eval u • numerator c g u := by
    rw [← numerator_mul h1 g, ← numerator_mul hg e, mul_comm]
  rw [inv_smul_eq_iff₀ h2, smul_comm, eq_inv_smul_iff₀ h0]
  exact hkey

/-- The value at a pole is `0`. -/
theorem value_of_mem_poles (h : u ∈ poles c) : value c u = 0 :=
  dif_neg fun ⟨g, hg, h0⟩ => h0 (h g hg)

/-- `X - a` generates the geometric sequence `a ^ r v`. -/
theorem isGeneratingPoly_geometric (a : ℂ) (v : V) :
    IsGeneratingPoly (X - C a) fun r : ℕ => a ^ r • v := by
  intro i
  rw [show X ^ i * (X - C a) = monomial (i + 1) 1 + monomial i (-a) by
    rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, map_one, map_neg]; ring, starProd,
    sum_add_index _ _ _ (by simp) (fun n x y => add_smul x y _),
    sum_monomial_index _ _ (by simp), sum_monomial_index _ _ (by simp), smul_smul, smul_smul,
    ← add_smul]
  convert zero_smul ℂ v using 2
  ring

/-- The value of a polynomial on the sequence `a ^ r v` is its value at `a` times `v`. -/
theorem starProd_geometric (a : ℂ) (v : V) (g : ℂ[X]) :
    starProd g (fun r : ℕ => a ^ r • v) = g.eval a • v := by
  rw [starProd, eval_eq_sum, Polynomial.sum, Polynomial.sum, Finset.sum_smul]
  simp only [smul_smul]

/-- Example: `∑ r, a ^ r v u^(-r-1) = v / (u - a)` has the single pole `a`. -/
theorem poles_geometric (a : ℂ) {v : V} (hv : v ≠ 0) :
    poles (fun r : ℕ => a ^ r • v) = {a} := by
  ext b
  constructor
  · intro h
    have := h _ (isGeneratingPoly_geometric a v)
    rwa [eval_sub, eval_X, eval_C, sub_eq_zero] at this
  · rintro rfl g hg
    have := hg 0
    rw [pow_zero, one_mul, starProd_geometric] at this
    exact (smul_eq_zero.1 this).resolve_right hv

/-- The pole `0` occurs: the series `v u⁻¹`. -/
theorem poles_single {v : V} (hv : v ≠ 0) : poles (fun r : ℕ => (0 : ℂ) ^ r • v) = {0} :=
  poles_geometric 0 hv

/-- Example: the value of `∑ r, a ^ r v u^(-r-1)` at `u ≠ a` is `v / (u - a)`. -/
theorem value_geometric (a : ℂ) (v : V) (h : u ≠ a) :
    value (fun r : ℕ => a ^ r • v) u = (u - a)⁻¹ • v := by
  rw [value_eq (isGeneratingPoly_geometric a v) (by simpa [sub_eq_zero] using h)]
  have hn : numerator (fun r : ℕ => a ^ r • v) (X - C a) u = v := by
    rw [numerator, show X - C a = monomial 1 1 + monomial 0 (-a) by
      simp [monomial_zero_left, monomial_one_one_eq_X, sub_eq_add_neg],
      sum_add_index _ _ _ (by simp) (fun n x y => add_smul x y _),
      sum_monomial_index _ _ (by simp), sum_monomial_index _ _ (by simp)]
    simp
  rw [hn, eval_sub, eval_X, eval_C]

/-- For `|u| > |a|` the series converges to the value. -/
theorem hasSum_geometric (a : ℂ) (h : ‖a‖ < ‖u‖) :
    HasSum (fun r : ℕ => a ^ r * u⁻¹ ^ (r + 1)) (value (fun r : ℕ => a ^ r • (1 : ℂ)) u) := by
  have hu : u ≠ 0 := norm_pos_iff.1 (lt_of_le_of_lt (norm_nonneg a) h)
  have hne : u ≠ a := fun e => (lt_irrefl ‖a‖) (e ▸ h)
  rw [value_geometric a (1 : ℂ) hne, smul_eq_mul, mul_one]
  have hlt : ‖a * u⁻¹‖ < 1 := by
    rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_lt_one (lt_of_le_of_lt (norm_nonneg a) h)]
    exact h
  have hsum := (hasSum_geometric_of_norm_lt_one hlt).mul_right u⁻¹
  have e : (1 - a * u⁻¹)⁻¹ * u⁻¹ = (u - a)⁻¹ := by
    rw [← mul_inv, sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hu, mul_one]
  rw [e] at hsum
  refine hsum.congr_fun fun r => ?_
  rw [mul_pow, mul_assoc, ← pow_succ]

/-- The zero series has no pole. -/
theorem poles_zero : poles (fun _ : ℕ => (0 : V)) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun a h => ?_
  have := h 1 fun i => by simp [starProd, Polynomial.sum]
  simp at this

/-- The value of the zero series is `0`. -/
theorem value_zero : value (fun _ : ℕ => (0 : V)) u = 0 := by
  rw [value_eq (g := 1) (fun i => by simp [starProd, Polynomial.sum]) (by simp)]
  simp [numerator, Polynomial.sum]

/-- A double pole: `(X - a) ^ 2` generates `r a^(r-1)`, the series of `1/(u - a)²`. -/
theorem isGeneratingPoly_double (a : ℂ) :
    IsGeneratingPoly ((X - C a) ^ 2) fun r : ℕ => (r : ℂ) * a ^ (r - 1) := by
  intro i
  rw [show X ^ i * (X - C a) ^ 2 =
      monomial (i + 2) 1 + monomial (i + 1) (-(2 * a)) + monomial i (a ^ 2) by
    rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, map_one,
      map_neg, map_mul, map_ofNat, map_pow]
    ring, starProd]
  rw [sum_add_index _ _ _ (by simp) (fun n x y => add_smul x y _),
    sum_add_index _ _ _ (by simp) (fun n x y => add_smul x y _),
    sum_monomial_index _ _ (by simp), sum_monomial_index _ _ (by simp),
    sum_monomial_index _ _ (by simp)]
  simp only [smul_eq_mul, Nat.add_sub_cancel, show i + 2 - 1 = i + 1 by omega]
  rcases i with _ | i
  · simp
  · simp only [Nat.add_sub_cancel]
    push_cast
    ring

/-- Example: the series of `1/(u - a)²` has the single pole `a`, of order two. -/
theorem value_double (a : ℂ) (h : u ≠ a) :
    value (fun r : ℕ => (r : ℂ) * a ^ (r - 1)) u = ((u - a) ^ 2)⁻¹ := by
  rw [value_eq (isGeneratingPoly_double a) (by simpa [sub_eq_zero] using h)]
  have hn : numerator (fun r : ℕ => (r : ℂ) * a ^ (r - 1)) ((X - C a) ^ 2) u = 1 := by
    rw [numerator, show (X - C a) ^ 2 =
        monomial 2 1 + monomial 1 (-(2 * a)) + monomial 0 (a ^ 2) by
      rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
        map_one, map_neg, map_mul, map_ofNat, map_pow]
      ring,
      sum_add_index _ _ _ (by simp) (fun n x y => add_smul x y _),
      sum_add_index _ _ _ (by simp) (fun n x y => add_smul x y _),
      sum_monomial_index _ _ (by simp), sum_monomial_index _ _ (by simp),
      sum_monomial_index _ _ (by simp)]
    simp [Finset.sum_range_succ]
  rw [hn, eval_pow, eval_sub, eval_X, eval_C, smul_eq_mul, mul_one]

/-- A series that is not rational: coefficients that are linearly independent. -/
theorem poles_basis : poles (fun r : ℕ => (Finsupp.single r 1 : ℕ →₀ ℂ)) = Set.univ := by
  refine Set.eq_univ_iff_forall.2 fun a g hg => ?_
  have h := hg 0
  rw [pow_zero, one_mul, starProd, Polynomial.sum] at h
  have hg0 : g = 0 := by
    ext n
    by_cases hn : n ∈ g.support
    · have := congrArg (fun f : ℕ →₀ ℂ => f n) h
      simpa [Finsupp.finsetSum_apply, Finsupp.single_apply, hn] using this
    · simpa using notMem_support_iff.1 hn
  rw [hg0, eval_zero]

/-- The value of a polynomial on the sequence `a ^ r + b ^ r` is the sum of its values at `a`
and at `b`. -/
theorem starProd_pow_add_pow (a b : ℂ) (g : ℂ[X]) :
    starProd g (fun r : ℕ => a ^ r + b ^ r) = g.eval a + g.eval b := by
  rw [starProd, eval_eq_sum, eval_eq_sum, Polynomial.sum, Polynomial.sum, Polynomial.sum,
    ← Finset.sum_add_distrib]
  simp [mul_add]

/-- Example: the series of `1/(u - a) + 1/(u - b)` has exactly the poles `a` and `b`. -/
theorem poles_pow_add_pow {a b : ℂ} (h : a ≠ b) :
    poles (fun r : ℕ => a ^ r + b ^ r) = {a, b} := by
  ext x
  constructor
  · intro hx
    have := hx ((X - C a) * (X - C b)) fun i => by
      rw [starProd_pow_add_pow]
      simp
    simpa [sub_eq_zero] using this
  · intro hx g hg
    have h0 := hg 0
    have h1 := hg 1
    rw [starProd_pow_add_pow] at h0 h1
    simp only [pow_zero, one_mul, pow_one, eval_mul, eval_X] at h0 h1
    have ha : g.eval a = 0 :=
      (mul_eq_zero.1 (show (a - b) * g.eval a = 0 by linear_combination h1 - b * h0)).resolve_left
        (sub_ne_zero.2 h)
    rcases hx with rfl | rfl
    · exact ha
    · linear_combination h0 - ha

/-- The value of a polynomial on a sequence is additive in the polynomial. -/
theorem starProd_add_left (g h : ℂ[X]) : starProd (g + h) c = starProd g c + starProd h c :=
  sum_add_index _ _ _ (by simp) fun _ x y => add_smul x y _

/-- A multiple of a generating polynomial is one. -/
theorem isGeneratingPoly_mul_left {g : ℂ[X]} (hg : IsGeneratingPoly g c) (p : ℂ[X]) :
    IsGeneratingPoly (p * g) c := by
  intro i
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_mul, mul_add, starProd_add_left, hp, hq, add_zero]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, show X ^ i * (C a * X ^ k * g) = C a * (X ^ (i + k) * g) by
      ring]
    have h := hg (i + k)
    unfold starProd at h ⊢
    rw [← smul_eq_C_mul, sum_smul_index _ _ _ fun n => by simp]
    rw [Polynomial.sum] at h ⊢
    simp only [mul_smul, ← Finset.smul_sum, h, smul_zero]

/-- A sum has no pole outside the poles of its terms. -/
theorem poles_add_subset (c d : ℕ → V) :
    poles (fun r => c r + d r) ⊆ poles c ∪ poles d := by
  intro a ha
  by_contra hcon
  simp only [poles, Set.mem_union, Set.mem_ofPred_eq, not_or, not_forall] at hcon
  obtain ⟨⟨g, hg, hga⟩, h, hh, hha⟩ := hcon
  refine mul_ne_zero hga hha ?_
  rw [← eval_mul]
  refine ha _ fun i => ?_
  have h1 := isGeneratingPoly_mul_left hg h i
  have h2 := isGeneratingPoly_mul_left hh g i
  rw [mul_comm h g] at h1
  unfold starProd Polynomial.sum at h1 h2 ⊢
  simp only [smul_add, Finset.sum_add_distrib, h1, h2, add_zero]

/-- The poles of a series of coordinate vectors are those of its coordinates. -/
theorem poles_pi {ι : Type*} [Fintype ι] (c : ℕ → ι → ℂ) :
    poles c = ⋃ k, poles fun r => c r k := by
  have key : ∀ (g : ℂ[X]), IsGeneratingPoly g c ↔
      ∀ k, IsGeneratingPoly g fun r => c r k := fun g => by
    simp only [IsGeneratingPoly, funext_iff, Pi.zero_apply]
    rw [forall_comm]
    simp [starProd, Polynomial.sum, Finset.sum_apply]
  ext a
  simp only [Set.mem_iUnion]
  constructor
  · intro ha
    by_contra hcon
    simp only [poles, Set.mem_ofPred_eq, not_exists, not_forall] at hcon
    choose g hg hga using hcon
    refine ((Finset.prod_ne_zero_iff (s := Finset.univ)).2 fun k _ => hga k)
      ((eval_prod Finset.univ g a).symm.trans (ha _ ((key _).2 fun k => ?_)))
    classical
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
    exact isGeneratingPoly_mul_left (hg k) _
  · rintro ⟨k, hk⟩ g hg
    exact hk g ((key g).1 hg k)

/-- A sequence for which some number is no pole belongs to an element of Mathlib's field of rational
functions: the values are the same, and the poles are the zeros of the denominator. -/
theorem exists_ratFunc {c : ℕ → ℂ} (h : poles c ≠ Set.univ) :
    ∃ f : RatFunc ℂ, poles c = {a | f.denom.eval a = 0} ∧
      ∀ u, value c u = f.eval (RingHom.id ℂ) u :=
  have ⟨f, hf⟩ := FurtherNotions.exists_isExpansion h
  ⟨f, hf.poles_eq, hf.value_eq⟩

end RationalSeries.Sanity
