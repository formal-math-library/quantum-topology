import Canon.Lemmas.ComplementaryLemmas.Almost.RamifiedQuadratic
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Kaehler.Basic

/-!
# The valuation ring of a ramified quadratic extension

Let `v` be a rank one valuation of a field `K` and `π` an element of `K` whose value is not the
square of a value. The quadratic extension of `K` by a square root of `π` is a field, and the ring
`quadraticIntegers v π` is the valuation ring of the extension of `v` to it. If the values of `K`
are dense and `2` is a unit of `v.integer`, the Kähler differentials of this ring over `v.integer`
are zero.
-/

open scoped NNReal

namespace ComplementaryLemmas.Almost

variable {K : Type*} [Field K] {v : Valuation K ℝ≥0} {π : K}

/-- The value of the norm of `a + b ω` is the larger one of `v (a²)` and `v (b² π)`. -/
theorem valuation_norm (hπ : ∀ x, v x ^ 2 ≠ v π) (z : QuadraticAlgebra K π 0) :
    v z.norm = max (v (z.re ^ 2)) (v (z.im ^ 2 * π)) := by
  have h : z.norm = z.re ^ 2 + -(z.im ^ 2 * π) := by
    rw [QuadraticAlgebra.norm_def]
    ring
  rcases eq_or_ne z.im 0 with h0 | h0
  · rw [h, h0, zero_pow two_ne_zero, zero_mul, map_zero, neg_zero, add_zero, max_eq_left zero_le]
  · rw [h, Valuation.map_add_of_distinct_val, Valuation.map_neg]
    rw [Valuation.map_neg, map_pow, map_mul, map_pow]
    intro h1
    refine hπ (z.re / z.im) ?_
    rw [map_div₀, div_pow, h1, mul_div_cancel_left₀]
    exact pow_ne_zero 2 ((v.ne_zero_iff).2 h0)

/-- The elements of `quadraticIntegers v π` are those with an integral norm. -/
theorem mem_quadraticIntegers_iff (hπ : ∀ x, v x ^ 2 ≠ v π) {z : QuadraticAlgebra K π 0} :
    z ∈ quadraticIntegers v π ↔ v z.norm ≤ 1 := by
  rw [valuation_norm hπ, max_le_iff, map_pow, pow_le_one_iff_of_nonneg zero_le two_ne_zero]
  rfl

/-- If `v π` is not the square of a value then `π` is not a square. -/
theorem fact_sq_ne (hπ : ∀ x, v x ^ 2 ≠ v π) : Fact (∀ r : K, r ^ 2 ≠ π + 0 * r) :=
  ⟨fun r h => hπ r (by rw [← map_pow, h, zero_mul, add_zero])⟩

/-- An element whose norm has the value `1` is a unit of the integers. -/
theorem isUnit_quadraticIntegers (hπ : ∀ x, v x ^ 2 ≠ v π) {z : quadraticIntegers v π}
    (hz : v (z : QuadraticAlgebra K π 0).norm = 1) : IsUnit z := by
  have := fact_sq_ne hπ
  have h0 : (z : QuadraticAlgebra K π 0) ≠ 0 := by
    intro h
    rw [h, QuadraticAlgebra.norm_zero, map_zero] at hz
    exact zero_ne_one hz
  have h1 := congrArg (fun z => v z.norm) (mul_inv_cancel₀ h0)
  simp only [map_mul, hz, one_mul, map_one] at h1
  exact IsUnit.of_mul_eq_one ⟨_, (mem_quadraticIntegers_iff hπ).2 h1.le⟩
    (Subtype.ext (mul_inv_cancel₀ h0))

/-- The integers of a ramified quadratic extension have no zero divisors. -/
theorem isDomain_quadraticIntegers (hπ : ∀ x, v x ^ 2 ≠ v π) :
    IsDomain (quadraticIntegers v π) :=
  have := fact_sq_ne hπ
  inferInstance

/-- The integers of a ramified quadratic extension form a valuation ring. -/
theorem valuationRing_quadraticIntegers (hπ : ∀ x, v x ^ 2 ≠ v π) :
    letI := isDomain_quadraticIntegers hπ
    ValuationRing (quadraticIntegers v π) := by
  have := fact_sq_ne hπ
  let := isDomain_quadraticIntegers hπ
  have key : ∀ a b : quadraticIntegers v π,
      v (b : QuadraticAlgebra K π 0).norm ≤ v (a : QuadraticAlgebra K π 0).norm →
        ∃ c, a * c = b := fun a b h => by
    rcases eq_or_ne (a : QuadraticAlgebra K π 0) 0 with h0 | h0
    · refine ⟨0, Subtype.ext ?_⟩
      rw [h0, QuadraticAlgebra.norm_zero, map_zero] at h
      have h1 := (v.zero_iff).1 (le_antisymm h zero_le)
      rw [QuadraticAlgebra.norm_eq_zero_iff_eq_zero] at h1
      rw [mul_zero, h1]
      rfl
    · refine ⟨⟨b / a, (mem_quadraticIntegers_iff hπ).2 ?_⟩,
        Subtype.ext (mul_div_cancel₀ (b : QuadraticAlgebra K π 0) h0)⟩
      have h1 : v (QuadraticAlgebra.norm (a : QuadraticAlgebra K π 0)) ≠ 0 := by
        rw [v.ne_zero_iff, Ne, QuadraticAlgebra.norm_eq_zero_iff_eq_zero]
        exact h0
      have h2 := congrArg (fun z => v z.norm) (div_mul_cancel₀ (b : QuadraticAlgebra K π 0) h0)
      simp only [map_mul] at h2
      rw [← mul_le_mul_iff_left₀ (zero_lt_iff.2 h1), h2, one_mul]
      exact h
  exact { cond' := fun a b => by
            rcases le_total (v (b : QuadraticAlgebra K π 0).norm)
              (v (a : QuadraticAlgebra K π 0).norm) with h | h
            · obtain ⟨c, hc⟩ := key a b h
              exact ⟨c, Or.inl hc⟩
            · obtain ⟨c, hc⟩ := key b a h
              exact ⟨c, Or.inr hc⟩ }

/-- The integers of a quadratic extension are integral over those of the base. -/
theorem isIntegral_quadraticIntegers (hπ : ∀ x, v x ^ 2 ≠ v π) :
    Algebra.IsIntegral v.integer (quadraticIntegers v π) := by
  refine ⟨fun z => ?_⟩
  have h2 : v (2 * (z : QuadraticAlgebra K π 0).re) ≤ 1 := by
    rw [two_mul]
    exact v.map_add_le z.2.1 z.2.1
  refine ⟨Polynomial.X ^ 2 - Polynomial.C ⟨_, h2⟩ * Polynomial.X +
    Polynomial.C ⟨_, (mem_quadraticIntegers_iff hπ).1 z.2⟩, ?_, ?_⟩
  · monicity!
  · rw [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Polynomial.eval₂_X]
    refine Subtype.ext (Eq.trans ?_ (QuadraticAlgebra.sq_sub_trace_smul_add_norm_eq_zero
      (z := (z : QuadraticAlgebra K π 0))))
    rw [QuadraticAlgebra.trace_def, zero_mul, add_zero, Algebra.smul_def]
    rfl

/-- The integers of a quadratic extension have finite rank over those of the base. -/
theorem rank_quadraticIntegers_lt :
    Module.rank v.integer (quadraticIntegers v π) < Cardinal.aleph0 := by
  have : IsFractionRing v.integer K := (Valuation.integer.integers v).isFractionRing
  refine (LinearMap.rank_le_of_injective (quadraticIntegers v π).val.toLinearMap
    Subtype.val_injective).trans_lt ?_
  rw [← IsLocalization.rank_eq K (nonZeroDivisors v.integer) le_rfl]
  exact Module.rank_lt_aleph0 K _

/-- If `2` is a unit, the differential of `b ω` is killed by `b ω`. -/
theorem rootMul_smul_D_rootMul (h2 : IsUnit (2 : v.integer)) (b : rootIdeal v π) :
    rootMul π b • KaehlerDifferential.D v.integer (quadraticIntegers v π) (rootMul π b) = 0 := by
  have h := congrArg (KaehlerDifferential.D v.integer (quadraticIntegers v π))
    (rootMul_mul_rootMul b b)
  rw [Derivation.leibniz, Derivation.map_algebraMap, ← two_smul v.integer] at h
  exact h2.smul_eq_zero.1 h

variable (hv : ∀ r : ℝ≥0, r < 1 → ∃ x : K, r < v x ∧ v x < 1)

include hv in
/-- If the values are dense and `2` is a unit, the differential of `b ω` is zero. -/
theorem D_rootMul (hπ : ∀ x, v x ^ 2 ≠ v π) (h2 : IsUnit (2 : v.integer)) (b : rootIdeal v π) :
    KaehlerDifferential.D v.integer (quadraticIntegers v π) (rootMul π b) = 0 := by
  rcases eq_or_ne (b : K) 0 with h0 | h0
  · rw [show b = 0 from Subtype.ext h0, map_zero, map_zero]
  have hvπ : 0 < v π := zero_lt_iff.2 ((v.ne_zero_iff).2 fun h => hπ 0 (by rw [h, map_zero]; simp))
  have hvb : 0 < v (b : K) := zero_lt_iff.2 ((v.ne_zero_iff).2 h0)
  set s := v ((b : K) ^ 2 * π) with hs
  have hs' : s = v b ^ 2 * v π := by rw [hs, map_mul, map_pow]
  have hs0 : 0 < s := hs' ▸ mul_pos (pow_pos hvb 2) hvπ
  have hs1 : s < 1 := lt_of_le_of_ne b.2 fun h => hπ (b : K)⁻¹ (by
    rw [map_inv₀, inv_pow, inv_eq_of_mul_eq_one_right (hs' ▸ h)])
  have hs2 : s < NNReal.sqrt s := (NNReal.sqrt_sq s).symm.trans_lt (NNReal.sqrt_lt_sqrt.2 (by
    rw [sq]
    exact mul_lt_of_lt_one_left hs0 hs1))
  obtain ⟨c, hc, hc'⟩ := exists_le_valuation_le hv (NNReal.sqrt_pos.2 hs0)
    (NNReal.sqrt_lt_sqrt.2 hs2)
  have hc0 : 0 < v c := (NNReal.sqrt_pos.2 hs0).trans_le hc
  have hc1 : c ≠ 0 := (v.ne_zero_iff).1 hc0.ne'
  rw [NNReal.sqrt_le_iff_le_sq] at hc
  rw [NNReal.le_sqrt_iff_sq_le, NNReal.le_sqrt_iff_sq_le, ← pow_mul] at hc'
  have hcv : v c ≤ 1 := (pow_le_one_iff_of_nonneg zero_le four_ne_zero).1 (hc'.trans hs1.le)
  have hπ0 : π ≠ 0 := (v.ne_zero_iff).1 hvπ.ne'
  let b' : rootIdeal v π := ⟨b / c, by
    rw [mem_rootIdeal, div_pow, div_mul_eq_mul_div, map_div₀, map_pow]
    exact div_le_one_of_le₀ hc zero_le⟩
  let e : rootIdeal v π := ⟨c ^ 2 / (b * π), by
    rw [mem_rootIdeal, show (c ^ 2 / (b * π)) ^ 2 * π = c ^ 4 / ((b : K) ^ 2 * π) by field_simp,
      map_div₀, map_pow]
    exact div_le_one_of_le₀ hc' zero_le⟩
  have hb : rootMul π b = (⟨c, hcv⟩ : v.integer) • rootMul π b' := by
    rw [← map_smul]
    exact congrArg _ (Subtype.ext (mul_div_cancel₀ (b : K) hc1).symm)
  have he : rootMul π e * rootMul π b' = algebraMap v.integer _ ⟨c, hcv⟩ := by
    rw [rootMul_mul_rootMul]
    refine congrArg _ (Subtype.ext ?_)
    change c ^ 2 / (b * π) * (b / c) * π = c
    field_simp
  rw [hb, Derivation.map_smul, algebra_compatible_smul (quadraticIntegers v π), ← he, mul_smul,
    rootMul_smul_D_rootMul h2]
  exact smul_zero (M := quadraticIntegers v π) (A := Ω[quadraticIntegers v π⁄v.integer]) _

include hv in
/-- If the values are dense and `2` is a unit, the differentials of the integers of a ramified
quadratic extension are zero. -/
theorem subsingleton_kaehlerDifferential (hπ : ∀ x, v x ^ 2 ≠ v π) (h2 : IsUnit (2 : v.integer)) :
    Subsingleton (Ω[quadraticIntegers v π⁄v.integer]) := by
  refine subsingleton_of_forall_eq 0 fun ω => ?_
  have h : ω ∈ Submodule.span (quadraticIntegers v π)
      (Set.range (KaehlerDifferential.D v.integer (quadraticIntegers v π))) := by
    rw [KaehlerDifferential.span_range_derivation]
    exact Submodule.mem_top
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, rfl⟩ := hx
    obtain ⟨a, b, rfl⟩ := eq_add_rootMul z
    rw [map_add, Derivation.map_algebraMap, D_rootMul hv hπ h2, add_zero]
  | zero => rfl
  | add x y _ _ hx hy => rw [hx, hy, add_zero]
  | smul a x _ hx =>
    rw [hx]
    exact smul_zero (M := quadraticIntegers v π) (A := Ω[quadraticIntegers v π⁄v.integer]) _

end ComplementaryLemmas.Almost
