import Canon.NumberTheory.Automorphic.FunctionField.LFunction
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# The Euler product over one point with trivial eigenvalues

For one closed point of degree one, where all eigenvalues are `1`, the L-function of two collections
of `k` and `l` eigenvalues is `(1 - t)^{-kl}`.
-/

namespace ComplementaryLemmas

open PowerSeries

/-- `L(Γ¹, Γ², t) = (1 - t)^{-(m + 1)} = ∑ₙ C(m + n, m) tⁿ` for one point of degree one with `k` and `l`
eigenvalues equal to `1`, `k l = m + 1`. -/
theorem satakeLFunction_point {k l m : ℕ} (h : k * l = m + 1) :
    satakeLFunction (fun _ : Unit => 1) (fun _ => Multiset.replicate k (1 : ℂ))
      (fun _ => Multiset.replicate l 1) = mk fun n => ((m + n).choose m : ℂ) := by
  have hP : (((Multiset.replicate k (1 : ℂ)) ×ˢ (Multiset.replicate l (1 : ℂ))).map fun p =>
      (1 : Polynomial ℂ) - Polynomial.C (p.1 * p.2) * Polynomial.X).prod =
      (1 - Polynomial.X) ^ (m + 1) := by
    rw [← h, ← Multiset.prod_replicate]
    congr 1
    refine Multiset.eq_replicate.2 ⟨by simp, fun b hb => ?_⟩
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hb
    obtain ⟨h1, h2⟩ := Multiset.mem_product.1 hp
    rw [Multiset.eq_of_mem_replicate h1, Multiset.eq_of_mem_replicate h2, mul_one, map_one, one_mul]
  have hinv : (((1 - Polynomial.X) ^ (m + 1) : Polynomial ℂ) : PowerSeries ℂ)⁻¹ =
      mk fun n => ((m + n).choose m : ℂ) := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp), ← mk_one_pow_eq_mk_choose_add]
    have hc : (((1 - Polynomial.X) ^ (m + 1) : Polynomial ℂ) : PowerSeries ℂ) = (1 - X) ^ (m + 1) := by
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_pow, map_sub, map_one,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    rw [hc, ← mul_pow, mk_one_mul_one_sub_eq_one, one_pow]
  ext N
  rw [satakeLFunction, eulerProduct, coeff_mk]
  by_cases hN : 1 ≤ N
  · rw [show {x : Unit | 1 ≤ N} = Set.univ by ext; simp [hN], finprod_mem_univ, finprod_unique,
      Polynomial.expand_one, hP, hinv]
  · obtain rfl : N = 0 := by omega
    rw [show {x : Unit | 1 ≤ 0} = ∅ by ext; simp, finprod_mem_empty]
    simp

end ComplementaryLemmas
