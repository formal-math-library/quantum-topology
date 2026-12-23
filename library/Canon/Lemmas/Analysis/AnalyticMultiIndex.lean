import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Analytic functions of several variables and multi-indices

An analytic function of several complex variables is, near the origin, the sum of a power series
in the monomials of its variables.

## Main results

* `AnalyticAt.exists_hasSum_prod_pow`
-/

open Filter
open scoped Topology

/-- The number of times that each variable occurs in a word. -/
private def wordCount {n : ℕ} (x : Σ k, Fin k → Fin n) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j => x.2 j = i).card

private theorem prod_apply_word {n : ℕ} (x : Σ k, Fin k → Fin n) (η : Fin n → ℂ) :
    ∏ j, η (x.2 j) = ∏ i, η i ^ wordCount x i := by
  rw [← Finset.prod_fiberwise (s := Finset.univ) (g := x.2)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [wordCount, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]

/-- Near the origin an analytic function of several complex variables is the sum of a power
series in the monomials. -/
theorem AnalyticAt.exists_hasSum_prod_pow {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ c : (Fin n → ℕ) → ℂ, ∀ᶠ η in 𝓝 (0 : Fin n → ℂ),
      HasSum (fun e => c e * ∏ i, η i ^ e i) (f η) := by
  obtain ⟨p, r, hp⟩ := hf
  let u (x : Σ k, Fin k → Fin n) : ℂ := p x.1 fun j => Pi.single (x.2 j) 1
  have hu (x) : ‖u x‖ ≤ ‖p x.1‖ :=
    ((p x.1).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun j _ => by simp [Pi.norm_single]))
  have hlim : Tendsto (fun η : Fin n → ℂ => ∑ i, ‖η i‖₊) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun η : Fin n → ℂ => ∑ i, ‖η i‖₊).tendsto' _ _ (by simp)
  refine ⟨fun e => ∑' x : wordCount ⁻¹' {e}, u x, ?_⟩
  filter_upwards [hp.eventually_hasSum,
    (ENNReal.tendsto_coe.2 hlim).eventually_lt_const (hp.r_pos.trans_le hp.r_le)] with η hη hr
  rw [zero_add] at hη
  have hF : Summable fun x : Σ k, Fin k → Fin n => u x * ∏ j, η (x.2 j) := by
    refine Summable.of_norm_bounded (g := fun x => ‖p x.1‖ * ∏ j, ‖η (x.2 j)‖) ?_ fun x => ?_
    · refine (summable_sigma_of_nonneg fun x => by positivity).2 ⟨fun k => .of_finite, ?_⟩
      refine (p.summable_norm_mul_pow hr).congr fun k => ?_
      simp only [tsum_fintype, NNReal.coe_sum, coe_nnnorm, Fintype.sum_pow, Finset.mul_sum]
    · rw [norm_mul, norm_prod]
      exact mul_le_mul_of_nonneg_right (hu x) (by positivity)
  have hsum : HasSum (fun x : Σ k, Fin k → Fin n => u x * ∏ j, η (x.2 j)) (f η) := by
    convert! hF.hasSum
    refine hη.unique ?_
    convert! hF.hasSum.sigma fun k => hasSum_fintype _ using 2 with k
    have he : η = ∑ i, η i • (Pi.single i 1 : Fin n → ℂ) := by
      simp [← Pi.single_smul, Finset.univ_sum_single]
    calc p k (fun _ => η) = p k fun _ => ∑ i, η i • (Pi.single i 1 : Fin n → ℂ) := by rw [← he]
      _ = ∑ c : Fin k → Fin n, p k fun j => η (c j) • (Pi.single (c j) 1 : Fin n → ℂ) :=
        (p k).map_sum _
      _ = _ := Finset.sum_congr rfl fun c _ => by
        rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]
  refine ((Equiv.sigmaFiberEquiv wordCount).hasSum_iff.2 hsum).sigma fun e => ?_
  have he (x : {x : Σ k, Fin k → Fin n // wordCount x = e}) :
      u x * ∏ j, η (x.1.2 j) = u x * ∏ i, η i ^ e i := by rw [prod_apply_word, x.2]
  have h := (hF.subtype {x | wordCount x = e}).hasSum
  simp only [Function.comp_def] at h
  convert! h using 1
  exact tsum_mul_right.symm.trans (tsum_congr fun x => (he x).symm)
