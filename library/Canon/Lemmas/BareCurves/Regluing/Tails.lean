/-
Lemmas only: Laurent tails of functions off a small disc.
-/
import Canon.Lemmas.BareCurves.Node.RealSeries

/-!
# Laurent tails of functions off a small disc

A small function `k` on the unit disc, with `k 0 = 0`, gives the function `k (r / s)` off a small
disc.  This is a small Laurent tail.

## Main result

* `BareCurves.exists_forall_tail_eq`: the tail.
-/

open Metric
open scoped ComplexConjugate

noncomputable section

namespace BareCurves

open Series

/-- **Functions off a small disc have small tails**, and real ones have real tails. -/
theorem exists_forall_tail_eq : ∃ K > 0, ∀ (r δ : ℝ) (k : ℂ → ℂ), 0 < r → r ≤ 1 / 8 →
    DifferentiableOn ℂ k (ball 0 1) → k 0 = 0 → (∀ u, ‖u‖ ≤ 1 / 2 → ‖k u‖ ≤ δ) →
      ∃ f : Series × Series, ‖f‖ ≤ K * δ ∧
        (∀ s, 1 / 2 ≤ ‖s‖ → f.1.outer s + Complex.I * f.2.outer s = k (r / s)) ∧
        ((∀ u, r < ‖u‖ → ‖u‖ < 1 → k (conj u) = conj (k u)) → f.2 = 0) := by
  classical
  obtain ⟨K, hK, h⟩ := exists_forall_inner_eq
  refine ⟨K, hK, fun r δ k hr hr8 hk hk0 hkδ => ?_⟩
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hkδ 0 (by simp))
  have hn (u : ℂ) : ‖2 * r * u‖ = 2 * r * ‖u‖ := by
    rw [norm_mul, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hmaps {u : ℂ} (hu : u ∈ ball (0 : ℂ) 2) : 2 * r * u ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff] at hu ⊢
    rw [hn]
    nlinarith
  -- the function at infinity
  let g (u : ℂ) : ℂ := 2 * r * dslope k 0 (2 * r * u)
  have hg (u : ℂ) : u * g u = k (2 * r * u) := by
    have h1 := sub_smul_dslope k 0 (2 * r * u)
    rw [hk0, sub_zero, sub_zero, smul_eq_mul] at h1
    rw [← h1]
    ring
  have hgd {u : ℂ} (hu : u ∈ ball (0 : ℂ) 2) : DifferentiableAt ℂ g u := by
    have h1 : DifferentiableAt ℂ (dslope k 0) (2 * r * u) :=
      ((Complex.differentiableOn_dslope (ball_mem_nhds 0 one_pos)).2 hk).differentiableAt
        (isOpen_ball.mem_nhds (hmaps hu))
    exact (h1.comp u (by fun_prop)).const_mul _
  have hgδ {u : ℂ} (hu : ‖u‖ = 5 / 4) : ‖g u‖ ≤ δ := by
    have h1 := congrArg norm (hg u)
    rw [norm_mul, hu] at h1
    have h2 := hkδ (2 * r * u) (by rw [hn, hu]; linarith)
    linarith [norm_nonneg (g u)]
  have hc {u : ℂ} (hu : ‖u‖ = 5 / 4) : ‖conj u‖ = 5 / 4 := (Complex.norm_conj u).trans hu
  have hb {u : ℂ} (hu : u ∈ ball (0 : ℂ) 2) : conj u ∈ ball (0 : ℂ) 2 := by
    rwa [mem_ball_zero_iff, Complex.norm_conj, ← mem_ball_zero_iff]
  have hgc {u : ℂ} (hu : u ∈ ball (0 : ℂ) 2) :
      DifferentiableAt ℂ (fun u => conj (g (conj u))) u := by
    have h1 := (hgd (hb hu)).conj_conj
    rwa [Complex.conj_conj] at h1
  obtain ⟨a, ha, ha'⟩ := h 2 δ (fun u => (g u + conj (g (conj u))) / 2) (by norm_num)
    ⟨fun u hu => ((hgd hu).add (hgc hu)).div_const 2 |>.differentiableWithinAt, fun u _ => by
      simp [add_comm, map_ofNat]⟩ fun u hu => by
      have h1 := norm_add_le (g u) (conj (g (conj u)))
      rw [Complex.norm_conj] at h1
      rw [norm_div, Complex.norm_two]
      linarith [hgδ hu, hgδ (hc hu)]
  let δ' : ℝ := if ∀ u, ‖u‖ = 5 / 4 → conj (g (conj u)) = g u then 0 else δ
  obtain ⟨b, hb', hb''⟩ := h 2 δ' (fun u => -Complex.I * ((g u - conj (g (conj u))) / 2))
    (by norm_num) ⟨fun u hu => (((hgd hu).sub (hgc hu)).div_const 2).const_mul _
      |>.differentiableWithinAt, fun u _ => by simp [map_ofNat]; ring⟩ fun u hu => by
      have h1 := norm_sub_le (g u) (conj (g (conj u)))
      rw [Complex.norm_conj] at h1
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div, Complex.norm_two]
      by_cases h2 : ∀ u, ‖u‖ = 5 / 4 → conj (g (conj u)) = g u
      · rw [h2 u hu, sub_self, norm_zero, zero_div]
        simp only [δ', if_pos h2, le_refl]
      · simp only [δ', if_neg h2]
        linarith [hgδ hu, hgδ (hc hu)]
  have hδ' : δ' ≤ δ := by
    simp only [δ']
    split_ifs
    exacts [hδ, le_rfl]
  refine ⟨(a, b), max_le ha (hb'.trans (mul_le_mul_of_nonneg_left hδ' hK.le)), fun s hs => ?_,
    fun hs => norm_le_zero_iff.1 (hb'.trans_eq ?_)⟩
  · have h1 : ‖(2 * s)⁻¹‖ ≤ 1 := by
      rw [norm_inv, norm_mul, Complex.norm_two]
      exact inv_le_one_of_one_le₀ (by linarith)
    have hs0 : s ≠ 0 := norm_pos_iff.1 (by linarith)
    rw [outer_eq_mul_inner, outer_eq_mul_inner, ha' _ h1, hb'' _ h1]
    have h2 := hg (2 * s)⁻¹
    rw [show 2 * r * (2 * s)⁻¹ = r / s by field_simp] at h2
    rw [← h2]
    linear_combination (2 * s)⁻¹ * (conj (g (conj (2 * s)⁻¹)) - g (2 * s)⁻¹) / 2 * Complex.I_mul_I
  · have h1 : ∀ u, ‖u‖ = 5 / 4 → conj (g (conj u)) = g u := fun u hu => by
      have h2 := hs (2 * r * u) (by rw [hn, hu]; linarith) (by rw [hn, hu]; linarith)
      have hu0 : u ≠ 0 := norm_pos_iff.1 (by linarith)
      refine mul_left_cancel₀ hu0 ?_
      have h3 := congrArg conj (hg (conj u))
      rw [map_mul, Complex.conj_conj] at h3
      rw [h3, hg]
      have h4 : 2 * r * conj u = conj (2 * r * u) := by simp [map_ofNat]
      rw [h4, h2, Complex.conj_conj]
    simp only [δ', if_pos h1, mul_zero]

end BareCurves
