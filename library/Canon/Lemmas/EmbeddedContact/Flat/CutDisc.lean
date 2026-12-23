/-
Maps that are cut off near the axis of a tube.
-/
import Canon.Lemmas.EmbeddedContact.Flat.TubeBounds

/-!
# Maps that are cut off near the axis

Let `g` be a smooth map on `ℝ × ℂ` that vanishes on the axis to the second order.  We multiply it by
a function that is zero for `‖z‖ ≤ δ` and one for `‖z‖ ≥ 2 δ`.  After a change of `g` far from the
axis the derivative of the product is at most `1 / 2`, for all small `δ`.

## Main definitions

* `EmbeddedContact.Flat.discCutoff`: the function.
* `EmbeddedContact.Flat.cutDisc g δ`: the product.

## Main result

* `EmbeddedContact.Flat.exists_norm_fderiv_cutDisc_le`: the bound for the derivative.
-/

open Topology
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Flat

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : ℝ × ℂ → V} {δ T : ℝ}

/-- A function that is zero for `‖ζ‖ ≤ 1` and one for `‖ζ‖ ^ 2 ≥ 3`. -/
def discCutoff (ζ : ℂ) : ℝ := Real.smoothTransition ((‖ζ‖ ^ 2 - 1) / 2)

theorem contDiff_discCutoff : ContDiff ℝ ∞ discCutoff :=
  Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)

theorem discCutoff_eq_zero {ζ : ℂ} (h : ‖ζ‖ ≤ 1) : discCutoff ζ = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num))
  nlinarith [norm_nonneg ζ]

theorem discCutoff_eq_one {ζ : ℂ} (h : 3 ≤ ‖ζ‖ ^ 2) : discCutoff ζ = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem cutoff_eq_cutoff_one (hδ : 0 < δ) (z : ℂ) : cutoff δ z = cutoff 1 (δ⁻¹ • z) := by
  rw [cutoff, cutoff, norm_smul, norm_inv, Real.norm_of_nonneg hδ.le]
  congr 2
  field_simp

/-- The map `g`, cut off near the axis. -/
def cutDisc (g : ℝ × ℂ → V) (δ : ℝ) (p : ℝ × ℂ) : V := discCutoff (δ⁻¹ • p.2) • g p

theorem cutDisc_eq_of_le (hδ : 0 < δ) {p : ℝ × ℂ} (hp : 3 * δ ^ 2 ≤ ‖p.2‖ ^ 2) :
    cutDisc g δ p = g p := by
  rw [cutDisc, discCutoff_eq_one, one_smul]
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hδ.le, mul_pow, inv_pow, ← div_eq_inv_mul,
    le_div_iff₀ (by positivity)]
  exact hp

theorem cutDisc_eq_zero (hδ : 0 < δ) {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ δ) : cutDisc g δ p = 0 := by
  rw [cutDisc, discCutoff_eq_zero, zero_smul]
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hδ.le, inv_mul_le_iff₀ hδ]
  linarith

theorem contDiff_cutDisc (hg : ContDiff ℝ ∞ g) (δ : ℝ) : ContDiff ℝ ∞ (cutDisc g δ) :=
  (contDiff_discCutoff.comp (by fun_prop)).smul hg

/-- The first derivatives of functions that vanish to the second order, cut off near the axis. -/
theorem eventually_norm_fderiv_smul_le {θ : ℂ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hT : 0 < T)
    (hg : ContDiff ℝ ∞ g) (hp : ∀ t z, g (t + T, z) = g (t, z)) (h0 : ∀ t, g (t, 0) = 0)
    (h1 : ∀ t, fderiv ℝ g (t, 0) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 2 * δ →
      ‖fderiv ℝ (fun q : ℝ × ℂ => θ (δ⁻¹ • q.2) • g q) p‖ ≤ ε := by
  obtain ⟨C, hC, h3⟩ := exists_norm_iteratedFDeriv_smul_le hθ hT hg hp
    (iteratedFDeriv_eq_zero_of_lt_two h0 h1) 2 1
  have h4 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), C * δ < ε :=
    eventually_lt_of_eq_zero (by fun_prop) (by simp) hε
  filter_upwards [eventually_mul_le_one two_pos, h4, self_mem_nhdsWithin] with δ hδ hδε
    (hδ0 : 0 < δ) p hp
  have h5 := h3 δ hδ0 hδ.1 hδ.2 p hp
  rw [norm_iteratedFDeriv_one, pow_one, pow_two, ← mul_assoc] at h5
  exact (le_of_mul_le_mul_right h5 hδ0).trans hδε.le

/-- A map that vanishes on the axis to the second order has a small derivative, after a change far
from the axis. -/
theorem exists_norm_fderiv_cutDisc_le (hT : 0 < T) (hg : ContDiff ℝ ∞ g)
    (hp : ∀ t z, g (t + T, z) = g (t, z)) (h0 : ∀ t, g (t, 0) = 0)
    (h1 : ∀ t, fderiv ℝ g (t, 0) = 0) :
    ∃ r > 0, ∃ k : ℝ × ℂ → V, ContDiff ℝ ∞ k ∧ (∀ t z, k (t + T, z) = k (t, z)) ∧
      (∀ p : ℝ × ℂ, ‖p.2‖ ≤ r → k p = g p) ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p, ‖fderiv ℝ (cutDisc k δ) p‖ ≤ 1 / 2 := by
  have hθ : ContDiff ℝ ∞ fun ζ => 1 - cutoff 1 ζ := contDiff_const.sub (contDiff_cutoff 1)
  obtain ⟨r, h2, hr⟩ := ((eventually_norm_fderiv_smul_le hθ hT hg hp h0 h1
    (by norm_num : (0 : ℝ) < 1 / 2)).and self_mem_nhdsWithin).exists
  replace hr : 0 < r := hr
  have hO {s : ℝ} {p : ℝ × ℂ} (h : s < ‖p.2‖) : ∀ᶠ q : ℝ × ℂ in 𝓝 p, s < ‖q.2‖ :=
    (isOpen_lt continuous_const continuous_snd.norm).mem_nhds h
  let k (q : ℝ × ℂ) : V := (1 - cutoff 1 (r⁻¹ • q.2)) • g q
  have hk : ContDiff ℝ ∞ k := (hθ.comp (by fun_prop)).smul hg
  have hkp (t : ℝ) (z : ℂ) : k (t + T, z) = k (t, z) := by simp only [k, hp]
  have hkg (p : ℝ × ℂ) (hp : ‖p.2‖ ≤ r) : k p = g p := by
    change (1 - cutoff 1 (r⁻¹ • p.2)) • g p = g p
    rw [← cutoff_eq_cutoff_one hr, cutoff_eq_zero hr hp, sub_zero, one_smul]
  have hk0 (t : ℝ) : k (t, 0) = 0 := by rw [hkg _ (by simpa using hr.le), h0]
  have hk1 (t : ℝ) : fderiv ℝ k (t, 0) = 0 := by
    have h3 : k =ᶠ[𝓝 (t, 0)] g := by
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds
        (show ‖((t, 0) : ℝ × ℂ).2‖ < r by simpa using hr)] with p hp using hkg p hp.le
    rw [h3.fderiv_eq, h1]
  have hk2 (p : ℝ × ℂ) : ‖fderiv ℝ k p‖ ≤ 1 / 2 := by
    rcases le_or_gt ‖p.2‖ (2 * r) with h | h
    · exact h2 p h
    · have h3 : k =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [hO h] with q hq
        change (1 - cutoff 1 (r⁻¹ • q.2)) • g q = 0
        rw [← cutoff_eq_cutoff_one hr, cutoff_eq_one hr hq.le, sub_self, zero_smul]
      rw [h3.fderiv_eq, fderiv_fun_const]
      simp
  refine ⟨r, hr, k, hk, hkp, hkg, ?_⟩
  filter_upwards [eventually_norm_fderiv_smul_le contDiff_discCutoff hT hk hkp hk0 hk1
    (by norm_num : (0 : ℝ) < 1 / 2), self_mem_nhdsWithin] with δ h (hδ : 0 < δ) p
  rcases le_or_gt ‖p.2‖ (2 * δ) with h3 | h3
  · exact h p h3
  · have h4 : cutDisc k δ =ᶠ[𝓝 p] k := by
      filter_upwards [hO h3] with q hq using cutDisc_eq_of_le hδ (by nlinarith)
    rw [h4.fderiv_eq]
    exact hk2 p

end EmbeddedContact.Flat
