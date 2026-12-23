/-
Bands of concentric circles with three given radii.
-/
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.CircleBand
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Band
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A band of concentric circles through three given radii

An embedded plane carries a band whose parallels at the heights `-1`, `0`, `1` are the circles of
three given radii and which stays in any open annulus about them.

* `Canon.exists_band_three_circles`.
-/

noncomputable section

open Set Function Filter Metric
open scoped Topology Manifold ContDiff Real

namespace Canon

/-- A smooth increasing function of the line with three given increasing values at `-1`, `0`,
`1`. -/
theorem exists_increasing_three {l m r : ℝ} (hlm : l < m) (hmr : m < r) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ s, 0 < deriv σ s) ∧ σ (-1) = l ∧ σ 0 = m ∧ σ 1 = r := by
  set dp := r - m
  set dm := m - l
  have hp : 0 < dp := sub_pos.2 hmr
  have hm : 0 < dm := sub_pos.2 hlm
  set E := 2 + dp / dm + dm / dp with hEdef
  have hE : 1 < E := by
    have := div_pos hp hm
    have := div_pos hm hp
    linarith
  have hA : 0 < E * dp - dm := by
    have h1 : dm / dp * dp = dm := div_mul_cancel₀ _ hp.ne'
    have h2 : E * dp = 2 * dp + dp / dm * dp + dm / dp * dp := by rw [hEdef]; ring
    nlinarith [mul_pos (div_pos hp hm) hp]
  have hB : 0 < E * dm - dp := by
    have h1 : dp / dm * dm = dp := div_mul_cancel₀ _ hm.ne'
    have h2 : E * dm = 2 * dm + dp / dm * dm + dm / dp * dm := by rw [hEdef]; ring
    nlinarith [mul_pos (div_pos hm hp) hm]
  set D := (1 - E⁻¹) * (E ^ 2 - 1)
  have hD : 0 < D := mul_pos (sub_pos.2 (inv_lt_one_of_one_lt₀ hE)) (by nlinarith)
  set A := (E * dp - dm) / D with hAdef
  set B := (E * dm - dp) / D with hBdef
  set k := Real.log E
  have hk : 0 < k := Real.log_pos hE
  have hek : Real.exp k = E := Real.exp_log (by linarith)
  have h1 : A * (E - 1) - B * (E⁻¹ - 1) = dp := by
    have hne : E ≠ 0 := by linarith
    rw [hAdef, hBdef, div_mul_eq_mul_div, div_mul_eq_mul_div, div_sub_div_same, div_eq_iff hD.ne']
    simp only [D]
    field_simp
    ring
  have h2 : A * (E⁻¹ - 1) - B * (E - 1) = -dm := by
    have hne : E ≠ 0 := by linarith
    rw [hAdef, hBdef, div_mul_eq_mul_div, div_mul_eq_mul_div, div_sub_div_same, div_eq_iff hD.ne']
    simp only [D]
    field_simp
    ring
  refine ⟨fun s => m + A * (Real.exp (k * s) - 1) - B * (Real.exp (-(k * s)) - 1), by fun_prop,
    fun s => ?_, ?_, by simp, ?_⟩
  · have hd : HasDerivAt (fun s => m + A * (Real.exp (k * s) - 1) - B * (Real.exp (-(k * s)) - 1))
        (A * (Real.exp (k * s) * k) - B * (Real.exp (-(k * s)) * -k)) s := by
      have hks : HasDerivAt (fun s => k * s) k s := by simpa using (hasDerivAt_id s).const_mul k
      exact (((hks.exp.sub_const 1).const_mul A).const_add m).sub
        ((hks.neg.exp.sub_const 1).const_mul B)
    rw [hd.deriv]
    have hA' : 0 < A := div_pos hA hD
    have hB' : 0 < B := div_pos hB hD
    have := mul_pos hA' (mul_pos (Real.exp_pos (k * s)) hk)
    have := mul_pos hB' (mul_pos (Real.exp_pos (-(k * s))) hk)
    linarith
  · show m + A * (Real.exp (k * -1) - 1) - B * (Real.exp (-(k * -1)) - 1) = l
    rw [show k * -1 = -k by ring, neg_neg, Real.exp_neg, hek]
    linarith
  · show m + A * (Real.exp (k * 1) - 1) - B * (Real.exp (-(k * 1)) - 1) = r
    rw [mul_one, Real.exp_neg, hek]
    linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]

/-- A band of concentric circles of an embedded plane with the radii `a`, `m`, `b` at the heights
`-1`, `0`, `1`, passing through a given point of radius `m`, inside the annulus of radii between
`a - η` and `b + η`. -/
theorem exists_band_three_circles {f : EuclideanSpace ℝ (Fin 2) → M}
    (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f) (hfi : Injective f) {a b η : ℝ} (ha : 0 < a)
    (hη : 0 < η) (hba : b ≤ 4 * a) {z : EuclideanSpace ℝ (Fin 2)} (haz : a < ‖z‖)
    (hzb : ‖z‖ < b) :
    ∃ e : ℝ × ℝ → M, IsAnnularBand (𝓡 2) e ∧ e (0, 0) = f z ∧
      range (fun x => e (x, -1)) = f '' sphere 0 a ∧
      range (fun x => e (x, 1)) = f '' sphere 0 b ∧
      range e ⊆ f '' {v | a - η < ‖v‖ ∧ ‖v‖ < b + η} := by
  set R := (a + b) / 2
  set δ := min η (a / 8)
  have hδ : 0 < δ := lt_min hη (by linarith)
  have hδa : δ ≤ a / 8 := min_le_right _ _
  set h := (b - a) / 2
  set w := (h + δ) / (π / 2)
  have hπ := Real.pi_pos
  have hhδ : 0 < h + δ := by simp only [h]; linarith
  have hw : 0 < w := div_pos hhδ (by positivity)
  have hw' : w * (π / 2) = h + δ := div_mul_cancel₀ _ (by positivity)
  have hwR : 2 * w ≤ R := by
    have h3 := Real.pi_gt_three
    have : w ≤ (h + δ) * (2 / 3) := by
      rw [show w = (h + δ) * (2 / π) by simp only [w]; field_simp]
      exact mul_le_mul_of_nonneg_left (by gcongr) hhδ.le
    simp only [R, h] at *
    linarith
  -- the band of all the circles, and the three radii read in it
  have hb := isAnnularBand_comp_turnPolar (f := f) (c := 0) (R := R) hwR hw le_rfl hfi.injOn
    (fun x _ => hf x) (((Complex.orthonormalBasisOneI.repr.symm z).arg) / (2 * π))
  have hval : ∀ x, |x - R| < h + δ → ∃ s, R + w * Real.arctan s = x := fun x hx => by
    refine ⟨Real.tan ((x - R) / w), ?_⟩
    obtain ⟨h1, h2⟩ := abs_lt.1 hx
    rw [Real.arctan_tan ((lt_div_iff₀ hw).2 (by nlinarith)) ((div_lt_iff₀ hw).2 (by nlinarith)),
      mul_div_cancel₀ _ hw.ne']
    ring
  obtain ⟨sl, hsl⟩ := hval a
    (abs_lt.2 ⟨by simp only [R, h]; linarith, by simp only [R, h]; linarith⟩)
  obtain ⟨sm, hsm⟩ := hval ‖z‖
    (abs_lt.2 ⟨by simp only [R, h]; linarith, by simp only [R, h]; linarith⟩)
  obtain ⟨sr, hsr⟩ := hval b
    (abs_lt.2 ⟨by simp only [R, h]; linarith, by simp only [R, h]; linarith⟩)
  have hlt : ∀ {u v : ℝ}, R + w * Real.arctan u < R + w * Real.arctan v → u < v := fun huv =>
    Real.arctan_strictMono.lt_iff_lt.1 (lt_of_mul_lt_mul_left (lt_of_add_lt_add_left huv) hw.le)
  obtain ⟨σ, hσ, hσ', hl, hm, hr⟩ :=
    exists_increasing_three (hlt (hsl.trans_lt (haz.trans_eq hsm.symm)))
      (hlt (hsm.trans_lt (hzb.trans_eq hsr.symm)))
  have he := Band.isAnnularBand_comp_prod hb (u := id) contDiff_id (fun _ => rfl)
    (fun x => by simp) hσ hσ'
  have hrange : ∀ {s : ℝ}, 0 < s → ∀ t₀ : ℝ,
      range (fun x : ℝ => turnPolar (x + t₀, s)) = sphere 0 s := fun {s} hs t₀ => by
    refine Subset.antisymm (range_subset_iff.2 fun x => ?_) fun v hv => ?_
    · rw [mem_sphere_zero_iff_norm, norm_turnPolar, abs_of_pos hs]
    · rw [mem_sphere_zero_iff_norm] at hv
      refine ⟨(Complex.orthonormalBasisOneI.repr.symm v).arg / (2 * π) - t₀, ?_⟩
      change turnPolar (_ - t₀ + t₀, s) = v
      rw [sub_add_cancel, ← hv, turnPolar_arg]
  refine ⟨_, he, ?_, ?_, ?_, ?_⟩
  · show f (0 + turnPolar (0 + _, R + w * Real.arctan (σ 0))) = f z
    rw [hm, hsm, zero_add, zero_add, turnPolar_arg]
  · rw [← hrange ha (((Complex.orthonormalBasisOneI.repr.symm z).arg) / (2 * π)), ← range_comp]
    exact congrArg range (funext fun x => by simp [hl, hsl])
  · rw [← hrange (by linarith : (0 : ℝ) < b)
      (((Complex.orthonormalBasisOneI.repr.symm z).arg) / (2 * π)), ← range_comp]
    exact congrArg range (funext fun x => by simp [hr, hsr])
  · rintro _ ⟨⟨x, s⟩, rfl⟩
    refine ⟨_, ?_, rfl⟩
    have h1 := Real.neg_pi_div_two_lt_arctan (σ s)
    have h2 := Real.arctan_lt_pi_div_two (σ s)
    have hδη : δ ≤ η := min_le_left _ _
    have hpos : 0 < R + w * Real.arctan (σ s) := by simp only [R, h] at *; nlinarith
    simp only [mem_ofPred_eq, Prod.map_apply, zero_add, norm_turnPolar]
    rw [abs_of_pos hpos]
    simp only [R, h] at *
    constructor <;> nlinarith

end Canon

end
