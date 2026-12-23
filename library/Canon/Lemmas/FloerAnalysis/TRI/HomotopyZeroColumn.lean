/-
The zero of a quasilinear equation perturbed by a map of one real variable and the section.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.QuasilinearMap
import Canon.Lemmas.FloerAnalysis.GLUB.SplicedSolution

/-!
# A zero near an approximate solution, with one real unknown more

To a quasilinear map a term `G (η, t)` is added that vanishes at the origin, is near `t • col` in
the strict sense near the origin, and is bounded by a multiple of `|t| (1 + ‖η‖)` where the values
of `η` are small.  When the linearisation together with the column `col` and a constraint has a
bounded inverse and the defect is small, exactly one pair with small values and small `t` solves
the perturbed equation and the constraint.

## Main results

* `FloerAnalysis.GLUA.exists_zero_near_column`.
-/

open Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology

namespace FloerAnalysis.GLUA

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

omit [CompleteSpace W] in
/-- A pair with small values and small number that solves the perturbed equation and the
constraint has small norm. -/
theorem norm_le_of_zero_column (J : GLUB.Jets μ p V W) (c : GLUB.Coefficients μ p V) {ξ : W}
    (ℓ : W →L[ℝ] K) (col : Lp V p μ) (G : W × ℝ → Lp V p μ) {C A M L ρ ν Kg : ℝ}
    (hν : 0 ≤ ν) (hC : c.bound ≤ C) (hA : ‖J.dt ξ‖ ≤ A)
    (hL : ‖J.dt‖ ≤ L ∧ ‖J.val‖ ≤ L ∧ J.supConst ≤ L) (hξ : c.InBall J ξ)
    (e : (W × ℝ) ≃L[ℝ] Lp V p μ × K) (he : ∀ z, e z = (c.deriv J hξ z.1 + z.2 • col, ℓ z.1))
    (hM : ‖(e.symm : Lp V p μ × K →L[ℝ] W × ℝ)‖ ≤ M) (hKg : 0 ≤ Kg)
    {z : W × ℝ} (hz' : c.InBall J (ξ + z.1)) (hzν : ∀ᵐ ω ∂μ, ‖J.val z.1 ω‖ ≤ ν)
    (htν : |z.2| ≤ ν) (hGz : ‖G z‖ ≤ Kg * |z.2| * (1 + ‖z.1‖))
    (hz : c.op J (ξ + z.1) + G z = 0) (hℓ : ℓ z.1 = 0)
    (hsmall : M * (C * (2 * (1 + L) * (1 + A)) + Kg) * ν ≤ 1 / 2)
    (hνs : 4 * M * ν * (Kg + ‖col‖) ≤ ρ) (hop : 4 * M * ‖c.op J ξ‖ ≤ ρ) :
    ‖z‖ ≤ ρ := by
  obtain ⟨hL₁, hL₂, hL₃⟩ := hL
  have hS₀ := J.supConst_nonneg
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans hM
  have hC₀ : 0 ≤ C := c.bound_nonneg.trans hC
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans hA
  have hL₀ : 0 ≤ L := hS₀.trans hL₃
  set B : ℝ := 2 * (1 + L) * (1 + A) with hBd
  have hlin : ‖J.dt‖ + (J.supConst * ‖J.dt ξ‖ + ‖J.val‖) ≤ B := by
    have := mul_le_mul hL₃ hA (norm_nonneg _) hL₀
    rw [hBd]
    nlinarith [mul_nonneg hL₀ hA₀]
  have hcb : c.bound * (ν * ‖J.dt‖ + ν * (J.supConst * ‖J.dt ξ‖ + ‖J.val‖)) ≤ C * (B * ν) := by
    gcongr
    rw [← mul_add, mul_comm B ν]
    exact mul_le_mul_of_nonneg_left hlin hν
  have hop' : ‖c.op J (ξ + z.1) - c.op J ξ - c.deriv J hξ z.1‖ ≤ C * (B * ν) * ‖z‖ :=
    ((c.norm_op_add_sub_deriv_le J hν hξ hz' hzν).trans
      (mul_le_mul_of_nonneg_right hcb (norm_nonneg z.1))).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le z) (by positivity))
  have hG' : ‖G z‖ ≤ Kg * ν * (1 + ‖z‖) := hGz.trans (by gcongr; exact norm_fst_le z)
  have hcol : ‖z.2 • col‖ ≤ ν * ‖col‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right htν (norm_nonneg col)
  have he' : ‖e z‖ ≤ C * (B * ν) * ‖z‖ + ‖c.op J ξ‖ + (Kg * ν * (1 + ‖z‖) + ν * ‖col‖) := by
    rw [he, Prod.norm_mk, hℓ, norm_zero, max_eq_left (norm_nonneg _)]
    have hrew : c.deriv J hξ z.1 + z.2 • col =
        -(c.op J (ξ + z.1) - c.op J ξ - c.deriv J hξ z.1) + -c.op J ξ +
          (-G z + z.2 • col) := by
      rw [← sub_eq_zero]
      calc _ = c.op J (ξ + z.1) + G z := by abel
        _ = 0 := hz
    rw [hrew]
    refine (norm_add₃_le).trans (add_le_add_three ?_ ?_ ?_)
    · rwa [norm_neg]
    · rw [norm_neg]
    · exact (norm_add_le _ _).trans (by rw [norm_neg]; exact add_le_add hG' hcol)
  have hb := ContinuousLinearMap.le_of_opNorm_le _ hM (e z)
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at hb
  have h3 := hb.trans (mul_le_mul_of_nonneg_left he' hM₀)
  have h4 := mul_le_mul_of_nonneg_right hsmall (norm_nonneg z)
  linear_combination 2 * h3 + 2 * h4 + (1 / 2) * hνs + (1 / 2) * hop

/-- Exactly one increment and number, with values and number at most `ν`, solve the perturbed
equation and the constraint, and their norm is at most `2 M` times the defect. -/
theorem exists_zero_near_column (J : GLUB.Jets μ p V W) (c : GLUB.Coefficients μ p V) {ξ : W}
    (ℓ : W →L[ℝ] K) (col : Lp V p μ) (G : W × ℝ → Lp V p μ) {r₀ C A M L ρ ν Kg θ : ℝ}
    (hρ : 0 < ρ) (hν : 0 < ν) (hνρ : ν ≤ ρ * (1 + L)) (hρr : ρ * (1 + L) ≤ r₀)
    (hC : c.bound ≤ C) (hball : ∀ᵐ ω ∂μ, ‖J.val ξ ω‖ + r₀ ≤ c.radius) (hA : ‖J.dt ξ‖ ≤ A)
    (hL : ‖J.dt‖ ≤ L ∧ ‖J.val‖ ≤ L ∧ J.supConst ≤ L) (hξ : c.InBall J ξ)
    (e : (W × ℝ) ≃L[ℝ] Lp V p μ × K) (he : ∀ z, e z = (c.deriv J hξ z.1 + z.2 • col, ℓ z.1))
    (hM : ‖(e.symm : Lp V p μ × K →L[ℝ] W × ℝ)‖ ≤ M)
    (hθ : 0 ≤ θ) (hKg : 0 ≤ Kg) (hG₀ : G 0 = 0)
    (hG : ∀ z ∈ closedBall (0 : W × ℝ) ρ, ∀ z' ∈ closedBall (0 : W × ℝ) ρ,
      ‖G z - G z' - (z.2 - z'.2) • col‖ ≤ θ * ‖z - z'‖)
    (hGb : ∀ z : W × ℝ, |z.2| ≤ ν → (∀ᵐ ω ∂μ, ‖J.val z.1 ω‖ ≤ ν) →
      ‖G z‖ ≤ Kg * |z.2| * (1 + ‖z.1‖))
    (hsmall : M * (2 * C * (2 * (1 + L) * (1 + A)) * (ρ * (1 + L)) + θ) ≤ 1 / 2)
    (hsmall' : M * (C * (2 * (1 + L) * (1 + A)) + Kg) * ν ≤ 1 / 2)
    (hνs : 4 * M * ν * (Kg + ‖col‖) ≤ ρ) (hop : 4 * M * ‖c.op J ξ‖ * (1 + L) ≤ ν) :
    ∃ z : W × ℝ, ‖z‖ ≤ 2 * M * ‖c.op J ξ‖ ∧
      (c.op J (ξ + z.1) + G z = 0 ∧ ℓ z.1 = 0 ∧ (∀ᵐ ω ∂μ, ‖J.val z.1 ω‖ ≤ ν) ∧ |z.2| ≤ ν) ∧
      ∀ z' : W × ℝ, c.op J (ξ + z'.1) + G z' = 0 → ℓ z'.1 = 0 →
        (∀ᵐ ω ∂μ, ‖J.val z'.1 ω‖ ≤ ν) → |z'.2| ≤ ν → z' = z := by
  obtain ⟨hL₁, hL₂, hL₃⟩ := hL
  have hS₀ := J.supConst_nonneg
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans hM
  have hC₀ : 0 ≤ C := c.bound_nonneg.trans hC
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans hA
  have hL₀ : 0 ≤ L := hS₀.trans hL₃
  set B : ℝ := 2 * (1 + L) * (1 + A) with hBd
  have hB₀ : 0 ≤ B := by positivity
  set m : ℝ := ρ * (1 + L) with hmd
  have hm : 0 < m := by positivity
  set d₀ : ℝ := ‖c.op J ξ‖ with hd₀
  have hd : 0 ≤ d₀ := norm_nonneg _
  have hdρ : 4 * M * d₀ ≤ ρ := by
    have h := hop.trans hνρ
    exact le_of_mul_le_mul_right h (by positivity)
  have hv : ∀ (x : W) (a : ℝ), ‖x‖ ≤ a → ∀ᵐ ω ∂μ, ‖J.val x ω‖ ≤ a * (1 + L) := fun x a hx => by
    filter_upwards [J.ae_norm_val_le x] with ω hω
    refine hω.trans ((mul_le_mul (by linarith : J.supConst ≤ 1 + L) hx (norm_nonneg x)
      (by positivity)).trans_eq (mul_comm _ _))
  have hin : ∀ (x : W) (a : ℝ), a ≤ m → (∀ᵐ ω ∂μ, ‖J.val x ω‖ ≤ a) → c.InBall J (ξ + x) :=
    fun x a ha hx => by
    filter_upwards [hball, hx, (J.val.map_add ξ x) ▸ Lp.coeFn_add (J.val ξ) (J.val x)]
      with ω h₁ h₂ h₃
    rw [mem_closedBall_zero_iff, h₃, Pi.add_apply]
    exact (norm_add_le _ _).trans (by linarith)
  have hlin : ‖J.dt‖ + (J.supConst * ‖J.dt ξ‖ + ‖J.val‖) ≤ B := by
    nlinarith [mul_le_mul hL₃ hA (norm_nonneg _) hL₀, mul_nonneg hL₀ hA₀]
  set N : W × ℝ → Lp V p μ × K := fun z => (c.op J (ξ + z.1) + G z, ℓ z.1) with hNd
  have hN₀ : N 0 = (c.op J ξ, 0) := by simp [hNd, hG₀]
  have hN0 : ‖N 0‖ = d₀ := by
    rw [hN₀, Prod.norm_mk, norm_zero, max_eq_left hd]
  have hapx : ApproximatesLinearOn N (e : W × ℝ →L[ℝ] Lp V p μ × K) (closedBall 0 ρ)
      (2 * C * B * m + θ).toNNReal := by
    intro z hz z' hz'
    have hz₁ := (norm_fst_le z).trans (mem_closedBall_zero_iff.1 hz)
    have hz₁' := (norm_fst_le z').trans (mem_closedBall_zero_iff.1 hz')
    rw [Real.coe_toNNReal _ (by positivity), ContinuousLinearEquiv.coe_coe, he]
    simp only [hNd, Prod.mk_sub_mk, Prod.fst_sub, Prod.snd_sub, map_sub ℓ, sub_self,
      Prod.norm_mk, norm_zero]
    refine max_le ?_ (by positivity)
    have h₁ : J.supConst * ‖J.dt z'.1‖ ≤ m * ‖J.dt‖ :=
      calc J.supConst * ‖J.dt z'.1‖ ≤ (1 + L) * (‖J.dt‖ * ρ) := by
            gcongr
            · linarith
            · exact (J.dt.le_opNorm _).trans (mul_le_mul_of_nonneg_left hz₁' (norm_nonneg _))
        _ = m * ‖J.dt‖ := by rw [hmd]; ring
    have h₂ : c.bound * (m * ‖J.dt‖ + m * (J.supConst * ‖J.dt ξ‖ + ‖J.val‖) +
        J.supConst * ‖J.dt z'.1‖) ≤ 2 * C * B * m := by
      rw [show 2 * C * B * m = C * (2 * B * m) by ring]
      gcongr
      nlinarith [mul_le_mul_of_nonneg_left hlin hm.le, h₁,
        mul_nonneg hm.le (by positivity : (0 : ℝ) ≤ J.supConst * ‖J.dt ξ‖ + ‖J.val‖)]
    have h₃ := c.norm_op_sub_sub_deriv_le J hm.le hξ
      (hin z.1 _ le_rfl (hv _ _ hz₁)) (hin z'.1 _ le_rfl (hv _ _ hz₁')) (hv _ _ hz₁) (hv _ _ hz₁')
    calc _ = ‖(c.op J (ξ + z.1) - c.op J (ξ + z'.1) - (c.deriv J hξ z.1 - c.deriv J hξ z'.1)) +
          (G z - G z' - (z.2 - z'.2) • col)‖ := by
          rw [map_sub]; congr 1; abel
      _ ≤ 2 * C * B * m * ‖z - z'‖ + θ * ‖z - z'‖ := by
          refine norm_add_le_of_le ?_ (hG z hz z' hz')
          rw [← map_sub]
          exact h₃.trans (mul_le_mul h₂ (norm_fst_le (z - z')) (norm_nonneg _) (by positivity))
      _ = _ := by ring
  have hMc : M * ((2 * C * B * m + θ).toNNReal : ℝ) ≤ 1 / 2 := by
    rw [Real.coe_toNNReal _ (by positivity)]
    exact hsmall
  obtain ⟨η, hη, hzero, huniq⟩ :=
    GLUB.existsUnique_zero hapx hM hMc (by rw [hN0]; linarith [mul_nonneg hM₀ hd])
  rw [hN0] at hη
  obtain ⟨hz₁, hz₂⟩ := Prod.mk_eq_zero.1 hzero
  have hην : ‖η‖ * (1 + L) ≤ ν := by
    refine (mul_le_mul_of_nonneg_right hη (by positivity)).trans ?_
    nlinarith [mul_nonneg (mul_nonneg hM₀ hd) (by positivity : (0 : ℝ) ≤ 1 + L)]
  refine ⟨η, hη, ⟨hz₁, hz₂, ?_, ?_⟩, fun z hz hℓ hzν htν => ?_⟩
  · filter_upwards [hv η.1 ‖η‖ (norm_fst_le η)] with ω hω
    exact hω.trans hην
  · exact (Real.norm_eq_abs η.2 ▸ norm_snd_le η).trans
      ((le_mul_of_one_le_right (norm_nonneg η) (by linarith)).trans hην)
  -- a solution with small values and small number has small norm
  exact huniq z (norm_le_of_zero_column J c ℓ col G hν.le hC hA ⟨hL₁, hL₂, hL₃⟩ hξ e he hM
    hKg (hin z.1 ν hνρ hzν) hzν htν (hGb z htν hzν) hz hℓ hsmall' hνs (by linarith))
    (by simp only [hNd, hz, hℓ, Prod.mk_zero_zero])

end FloerAnalysis.GLUA
