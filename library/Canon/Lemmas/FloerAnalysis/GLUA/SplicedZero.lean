/-
The zero near a spliced approximate solution of a quasilinear equation.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.QuasilinearMap
import Canon.Lemmas.FloerAnalysis.GLUB.SplicedSolution

/-!
# The spliced zero

Quasilinear maps with uniformly bounded coefficients are indexed by a gluing parameter that runs
along a filter, with approximate solutions `ξ i` whose defects tend to zero.  When the
linearisations at `ξ i`, completed by the constraints `ℓ i`, are invertible with uniformly
bounded inverses, then for all late parameters exactly one increment with small values solves
the equation and the constraints, and it tends to zero in the norm of the space of sections.  The
statement at one parameter has explicit constants, so that it serves also when the spaces vary
with the parameter.

## Main results

* `FloerAnalysis.GLUA.exists_zero_near`: one parameter, explicit constants.
* `FloerAnalysis.GLUA.exists_spliced_zero`: along a filter.
-/

open Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology

namespace FloerAnalysis.GLUA

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
  {ι : Type*} {l : Filter ι}

/-- One parameter of gluing: when the constants satisfy the two smallness conditions, exactly
one increment with values at most `m` solves the equation and the constraint, and its norm is at
most `2 M` times the defect. -/
theorem exists_zero_near (J : GLUB.Jets μ p V W) (c : GLUB.Coefficients μ p V) {ξ : W}
    (ℓ : W →L[ℝ] K) {r₀ C A M L m : ℝ} (hm : 0 < m) (hmr : m ≤ r₀) (hC : c.bound ≤ C)
    (hball : ∀ᵐ ω ∂μ, ‖J.val ξ ω‖ + r₀ ≤ c.radius) (hA : ‖J.dt ξ‖ ≤ A)
    (hL : ‖J.dt‖ ≤ L ∧ ‖J.val‖ ≤ L ∧ J.supConst ≤ L) (hξ : c.InBall J ξ)
    (e : W ≃L[ℝ] Lp V p μ × K) (he : ∀ w, e w = (c.deriv J hξ w, ℓ w))
    (hM : ‖(e.symm : Lp V p μ × K →L[ℝ] W)‖ ≤ M)
    (hsmall : 8 * M * C * (1 + L) * (1 + A) * m ≤ 1)
    (hop : 2 * M * ‖c.op J ξ‖ * (1 + L) ≤ m) :
    ∃ η : W, ‖η‖ ≤ 2 * M * ‖c.op J ξ‖ ∧
      (c.op J (ξ + η) = 0 ∧ ℓ η = 0 ∧ ∀ᵐ ω ∂μ, ‖J.val η ω‖ ≤ m) ∧
      ∀ ζ, c.op J (ξ + ζ) = 0 → ℓ ζ = 0 → (∀ᵐ ω ∂μ, ‖J.val ζ ω‖ ≤ m) → ζ = η := by
  obtain ⟨hL₁, hL₂, hL₃⟩ := hL
  have hS₀ := J.supConst_nonneg
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans hM
  have hC₀ : 0 ≤ C := c.bound_nonneg.trans hC
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans hA
  have hL₀ : 0 ≤ L := hS₀.trans hL₃
  set B : ℝ := 2 * (1 + L) * (1 + A) with hBd
  set ρ : ℝ := m / (1 + L) with hρ
  have hρm : ρ * (1 + L) = m := div_mul_cancel₀ m (by positivity)
  have hs : 2 * M * ‖c.op J ξ‖ ≤ ρ := (le_div_iff₀ (by positivity)).2 hop
  have hv : ∀ x : W, ‖x‖ ≤ ρ → ∀ᵐ ω ∂μ, ‖J.val x ω‖ ≤ m := fun x hx => by
    filter_upwards [J.ae_norm_val_le x] with ω hω
    refine hω.trans ((mul_le_mul (by linarith : J.supConst ≤ 1 + L) hx (norm_nonneg x)
      (by positivity)).trans ?_)
    rw [mul_comm, hρm]
  have hin : ∀ x : W, (∀ᵐ ω ∂μ, ‖J.val x ω‖ ≤ m) → c.InBall J (ξ + x) := fun x hx => by
    filter_upwards [hball, hx, (J.val.map_add ξ x) ▸ Lp.coeFn_add (J.val ξ) (J.val x)]
      with ω h₁ h₂ h₃
    rw [mem_closedBall_zero_iff, h₃, Pi.add_apply]
    exact (norm_add_le _ _).trans (by linarith)
  have hlin : ‖J.dt‖ + (J.supConst * ‖J.dt ξ‖ + ‖J.val‖) ≤ B := by
    nlinarith [mul_le_mul hL₃ hA (norm_nonneg _) hL₀, mul_nonneg hL₀ hA₀]
  have hapx : ApproximatesLinearOn (fun w => (c.op J (ξ + w), ℓ w))
      (e : W →L[ℝ] Lp V p μ × K) (closedBall 0 ρ) (2 * C * B * m).toNNReal := by
    intro x hx y hy
    rw [mem_closedBall_zero_iff] at hx hy
    rw [Real.coe_toNNReal _ (by positivity), ContinuousLinearEquiv.coe_coe, he]
    simp only [Prod.mk_sub_mk, map_sub ℓ, sub_self, Prod.norm_mk, norm_zero]
    refine max_le ((c.norm_op_sub_sub_deriv_le J hm.le hξ (hin x (hv x hx))
      (hin y (hv y hy)) (hv x hx) (hv y hy)).trans ?_) (by positivity)
    gcongr ?_ * _
    have h₁ : J.supConst * ‖J.dt y‖ ≤ m * ‖J.dt‖ :=
      calc J.supConst * ‖J.dt y‖ ≤ (1 + L) * (‖J.dt‖ * ρ) := by
            gcongr
            · linarith
            · exact (J.dt.le_opNorm y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
        _ = m * ‖J.dt‖ := by rw [← hρm]; ring
    calc c.bound * (m * ‖J.dt‖ + m * (J.supConst * ‖J.dt ξ‖ + ‖J.val‖) +
          J.supConst * ‖J.dt y‖) ≤ C * (2 * B * m) := by
          gcongr
          nlinarith [mul_le_mul_of_nonneg_left hlin hm.le, h₁,
            mul_nonneg hm.le (by positivity : (0 : ℝ) ≤ J.supConst * ‖J.dt ξ‖ + ‖J.val‖)]
      _ = 2 * C * B * m := by ring
  have hMc : M * ((2 * C * B * m).toNNReal : ℝ) ≤ 1 / 2 := by
    rw [Real.coe_toNNReal _ (by positivity), hBd]
    linarith
  have hN0 : ‖((c.op J (ξ + 0), ℓ 0) : Lp V p μ × K)‖ = ‖c.op J ξ‖ := by
    simp [Prod.norm_mk]
  obtain ⟨η, hη, hzero, huniq⟩ := GLUB.existsUnique_zero hapx hM hMc (by rw [hN0]; exact hs)
  obtain ⟨hz₁, hz₂⟩ := Prod.mk_eq_zero.1 hzero
  rw [hN0] at hη
  refine ⟨η, hη, ⟨hz₁, hz₂, hv η (hη.trans hs)⟩, fun ζ hζ hℓ hζm => ?_⟩
  refine huniq ζ ((GLUB.norm_le_of_absorption (N := fun w => (c.op J (ξ + w), ℓ w))
    (δ := C * B * m) hM (by simp [hζ, hℓ]) ?_ ?_).trans (by rw [hN0]; exact hs))
    (by simp [hζ, hℓ])
  · rw [he]
    simp only [add_zero, Prod.mk_sub_mk, map_zero, sub_zero, hℓ, Prod.norm_mk, norm_zero]
    refine max_le ((c.norm_op_add_sub_deriv_le J hm.le hξ (hin ζ hζm) hζm).trans ?_)
      (by positivity)
    gcongr ?_ * _
    calc c.bound * (m * ‖J.dt‖ + m * (J.supConst * ‖J.dt ξ‖ + ‖J.val‖))
        ≤ C * (B * m) := by
          gcongr
          nlinarith [mul_le_mul_of_nonneg_left hlin hm.le]
      _ = C * B * m := by ring
  · rw [hBd]
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hM₀ hC₀)
      (by positivity : (0 : ℝ) ≤ (1 + L) * (1 + A))) hm.le]

/-- The spliced zero: exactly one solution of the constrained quasilinear equation near `ξ i`
has small values, and its distance to `ξ i` tends to zero. -/
theorem exists_spliced_zero (J : GLUB.Jets μ p V W) (c : ι → GLUB.Coefficients μ p V)
    (ξ : ι → W) (ℓ : ι → W →L[ℝ] K) {r₀ C A M : ℝ} (hr₀ : 0 < r₀)
    (hC : ∀ᶠ i in l, (c i).bound ≤ C)
    (hball : ∀ᶠ i in l, ∀ᵐ ω ∂μ, ‖J.val (ξ i) ω‖ + r₀ ≤ (c i).radius)
    (hA : ∀ᶠ i in l, ‖J.dt (ξ i)‖ ≤ A)
    (hlin : ∀ᶠ i in l, ∃ (h : (c i).InBall J (ξ i)) (e : W ≃L[ℝ] Lp V p μ × K),
      (∀ w, e w = ((c i).deriv J h w, ℓ i w)) ∧
        ‖(e.symm : Lp V p μ × K →L[ℝ] W)‖ ≤ M)
    (hdefect : Tendsto (fun i => (c i).op J (ξ i)) l (𝓝 0)) :
    ∃ m > 0, ∃ η : ι → W, Tendsto η l (𝓝 0) ∧ ∀ᶠ i in l,
      ((c i).op J (ξ i + η i) = 0 ∧ ℓ i (η i) = 0 ∧ ∀ᵐ ω ∂μ, ‖J.val (η i) ω‖ ≤ m) ∧
        ∀ ζ, (c i).op J (ξ i + ζ) = 0 → ℓ i ζ = 0 → (∀ᵐ ω ∂μ, ‖J.val ζ ω‖ ≤ m) → ζ = η i := by
  set C' : ℝ := |C| + 1
  set A' : ℝ := |A|
  set M' : ℝ := |M| + 1
  set L : ℝ := ‖J.dt‖ + ‖J.val‖ + J.supConst with hLd
  have hL : ‖J.dt‖ ≤ L ∧ ‖J.val‖ ≤ L ∧ J.supConst ≤ L := by
    have := J.supConst_nonneg
    refine ⟨?_, ?_, ?_⟩ <;> linarith [norm_nonneg J.dt, norm_nonneg J.val]
  have hL₀ : 0 ≤ L := J.supConst_nonneg.trans hL.2.2
  obtain ⟨m, hm, hmr, hm8⟩ : ∃ m > 0, m ≤ r₀ ∧ 8 * M' * C' * (1 + L) * (1 + A') * m ≤ 1 := by
    refine ⟨min r₀ (1 / (8 * M' * C' * (1 + L) * (1 + A'))), lt_min hr₀ (by positivity),
      min_le_left _ _, ?_⟩
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hsmall : ∀ᶠ i in l, 2 * M' * ‖(c i).op J (ξ i)‖ * (1 + L) ≤ m := by
    have := ((tendsto_zero_iff_norm_tendsto_zero.1 hdefect).const_mul (2 * M')).mul_const (1 + L)
    rw [mul_zero, zero_mul] at this
    exact this.eventually_le_const hm
  have h : ∀ᶠ i in l, ∃ η, ‖η‖ ≤ 2 * M' * ‖(c i).op J (ξ i)‖ ∧
      ((c i).op J (ξ i + η) = 0 ∧ ℓ i η = 0 ∧ ∀ᵐ ω ∂μ, ‖J.val η ω‖ ≤ m) ∧
      ∀ ζ, (c i).op J (ξ i + ζ) = 0 → ℓ i ζ = 0 →
        (∀ᵐ ω ∂μ, ‖J.val ζ ω‖ ≤ m) → ζ = η := by
    filter_upwards [hC, hball, hA, hlin, hsmall] with i hC hball hA ⟨hξ, e, he, hM⟩ hs
    exact exists_zero_near J (c i) (ℓ i) hm hmr
      (hC.trans (by linarith [le_abs_self C] : C ≤ C')) hball (hA.trans (le_abs_self A)) hL hξ e he
      (hM.trans (by linarith [le_abs_self M] : M ≤ M')) hm8 hs
  choose! η hη using fun i (hi : ∃ η, ‖η‖ ≤ 2 * M' * ‖(c i).op J (ξ i)‖ ∧
      ((c i).op J (ξ i + η) = 0 ∧ ℓ i η = 0 ∧ ∀ᵐ ω ∂μ, ‖J.val η ω‖ ≤ m) ∧
      ∀ ζ, (c i).op J (ξ i + ζ) = 0 → ℓ i ζ = 0 →
        (∀ᵐ ω ∂μ, ‖J.val ζ ω‖ ≤ m) → ζ = η) => hi
  refine ⟨m, hm, η, ?_, h.mono fun i hi => (hη i hi).2⟩
  refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero' (.of_forall fun i => norm_nonneg _)
    (h.mono fun i hi => (hη i hi).1) ?_)
  simpa using (tendsto_zero_iff_norm_tendsto_zero.1 hdefect).const_mul (2 * M')

end FloerAnalysis.GLUA
