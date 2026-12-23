/-
The lower bound of the model Cauchy-Riemann operators with constant diagonal terms.
-/
import Canon.Lemmas.FloerAnalysis.CR.ModelBound
import Canon.Lemmas.FloerAnalysis.CR.ModelDensity
import Canon.Lemmas.FloerAnalysis.CR.ModelTerm

/-!
# The model operators with constant coefficients are bounded below

For angles `c k` outside `π ℤ` and `2 < p < ∞` the operator `∂/∂s + i ∂/∂t + i diag (c k)` bounds
the norm of the sections of the strip with real values on both edges: this holds for smooth maps of
compact support, whose jets are dense.

## Main result

* `FloerAnalysis.CR.exists_norm_le_crOperator_const`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace FloerAnalysis.CR

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The model operator with constant coefficients is bounded below** for angles outside `π ℤ`. -/
theorem exists_norm_le_crOperator_const (hp : 2 < p) (hp' : p ≠ ⊤) (c : Fin d → ℝ)
    (hc : ∀ k, ∀ n : ℤ, c k ≠ n * Real.pi) :
    ∃ C : ℝ, ∀ ξ : stripBoundarySpace (fun _ => realSubspace d) (fun _ => realSubspace d) p,
      ‖ξ‖ ≤ C * ‖crOperator (diagTerm fun k _ => c k) ξ‖ := by
  have hq : 2 < p.toReal := by simpa using (ENNReal.toReal_lt_toReal (by simp) hp').2 hp
  have hq0 : 0 < p.toReal := by linarith
  have hsin : ∀ k, Real.sin (c k) ≠ 0 := fun k h => by
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
    exact hc k n hn.symm
  obtain ⟨C, hC, hbound⟩ := exists_integral_rpow_le_diagonal c hsin hq
  refine ⟨((2 ^ p.toReal * C) ^ p.toReal⁻¹).toNNReal, norm_le_crOperator_of_smooth hp'
    (continuous_diagTerm fun _ => continuous_const).continuousOn
    ⟨∑ k, |c k|, fun x _ => norm_diagTerm_le (Finset.sum_nonneg fun k _ => abs_nonneg _) fun k =>
      Finset.single_le_sum (f := fun k => |c k|) (fun j _ => abs_nonneg _) (Finset.mem_univ k)⟩
    fun u hu huc hb => ?_⟩
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ
  set jetu := fun x => (u x, fderiv ℝ u x (1, 0), fderiv ℝ u x (0, 1))
  set Du := fun x => fderiv ℝ u x (1, 0) + Complex.I • fderiv ℝ u x (0, 1) +
    diagTerm (fun k _ => c k) x (u x)
  have hDu : Du = fun x => fderiv ℝ u x (1, 0) + Complex.I • fderiv ℝ u x (0, 1) +
      fun k => Complex.I * (c k : ℂ) * u x k := by
    simp [Du, mul_comm Complex.I]
  have hd : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  have hd₁ : Continuous fun x => fderiv ℝ u x (1, 0) := hd.clm_apply continuous_const
  have hd₂ : Continuous fun x => fderiv ℝ u x (0, 1) := hd.clm_apply continuous_const
  have hK := huc.isCompact.union (huc.fderiv ℝ).isCompact
  have hjs : HasCompactSupport jetu := HasCompactSupport.of_support_subset_isCompact hK
    fun x hx => by
      by_contra h
      simp only [mem_union, not_or] at h
      exact hx (by simp [jetu, image_eq_zero_of_notMem_tsupport h.1,
        image_eq_zero_of_notMem_tsupport h.2])
  have hDs : HasCompactSupport Du := HasCompactSupport.of_support_subset_isCompact hK
    fun x hx => by
      by_contra h
      simp only [mem_union, not_or] at h
      exact hx (by simp [Du, image_eq_zero_of_notMem_tsupport h.1,
        image_eq_zero_of_notMem_tsupport h.2, ← Pi.zero_def])
  have hjc : Continuous jetu := hu.continuous.prodMk (hd₁.prodMk hd₂)
  have hDc : Continuous Du := by
    exact (hd₁.add (hd₂.const_smul Complex.I)).add
      ((continuous_diagTerm (κ := fun k _ => c k) fun _ => continuous_const).clm_apply
        hu.continuous)
  rw [← ENNReal.ofReal_toReal hp', eLpNorm_window_eq hjc hjs hq0, eLpNorm_window_eq hDc hDs hq0,
    ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity), ENNReal.toReal_ofReal hq0.le,
    ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity)
      (integral_nonneg fun x => by positivity)]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun x => by positivity) ?_
    (by positivity))
  have hi : ∀ {G : Type} [NormedAddCommGroup G] {f : ℝ × ℝ → G}, Continuous f →
      HasCompactSupport f → IntegrableOn (fun x => ‖f x‖ ^ p.toReal) S :=
    fun hf hfc => ((hf.norm.rpow_const fun _ => Or.inr hq0.le).integrable_of_hasCompactSupport
      (hfc.comp_left (g := fun z => ‖z‖ ^ p.toReal) (by simp [Real.zero_rpow hq0.ne']))).integrableOn
  have hU := hi hu.continuous huc
  have hU' := hi hd (huc.fderiv ℝ)
  calc ∫ x in S, ‖jetu x‖ ^ p.toReal
      ≤ ∫ x in S, 2 ^ p.toReal * (‖u x‖ ^ p.toReal + ‖fderiv ℝ u x‖ ^ p.toReal) := by
        refine integral_mono (hi hjc hjs) ((hU.add hU').const_mul _) fun x => ?_
        refine (Real.rpow_le_rpow (norm_nonneg _) ?_ hq0.le).trans
          (add_rpow_le_two_rpow (norm_nonneg (u x)) (norm_nonneg (fderiv ℝ u x)) hq0.le)
        have h1 := (fderiv ℝ u x).le_opNorm (1, 0)
        have h2 := (fderiv ℝ u x).le_opNorm (0, 1)
        simp only [Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one,
          max_eq_right zero_le_one, mul_one] at h1 h2
        simp only [jetu, Prod.norm_def]
        have := norm_nonneg (u x)
        have := norm_nonneg (fderiv ℝ u x)
        exact max_le (by linarith) (max_le (by linarith) (by linarith))
    _ ≤ 2 ^ p.toReal * (C * ∫ x in S, ‖Du x‖ ^ p.toReal) := by
        rw [integral_const_mul, integral_add hU hU']
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [hDu]
        exact hbound u (hu.of_le (by simp)) huc hb
    _ = _ := by ring

end FloerAnalysis.CR
