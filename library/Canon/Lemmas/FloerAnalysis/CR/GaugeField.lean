/-
The gauge of the strip as a field of linear maps, with its bounds and its value at the ends.
-/
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Canon.Lemmas.FloerAnalysis.CR.Gauge
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# The gauge as a field of linear maps

The gauge `G` of two paths of totally real subspaces, as a smooth field of real-linear maps that
commute with `i`, is bounded on the strip with its inverse and their derivatives, and near each
end `G⁻¹ (∂G/∂s + i ∂G/∂t)` is multiplication by `i φ`.

## Main results

* `FloerAnalysis.CR.exists_gauge_field`.
-/

open Complex Matrix Set Filter HeegaardFloer
open scoped ContDiff Topology

namespace FloerAnalysis.CR

variable {d : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [NormedSpace ℝ W] in
/-- A continuous map on the plane that stops depending on `t` near both ends is bounded on the
strip. -/
theorem exists_bound_of_constant_ends {f : ℝ × ℝ → W} (hf : Continuous f) {T : ℝ} (hT : 0 ≤ T)
    (hp : ∀ s t, T ≤ t → f (s, t) = f (s, T)) (hm : ∀ s t, t ≤ -T → f (s, t) = f (s, -T)) :
    ∃ C, ∀ x ∈ strip, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := -T) (b := T))).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨C, ?_⟩
  rintro ⟨s, t⟩ ⟨hs, -⟩
  rcases le_total T t with h | h
  · rw [hp s t h]
    exact hC _ ⟨hs, by constructor <;> linarith⟩
  rcases le_total t (-T) with h' | h'
  · rw [hm s t h']
    exact hC _ ⟨hs, by constructor <;> linarith⟩
  · exact hC _ ⟨hs, h', h⟩

/-- Where a map is locally a translate of itself, so is its derivative. -/
theorem fderiv_eq_of_translate {f : ℝ × ℝ → W} {S : Set ℝ} (hS : IsOpen S)
    (h : ∀ s, ∀ t ∈ S, ∀ t' ∈ S, f (s, t) = f (s, t')) (s : ℝ) {t t' : ℝ} (ht : t ∈ S)
    (ht' : t' ∈ S) : fderiv ℝ f (s, t) = fderiv ℝ f (s, t') := by
  have he : f =ᶠ[𝓝 (s, t)] fun y => f (y + (0, t' - t)) := by
    have h1 : ∀ᶠ y : ℝ × ℝ in 𝓝 (s, t), y.2 ∈ S ∧ y.2 + (t' - t) ∈ S := by
      refine (continuous_snd.continuousAt.eventually_mem (hS.mem_nhds ht)).and ?_
      exact (continuous_snd.add continuous_const).continuousAt.eventually_mem
        (hS.mem_nhds (show t + (t' - t) ∈ S by rwa [add_sub_cancel]))
    filter_upwards [h1] with y hy
    rw [Prod.add_def, add_zero]
    exact h y.1 y.2 hy.1 _ hy.2
  rw [he.fderiv_eq, fderiv_comp_add_right]
  simp

/-- The derivative of a map that stops depending on `t` near both ends is bounded on the strip. -/
theorem exists_bound_fderiv_of_constant_ends {f : ℝ × ℝ → W} (hf : ContDiff ℝ ∞ f) {T : ℝ}
    (hT : 0 ≤ T) (hp : ∀ s t, T ≤ t → f (s, t) = f (s, T))
    (hm : ∀ s t, t ≤ -T → f (s, t) = f (s, -T)) :
    ∃ C, ∀ x ∈ strip, ‖fderiv ℝ f x‖ ≤ C :=
  exists_bound_of_constant_ends (hf.continuous_fderiv (by simp)) (T := T + 1) (by linarith)
    (fun s _ ht => fderiv_eq_of_translate (isOpen_Ioi (a := T))
      (fun s a ha b hb => (hp s a (mem_Ioi.1 ha).le).trans (hp s b (mem_Ioi.1 hb).le).symm) s
      (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by linarith)))
    (fun s _ ht => fderiv_eq_of_translate (isOpen_Iio (a := -T))
      (fun s a ha b hb => (hm s a (mem_Iio.1 ha).le).trans (hm s b (mem_Iio.1 hb).le).symm) s
      (mem_Iio.2 (by linarith)) (mem_Iio.2 (by linarith)))

/-- A smooth family of matrices gives a smooth field of real-linear maps of `ℂ^d`. -/
theorem exists_field_of_matrix {M : ℝ × ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hM : ∀ i j, ContDiff ℝ ∞ fun x => M x i j) :
    ∃ G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ContDiff ℝ ∞ G ∧ ∀ x v, G x v = M x *ᵥ v := by
  refine ⟨fun x => LinearMap.toContinuousLinearMap ((Matrix.mulVecLin (M x)).restrictScalars ℝ),
    contDiff_clm_apply_iff.2 fun v => contDiff_pi.2 fun i => ?_, fun x v => rfl⟩
  change ContDiff ℝ ∞ fun x => ∑ j, M x i j * v j
  exact ContDiff.sum fun j _ => (hM i j).mul contDiff_const

/-- Where the gauge is a fixed basis times rotations of speeds `φ`, the operator
`∂/∂s + i ∂/∂t` applied to it is the gauge times `i φ`. -/
theorem fderiv_field_end {M : ℝ × ℝ → Matrix (Fin d) (Fin d) ℂ}
    {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hG : ContDiff ℝ ∞ G)
    (hGM : ∀ x v, G x v = M x *ᵥ v) {E : Matrix (Fin d) (Fin d) ℂ} {φ : Fin d → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hE : ∀ s, ∀ t ∈ S, M (s, t) = E * diagonal fun k => exp ((s * φ k : ℝ) * I))
    (s : ℝ) {t : ℝ} (ht : t ∈ S) (v : Fin d → ℂ) :
    fderiv ℝ G (s, t) (1, 0) v + I • fderiv ℝ G (s, t) (0, 1) v =
      G (s, t) (fun k => (φ k * I) * v k) := by
  have key : ∀ e : ℝ × ℝ, HasDerivAt (fun r : ℝ => G ((s, t) + r • e) v)
      (fderiv ℝ G (s, t) e v) 0 := fun e => by
    have h1 : HasDerivAt (fun r : ℝ => (s, t) + r • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add (s, t)
    have h2 := ((hG.differentiable (by simp) (s, t)).hasFDerivAt).clm_apply
      (hasFDerivAt_const v (s, t))
    simpa [Function.comp_def] using h2.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  have hs : fderiv ℝ G (s, t) (1, 0) v = G (s, t) (fun k => (φ k * I) * v k) := by
    refine (key (1, 0)).unique ?_
    have h : ∀ r : ℝ, G ((s, t) + r • (1, 0)) v =
        fun i => ∑ k, E i k * exp (((s + r) * φ k : ℝ) * I) * v k := fun r => by
      rw [hGM, show (s, t) + r • ((1 : ℝ), (0 : ℝ)) = (s + r, t) by simp, hE _ t ht]
      ext i
      simp [Matrix.mulVec, dotProduct]
    simp only [h, hasDerivAt_pi]
    intro i
    rw [hGM, hE _ t ht]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_diagonal]
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hd : HasDerivAt (fun r : ℝ => exp (((s + r) * φ k : ℝ) * I))
        (exp ((s * φ k : ℝ) * I) * (φ k * I)) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).const_add s).mul_const (φ k)).ofReal_comp.mul_const
        I).cexp
    exact ((hd.const_mul (E i k)).mul_const (v k)).congr_deriv (by ring)
  have ht0 : fderiv ℝ G (s, t) (0, 1) v = 0 := by
    refine (key (0, 1)).unique ((hasDerivAt_const (0 : ℝ) (G (s, t) v)).congr_of_eventuallyEq ?_)
    have : ∀ᶠ r : ℝ in 𝓝 0, t + r ∈ S := (continuous_const.add continuous_id).continuousAt
      |>.eventually_mem (hS.mem_nhds (by simpa using ht))
    filter_upwards [this] with r hr
    rw [show (s, t) + r • ((0 : ℝ), (1 : ℝ)) = (s, t + r) by simp, hGM, hGM, hE _ _ hr, hE _ t ht]
  rw [hs, ht0, smul_zero, add_zero]

/-- **The gauge as a field of linear maps.** -/
theorem exists_gauge_field (hd : 1 ≤ d) {F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)}
    (h₀ : IsTotallyRealPath F₀) (h₁ : IsTotallyRealPath F₁) {θp θm : Fin d → ℝ}
    (hθp : HasEndAngles F₀ F₁ atTop θp) (hθm : HasEndAngles F₀ F₁ atBot θm) :
    ∃ (a₀ a₁ : ℝ) (φm φp : Fin d → ℝ) (G G' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (C T : ℝ),
      IsArgumentChange F₀ a₀ ∧ IsArgumentChange F₁ a₁ ∧
      (∀ k, ∀ n : ℤ, φm k ≠ n * Real.pi) ∧ (∀ k, ∀ n : ℤ, φp k ≠ n * Real.pi) ∧
      ((∑ k, ⌊φp k / Real.pi⌋ - ∑ k, ⌊φm k / Real.pi⌋ : ℤ) : ℝ) =
        (a₁ - a₀ - ∑ k, θp k + ∑ k, θm k) / Real.pi ∧
      ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ G' ∧
      (∀ x v, G' x (G x v) = v) ∧ (∀ x v, G x (G' x v) = v) ∧
      (∀ x v, G x (I • v) = I • G x v) ∧
      (∀ x ∈ strip, ‖G x‖ ≤ C ∧ ‖fderiv ℝ G x‖ ≤ C) ∧
      (∀ x ∈ strip, ‖G' x‖ ≤ C ∧ ‖fderiv ℝ G' x‖ ≤ C) ∧
      (∀ t v, G (0, t) v ∈ F₀ t ↔ ∀ k, (v k).im = 0) ∧
      (∀ t v, G (1, t) v ∈ F₁ t ↔ ∀ k, (v k).im = 0) ∧
      (∀ x : ℝ × ℝ, T ≤ x.2 → ∀ v, G' x (fderiv ℝ G x (1, 0) v +
        I • fderiv ℝ G x (0, 1) v) = fun k => (φp k * I) * v k) ∧
      (∀ x : ℝ × ℝ, x.2 ≤ -T → ∀ v, G' x (fderiv ℝ G x (1, 0) v +
        I • fderiv ℝ G x (0, 1) v) = fun k => (φm k * I) * v k) := by
  obtain ⟨a₀, a₁, M, Em, Ep, φm, φp, T, ha₀, ha₁, hT, hMs, hMd, hM0, hM1, hMm, hMp, hφm, hφp,
    hind⟩ := exists_gauge hd h₀ h₁ hθp hθm
  obtain ⟨G, hG, hGM⟩ := exists_field_of_matrix hMs
  obtain ⟨G', hG', hG'M⟩ := exists_field_of_matrix (contDiff_matrix_inv hMs hMd)
  have hinv : ∀ x v, G' x (G x v) = v := fun x v => by
    rw [hG'M, hGM, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hMd x).isUnit,
      Matrix.one_mulVec]
  have hinv' : ∀ x v, G x (G' x v) = v := fun x v => by
    rw [hGM, hG'M, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hMd x).isUnit,
      Matrix.one_mulVec]
  have hcp : ∀ s t, T ≤ t → M (s, t) = M (s, T) := fun s t ht => by
    rw [hMp s t ht, hMp s T le_rfl]
  have hcm : ∀ s t, t ≤ -T → M (s, t) = M (s, -T) := fun s t ht => by
    rw [hMm s t ht, hMm s (-T) le_rfl]
  have hend : ∀ {H : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
      {N : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ},
      (∀ x v, H x v = N (M x) *ᵥ v) →
      (∀ s t, T ≤ t → H (s, t) = H (s, T)) ∧ ∀ s t, t ≤ -T → H (s, t) = H (s, -T) := fun hH =>
    ⟨fun s t ht => ContinuousLinearMap.ext fun v => by rw [hH, hH, hcp s t ht],
      fun s t ht => ContinuousLinearMap.ext fun v => by rw [hH, hH, hcm s t ht]⟩
  obtain ⟨hGp, hGm⟩ := hend (N := id) hGM
  obtain ⟨hG'p, hG'm⟩ := hend (N := fun A => A⁻¹) hG'M
  obtain ⟨C₁, hC₁⟩ := exists_bound_of_constant_ends hG.continuous hT.le hGp hGm
  obtain ⟨C₂, hC₂⟩ := exists_bound_fderiv_of_constant_ends hG hT.le hGp hGm
  obtain ⟨C₃, hC₃⟩ := exists_bound_of_constant_ends hG'.continuous hT.le hG'p hG'm
  obtain ⟨C₄, hC₄⟩ := exists_bound_fderiv_of_constant_ends hG' hT.le hG'p hG'm
  refine ⟨a₀, a₁, φm, φp, G, G', max (max C₁ C₂) (max C₃ C₄), T + 1, ha₀, ha₁, hφm, hφp, hind,
    hG, hG', hinv, hinv', fun x v => by rw [hGM, hGM, Matrix.mulVec_smul],
    fun x hx => ⟨(hC₁ x hx).trans (by simp), (hC₂ x hx).trans (by simp)⟩,
    fun x hx => ⟨(hC₃ x hx).trans (by simp), (hC₄ x hx).trans (by simp)⟩,
    fun t v => by rw [hGM]; exact hM0 t v, fun t v => by rw [hGM]; exact hM1 t v,
    fun x hx v => ?_, fun x hx v => ?_⟩
  · obtain ⟨s, t⟩ := x
    rw [fderiv_field_end hG hGM isOpen_Ioi (fun s t ht => hMp s t (mem_Ioi.1 ht).le) s
      (mem_Ioi.2 (by dsimp only at hx; linarith)) v, hinv]
  · obtain ⟨s, t⟩ := x
    rw [fderiv_field_end hG hGM isOpen_Iio (fun s t ht => hMm s t (mem_Iio.1 ht).le) s
      (mem_Iio.2 (by dsimp only at hx; linarith)) v, hinv]

end FloerAnalysis.CR
