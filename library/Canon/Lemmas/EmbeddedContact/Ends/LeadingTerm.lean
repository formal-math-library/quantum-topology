/-
The leading term of the difference of two holomorphic half-cylinders.
-/
import Canon.Lemmas.EmbeddedContact.Ends.LinearLeadingTerm
import Canon.Lemmas.EmbeddedContact.Ends.NormalEquation
import Canon.Lemmas.EmbeddedContact.Ends.Sheets

/-!
# The difference of two half-cylinders

Far out two holomorphic half-cylinders that converge to the cylinder over the same nondegenerate
orbit are graphs of functions of height and angle.  Either the graphs agree, or the difference of
the functions has a leading term, an eigenfunction of the operator of the orbit times an exponential
function of the height.  The distance of one half-cylinder from the graph of the other satisfies a
linear equation, and solutions of linear equations have leading terms.

## Main results

* `EmbeddedContact.Ends.IsHalfCylinder.exists_leading_term`: the leading term.
-/

open Complex Filter Topology Set
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Ends

/-- The derivative of a function which changes by a constant over a period is periodic. -/
private theorem fderiv_add_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {c : F} {s₀ : ℝ} (hf : ∀ s t, s₀ < s → f (s, t + 1) = f (s, t) + c) {s t : ℝ}
    (hs : s₀ < s) : fderiv ℝ f (s, t + 1) = fderiv ℝ f (s, t) := by
  have h1 : (fun z => f (z + (0, 1))) =ᶠ[𝓝 (s, t)] fun z => f z + c :=
    mem_of_superset ((isOpen_lt_fst s₀).mem_nhds hs) fun z hz => by
      simpa [Prod.add_def] using hf z.1 z.2 hz
  simpa [fderiv_comp_add_right] using h1.fderiv_eq (𝕜 := ℝ)

/-- A leading term in coordinates close to a translation. -/
theorem hasDecay_exp_smul_comp {δ a₀ : ℝ} {ψ : ℝ × ℝ → ℝ × ℝ}
    (hψ : HasDecay δ fun z => ψ z - (z + (a₀, 0))) (hδ : 0 ≤ δ) (μ : ℝ) (e : loops) :
    HasDecay (δ - μ) fun z => Real.exp (μ * (ψ z).1) • (e : ℝ → ℂ) (ψ z).2 -
      Real.exp (μ * (z.1 + a₀)) • (e : ℝ → ℂ) z.2 := by
  have h1 := hψ.comp_periodic hδ (Φ := fun p => Real.exp (μ * (p.2.1 + a₀)) •
    (e : ℝ → ℂ) (p.1 + p.2.2) - Real.exp (μ * a₀) • (e : ℝ → ℂ) p.1) ?_ (fun t x => ?_) fun t => ?_
  · refine (((hasDecay_exp μ).bilin h1 (.lsmul ℝ ℝ)).mono (by linarith)).congr
      (.of_forall fun z => ?_)
    simp only [ContinuousLinearMap.lsmul_apply, smul_sub, smul_smul, ← Real.exp_add, Prod.fst_sub,
      Prod.snd_sub, Prod.fst_add, Prod.snd_add, add_zero, add_sub_cancel]
    ring_nf
  · exact ((contDiff_const.mul (contDiff_snd.fst.add contDiff_const)).exp.smul
      ((contDiff_loop e).comp (contDiff_fst.add contDiff_snd.snd))).sub
        (((contDiff_loop e).comp contDiff_fst).const_smul _)
  · simp only [add_right_comm t, periodic_loop e _]
  · simp

/-- Two functions with the same graph agree far out. -/
theorem IsSheet.eventuallyEq {u : ℝ × ℝ → ℝ × ℝ × ℂ} {h h' : ℝ × ℝ → ℂ} (hh : IsSheet u h)
    (hh' : IsSheet u h') : h =ᶠ[comap Prod.fst atTop] h' := by
  obtain ⟨s₁, hs₁⟩ := eventually_comap_fst.1 hh'.eventually_eq
  filter_upwards [hh.eventually_exists s₁] with y ⟨z, hz, hzy⟩
  have h1 := hs₁ z hz
  rwa [hzy] at h1

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} (hK : IsTubeStructure K)

/-- The distance of a half-cylinder from a holomorphic graph vanishes or has a leading term. -/
private theorem exists_leading_term_sub {u : ℝ × ℝ → ℝ × ℝ × ℂ} {s₀ δ a₀ σ₀ : ℝ} (hδ : 0 < δ)
    (hu : IsHalfCylinder K s₀ u) (hd : HasDecay δ fun z => u z - (z.1 + a₀, z.2, 0))
    {h : ℝ × ℝ → ℂ} (hh : HasDecay δ h) (hp : ∀ σ τ, σ₀ < σ → h (σ, τ + 1) = h (σ, τ))
    (hg : ∀ᶠ y in comap Prod.fst atTop, ∀ X, graphPart (fderiv ℝ h y) X = 0 →
      graphPart (fderiv ℝ h y) (K (y.2, h y) X) = 0) :
    (fun z => (u z).2.2 - h (planePart (u z))) =ᶠ[comap Prod.fst atTop] 0 ∨
      ∃ (μ : ℝ) (e : loops) (ρ : ℝ), μ ≤ 0 ∧ e ≠ 0 ∧
        loopOperator hK.isSymmetricLoop e = μ • e ∧ 0 < ρ ∧ HasDecay (ρ - μ) fun z =>
          (u z).2.2 - h (planePart (u z)) - Real.exp (μ * z.1) • (e : ℝ → ℂ) z.2 := by
  have hψ := hasDecay_planePart hd
  have hx : HasDecay δ fun z => (u z).2.1 - z.2 :=
    hd.clm (ContinuousLinearMap.fst ℝ ℝ ℂ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))
  have hw : HasDecay δ fun z => h (planePart (u z)) := hψ.comp_translation hh hδ.le
  have hL : HasDecay δ fun z => fderiv ℝ h (planePart (u z)) := hψ.comp_translation hh.fderiv hδ.le
  have hv : HasDecay δ fun z => (u z).2.2 - h (planePart (u z)) :=
    ((hd.clm (ContinuousLinearMap.snd ℝ ℝ ℂ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))).sub hw).congr
      (.of_forall fun z => by simp)
  have hY : HasDecay δ fun z => fderiv ℝ u z (0, 1) - (0, 1, 0) := by
    refine (hd.fderiv.clm (.apply ℝ (ℝ × ℝ × ℂ) ((0, 1) : ℝ × ℝ))).congr ?_
    filter_upwards [eventually_lt_fst s₀] with z hz
    have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).add_const a₀).prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).prodMk (hasFDerivAt_const (0 : ℂ) z))
    simp [((hu.hasFDerivAt hz).fun_sub h1).fderiv]
  have h1 := hasDecay_quotientStructure hK hδ.le hx hw hL
  have h2 := hasDecay_meanStructure hK hδ.le hx hw hL hv hY
  simp only [add_sub_cancel] at h1 h2
  obtain ⟨s₁, hs₁⟩ := hv.exists_contDiffOn
  obtain ⟨s₂, hs₂⟩ := eventually_comap_fst.1 ((eventually_lt_fst s₀).and ((eventually_lt_fst s₁).and
    (((hv.tendsto hδ).norm.eventually_le_const (show ‖(0 : ℂ)‖ < 1 by simp)).and
      ((hψ.tendsto_comap_fst hδ).eventually
        ((eventually_lt_fst σ₀).and (hg.and hh.eventually_contDiffAt))))))
  have hu1 (s t : ℝ) (hs : s₂ < s) : u (s, t + 1) = u (s, t) + (0, 1, 0) :=
    hu.map_add_one s t (hs₂ (s, t) hs).1
  have hp1 (s t : ℝ) (hs : s₂ < s) : h (planePart (u (s, t + 1))) = h (planePart (u (s, t))) := by
    rw [hu1 s t hs, ← hp _ _ (hs₂ (s, t) hs).2.2.2.1]
    exact congrArg h (Prod.ext (add_zero _) rfl)
  have hp2 (s t : ℝ) (hs : s₂ < s) :
      fderiv ℝ h (planePart (u (s, t + 1))) = fderiv ℝ h (planePart (u (s, t))) := by
    rw [hu1 s t hs, ← fderiv_add_one (c := 0) (fun s t hs => by rw [hp s t hs, add_zero])
      (hs₂ (s, t) hs).2.2.2.1]
    exact congrArg (fderiv ℝ h) (Prod.ext (add_zero _) rfl)
  refine exists_leading_term_linear hK.isSymmetricLoop hδ h1 h2 (s₀ := s₂) (B := 1)
    (fun z v hz => ?_) (hs₁.mono fun z hz => (hs₂ z hz).2.1) (fun s t hs => ?_) (fun s t hs => ?_)
    (fun s t hs => ?_) (fun z hz => ?_) fun z hz => (hs₂ z hz).2.2.1
  · exact quotientStructure_apply_apply (hs₂ z hz).2.2.2.2.1 (hK.apply_apply _) v
  · rw [hp1 s t hs, hp2 s t hs]
    simp [hu1 s t hs, hK.periodic]
  · rw [hp1 s t hs, hp2 s t hs]
    simp [hu1 s t hs, fderiv_add_one hu1 hs, meanStructure, hK.periodic]
  · rw [hp1 s t hs]
    simp [hu1 s t hs]
  · obtain ⟨h3, -, -, -, h4, h5⟩ := hs₂ z hz
    exact normal_equation hK hu h3 (h5.differentiableAt (by simp)) h4

/-- **The leading term of the difference of two half-cylinders.**  Far out, two holomorphic
half-cylinders at a nondegenerate orbit are graphs of functions which agree, or which differ by an
eigenfunction of the operator of the orbit times an exponential function, up to faster decay. -/
theorem IsHalfCylinder.exists_leading_term
    (hn : Function.Injective (loopOperator hK.isSymmetricLoop)) {u u' : ℝ × ℝ → ℝ × ℝ × ℂ}
    {s₀ s₀' : ℝ} (hu : IsHalfCylinder K s₀ u) (hu' : IsHalfCylinder K s₀' u') {h h' : ℝ × ℝ → ℂ}
    (hh : IsSheet u h) (hh' : IsSheet u' h') :
    h =ᶠ[comap Prod.fst atTop] h' ∨ ∃ (μ : ℝ) (e : loops) (ρ : ℝ), μ < 0 ∧ e ≠ 0 ∧
      loopOperator hK.isSymmetricLoop e = μ • e ∧ 0 < ρ ∧
        HasDecay (ρ - μ) fun z => h z - h' z - Real.exp (μ * z.1) • (e : ℝ → ℂ) z.2 := by
  obtain ⟨δ₁, hδ₁, a₁, h1⟩ := hu.exists_hasDecay hK hn
  obtain ⟨δ₂, hδ₂, a₂, h2⟩ := hu'.exists_hasDecay hK hn
  have hd {u : ℝ × ℝ → ℝ × ℝ × ℂ} {s₀ : ℝ} (hu : IsHalfCylinder K s₀ u) {h : ℝ × ℝ → ℂ}
      (hh : IsSheet u h) : ∃ δ > 0, HasDecay δ h := by
    obtain ⟨h₁, h1, δ, hδ, h2⟩ := hu.exists_isSheet hK hn
    exact ⟨δ, hδ, h2.congr (hh.eventuallyEq h1)⟩
  obtain ⟨δ₃, hδ₃, h3⟩ := hd hu hh
  obtain ⟨_, -, h4⟩ := hd hu' hh'
  obtain ⟨σ₀, hσ₀⟩ := hh.exists_periodic
  set δ := min δ₂ δ₃
  have hδ : 0 < δ := lt_min hδ₂ hδ₃
  replace h2 : HasDecay δ fun z => u' z - (z.1 + a₂, z.2, 0) := h2.mono (min_le_left _ _)
  obtain h5 | ⟨μ, e, ρ, hμ, he, hμe, hρ, h5⟩ := exists_leading_term_sub hK hδ hu' h2
    (h3.mono (min_le_right _ _)) hσ₀ (hh.eventually_graphPart hK hu hδ₁ h1 h3)
  · left
    obtain ⟨s₁, hs₁⟩ := eventually_comap_fst.1 h5
    filter_upwards [hh'.eventually_exists s₁] with y ⟨z, hz, hzy⟩
    have h6 : (u' z).2.2 = h (planePart (u' z)) := sub_eq_zero.1 (hs₁ z hz)
    rw [hzy] at h6
    exact h6.symm
  right
  refine ⟨μ, -(Real.exp (-(μ * a₂)) • e), min ρ δ, hμ.lt_of_ne fun h0 => he (hn ?_), by simpa, ?_,
    lt_min hρ hδ, ?_⟩
  · rw [hμe, h0, zero_smul, map_zero]
  · rw [map_neg, map_smul, hμe, smul_neg, smul_comm]
  obtain ⟨σ₁, hσ₁⟩ := h3.exists_contDiffOn
  obtain ⟨σ₂, hσ₂⟩ := h4.exists_contDiffOn
  have hψ := hasDecay_planePart h2
  refine HasDecay.of_comp hδ hψ (fun s => ?_) (σ₀ := max σ₁ σ₂) ?_ ?_
  · exact (hh'.eventually_exists s).mono fun y ⟨z, hz, hzy⟩ =>
      ⟨z, hz, by rw [hzy, planePart_apply]⟩
  · exact ((hσ₁.mono (lt_fst_subset (le_max_left _ _))).sub (hσ₂.mono (lt_fst_subset
      (le_max_right _ _)))).sub ((contDiff_const.mul contDiff_fst).exp.smul
        ((contDiff_loop _).comp contDiff_snd)).contDiffOn
  · refine ((h5.neg.mono (sub_le_sub_right (min_le_left ρ δ) μ)).sub ((hasDecay_exp_smul_comp hψ
      hδ.le μ (-(Real.exp (-(μ * a₂)) • e))).mono (sub_le_sub_right (min_le_right ρ δ) μ))).congr ?_
    filter_upwards [hh'.eventually_eq] with z hz
    have h6 : Real.exp (μ * (z.1 + a₂)) * Real.exp (-(μ * a₂)) = Real.exp (μ * z.1) := by
      rw [← Real.exp_add]
      ring_nf
    simp only [planePart_apply, ← hz, Submodule.coe_neg, Submodule.coe_smul, Pi.neg_apply,
      Pi.smul_apply, smul_neg, smul_smul, h6]
    abel

end EmbeddedContact.Ends
