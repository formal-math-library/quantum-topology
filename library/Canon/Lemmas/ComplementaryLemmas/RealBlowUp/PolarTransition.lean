/-
Two maps with polar coordinates around the same submanifold differ by a smooth map.
-/
import Canon.Lemmas.ComplementaryLemmas.RealBlowUp.PolarChart

/-!
# The transition map of two polar coordinates

Let `π₁ : B₁ → X` and `π₂ : B₂ → X` have polar coordinates around the same submanifold `ι : Y → X`,
near points `b₁` and `b₂` of radius zero over the same point of `Y` and with the same ray of the
normal space.  Near `b₁` there is a smooth map `f` to `B₂` with `π₂ ∘ f = π₁`, which sends `b₁` to
`b₂` and preserves the rays of all points of radius zero.
-/

open Set Metric Module Manifold Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.RealBlowUp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {B₁ : Type*} [TopologicalSpace B₁] [ChartedSpace H₁ B₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {B₂ : Type*} [TopologicalSpace B₂] [ChartedSpace H₂ B₂]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {G : Type*}
  [TopologicalSpace G] {K : ModelWithCorners ℝ F G} [K.Boundaryless] {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold K ∞ Y] {k m : ℕ}

/-- **The transition map of two polar coordinates.** -/
theorem IsPolarAt.exists_transition {ι : Y → X} {π₁ : B₁ → X} {Φ₁ : Y × 𝔼 (k + 1) → X}
    {θ₁ : B₁ → Y × EuclideanHalfSpace 1 × 𝕊 k} {b₁ : B₁} {π₂ : B₂ → X}
    {Φ₂ : Y × 𝔼 (m + 1) → X} {θ₂ : B₂ → Y × EuclideanHalfSpace 1 × 𝕊 m} {b₂ : B₂}
    (h₁ : IsPolarAt I I₁ K ι π₁ Φ₁ θ₁ b₁) (h₂ : IsPolarAt I I₂ K ι π₂ Φ₂ θ₂ b₂)
    (hy : (θ₂ b₂).1 = (θ₁ b₁).1)
    (hr : SameRay ℝ (normalDir I K ι Φ₁ (θ₁ b₁).1 ((θ₁ b₁).2.2 : 𝔼 (k + 1)))
      (normalDir I K ι Φ₂ (θ₁ b₁).1 ((θ₂ b₂).2.2 : 𝔼 (m + 1)))) :
    ∃ f : B₁ → B₂, f b₁ = b₂ ∧ ContMDiffAt I₁ I₂ ∞ f b₁ ∧ ∀ᶠ c in 𝓝 b₁, π₂ (f c) = π₁ c ∧
      (halfLineCoord (θ₁ c).2.1 = 0 → (θ₂ (f c)).1 = (θ₁ c).1 ∧ halfLineCoord (θ₂ (f c)).2.1 = 0 ∧
        SameRay ℝ (normalDir I K ι Φ₁ (θ₁ c).1 ((θ₁ c).2.2 : 𝔼 (k + 1)))
          (normalDir I K ι Φ₂ (θ₁ c).1 ((θ₂ (f c)).2.2 : 𝔼 (m + 1)))) := by
  have hn₂ : IsNormalAt I K ι Φ₂ (θ₁ b₁).1 := hy ▸ h₂.isNormalAt
  obtain ⟨Ψ, hΨ, hΨ0⟩ := h₁.isNormalAt.exists_transition hn₂
  have hd : normalDeriv K Ψ (θ₁ b₁).1 (θ₁ b₁).2.2 ≠ 0 := fun h0 => by
    have h3 := hΨ0.self_of_nhds.2 ((θ₁ b₁).2.2 : 𝔼 (k + 1))
    rw [h0, map_zero] at h3
    exact ne_zero_of_mem_unit_sphere (θ₁ b₁).2.2
      ((map_eq_zero_iff _ h₁.isNormalAt.normalDir_injective).1 h3)
  obtain ⟨L, hL, hL'⟩ := exists_contMDiffAt_lift K h₁.radius (hΨ.mono fun _ h => h.1)
    (hΨ0.mono fun _ h => h.1) hd
  -- the point `b₁` goes to `b₂`
  have hpL : polar (L (θ₁ b₁)) = ((θ₁ b₁).1, 0) := by
    rw [hL'.self_of_nhds.1, h₁.polar_eq, hΨ0.self_of_nhds.1]
  have hL₀ : L (θ₁ b₁) = θ₂ b₂ := by
    obtain ⟨c, hc, hcw⟩ := hL'.self_of_nhds.2 h₁.radius
    refine Prod.ext ((congrArg Prod.fst hpL).trans hy.symm) (Prod.ext (halfLine_ext ?_) ?_)
    · exact (polar_snd_eq_zero_iff.1 (congrArg Prod.snd hpL)).trans h₂.radius.symm
    · rw [hΨ0.self_of_nhds.2, hcw, map_smul] at hr
      have h3 := hr.pos_smul_left (inv_pos.2 hc)
      rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h3
      have h4 := (Function.Injective.sameRay_map_iff hn₂.normalDir_injective).1 h3
      exact Subtype.ext (h4.eq_of_norm_eq ((mem_sphere_zero_iff_norm.1 (L (θ₁ b₁)).2.2.2).trans
        (mem_sphere_zero_iff_norm.1 (θ₂ b₂).2.2.2).symm))
  let τ := h₂.isLocalDiffeomorphAt.localInverse
  have hτ : L (θ₁ b₁) ∈ τ.source := hL₀ ▸ h₂.isLocalDiffeomorphAt.localInverse_mem_source
  have hf₀ : τ (L (θ₁ b₁)) = b₂ := by
    rw [hL₀]
    exact h₂.isLocalDiffeomorphAt.localInverse_left_inv
      h₂.isLocalDiffeomorphAt.localInverse_mem_target
  have hLθ : ContMDiffAt I₁ (polarModel K m) ∞ (L ∘ θ₁) b₁ :=
    hL.comp b₁ h₁.isLocalDiffeomorphAt.contMDiffAt
  have hf : ContMDiffAt I₁ I₂ ∞ (τ ∘ L ∘ θ₁) b₁ :=
    (τ.contMDiffOn.contMDiffAt (τ.open_source.mem_nhds hτ)).comp b₁ hLθ
  refine ⟨τ ∘ L ∘ θ₁, hf₀, hf, ?_⟩
  have hθ : Tendsto θ₁ (𝓝 b₁) (𝓝 (θ₁ b₁)) :=
    h₁.isLocalDiffeomorphAt.contMDiffAt.continuousAt.tendsto
  have hf' : Tendsto (τ ∘ L ∘ θ₁) (𝓝 b₁) (𝓝 b₂) := by
    have := hf.continuousAt.tendsto
    rwa [show (τ ∘ L ∘ θ₁) b₁ = b₂ from hf₀] at this
  have hpθ : Tendsto (fun c => polar (θ₁ c)) (𝓝 b₁) (𝓝 ((θ₁ b₁).1, 0)) := by
    rw [← h₁.polar_eq]
    exact ((contMDiff_polar K).continuous.tendsto _).comp hθ
  have hfst : Tendsto (fun c => (θ₁ c).1) (𝓝 b₁) (𝓝 (θ₁ b₁).1) :=
    continuous_fst.continuousAt.tendsto.comp hθ
  filter_upwards [hLθ.continuousAt.eventually_mem (τ.open_source.mem_nhds hτ),
    hf'.eventually h₂.eventually_eq, h₁.eventually_eq, hθ.eventually hL', hpθ.eventually hΨ,
    hfst.eventually hΨ0] with c hc₁ hc₂ hc₃ hc₄ hc₅ hc₆
  have hc : θ₂ (τ (L (θ₁ c))) = L (θ₁ c) := h₂.isLocalDiffeomorphAt.localInverse_right_inv hc₁
  refine ⟨?_, fun hr => ?_⟩
  · refine hc₂.trans ?_
    show Φ₂ (polar (θ₂ (τ (L (θ₁ c))))) = _
    rw [hc, hc₄.1, hc₅.2, hc₃]
  · have hp : polar (L (θ₁ c)) = ((θ₁ c).1, 0) := by
      rw [hc₄.1, show polar (θ₁ c) = ((θ₁ c).1, 0) from Prod.ext rfl (polar_snd_eq_zero_iff.2 hr)]
      exact hc₆.1
    obtain ⟨a, ha, haw⟩ := hc₄.2 hr
    show (θ₂ (τ (L (θ₁ c)))).1 = _ ∧ halfLineCoord (θ₂ (τ (L (θ₁ c)))).2.1 = 0 ∧ SameRay ℝ _
      (normalDir I K ι Φ₂ (θ₁ c).1 ((θ₂ (τ (L (θ₁ c)))).2.2 : 𝔼 (m + 1)))
    rw [hc]
    refine ⟨congrArg Prod.fst hp, polar_snd_eq_zero_iff.1 (congrArg Prod.snd hp), ?_⟩
    have h3 := hc₆.2 ((θ₁ c).2.2 : 𝔼 (k + 1))
    rw [haw, map_smul] at h3
    rw [h3]
    exact SameRay.sameRay_pos_smul_left _ ha

end ComplementaryLemmas.RealBlowUp
