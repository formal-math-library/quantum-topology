/-
Lifts above the level and on discs of the surface.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.LogBeside
import Canon.Lemmas.FloerAnalysis.SpinClass.LowerLift

/-!
# Lifts above the level and on discs

A map without zeros has a lift over the points which reach the upper handlebody within a given
time (`FloerAnalysis.SpinPairing.exists_lift_above`) and over an embedded disc
(`FloerAnalysis.SpinPairing.exists_disc_lift`), and against the latter two lifts of one map on the
disc turn equally often round its rim (`FloerAnalysis.SpinPairing.winds_factor_disc`).
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Function PoleDegree EulerVect FloerAnalysis.SpinClass
  FloerAnalysis.SpinClass.LowerFlow

noncomputable section

namespace FloerAnalysis.SpinPairing

section Disc

variable {M : Type*} [TopologicalSpace M] {j : ℂ → M} {c : ℂ} {ρ : ℝ}

/-- **A lift on an embedded disc.** -/
theorem exists_disc_lift [T2Space M] (hρ : 0 < ρ) (hj : ContinuousOn j (closedBall c ρ))
    (hinj : InjOn j (closedBall c ρ)) {N : M → ℝ × ℂ}
    (hN : ContinuousOn N (j '' closedBall c ρ)) (h0 : ∀ q ∈ j '' closedBall c ρ, N q ≠ 0) :
    ∃ r : M → ℂ × ℂ, ContinuousOn r (j '' closedBall c ρ) ∧
      ∀ q ∈ j '' closedBall c ρ, IsSpinor (N q) (r q) ∧ r q ≠ 0 := by
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have hmem : ∀ ζ ∈ closedBall (0 : ℂ) 1, c + ρ * ζ ∈ closedBall c ρ := fun ζ hζ => by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ.le]
    exact mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.1 hζ)
  have hback : ∀ u ∈ closedBall c ρ, (u - c) / ρ ∈ closedBall (0 : ℂ) 1 := fun u hu => by
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le,
      div_le_one hρ]
    exact mem_closedBall_iff_norm.1 hu
  obtain ⟨σ, hσ, hσp⟩ := exists_hasPoleDegree_lift (f := fun ζ => N (j (c + ρ * ζ)))
    (hN.comp (hj.comp (by fun_prop) hmem) fun ζ hζ => mem_image_of_mem _ (hmem ζ hζ))
    fun ζ hζ => h0 _ (mem_image_of_mem _ (hmem ζ hζ))
  set r : M → ℂ × ℂ := fun q => σ ((invFunOn j (closedBall c ρ) q - c) / ρ)
  have hr : ∀ u ∈ closedBall c ρ, r (j u) = σ ((u - c) / ρ) := fun u hu => by
    simp only [r]
    rw [hinj.leftInvOn_invFunOn hu]
  refine ⟨r, continuousOn_image_of_comp (isCompact_closedBall c ρ) hj
    ((hσ.comp (by fun_prop) hback).congr hr), ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  rw [hr u hu]
  have h := hσp _ (hback u hu)
  rwa [mul_div_cancel₀ _ hρ', add_sub_cancel] at h

/-- **Two lifts against one round the rim.**  Two lifts of one map on a disc turn equally often
against a third lift round the rim. -/
theorem winds_factor_disc (hρ : 0 < ρ) (hj : ContinuousOn j (closedBall c ρ)) {n N : M → ℝ × ℂ}
    (hn : ∀ q ∈ j '' closedBall c ρ, n q ≠ 0)
    (hrim : ∀ θ, n (j (c + ρ * rim θ)) = N (j (c + ρ * rim θ)))
    {s₁ s₂ r : M → ℂ × ℂ} (hs₁ : ContinuousOn s₁ (j '' closedBall c ρ))
    (hs₁p : ∀ q ∈ j '' closedBall c ρ, IsSpinor (n q) (s₁ q) ∧ s₁ q ≠ 0)
    (hs₂ : ContinuousOn s₂ (j '' closedBall c ρ))
    (hs₂p : ∀ q ∈ j '' closedBall c ρ, IsSpinor (n q) (s₂ q) ∧ s₂ q ≠ 0)
    (hr : ∀ θ, IsSpinor (N (j (c + ρ * rim θ))) (r (j (c + ρ * rim θ))) ∧
      r (j (c + ρ * rim θ)) ≠ 0)
    {k : ℤ} (hk : Winds (fun θ => spinorFactor (r (j (c + ρ * rim θ))) (s₁ (j (c + ρ * rim θ)))) k) :
    Winds (fun θ => spinorFactor (r (j (c + ρ * rim θ))) (s₂ (j (c + ρ * rim θ)))) k := by
  have hm : MapsTo j (closedBall c ρ) (j '' closedBall c ρ) := mapsTo_image _ _
  have hfac : ∀ u ∈ closedBall c ρ, s₂ (j u) = (spinorFactor (s₁ (j u)) (s₂ (j u)) * (s₁ (j u)).1,
      spinorFactor (s₁ (j u)) (s₂ (j u)) * (s₁ (j u)).2) := fun u hu =>
    eq_spinorFactor (hn _ (hm hu)) (hs₁p _ (hm hu)).1 (hs₁p _ (hm hu)).2 (hs₂p _ (hm hu)).1
  have hη : ∀ θ, c + (ρ : ℂ) * rim θ ∈ closedBall c ρ := fun θ => by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, norm_rim, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have h0 : Winds (fun θ => spinorFactor (s₁ (j (c + ρ * rim θ))) (s₂ (j (c + ρ * rim θ)))) 0 :=
    winds_zero_of_convex (μ := fun u => spinorFactor (s₁ (j u)) (s₂ (j u)))
      (convex_closedBall c ρ)
      (continuousOn_spinorFactor (hs₁.comp hj hm) (hs₂.comp hj hm) fun u hu => (hs₁p _ (hm hu)).2)
      (fun u hu e => (hs₂p _ (hm hu)).2 (by rw [hfac u hu, e]; simp))
      (η := fun θ => c + ρ * rim θ) (continuous_const.add (continuous_const.mul continuous_rim)) hη fun θ => by simp only [periodic_rim θ]
  have h := h0.mul hk
  rw [zero_add] at h
  refine (congrArg (Winds · k) (funext fun θ => ?_)).mp h
  obtain ⟨hrs, hr0⟩ := hr θ
  have hs₁' := (hs₁p _ (hm (hη θ))).1
  rw [hrim θ] at hs₁'
  have hN0 : N (j (c + ρ * rim θ)) ≠ 0 := hrim θ ▸ hn _ (hm (hη θ))
  have e := eq_spinorFactor hN0 hrs hr0 hs₁'
  conv_rhs => arg 2; rw [hfac _ (hη θ)]
  generalize spinorFactor (s₁ (j (c + ρ * rim θ))) (s₂ (j (c + ρ * rim θ))) = μ
  conv_rhs => rw [e]
  simp only [← mul_assoc]
  exact (spinorFactor_mul hr0 _).symm

end Disc

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {g : ℕ} {w w' : ∀ q : M, TangentSpace (𝓡 3) q}

/-- **A lift above the level.** -/
theorem exists_lift_above (F : LowerFlow w g) (G : LowerFlow w' g)
    (hG : ∀ q, F.c ≤ F.f q → q ∈ G.below) {n : M → ℝ × ℂ} (hn : Continuous n)
    (hn0 : ∀ q, n q ≠ 0) (T : ℝ) :
    ∃ s : M → ℂ × ℂ, ContinuousOn s {q | F.c ≤ F.f (F.Θ T q)} ∧
      ∀ q, F.c ≤ F.f (F.Θ T q) → IsSpinor (n q) (s q) ∧ s q ≠ 0 := by
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact R3 M
  let : PseudoMetricSpace M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric M
  obtain ⟨s₀, hs₀, hs₀p⟩ := G.exists_lift_below hn hn0
  have hK : IsCompact {q | F.c ≤ F.f (F.Θ T q)} := (isClosed_le continuous_const
    (F.f_smooth.continuous.comp (F.continuous_flow_at T))).isCompact
  obtain ⟨s, hs, hsp, -⟩ := exists_lift_rel hK (f := fun p : ℝ × M => n (F.Θ (p.1 * T) p.2))
    (hn.comp (F.continuous_flow.comp
      ((continuous_fst.mul continuous_const).prodMk continuous_snd))).continuousOn
    (fun p _ => hn0 _) (hs₀.comp (F.continuous_flow_at T).continuousOn fun q hq => hG _ hq)
    fun q hq => by
      simp only [one_mul, comp_apply]
      exact hs₀p _ (hG _ hq)
  exact ⟨s, hs, fun q hq => by simpa [F.flow_zero] using hsp q hq⟩

end FloerAnalysis.SpinPairing
