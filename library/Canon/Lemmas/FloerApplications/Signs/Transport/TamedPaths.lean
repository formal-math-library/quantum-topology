/-
Paths tamed for two tori are joined through the complex structure.
-/
import Canon.Lemmas.Sutured.Orientations.JoiningPaths
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SignRatio

/-!
# The set of all tamed paths

The topology of paths sees only the members at the times of the unit interval.  So any two tamed
paths are joined by scaling through the complex structure, and along a deformation of
representatives over tamed paths every operator has framings and a transported sign.

## Main results

* `FarFloer.Signs.continuousOn_congr_unit`: only the times of the unit interval matter.
* `FarFloer.Signs.exists_joiningPath_of_tamed`: tamed paths are joined.
* `FarFloer.Signs.hasTransports_of_tamed`: the transports.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {Tα Tβ : Set X}

/-- A family whose members agree on the unit interval with those of a continuous family is
continuous. -/
theorem continuousOn_congr_unit {P : Type*} [TopologicalSpace P] {K : Set P}
    {J J' : P → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : ContinuousOn J K)
    (h : ∀ τ ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, J' τ s = J τ s) : ContinuousOn J' K := by
  intro τ₀ hτ₀
  have h₀ := hJ τ₀ hτ₀
  rw [ContinuousWithinAt] at h₀ ⊢
  simp only [nhds_iInf, Filter.tendsto_iInf, nhds_induced, Filter.tendsto_comap_iff] at h₀ ⊢
  intro x₀ k
  have h₁ := h₀ x₀ k
  rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn] at h₁ ⊢
  intro Q hQ
  have hcongr : ∀ τ ∈ K, EqOn
      (iteratedFDerivWithin ℝ k (pathInChart 𝓘(ℝ, Fin d → ℂ) (J τ) x₀)
        (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target))
      (iteratedFDerivWithin ℝ k (pathInChart 𝓘(ℝ, Fin d → ℂ) (J' τ) x₀)
        (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) Q := fun τ hτ q hq => by
    refine iteratedFDerivWithin_congr (fun p hp => ?_) (hQ.2 hq) k
    have e := h τ hτ p.1 hp.1
    simp only [pathInChart]
    rw [show J' τ p.1 = J τ p.1 from e]
  exact ((h₁ Q hQ).congr (Filter.eventually_of_mem self_mem_nhdsWithin hcongr)).congr_right
    (hcongr τ₀ hτ₀)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- Scaling a tamed path by one gives it back on the unit interval. -/
theorem scaledPath_one_of_tamed {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJ : IsTamedPath Tα Tβ J) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Scaling.scaledPath (fun _ _ => (1 : ℝ)) J s = J s := by
  funext x
  obtain ⟨β, hβ, -⟩ := hJ.exists_form x
  exact Scaling.scaleToI_one (hβ s hs).sq ((hβ s hs).isUnit (right_mem_Icc.2 zero_le_one)).1

/-- **Tamed paths are joined** by a continuous family of tamed paths. -/
theorem exists_joiningPath_of_tamed {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (h₀ : IsTamedPath Tα Tβ J₀) (h₁ : IsTamedPath Tα Tβ J₁) :
    ∃ K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X,
      (∀ τ ∈ Icc (0 : ℝ) 1, IsTamedPath Tα Tβ (K τ)) ∧ ContinuousOn K (Icc 0 1) ∧
        K 0 = J₀ ∧ K 1 = J₁ := by
  classical
  have h01 : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  let L : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X := fun τ =>
    if τ ≤ 1 / 2 then Scaling.scaledPath (fun _ _ => Real.smoothTransition (1 - 2 * τ)) J₀
    else Scaling.scaledPath (fun _ _ => Real.smoothTransition (2 * τ - 1)) J₁
  have hL : Continuous L := by
    refine continuous_if_le continuous_id continuous_const
      (h₀.continuous_scaledPath.comp
        (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn
      (h₁.continuous_scaledPath.comp
        ((continuous_const.mul continuous_id).sub continuous_const)).continuousOn fun τ hτ => ?_
    funext s x
    simp [Scaling.scaledPath, show τ = 1 / 2 from hτ, Scaling.scaleToI_zero,
      Real.smoothTransition.zero_of_nonpos le_rfl]
    rfl
  refine ⟨fun τ => if τ = 0 then J₀ else if τ = 1 then J₁ else L τ, fun τ _ => ?_,
    continuousOn_congr_unit hL.continuousOn fun τ _ s hs => ?_, if_pos rfl,
    (if_neg one_ne_zero).trans (if_pos rfl)⟩
  · dsimp only
    split_ifs
    · exact h₀
    · exact h₁
    · by_cases hτ : τ ≤ 1 / 2
      · rw [show L τ = _ from if_pos hτ]; exact h₀.scaled (h01 _)
      · rw [show L τ = _ from if_neg hτ]; exact h₁.scaled (h01 _)
  · split_ifs with hτ₀ hτ₁
    · rw [show L τ = _ from if_pos (hτ₀.trans_le (by norm_num)), hτ₀, mul_zero, sub_zero,
        Real.smoothTransition.one_of_one_le le_rfl]
      exact (scaledPath_one_of_tamed h₀ hs).symm
    · rw [show L τ = _ from if_neg (fun e => absurd (hτ₁ ▸ e) (by norm_num)), hτ₁, mul_one,
        show (2 : ℝ) - 1 = 1 by norm_num, Real.smoothTransition.one_of_one_le le_rfl]
      exact (scaledPath_one_of_tamed h₁ hs).symm
    · rfl

/-- **Transports.**  Deformations over tamed paths have framings and transported signs. -/
theorem hasTransports_of_tamed [T2Space X] {F : FramedTori (d := d) Tα Tβ} (hF : F.ExtendsLocally)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} (hT : ∀ J ∈ 𝒥, IsTamedPath Tα Tβ J) :
    HasTransports 𝒥 Tα Tβ := by
  intro x y φ J r hJ hJc hr
  obtain ⟨h0, hr0⟩ := hJ 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨h1, hr1⟩ := hJ 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨b, hb⟩ := (hT _ h0).exists_framing hF hr0
  obtain ⟨b', hb'⟩ := (hT _ h1).exists_framing hF hr1
  obtain ⟨σ, hσ⟩ := exists_transportSign_of_tamed hF
    (fun τ hτ => ⟨hT _ (hJ τ hτ).1, (hJ τ hτ).2⟩) hJc hr b b'
  exact ⟨b, b', σ, hb, hb', hσ⟩

end FarFloer.Signs

end
