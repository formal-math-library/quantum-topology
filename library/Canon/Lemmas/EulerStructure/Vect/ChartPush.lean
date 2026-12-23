/-
A push along a vector in a chart.
-/
import Canon.Lemmas.Analysis.LipschitzPerturbation
import Canon.Lemmas.EulerStructure.Vect.Sections
import Canon.Lemmas.Manifold.ChartExtension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# A push along a vector in a chart

In a chart the map `y ↦ y + B y • d`, for a bump function `B` and a short vector `d`, is a
diffeomorphism which is the identity off the support of `B`; it extends to the manifold.

## Main results

* `EulerVect.exists_chartPush`: the push and its differential.
-/

open Set Metric Function
open scoped Manifold ContDiff Topology NNReal

noncomputable section

namespace EulerVect

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **The push.**  For a closed ball of radius `R` in the chart at `p` there are a bump function
`B` and a bound `C` such that every vector `d` shorter than `C` gives a diffeomorphism which is
`y ↦ y + B y • d` in the chart and the identity off the ball. -/
theorem exists_chartPush (p : M) {R : ℝ} (hR : 0 < R)
    (hRt : closedBall (extChartAt 𝓘(ℝ, E) p p) R ⊆ (extChartAt 𝓘(ℝ, E) p).target) :
    ∃ (B : E → ℝ) (C : ℝ), 0 < C ∧ ContDiff ℝ ∞ B ∧
      (∀ y ∈ closedBall (extChartAt 𝓘(ℝ, E) p p) (R / 2), B y = 1) ∧
      (∀ y ∉ closedBall (extChartAt 𝓘(ℝ, E) p p) R, B y = 0) ∧
      ∀ d : E, ‖d‖ < C → (∀ y, ‖fderiv ℝ B y‖ * ‖d‖ < 1) ∧
        ∃ k : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M,
          (∀ x ∉ (extChartAt 𝓘(ℝ, E) p).symm '' closedBall (extChartAt 𝓘(ℝ, E) p p) R, k x = x) ∧
          ∀ x ∈ (extChartAt 𝓘(ℝ, E) p).source,
            k x ∈ (extChartAt 𝓘(ℝ, E) p).source ∧
            extChartAt 𝓘(ℝ, E) p (k x) =
              extChartAt 𝓘(ℝ, E) p x + B (extChartAt 𝓘(ℝ, E) p x) • d ∧
            ∀ v : E, chartDeriv p (k x) (selfDeriv k x v) = chartDeriv p x v +
              fderiv ℝ B (extChartAt 𝓘(ℝ, E) p x) (chartDeriv p x v) • d := by
  set c := extChartAt 𝓘(ℝ, E) p
  have hcomplete : CompleteSpace E := FiniteDimensional.complete ℝ E
  let β : ContDiffBump (c p) := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  have hβc : HasCompactSupport (β : E → ℝ) := β.hasCompactSupport
  obtain ⟨K, hK⟩ := (β.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport hβc one_ne_zero
  refine ⟨β, 1 / ((K : ℝ) + 1), by positivity, β.contDiff,
    fun y hy => β.one_of_mem_closedBall hy, fun y hy => β.zero_of_le_dist (not_le.1 hy).le,
    fun d hd => ?_⟩
  have hKd : (K : ℝ) * ‖d‖ < 1 := by
    have h1 : ‖d‖ * ((K : ℝ) + 1) < 1 := (lt_div_iff₀ (by positivity)).1 hd
    nlinarith [norm_nonneg d]
  have hfd : ∀ y, ‖fderiv ℝ β y‖ * ‖d‖ < 1 := fun y =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hK) (norm_nonneg _))
      hKd
  refine ⟨hfd, ?_⟩
  set u : E → E := fun y => β y • d
  have huL : LipschitzWith ⟨(K : ℝ) * ‖d‖, by positivity⟩ u := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [dist_eq_norm, ← sub_smul, norm_smul]
    calc ‖β a - β b‖ * ‖d‖ ≤ (K * dist a b) * ‖d‖ := by
          gcongr; rw [← dist_eq_norm]; exact hK.dist_le_mul a b
      _ = (K : ℝ) * ‖d‖ * dist a b := by ring
  have hu : ContDiff ℝ ∞ u := β.contDiff.smul contDiff_const
  have hK1 : (⟨(K : ℝ) * ‖d‖, by positivity⟩ : ℝ≥0) < 1 := NNReal.coe_lt_coe.1 hKd
  set Φ := LipschitzPerturbation.homeomorph u huL hK1
  have hΦ : ∀ y, Φ y = y + β y • d := fun y => rfl
  have hoff : ∀ y, y ∉ closedBall (c p) R → Φ y = y := fun y hy => by
    rw [hΦ, β.zero_of_le_dist (not_le.1 hy).le, zero_smul, add_zero]
  have hmap : ∀ y ∈ closedBall (c p) R, Φ y ∈ closedBall (c p) R := fun y hy => by
    by_contra h
    exact h ((Φ.injective (hoff _ h)).symm ▸ hy)
  have hoff' : ∀ y, y ∉ closedBall (c p) R → Φ.symm y = y := fun y hy => by
    conv_lhs => rw [← hoff y hy]
    exact Φ.symm_apply_apply y
  have hmap' : ∀ y ∈ closedBall (c p) R, Φ.symm y ∈ closedBall (c p) R := fun y hy => by
    by_contra h
    have h1 := hoff _ h
    rw [Φ.apply_symm_apply] at h1
    exact h (h1 ▸ hy)
  have hsm : ∀ {g : E → E}, ContDiff ℝ ∞ g → (∀ y, y ∉ closedBall (c p) R → g y = y) →
      (∀ y ∈ closedBall (c p) R, g y ∈ closedBall (c p) R) →
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Manifold.chartExtend 𝓘(ℝ, E) p (closedBall (c p) R) g) :=
    fun {g} hg hid hm => by
      have h := Manifold.contMDiff_chartExtend (I := 𝓘(ℝ, E)) (V := ℝ) (a := p)
        (g := fun q : ℝ × E => g q.2) (isCompact_closedBall _ _) hRt (hg.comp contDiff_snd)
        (fun _ => hid) fun _ => hm
      exact h.comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
  let k : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M :=
    { toFun := Manifold.chartExtend 𝓘(ℝ, E) p (closedBall (c p) R) Φ
      invFun := Manifold.chartExtend 𝓘(ℝ, E) p (closedBall (c p) R) Φ.symm
      left_inv := Manifold.chartExtend_chartExtend hRt hmap Φ.symm_apply_apply
      right_inv := Manifold.chartExtend_chartExtend hRt hmap' Φ.apply_symm_apply
      contMDiff_toFun := hsm (LipschitzPerturbation.contDiff_homeomorph huL hK1 hu) hoff hmap
      contMDiff_invFun :=
        hsm (LipschitzPerturbation.contDiff_homeomorph_symm huL hK1 (by simp) hu) hoff' hmap' }
  refine ⟨k, fun x hx => Manifold.chartExtend_of_notMem hx, fun x hx => ?_⟩
  have hk : ∀ z ∈ c.source, k z = c.symm (Φ (c z)) := fun z hz =>
    Manifold.chartExtend_of_mem_source hoff hz
  have ht : ∀ z ∈ c.source, Φ (c z) ∈ c.target := fun z hz => by
    by_cases h : c z ∈ closedBall (c p) R
    · exact hRt (hmap _ h)
    · rw [hoff _ h]
      exact c.map_source hz
  have hks : ∀ z ∈ c.source, k z ∈ c.source ∧ c (k z) = c z + β (c z) • d := fun z hz => by
    rw [hk z hz]
    exact ⟨c.map_target (ht z hz), by rw [c.right_inv (ht z hz), hΦ]⟩
  refine ⟨(hks x hx).1, (hks x hx).2, fun v => ?_⟩
  have hd1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c (k x) :=
    mdifferentiableAt_extChartAt (by simpa [c] using (hks x hx).1)
  have hd2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c x :=
    mdifferentiableAt_extChartAt (by simpa [c] using hx)
  have hdβ : HasFDerivAt (fun y : E => y + β y • d)
      (ContinuousLinearMap.id ℝ E + (fderiv ℝ β (c x)).smulRight d) (c x) :=
    (hasFDerivAt_id _).add (((β.contDiff (n := 1)).differentiable one_ne_zero _).hasFDerivAt
      |>.smul_const d)
  have hev : (c ∘ k : M → E) =ᶠ[𝓝 x] (fun y : E => y + β y • d) ∘ c := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E)) p).mem_nhds hx] with z hz
    exact (hks z hz).2
  have h1 : chartDeriv (E := E) p (k x) ∘L selfDeriv k x =
      (ContinuousLinearMap.id ℝ E + (fderiv ℝ β (c x)).smulRight d) ∘L chartDeriv p x := by
    have ha := (hd1.hasMFDerivAt.comp x (k.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt)
    have hb := (hdβ.hasMFDerivAt.comp x hd2.hasMFDerivAt).congr_of_eventuallyEq hev
    exact ha.mfderiv.symm.trans hb.mfderiv
  exact DFunLike.congr_fun h1 v

end EulerVect
