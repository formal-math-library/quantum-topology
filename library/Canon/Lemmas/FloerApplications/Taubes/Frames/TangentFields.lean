/-
The linearised equation of a holomorphic curve along fields tangent to it.
-/
import Canon.Lemmas.FloerApplications.Taubes.Frames.Naturality
import Canon.Lemmas.GaugeAnalysis.NormalValues
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.ChartDerivative

/-!
# Fields tangent to a curve

A reparametrised holomorphic curve is holomorphic.  So the linearised equation of an immersed curve
along a section tangent to it is tangent to it, and the normal operator is defined on sections
modulo tangent ones.

## Main results

* `FarFloer.Taubes.normalPart_linearisedEquation_eq_zero`: tangent sections.
-/

universe u

open Complex EmbeddedContact EmbeddedContact.Ends Filter GaugeAnalysis Manifold3 Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {z : v.Domain}

/-- A vector at a point of the curve is its normal part plus a tangent vector. -/
theorem exists_add_curveDeriv (w : ℝ × Space) :
    ∃ h : ℂ, w = normalPart α J v z w + curveDeriv v z h := by
  refine ⟨∑ h ∈ ({1, I} : Finset ℂ), ((metricForm α J (v.map z).2 (curveDeriv v z h)
    (curveDeriv v z h))⁻¹ • metricForm α J (v.map z).2 (curveDeriv v z h)) w • h, ?_⟩
  rw [normalPart, sub_apply, map_sum, sum_apply, ContinuousLinearMap.id_apply, sub_add,
    eq_sub_iff_add_eq, add_eq_left, sub_eq_zero]
  exact Finset.sum_congr rfl fun h _ => (map_smul (curveDeriv v z) _ h).symm

/-- The normal part of a tangent vector vanishes. -/
theorem normalPart_curveDeriv (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hz : v.IsHolomorphicAt α J z) (h0 : curveDeriv v z 1 ≠ 0) (h : ℂ) :
    normalPart α J v z (curveDeriv v z h) = 0 := by
  obtain ⟨k, hk⟩ := exists_add_curveDeriv (α := α) (J := J) (curveDeriv v z h)
  have h1 : normalPart α J v z (curveDeriv v z h) = curveDeriv v z (h - k) := by
    rw [map_sub]
    exact eq_sub_of_add_eq hk.symm
  by_contra h2
  refine (metricForm_self_pos hα hJ (v.map z).2 h2).ne' ?_
  nth_rewrite 1 [h1]
  exact (metricForm_normalPart hα hJ hz h0 _ _).1

/-- The differential of a chart is complex linear. -/
theorem exists_hasMFDerivAt_chart {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {x y : X} (hy : y ∈ (chartAt ℂ x).source) :
    ∃ d : ℂ, d ≠ 0 ∧ HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ x) y
      (d • ContinuousLinearMap.id ℝ ℂ) := by
  have h1 : (chartAt ℂ x).MDifferentiable 𝓘(ℂ) 𝓘(ℂ) := mdifferentiable_chart x
  let D : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ x) y
  refine ⟨D 1, fun h =>
    one_ne_zero (α := ℂ) (h1.mfderiv_injective hy (h.trans (map_zero D).symm)), ?_⟩
  refine (FurtherProofs.ContactClass.Stein.hasMFDerivAt_restrictScalars
    (h1.mdifferentiableAt hy).hasMFDerivAt).congr_mfderiv (ContinuousLinearMap.ext fun h => ?_)
  change D h = D 1 * h
  rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

/-- The preimage of a smooth section under injective maps is smooth. -/
private theorem mdifferentiableAt_of_injective {X F G : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] {D : X → F →L[ℝ] G}
    {ξ : X → F} {s : X → G} {x : X} (hD : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F →L[ℝ] G) D x)
    (hi : Function.Injective (D x)) (hs : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, G) s x)
    (h : ∀ᶠ y in 𝓝 x, D y (ξ y) = s y) : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) ξ x := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨Λ, hΛ⟩ := (D x).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  let L : G →L[ℝ] F := Λ.toContinuousLinearMap
  let P (y : X) : F →L[ℝ] F := L.comp (D y)
  have hP : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F →L[ℝ] F) P x :=
    ((ContinuousLinearMap.compL ℝ F G F L).differentiableAt.mdifferentiableAt).comp x hD
  have hPx : P x = ContinuousLinearEquiv.refl ℝ F :=
    ContinuousLinearMap.ext fun y => DFunLike.congr_fun hΛ y
  have hI : DifferentiableAt ℝ ContinuousLinearMap.inverse (P x) := by
    rw [hPx]
    exact (contDiffAt_map_inverse (𝕜 := ℝ) (n := 1) (.refl ℝ F)).differentiableAt (by simp)
  have hB : Differentiable ℝ fun p : (F →L[ℝ] F) × G => p.1 (L p.2) := fun p =>
    (differentiableAt_fst (𝕜 := ℝ)).clm_apply (L.differentiableAt.comp p differentiableAt_snd)
  refine ((hB _).mdifferentiableAt.comp x
    ((hI.mdifferentiableAt.comp x hP).prodMk_space hs)).congr_of_eventuallyEq ?_
  have hu : ∀ᶠ y in 𝓝 x, (P y).IsInvertible :=
    hP.continuousAt.eventually (hPx ▸ ContinuousLinearEquiv.nhds (.refl ℝ F))
  filter_upwards [h, hu] with y h1 h2
  rw [Function.comp_apply, ← h1]
  exact (h2.inverse_apply_self (ξ y)).symm

/-- **Tangent sections.**  The linearised equation of an immersed curve along a section tangent to
it has no normal part. -/
theorem normalPart_linearisedEquation_eq_zero (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map v.interior)
    (hh : ∀ y ∈ v.interior, v.IsHolomorphicAt α J y) (hz : z ∈ v.interior)
    (hi : Function.Injective (curveDeriv v z)) {η : v.Domain → ℝ × Space} {Y : v.Domain → ℂ}
    (hη : ∀ᶠ y in 𝓝 z, η y = curveDeriv v y (Y y))
    (hη1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun y => (η y).1) z)
    (hη2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Space)
      (fun y => tangentCoordChange (𝓡 3) (v.map y).2 (v.map z).2 (v.map y).2 (η y).2) z) (h : ℂ) :
    normalPart α J v z (linearisedEquation α J v η z h) = 0 := by
  let c := chartAt ℂ z
  have hcz : z ∈ c.source := mem_chart_source ℂ z
  have hvo : IsOpen v.interior := v.punctures.finite_toSet.isClosed.isOpen_compl
  let a (ζ : ℂ) : ℝ := (v.map (c.symm ζ)).1
  let Ψ (ζ : ℂ) : M := (v.map (c.symm ζ)).2
  have hvc {y : v.Domain} (hy : y ∈ c.source ∩ v.interior) :
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (v.map ∘ c.symm) (c y) :=
    ContMDiffAt.comp _ (by rw [c.left_inv hy.1]; exact hv.contMDiffAt (hvo.mem_nhds hy.2))
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ))).contMDiffAt
        (c.open_target.mem_nhds (c.map_source hy.1)))
  have hS : c.source ∩ v.interior ∈ 𝓝 z := (c.open_source.inter hvo).mem_nhds ⟨hcz, hz⟩
  -- the differential of the curve in the chart
  have hd {y : v.Domain} (hy : y ∈ c.source ∩ v.interior) : ∃ d : ℂ, d ≠ 0 ∧
      HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c y (d • ContinuousLinearMap.id ℝ ℂ) ∧
      ∀ h, curveDeriv v y h = (fderiv ℝ a (c y) (d * h), modelDeriv Ψ (c y) (d * h)) := by
    obtain ⟨d, h0, hd⟩ := exists_hasMFDerivAt_chart hy.1
    have h1 : ∀ᶠ y' in 𝓝 y, v.map y' = (a (c y'), Ψ (c y')) :=
      (c.eventually_left_inverse hy.1).mono fun y' h => by simp only [a, Ψ, h]
    have h2 := (((hvc hy).fst.contDiffAt.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt.comp y
      hd).congr_of_eventuallyEq (h1.mono fun y hy => congrArg Prod.fst hy)
    have h3 := (((hvc hy).snd.mdifferentiableAt (by simp)).hasMFDerivAt.comp y
      hd).congr_of_eventuallyEq (h1.mono fun y hy => congrArg Prod.snd hy)
    exact ⟨d, h0, hd, fun h => Prod.ext (congrArg (fun L : ℂ →L[ℝ] ℝ => L h) h2.mfderiv)
      (congrArg (fun L : ℂ →L[ℝ] Space => L h) h3.mfderiv)⟩
  obtain ⟨d₀, hd0, hdc, hdv⟩ := hd ⟨hcz, hz⟩
  have ha : ContDiffAt ℝ ∞ a (c z) := (hvc ⟨hcz, hz⟩).fst.contDiffAt
  have hΨ : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ Ψ (c z) := (hvc ⟨hcz, hz⟩).snd
  have hvz : Ψ (c z) = (v.map z).2 := by simp only [Ψ, c.left_inv hcz]
  have hK : ∀ᶠ q in 𝓝 (c z), ∀ x, complexStructure α J (Ψ q) (fderiv ℝ a q x, modelDeriv Ψ q x) =
      (fderiv ℝ a q (mulI x), modelDeriv Ψ q (mulI x)) := by
    have h1 : ∀ᶠ q in 𝓝 (c z), c.symm q ∈ c.source ∩ v.interior :=
      (c.tendsto_symm hcz).eventually hS
    filter_upwards [h1, c.open_target.mem_nhds (c.map_source hcz)] with q h2 h3 x
    obtain ⟨d, h0, -, h4⟩ := hd h2
    rw [c.right_inv h3] at h4
    have h5 := h4 (d⁻¹ * x)
    have h6 := (curveDeriv_mul_I hα hJ (hh _ h2.2) (d⁻¹ * x)).symm.trans (h4 _)
    rw [mul_inv_cancel_left₀ h0] at h5
    rw [h5, mul_left_comm, mul_inv_cancel_left₀ h0] at h6
    exact h6
  let ξ (y : v.Domain) : ℂ := (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c y) (Y y)
  have hηξ : ∀ᶠ y in 𝓝 z, η y = (fderiv ℝ a (c y) (ξ y), modelDeriv Ψ (c y) (ξ y)) := by
    filter_upwards [hη, hS] with y h1 h2
    obtain ⟨d, h0, h3, h4⟩ := hd h2
    rw [h1, h4]
    simp only [ξ, h3.mfderiv]
    rfl
  obtain ⟨hΘ, hD⟩ := eventually_fderiv_extChartAt_eq ha hΨ
  have hξ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ξ z := by
    refine mdifferentiableAt_of_injective ((((hΘ.fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)).mdifferentiableAt).comp z hdc.mdifferentiableAt) ?_ (hη1.prodMk_space hη2) ?_
    · refine fun x y hxy => ?_
      have h1 (x : ℂ) : fderiv ℝ (fun q => (a q, extChartAt (𝓡 3) (Ψ (c z)) (Ψ q))) (c z) x =
          curveDeriv v z (d₀⁻¹ * x) := by
        rw [hD.self_of_nhds.2, hdv, mul_inv_cancel_left₀ hd0]
        exact Prod.ext rfl (tangentCoordChange_self (mem_extChartAt_source _))
      simp only [Function.comp_apply, h1] at hxy
      exact mul_left_cancel₀ (inv_ne_zero hd0) (hi hxy)
    · filter_upwards [hdc.1.eventually hD, hηξ, hS] with y h1 h2 h3
      rw [Function.comp_apply, h1.2, h2]
      have h4 : Ψ (c y) = (v.map y).2 := by simp only [Ψ, c.left_inv h3.1]
      rw [h4, hvz]
  have h1 := linearisedEquation_eq hα hJ (K := fun _ => mulI) (w := c) ha hΨ
    (differentiableAt_const _) hK ((c.eventually_left_inverse hcz).mono fun y h => by
      simp only [a, Ψ, h]) hηξ hdc hξ.hasMFDerivAt (fun h => ?_) h
  · have h2 (r : ℂ) : (fderiv ℝ a (c z) r, modelDeriv Ψ (c z) r) = curveDeriv v z (d₀⁻¹ * r) := by
      rw [hdv, mul_inv_cancel_left₀ hd0]
    rw [h1, h2]
    exact normalPart_curveDeriv hα hJ (hh z hz)
      (fun h => one_ne_zero (α := ℂ) (hi (h.trans (map_zero _).symm))) _
  · change d₀ * h + I * (d₀ * (I * h)) = 0
    linear_combination d₀ * h * I_mul_I

end FarFloer.Taubes
