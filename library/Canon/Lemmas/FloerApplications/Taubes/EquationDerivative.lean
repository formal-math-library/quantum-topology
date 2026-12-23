/-
The linearised equation of a holomorphic curve as a derivative.
-/
import Canon.Lemmas.FloerApplications.Taubes.Frames.Punctures
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.FamilyDifferential

/-!
# The normal operator is the derivative of the Cauchy–Riemann equation

A smooth family of maps from a surface to the symplectisation passes through a curve `v`.  In the
chart at a point of the curve, the derivative of `du + J̃ ∘ du ∘ i` along the family is the
linearised equation of `v` along the velocity of the family.  Its normal part is the normal
operator.

## Main definitions

* `FarFloer.Taubes.equationInChart α J x₀ u z`: the equation of a map in the chart at `x₀`.
* `FarFloer.Taubes.familyVelocity w`: the velocity of a family of maps at the time `0`.

## Main results

* `FarFloer.Taubes.hasDerivAt_equationInChart`: **the linearised equation is the derivative**.
* `FarFloer.Taubes.hasDerivAt_normalOperator`: the normal operator.
-/

universe u

open EmbeddedContact Filter Manifold Manifold3 Set
open scoped ContDiff Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

section Definitions

variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]

/-- The differential at `z` of a map to the symplectisation, in the chart at `x₀`. -/
def derivInChart (x₀ : M) (u : D → ℝ × M) (z : D) : ℂ →L[ℝ] ℝ × Space :=
  (show ℂ →L[ℝ] ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun y => (u y).1) z).prod
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Space) (fun y => extChartAt (𝓡 3) x₀ (u y).2) z)

/-- The velocity at the time `0` of a family of maps to the symplectisation. -/
def familyVelocity (w : ℝ → D → ℝ × M) (y : D) : ℝ × Space :=
  (deriv (fun r => (w r y).1) 0, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun r => (w r y).2) 0 (1 : ℝ))

variable [IsManifold (𝓡 3) ∞ M] (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
  (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x)

/-- The equation `du + J̃ ∘ du ∘ i` of a map `u` to the symplectisation, in the chart at `x₀`. -/
def equationInChart (x₀ : M) (u : D → ℝ × M) (z : D) : ℂ →L[ℝ] ℝ × Space :=
  derivInChart x₀ u z + (structureInChart α J x₀ (extChartAt (𝓡 3) x₀ (u z).2)).comp
    ((derivInChart x₀ u z).comp mulI)

end Definitions

variable [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {z : v.Domain}
  {w : ℝ → v.Domain → ℝ × M}

/-- The velocity of a moving point in a chart. -/
private theorem tangentCoordChange_velocity {c : ℝ → M} (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c 0)
    {x₀ : M} (hx₀ : c 0 ∈ (extChartAt (𝓡 3) x₀).source) :
    tangentCoordChange (𝓡 3) (c 0) x₀ (c 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c 0 (1 : ℝ)) =
      deriv (fun r => extChartAt (𝓡 3) x₀ (c r)) 0 := by
  rw [extChartAt_source] at hx₀
  have h := mfderiv_comp 0 (mdifferentiableAt_extChartAt (I := 𝓡 3) hx₀) hc
  rw [mfderiv_extChartAt_eq_tangentCoordChange hx₀, mfderiv_eq_fderiv] at h
  exact (DFunLike.congr_fun h (1 : ℝ)).symm

/-- **The linearised equation is the derivative of the Cauchy–Riemann equation**: that of
`du + J̃ ∘ du ∘ i` along a family of maps through the curve, in the chart at the point. -/
theorem hasDerivAt_equationInChart [IsManifold 𝓘(ℂ) ω v.Domain] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J)
    (hw : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun q : ℝ × v.Domain => w q.1 q.2) (0, z)) (h0 : w 0 = v.map) :
    HasDerivAt (fun r => equationInChart α J (v.map z).2 (w r) z)
      (linearisedEquation α J v (familyVelocity w) z) 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain := HeegaardFloer.SmoothEmbedding.isManifold_real v.Domain
  have : IsManifold 𝓘(ℝ, ℂ) 1 v.Domain := .of_le (n := ∞) (by simp)
  set x₀ := (v.map z).2 with hx₀
  have hx : (w 0 z).2 = x₀ := by rw [h0]
  have hsrc := mem_extChartAt_source (I := 𝓡 3) x₀
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × v.Domain => (w q.1 q.2).1) (0, z) := contMDiffAt_fst.comp (0, z) hw
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞
      (fun q : ℝ × v.Domain => (w q.1 q.2).2) (0, z) := contMDiffAt_snd.comp (0, z) hw
  have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Space) ∞
      (fun q : ℝ × v.Domain => extChartAt (𝓡 3) x₀ (w q.1 q.2).2) (0, z) :=
    (contMDiffAt_extChartAt' (by rwa [← extChartAt_source (I := 𝓡 3), hx])).comp (0, z) h2
  have hv : ∀ᶠ y in 𝓝 z, tangentCoordChange (𝓡 3) (v.map y).2 x₀ (v.map y).2
      (familyVelocity w y).2 = deriv (fun r => extChartAt (𝓡 3) x₀ (w r y).2) 0 := by
    have h4 : ContinuousAt (fun y => ((0 : ℝ), y)) z := by fun_prop
    filter_upwards [h4.eventually ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1
      (h2.of_le (by simp))), (ContinuousAt.comp (f := fun y => ((0 : ℝ), y)) h2.continuousAt
        h4).preimage_mem_nhds (hx ▸ extChartAt_source_mem_nhds (I := 𝓡 3) x₀)] with y hy hy'
    have h5 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) 1 (fun r => (w r y).2) 0 :=
      ContMDiffAt.comp (f := fun r => (r, y)) 0 hy (contMDiffAt_id.prodMk contMDiffAt_const)
    have h6 := tangentCoordChange_velocity (h5.mdifferentiableAt (by simp)) hy'
    rwa [h0] at h6
  have hD : HasDerivAt (fun r => derivInChart x₀ (w r) z) (alongDeriv v (familyVelocity w) z)
      0 := by
    have h4 := hasDerivAt_mfderiv_family (f := fun r y => extChartAt (𝓡 3) x₀ (w r y).2) h3
    rw [← EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, Space)) hv] at h4
    exact (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := ℂ) (F := ℝ) (G := Space)
      ℝ).toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_mfderiv_family (f := fun r y => (w r y).1) h1).prodMk h4)
  have hN : HasDerivAt (fun r => structureInChart α J x₀ (extChartAt (𝓡 3) x₀ (w r z).2))
      (fderiv ℝ (structureInChart α J x₀) (extChartAt (𝓡 3) x₀ x₀) (familyVelocity w z).2) 0 := by
    have h4 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Space) ∞ (fun r => extChartAt (𝓡 3) x₀ (w r z).2) 0 :=
      ContMDiffAt.comp (f := fun r => (r, z)) 0 h3 (contMDiffAt_id.prodMk contMDiffAt_const)
    have h5 := (h4.contDiffAt.differentiableAt (by simp)).hasDerivAt
    rw [← hv.self_of_nhds, ← hx₀, tangentCoordChange_self hsrc] at h5
    have h6 := (((contDiffOn_structureInChart hα hJ x₀).contDiffAt ((isOpen_extChartAt_target
      x₀).mem_nhds ((extChartAt (𝓡 3) x₀).map_source hsrc))).differentiableAt
        (by simp)).hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt 0 (by rwa [hx]) h5
  have hD0 : derivInChart x₀ (w 0) z = curveDeriv v z := by
    have h4 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun y => (v.map y).2) z := by
      rw [← h0]
      exact ContMDiffAt.comp (f := fun y => ((0 : ℝ), y)) z h2
        (contMDiffAt_const.prodMk contMDiffAt_id)
    have h5 := mfderiv_comp z (mdifferentiableAt_extChartAt (I := 𝓡 3)
      (extChartAt_source (I := 𝓡 3) x₀ ▸ hsrc)) (h4.mdifferentiableAt (by simp))
    rw [mfderiv_extChartAt_eq_tangentCoordChange (extChartAt_source (I := 𝓡 3) x₀ ▸ hsrc)] at h5
    rw [h0]
    exact ContinuousLinearMap.ext fun k => Prod.ext rfl
      ((congrArg (fun L : ℂ →L[ℝ] Space => L k) h5).trans (tangentCoordChange_self hsrc))
  have hJ0 : structureInChart α J x₀ (extChartAt (𝓡 3) x₀ x₀) = complexStructure α J x₀ :=
    ContinuousLinearMap.ext (structureInChart_self x₀)
  refine (hD.add (hN.clm_comp (hD.clm_comp (hasDerivAt_const 0 mulI)))).congr_deriv ?_
  rw [hD0, hx, hJ0, ContinuousLinearMap.comp_zero, add_zero,
    add_comm (ContinuousLinearMap.comp _ _), ← add_assoc]
  rfl

/-- **The normal operator is the normal part of the derivative of the Cauchy–Riemann equation**
along a family of maps through the curve with the given velocity. -/
theorem hasDerivAt_normalOperator {ι : Type*} {u : ι → Parametrisation M} {k : ι}
    {z : (u k).Domain} [IsManifold 𝓘(ℂ) ω (u k).Domain] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hz : z ∈ (u k).interior) {w : ℝ → (u k).Domain → ℝ × M}
    (hw : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun q : ℝ × (u k).Domain => w q.1 q.2) (0, z)) (h0 : w 0 = (u k).map) {η : SectionAlong u}
    (hη : η k = familyVelocity w) :
    HasDerivAt
      (fun r => (normalPart α J (u k) z).comp (equationInChart α J ((u k).map z).2 (w r) z))
      (normalOperator α J u (fun _ _ => 0) η k z) 0 := by
  have h1 := (hasDerivAt_const 0 (normalPart α J (u k) z)).clm_comp
    (hasDerivAt_equationInChart hα hJ hw h0)
  refine h1.congr_deriv ?_
  have hz' : z ∉ (u k).punctures := hz
  have h2 : normalOperator α J u (fun _ _ => 0) η k z = normalEquation α J u η k z :=
    sub_eq_self.2 (ContinuousLinearMap.ext fun _ => smul_eq_zero_of_left (zero_div (2 : ℝ)) _)
  rw [ContinuousLinearMap.zero_comp, zero_add, h2, normalEquation, if_neg hz', hη]

end FarFloer.Taubes
