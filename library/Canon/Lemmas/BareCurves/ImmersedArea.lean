/-
The area of nearly holomorphic maps where they are immersed.
-/
import Canon.Lemmas.BareCurves.AreaMeasure
import Canon.Lemmas.BareCurves.NearlyTame
import Canon.Lemmas.FurtherProofs.SkeinCount.BareMap
import Canon.Lemmas.FurtherProofs.SkeinCount.SignComp

/-!
# The area of immersed curves

## Main results

* `BareCurves.IsNearlyHolomorphic.areaDensity_pos`: the area density is positive where a nearly
  holomorphic map is immersed.
* `BareCurves.IsNearlyHolomorphic.det_surfaceDeriv_pos`: changes of the parameter of such maps keep
  the orientation.
* `BareCurves.IsAreaMeasure.measure_pos`: the area of sets where the density is positive.
* `BareCurves.IsAreaMeasure.isOpenPosMeasure`: the area of a map whose critical points are isolated
  is positive on open sets.
-/

open Filter Function Manifold MeasureTheory Set SkeinCount StatementNotions.CurveArea Topology
open FurtherProofs.OoguriVafa (integral_pos_of_nonneg)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
  {L : Set X} {u : BareMap L}

/-- The area density of a nearly holomorphic map is not negative. -/
theorem IsNearlyHolomorphic.areaDensity_nonneg (hu : IsNearlyHolomorphic σ J u)
    (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J) (p : u.carrier) :
    0 ≤ areaDensity σ u p := by
  have h := hu.add_le hJ ht p
  have h0 := apply_nonneg_of_isTamed σ ht (u.toFun p)
  linarith [h0 (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 0 (1 : ℝ))),
    h0 (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ)))]

/-- The area density of a nearly holomorphic map is positive where the map is immersed. -/
theorem IsNearlyHolomorphic.areaDensity_pos (hu : IsNearlyHolomorphic σ J u)
    (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J) {p : u.carrier}
    (hp : Injective (curveDeriv (E := E) u.toFun p)) : 0 < areaDensity σ u p := by
  have h := hu.add_le hJ ht p
  have h0 := apply_nonneg_of_isTamed σ ht (u.toFun p)
  let a : TangentSpace 𝓘(ℝ, E) (u.toFun p) :=
    mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 0 (1 : ℝ))
  have h1 : 0 < σ.toFun (u.toFun p) ![a, J _ a] :=
    ht (u.toFun p) a ((map_ne_zero_iff (curveDeriv (E := E) u.toFun p) hp).2 (by simp))
  linarith [h0 (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ)))]

/-- The derivative of a change of the parameter has positive determinant where it comes from an
immersion. -/
theorem IsNearlyHolomorphic.det_surfaceDeriv_pos {v : BareMap L} (hu : IsNearlyHolomorphic σ J u)
    (hv : IsNearlyHolomorphic σ J v) (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J)
    {φ : u.carrier → v.carrier} (h : v.toFun ∘ φ = u.toFun) {p : u.carrier}
    (hp : Injective (curveDeriv (E := E) u.toFun p)) (hφ : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) φ p) :
    0 < (surfaceDeriv φ p).det := by
  have h1 := hu.areaDensity_pos hJ ht hp
  have h2 : areaDensity σ u p = (surfaceDeriv φ p).det * areaDensity σ v (φ p) := by
    let β := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    let f : EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→ₗ[ℝ] ℝ :=
      (pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) v.toFun σ.toFun (φ p)).toAlternatingMap
    let w : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![EuclideanSpace.single 1 (1 : ℝ), EuclideanSpace.single 0 (1 : ℝ)]
    have h3 : f (surfaceDeriv φ p ∘ w) = (surfaceDeriv φ p).det * f w := by
      rw [f.eq_smul_basis_det β]
      simp only [AlternatingMap.smul_apply, smul_eq_mul]
      rw [mul_left_comm]
      exact congrArg _ (β.det_comp (surfaceDeriv φ p).toLinearMap w)
    refine Eq.trans ?_ h3
    rw [areaDensity, ← h]
    have h4 := mfderiv_comp p ((hv.1 (φ p)).mdifferentiableAt (by simp)) hφ
    simp only [pullbackTwoForm]
    rw [h4]
    rfl
  exact pos_of_mul_pos_left (h2 ▸ h1) (hv.areaDensity_nonneg hJ ht _)

/-- The area is positive on open sets where the density is somewhere positive. -/
theorem IsAreaMeasure.measure_pos {μ : Measure u.carrier} (hμ : IsAreaMeasure u σ μ)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun) (h0 : ∀ p, 0 ≤ areaDensity σ u p)
    {U : Set u.carrier} (hU : IsOpen U) {q : u.carrier} (hqU : q ∈ U)
    (hq : 0 < areaDensity σ u q) : 0 < μ U := by
  refine pos_iff_ne_zero.2 fun h => ?_
  obtain ⟨φ, hφ0, hφ1, hφ⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl
    isClosed_singleton (disjoint_singleton_right.2 fun h => h hqU)
  have h2 : ContinuousInCharts (𝓡∂ 2) fun p => φ p •
      pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun p := fun c v =>
    φ.continuous.continuousOn.smul (IsSmoothForm.continuousInCharts _
      ((isSmoothForm_and_extDeriv_eq_zero σ).1.pullback hu) c v)
  have h3 := integral_pos_of_nonneg h2 (fun q => mul_nonneg (hφ q).1 (h0 q)) (p := q)
    (mul_pos (by simp [hφ1 (mem_singleton q)]) hq)
  rw [← hμ.2 φ φ.continuous] at h3
  refine h3.ne' (integral_eq_zero_of_ae ?_)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with x hx
  exact hφ0 hx

/-- The area of a map whose critical points are isolated is positive on open sets. -/
theorem IsAreaMeasure.isOpenPosMeasure {μ : Measure u.carrier} (hμ : IsAreaMeasure u σ μ)
    (hu : IsNearlyHolomorphic σ J u) (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J)
    (hu' : ∀ p ∈ (𝓡∂ 2).interior u.carrier,
      ∀ᶠ q in 𝓝[≠] p, Injective (curveDeriv (E := E) u.toFun q)) : μ.IsOpenPosMeasure := by
  refine ⟨fun U hU hUn => ?_⟩
  obtain ⟨p, hpU, hp⟩ := ((𝓡∂ 2).dense_interior (M := u.carrier)).inter_open_nonempty U hU hUn
  have := u.neBot_punctured p
  obtain ⟨q, hq, hqU⟩ := ((hu' p hp).and (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hpU))).exists
  exact (hμ.measure_pos hu.1 (hu.areaDensity_nonneg hJ ht) hU hqU
    (hu.areaDensity_pos hJ ht hq)).ne'

end BareCurves
