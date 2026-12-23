/-
Orthonormal frames that are vertical in the cusps of a hyperbolic 3-manifold.
-/
import Canon.Lemmas.Checks.ChernSimonsMetric.PulledFrame
import Canon.Lemmas.Hyperbolic.ClosedHoroballs
import Canon.Lemmas.Hyperbolic.CuspRegion
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# Frames that are vertical in the cusps

The equivariant map of an orthonormal frame of a hyperbolic 3-manifold is a gauge when the third
vector of the frame points into the cusps.

## Main results

* `Checks.ChernSimonsMetric.isGauge_of_isMIntegralCurveOn`
-/

open Set Filter Topology Hyperbolic Hyperbolic.GaugeVolumeForm Hyperbolic.CoordinateModels
open scoped Manifold MatrixGroups ContDiff

noncomputable section

namespace Checks.ChernSimonsMetric

open UpperHalfSpace

/-- A matrix that carries the vertical direction at the base point to an upward vertical direction
is upper triangular. -/
theorem apply_one_zero_of_fderiv_vertical {B : SL(2, ℂ)} {r : ℝ} (hr : 0 < r)
    (h : fderiv ℝ (coordinateMap (moebius B)) (coords basePoint) (0, 1) = (0, r)) :
    B 1 0 = 0 := by
  have h1 := fderiv_moebius_basePoint_fst B (0, 1)
  have h2 := fderiv_moebius_basePoint_snd B (0, 1)
  rw [h] at h1 h2
  have ht := (moebius B basePoint).t_pos
  have h3 : B 1 0 = 0 ∨ B 1 1 = 0 := by
    simpa [imageHoriz] using
      (mul_eq_zero.1 h1.symm).resolve_left (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 ht.ne'))
  refine h3.resolve_right fun hd => ?_
  have h4 : r = -((moebius B basePoint).t ^ 2 * Complex.normSq (B 1 0)) := by
    simpa [imageVert, hd] using h2
  linarith [mul_nonneg (sq_nonneg (moebius B basePoint).t) (Complex.normSq_nonneg (B 1 0))]

/-- The vertical line over `z`, run through at unit speed. -/
def verticalLine (z : ℂ) (s : ℝ) : UpperHalfSpace :=
  UpperHalfSpace.mk z (Real.exp s) (Real.exp_pos s)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {h : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)} {S : CompleteStructure M}
  (hΦ : IsDevelopingCover isModel_upperHalfSpaceCoord h (S.proj ∘ upperHalfSpacePoint))
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
include hΦ

/-- The vertical lines of a coordinate are integral curves of a vector field of the frame where it
is vertical in this coordinate. -/
theorem isMIntegralCurveOn_verticalLine_iff {A : SL(2, ℂ)} {z : ℂ} {T : ℝ} {k : Fin 3} :
    IsMIntegralCurveOn (fun s => S.proj (moebius A (verticalLine z s))) (e k) (Ioi T) ↔
      ∀ s, T < s →
        fderiv ℝ (coordinateMap (moebius A)) (coords (verticalLine z s)) (0, Real.exp s) =
          halfFrame S e k (coords (moebius A (verticalLine z s))) := by
  refine forall₂_congr fun s hs => ?_
  let P : EuclideanSpace ℝ (Fin 3) → M := fun y => S.proj (logChart y)
  let f : ℝ → ℂ × ℝ := coordinateMap (moebius A) ∘ fun s => coords (verticalLine z s)
  let c : ℝ → EuclideanSpace ℝ (Fin 3) := toLog ∘ f
  have hfc : ∀ s, f s = coords (moebius A (verticalLine z s)) := fun s => coordinateMap_coords _ _
  have hPc : P ∘ c = fun s => S.proj (moebius A (verticalLine z s)) := funext fun s => by
    show S.proj (logChart (toLog (f s))) = _
    rw [hfc, logChart_toLog]
  have hf : HasDerivAt f
      (fderiv ℝ (coordinateMap (moebius A)) (coords (verticalLine z s)) (0, Real.exp s)) s :=
    (differentiableAt_coordinateMap (moebius A) _).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s z).prodMk (Real.hasDerivAt_exp s))
  have hcd : DifferentiableAt ℝ c s := by
    refine DifferentiableAt.comp s ?_ hf.differentiableAt
    refine (contDiffOn_toLog.contDiffAt ((isOpen_lt continuous_const continuous_snd).mem_nhds
      ?_)).differentiableAt (by simp)
    show 0 < (f s).2
    rw [hfc]
    exact UpperHalfSpace.t_pos _
  have hfrom : fromLog ∘ c = f := funext fun s => by
    show coords (logChart (toLog (f s))) = f s
    rw [hfc, logChart_toLog]
  have h4 := ((contDiff_fromLog.differentiable (by simp) (c s)).hasFDerivAt.comp_hasDerivAt s
    hcd.hasDerivAt)
  rw [hfrom] at h4
  have h2 := HasMFDerivAt.comp s
    ((contMDiff_proj_logChart hΦ (c s)).mdifferentiableAt (by simp)).hasMFDerivAt
    hcd.hasFDerivAt.hasMFDerivAt
  rw [hf.unique h4, ← hfc]
  have h5 := mfderiv_logFrame (e := e) hΦ k (c s)
  have key : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 3) (P ∘ c) (Ioi T) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (e k ((P ∘ c) s))) ↔ deriv c s = logFrame S e k (c s) := by
    refine ⟨fun hc => (bijective_mfderiv_proj_logChart hΦ (c s)).1 ?_, fun hc => ?_⟩
    · have h3 := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1)
        (hasMFDerivAt_unique h2 (hc.hasMFDerivAt (Ioi_mem_nhds hs)))
      exact h3.trans ((one_smul ℝ _).trans h5.symm)
    · refine (h2.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)).hasMFDerivWithinAt
      refine Eq.trans ?_ (h5.trans (one_smul ℝ _).symm)
      rw [← hc]
      rfl
  rw [hPc] at key
  exact key.trans (injective_fderiv_fromLog (c s)).eq_iff.symm

/-- **A frame that is vertical in the cusps gives a gauge.** -/
theorem isGauge_of_isMIntegralCurveOn {k : ℕ} {m l : Fin k → S.Γ} {a b : Fin k → ℂ}
    {A : Fin k → SL(2, ℂ)} (hA : S.IsCuspCoordinates m l A a b)
    (hcusp : ∀ B, S.IsCuspHoroball B → ∃ T : ℝ, ∀ z,
      IsMIntegralCurveOn (fun s => S.proj (moebius B (verticalLine z s))) (e 2) (Ioi T))
    {g : UpperHalfSpace → SL(2, ℂ)} (hg : ContDiffOn ℝ ∞ (gaugeEntries g) {x | 0 < x.2})
    (heq : ∀ γ ∈ S.Γ, ∀ p, moebius (g (γ p)) = γ * moebius (g p))
    (hv : ∀ p, moebius (g p) basePoint = p ∧
      fderiv ℝ (coordinateMap (moebius (g p))) (coords basePoint) (0, 1) =
        halfFrame S e 2 (coords p)) : S.IsGauge g := by
  let B : Fin k → SL(2, ℂ) := fun i => A i * dilationMatrix 2 two_pos
  choose T hT using fun i => hcusp (B i) (S.isCuspHoroball_mul_dilationMatrix_of_cusps
    (hA.linearIndependent i) (hA.shift_meridian i) (hA.shift_longitude i)
    fun γ hγ hne => (hA.eq_of_nonempty i i γ hγ hne).2)
  obtain ⟨R, hR⟩ := (finite_range T).bddAbove
  obtain ⟨K, hK, hKS⟩ := S.exists_isCompact_subset_proj_image
    (hA.isCompact_compl_iUnion_deepCusp (2 * Real.exp R))
  refine ⟨hg, heq, K, hK, fun p hp => ?_⟩
  have h1 : S.proj p ∈ ⋃ i, S.deepCusp (A i) (2 * Real.exp R) := by
    by_contra hn
    obtain ⟨q, hq, hqp⟩ := hKS hn
    obtain ⟨γ, hγ, hγp⟩ := S.proj_eq_iff_exists_mem.1 hqp.symm
    exact hp γ hγ (hγp ▸ hq)
  obtain ⟨i, _, ⟨q, hq, rfl⟩, hqp⟩ := mem_iUnion.1 h1
  obtain ⟨γ, hγ, hγp⟩ := S.proj_eq_iff_exists_mem.1 hqp
  obtain ⟨C, rfl⟩ : ∃ C, moebius C = γ := ⟨g (γ p) * (g p)⁻¹, by
    rw [map_mul, heq γ hγ, map_inv, mul_inv_cancel_right]⟩
  obtain ⟨r, hr, rfl⟩ : q ∈ (fun p : UpperHalfSpace => dilationMatrix 2 two_pos • p) ''
      {p | Real.exp R < p.t} := by
    rwa [image_dilationMatrix_smul_setOf_lt]
  refine ⟨C * B i * dilationMatrix (Real.exp R) (Real.exp_pos R), ?_, fun q' hq' => ?_⟩
  · rw [horoball_mul_dilationMatrix]
    refine ⟨r, hr, ?_⟩
    rw [← hγp]
    simp only [B, mul_smul]
    rfl
  · rw [horoball_mul_dilationMatrix] at hq'
    obtain ⟨r', hr', rfl⟩ := hq'
    have hr'v : verticalLine r'.z (Real.log r'.t) = r' :=
      UpperHalfSpace.ext rfl (Real.exp_log r'.t_pos)
    have h3 := (isMIntegralCurveOn_verticalLine_iff hΦ).1 (hT i r'.z) (Real.log r'.t)
      ((hR ⟨i, rfl⟩).trans_lt ((Real.lt_log_iff_exp_lt r'.t_pos).2 hr'))
    rw [hr'v, Real.exp_log r'.t_pos] at h3
    have h4 : fderiv ℝ (coordinateMap (moebius (C * B i))) (coords r') (0, r'.t) =
        halfFrame S e 2 (coords (moebius (C * B i) r')) := by
      rw [map_mul, fderiv_coordinateMap_mul, ContinuousLinearMap.comp_apply, h3]
      exact fderiv_coordinateMap_halfFrame hΦ hγ (moebius (B i) r') 2
    have h5 : ((C * B i)⁻¹ * g (moebius (C * B i) r') : SL(2, ℂ)) 1 0 = 0 := by
      refine apply_one_zero_of_fderiv_vertical r'.t_pos ?_
      rw [map_mul, fderiv_coordinateMap_mul, ContinuousLinearMap.comp_apply, (hv _).1, (hv _).2,
        ← h4, ← ContinuousLinearMap.comp_apply, ← fderiv_coordinateMap_mul, ← map_mul,
        inv_mul_cancel, map_one, fderiv_coordinateMap_one]
      rfl
    have h6 : ((dilationMatrix (Real.exp R) (Real.exp_pos R))⁻¹ : SL(2, ℂ)) 1 0 = 0 := by
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      exact neg_eq_zero.2 (dilationMatrix_lower_left _ _)
    rw [mul_inv_rev, mul_assoc, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, h6, zero_mul, zero_add]
    exact mul_eq_zero_of_right _ h5

end Checks.ChernSimonsMetric

end
