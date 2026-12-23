/-
The Chern–Simons invariant of a hyperbolic 3-manifold and that of its metric.
-/
import Canon.Lemmas.Checks.ChernSimonsMetric.LogIntegral
import Canon.Lemmas.Checks.ChernSimonsMetric.StructureIndependence
import Canon.Lemmas.Checks.ChernSimonsMetric.VerticalFrame
import Canon.Lemmas.Manifold.Orientation.UniformSign

/-!
# The Chern–Simons invariant of a hyperbolic metric

The invariant `Hyperbolic.IsChernSimonsInvariant` of a hyperbolic 3-manifold of finite volume is
defined by gauges of the holonomy.  Here it is computed from the Levi-Civita connection of the
hyperbolic metric.

## Main results

* `Checks.ChernSimonsMetric.isChernSimonsInvariant_iff_of_isPositive`: the invariant is `-1/8` times
  the integral of the Chern–Simons form in an orthonormal frame whose third vector points into the
  cusps, modulo `π²`.
-/

open Set MeasureTheory Manifold Hyperbolic Hyperbolic.CoordinateModels
open scoped MatrixGroups Manifold ContDiff Real Topology

noncomputable section

namespace Checks.ChernSimonsMetric

open UpperHalfSpace

/-- Congruence of real numbers modulo `p`. -/
theorem coe_addCircle_eq_iff {p c d : ℝ} :
    (c : AddCircle p) = (d : AddCircle p) ↔ ∃ n : ℤ, c = n * p + d := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  exact exists_congr fun n => by rw [zsmul_eq_mul, eq_sub_iff_add_eq, eq_comm]

/-- The real part of the integral of a gauge. -/
theorem re_chernSimonsIntegral {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
    (hΓ : S.IsOriented) (hv : S.volume ≠ ⊤) {g : UpperHalfSpace → SL(2, ℂ)} (hg : S.IsGauge g)
    {F : Set UpperHalfSpace} (hF : IsFundamentalDomain S.Γ F) :
    (chernSimonsIntegral g F).re = ∫ x in coords '' F, (chernSimonsDensity g x).re := by
  obtain ⟨k, m, l, A, a, b, hA⟩ := exists_isCuspCoordinates hΓ hv
  exact (integral_re ((FiniteTypeFoundations.integrableOn_image_coords_iff F _).2
    (FiniteTypeFoundations.integrableOn_cubicDensity_of_isGauge hΓ hA hg hv hF))).symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {h : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)} {S : CompleteStructure M}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {o : Manifold.Orientation (𝓡 3) M}

/-- A form of top degree with pull-back zero at a point is zero at its image. -/
theorem eq_zero_of_pullback_proj_eq_zero
    (hΦ : IsDevelopingCover isModel_upperHalfSpaceCoord h (S.proj ∘ upperHalfSpacePoint))
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ} {y : EuclideanSpace ℝ (Fin 3)}
    (hy : pullback (𝓡 3) (𝓡 3) (fun y => S.proj (logChart y)) α y
      (fun i => EuclideanSpace.single i 1) = 0) : α (S.proj (logChart y)) = 0 := by
  let L : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearEquiv.ofBijective
      (mfderiv (𝓡 3) (𝓡 3) (fun y => S.proj (logChart y)) y :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).toLinearMap
      (bijective_mfderiv_proj_logChart hΦ y)
  let α' : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ := α (S.proj (logChart y))
  have h1 : α'.toAlternatingMap = 0 := by
    refine (AlternatingMap.map_basis_eq_zero_iff
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map L) _).1 (Eq.trans ?_ hy)
    refine congrArg α' (funext fun i => (Module.Basis.map_apply _ L i).trans ?_)
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rfl
  exact ContinuousAlternatingMap.toAlternatingMap_injective h1

/-- A hyperbolic structure is positive for one of the two orientations. -/
theorem isPositive_or_isPositive_neg (o : Manifold.Orientation (𝓡 3) M)
    (hΦ : IsDevelopingCover isModel_upperHalfSpaceCoord h (S.proj ∘ upperHalfSpacePoint)) :
    S.IsPositive o ∨ S.IsPositive (-o) :=
  ((Orientation.euclidean 3).forall_preservesAt_or_forall_neg o (n := ∞) (by simp)
    (isPreconnected_univ (α := EuclideanSpace ℝ (Fin 3))) (f := fun y => S.proj (logChart y))
    (fun y _ => isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.Eventually.of_forall (contMDiff_proj_logChart hΦ))
      (bijective_mfderiv_proj_logChart hΦ y))).imp (fun hS y => hS y trivial)
      fun hS y => hS y trivial

variable [T2Space M] [SigmaCompactSpace M]

/-- **The Chern–Simons invariant of a hyperbolic 3-manifold of finite volume is that of its
metric**: modulo `π²` it is `-1/8` times the integral of the form
`tr (A ∧ dA + (2/3) A ∧ A ∧ A)` of the Levi-Civita connection, in any orthonormal frame whose third
vector points into the cusps, so that far out it is the velocity of the vertical lines of every
cusp. -/
theorem isChernSimonsInvariant_iff_of_isPositive (hS : S.IsPositive o) (hvol : S.volume ≠ ⊤)
    (hΦ : IsDevelopingCover isModel_upperHalfSpaceCoord h (S.proj ∘ upperHalfSpacePoint))
    (horth : ∀ x i j, h.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hcusp : ∀ B, S.IsCuspHoroball B → ∃ T : ℝ, ∀ z,
      IsMIntegralCurveOn (fun s => S.proj (moebius B (verticalLine z s))) (e 2) (Ioi T)) {c : ℝ} :
    IsChernSimonsInvariant o c ↔ ∃ n : ℤ, c = n * π ^ 2 -
      1 / 8 * integral (𝓡 3) o (matrixChernSimonsForm (frameConnectionEntry he)) := by
  obtain ⟨k, m, l, A, a, b, hA⟩ := exists_isCuspCoordinates hS.isOriented hvol
  obtain ⟨g, hgs, heq, hv, hge⟩ := exists_equivariant_matrixChernSimonsForm hΦ horth he
  have hg : S.IsGauge g := isGauge_of_isMIntegralCurveOn hΦ hA hcusp hgs heq hv
  obtain ⟨F, hFm, hF, hFd⟩ := exists_fundamentalDomain S
  obtain ⟨T, -, hT⟩ := FiniteTypeFoundations.exists_forall_cubicDensity_eq_zero hS.isOriented hA hg
  have hsupp : IsCompact
      (closure {x | matrixChernSimonsForm (frameConnectionEntry he) x ≠ 0}) := by
    refine (hA.isCompact_compl_iUnion_deepCusp T).of_isClosed_subset isClosed_closure
      (closure_minimal (fun x hx hn => hx ?_)
        (isOpen_iUnion fun i => S.isOpen_deepCusp (A i) T).isClosed_compl)
    obtain ⟨i, _, ⟨q, hq, rfl⟩, rfl⟩ := mem_iUnion.1 hn
    have h0 : chernSimonsDensity g (coords (A i • q)) = 0 := by
      have := (hT i 1 q (by rw [map_one]; exact one_mem _) hq).1
      rwa [one_mul, FiniteTypeFoundations.cubicDensity_eq_chernSimonsDensity] at this
    show matrixChernSimonsForm (frameConnectionEntry he) (S.proj (A i • q)) = 0
    rw [← logChart_toLog (A i • q)]
    refine eq_zero_of_pullback_proj_eq_zero hΦ ?_
    have h1 : fromLog (toLog (coords (A i • q))) = coords (A i • q) :=
      congrArg coords (logChart_toLog _)
    rw [hge, h1, h0, Complex.zero_re, mul_zero, mul_zero]
  have hint := integral_eq_setIntegral_of_preserves (U := logChart ⁻¹' F)
    (isSmoothForm_matrixChernSimonsForm (isSmoothForm_frameConnectionEntry he)) hsupp
    (contMDiff_proj_logChart hΦ) hS (hFm.preimage logChartHomeomorph.continuous.measurable)
    (fun y hy y' hy' hyy => ?_) (eq_univ_of_forall fun x => ?_)
  · simp only [hge] at hint
    rw [integral_const_mul, setIntegral_exp_mul_fromLog hFm fun x => (chernSimonsDensity g x).re,
      ← re_chernSimonsIntegral hS.isOriented hvol hg hFd] at hint
    have hrc : 1 / 8 * integral (𝓡 3) o (matrixChernSimonsForm (frameConnectionEntry he)) =
        (chernSimonsIntegral g F).re := by
      rw [hint]
      ring
    rw [hrc]
    exact (isChernSimonsInvariant_iff_chernSimonsClass_eq hS hvol hg hFd).trans coe_addCircle_eq_iff
  · obtain ⟨γ, hγ, hγy⟩ := S.proj_eq_iff_exists_mem.1 hyy
    have h1 : (⟨γ, hγ⟩ : S.Γ) = 1 := (hF (logChart y)).unique
      (show γ (logChart y) ∈ F from hγy ▸ hy') (show (1 : S.Γ) • logChart y ∈ F by rwa [one_smul])
    exact logChartHomeomorph.injective
      ((congrArg (fun δ : S.Γ => δ.1 (logChart y)) h1.symm).trans hγy)
  · obtain ⟨p, rfl⟩ := S.proj_surj x
    obtain ⟨γ, hγ, -⟩ := hF p
    refine ⟨toLog (coords (γ.1 p)), ?_, ?_⟩
    · show logChart _ ∈ F
      rw [logChart_toLog]
      exact hγ
    · show S.proj (logChart _) = _
      rw [logChart_toLog]
      exact S.proj_apply_of_mem γ.2 p

end Checks.ChernSimonsMetric

end
