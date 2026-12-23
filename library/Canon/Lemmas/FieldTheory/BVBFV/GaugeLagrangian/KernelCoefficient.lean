/-
The product of a kernel with two forms in coordinates.
-/
import Canon.Lemmas.FieldTheory.BVBFV.GaugeLagrangian.ImageSmooth
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamMonomial
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Global.BulkFubini

/-!
# The product of a kernel with two forms in coordinates

The coefficient of `π₁*b ∧ η ∧ π₂*a` in a product of two charts is that of the product of `b` with
the contraction of `η ∧ π₂*a` in the second point.  If `a` lives in a ball of interior points, this
contraction is integrable over the second point.

## Main results

* `BVBFV.chartCoefficient_kernelFactors`: the coefficient.
* `BVBFV.integrableOn_sliceContraction`: the integrability.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Metric Set Filter Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- A form of the first vectors times a kernel and a form of the second vectors, on vectors of the
first kind followed by the standard frame of the second kind. -/
theorem wedgeValue_sliceContraction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N n p q r D : ℕ} (β : E [⋀^Fin q]→L[ℝ] ℝ)
    (A : (E × EuclideanSpace ℝ (Fin N)) [⋀^Fin n]→L[ℝ] ℝ)
    (g : EuclideanSpace ℝ (Fin N) [⋀^Fin r]→L[ℝ] ℝ) (h : q + p = D) (w : Fin D → E) :
    wedgeValue [⟨q, β.compContinuousLinearMap (ContinuousLinearMap.fst ℝ E _)⟩, ⟨n, A⟩,
        ⟨r, g.compContinuousLinearMap (ContinuousLinearMap.snd ℝ E _)⟩]
        (Fin.append (fun i => (w i, 0)) fun i : Fin N => (0, EuclideanSpace.single i 1)) =
      wedgeAt β (sliceContraction p A g) (w ∘ Fin.cast h) := by
  have hβ : wedgeForm (degreeSum [(⟨q, β⟩ : HomForm E)]) [⟨q, β⟩] = β :=
    ContinuousAlternatingMap.ext fun v =>
      (wedgeForm_apply _ v).trans (wedgeValue_singleton_apply β v)
  have key := wedgeValue_append_frame (D := D) [(⟨q, β⟩ : HomForm E)]
    [⟨n, A⟩, ⟨r, g.compContinuousLinearMap (ContinuousLinearMap.snd ℝ E _)⟩]
    (ContinuousLinearMap.id ℝ E) h w fun i : Fin N => EuclideanSpace.single i 1
  refine key.trans ?_
  rw [hβ]
  rfl

variable {n : ℕ} {P : PolarisedManifold n}

/-- The sign of the frame of the chart at `c` at the point with coordinates `v`. -/
def frameSignAt (P : PolarisedManifold n) (c : P.M) (v : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  let y := (extChartAt (𝓡∂ (n + 1)) c).symm v
  frameSign (P.orientation.toFun y) fun i => tangentCoordChange (𝓡∂ (n + 1)) c y y
    (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1)

/-- The coordinates of two points as coordinates of a configuration. -/
def bulkPairCoordinates (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ
    ConfigurationVector n 2 0 :=
  (MeasurableEquiv.piFinTwo fun _ => EuclideanSpace ℝ (Fin (n + 1))).symm.trans
    (QuantisationTheory.BVBFV.bulkCoordinates n 2)

theorem measurePreserving_bulkPairCoordinates :
    MeasurePreserving (bulkPairCoordinates n) (volume.prod volume) volume :=
  QuantisationTheory.BVBFV.measurePreserving_bulkCoordinates.comp
    (volume_preserving_piFinTwo fun _ => EuclideanSpace ℝ (Fin (n + 1))).symm

/-- The velocities of the two points of a configuration. -/
def bulkPairVelocity (n : ℕ) : ConfigurationVector n 2 0 →L[ℝ]
    EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) :=
  ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.fst ℝ _ _))

/-- The coordinate frame at two points. -/
theorem bulkPairVelocity_configurationFrame (c x : Fin 2 → P.M) (e y : Fin 0 → P.N)
    (h : (n + 1) + (n + 1) = 2 * (n + 1) + 0 * n) :
    (⇑(bulkPairVelocity n) ∘ configurationFrame c x e y) ∘ Fin.cast h =
      Fin.append
        (fun i => (tangentCoordChange (𝓡∂ (n + 1)) (c 0) (x 0) (x 0)
          (EuclideanSpace.single i 1), 0))
        fun i => (0, tangentCoordChange (𝓡∂ (n + 1)) (c 1) (x 1) (x 1)
          (EuclideanSpace.single i 1)) := by
  have hi : ∀ (v : Fin 2) (a : Fin (n + 1)) (j : Fin (2 * (n + 1) + 0 * n)),
      j.val = a + (n + 1) * v → coordinateIndex n 2 0 j = Sum.inl (v, a) := fun v a j hj => by
    rw [coordinateIndex, Equiv.trans_apply,
      show j = Fin.castAdd (0 * n) (finProdFinEquiv (v, a)) from Fin.ext (by simp [hj]),
      finSumFinEquiv_symm_apply_castAdd]
    simp
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Function.comp_apply, Fin.append_left]
    rw [configurationFrame, hi 0 i _ (by simp)]
    simp [bulkPairVelocity]
  · simp only [Function.comp_apply, Fin.append_right]
    rw [configurationFrame, hi 1 i _ (by simp)]
    simp [bulkPairVelocity]

variable {η : P.PairForm n} {q r p : ℕ} {b : P.PointForm q} {a : P.PointForm r} {c : P.M} {δ : ℝ}

/-- **The coefficient of the product of the kernel with two forms** in a product of charts. -/
theorem chartCoefficient_kernelFactors (h : q + p = n + 1) {x₀ : P.M} (e : Fin 0 → P.N)
    {u v : EuclideanSpace ℝ (Fin (n + 1))} (hu : u ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target)
    (hv : v ∈ (extChartAt (𝓡∂ (n + 1)) c).target) :
    chartCoefficient P.orientation P.boundaryOrientation
        (fun x y w => (wedgeValue (valueList (kernelData P η) (kernelFactors P b a) x y) w : ℂ))
        ![x₀, c] e (bulkPairCoordinates n (u, v)) =
      ((frameSignAt P x₀ u * frameSignAt P c v * wedgeAt (formInChartB (𝓡∂ (n + 1)) x₀ b u)
        (sliceContraction p (formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, c) η (u, v))
          (formInChartB (𝓡∂ (n + 1)) c a v))
        (fun i => EuclideanSpace.single (Fin.cast h i) 1) : ℝ) : ℂ) := by
  set x := (extChartAt (𝓡∂ (n + 1)) x₀).symm u with hx
  set y := (extChartAt (𝓡∂ (n + 1)) c).symm v with hy
  set z := bulkPairCoordinates n (u, v)
  set X := configurationBulkPoint ![x₀, c] z
  set Y := configurationBoundaryPoint e z
  have hsign : configurationSign P.orientation P.boundaryOrientation ![x₀, c] X e Y =
        frameSignAt P x₀ u * frameSignAt P c v := by
    rw [configurationSign, Fin.prod_univ_two, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    rfl
  let T₀ := tangentCoordChange (𝓡∂ (n + 1)) x₀ x x
  let T₁ := tangentCoordChange (𝓡∂ (n + 1)) c y y
  let l : List (HomForm (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))) :=
    [⟨q, (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ from
        b x).compContinuousLinearMap (ContinuousLinearMap.fst ℝ _ _)⟩,
      ⟨n, show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ
        from η (x, y)⟩,
      ⟨r, (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin r]→L[ℝ] ℝ from
        a y).compContinuousLinearMap (ContinuousLinearMap.snd ℝ _ _)⟩]
  have hD : (n + 1) + (n + 1) = 2 * (n + 1) + 0 * n := by ring
  have hlist : valueList (kernelData P η) (kernelFactors P b a) X Y =
      l.map (·.comp (bulkPairVelocity n)) := rfl
  have hframe := bulkPairVelocity_configurationFrame ![x₀, c] X e Y hD
  have hval : wedgeValue (valueList (kernelData P η) (kernelFactors P b a) X Y)
      (configurationFrame ![x₀, c] X e Y) =
      wedgeValue (l.map (·.comp (T₀.prodMap T₁)))
        (Fin.append (fun i => (EuclideanSpace.single i 1, 0))
          fun i => (0, EuclideanSpace.single i 1)) := by
    rw [hlist, wedgeValue_map_comp, wedgeValue_map_comp, wedgeValue_congr_cast l hD, hframe]
    refine congrArg _ (funext fun i => ?_)
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Function.comp_apply, Fin.append_left]
      exact Prod.ext rfl (map_zero T₁).symm
    · simp only [Function.comp_apply, Fin.append_right]
      exact Prod.ext (map_zero T₀).symm rfl
  rw [chartCoefficient, hsign, hval]
  have hη : (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ
        from η (x, y)).compContinuousLinearMap (T₀.prodMap T₁) =
      formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, c) η (u, v) := kernelReading_comp η c hu hv
  have key := wedgeValue_sliceContraction (formInChartB (𝓡∂ (n + 1)) x₀ b u)
    (formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, c) η (u, v))
    (formInChartB (𝓡∂ (n + 1)) c a v) h fun i => EuclideanSpace.single i 1
  rw [← hη] at key ⊢
  exact (congrArg (fun t : ℝ => ((frameSignAt P x₀ u * frameSignAt P c v : ℝ) : ℂ) * (t : ℂ))
    key).trans (Complex.ofReal_mul _ _).symm

/-- The integral which defines the image converges absolutely at every point. -/
theorem integrableOn_sliceContraction (hη : IsSmoothOnTwoPoints P η)
    (ha : IsSmoothForm (𝓡∂ (n + 1)) a) (hδ : 0 < δ)
    (hball : ∀ v ∈ ball (extChartAt (𝓡∂ (n + 1)) c c) (13 * δ),
      v ∈ (extChartAt (𝓡∂ (n + 1)) c).target ∧ 0 < v 0)
    (hsupp : ∀ v ∈ ball (extChartAt (𝓡∂ (n + 1)) c c) (13 * δ),
      v ∉ closedBall (extChartAt (𝓡∂ (n + 1)) c c) δ → formInChartB (𝓡∂ (n + 1)) c a v = 0)
    (p : ℕ) {x₀ : P.M} {u : EuclideanSpace ℝ (Fin (n + 1))}
    (hu : u ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target) :
    IntegrableOn (fun v => sliceContraction p
      (formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, c) η (u, v))
      (formInChartB (𝓡∂ (n + 1)) c a v)) (closedBall (extChartAt (𝓡∂ (n + 1)) c c) δ) := by
  set φ := extChartAt (𝓡∂ (n + 1)) c with hφ
  set ψ := extChartAt (𝓡∂ (n + 1)) x₀ with hψ
  have hsub : closedBall (φ c) (2 * δ) ⊆ φ.target :=
    fun v hv => (hball v (closedBall_subset_ball (by linarith) hv)).1
  have hsub1 : closedBall (φ c) δ ⊆ closedBall (φ c) (2 * δ) :=
    closedBall_subset_closedBall (by linarith)
  by_cases hx : ψ.symm u ∈ φ.symm '' closedBall (φ c) (2 * δ)
  · obtain ⟨u', hu', he⟩ := hx
    have hint := integrableOn_sliceContraction_near hη ha hδ hball hsupp p
      (closedBall_subset_ball (by linarith : 2 * δ < 3 * δ) hu')
    have hs : ψ.symm u ∈ φ.source := he ▸ φ.map_target (hsub hu')
    refine ((ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (F := ℝ) (ι := Fin p)
      (tangentCoordChange (𝓡∂ (n + 1)) x₀ c (ψ.symm u))).integrable_comp hint).congr ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with v hv
    refine (sliceContraction_comp_fst _ _ _).trans ?_
    congr 1
    rw [← kernelReading_comp η c (hsub hu') (hsub (hsub1 hv)), ← kernelReading_comp η c hu
      (hsub (hsub1 hv)), he]
    ext w
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    refine congrArg _ (funext fun i => Prod.ext ?_ rfl)
    exact tangentCoordChange_comp (I := 𝓡∂ (n + 1))
      ⟨⟨ψ.map_target hu, hs⟩, mem_extChartAt_source _⟩
  · refine ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) ?_
    refine (contDiffOn_sliceContraction (s := closedBall (φ c) δ)
      ((hη.1 (x₀, c)).comp (contDiff_prodMk_right u).contDiffOn fun v hv => ?_)
      ((ha c).mono fun v hv => hsub (hsub1 hv))).continuousOn
    refine ⟨by rw [extChartAt_prod]; exact ⟨hu, hsub (hsub1 hv)⟩, fun h => hx ?_⟩
    rw [extChartAt_prod] at h
    exact ⟨v, hsub1 hv, h.symm⟩

end BVBFV
