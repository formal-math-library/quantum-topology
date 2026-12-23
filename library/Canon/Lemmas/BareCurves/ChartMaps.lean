/-
The curves of a chart are a family of maps of one surface.
-/
import Canon.Lemmas.BareCurves.ChartVelocities

/-!
# The maps of a chart

In the parametrisations of a chart its curves are maps of one surface, which depend smoothly on the
parameters.

## Main result

* `BareCurves.IsChart.isMapFamily`
-/

open Function Manifold Metric Module Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

private theorem eq_zero_of_sq_add_sq {b : EuclideanSpace ℝ (Fin 2)} (h : b 0 ^ 2 + b 1 ^ 2 = 0) :
    b = 0 := by
  ext k
  fin_cases k
  · show b 0 = 0
    nlinarith [sq_nonneg (b 0), sq_nonneg (b 1)]
  · show b 1 = 0
    nlinarith [sq_nonneg (b 0), sq_nonneg (b 1)]

/-- The turned vector is not a multiple of the vector. -/
private theorem eq_zero_of_turn_eq_smul {b : EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (h : turn b = c • b) : b = 0 := by
  have h0 : b 1 = c * b 0 := by simpa [turn] using congrArg (· 0) h
  have h1 : -b 0 = c * b 1 := by simpa [turn] using congrArg (· 1) h
  exact eq_zero_of_sq_add_sq (by linear_combination b 1 * h0 - b 0 * h1)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The derivative of a curve that solves a nonlinear Cauchy-Riemann equation is injective or
zero. -/
theorem injective_curveDeriv_or_eq_zero {A : E →L[ℝ] E} {u : S → X} {p : S}
    (h : ∀ b, curveDeriv (E := E) u p (turn b) = A (curveDeriv u p b)) :
    Injective (curveDeriv (E := E) u p) ∨ curveDeriv (E := E) u p = 0 := by
  refine or_iff_not_imp_left.2 fun hi => ContinuousLinearMap.ext fun w => ?_
  obtain ⟨b, hb, hb0⟩ : ∃ b, curveDeriv (E := E) u p b = 0 ∧ b ≠ 0 := by
    by_contra! h1
    exact hi ((injective_iff_map_eq_zero _).2 h1)
  have h1 : curveDeriv (E := E) u p (turn b) = 0 := by rw [h, hb, map_zero]
  have h2 : (b 0 ^ 2 + b 1 ^ 2) • w =
      (b 0 * w 0 + b 1 * w 1) • b + (b 1 * w 0 - b 0 * w 1) • turn b := by
    ext k
    fin_cases k <;> simp [turn] <;> ring
  have h3 := congrArg (curveDeriv (E := E) u p) h2
  rw [map_smul, map_add, map_smul, map_smul, hb, h1, smul_zero, smul_zero, add_zero,
    smul_eq_zero] at h3
  exact h3.resolve_left fun h4 => hb0 (eq_zero_of_sq_add_sq h4)

variable [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X} {P : Type} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {u : BareMap (range i)} {J' : P → u.carrier → EndoField E X} {r : ℝ} {y : V → P}
  {v : V → BareMap (range i)} {θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier}

/-- **The curves of a chart** are a smooth family of maps. -/
theorem IsChart.isMapFamily (h : IsChart i u J' r y v θ) (hE : finrank ℝ E = 6)
    (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (hc : IsClosed (range i)) {J : P → EndoField E X}
    (hJ : ∀ z ∈ ball 0 r, IsSmoothFamily J (y z))
    (hJ' : ∀ z ∈ ball 0 r, ∀ p m, J' (y z) p (i m) = J (y z) (i m))
    (hr : ∀ z ∈ ball 0 r, ∀ m v v', threefoldDeriv (E := E) i m v =
      structureAt (J (y z)) (i m) (threefoldDeriv i m v') → v = 0) :
    IsMapFamily (fun z => J (y z)) i (ball 0 r) fun z p => (v z).toFun (θ z p) where
  finrank_eq := hE
  isSmoothEmbedding := hi
  isClosed_range := hc
  isOpen := isOpen_ball
  isSmoothFamily z hz := (hJ z hz).comp (isOpen_ball.mem_nhds hz) h.contDiffOn
  isTotallyReal := hr
  contMDiffOn := h.contMDiffOn
  mapsTo z _ p hp := (v z).mapsTo_boundary
    ((BorderedRiemannSurface.apply_mem_boundary_iff (θ z) p).2 hp)
  isHolomorphic z hz p hp := by
    obtain ⟨j, -, hj⟩ := h.exists_surface
    obtain ⟨m, hm⟩ := (v z).mapsTo_boundary
      ((BorderedRiemannSurface.apply_mem_boundary_iff (θ z) p).2 hp)
    let D := surfaceDeriv (θ z) p
    have h1 (b) : D (j z p b) = turn (D b) := hj z hz p b
    refine ⟨j z p (EuclideanSpace.single 1 1), fun h0 => ?_, ?_⟩
    · have h2 : j z p (EuclideanSpace.single 1 1) =
          j z p (EuclideanSpace.single 1 1) 1 • EuclideanSpace.single 1 1 := by
        ext k
        fin_cases k <;> simp [h0]
      have h3 := h1 (EuclideanSpace.single 1 1)
      rw [h2, map_smul] at h3
      have h4 : (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) = 0 :=
        ((θ z).mfderivToContinuousLinearEquiv (by simp) p).map_eq_zero_iff.1
          (eq_zero_of_turn_eq_smul h3.symm)
      simp at h4
    · have h2 := (h.isHolomorphic z hz).curveDeriv_turn (p := θ z p)
        (((h.isSheetFamily z hz).1 _).isAlmostComplexStructure.comp_self _)
          (D (EuclideanSpace.single 1 1))
      have h3 : structureAt (J' (y z) ((θ z).symm (θ z p))) ((v z).toFun (θ z p)) =
        structureAt (J (y z)) ((v z).toFun (θ z p)) := hm ▸ hJ' z hz _ m
      have h4 : curveDeriv (E := E) (fun p => (v z).toFun (θ z p)) p =
        (curveDeriv (v z).toFun (θ z p)).comp D := curveDeriv_comp _ _ _
      rw [← h1, h3] at h2
      rwa [h4]
  injective_or z hz p := by
    have h1 := injective_curveDeriv_or_eq_zero fun b =>
      (h.isHolomorphic z hz).curveDeriv_turn (p := θ z p)
        (((h.isSheetFamily z hz).1 _).isAlmostComplexStructure.comp_self _) b
    have h2 : curveDeriv (E := E) (fun p => (v z).toFun (θ z p)) p =
      (curveDeriv (v z).toFun (θ z p)).comp (surfaceDeriv (θ z) p) := curveDeriv_comp _ _ _
    rw [h2]
    refine h1.imp (fun h => h.comp ((θ z).mfderivToContinuousLinearEquiv (by simp) p).injective)
      fun h => ?_
    rw [h, ContinuousLinearMap.zero_comp]

end BareCurves
