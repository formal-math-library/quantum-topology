/-
The smooth ball, given as a single tetrahedron.
-/
import Canon.Lemmas.ComplementaryLemmas.TetrahedronBall.Subdivision
import Canon.Manifold.Models.ClosedBall
import Canon.Topology.PiecewiseLinear.PiecewiseDifferentiable
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# The ball as a smoothing of a subdivided tetrahedron

The homeomorphism from the tetrahedron onto the closed unit ball of `ℝ³` is a smooth immersion on
each simplex of the subdivision of the tetrahedron at its centre.

## Main definitions and results

* `ComplementaryLemmas.TetrahedronBall.pl`: the smooth closed unit ball as a piecewise linear manifold
  that is given as a single tetrahedron.
* `ComplementaryLemmas.TetrahedronBall.exists_subdivision`: there is a subdivision of the tetrahedron on
  which the homeomorphism onto the ball is a piecewise smooth immersion.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Manifold EuclideanGeometry
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace ComplementaryLemmas.TetrahedronBall

/-- The homeomorphism from the tetrahedron onto the smooth ball. -/
def homeo : complex.space ≃ₜ ClosedBall 3 := toClosedBall

/-- The homeomorphism is given by `toBall`. -/
@[simp]
theorem val_homeo (p : complex.space) : (homeo p).val = toBall p := rfl

/-- The smooth closed unit ball, given as a single tetrahedron. -/
def pl : PLManifold 3 (ClosedBall 3) := tetrahedron

/-- **The ball is a smoothing of the tetrahedron, subdivided at its centre.** -/
theorem isPiecewiseSmoothImmersion_subdivision : subdivision.IsPiecewiseSmoothImmersion (𝓡∂ 3)
    fun x => homeo ⟨x, space_subdivision.subset x.2⟩ := by
  intro s hs x hx
  obtain ⟨i, hi⟩ := exists_least hs
  have hxK : (x : EuclideanSpace ℝ (Fin 4)) ∈ complex.space := space_subdivision.subset x.2
  have hpos : 0 < pieceSize i (x : EuclideanSpace ℝ (Fin 4)) := by
    rw [pieceSize_eq (hi x hx)]
    exact size_pos hxK
  set y : ClosedBall 3 := homeo ⟨x, hxK⟩ with hy
  obtain ⟨U, hU, hne⟩ : ∃ U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      chartAt (EuclideanHalfSpace 3) y = ClosedBall.chart U ∧ U y.val ≠ ClosedBall.pole 3 := by
    rw [ClosedBall.chartAt_eq]
    split_ifs with h
    · exact ⟨_, rfl, by simpa [h] using ClosedBall.neg_pole_ne_pole⟩
    · exact ⟨_, rfl, by simpa using h⟩
  have hxy : piece i (x : EuclideanSpace ℝ (Fin 4)) = y.val := piece_eq (hi x hx)
  have hcont : ContinuousAt (piece i) (x : EuclideanSpace ℝ (Fin 4)) :=
      (contDiffAt_piece hpos).continuousAt
  have hV : {q : EuclideanSpace ℝ (Fin 4) | 0 < pieceSize i q} ∈ 𝓝 (x : EuclideanSpace ℝ (Fin 4)) :=
    (isOpen_lt continuous_const (contDiff_pieceSize i).continuous).mem_nhds hpos
  have hW :
      {q : EuclideanSpace ℝ (Fin 4) | U (piece i q) ≠ ClosedBall.pole 3} ∈
      𝓝 (x : EuclideanSpace ℝ (Fin 4)) :=
    (U.continuous.continuousAt.comp hcont).eventually_ne (by simpa [hxy] using hne)
  refine ⟨fun q => inversion (ClosedBall.pole 3) (Real.sqrt 2) (U (piece i q)), _,
    Filter.inter_mem hV hW, fun q hq => ?_, fun q hq => ?_, fun v hv h => ?_⟩
  · refine ContDiffAt.contDiffWithinAt ?_
    exact ContDiffAt.inversion contDiffAt_const contDiffAt_const
      (U.contDiff.contDiffAt.comp q (contDiffAt_piece hq.1)) hq.2
  · have hqK : (q : EuclideanSpace ℝ (Fin 4)) ∈ complex.space := space_subdivision.subset q.2
    have hqy : (homeo ⟨q, hqK⟩).val = piece i (q : EuclideanSpace ℝ (Fin 4)) :=
        (piece_eq (hi q hq.2)).symm
    have hsrc : homeo ⟨q, hqK⟩ ∈ (ClosedBall.chart U).source := by
      change U (homeo ⟨q, hqK⟩).val ≠ _
      rw [hqy]
      exact hq.1.2
    refine ⟨?_, ?_⟩
    · rw [extChartAt_source, hU]
      exact hsrc
    · change _ = ((chartAt (EuclideanHalfSpace 3) y) (homeo ⟨q, hqK⟩)).1
      rw [hU, ClosedBall.val_chart_apply U hsrc, hqy]
  · have h1 : HasFDerivAt (piece i) (fderiv ℝ (piece i) x) (x : EuclideanSpace ℝ (Fin 4)) :=
      ((contDiffAt_piece hpos).differentiableAt (by simp)).hasFDerivAt
    have h2 : U (piece i (x : EuclideanSpace ℝ (Fin 4))) ≠ ClosedBall.pole 3 :=
        by rw [hxy]; exact hne
    have h3 := (hasFDerivAt_inversion (R := Real.sqrt 2) h2).comp (x : EuclideanSpace ℝ (Fin 4))
      ((U.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).comp (x :
          EuclideanSpace ℝ (Fin 4)) h1)
    replace h :=
        (congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
        L v) (HasFDerivAt.fderiv h3)).symm.trans h
    refine fderiv_piece_injective hxK hpos (sum_eq_zero_of_mem_vectorSpan ?_ hv) ?_
    · rw [← space_subdivision]
      exact subdivision.subset_space hs
    · have hc :
        (Real.sqrt 2 / dist (U (piece i (x : EuclideanSpace ℝ (Fin 4)))) (ClosedBall.pole 3)) ^ 2 ≠
        0 :=
        pow_ne_zero _ (div_ne_zero ClosedBall.sqrt_two_ne_zero (dist_ne_zero.2 h2))
      have h4 := (smul_eq_zero.1 h).resolve_left hc
      have h5 := (LinearIsometryEquiv.map_eq_zero_iff _).1 h4
      exact (LinearIsometryEquiv.map_eq_zero_iff U).1 h5

/-- **The ball is a smoothing of a subdivision of the tetrahedron.** -/
theorem exists_subdivision :
    ∃ (T : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4))) (h : T.space = complex.space),
    T.faces.Finite ∧
      (∀ t ∈ T.faces, ∃ s ∈ complex.faces, convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 4))) ⊆
          convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 4)))) ∧
      T.IsPiecewiseSmoothImmersion (𝓡∂ 3) fun x => homeo ⟨x, h.subset x.2⟩ := by
  classical
  refine ⟨subdivision, space_subdivision, ?_, fun t ht => ?_,
    isPiecewiseSmoothImmersion_subdivision⟩
  · exact finite_faces_starring _ isCombinatorialManifoldWithBoundary.1 _
  · exact exists_convexHull_subset_of_mem_starring _ _ ht

end ComplementaryLemmas.TetrahedronBall
