/-
The differential of an orientation-preserving homeomorphism.
-/
import Canon.Manifold.OrientedHomeomorphic
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.HomeomorphChart
import Canon.Lemmas.Manifold.Orientation.HomeomorphDifferential
import Canon.Lemmas.Topology.LocalDegreeNormed
import Canon.Topology.OrientationPreserving

/-!
# Orientation-preserving homeomorphisms which are diffeomorphisms

Where an orientation-preserving homeomorphism has an injective differential, the differential
carries the one orientation to the other: read in the charts and followed by the inverse of its
linear model it has local degree one, so a positive Jacobian determinant.

* `BordismPresentation.ModularFunctor.preservesAt_of_homeomorphPreserves`.
* `BordismPresentation.ModularFunctor.preserves_iff_homeomorphPreserves`.
-/

open scoped Manifold Topology ContDiff
open Module Set Manifold Manifold.Orientation

namespace BordismPresentation.ModularFunctor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- Where an orientation-preserving homeomorphism of finite-dimensional manifolds has an
injective differential, this differential carries the one orientation to the other. -/
theorem preservesAt_of_homeomorphPreserves [IsManifold I 1 M] [IsManifold I' 1 M']
    {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {h : M ≃ₜ M'}
    (hh : o.HomeomorphPreserves o' h) {x : M} (hx : I.IsInteriorPoint x)
    (hd : MDifferentiableAt I I' h x) (hinj : Function.Injective (mfderiv I I' h x)) :
    o.PreservesAt o' h x := by
  obtain ⟨A, U, G, hAo, hU, hG, hv⟩ := homeomorphPreserves_iff_forall_exists_chart.1 hh x hx
  let D : E →L[ℝ] E' := mfderiv I I' h x
  let A' : E ≃ₗ[ℝ] E' := A
  set p : E := extChartAt I x x with hp_def
  set q : E' := extChartAt I' (h x) (h x) with hq_def
  set F : E → E' := writtenInExtChartAt I I' x h with hF_def
  have hF : HasFDerivAt F D p :=
    hd.hasMFDerivAt.2.hasFDerivAt (range_mem_nhds_isInteriorPoint hx)
  have hFp : F p = q := by
    simp [hF_def, writtenInExtChartAt, hp_def, hq_def]
  have : FiniteDimensional ℝ E' := A'.finiteDimensional
  let B : E' →L[ℝ] E := LinearMap.toContinuousLinearMap (A'.symm : E' →ₗ[ℝ] E)
  have hBA : ∀ w : E, B (A' w) = w := fun w => A'.symm_apply_apply w
  have hAB : ∀ w : E', A' (B w) = w := fun w => A'.apply_symm_apply w
  have hk : HasFDerivAt (B ∘ F) (B.comp D) p := B.hasFDerivAt.comp p hF
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  -- the homeomorphism, read in the charts and followed by the inverse of `A`, has local degree one
  have hop : IsOrientationPreservingAt (B ∘ F) p := by
    refine isOrientationPreservingAt_of_homotopy hk.continuousAt hε
      (fun t y => B (G (y, t) - q)) ?_ ?_ ?_ ?_
    · have h1 : ContinuousOn (fun z : ℝ × E => G (z.2, z.1))
          (Icc (0 : ℝ) 1 ×ˢ (Metric.ball p ε \ {p})) :=
        hG.comp (by fun_prop : Continuous fun z : ℝ × E => (z.2, z.1)).continuousOn
          (fun z hz => ⟨hball hz.2.1, hz.1⟩)
      exact B.continuous.comp_continuousOn (h1.sub continuousOn_const)
    · intro y hy
      show B (G (y, 0) - q) = B (F y) - B (F p)
      rw [(hv y (hball hy.1)).1, hFp, map_sub]
      rfl
    · intro y hy
      show B (G (y, 1) - q) = y - p
      rw [(hv y (hball hy.1)).2.1]
      exact hBA _
    · intro t ht y hy h0
      have h1 : G (y, t) - q = 0 := by
        have h2 := congrArg A' h0
        rwa [hAB, map_zero] at h2
      exact hy.2 (((hv y (hball hy.1)).2.2 t ht).1 (sub_eq_zero.1 h1))
  have hne : (B.comp D).det ≠ 0 := by
    intro h0
    have h1 := LinearMap.bot_lt_ker_of_det_eq_zero
      (f := ((B.comp D : E →L[ℝ] E) : E →ₗ[ℝ] E)) h0
    have h2 : LinearMap.ker ((B.comp D : E →L[ℝ] E) : E →ₗ[ℝ] E) = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro a b hab
      have h3 : A' (B (D a)) = A' (B (D b)) := congrArg A' hab
      rw [hAB, hAB] at h3
      exact hinj h3
    rw [h2] at h1
    exact lt_irrefl _ h1
  have hdet : 0 < (B.comp D).det := by
    by_contra hneg
    exact not_isOrientationPreservingAt_of_hasFDerivAt_of_det_neg hk
      (lt_of_le_of_ne (not_lt.1 hneg) hne) hop
  let C : E ≃ₗ[ℝ] E := ((B.comp D).toContinuousLinearEquivOfDetNeZero hne).toLinearEquiv
  have hC : ∀ w : E, C w = B (D w) := fun w => rfl
  let ox : _root_.Orientation ℝ E (Fin (finrank ℝ E)) := o.toFun x
  have hCo : _root_.Orientation.map (Fin (finrank ℝ E)) C ox = ox :=
    (_root_.Orientation.map_eq_iff_det_pos ox C (Fintype.card_fin _)).2 hdet
  have hCA : ∀ w : E, A' (C w) = D w := fun w => (congrArg A' (hC w)).trans (hAB (D w))
  refine ⟨C.trans A', hCA, ?_⟩
  refine (Manifold.Orientation.PreservesAt.reindex_map_trans C A' rfl A'.finrank_eq
    (C.trans A').finrank_eq ox).trans ?_
  rw [Manifold.Orientation.reindex_finCongr_self, hCo]
  exact hAo


/-- A diffeomorphism of manifolds without boundary preserves orientation through its differential
exactly when it does so as a homeomorphism. -/
theorem preserves_iff_homeomorphPreserves [IsManifold I ∞ M] [IsManifold I' ∞ M']
    [BoundarylessManifold I M] {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
    (f : M ≃ₘ^∞⟮I, I'⟯ M') :
    o.Preserves o' f ↔ o.HomeomorphPreserves o' f.toHomeomorph :=
  ⟨fun hf => homeomorphPreserves_of_forall_preservesAt (fun x _ => f.mdifferentiable (by simp) x)
    fun x _ => hf x, fun hh x => preservesAt_of_homeomorphPreserves hh
    BoundarylessManifold.isInteriorPoint (f.mdifferentiable (by simp) x)
    (f.mfderivToContinuousLinearEquiv (by simp) x).injective⟩

end BordismPresentation.ModularFunctor
