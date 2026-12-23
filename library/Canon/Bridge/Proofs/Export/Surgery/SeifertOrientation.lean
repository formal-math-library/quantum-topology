/-
Positive parametrisations of 3-manifolds and positive discs of surfaces, in the two parts of the library.
-/
import Canon.Bridge.Proofs.Manifold.LocalDegree
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Manifold3.SeifertFibred.PositiveMap
import Canon.Lemmas.Topology.LocalDegree
import Canon.Other.Proofs.Lemmas.Manifold.Disc.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.DiscChart
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.ExteriorChart

/-!
# Positive parametrisations and positive discs

## Main results

* `Export.exists_change_positiveDiscChart`: changes of positive discs have local degree one.
* `Export.isTopologicallyOrientationPreservingAt_of_isPositiveAt`: a positive parametrisation of
  a 3-manifold, read with the circle first, preserves orientations topologically.
-/

open Set Filter Topology Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- The change between two positive discs has local degree one. -/
theorem exists_change_positiveDiscChart {S : Canon.ClosedOrientedManifold 2} {c d : ℂ → S.carrier}
    (hc : Canon.IsPositiveDiscChart S c) (hd : Canon.IsPositiveDiscChart S d) {v : ℂ}
    (hv : c v ∈ range d) :
    ∃ (U : Set ℂ) (G : ℂ → ℂ), IsOpen U ∧ v ∈ U ∧ ContinuousOn G U ∧ (∀ w ∈ U, d (G w) = c w) ∧
      IsOrientationPreservingAt G v := by
  let ed := hd.isOpenEmbedding.toOpenPartialHomeomorph d
  set U := c ⁻¹' range d
  have hU : IsOpen U := hd.isOpen_range.preimage hc.contMDiff.continuous
  let G : ℂ → ℂ := ed.symm ∘ c
  have hG : ∀ w ∈ U, d (G w) = c w := by
    rintro w ⟨z, hz⟩
    show d (ed.symm (c w)) = c w
    rw [← hz, show ed.symm (d z) = z from hd.isOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  have hGc : ContinuousOn G U := ed.continuousOn_symm.comp hc.contMDiff.continuous.continuousOn
    fun w (hw : c w ∈ range d) => by
      show c w ∈ ed.target
      simpa [ed] using hw
  have heq : (d ∘ G) =ᶠ[𝓝 v] c := eventuallyEq_of_mem (hU.mem_nhds hv) fun w hw => hG w hw
  have hsm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ G v :=
    (hd.isLocalDiffeomorph (G v)).contMDiffAt_of_comp_o (hGc.continuousAt (hU.mem_nhds hv))
      ((hc.contMDiff v).congr_of_eventuallyEq heq)
  have hdiff : DifferentiableAt ℝ G v := (hsm.mdifferentiableAt (by simp)).differentiableAt
  exact ⟨U, G, hU, hv, hGc, hG, isOrientationPreservingAt_of_hasFDerivAt hdiff.hasFDerivAt
    (mem_of_superset (hU.mem_nhds hv) fun w hw => hGc.continuousAt (hU.mem_nhds hw))
    (hc.det_fderiv_pos hd heq.symm hdiff)⟩

/-- The coordinates of space with the first one last. -/
def cyclicCoord : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w => ![w 1, w 2, w 0]
      invFun := fun y => !₂[y 2, y 0, y 1]
      map_add' := fun w w' => by ext i; fin_cases i <;> simp
      map_smul' := fun c w => by ext i; fin_cases i <;> simp
      left_inv := fun w => by ext i; fin_cases i <;> simp
      right_inv := fun y => by ext i; fin_cases i <;> simp }

/-- A positive parametrisation, read with the circle first, preserves orientations
topologically. -/
theorem isTopologicallyOrientationPreservingAt_of_isPositiveAt {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    {o : Manifold.Orientation (𝓡 3) M} {ψ : ℂ × Circle → M} {v : EuclideanSpace ℝ (Fin 3)}
    (h : Manifold3.IsPositiveAt o ψ
      ((Canon.solidTorusCoord v).2, (Canon.solidTorusCoord v).1)) :
    Canon.IsTopologicallyOrientationPreservingAt (Canon.standardOrientation 3) o.toOther
      (fun w => ψ ((Canon.solidTorusCoord w).2, (Canon.solidTorusCoord w).1)) v := by
  set a : ℂ × Circle := ((Canon.solidTorusCoord v).2, (Canon.solidTorusCoord v).1)
  obtain ⟨e, he, hop⟩ := h
  let e₀ : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := e
  let L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    cyclicCoord.trans e₀.equivFun.toContinuousLinearEquiv.symm
  refine ⟨L, ?_, Bridge.otherPreservingAt_of_preservingAt ?_⟩
  · have hstd : Canon.IsPositiveFrame ((Canon.standardOrientation 3).orient v)
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
          (finCongr finrank_euclideanSpace_fin.symm)) :=
      Canon.isPositiveFrame_orientation_self _
    refine Canon.preservesOrientation_of_isPositiveFrame L.bijective hstd rfl ?_
    set e' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
      e₀.reindex (finCongr finrank_euclideanSpace_fin.symm)
    rw [show o.toOther.orient (ψ a) = rayOfNeZero ℝ e'.det e'.det_ne_zero from he.symm]
    refine (Canon.isPositiveFrame_rayOfNeZero _).2 ?_
    rw [Basis.det_reindex, Basis.det_apply, Matrix.det_fin_three]
    have key : ∀ i j : Fin 3, e₀.repr (L (EuclideanSpace.single i (1 : ℝ))) j =
        cyclicCoord (EuclideanSpace.single i (1 : ℝ)) j := fun i j => by
      exact congrFun (e₀.equivFun.apply_symm_apply _) j
    simp [Basis.toMatrix_apply, Canon.frameMap, key]
    simp [cyclicCoord]
  · have hc := (hop.conj cyclicCoord.symm)
    rw [map_zero] at hc
    have ht := isOrientationPreservingAt_add_right (-v) v
    refine (IsOrientationPreservingAt.comp (g := fun w => w + -v) (x := v) (by
      rw [add_neg_cancel]; exact hc) ht).congr
        (Eventually.of_forall fun w => ?_)
    show cyclicCoord.symm (e.equivFun (extChartAt (𝓡 3) (ψ a) (ψ (Manifold3.coverMap a _)))) = _
    have hw : Manifold3.coverMap a
        ((cyclicCoord.symm.symm (w + -v) 0 : ℂ) + (cyclicCoord.symm.symm (w + -v) 1 : ℂ) *
          Complex.I, cyclicCoord.symm.symm (w + -v) 2) =
        ((Canon.solidTorusCoord w).2, (Canon.solidTorusCoord w).1) := by
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;>
        simp [a, Manifold3.coverMap, cyclicCoord, Canon.solidTorusCoord, Circle.exp_add]
    rw [hw]
    simp [L]
    rfl

end Export

end
