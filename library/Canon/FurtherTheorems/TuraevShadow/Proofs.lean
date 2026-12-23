/-
Shadows of closed oriented 3-manifolds: proof.
-/
import Canon.FurtherTheorems.TuraevShadow.Proofs.BoundarySmoothing
import Canon.FurtherTheorems.TuraevShadow.Proofs.Determination
import Canon.FurtherTheorems.TuraevShadow.Proofs.Filling
import Canon.FurtherTheorems.TuraevShadow.Statements
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.OrientedShadow

/-!
# Every closed oriented 3-manifold has a shadow: proof

## Main results

* `FurtherTheorems.TuraevShadow.exists_shadow_and_homeomorph_of_gleam_eq_proved`
-/

open Geometry Geometry.SimplicialComplex FurtherTheorems.ShadowExistence
open scoped Manifold ContDiff

namespace FurtherTheorems.TuraevShadow

/-- **Every closed oriented 3-manifold has a shadow**, and a shadow with its gleams determines the
3-manifold.

Route: (1) each component of `M` is the result of a surgery on a framed link in the 3-sphere
(Lickorish and Wallace).  The link exterior has a triangulation that extends a given one of the
boundary tori (Moise), so the 4-ball with the 2-handles is a polyhedron `W` with boundary `M`
(`exists_filling`).  It collapses onto the cone over the attaching circles with the cores of the
handles, and a 4-manifold that collapses onto a complex of dimension two collapses onto a closed
flat simple polyhedron (`HandleCalculus.Shadow.exists_orientableShadow`).  The smoothing by `M`
exists since homeomorphic smooth 3-manifolds are diffeomorphic
(`exists_isBoundarySmoothing_of_homeomorph`).  (2) A PL homeomorphism of shadows that keeps the
gleams extends over the 4-manifolds, with orientations (`exists_homeomorphPreserves_of_gleam`). -/
theorem exists_shadow_and_homeomorph_of_gleam_eq_proved (M : Type) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [Nonempty M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) :
    (∃ (n : ℕ) (W : SimplicialComplex ℝ (Fin n → ℝ)) (oW : W.Orientation 4)
      (h : (W.boundary 4).space ≃ₜ M) (X : Set (Fin n → ℝ)),
      W.IsCombinatorialManifoldWithBoundary 4 ∧ oW.IsBoundarySmoothing h o ∧
        IsFlatSimpleSubpolyhedron X W.space ∧ PolyhedronCollapses W.space X) ∧
    ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]
      (W : SimplicialComplex ℝ E) (oW : W.Orientation 4) (h : (W.boundary 4).space ≃ₜ M)
      (M' : Type) [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
      [IsManifold (𝓡 3) ∞ M'] (o' : Manifold.Orientation (𝓡 3) M')
      (W' : SimplicialComplex ℝ F) (oW' : W'.Orientation 4) (h' : (W'.boundary 4).space ≃ₜ M')
      (T : SimplicialComplex ℝ E) (T' : SimplicialComplex ℝ F) (e : PLEquiv T T'),
      W.IsCombinatorialManifoldWithBoundary 4 → oW.IsBoundarySmoothing h o →
      IsFlatSimpleSubpolyhedron T.space W.space → PolyhedronCollapses W.space T.space →
      W'.IsCombinatorialManifoldWithBoundary 4 → oW'.IsBoundarySmoothing h' o' →
      IsFlatSimpleSubpolyhedron T'.space W'.space → PolyhedronCollapses W'.space T'.space →
      (∀ x : T.space, (x : E) ∈ discPoints T.space →
        ∀ (L : RegionLineField oW T.space (regionAt T.space x))
          (L' : RegionLineField oW' T'.space (regionAt T'.space (e.toEquiv x))),
          L.gleam = L'.gleam) →
      ∃ f : M ≃ₜ M', o.HomeomorphPreserves o' f := by
  refine ⟨?_, ?_⟩
  · obtain ⟨n, _, -, hWl, ⟨W, hW, rfl, ⟨oK⟩⟩, ⟨K, hK, hKne, hKd, hWK⟩, ⟨e⟩, hext⟩ :=
      exists_filling o
    have hWm : W.IsCombinatorialManifoldWithBoundary 4 :=
      (PLTopology.isCombinatorialManifoldWithBoundary_iff_isLocallyCube hW).2 hWl
    have hb := space_boundary_eq_boundarySet hWm
    rw [← hb] at e hext
    obtain ⟨oW, h, hs⟩ := exists_isBoundarySmoothing_of_homeomorph o hWm oK e hext
    obtain ⟨X, -, hX, hWX, -⟩ := HandleCalculus.Shadow.exists_orientableShadow hWm hK hKne hKd hWK
    exact ⟨n, W, oW, h, X, hWm, hs, hX, hWX⟩
  · intro E F _ _ _ _ _ _ W oW h M' _ _ _ o' W' oW' h' T T' e hW hs hT hWT hW' hs' hT' hWT' hg
    exact exists_homeomorphPreserves_of_gleam hW hW' hs hs' e hT hWT hT' hWT' hg

end FurtherTheorems.TuraevShadow
