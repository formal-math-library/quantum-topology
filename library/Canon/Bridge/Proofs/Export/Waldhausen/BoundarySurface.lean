/-
Closed surfaces and boundary surfaces of 3-manifolds in the two parts of the library.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.CollarOrientation
import Canon.Bridge.Proofs.Export.Waldhausen.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.BoundaryCurve
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.BoundarySurface

/-!
# Closed surfaces and boundary surfaces of 3-manifolds

A closed surface other than the sphere is not simply connected, and a component of the boundary of an orientable 3-manifold, compact or not, is
shown to be an orientable surface without boundary.

## Main results

* `Export.nontrivial_fundamentalGroup_of_closedSurface`: a closed surface other than the sphere is
  not simply connected.
* `Export.isOrientableSurface_boundaryComponent`: the components of the boundary.
-/

open Set Topology Metric

noncomputable section

namespace Export

/-- A closed connected surface that is no sphere has a nontrivial fundamental group. -/
theorem nontrivial_fundamentalGroup_of_closedSurface {X : Type} [TopologicalSpace X]
    [ConnectedSpace X] (hX : TopManifold.IsClosedManifold 2 X)
    (hns : IsEmpty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (x : X) :
    Nontrivial (FundamentalGroup X x) :=
  Canon.nontrivial_fundamentalGroup_of_isEmpty_homeomorph_sphere hX.toOther hns x

open Canon Canon.OpenCollarExtension in
/-- A component of the boundary of an orientable 3-manifold is an orientable surface without
boundary, with no compactness asked. -/
theorem isOrientableSurface_boundaryComponent {M : Type} [TopologicalSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) (hor : Nonempty (TopManifold.Orientation 3 M))
    (x : TopManifold.boundary 3 M) :
    TopManifold.IsTopologicalManifold 2 (connectedComponent x) ∧
      TopManifold.boundary 2 (connectedComponent x) = ∅ ∧
      Nonempty (TopManifold.Orientation 2 (connectedComponent x)) := by
  have hMo := hor.elim (isOrientableManifold_of_orientation (by norm_num) hM)
  have hX := isOrientableManifold_openCollarExtension (by norm_num) hMo
  have hb := hM.boundary_eq_other
  let ε : ↥(TopManifold.boundary 3 M) ≃ₜ ↥(manifoldBoundary 3 M) := Homeomorph.setCongr hb
  have := hMo.1.t2Space
  have := hMo.1.secondCountable
  -- the boundary has plane charts
  have hch : ∀ y : ↥(TopManifold.boundary 3 M),
      ∃ e : OpenPartialHomeomorph ↥(TopManifold.boundary 3 M) (EuclideanSpace ℝ (Fin 2)),
        y ∈ e.source := fun y => by
    obtain ⟨e, he⟩ := Canon.DehnLemma.hasPlaneCharts_manifoldBoundary hMo.1 (ε y)
    exact ⟨(ε.transOpenPartialHomeomorph e).transHomeomorph
      Complex.orthonormalBasisOneI.repr.toHomeomorph, he⟩
  choose c hc using hch
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ↥(TopManifold.boundary 3 M) :=
    { atlas := range c, chartAt := c, mem_chart_source := hc, chart_mem_atlas := mem_range_self }
  have : LocallyPathConnectedSpace ↥(TopManifold.boundary 3 M) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have hKo : IsOpen (connectedComponent x) := isOpen_connectedComponent
  have hKint : manifoldInterior 2 (connectedComponent x) = univ := eq_univ_of_forall fun y => by
    have : Nonempty (connectedComponent x) := ⟨y⟩
    exact ⟨(hKo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans (c y.1),
      by simpa using hc y.1⟩
  have hK := isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hKint
  have hK' := TopManifold.IsTopologicalManifold.ofOther hK
  refine ⟨hK', ?_, nonempty_orientation_of_isOrientableManifold
    (isOrientableManifold_two_of_prod_real hK ?_)⟩
  · rw [hK'.boundary_eq_other, manifoldBoundary, hKint, compl_univ]
  -- the open part of the collar over the component
  let j : ↥(TopManifold.boundary 3 M) × ↥(Ioi (0 : ℝ)) → OpenCollarExtension 3 M :=
    fun p => ⟨((p.1 : M), (p.2 : ℝ)), .inr ⟨(ε p.1).2, (show (0 : ℝ) < p.2 from p.2.2).le⟩⟩
  have hje : IsEmbedding j := .of_comp (by fun_prop) continuous_subtype_val
    (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal)
  have hj : IsOpenEmbedding j := by
    refine ⟨hje, ?_⟩
    rw [show range j = {z | (0 : ℝ) < z.1.2} from ext fun z => ⟨?_, fun hz => ?_⟩]
    · exact isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
    · rintro ⟨p, rfl⟩
      exact p.2.2
    · exact ⟨(ε.symm ⟨z.1.1, (z.2.resolve_left (ne_of_gt (mem_ofPred.1 hz))).1⟩, ⟨z.1.2, hz⟩),
        rfl⟩
  let r : ℝ ≃ₜ ↥(Ioi (0 : ℝ)) := Real.expOrderIso.toHomeomorph
  have : Nonempty (connectedComponent x) := ⟨⟨x, mem_connectedComponent⟩⟩
  exact hX.of_isOpenEmbedding
    (hj.comp (hKo.isOpenEmbedding_subtypeVal.prodMap r.isOpenEmbedding))

end Export

end
