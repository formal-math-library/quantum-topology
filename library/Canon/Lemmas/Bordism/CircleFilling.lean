import Canon.Bordism.CornerMorphism
import Canon.Lemmas.Bordism.CornerCharts
import Canon.Lemmas.Manifold.CircleQuadrantAtlas

/-!
# The circle as a morphism from the empty manifold to the empty manifold

The circle, charted on the half line away from its end, fills every empty boundary.  Two empty
manifolds glued do not give it: a composite is covered by its two parts.

## Main definitions and results

* `Bordism.circleFilling`
* `Bordism.not_isGlued_circleFilling`
-/

noncomputable section

open Set Filter Topology Manifold TorusMeridianLongitude

namespace Bordism

/-- The circle has no boundary. -/
theorem boundary_circle : (modelWithCornersEuclideanQuadrant 1).boundary S = ∅ := by
  refine eq_empty_of_forall_notMem fun θ hθ => ?_
  obtain ⟨i, hi⟩ := (Corners.isBoundaryPoint_iff_exists_eq_zero θ).1 hθ
  have h : (1 / 2 : ℝ) = 0 :=
    (congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 1) => (v : Fin 1 → ℝ))
      (extChartAt_S_self θ)) i).symm.trans hi
  norm_num at h

/-- The circle with a constant orientation fills every empty boundary. -/
def circleFilling (B : GluedSpace) [IsEmpty B.carrier] : CornerFilling 1 B where
  carrier := S
  orientation :=
    { toFun := fun _ => _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 1))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm) std1
      locally_const := fun p => by
        filter_upwards [(chartAt (EuclideanQuadrant 1) p).open_source.mem_nhds
          (mem_chart_source _ p)] with y hy
        refine ⟨LinearEquiv.refl ℝ _, fun v => ?_, ?_⟩
        · rw [tangentCoordChange_S p y hy]
          rfl
        · change _root_.Orientation.map _ (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1))) _ = _
          rw [Orientation.map_refl]
          rfl }
  boundaryMap := isEmptyElim
  isEmbedding_boundaryMap := Topology.IsEmbedding.of_subsingleton _
  range_boundaryMap := (range_eq_empty _).trans boundary_circle.symm
  contMDiff_boundaryMap i x := isEmptyElim (B.incl i x)
  injective_mfderiv_boundaryMap i x := isEmptyElim (B.incl i x)
  inducesAt_boundaryMap i x := isEmptyElim (B.incl i x)
  isInwardAt_boundaryMap_iff i x := isEmptyElim (B.incl i x)

/-- The circle is not glued from two empty manifolds: it would have to be covered by them. -/
theorem not_isGlued_circleFilling {B : GluedSpace} {S₀ M T₀ : CornerFilling 0 B}
    (f : CornerFilling 1 (GluedSpace.double S₀ M)) (g : CornerFilling 1 (GluedSpace.double M T₀))
    (hf : IsEmpty f.carrier) (hg : IsEmpty g.carrier) (h : CornerFilling 1 (GluedSpace.double S₀ T₀))
    (hh : Nonempty h.carrier) : ¬ CornerFilling.IsGlued f g h := by
  rintro ⟨a, b, -, -, -, -, -, -, hcov, -⟩
  obtain ⟨p⟩ := hh
  rcases (hcov ▸ mem_univ p : p ∈ range a ∪ range b) with ⟨x, -⟩ | ⟨x, -⟩
  · exact hf.false x
  · exact hg.false x

/-- The circle is not empty. -/
theorem nonempty_circleFilling (B : GluedSpace) [IsEmpty B.carrier] :
    Nonempty (circleFilling B).carrier :=
  ⟨base⟩

end Bordism
