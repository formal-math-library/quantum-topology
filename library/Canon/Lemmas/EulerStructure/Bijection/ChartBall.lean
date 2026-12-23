/-
Open balls of the charts of a manifold.
-/
import Canon.Lemmas.EulerStructure.Correspondence.Index
import Mathlib.Analysis.Convex.Contractible

/-!
# Chart balls

The open balls of the preferred charts whose closed balls lie in the interior of the chart form a
basis of the topology of the interior of a manifold with boundary.  They are contractible.

## Main definitions

* `VectorFieldTrace.IsChartBall`: the balls.

## Main results

* `VectorFieldTrace.exists_isChartBall`: small balls around an interior point.
-/

open Set Metric
open scoped Manifold Topology

noncomputable section

namespace VectorFieldTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {V W : Set M}

variable (I) in
/-- The set `V` is the preimage of an open ball under a preferred chart, and the closed ball lies in
the interior of the target of this chart. -/
def IsChartBall (V : Set M) : Prop :=
  ∃ (c : M) (y : E) (r : ℝ), 0 < r ∧ closedBall y r ⊆ interior (extChartAt I c).target ∧
    V = (extChartAt I c).source ∩ extChartAt I c ⁻¹' ball y r

/-- A chart ball is open. -/
theorem IsChartBall.isOpen (hV : IsChartBall I V) : IsOpen V := by
  obtain ⟨c, y, r, -, -, rfl⟩ := hV
  exact isOpen_extChartAt_preimage' c isOpen_ball

/-- A chart ball is contractible. -/
theorem IsChartBall.contractibleSpace (hV : IsChartBall I V) : ContractibleSpace V := by
  obtain ⟨c, y, r, hr, hy, rfl⟩ := hV
  set e := extChartAt I c
  have ht : ball y r ⊆ e.target := ball_subset_closedBall.trans (hy.trans interior_subset)
  have : ContractibleSpace (ball y r) := (convex_ball y r).contractibleSpace ⟨y, mem_ball_self hr⟩
  let h : ↥(e.source ∩ e ⁻¹' ball y r) ≃ₜ ball y r :=
    { toFun := fun z => ⟨e z, z.2.2⟩
      invFun := fun z => ⟨e.symm z, e.map_target (ht z.2), by
        rw [mem_preimage, e.right_inv (ht z.2)]
        exact z.2⟩
      left_inv := fun z => Subtype.ext (e.left_inv z.2.1)
      right_inv := fun z => Subtype.ext (e.right_inv (ht z.2))
      continuous_toFun :=
        ((continuousOn_extChartAt c).mono inter_subset_left).domRestrict.subtype_mk _
      continuous_invFun :=
        ((continuousOn_extChartAt_symm c).mono ht).domRestrict.subtype_mk _ }
  exact h.contractibleSpace

variable [IsManifold I 1 M]

/-- A chart ball lies in the interior of the manifold. -/
theorem IsChartBall.subset_interior (hV : IsChartBall I V) : V ⊆ I.interior M := by
  obtain ⟨c, y, r, -, hy, rfl⟩ := hV
  exact fun x hx => (isInteriorPoint_iff_extChartAt I hx.1).2 (hy (ball_subset_closedBall hx.2))

/-- Every neighbourhood of an interior point contains a chart ball around it. -/
theorem exists_isChartBall {x : M} (hx : x ∈ I.interior M) (hW : W ∈ 𝓝 x) :
    ∃ V : Set M, IsChartBall I V ∧ x ∈ V ∧ V ⊆ W := by
  set e := extChartAt I x
  have h1 : interior e.target ∩ e.symm ⁻¹' W ∈ 𝓝 (e x) := Filter.inter_mem
    (isOpen_interior.mem_nhds ((isInteriorPoint_iff_extChartAt I (mem_extChartAt_source x)).1 hx))
    (extChartAt_preimage_mem_nhds hW)
  obtain ⟨r, hr, hrW⟩ := nhds_basis_closedBall.mem_iff.1 h1
  refine ⟨_, ⟨x, e x, r, hr, hrW.trans inter_subset_left, rfl⟩,
    ⟨mem_extChartAt_source x, mem_ball_self hr⟩, fun z hz => ?_⟩
  have h2 := (hrW (ball_subset_closedBall hz.2)).2
  rwa [mem_preimage, e.left_inv hz.1] at h2

end VectorFieldTrace
