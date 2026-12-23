/-
The hypotheses on a region with a collared rim.
-/
import Canon.Bridge.Proofs.AnnulusLemma.Parts
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Regions with a collared rim

A part `R` of a space `B` has a collared rim in an open part `Rp` when there are open bands
`c i : Circle × ℝ → B` in `Rp` that meet `R` in their non-positive heights and cover `Rp` outside
the interior of `R`. Then `R` is locally on one side of what lies outside it, and if the bands have
cores of infinite order, every point of `Rp` outside `R` has a loop of infinite order there.

## Main results

* `AnnulusLemma.exists_nhds_joinedIn_of_collars`
* `AnnulusLemma.hasInfiniteLoops_of_collars`
* `AnnulusLemma.nonempty_component_inter_of_collars`
-/

open Set Topology Filter Function
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace AnnulusLemma

variable {X : Type*} [TopologicalSpace X] {B R Rp D : Set X} {κ : Type*} {c : κ → Circle × ℝ → X}

/-- Near a point of a region with collared rim, what lies outside it is connected. -/
theorem exists_nhds_joinedIn_of_collars (hc : ∀ i, IsEmbedding (c i))
    (hco : ∀ i, IsOpen (Subtype.val ⁻¹' range (c i) : Set B))
    (hcR : ∀ i z, c i z ∈ R ↔ z.2 ≤ 0) (hDB : D ⊆ B) (hDR : Disjoint D R)
    (hcD : ∀ i z, 0 < z.2 → c i z ∈ D)
    (hcov : ∀ x ∈ R, (∃ i, x ∈ range (c i)) ∨ ∃ V, IsOpen V ∧ x ∈ V ∧ V ∩ B ⊆ R)
    (hRB : R ⊆ B) : ∀ x ∈ R, ∀ O : Set X, IsOpen O → x ∈ O → ∃ N : Set X, IsOpen N ∧ x ∈ N ∧
      N ⊆ O ∧ ∀ y ∈ N ∩ D, ∀ z ∈ N ∩ D, JoinedIn (O ∩ D) y z := by
  intro x hx O hO hxO
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  rcases hcov x hx with ⟨i, ⟨θ, s⟩, rfl⟩ | ⟨V, hV, hxV, hVR⟩
  · obtain ⟨A, hA, C, hC, hAC⟩ := mem_nhds_prod_iff.1
      ((hO.preimage (hc i).continuous).mem_nhds (x := (θ, s)) hxO)
    obtain ⟨r, hr, hrC⟩ := Metric.mem_nhds_iff.1 hC
    obtain ⟨A', ⟨hA', hA'c⟩, hA'A⟩ := (path_connected_basis θ).mem_iff.1 hA
    obtain ⟨U, hU, hUr⟩ := isOpen_induced_iff.1 (hco i)
    obtain ⟨V, hV, hVp⟩ := (hc i).isInducing.isOpen_iff.1
      ((isOpen_interior (s := A')).prod (Metric.isOpen_ball (x := s) (ε := r)))
    have hxU : c i (θ, s) ∈ U := (Set.ext_iff.1 hUr ⟨_, hRB hx⟩).2 (mem_range_self _)
    have hxV : c i (θ, s) ∈ V :=
      hVp.superset ⟨mem_interior_iff_mem_nhds.2 hA', Metric.mem_ball_self hr⟩
    refine ⟨O ∩ U ∩ V, (hO.inter hU).inter hV, ⟨⟨hxO, hxU⟩, hxV⟩,
      fun y hy => hy.1.1, ?_⟩
    have hpt : ∀ y ∈ O ∩ U ∩ V ∩ D, ∃ w : Circle × ℝ, w ∈ A' ×ˢ (Ioi 0 ∩ Metric.ball s r) ∧
        c i w = y := by
      rintro y ⟨⟨⟨-, hyU⟩, hyV⟩, hyD⟩
      obtain ⟨w, rfl⟩ := (Set.ext_iff.1 hUr ⟨y, hDB hyD⟩).1 hyU
      have hwV := hVp.subset hyV
      refine ⟨w, ⟨interior_subset hwV.1, ?_, hwV.2⟩, rfl⟩
      exact not_le.1 fun h => hDR.le_bot ⟨hyD, (hcR i w).2 h⟩
    intro y hy z hz
    obtain ⟨v, hv, rfl⟩ := hpt y hy
    obtain ⟨w, hw, rfl⟩ := hpt z hz
    have hconv : Convex ℝ (Ioi (0 : ℝ) ∩ Metric.ball s r) :=
      (convex_Ioi _).inter (convex_ball _ _)
    obtain ⟨α, hα⟩ := hA'c.joinedIn _ hv.1 _ hw.1
    obtain ⟨β, hβ⟩ := (hconv.isPathConnected ⟨v.2, hv.2⟩).joinedIn _ hv.2 _ hw.2
    exact ⟨(α.prod β).map (hc i).continuous,
      fun u => ⟨hAC ⟨hA'A (hα u), hrC (hβ u).2⟩, hcD i _ (hβ u).1⟩⟩
  · exact ⟨V ∩ O, hV.inter hO, ⟨hxV, hxO⟩, inter_subset_right,
      fun y hy => (hDR.le_bot ⟨hy.2, hVR ⟨hy.1.1, hDB hy.2⟩⟩).elim⟩

/-- Outside a region with collared rim there are loops of infinite order round the collars. -/
theorem hasInfiniteLoops_of_collars (hc : ∀ i, IsEmbedding (c i))
    (hcinj : ∀ i, Injective (FundamentalGroup.map (⟨c i, (hc i).continuous⟩ : C(Circle × ℝ, X))
      (1, 0)))
    (hcR : ∀ i z, c i z ∈ R ↔ z.2 ≤ 0) (hcRp : ∀ i, range (c i) ⊆ Rp) (hDR : Disjoint D R)
    (hcD : ∀ i z, 0 < z.2 → c i z ∈ D)
    (hRpc : ∀ y ∈ Rp, y ∈ R ∨ ∃ i, y ∈ range (c i)) : HasInfiniteLoops (Rp ∩ D) := by
  rintro y ⟨hy, hyD⟩
  obtain ⟨i, ⟨θ, s⟩, rfl⟩ := (hRpc y hy).resolve_left fun h => hDR.le_bot ⟨hyD, h⟩
  have hs : 0 < s := not_le.1 fun h => hDR.le_bot ⟨hyD, (hcR i (θ, s)).2 h⟩
  obtain ⟨γ, hγ⟩ := (exists_circle_loop θ s).2
  refine ⟨(γ.prod (Path.refl s)).map (hc i).continuous,
    fun u => ⟨hcRp i (mem_range_self _), hcD i _ hs⟩, fun hfin => hγ ?_⟩
  exact (FundamentalGroup.map_injective_of_path _ (PathConnectedSpace.somePath _ (θ, s))
    (hcinj i)).isOfFinOrder_iff.1 hfin

/-- A component with a collar meets what lies outside the region. -/
theorem nonempty_component_inter_of_collars (hc : ∀ i, Continuous (c i))
    (hcRp : ∀ i, range (c i) ⊆ Rp) (hcD : ∀ i z, 0 < z.2 → c i z ∈ D) {y : X} {i : κ}
    (hy : (connectedComponentIn Rp y ∩ range (c i)).Nonempty) :
    (connectedComponentIn Rp y ∩ D).Nonempty := by
  obtain ⟨w, hw, hwi⟩ := hy
  refine ⟨c i (1, 1), ?_, hcD i _ one_pos⟩
  rw [connectedComponentIn_eq hw]
  exact (isPreconnected_range (hc i)).subset_connectedComponentIn hwi (hcRp i) (mem_range_self _)

end AnnulusLemma

end
