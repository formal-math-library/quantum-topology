/-
Equivalent bordered manifolds have the same diagrams.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.InteriorSmoothing
import Canon.Lemmas.BorderedFloer.Transport.Represents
import Canon.Lemmas.Manifold.HalfSpaceLocalInverse
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.Orientation.BoundaryFixed
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.HomeomorphDifferential
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Lemmas.Manifold.Orientation.UniformSign

/-!
# Diagrams of equivalent bordered manifolds

An equivalence of bordered manifolds is made a local diffeomorphism at the interior points without
changing it on the boundary.  It still preserves orientation: the interior is connected, and a
homeomorphism fixing the boundary does not reverse orientation.  So equivalent bordered manifolds
are represented by the same diagrams.

## Main results

* `BorderedFloer.isPreconnected_interior`: the interior is connected.
* `BorderedFloer.IsBorderedEquivalent.exists_smooth`: the smoothed equivalence.
* `BorderedFloer.AnalyticBorderedDiagram.Represents.of_isBorderedEquivalent`: the transport.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace BorderedFloer

/-- The interior of a connected manifold with boundary is connected. -/
theorem isPreconnected_interior {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [PreconnectedSpace M] :
    IsPreconnected ((𝓡∂ n).interior M) := by
  intro u v hu hv huv ⟨a, ha, hau⟩ ⟨b, hb, hbv⟩
  by_contra hne
  have hdis : ∀ z ∈ (𝓡∂ n).interior M, z ∈ u → z ∉ v := fun z hz h1 h2 => hne ⟨z, hz, h1, h2⟩
  have hcl : closure ((𝓡∂ n).interior M ∩ u) ∪ closure ((𝓡∂ n).interior M ∩ v) = univ := by
    rw [← closure_union, ← inter_union_distrib_left, inter_eq_left.2 huv]
    exact (ModelWithCorners.dense_interior (I := 𝓡∂ n)).closure_eq
  obtain ⟨x, -, hxu, hxv⟩ := isPreconnected_closed_iff.1 isPreconnected_univ _ _ isClosed_closure
    isClosed_closure hcl.symm.subset ⟨a, mem_univ _, subset_closure ⟨ha, hau⟩⟩
    ⟨b, mem_univ _, subset_closure ⟨hb, hbv⟩⟩
  obtain ⟨B, hBo, hxB, -, hB⟩ :=
    Manifold.HalfSpace.exists_isOpen_isPreconnected_inter_interior (n := n) x univ_mem
  obtain ⟨a', ha'B, ha'i, ha'u⟩ := mem_closure_iff.1 hxu B hBo hxB
  obtain ⟨b', hb'B, hb'i, hb'v⟩ := mem_closure_iff.1 hxv B hBo hxB
  obtain ⟨z, hz, hzu, hzv⟩ := hB u v hu hv (inter_subset_right.trans huv)
    ⟨a', ⟨ha'B, ha'i⟩, ha'u⟩ ⟨b', ⟨hb'B, hb'i⟩, hb'v⟩
  exact hdis z hz.2 hzu hzv

variable {k : ℕ} {Z : PointedMatchedCircle k} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
  {Y' : Type*} [TopologicalSpace Y'] [T2Space Y'] [ChartedSpace (EuclideanHalfSpace 3) Y']
  [IsManifold (𝓡∂ 3) ∞ Y'] {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y}
  {o' : Manifold.Orientation (𝓡∂ 3) Y'} {φ' : Z.Surface → Y'}

/-- **An equivalence is chosen smooth on the interior.** -/
theorem IsBorderedEquivalent.exists_smooth (e : IsBorderedEquivalent o φ o' φ')
    (hY : IsBorderedManifold Z o φ) (hY' : IsBorderedManifold Z o' φ') :
    ∃ G : Y ≃ₜ Y', (∀ y, (𝓡∂ 3).IsInteriorPoint y → (𝓡∂ 3).IsInteriorPoint (G y)) ∧
      (∀ y, (𝓡∂ 3).IsInteriorPoint y → IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ G y) ∧
      (∀ y, (𝓡∂ 3).IsInteriorPoint y → o.PreservesAt o' G y) ∧ ∀ x, G (φ x) = φ' x := by
  obtain ⟨h, hp, hh⟩ := e
  have := hY.compactSpace
  have := hY.connectedSpace
  have hint : ∀ y, (𝓡∂ 3).IsInteriorPoint y ↔ (𝓡∂ 3).IsInteriorPoint (h y) := fun y => by
    have himg : h '' (𝓡∂ 3).boundary Y = (𝓡∂ 3).boundary Y' := by
      rw [← hY.isEmbedding_boundary.2, ← hY'.isEmbedding_boundary.2, ← range_comp]
      exact congrArg range (funext hh)
    simp only [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    refine not_congr ?_
    change y ∈ (𝓡∂ 3).boundary Y ↔ h y ∈ (𝓡∂ 3).boundary Y'
    rw [← himg, h.injective.mem_set_image]
  obtain ⟨G, hG, hGi, hloc⟩ := exists_homeomorph_regular_interior (I := 𝓡∂ 3)
    finrank_euclideanSpace_fin h hint isClosed_empty (fun _ h => absurd h (notMem_empty _))
    fun _ h => absurd h (notMem_empty _)
  have hbd : ∀ y, (𝓡∂ 3).IsBoundaryPoint y → G y = h y := fun y hy =>
    hG y (.inr (((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint y).1 hy))
  refine ⟨G, fun y hy => (hGi y).1 hy, hloc, ?_, fun x => ?_⟩
  · rcases Manifold.Orientation.forall_preservesAt_or_forall_neg o o' (f := G) (n := ∞)
      (by simp) (isPreconnected_interior (n := 3)) hloc with hpos | hneg
    · exact hpos
    refine absurd ?_ (Manifold.Orientation.not_homeomorphPreserves_neg_of_fix_boundary
      (show 2 ≤ 3 by norm_num) o (G.trans h.symm)
      (fun y hy => (congrArg h.symm (hbd y hy)).trans (h.symm_apply_apply y))
      ⟨φ (PointedMatchedCircle.Surface.polar Z 0 0), hY.isEmbedding_boundary.2 ▸ mem_range_self _⟩)
    have hGo : o.HomeomorphPreserves (-o') G :=
      Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
        (fun y hy => (hloc y hy).mdifferentiableAt (by simp)) hneg
    have hs : (-o').HomeomorphPreserves (-o) h.symm := fun y hy => by
      obtain ⟨A, U, F, hA, hrest⟩ :=
        hp.symm_of_isInteriorPoint (fun y hy => (hint _).2 (by rwa [h.apply_symm_apply])) y hy
      exact ⟨A, U, F, (Manifold.Orientation.reindex_map_neg A.finrank_eq A (o'.toFun y)).trans
        (congrArg Neg.neg hA), hrest⟩
    exact hGo.trans_of_isInteriorPoint hs fun y hy => (hGi y).1 hy
  · have hx : φ x ∈ (𝓡∂ 3).boundary Y := hY.isEmbedding_boundary.2 ▸ mem_range_self x
    rw [hbd (φ x) hx, hh x]

/-- **Equivalent bordered manifolds have the same diagrams.** -/
theorem AnalyticBorderedDiagram.Represents.of_isBorderedEquivalent
    {H : AnalyticBorderedDiagram Z} (hH : H.Represents o φ) (e : IsBorderedEquivalent o φ o' φ')
    (hY' : IsBorderedManifold Z o' φ') : H.Represents o' φ' := by
  obtain ⟨G, hint, hloc, hor, hφ⟩ := e.exists_smooth hH.1 hY'
  exact hH.comp_homeomorph G hint hloc hor hφ hY'

end BorderedFloer
