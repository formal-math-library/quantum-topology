/-
Every point is free joined to points near a basepoint.
-/
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.INV.CrossingSlide
import Canon.Lemmas.Manifold.MovePoints

/-!
# Free stabilisation at any point

A point off the circles and basepoints of an admissible diagram can be carried inside the
component of the complement of the upper circles that contains it, crossing lower circles, to any
neighbourhood of the basepoint of that component.

## Main results

* `FloerAnalysis.INV.dense_compl_marks`: the points off the marks are dense.
* `FloerAnalysis.INV.exists_freeJoined_near_basepoint`: the carrying.
-/

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.INV

variable {X : PointedDiagram}

/-- A point of a surface is no isolated point. -/
theorem neBot_punctured {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] (p : S) :
    NeBot (𝓝[≠] p) := by
  refine neBot_iff.2 fun hbot => ?_
  have ho := (chartAt ℂ p).isOpen_image_of_subset_source
    (isOpen_singleton_iff_punctured_nhds p |>.2 hbot)
    (singleton_subset_iff.2 (mem_chart_source ℂ p))
  rw [image_singleton] at ho
  exact not_isOpen_singleton _ ho

/-- The marks of a diagram are closed. -/
theorem isClosed_marks (X : PointedDiagram) : IsClosed (marks X) :=
  ((isClosed_iUnion_of_finite fun i => (X.isClosed_circles i).1).union
    (isClosed_iUnion_of_finite fun i => (X.isClosed_circles i).2)).union
    (finite_range X.w).isClosed

/-- The points off the marks are dense. -/
theorem dense_compl_marks (X : PointedDiagram) : Dense (marks X)ᶜ := by
  have : ∀ p : X.Surface, NeBot (𝓝[≠] p) := fun p => neBot_punctured p
  rw [marks, compl_union, compl_union, ← sdiff_eq]
  exact Dense.sdiff_finite (.inter_of_isOpen_left (dense_compl_iUnion_range X.isCurveFamily_lower)
    (dense_compl_iUnion_range X.isCurveFamily_upper)
    (isClosed_iUnion_of_finite fun i => (X.isClosed_circles i).1).isOpen_compl) (finite_range X.w)

/-- **A point is free joined to points near a basepoint.** -/
theorem exists_freeJoined_near_basepoint (hX : X.IsAdmissible) {p : X.Surface}
    (hp : p ∉ marks X) :
    ∃ m, ∀ N ∈ 𝓝 (X.w m), ∃ q ∈ N, q ∉ marks X ∧ FreeJoined X p X q := by
  have : LocallyConnectedSpace X.Surface := ChartedSpace.locallyConnectedSpace ℂ X.Surface
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X.Surface :=
    HeegaardFloer.SmoothEmbedding.isManifold_real X.Surface
  set B : Set X.Surface := ⋃ l, range (X.upper l)
  have hB : IsClosed B := isClosed_iUnion_of_finite fun l => (X.isClosed_circles l).2
  have hpB : p ∉ B := fun h => hp (Or.inl (Or.inr h))
  obtain ⟨m, hm, -⟩ := X.upper_component p hpB
  refine ⟨m, fun N hN => ?_⟩
  set C : Set X.Surface := connectedComponentIn Bᶜ p
  have hCo : IsOpen C := hB.isOpen_compl.connectedComponentIn
  set C' : Set X.Surface := C \ range X.w
  have hC' : IsPreconnected C' := Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
    (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) hCo
    isPreconnected_connectedComponentIn (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (finite_range X.w)
  -- the points all of whose neighbours off the marks are joined to `p`, and those with none
  set A : Set X.Surface := {x | ∀ᶠ q in 𝓝 x, q ∉ marks X → FreeJoined X p X q}
  set A' : Set X.Surface := {x | ∀ᶠ q in 𝓝 x, q ∉ marks X → ¬ FreeJoined X p X q}
  have hcover : C' ⊆ A ∪ A' := by
    rintro x ⟨hxC, hxw⟩
    obtain ⟨U, hU, hpair⟩ : ∃ U ∈ 𝓝 x,
        ∀ a ∈ U, ∀ b ∈ U, a ∉ marks X → b ∉ marks X → FreeJoined X a X b := by
      by_cases hxl : x ∈ ⋃ i, range (X.lower i)
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hxl
        exact exists_nhds_freeJoined hX hj (connectedComponentIn_subset _ _ hxC)
      · have hx : x ∉ marks X := fun h =>
          h.elim (fun h => h.elim hxl (connectedComponentIn_subset _ _ hxC)) hxw
        refine ⟨connectedComponentIn (marks X)ᶜ x,
          (isClosed_marks X).isOpen_compl.connectedComponentIn.mem_nhds
            (mem_connectedComponentIn hx), fun a ha b hb _ _ => ?_⟩
        exact FreeJoined.of_isPreconnected hX (isClosed_marks X).isOpen_compl.connectedComponentIn
          isPreconnected_connectedComponentIn
          (disjoint_left.2 fun y hy => connectedComponentIn_subset _ _ hy) ha hb
    by_cases h : ∃ a ∈ U, a ∉ marks X ∧ FreeJoined X p X a
    · obtain ⟨a, haU, ha, hpa⟩ := h
      exact Or.inl (mem_of_superset hU fun q hq hqm => hpa.trans ha (hpair a haU q hq ha hqm))
    · exact Or.inr (mem_of_superset hU fun q hq hqm hpq => h ⟨q, hq, hqm, hpq⟩)
  have hdis : Disjoint A A' := disjoint_left.2 fun x hA hA' => by
    obtain ⟨q, hq, hqm⟩ := mem_closure_iff_nhds.1 (dense_compl_marks X x) _ (inter_mem hA hA')
    exact hq.2 hqm (hq.1 hqm)
  have hpA : p ∈ A := by
    have ho := (isClosed_marks X).isOpen_compl.connectedComponentIn (x := p)
    refine mem_of_superset (ho.mem_nhds (mem_connectedComponentIn hp)) fun q hq _ => ?_
    exact FreeJoined.of_isPreconnected hX ho isPreconnected_connectedComponentIn
      (disjoint_left.2 fun y hy => connectedComponentIn_subset _ _ hy)
      (mem_connectedComponentIn hp) hq
  have hsub : C' ⊆ A := hC'.subset_left_of_subset_union isOpen_setOfPred_eventually_nhds
    isOpen_setOfPred_eventually_nhds hdis hcover
    ⟨p, ⟨mem_connectedComponentIn hpB, fun h => hp (Or.inr h)⟩, hpA⟩
  have hNC : interior N ∩ C ∈ 𝓝 (X.w m) :=
    inter_mem (interior_mem_nhds.2 hN) (hCo.mem_nhds hm)
  obtain ⟨x, hx, hxm⟩ := mem_closure_iff_nhds.1 (dense_compl_marks X (X.w m)) _ hNC
  have hxA : x ∈ A := hsub ⟨hx.2, fun h => hxm (Or.inr h)⟩
  exact ⟨x, interior_subset hx.1, hxm, hxA.self_of_nhds hxm⟩

end FloerAnalysis.INV

end
