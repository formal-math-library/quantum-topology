/-
The balls of a disc system as subsets of the manifold.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression.Balls
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.FaceTree
import Canon.Knot.StateSurfaceGuts.Proofs.Interface
import Canon.Lemmas.TopManifold.LocalConnectivity

/-!
# The balls of a disc system

In a 3-manifold the balls of a disc system are open in the cut, and the sphere of each consists
of its points on the boundary of the manifold and of the sides in it.

## Main results

* `SkeinStructure.Guts.DiscSystem.connectedComponentIn_cut_mem_nhdsWithin`.
* `SkeinStructure.Guts.DiscSystem.isBallPair_component`.
-/

open Set Metric Topology Filter TopManifold BallCut

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- The part of a slab between two heights is compact. -/
theorem isCompact_image_slab (i : Fin m) {s : Set ℝ} (hs : IsCompact s) :
    IsCompact (D.slab i '' (univ ×ˢ s)) :=
  (isCompact_univ.prod hs).image (D.isOpenEmbedding_slab i).continuous

/-- Off the closed slabs the cut is a neighbourhood. -/
theorem cut_mem_nhds [T2Space X] {x : X}
    (hx : ∀ i, x ∉ D.slab i '' (univ ×ˢ Icc (-1) 1)) : D.cut ∈ 𝓝 x := by
  have h : IsOpen (⋃ i, D.slab i '' (univ ×ˢ Icc (-1 : ℝ) 1))ᶜ :=
    (isClosed_iUnion_of_finite fun i =>
      (isCompact_image_slab i isCompact_Icc).isClosed).isOpen_compl
  refine mem_of_superset (h.mem_nhds (by simpa using hx)) fun y hy i => ?_
  rintro ⟨p, hp, rfl⟩
  exact hy (mem_iUnion.2 ⟨i, p, ⟨mem_univ _, Ioo_subset_Icc_self hp⟩, rfl⟩)

/-- A point of a closed slab in the cut is on a side. -/
theorem exists_side_eq_of_mem {x : X} (hx : x ∈ D.cut) {i : Fin m}
    (h : x ∈ D.slab i '' (univ ×ˢ Icc (-1) 1)) : ∃ c z, D.side i c z = x := by
  obtain ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := h
  have := (slab_mem_cut_iff i (z, t)).1 hx
  simp only [mem_Ioo, not_and_or, not_lt] at this
  rcases this with h | h
  · exact ⟨false, z, by simp [side, height, le_antisymm h ht.1]⟩
  · exact ⟨true, z, by simp [side, height, le_antisymm h ht.2]⟩

/-- The side of a disc is preconnected. -/
theorem isPreconnected_range_side (i : Fin m) (b : Bool) : IsPreconnected (range (D.side i b)) :=
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall 0 1).isPreconnected
  isPreconnected_range (continuous_side i b)

/-- The sides lie in the cut. -/
theorem range_side_subset_cut (i : Fin m) (b : Bool) : range (D.side i b) ⊆ D.cut := by
  rintro _ ⟨z, rfl⟩
  exact (slab_mem_cut_iff i _).2 (by cases b <;> simp [height])

/-- One side of a disc lies in one ball. -/
theorem connectedComponentIn_side_eq (i : Fin m) (b : Bool) (z z' : closedBall (0 : ℂ) 1) :
    connectedComponentIn D.cut (D.side i b z) = connectedComponentIn D.cut (D.side i b z') :=
  connectedComponentIn_eq ((isPreconnected_range_side i b).subset_connectedComponentIn
    (mem_range_self z) (range_side_subset_cut i b) (mem_range_self z'))

/-- The slab beyond a side lies in the ball of the side. -/
theorem slab_mem_component (i : Fin m) (b : Bool) (z : closedBall (0 : ℂ) 1) {t : ℝ}
    (ht : 1 ≤ height b * t) :
    D.slab i (z, t) ∈ connectedComponentIn D.cut (D.side i b z) := by
  have hS : IsPreconnected {s : ℝ | 1 ≤ height b * s} := by
    refine (Convex.isPreconnected ?_)
    exact convex_halfSpace_ge ⟨fun x y => by ring, fun c x => by simp; ring⟩ 1
  refine (hS.image (fun s => D.slab i (z, s))
    ((D.isOpenEmbedding_slab i).continuous.comp (continuous_const.prodMk continuous_id)
      ).continuousOn).subset_connectedComponentIn ?_ ?_ (mem_image_of_mem _ ht)
  · exact ⟨height b, by cases b <;> simp [height], rfl⟩
  · rintro _ ⟨s, hs, rfl⟩
    refine (slab_mem_cut_iff i _).2 fun h => ?_
    have hs' : 1 ≤ height b * s := hs
    cases b <;> simp [height] at hs' <;> linarith [h.1, h.2]

variable [T2Space X]

/-- A ball is a neighbourhood in the cut of each of its points. -/
theorem connectedComponentIn_cut_mem_nhdsWithin (hM : IsTopologicalManifold 3 X) {x : X}
    (hx : x ∈ D.cut) : connectedComponentIn D.cut x ∈ 𝓝[D.cut] x := by
  by_cases h : ∀ i, x ∉ D.slab i '' (univ ×ˢ Icc (-1) 1)
  · have := hM.locallyPathConnectedSpace
    exact mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 (interior_maximal
      (fun y hy => connectedComponentIn_mono x interior_subset hy)
      (isOpen_interior.connectedComponentIn)
      (mem_connectedComponentIn (mem_interior_iff_mem_nhds.2 (cut_mem_nhds h)))))
  push Not at h
  obtain ⟨i, hi⟩ := h
  obtain ⟨c, z, rfl⟩ := exists_side_eq_of_mem hx hi
  have hopen : IsOpen (D.slab i '' {p | 0 < height c * p.2}) :=
    (D.isOpenEmbedding_slab i).isOpenMap _ (isOpen_lt continuous_const
      (continuous_const.mul continuous_snd))
  refine mem_of_superset (inter_mem_nhdsWithin _
    (hopen.mem_nhds ⟨_, by cases c <;> simp [height], rfl⟩)) ?_
  rintro _ ⟨hy, ⟨w, t⟩, ht, rfl⟩
  rw [connectedComponentIn_side_eq i c z w]
  refine slab_mem_component i c w (not_lt.1 fun hlt => (slab_mem_cut_iff i (w, t)).1 hy ?_)
  have ht' : 0 < height c * t := ht
  cases c <;> simp [height] at ht' hlt ⊢ <;> constructor <;> linarith

/-- A point of a ball on no side is interior to it. -/
theorem mem_interior_component (hM : IsTopologicalManifold 3 X) {x y : X}
    (hy : y ∈ connectedComponentIn D.cut x) (hs : y ∉ ⋃ l, ⋃ c, range (D.side l c)) :
    y ∈ interior (connectedComponentIn D.cut x) := by
  have hyc := connectedComponentIn_subset _ _ hy
  refine mem_interior_iff_mem_nhds.2 ?_
  have hcut : D.cut ∈ 𝓝 y := cut_mem_nhds fun i hi => by
    obtain ⟨c, z, hz⟩ := exists_side_eq_of_mem hyc hi
    exact hs (mem_iUnion₂.2 ⟨i, c, z, hz⟩)
  rw [connectedComponentIn_eq hy]
  exact nhdsWithin_eq_nhds.2 hcut ▸ connectedComponentIn_cut_mem_nhdsWithin hM hyc

/-- A point of a ball is on the boundary or not interior to it exactly when it is on the boundary
or on a side. -/
theorem sphere_eq (hM : IsTopologicalManifold 3 X) {x y : X} (hy : y ∈ connectedComponentIn D.cut x) :
    (y ∈ boundary 3 X ∨ y ∉ interior (connectedComponentIn D.cut x)) ↔
      (y ∈ boundary 3 X ∨ y ∈ ⋃ l, ⋃ c, range (D.side l c)) := by
  refine or_congr_right ⟨fun h => ?_, fun h hint => ?_⟩
  · by_contra hs
    exact h (mem_interior_component hM hy hs)
  · obtain ⟨i, c, z, rfl⟩ := mem_iUnion₂.1 h
    have hnhds : D.slab i ⁻¹' D.cut ∈ 𝓝 (z, height c) :=
      (D.isOpenEmbedding_slab i).continuous.continuousAt.preimage_mem_nhds
        (mem_of_superset (mem_interior_iff_mem_nhds.1 hint) (connectedComponentIn_subset _ _))
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hnhds
    obtain ⟨t, htV, ht⟩ : ∃ t ∈ V, t ∈ Ioo (-1 : ℝ) 1 := by
      have hne : (𝓝[Ioo (-1 : ℝ) 1] (height c)).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num)]
        cases c <;> simp [height]
      obtain ⟨t, h1, h2⟩ := hne.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds hV)
        self_mem_nhdsWithin)
      exact ⟨t, h1, h2⟩
    exact (slab_mem_cut_iff i (z, t)).1 (hUV ⟨mem_of_mem_nhds hU, htV⟩) ht

/-- A ball of a disc system is a ball pair whose sphere holds the boundary and the sides. -/
theorem isBallPair_component (hM : IsTopologicalManifold 3 X) {x : X} (hx : x ∈ D.cut) :
    IsBallPair (ℂ × ℝ) (connectedComponentIn D.cut x)
      (boundary 3 X ∪ ⋃ l, ⋃ c, range (D.side l c)) := by
  obtain ⟨a⟩ := nonempty_homeomorph_cylinder (D.nonempty_homeomorph_ball x hx)
  exact ⟨a, fun y => (sphere_eq hM y.2).symm.trans (norm_eq_one_iff_of_homeomorph hM a y).symm⟩

end SkeinStructure.Guts.DiscSystem

end
