/-
Slices between consecutive vertices are moving polygons.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Sections.Slices
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.MovingPolygons
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.CycleSide

/-!
# Slices away from the vertices

At a height without vertices the slice of a surface is a graph: its vertices are the points of
the crossed edges, its segments the slices of the crossed triangles.  So it is flat off finitely
many points, and over an interval of heights without vertices it is a family of moving polygons.

## Main results

* `LowDimensionalTopology.Tower.exists_flat_of_graph`, `LowDimensionalTopology.Tower.exists_flat_slice`: flat points.
* `LowDimensionalTopology.Tower.exists_plainGap`: the moving polygons of an interval without vertices.
-/

open Set Filter Topology Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Near a point between the ends of a segment, the segment is its line. -/
theorem eventually_mem_segment_iff {a b z : ℂ} (hz : z ∈ segment ℝ a b) (ha : z ≠ a) (hb : z ≠ b) :
    ∀ᶠ y in 𝓝 z, (y ∈ segment ℝ a b) ↔ ∃ r : ℝ, y - z = r • (b - a) := by
  rw [segment_eq_image'] at hz
  obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hz
  have hθ0 : 0 < θ := h0.lt_of_ne' fun h => ha (by simp [h])
  have hθ1 : θ < 1 := h1.lt_of_ne fun h => hb (by simp [h])
  have hba : 0 < ‖b - a‖ := norm_pos_iff.2 fun h => ha (by simp [h])
  refine eventually_of_mem (Metric.ball_mem_nhds _
    (mul_pos (lt_min hθ0 (sub_pos.2 hθ1)) hba)) fun y hy => ⟨fun h => ?_, fun ⟨r, hr⟩ => ?_⟩
  · rw [segment_eq_image'] at h
    obtain ⟨μ, -, rfl⟩ := h
    exact ⟨μ - θ, by module⟩
  · rw [Metric.mem_ball, dist_eq_norm, hr, norm_smul, Real.norm_eq_abs] at hy
    have hlt := abs_lt.1 (lt_of_mul_lt_mul_right hy hba.le)
    rw [segment_eq_image']
    refine ⟨θ + r, ⟨?_, ?_⟩, ?_⟩
    · have := min_le_left θ (1 - θ)
      linarith [hlt.1]
    · have := min_le_right θ (1 - θ)
      linarith [hlt.2]
    · rw [sub_eq_iff_eq_add] at hr
      rw [hr]
      module

/-- A graph drawn with segments that meet only at common ends is flat off its vertices. -/
theorem exists_flat_of_graph {α : Type*} [DecidableEq α] {Z : Finset (Finset α)} {q : α → ℂ}
    (h2 : ∀ e ∈ Z, e.card = 2) (hinj : InjOn q (vertices Z : Set α))
    (hmeet : ∀ e ∈ Z, ∀ f ∈ Z, e ≠ f →
      convexHull ℝ (q '' e) ∩ convexHull ℝ (q '' f) ⊆ q '' ↑(e ∩ f))
    {z : ℂ} (hz : z ∈ ⋃ e ∈ Z, convexHull ℝ (q '' e)) (hv : z ∉ q '' (vertices Z : Set α)) :
    ∃ d : ℂ, d ≠ 0 ∧
      ∀ᶠ y in 𝓝 z, (y ∈ ⋃ e ∈ Z, convexHull ℝ (q '' e)) ↔ ∃ r : ℝ, y - z = r • d := by
  simp only [mem_iUnion] at hz
  obtain ⟨e, he, hze⟩ := hz
  have hout : ∀ f ∈ Z, f ≠ e → z ∉ convexHull ℝ (q '' f) := fun f hf hne hzf => by
    obtain ⟨w, hw, rfl⟩ := hmeet f hf e he hne ⟨hzf, hze⟩
    exact hv ⟨w, mem_vertices.2 ⟨e, he, (Finset.mem_inter.1 hw).2⟩, rfl⟩
  have hfar : ∀ᶠ y in 𝓝 z, ∀ f ∈ Z.erase e, y ∉ convexHull ℝ (q '' f) :=
    (Z.erase e).eventually_all.2 fun f hf =>
      ((f.finite_toSet.image q).isCompact_convexHull ℝ).isClosed.isOpen_compl.eventually_mem
        (hout f (Finset.mem_of_mem_erase hf) (Finset.ne_of_mem_erase hf))
  obtain ⟨u, w, huw, heq⟩ := Finset.card_eq_two.1 (h2 e he)
  have hu : u ∈ (vertices Z : Set α) := mem_vertices.2 ⟨e, he, by simp [heq]⟩
  have hw : w ∈ (vertices Z : Set α) := mem_vertices.2 ⟨e, he, by simp [heq]⟩
  have hseg : convexHull ℝ (q '' e) = segment ℝ (q u) (q w) := by
    rw [heq, Finset.coe_insert, Finset.coe_singleton, image_pair, convexHull_pair]
  refine ⟨q w - q u, sub_ne_zero.2 fun h => huw (hinj hu hw h.symm), ?_⟩
  filter_upwards [hfar, eventually_mem_segment_iff (hseg ▸ hze) (fun h => hv ⟨u, hu, h.symm⟩)
    (fun h => hv ⟨w, hw, h.symm⟩)] with y hy hy'
  rw [← hy', ← hseg]
  simp only [mem_iUnion]
  refine ⟨fun ⟨f, hf, hyf⟩ => ?_, fun h => ⟨e, he, h⟩⟩
  by_contra hne
  exact hy f (Finset.mem_erase.2 ⟨fun h => hne (h ▸ hyf), hf⟩) hyf

/-! ### The graph of a slice -/

/-- Two lines through one point move apart in a fixed direction. -/
theorem linePos_sub_linePos (x y z : Space3) (s : ℝ) :
    linePos x y s - linePos x z s = (s - x 2) • ((y 2 - x 2)⁻¹ • (planeProj y - planeProj x) -
      (z 2 - x 2)⁻¹ • (planeProj z - planeProj x)) := by
  simp only [linePos_apply, AffineMap.lineMap_apply_module', smul_sub, smul_smul, div_eq_mul_inv]
  module

open Classical in
/-- The graph of a slice: the pairs of edges that a height crosses in one triangle. -/
def sliceGraph (T : Finset (Finset Space3)) (s : ℝ) : Finset (Finset (Finset Space3)) :=
  (T.filter (Crosses s)).image (crossEdges · s)

variable {T : Finset (Finset Space3)} {s : ℝ}

/-- The segments of the graph come from the crossed triangles. -/
theorem mem_sliceGraph {e : Finset (Finset Space3)} :
    e ∈ sliceGraph T s ↔ ∃ t ∈ T, Crosses s t ∧ crossEdges t s = e := by
  simp [sliceGraph, and_assoc]

/-- The vertices of the graph are crossed edges of triangles. -/
theorem exists_of_mem_vertices_sliceGraph {g : Finset Space3}
    (hg : g ∈ vertices (sliceGraph T s)) : ∃ t ∈ T, g ⊆ t ∧ g.card = 2 ∧ Crosses s g := by
  obtain ⟨e, he, hge⟩ := mem_vertices.1 hg
  obtain ⟨t, ht, -, rfl⟩ := mem_sliceGraph.1 he
  exact ⟨t, ht, mem_crossEdges.1 hge⟩

/-- The graph is no larger than the complex. -/
theorem card_sliceGraph_le : (sliceGraph T s).card ≤ T.card := by
  classical
  exact Finset.card_image_le.trans (Finset.card_filter_le _ _)

/-- The points of different vertices of the graph differ. -/
theorem injOn_labelPos_sliceGraph (hind : ∀ t ∈ T, AffineIndependent ℝ ((↑) : t → Space3))
    (hint : ∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (s : Set Space3) ∩ convexHull ℝ (t : Set Space3) ⊆
      convexHull ℝ ((s : Set Space3) ∩ t)) :
    InjOn (fun g => labelPos g s) (vertices (sliceGraph T s) : Set (Finset Space3)) :=
  fun e he f hf h => by
    obtain ⟨t, ht, het, he2, hec⟩ := exists_of_mem_vertices_sliceGraph he
    obtain ⟨u, hu, hfu, hf2, hfc⟩ := exists_of_mem_vertices_sliceGraph hf
    exact eq_of_labelPos_eq hind hint ht hu het hfu he2 hf2 hec hfc h

variable {S : Set Space3}

/-- At a height without vertices the graph is the slice, in pairs, and its segments meet only at
common ends. -/
theorem sliceGraph_spec
    (hint : ∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (s : Set Space3) ∩ convexHull ℝ (t : Set Space3) ⊆
      convexHull ℝ ((s : Set Space3) ∩ t))
    (h3 : ∀ t ∈ T, t.card = 3)
    (hheight : InjOn (fun x : Space3 => x 2) (vertices T : Set Space3))
    (hU : S = ⋃ t ∈ T, convexHull ℝ (t : Set Space3)) (hs : ∀ v ∈ vertices T, v 2 ≠ s) :
    (∀ e ∈ sliceGraph T s, e.card = 2) ∧
      sliceSet S s = ⋃ e ∈ sliceGraph T s, convexHull ℝ ((fun g => labelPos g s) '' e) ∧
      ∀ e ∈ sliceGraph T s, ∀ f ∈ sliceGraph T s, e ≠ f →
        convexHull ℝ ((fun g => labelPos g s) '' e) ∩
            convexHull ℝ ((fun g => labelPos g s) '' f) ⊆
          (fun g => labelPos g s) '' ↑(e ∩ f) := by
  have hinj : ∀ t ∈ T, InjOn (fun x : Space3 => x 2) (t : Set Space3) := fun t ht =>
    hheight.mono fun x hx => mem_vertices.2 ⟨t, ht, hx⟩
  have hst : ∀ t ∈ T, ∀ x ∈ t, x 2 ≠ s := fun t ht x hx => hs x (mem_vertices.2 ⟨t, ht, hx⟩)
  have key : ∀ t ∈ T, Crosses s t → (crossEdges t s).card = 2 ∧
      sliceSet (convexHull ℝ (t : Set Space3)) s =
        convexHull ℝ ((fun g => labelPos g s) '' (crossEdges t s : Set (Finset Space3))) :=
    fun t ht hc => sliceSet_crossEdges (h3 t ht) (hinj t ht) (hst t ht) hc
  refine ⟨fun e he => ?_, ?_, fun e he f hf hne => ?_⟩
  · obtain ⟨t, ht, hc, rfl⟩ := mem_sliceGraph.1 he
    exact (key t ht hc).1
  · ext z
    rw [hU, mem_sliceSet]
    simp only [mem_iUnion, mem_sliceGraph]
    refine ⟨fun ⟨t, ht, hzt⟩ => ?_, ?_⟩
    · have hc : Crosses s t := by
        by_contra hc
        rw [Crosses, not_and_or] at hc
        push Not at hc
        have h0 : sliceSet (convexHull ℝ (t : Set Space3)) s = ∅ := sliceSet_eq_empty
          (hc.imp (fun h x hx => (h x hx).lt_of_ne' (hst t ht x hx))
            fun h x hx => (h x hx).lt_of_ne (hst t ht x hx))
        exact eq_empty_iff_forall_notMem.1 h0 z hzt
      exact ⟨_, ⟨t, ht, hc, rfl⟩, (key t ht hc).2 ▸ hzt⟩
    · rintro ⟨_, ⟨t, ht, hc, rfl⟩, hzt⟩
      rw [← (key t ht hc).2] at hzt
      exact ⟨t, ht, hzt⟩
  · obtain ⟨t, ht, htc, rfl⟩ := mem_sliceGraph.1 he
    obtain ⟨u, hu, huc, rfl⟩ := mem_sliceGraph.1 hf
    rintro z ⟨hzt, hzu⟩
    rw [← (key t ht htc).2] at hzt
    rw [← (key u hu huc).2] at hzu
    obtain ⟨g, hgt, hgu, hg2, hgc, rfl⟩ := exists_common_edge hint h3 ht hu
      (fun h => hne (by rw [h])) (hinj t ht) (fun x hx _ => hst t ht x hx) hzt hzu
    exact ⟨g, Finset.mem_inter.2 ⟨mem_crossEdges.2 ⟨hgt, hg2, hgc⟩,
      mem_crossEdges.2 ⟨hgu, hg2, hgc⟩⟩, rfl⟩

/-- **The flat points of a slice.**  A slice that misses the vertices is flat off finitely many
points. -/
theorem exists_flat_slice {T : Finset (Finset Space3)} {S : Set Space3}
    (hind : ∀ t ∈ T, AffineIndependent ℝ ((↑) : t → Space3))
    (hint : ∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (s : Set Space3) ∩ convexHull ℝ (t : Set Space3) ⊆
      convexHull ℝ ((s : Set Space3) ∩ t))
    (hS : IsSurface T)
    (hheight : InjOn (fun x : Space3 => x 2) (vertices T : Set Space3))
    (hU : S = ⋃ t ∈ T, convexHull ℝ (t : Set Space3)) {s : ℝ}
    (hs : ∀ v ∈ vertices T, v 2 ≠ s) :
    ∃ F : Set ℂ, F.Finite ∧ ∀ z ∈ sliceSet S s, z ∉ F → ∃ d : ℂ, d ≠ 0 ∧
      ∀ᶠ y in 𝓝 z, (y ∈ sliceSet S s) ↔ ∃ r : ℝ, y - z = r • d := by
  obtain ⟨h2, hsl, hmeet⟩ := sliceGraph_spec hint hS.card_eq hheight hU hs
  refine ⟨(fun g => labelPos g s) '' (vertices (sliceGraph T s) : Set (Finset Space3)),
    (Finset.finite_toSet _).image _, fun z hz hzF => ?_⟩
  rw [hsl] at hz ⊢
  exact exists_flat_of_graph h2 (injOn_labelPos_sliceGraph hind hint) hmeet hz hzF

/-- On an interval without vertices the graph does not change. -/
theorem sliceGraph_eq {a b t : ℝ} (hno : ∀ v ∈ vertices T, v 2 ∉ Icc a b) (ht : t ∈ Icc a b) :
    sliceGraph T t = sliceGraph T a := by
  classical
  have hc : ∀ {u g : Finset Space3}, u ∈ T → g ⊆ u → (Crosses t g ↔ Crosses a g) := by
    intro u g hu hg
    have key : ∀ x ∈ g, (x 2 < t ↔ x 2 < a) ∧ (t < x 2 ↔ a < x 2) := fun x hx => by
      have h := hno x (mem_vertices.2 ⟨u, hu, hg hx⟩)
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
      rcases h with h | h <;> constructor <;> constructor <;> intro <;> linarith [ht.1, ht.2]
    constructor
    · exact fun ⟨⟨x, hx, h⟩, y, hy, h'⟩ =>
        ⟨⟨x, hx, (key x hx).1.1 h⟩, y, hy, (key y hy).2.1 h'⟩
    · exact fun ⟨⟨x, hx, h⟩, y, hy, h'⟩ =>
        ⟨⟨x, hx, (key x hx).1.2 h⟩, y, hy, (key y hy).2.2 h'⟩
  unfold sliceGraph
  rw [Finset.filter_congr fun u hu => hc hu subset_rfl]
  refine Finset.image_congr fun u hu => ?_
  ext g
  simp only [mem_crossEdges]
  exact ⟨fun h => ⟨h.1, h.2.1, (hc (Finset.mem_filter.1 hu).1 h.1).1 h.2.2⟩,
    fun h => ⟨h.1, h.2.1, (hc (Finset.mem_filter.1 hu).1 h.1).2 h.2.2⟩⟩

/-- In a closed surface every vertex of the graph has two segments. -/
theorem card_filter_sliceGraph (hS : IsSurface T) (hb : boundary T = ∅)
    (hheight : InjOn (fun x : Space3 => x 2) (vertices T : Set Space3))
    (hs : ∀ v ∈ vertices T, v 2 ≠ s) {g : Finset Space3} (hg : g ∈ vertices (sliceGraph T s)) :
    ((sliceGraph T s).filter (g ∈ ·)).card = 2 := by
  classical
  obtain ⟨t, ht, hgt, hg2, hgc⟩ := exists_of_mem_vertices_sliceGraph hg
  have hdeg : (T.filter (g ⊆ ·)).card = 2 :=
    degree_eq_two_of_closed hS hb (mem_edges.2 ⟨hg2, t, ht, hgt⟩)
  have hset : (T.filter (Crosses s)).filter (fun u => g ∈ crossEdges u s) =
      T.filter (g ⊆ ·) := by
    ext u
    simp only [Finset.mem_filter, mem_crossEdges]
    exact ⟨fun h => ⟨h.1.1, h.2.1⟩, fun h => ⟨⟨h.1, hgc.mono h.2⟩, h.2, hg2, hgc⟩⟩
  rw [sliceGraph, Finset.filter_image, hset, Finset.card_image_of_injOn ?_, hdeg]
  intro u hu w hw huw
  rw [Finset.mem_coe, Finset.mem_filter] at hu hw
  simp only at huw
  obtain ⟨e, f, hef, hpair⟩ := Finset.card_eq_two.1 (sliceSet_crossEdges (hS.card_eq u hu.1)
    (hheight.mono fun x hx => mem_vertices.2 ⟨u, hu.1, hx⟩)
    (fun x hx => hs x (mem_vertices.2 ⟨u, hu.1, hx⟩)) (hgc.mono hu.2)).1
  obtain ⟨heu, he2, -⟩ := mem_crossEdges.1 (show e ∈ crossEdges u s by simp [hpair])
  obtain ⟨hfu, hf2, -⟩ := mem_crossEdges.1 (show f ∈ crossEdges u s by simp [hpair])
  obtain ⟨hew, -, -⟩ := mem_crossEdges.1 (show e ∈ crossEdges w s by simp [← huw, hpair])
  obtain ⟨hfw, -, -⟩ := mem_crossEdges.1 (show f ∈ crossEdges w s by simp [← huw, hpair])
  have hu3 := hS.card_eq u hu.1
  have hw3 := hS.card_eq w hw.1
  have h3 : 2 < (u ∩ w).card := by
    by_contra hle
    exact hef ((Finset.eq_of_subset_of_card_le (Finset.subset_inter heu hew) (by omega)).trans
      (Finset.eq_of_subset_of_card_le (Finset.subset_inter hfu hfw) (by omega)).symm)
  exact (Finset.eq_of_subset_of_card_le (s := u ∩ w) Finset.inter_subset_left (by omega)).symm.trans
    (Finset.eq_of_subset_of_card_le (s := u ∩ w) Finset.inter_subset_right (by omega))

/-- The segments of the graph keep their directions. -/
theorem exists_direction_sliceGraph (h3 : ∀ t ∈ T, t.card = 3)
    (hheight : InjOn (fun x : Space3 => x 2) (vertices T : Set Space3))
    (hs : ∀ v ∈ vertices T, v 2 ≠ s) {g k : Finset Space3} (hgk : {g, k} ∈ sliceGraph T s) :
    ∃ d : ℂ, ∀ t, ∃ r : ℝ, labelPos k t - labelPos g t = r • d := by
  classical
  obtain ⟨u, hu, hc, he⟩ := mem_sliceGraph.1 hgk
  obtain ⟨b, m, a, rfl, h₁, h₂⟩ := exists_sorted (h3 u hu)
    (hheight.mono fun x hx => mem_vertices.2 ⟨u, hu, hx⟩)
  -- edges at a common end
  have pairs : ∀ {e f : Finset Space3}, crossEdges {b, m, a} s = {e, f} →
      (∃ (x : ℝ) (d : ℂ), ∀ t, labelPos e t - labelPos f t = (t - x) • d) →
        ∃ d : ℂ, ∀ t, ∃ r : ℝ, labelPos k t - labelPos g t = r • d := by
    rintro e f hef ⟨x, d, hd⟩
    have hg : g ∈ ({e, f} : Finset (Finset Space3)) := hef ▸ he ▸ by simp
    have hk : k ∈ ({e, f} : Finset (Finset Space3)) := hef ▸ he ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg hk
    refine ⟨d, fun t => ?_⟩
    rcases hg with rfl | rfl <;> rcases hk with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨-(t - x), by rw [← neg_sub, hd t, neg_smul]⟩
    · exact ⟨t - x, hd t⟩
    · exact ⟨0, by simp⟩
  obtain ⟨⟨x, hx, hxs⟩, y, hy, hys⟩ := hc
  have hbs : b 2 < s := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> linarith
  have hsa : s < a 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> linarith
  rcases lt_or_gt_of_ne (hs m (mem_vertices.2 ⟨_, hu, by simp⟩)) with h | h
  · refine pairs ((crossEdges_eq h₁ h₂).2 ⟨h, hsa⟩) ⟨a 2, ?d, fun t => ?eq⟩
    case eq =>
      rw [labelPos_pair (h₁.trans h₂), labelPos_pair h₂, linePos_symm (h₁.trans h₂).ne,
        linePos_symm h₂.ne]
      exact linePos_sub_linePos a b m t
  · refine pairs ((crossEdges_eq h₁ h₂).1 ⟨hbs, h⟩) ⟨b 2, ?d', fun t => ?eq'⟩
    case eq' =>
      rw [labelPos_pair (h₁.trans h₂), labelPos_pair h₁]
      exact linePos_sub_linePos b a m t

/-- **A gap without vertices.**  Over an interval of heights without vertices the slices of a
closed surface are moving polygons. -/
theorem exists_plainGap {T : Finset (Finset Space3)} {S : Set Space3}
    (hind : ∀ t ∈ T, AffineIndependent ℝ ((↑) : t → Space3))
    (hint : ∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (s : Set Space3) ∩ convexHull ℝ (t : Set Space3) ⊆
      convexHull ℝ ((s : Set Space3) ∩ t))
    (hS : IsSurface T) (hb : boundary T = ∅)
    (hheight : InjOn (fun x : Space3 => x 2) (vertices T : Set Space3))
    (hU : S = ⋃ t ∈ T, convexHull ℝ (t : Set Space3)) {a b : ℝ} (hab : a ≤ b)
    (hno : ∀ v ∈ vertices T, v 2 ∉ Icc a b) :
    ∃ (n : ℕ) (m : Fin n → ℕ) (p : Fin n → ℕ → ℝ →ᵃ[ℝ] ℂ),
      n ≤ T.card ∧ ∑ i, m i ≤ T.card ∧
      (∀ i, ∀ t ∈ Icc a b, Plane.IsSimple (m i) fun j => p i j t) ∧
      (∀ i j, ∃ d : ℂ, ∀ t, ∃ s : ℝ, p i (j + 1) t - p i j t = s • d) ∧
      (∀ i j, i ≠ j → ∀ t ∈ Icc a b, Disjoint (Plane.chain (fun l => p i l t) 0 (m i))
        (Plane.chain (fun l => p j l t) 0 (m j))) ∧
      ∀ t ∈ Icc a b, ⋃ i, Plane.chain (fun l => p i l t) 0 (m i) = sliceSet S t := by
  have hs : ∀ t ∈ Icc a b, ∀ v ∈ vertices T, v 2 ≠ t := fun t ht v hv h => hno v hv (h ▸ ht)
  have hsa := hs a ⟨le_rfl, hab⟩
  have hspec : ∀ t ∈ Icc a b, _ := fun t ht =>
    sliceGraph_eq hno ht ▸ sliceGraph_spec hint hS.card_eq hheight hU (hs t ht)
  obtain ⟨n, m, p, hn, hm, hsimple, hdir, hdisj, hchain⟩ :=
    exists_movingPolygons (Z := sliceGraph T a) (pos := labelPos) (a := a) (c := b)
      (hspec a ⟨le_rfl, hab⟩).1 (fun g hg => card_filter_sliceGraph hS hb hheight hsa hg)
      (fun g k hgk => exists_direction_sliceGraph hS.card_eq hheight hsa hgk)
      (fun t ht => sliceGraph_eq hno ht ▸ injOn_labelPos_sliceGraph hind hint)
      (fun t ht => (hspec t ht).2.2)
  exact ⟨n, m, p, hn.trans card_sliceGraph_le, hm.le.trans card_sliceGraph_le, hsimple, hdir, hdisj,
    fun t ht => (hchain t ht).trans (hspec t ht).2.1.symm⟩

end LowDimensionalTopology.Tower
