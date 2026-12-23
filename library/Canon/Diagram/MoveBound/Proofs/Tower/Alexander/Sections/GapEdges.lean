/-
The edges of the graph in the gap of a box outside the window.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Sections.GapSlices

/-!
# Edges outside a window

A triangle crossed by the middle height of a box gives an edge: the part of its slice outside the
window.  Two such edges meet only at a common label.

## Main definitions

* `LowDimensionalTopology.Tower.outEdge`: the labels of the ends of the slice outside the window.
-/

open Set Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

variable {T : Finset (Finset Space3)} {c : ℂ} {ρ η : ℝ} {v : Space3} {s : ℝ} {t : Finset Space3}

/-- The labels of the ends of the part of a slice outside the window. -/
def outEdge (v : Space3) (t : Finset Space3) : Finset (Finset Space3 ⊕ Fin 3) :=
  (crossEdges t (v 2)).image Sum.inl ∪ if v ∈ t then {Sum.inl t} else ∅

/-- The ends of the part outside the window. -/
theorem inl_mem_outEdge {e : Finset Space3} :
    Sum.inl e ∈ outEdge v t ↔ e ∈ crossEdges t (v 2) ∨ v ∈ t ∧ e = t := by
  unfold outEdge
  split_ifs with h <;> simp [h, or_comm]

/-- No corner is such an end. -/
theorem inr_notMem_outEdge (k : Fin 3) : Sum.inr k ∉ outEdge v t := by
  unfold outEdge
  split_ifs with h <;> simp

/-- The edge of a triangle with the vertex in the middle. -/
theorem outEdge_of_mem (h3 : t.card = 3) (hinj : InjOn (fun x : Space3 => x 2) (t : Set Space3))
    (hvt : v ∈ t) (hc : Crosses (v 2) t) :
    outEdge v t = {Sum.inl t, Sum.inl (t.erase v)} := by
  obtain ⟨b, a, -, -, -, -, hce, her, -, -⟩ := exists_middle h3 hinj hvt hc
  rw [outEdge, if_pos hvt, hce, her, Finset.image_singleton, Finset.union_comm]
  rfl

/-- The edge of a triangle away from the vertex. -/
theorem outEdge_of_notMem (hvt : v ∉ t) :
    outEdge v t = (crossEdges t (v 2)).image Sum.inl := by
  rw [outEdge, if_neg hvt, Finset.union_empty]

/-- An edge has two ends. -/
theorem card_outEdge (h3 : t.card = 3) (hinj : InjOn (fun x : Space3 => x 2) (t : Set Space3))
    (hv : v ∈ vertices T) (hheight : InjOn (fun x : Space3 => x 2) (vertices T : Set Space3))
    (ht : t ∈ T) (hc : Crosses (v 2) t) : (outEdge v t).card = 2 := by
  by_cases hvt : v ∈ t
  · rw [outEdge_of_mem h3 hinj hvt hc, Finset.card_pair]
    intro h
    exact Finset.notMem_erase v t ((Sum.inl_injective h) ▸ hvt)
  · rw [outEdge_of_notMem hvt, Finset.card_image_of_injective _ Sum.inl_injective]
    exact (sliceSet_crossEdges h3 hinj
      (fun x hx he => hvt (hheight (subset_vertices ht hx) hv he ▸ hx)) hc).1

/-- Crossed triangles are determined by their edges. -/
theorem outEdge_inj (h3 : ∀ t ∈ T, t.card = 3) (hv : v ∈ vertices T)
    (hheight : InjOn (fun x : Space3 => x 2) (vertices T : Set Space3))
    {t u : Finset Space3} (ht : t ∈ T) (hu : u ∈ T) (htc : Crosses (v 2) t)
    (heq : outEdge v t = outEdge v u) : t = u := by
  have hinj := fun {t} (ht : t ∈ T) =>
    hheight.mono (Finset.coe_subset.2 (subset_vertices ht))
  by_cases hvt : v ∈ t
  · have : Sum.inl t ∈ outEdge v u := heq ▸ inl_mem_outEdge.2 (.inr ⟨hvt, rfl⟩)
    rcases inl_mem_outEdge.1 this with h | h
    · have := (mem_crossEdges.1 h).2.1
      rw [h3 t ht] at this
      omega
    · exact h.2
  · obtain ⟨hcard, -⟩ := sliceSet_crossEdges (h3 t ht) (hinj ht)
      (fun x hx he => hvt (hheight (subset_vertices ht hx) hv he ▸ hx)) htc
    obtain ⟨e, f, hef, hpair⟩ := Finset.card_eq_two.1 hcard
    have hsub : ∀ g ∈ crossEdges t (v 2), g ⊆ u := fun g hg => by
      have : Sum.inl g ∈ outEdge v u := heq ▸ inl_mem_outEdge.2 (.inl hg)
      rcases inl_mem_outEdge.1 this with h | ⟨-, rfl⟩
      exacts [(mem_crossEdges.1 h).1, Finset.Subset.rfl]
    have he := mem_crossEdges.1 (hpair ▸ by simp : e ∈ crossEdges t (v 2))
    have hf := mem_crossEdges.1 (hpair ▸ by simp : f ∈ crossEdges t (v 2))
    have hun : e ∪ f = t := by
      refine Finset.eq_of_subset_of_card_le (Finset.union_subset he.1 hf.1) ?_
      rw [h3 t ht]
      by_contra hlt
      have h1 := Finset.eq_of_subset_of_card_le (s := e) (t := e ∪ f) Finset.subset_union_left
        (by omega)
      have h2 := Finset.eq_of_subset_of_card_le (s := f) (t := e ∪ f) Finset.subset_union_right
        (by omega)
      exact hef (h1.trans h2.symm)
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [h3 t ht, h3 u hu])
    rw [← hun]
    exact Finset.union_subset (hsub e (hpair ▸ by simp)) (hsub f (hpair ▸ by simp))

/-- A pair crossed at the middle height is at every height outside the window. -/
theorem labelPos_notMem_window (hR : IsRounding T c ρ η) (hv : v ∈ vertices T)
    (h3 : ∀ t ∈ T, t.card = 3) (hheight : InjOn (fun x : Space3 => x 2) (vertices T : Set Space3))
    {e : Finset Space3} (ht : t ∈ T) (he : e ⊆ t) (he2 : e.card = 2) (hec : Crosses (v 2) e)
    (hs : s ∈ Icc (v 2 - η) (v 2 + η)) : labelPos e s ∉ window c ρ v := by
  have hsub := subset_vertices ht
  by_cases hvt : v ∈ t
  · have hinj := hheight.mono (Finset.coe_subset.2 hsub)
    obtain ⟨b, a, -, -, -, hm, hce, her, -, hlab⟩ :=
      exists_middle (h3 t ht) hinj hvt (hec.mono he)
    have hmem : e ∈ crossEdges t (v 2) := mem_crossEdges.2 ⟨he, he2, hec⟩
    rw [hce, Finset.mem_singleton, ← her] at hmem
    subst hmem
    rw [hlab]
    intro h
    have h' := hR.opposite t ht s (by rw [hm, abs_le]; constructor <;> linarith [hs.1, hs.2])
    rw [hm] at h'
    linarith [h (exitSide c t)]
  · exact hR.notMem_window_of_mem_slice hv ht hvt hs (mem_sliceSet.2 (convexHull_mono
      (Finset.coe_subset.2 he) (atLevel_labelPos_mem he2
        ((hR.crosses_iff hv (he.trans hsub) (fun h => hvt (he h)) hs).2 hec))))

/-- **The part of a slice outside the window** is spanned by the ends. -/
theorem convexHull_outEdge (hR : IsRounding T c ρ η) (hv : v ∈ vertices T)
    (h3 : ∀ t ∈ T, t.card = 3) (hheight : InjOn (fun x : Space3 => x 2) (vertices T : Set Space3))
    (ht : t ∈ T) (hc : Crosses (v 2) t) (hs : s ∈ Icc (v 2 - η) (v 2 + η)) {z : ℂ} :
    z ∈ convexHull ℝ ((fun a => gapPos c ρ v a s) '' ↑(outEdge v t)) ↔
      z ∈ sliceSet (convexHull ℝ (t : Set Space3)) s ∧ z ∉ interior (window c ρ v) := by
  have hsub := subset_vertices ht
  have hinj := hheight.mono (Finset.coe_subset.2 hsub)
  by_cases hvt : v ∈ t
  · obtain ⟨b, a, -, -, -, -, -, her, -, hlab⟩ := exists_middle (h3 t ht) hinj hvt hc
    obtain ⟨-, hfr, -, -, r₀, r₁, hr₀, hr₁, hP, hsl, hin, hout⟩ :=
      exists_middle_param hR hv ht (h3 t ht) hinj hvt hc hs
    have hcard : (t.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvt, h3 t ht]
    rw [outEdge_of_mem (h3 t ht) hinj hvt hc, Finset.coe_pair, image_pair, convexHull_pair]
    simp only [gapPos, Sum.elim_inl, h3 t ht, if_true, hcard,
      (by norm_num : ¬ (2 : ℕ) = 3), if_false, hlab]
    rw [hP, show exitPos c ρ t s = exitPos c ρ t s + (0 : ℝ) • exitDir t by simp, hsl]
    simp only [zero_smul, add_zero]
    have hseg := segment_add_smul (exitPos c ρ t s) (exitDir t) hr₁.le
    rw [zero_smul, add_zero] at hseg
    rw [hseg]
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨⟨r, ⟨hr₀.le.trans hr.1, hr.2⟩, rfl⟩, fun h => ?_⟩
      rcases hr.1.lt_or_eq with hr' | rfl
      · exact hout r hr' (interior_subset h)
      · simp only [zero_smul, add_zero] at h
        exact hfr.2 h
    · rintro ⟨⟨r, hr, rfl⟩, hni⟩
      exact ⟨r, ⟨not_lt.1 fun h => hni (hin r hr.1 h), hr.2⟩, rfl⟩
  · have hne : ∀ x ∈ t, x 2 ≠ s := fun x hx =>
      (hR.height_iff hv (hsub hx) (fun h => hvt (h ▸ hx)) hs).1
    have hcs : Crosses s t := (hR.crosses_iff hv hsub hvt hs).2 hc
    have hce : crossEdges t (v 2) = crossEdges t s := by
      ext e
      simp only [mem_crossEdges]
      exact and_congr_right fun he => and_congr_right fun _ =>
        (hR.crosses_iff hv (he.trans hsub) (fun h => hvt (he h)) hs).symm
    have himage : (fun a => gapPos c ρ v a s) '' ↑(outEdge v t) =
        (fun e => labelPos e s) '' (crossEdges t s : Set (Finset Space3)) := by
      rw [outEdge_of_notMem hvt, hce, Finset.coe_image, image_image]
      refine image_congr fun e he => ?_
      simp [gapPos, (mem_crossEdges.1 he).2.1]
    rw [himage, ← (sliceSet_crossEdges (h3 t ht) hinj hne hcs).2]
    exact ⟨fun h => ⟨h, fun hi =>
      hR.notMem_window_of_mem_slice hv ht hvt hs h (interior_subset hi)⟩, And.left⟩

/-- Outside the interior of the window only the crossed triangles have slices. -/
theorem crosses_of_mem_slice_of_notMem (hR : IsRounding T c ρ η) (hv : v ∈ vertices T)
    (h3 : ∀ t ∈ T, t.card = 3) (hheight : InjOn (fun x : Space3 => x 2) (vertices T : Set Space3))
    (ht : t ∈ T) (hs : s ∈ Icc (v 2 - η) (v 2 + η)) {z : ℂ}
    (hz : z ∈ sliceSet (convexHull ℝ (t : Set Space3)) s) (hni : z ∉ interior (window c ρ v)) :
    Crosses (v 2) t := by
  by_contra hnc
  by_cases hvt : v ∈ t
  · exact hni (mem_interior_window_of_extreme hR hv ht (h3 t ht)
      (hheight.mono (Finset.coe_subset.2 (subset_vertices ht))) hvt hnc hs hz)
  · exact hnc (hR.crosses_of_mem_slice hv (subset_vertices ht) hvt hs hz)

/-- **Slices meet the frontier of the window only at exits.** -/
theorem eq_exitPos_of_mem_frontier (hR : IsRounding T c ρ η) (hv : v ∈ vertices T)
    (h3 : ∀ t ∈ T, t.card = 3) (hheight : InjOn (fun x : Space3 => x 2) (vertices T : Set Space3))
    (ht : t ∈ T) (hs : s ∈ Icc (v 2 - η) (v 2 + η)) {z : ℂ}
    (hz : z ∈ sliceSet (convexHull ℝ (t : Set Space3)) s) (hf : z ∈ frontier (window c ρ v)) :
    v ∈ t ∧ Crosses (v 2) t ∧ z = exitPos c ρ t s := by
  have hW := (isCompact_window hR.ne_zero).isClosed.frontier_subset hf
  have hc := crosses_of_mem_slice_of_notMem hR hv h3 hheight ht hs hz hf.2
  have hvt : v ∈ t := by
    by_contra h
    exact hR.notMem_window_of_mem_slice hv ht h hs hz hW
  obtain ⟨-, -, -, -, r₀, r₁, -, -, -, hsl, hin, hout⟩ := exists_middle_param hR hv ht (h3 t ht)
    (hheight.mono (Finset.coe_subset.2 (subset_vertices ht))) hvt hc hs
  refine ⟨hvt, hc, ?_⟩
  rw [hsl] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  rcases lt_trichotomy r 0 with h | rfl | h
  · exact absurd (hin r hr.1 h) hf.2
  · simp
  · exact absurd hW (hout r h)

/-- **Two edges meet only at a common end.** -/
theorem exists_common_end (hR : IsRounding T c ρ η) (hv : v ∈ vertices T)
    (hint : ∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (s : Set Space3) ∩ convexHull ℝ (t : Set Space3) ⊆
      convexHull ℝ ((s : Set Space3) ∩ t))
    (h3 : ∀ t ∈ T, t.card = 3) (hheight : InjOn (fun x : Space3 => x 2) (vertices T : Set Space3))
    {t u : Finset Space3} (ht : t ∈ T) (hu : u ∈ T) (hne : t ≠ u)
    (hs : s ∈ Icc (v 2 - η) (v 2 + η)) {z : ℂ}
    (hzt : z ∈ sliceSet (convexHull ℝ (t : Set Space3)) s)
    (hzu : z ∈ sliceSet (convexHull ℝ (u : Set Space3)) s) (hni : z ∉ interior (window c ρ v)) :
    ∃ x ∈ outEdge v t ∩ outEdge v u, gapPos c ρ v x s = z := by
  classical
  have hx := hint t ht u hu ⟨hzt, hzu⟩
  rw [← Finset.coe_inter] at hx
  set X := t ∩ u with hX
  have hXv : X ⊆ vertices T := Finset.inter_subset_left.trans (subset_vertices ht)
  have habs : |s - v 2| ≤ η := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
  have hcard : X.card ≤ 2 := by
    by_contra h
    have h1 := Finset.eq_of_subset_of_card_le (s := X) (t := t) Finset.inter_subset_left
      (by rw [h3 t ht]; omega)
    have h2 := Finset.eq_of_subset_of_card_le (s := X) (t := u) Finset.inter_subset_right
      (by rw [h3 u hu]; omega)
    exact hne (h1.symm.trans h2)
  have hne' : X.Nonempty := by
    rw [← Finset.coe_nonempty]
    exact convexHull_nonempty_iff.1 ⟨_, hx⟩
  have h12 : X.card = 1 ∨ X.card = 2 := by
    have := hne'.card_pos
    omega
  rw [mem_interior_window hR.ne_zero] at hni
  rcases h12 with h1 | h2
  · obtain ⟨x, hx1⟩ := Finset.card_eq_one.1 h1
    rw [hx1, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hx
    have hxs : x 2 = s := by rw [← hx, atLevel_apply_two]
    have hxX : x ∈ X := by rw [hx1]; simp
    have hxv : x = v := by
      by_contra h
      exact (hR.height_iff hv (hXv hxX) h hs).1 hxs
    refine absurd (fun i => ?_) hni
    rw [show z = planeProj v by rw [← hxv, ← hx, planeProj_atLevel]]
    simp [hR.width_pos]
  · have hz : z = labelPos X s := by
      have := eq_labelPos_of_mem h2 (hheight.mono (Finset.coe_subset.2 hXv)) hx
      simpa using this
    by_cases hvX : v ∈ X
    · exact absurd (fun i => hz ▸ hR.near X (Finset.mem_biUnion.2 ⟨t, ht,
        Finset.mem_powersetCard.2 ⟨Finset.inter_subset_left, h2⟩⟩) v hvX s habs i) hni
    · have hXc := hR.crosses_of_mem_slice hv hXv hvX hs (mem_sliceSet.2 hx)
      refine ⟨Sum.inl X, Finset.mem_inter.2
        ⟨inl_mem_outEdge.2 (.inl (mem_crossEdges.2 ⟨Finset.inter_subset_left, h2, hXc⟩)),
          inl_mem_outEdge.2 (.inl (mem_crossEdges.2 ⟨Finset.inter_subset_right, h2, hXc⟩))⟩, ?_⟩
      simp [gapPos, h2, hz]

end LowDimensionalTopology.Tower
