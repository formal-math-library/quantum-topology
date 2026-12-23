import Canon.Bridge.Proofs.Knot.Movie.CircleTracks
import Canon.Other.Proofs.Lemmas.Knot.Drawing.Pieces
import Canon.Other.Proofs.Lemmas.Knot.Drawing.Edges

/-!
# The places of two drawings over a region

Two drawings of links that agree off a region of the plane, with the crossings and the circles
that miss the region at the same places, differ only in the edges and circles with a point over
it. So a free circle of one meets an edge of the other only if both have a point over the region.

## Main results

* `Canon.LinkDiagram.Drawing.AgreesOff.meetsOver_of_shadow_eq`,
  `Canon.LinkDiagram.Drawing.AgreesOff.exists_meetsOver_of_notMem`,
  `Canon.LinkDiagram.Drawing.AgreesOff.range_shadow_ne`.
-/

noncomputable section

open Set Filter Topology

namespace Canon.LinkDiagram.Drawing

variable {D D' : LinkDiagram} {L L' : Link}

/-- The edge or free circle at a marked point has a point over the region. -/
def MeetsOver (V : D.Drawing L) (Q : Set (ℝ × ℝ))
    (p : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) : Prop :=
  ∃ q, V.LiesOn p q ∧ L.shadow q.1 q.2 ∈ Q

/-- Two drawings agree off a region: the links have the same points there, the crossings are the
same places, and the free circles that miss the region are the same. -/
structure AgreesOff (V : D.Drawing L) (V' : D'.Drawing L') (Q : Set (ℝ × ℝ)) : Prop where
  /-- The same points off the region. -/
  same : ∀ x : EuclideanSpace ℝ (Fin 3), (x 0, x 1) ∉ Q → (x ∈ L.image ↔ x ∈ L'.image)
  /-- The crossings of the second are crossings of the first. -/
  crossing : ∀ c', ∃ c, V.crossingPoint c = V'.crossingPoint c'
  /-- The crossings of the first are crossings of the second. -/
  crossing' : ∀ c, ∃ c', V'.crossingPoint c' = V.crossingPoint c
  /-- A circle of the second that misses the region is one of the first. -/
  circle : ∀ l, ¬ V'.MeetsOver Q (.inr l) → ∃ k, ¬ V.MeetsOver Q (.inr k) ∧
    range (L'.curve (V'.freeCircle l).1) = range (L.curve (V.freeCircle k).1)
  /-- A circle of the first that misses the region is one of the second. -/
  circle' : ∀ k, ¬ V.MeetsOver Q (.inr k) → ∃ l, ¬ V'.MeetsOver Q (.inr l) ∧
    range (L.curve (V.freeCircle k).1) = range (L'.curve (V'.freeCircle l).1)

variable {V : D.Drawing L} {V' : D'.Drawing L'} {Q : Set (ℝ × ℝ)}

/-- Agreement off a region is symmetric. -/
theorem AgreesOff.symm (h : V.AgreesOff V' Q) : V'.AgreesOff V Q :=
  ⟨fun x hx => (h.same x hx).symm, h.crossing', h.crossing, h.circle', h.circle⟩

/-- A free circle passes over no crossing. -/
theorem shadow_freeCircle_ne_crossingPoint (V : D.Drawing L) (k : Fin D.numFreeCircles) (t : ℝ)
    (c : Fin D.numCrossings) : L.shadow (V.freeCircle k).1 t ≠ V.crossingPoint c := fun e =>
  (V.freeCircle k).2 (c, true) (V.eq_freeCircle_of_shadow_eq (k := k) (s := t) e.symm)

/-- The point of the link over a point of a free circle is the point of the circle. -/
theorem curve_eq_of_shadow_eq_freeCircle (V : D.Drawing L) {k : Fin D.numFreeCircles}
    {j : Fin L.numComponents} {u t : ℝ} (h : L.shadow j u = L.shadow (V.freeCircle k).1 t) :
    L.curve j u = L.curve (V.freeCircle k).1 t := by
  by_contra hne
  obtain ⟨c, hc⟩ := V.exists_crossingPoint_of_meet (a := (j, u)) (b := ((V.freeCircle k).1, t))
    (fun hs => hne (L.curve_eq_of_sameParam hs).symm) h
  exact V.shadow_freeCircle_ne_crossingPoint k t c (h.symm.trans hc.symm)

/-- A double point is drawn at a crossing. -/
theorem exists_crossingPoint_of_isDoublePoint (V : D.Drawing L) {i : Fin L.numComponents}
    {u : ℝ} (h : L.IsDoublePoint (i, u)) : ∃ c, V.crossingPoint c = L.shadow i u := by
  obtain ⟨⟨c, b⟩, hz⟩ := V.exists_strand_of_isDoublePoint h
  refine ⟨c, ?_⟩
  simp only [Link.shadow, ← hz]
  cases b
  · exact V.meets c
  · rfl

/-- A point of an edge is a point of no free circle. -/
theorem notMem_range_freeCircle_of_liesOn (V : D.Drawing L)
    {y : Fin D.numCrossings × Fin 4} {q : Fin L.numComponents × ℝ} (hq : V.LiesOn (.inl y) q)
    (k : Fin D.numFreeCircles) : L.curve q.1 q.2 ∉ range (L.curve (V.freeCircle k).1) :=
  fun ⟨_, hv⟩ => (V.freeCircle k).2 _ (hq.1.symm.trans (L.eq_imp _ _ _ _ hv).1.symm)

/-- An edge that misses the region and has a point of a free circle of an agreeing drawing does
not exist. -/
theorem AgreesOff.meetsOver_edge (h : V.AgreesOff V' Q) {y : Fin D'.numCrossings × Fin 4}
    {q : Fin L'.numComponents × ℝ} (hq : V'.LiesOn (.inl y) q) {k : Fin D.numFreeCircles} {t : ℝ}
    (he : L'.curve q.1 q.2 = L.curve (V.freeCircle k).1 t) : V'.MeetsOver Q (.inl y) := by
  by_contra hno
  obtain ⟨hq1, δ, hδ, ⟨m, hm⟩, hclear⟩ := hq
  set w := V'.strand (y.1, decide (y.2 = 1 ∨ y.2 = 3)) with hw
  set dir : ℝ := if y.2 = D'.outSlot y.1 (decide (y.2 = 1 ∨ y.2 = 3)) then 1 else -1 with hdir
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun ε => L'.curve w.1 (w.2 + dir * ε) with hγ
  have hγc : Continuous γ := (L'.smooth _).continuous.comp (by fun_prop)
  have hsub : γ '' Ioc 0 δ ⊆ L.image := by
    rintro _ ⟨ε, hε, rfl⟩
    refine (h.same _ fun hQ => hno ⟨(w.1, w.2 + dir * ε), ⟨rfl, ε, hε.1, ⟨0, by simp [hdir, hw]⟩,
      fun ε' hε' => ?_⟩, hQ⟩).2 (mem_iUnion.2 ⟨_, _, rfl⟩)
    have := hclear ε' ⟨hε'.1, hε'.2.trans hε.2⟩
    rwa [hq1] at this
  obtain ⟨j, hj⟩ := L.exists_subset_range (isPreconnected_Ioc.image _ hγc.continuousOn)
    ((nonempty_Ioc.2 hδ).image _) hsub
  have hend : γ δ = L.curve (V.freeCircle k).1 t := by
    rw [← he, hq1, hm, L'.curve_add_int]
  obtain ⟨u, hu⟩ := hj ⟨δ, right_mem_Ioc.2 hδ, rfl⟩
  obtain rfl : j = (V.freeCircle k).1 := (L.eq_imp _ _ _ _ (hu.trans hend)).1
  have hclosed : IsClosed (range (L.curve (V.freeCircle k).1)) := by
    rw [← (L.periodic _).image_Icc one_pos 0]
    exact (isCompact_Icc.image (L.smooth _).continuous).isClosed
  have h0 : γ 0 ∈ range (L.curve (V.freeCircle k).1) := hclosed.mem_of_tendsto
    ((hγc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    (by filter_upwards [Ioc_mem_nhdsGT hδ] with ε hε using hj ⟨ε, hε, rfl⟩)
  obtain ⟨v, hv⟩ := h0
  obtain ⟨c, hc⟩ := h.crossing y.1
  refine V.shadow_freeCircle_ne_crossingPoint k v c (Eq.trans ?_ hc.symm)
  simp only [Link.shadow, hv, hγ, mul_zero, add_zero]
  rcases hb : decide (y.2 = 1 ∨ y.2 = 3) with _ | _
  · rw [hw, hb]
    exact (V'.meets y.1).symm
  · rw [hw, hb]
    rfl

/-- A free circle of one drawing and an edge of the other that have a common plane point both
have a point over the region. -/
theorem AgreesOff.meetsOver_of_shadow_eq (h : V.AgreesOff V' Q) {k : Fin D.numFreeCircles}
    {t : ℝ} {y : Fin D'.numCrossings × Fin 4} {q : Fin L'.numComponents × ℝ}
    (hq : V'.LiesOn (.inl y) q) (hs : L'.shadow q.1 q.2 = L.shadow (V.freeCircle k).1 t) :
    V.MeetsOver Q (.inr k) ∧ V'.MeetsOver Q (.inl y) := by
  by_cases hz : L'.shadow q.1 q.2 ∈ Q
  · exact ⟨⟨((V.freeCircle k).1, t), rfl, hs ▸ hz⟩, ⟨q, hq, hz⟩⟩
  obtain ⟨j, u, hu⟩ := mem_iUnion.1 ((h.same (L'.curve q.1 q.2) hz).2 (mem_iUnion.2 ⟨_, _, rfl⟩))
  have he : L'.curve q.1 q.2 = L.curve (V.freeCircle k).1 t := by
    rw [← hu]
    exact V.curve_eq_of_shadow_eq_freeCircle ((by simp only [Link.shadow, hu] :
      L.shadow j u = L'.shadow q.1 q.2).trans hs)
  refine ⟨?_, h.meetsOver_edge hq he⟩
  by_contra hk
  obtain ⟨l, -, hl⟩ := h.circle' k hk
  exact V'.notMem_range_freeCircle_of_liesOn hq l (he ▸ hl.subset ⟨t, rfl⟩)

/-- A point off the region of a free circle with a point over it is, in an agreeing drawing, on an
edge or free circle with a point over the region. -/
theorem AgreesOff.exists_meetsOver_of_notMem (h : V.AgreesOff V' Q) {k : Fin D.numFreeCircles}
    (hk : V.MeetsOver Q (.inr k)) {t : ℝ} (ht : L.shadow (V.freeCircle k).1 t ∉ Q) :
    ∃ p q, V'.MeetsOver Q p ∧ V'.LiesOn p q ∧
      L'.shadow q.1 q.2 = L.shadow (V.freeCircle k).1 t := by
  obtain ⟨j, u, hu⟩ := mem_iUnion.1
    ((h.same (L.curve (V.freeCircle k).1 t) ht).1 (mem_iUnion.2 ⟨_, _, rfl⟩))
  have hsh : L'.shadow j u = L.shadow (V.freeCircle k).1 t := by simp only [Link.shadow, hu]
  have hnd : ¬ L'.IsDoublePoint (j, u) := fun hd => by
    obtain ⟨c', hc'⟩ := V'.exists_crossingPoint_of_isDoublePoint hd
    obtain ⟨c, hc⟩ := h.crossing c'
    exact V.shadow_freeCircle_ne_crossingPoint k t c ((hc.trans (hc'.trans hsh)).symm)
  rcases V'.exists_piece hnd with ⟨z, z', s, t', hE, hu'⟩ | ⟨l, rfl⟩
  · exact ⟨_, _, h.meetsOver_edge (hE.liesOn hu') hu, hE.liesOn hu', hsh⟩
  · refine ⟨.inr l, ((V'.freeCircle l).1, u), ?_, rfl, hsh⟩
    by_contra hl
    obtain ⟨k', hk', he⟩ := h.circle l hl
    refine hk' ?_
    obtain ⟨v, hv⟩ := he.subset ⟨u, rfl⟩
    obtain rfl : k' = k := V.freeCircle.injective
      (Subtype.ext (L.eq_imp _ _ _ _ (hv.trans hu)).1)
    exact hk

/-- Two free circles over the region whose parts off it can go to one circle only are not that
circle in the plane. -/
theorem AgreesOff.range_shadow_ne (h : V.AgreesOff V' Q) {k k' : Fin D.numFreeCircles}
    (hne : k' ≠ k) (hk' : V.MeetsOver Q (.inr k')) {t : ℝ}
    (ht : L.shadow (V.freeCircle k').1 t ∉ Q) {l : Fin D'.numFreeCircles}
    (hall : ∀ p, V'.MeetsOver Q p → p = .inr l) :
    range (L'.shadow (V'.freeCircle l).1) ≠ range (L.shadow (V.freeCircle k).1) := by
  intro e
  obtain ⟨p, ⟨j, u⟩, hp, hon, hs⟩ := h.exists_meetsOver_of_notMem hk' ht
  obtain rfl := hall p hp
  obtain rfl : j = (V'.freeCircle l).1 := hon
  obtain ⟨v, hv⟩ := e.subset ⟨u, rfl⟩
  exact hne (V.freeCircle.injective (Subtype.ext
    (V.eq_freeCircle_of_shadow_eq (k := k) (j := (V.freeCircle k').1)
      ((hv.trans hs).symm : L.shadow (V.freeCircle k').1 t = L.shadow (V.freeCircle k).1 v))))

end Canon.LinkDiagram.Drawing

end
