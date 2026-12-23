/-
Integer polygons with regular projections and heights that differ at the crossings.
-/
import Canon.Lemmas.Knot.PolygonChain.Linking

/-!
# Embedded polygons from regular projections

When the projection of integer polygons is regular, two of their edges can only meet in space at
a common end or over a crossing.  So the polygons are embedded as soon as no vertex is repeated
and the two edges at each crossing have different heights there.  It suffices to look at each pair
of edges once, and at the crossings of each edge with the later ones.

## Main definitions and results

* `Knot.PolygonChain.RegularTail`: each edge meets the later ones as in a regular projection.
* `Knot.PolygonChain.RegularTail.isGeneric`: the projection is then regular.
* `Knot.PolygonChain.embedded_of_isGeneric`, `Knot.PolygonChain.RegularTail.embedded`.
-/

open Set Diagram PolyLink

open Diagram.IntPolygon (cross Corner SegmentsApart)

namespace Knot.PolygonChain

variable {e f g : Point × Point}

/-- The difference of the heights of `e` and `f` at their crossing, times `crossingDen e f`. -/
def heightGap (e f : Point × Point) : ℤ :=
  (e.1.2.2 - f.1.2.2) * crossingDen e f + crossingNum e f * (e.2.2.2 - e.1.2.2) +
    crossingNum f e * (f.2.2.2 - f.1.2.2)

/-- Two crossings on one edge are at different places. -/
abbrev CrossesApart (e f g : Point × Point) : Prop :=
  crossingNum e f * crossingDen e g ≠ crossingNum e g * crossingDen e f

/-- No edge is vertical, each meets the later ones as in a regular projection and at different
heights at the crossings, and its crossings with later edges are at different places. -/
def RegularTail : List (Point × Point) → Prop
  | [] => True
  | e :: es => (e.1.1 ≠ e.2.1 ∨ e.1.2.1 ≠ e.2.2.1) ∧
      (∀ f ∈ es, Meets e f ∧ (Crosses e f → heightGap e f ≠ 0)) ∧
      (es.filter fun f => decide (Crosses e f)).Pairwise (CrossesApart e) ∧ RegularTail es

/-- Meeting as in a regular projection is symmetric. -/
theorem Meets.symm (h : Meets e f) : Meets f e := by
  rcases h with h | h | h | h
  · exact Or.inl (by unfold SegmentsApart at h ⊢; tauto)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr h.symm))

theorem crossingDen_swap (e f : Point × Point) : crossingDen f e = -crossingDen e f := by
  simp only [crossingDen, cross]
  ring

theorem heightGap_swap (e f : Point × Point) : heightGap f e = heightGap e f := by
  simp only [heightGap, crossingDen, crossingNum, cross]
  ring

/-- Where the heights differ, one of the edges is higher. -/
theorem isHigher_or_isHigher (h : Crosses e f) (hz : heightGap e f ≠ 0) :
    IsHigher e f ∨ IsHigher f e := by
  have h1 : IsHigher e f ↔ 0 < crossingDen e f * heightGap e f := Iff.rfl
  have h2 : IsHigher f e ↔ 0 < crossingDen f e * heightGap f e := Iff.rfl
  rw [h1, h2, crossingDen_swap e f, heightGap_swap e f, neg_mul, Left.neg_pos_iff]
  exact (lt_or_gt_of_ne (mul_ne_zero h.den_ne_zero hz)).symm

/-- Crossings are apart exactly if their parameters differ. -/
theorem crossesApart_iff (hf : Crosses e f) (hg : Crosses e g) :
    CrossesApart e f g ↔ crossingParam e f ≠ crossingParam e g := by
  rw [CrossesApart, crossingParam, crossingParam, ne_eq, ne_eq,
    div_eq_div_iff (Int.cast_ne_zero.2 hf.den_ne_zero) (Int.cast_ne_zero.2 hg.den_ne_zero)]
  exact_mod_cast Iff.rfl

/-- Two edges that cross a third in one point cross each other in that point. -/
theorem crossingParam_eq_of_eq (hvf : f.1.1 ≠ f.2.1 ∨ f.1.2.1 ≠ f.2.2.1)
    (hvg : g.1.1 ≠ g.2.1 ∨ g.1.2.1 ≠ g.2.2.1) (hm : Meets f g) (hf : Crosses e f)
    (hg : Crosses e g) (h : crossingParam e f = crossingParam e g) :
    Crosses f g ∧ crossingParam f g = crossingParam f e := by
  obtain ⟨h1, h2⟩ := hf.shadow_eq
  obtain ⟨h3, h4⟩ := hg.shadow_eq
  rw [← h] at h3 h4
  obtain ⟨h5, h6⟩ := crosses_of_shadow hvf hvg hm (Ioo_subset_Ico_self hf.symm.crossingParam_mem)
    (Ioo_subset_Ico_self hg.symm.crossingParam_mem) (h1.symm.trans h3) (h2.symm.trans h4)
  exact ⟨h5, h6.symm⟩

/-- Edges that meet as in a regular projection do not start together. -/
theorem fst_ne_of_meets (hve : e.1.1 ≠ e.2.1 ∨ e.1.2.1 ≠ e.2.2.1)
    (hvf : f.1.1 ≠ f.2.1 ∨ f.1.2.1 ≠ f.2.2.1) (hm : Meets e f) : e.1 ≠ f.1 := by
  intro h
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  obtain ⟨hc, hx⟩ := crosses_of_shadow hve hvf hm h0 h0 (by rw [h]; ring) (by rw [h]; ring)
  exact hc.crossingParam_mem.1.ne hx

namespace RegularTail

variable {L : List (Point × Point)}

theorem horizontal : ∀ {L : List (Point × Point)}, RegularTail L →
    ∀ e ∈ L, e.1.1 ≠ e.2.1 ∨ e.1.2.1 ≠ e.2.2.1
  | [], _ => by simp
  | _ :: _, h => List.forall_mem_cons.2 ⟨h.1, horizontal h.2.2.2⟩

theorem pairwise : ∀ {L : List (Point × Point)}, RegularTail L →
    L.Pairwise fun e f => Meets e f ∧ (Crosses e f → heightGap e f ≠ 0)
  | [], _ => List.Pairwise.nil
  | _ :: _, h => List.pairwise_cons.2 ⟨h.2.1, pairwise h.2.2.2⟩

/-- Two different edges meet in either order. -/
theorem meets (h : RegularTail L) (he : e ∈ L) (hf : f ∈ L) (hne : e ≠ f) :
    Meets e f ∧ (Crosses e f → heightGap e f ≠ 0) :=
  haveI : Std.Symm fun e f : Point × Point => Meets e f ∧ (Crosses e f → heightGap e f ≠ 0) :=
    ⟨fun a b h => ⟨h.1.symm, fun hc => heightGap_swap a b ▸ h.2 hc.symm⟩⟩
  h.pairwise.forall he hf hne

/-- The edges start at different vertices. -/
theorem nodup_map_fst (h : RegularTail L) : (L.map Prod.fst).Nodup :=
  List.pairwise_map.2 <| h.pairwise.imp_of_mem fun he hf hm =>
    fst_ne_of_meets (h.horizontal _ he) (h.horizontal _ hf) hm.1

/-- All crossings on one edge are at different places. -/
theorem crossesApart : ∀ {L : List (Point × Point)}, RegularTail L → ∀ e ∈ L, ∀ f ∈ L, ∀ g ∈ L,
    f ≠ g → Crosses e f → Crosses e g → CrossesApart e f g
  | [], _, _, he, _, _, _, _, _, _, _ => by simp at he
  | a :: L, h, e, he, f, hf, g, hg, hne, cf, cg => by
    have hef : e ≠ f := by rintro rfl; exact absurd cf (by simp [Crosses, cross])
    have heg : e ≠ g := by rintro rfl; exact absurd cg (by simp [Crosses, cross])
    have first : ∀ {b c}, b ∈ L → c ∈ L → b ≠ c → Crosses a b → Crosses a c →
        CrossesApart a b c := fun {b c} hb hc hbc cb cc =>
      haveI : Std.Symm (CrossesApart a) := ⟨fun _ _ h => h.symm⟩
      h.2.2.1.forall (List.mem_filter.2 ⟨hb, by simp [cb]⟩) (List.mem_filter.2 ⟨hc, by simp [cc]⟩)
        hbc
    have mem : ∀ {b}, b ∈ a :: L → b ≠ a → b ∈ L := fun {b} hb hba =>
      (List.mem_cons.1 hb).resolve_left hba
    -- the first edge of three through one point sees both crossings
    have shared : ∀ {b c}, b ∈ L → c ∈ L → b ≠ c → Crosses b a → Crosses b c →
        crossingParam b a ≠ crossingParam b c := by
      intro b c hb hc hbc ca cc heq
      obtain ⟨h1, h2⟩ := crossingParam_eq_of_eq h.1 (h.horizontal c (List.mem_cons_of_mem _ hc))
        (h.2.1 c hc).1 ca cc heq
      exact (crossesApart_iff ca.symm h1).1 (first hb hc hbc ca.symm h1) h2.symm
    rcases eq_or_ne e a with rfl | hea
    · exact first (mem hf hef.symm) (mem hg heg.symm) hne cf cg
    rcases eq_or_ne f a with rfl | hfa
    · exact (crossesApart_iff cf cg).2 (shared (mem he hea) (mem hg hne.symm) heg cf cg)
    rcases eq_or_ne g a with rfl | hga
    · exact (crossesApart_iff cf cg).2 (shared (mem he hea) (mem hf hne) hef cg cf).symm
    · exact crossesApart h.2.2.2 e (mem he hea) f (mem hf hfa) g (mem hg hga) hne cf cg

/-- **The projection is regular.** -/
theorem isGeneric {S : List (List Point)} (h : RegularTail (allEdges S)) : IsGeneric S := by
  refine ⟨h.horizontal, fun e he f hf => ?_, fun e he => ?_⟩
  · rcases eq_or_ne e f with rfl | hne
    exacts [Or.inl rfl, Or.inr (h.meets he hf hne).1]
  · refine List.Nodup.pairwise_of_forall_ne ((h.nodup_map_fst.of_map _).filter _) ?_
    intro f hf g hg hne
    simp only [List.mem_filter, decide_eq_true_iff] at hf hg
    exact h.crossesApart e he f hf.1 g hg.1 hne hf.2 hg.2

end RegularTail

/-- The end of an edge starts an edge. -/
theorem exists_edge_fst {S : List (List Point)} (he : e ∈ allEdges S) :
    ∃ g ∈ allEdges S, g.1 = e.2 := by
  obtain ⟨l, hl, hel⟩ := List.mem_flatMap.1 he
  have hm : e.2 ∈ l := List.mem_rotate.1 (List.of_mem_zip hel).2
  rw [← List.map_fst_zip (l₁ := l) (l₂ := l.rotate 1) (by simp), List.mem_map] at hm
  obtain ⟨g, hg, hge⟩ := hm
  exact ⟨g, List.mem_flatMap.2 ⟨l, hl, hg⟩, hge⟩

/-- A point of a segment between integer points. -/
theorem exists_of_mem_segment {s : ℝ} {P Q : Point} {x : R3}
    (hx : x ∈ segment ℝ (point s P) (point s Q)) :
    ∃ a ∈ Icc (0 : ℝ) 1, x 0 = s * ((1 - a) * P.1 + a * Q.1) ∧
      x 1 = s * ((1 - a) * P.2.1 + a * Q.2.1) ∧ x 2 = s * ((1 - a) * P.2.2 + a * Q.2.2) ∧
      (a = 1 → x = point s Q) := by
  obtain ⟨u, a, hu, ha, hua, rfl⟩ := hx
  obtain rfl : u = 1 - a := eq_sub_of_add_eq hua
  refine ⟨a, ⟨ha, by linarith⟩, ?_, ?_, ?_, fun h => by simp [h]⟩ <;> simp <;> ring

/-- **A regular projection with different heights at the crossings gives an embedded link.** -/
theorem embedded_of_isGeneric {n : ℕ} {s : ℝ} (hs : 0 < s) {S : List (List Point)}
    (hlen : S.length = n) (h3 : ∀ l ∈ S, 3 ≤ l.length) (hnd : S.flatten.Nodup) (hG : IsGeneric S)
    (hz : ∀ e ∈ allEdges S, ∀ f ∈ allEdges S, Crosses e f → heightGap e f ≠ 0) :
    (polyLink n s S).Embedded := by
  have hget : ∀ i : Fin n, S.getD i [] = S[(i : ℕ)]'(hlen ▸ i.isLt) := fun i =>
    List.getD_eq_getElem _ _ _
  rw [List.nodup_flatten] at hnd
  refine ⟨fun i => ?_, fun i => ?_, fun i j hij v hv hv' => ?_, fun e he e' he' hne x hx hx' => ?_⟩
  · rw [polyLink, List.length_map, hget i]
    exact h3 _ (List.getElem_mem _)
  · refine (List.nodup_map_iff (point_injective hs)).2 ?_
    rw [hget i]
    exact hnd.1 _ (List.getElem_mem _)
  · simp only [polyLink, hget, List.mem_map] at hv hv'
    obtain ⟨p, hp, rfl⟩ := hv
    obtain ⟨p', hp', he⟩ := hv'
    rw [point_injective hs he] at hp'
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · exact List.pairwise_iff_getElem.1 hnd.2 _ _ _ _ hlt hp hp'
    · exact List.pairwise_iff_getElem.1 hnd.2 _ _ _ _ hlt hp' hp
  obtain ⟨⟨P, Q⟩, hPQ, rfl⟩ := exists_of_mem_edges he
  obtain ⟨⟨P', Q'⟩, hPQ', rfl⟩ := exists_of_mem_edges he'
  obtain ⟨a, ha, a0, a1, a2, ae⟩ := exists_of_mem_segment hx
  obtain ⟨b, hb, b0, b1, b2, be⟩ := exists_of_mem_segment hx'
  have e0 := mul_left_cancel₀ hs.ne' (a0.symm.trans b0)
  have e1 := mul_left_cancel₀ hs.ne' (a1.symm.trans b1)
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  -- an end of one edge in the other is an end of that
  have ends : ∀ {p q p' q' : Point} {b : ℝ}, (p, q) ∈ allEdges S → (p', q') ∈ allEdges S →
      b ∈ Ico (0 : ℝ) 1 → (q.1 : ℝ) = (1 - b) * p'.1 + b * q'.1 →
      (q.2.1 : ℝ) = (1 - b) * p'.2.1 + b * q'.2.1 → q = p' := by
    intro p q p' q' b hp hp' hb f0 f1
    obtain ⟨g, hg, hgq⟩ := exists_edge_fst hp
    change g.1 = q at hgq
    rcases hG.2.1 g hg _ hp' with h | h
    · exact hgq ▸ (congrArg Prod.fst h).symm
    obtain ⟨hc, hx0⟩ := crosses_of_shadow (hG.1 g hg) (hG.1 _ hp') h h0 hb
      (by rw [hgq]; linear_combination f0) (by rw [hgq]; linear_combination f1)
    exact absurd hx0 hc.crossingParam_mem.1.ne
  rcases eq_or_lt_of_le ha.2 with rfl | ha1
  · refine ⟨Or.inr (ae rfl), ?_⟩
    rcases eq_or_lt_of_le hb.2 with rfl | hb1
    · exact Or.inr (be rfl)
    · left
      rw [ae rfl, ends hPQ hPQ' ⟨hb.1, hb1⟩ (by linear_combination e0) (by linear_combination e1)]
  rcases eq_or_lt_of_le hb.2 with rfl | hb1
  · refine ⟨Or.inl ?_, Or.inr (be rfl)⟩
    rw [be rfl, ends hPQ' hPQ ⟨ha.1, ha1⟩ (by linear_combination -e0) (by linear_combination -e1)]
  rcases hG.2.1 _ hPQ _ hPQ' with h | h
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact absurd rfl hne
  obtain ⟨hc, rfl⟩ :=
    crosses_of_shadow (hG.1 _ hPQ) (hG.1 _ hPQ') h ⟨ha.1, ha1⟩ ⟨hb.1, hb1⟩ e0 e1
  obtain ⟨-, rfl⟩ := crosses_of_shadow (hG.1 _ hPQ') (hG.1 _ hPQ) h.symm ⟨hb.1, hb1⟩
    ⟨ha.1, ha1⟩ e0.symm e1.symm
  have e2 := mul_left_cancel₀ hs.ne' (a2.symm.trans b2)
  rcases isHigher_or_isHigher hc (hz _ hPQ _ hPQ' hc) with hh | hh
  · exact absurd e2 (hc.lt_iff_isHigher.2 hh).ne'
  · exact absurd e2 (hc.symm.lt_iff_isHigher.2 hh).ne

/-- **The link of the polygons is embedded.** -/
theorem RegularTail.embedded {n : ℕ} {s : ℝ} (hs : 0 < s) {S : List (List Point)}
    (hlen : S.length = n) (h3 : ∀ l ∈ S, 3 ≤ l.length) (h : RegularTail (allEdges S)) :
    (polyLink n s S).Embedded := by
  refine embedded_of_isGeneric hs hlen h3 ?_ h.isGeneric fun e he f hf hc => ?_
  · have hfst : (allEdges S).map Prod.fst = S.flatten := by
      simp [allEdges, edgesOf, List.map_flatMap, List.map_fst_zip, List.flatMap_id']
    exact hfst ▸ h.nodup_map_fst
  · refine (h.meets he hf ?_).2 hc
    rintro rfl
    simp [Crosses, cross] at hc

end Knot.PolygonChain
