import Canon.Bridge.Proofs.Knot.Movie.PlaceSets
import Canon.Bridge.Proofs.Knot.Movie.PlacesOver

/-!
# The edges that miss a region

An edge of one of two drawings that agree off a closed region, if it misses the region, has the
points of an edge of the other, which misses it as well, and different edges have different ones.

## Main results

* `Canon.LinkDiagram.Drawing.AgreesOff.exists_missing_edge`.
-/

noncomputable section

open Set

namespace Canon.LinkDiagram.Drawing

variable {D D' : LinkDiagram} {L L' : Link} {V : D.Drawing L} {V' : D'.Drawing L'}
  {Q : Set (ℝ × ℝ)}

/-- A parameter over a crossing is a double point. -/
theorem isDoublePoint_of_shadow_eq_crossingPoint (V : D.Drawing L) {i : Fin L.numComponents}
    {u : ℝ} {c : Fin D.numCrossings} (h : L.shadow i u = V.crossingPoint c) :
    L.IsDoublePoint (i, u) := by
  by_cases hc : L.curve i u = L.curve (V.strand (c, true)).1 (V.strand (c, true)).2
  · exact V.isDoublePoint_of_curve_eq (z := (c, true)) hc
  refine ⟨V.strand (c, true), ((V.mem_range _).1 ⟨_, rfl⟩).1, fun ⟨e, k, hk⟩ => hc ?_, h.symm⟩
  change u = (V.strand (c, true)).2 + k at hk
  change (V.strand (c, true)).1 = i at e
  rw [hk, L.curve_add_int, e]

/-- An edge that misses the region has the points of an edge of the agreeing drawing, which
misses it too. -/
theorem AgreesOff.exists_missing_edge (h : V.AgreesOff V' Q) (hQ : IsClosed Q)
    {z : Fin D'.numCrossings × Bool}
    (hz : ¬ V'.MeetsOver Q (.inl (z.1, D'.outSlot z.1 z.2))) :
    ∃ w : Fin D.numCrossings × Bool, ¬ V.MeetsOver Q (.inl (w.1, D.outSlot w.1 w.2)) ∧
      ∀ q, V.LiesOn (.inl (w.1, D.outSlot w.1 w.2)) q →
        ∃ q', V'.LiesOn (.inl (z.1, D'.outSlot z.1 z.2)) q' ∧
          L'.curve q'.1 q'.2 = L.curve q.1 q.2 := by
  obtain ⟨z', t, hE⟩ := V'.exists_isEdge z
  set i' := (V'.strand z).1
  set s := (V'.strand z).2
  set P := L'.curve i' '' Ioo s t
  have hoff : ∀ u ∈ Ioo s t, L'.shadow i' u ∉ Q := fun u hu hQu =>
    hz ⟨(i', u), hE.liesOn hu, hQu⟩
  have hsub : P ⊆ L.image := by
    rintro _ ⟨u, hu, rfl⟩
    exact (h.same _ (hoff u hu)).2 (mem_iUnion.2 ⟨i', u, rfl⟩)
  have hnd : ∀ i u, L.curve i u ∈ P → ¬ L.IsDoublePoint (i, u) := by
    rintro i u ⟨v, hv, he⟩ hd
    obtain ⟨c, hc⟩ := V.exists_crossingPoint_of_isDoublePoint hd
    obtain ⟨c', hc'⟩ := h.crossing' c
    refine hE.clear v hv (V'.isDoublePoint_of_shadow_eq_crossingPoint (c := c') ?_)
    rw [hc', hc]
    simp only [Link.shadow, he]
  obtain ⟨r, hr⟩ := V.exists_liesOn_of_isPreconnected
    (isPreconnected_Ioo.image _ (L'.smooth i').continuous.continuousOn)
    ((nonempty_Ioo.2 hE.lt).image _) hsub hnd
  obtain ⟨u₀, hu₀⟩ := nonempty_Ioo.2 hE.lt
  obtain ⟨i, u, hiu⟩ := mem_iUnion.1 (hsub ⟨u₀, hu₀, rfl⟩)
  have hru := hr i u (hiu ▸ ⟨u₀, hu₀, rfl⟩)
  rcases r with y | k
  swap
  · exact absurd (h.meetsOver_edge (k := k) (t := u) (hE.liesOn hu₀)
      (hiu.symm.trans (by rw [show i = (V.freeCircle k).1 from hru]))) hz
  obtain ⟨c, b, hy⟩ := exists_outSlot_samePlace (D := D) y
  set w : Fin D.numCrossings × Bool := (c, b)
  obtain ⟨w', a, e, hW, hua⟩ := V.exists_isEdge_of_liesOn (V.liesOn_samePlace hy hru)
  have hWP : ∀ v ∈ Ioo a e, L.curve i v ∈ P := by
    set CP := L'.curve i' '' Icc s t
    have hCP : IsClosed CP := (isCompact_Icc.image (L'.smooth _).continuous).isClosed
    choose e' f hF using fun z => V'.exists_isEdge z
    set B := {x : EuclideanSpace ℝ (Fin 3) | (x 0, x 1) ∈ Q} ∪
      ((⋃ y ∈ {y | y ≠ z}, L'.curve (V'.strand y).1 '' Icc (V'.strand y).2 (f y)) ∪
        ⋃ k, range (L'.curve (V'.freeCircle k).1))
    have hB : IsClosed B := (hQ.preimage (by fun_prop)).union
      (((Set.toFinite _).isClosed_biUnion fun y _ =>
        (isCompact_Icc.image (L'.smooth _).continuous).isClosed).union
        (isClosed_iUnion_of_finite fun k => by
          rw [← (L'.periodic _).image_Icc one_pos 0]
          exact (isCompact_Icc.image (L'.smooth _).continuous).isClosed))
    have hnd' : ∀ v ∈ Ioo a e, L.shadow i v ∉ Q → ∀ j m, L'.curve j m = L.curve i v →
        ¬ L'.IsDoublePoint (j, m) := fun v hv _ j m hjm hd => by
      obtain ⟨c', hc'⟩ := V'.exists_crossingPoint_of_isDoublePoint hd
      obtain ⟨c, hc⟩ := h.crossing c'
      refine hW.clear v hv (V.isDoublePoint_of_shadow_eq_crossingPoint (c := c) ?_)
      rw [hc, hc']
      simp only [Link.shadow, hjm]
    have hcov : L.curve i '' Ioo a e ⊆ CP ∪ B := by
      rintro _ ⟨v, hv, rfl⟩
      by_cases hvQ : L.shadow i v ∈ Q
      · exact .inr (.inl hvQ)
      obtain ⟨j, m, hjm⟩ := mem_iUnion.1 ((h.same _ hvQ).1 (mem_iUnion.2 ⟨i, v, rfl⟩))
      rcases V'.exists_piece (hnd' v hv hvQ j m hjm) with ⟨y, y', p, q, hY, hm⟩ | ⟨k, hk⟩
      · obtain ⟨ej, -, n, hn, hn'⟩ := (hF y).exists_shift hY
        have hin : L.curve i v ∈ L'.curve (V'.strand y).1 '' Icc (V'.strand y).2 (f y) := by
          refine ⟨m - n, ⟨by linarith [hm.1], by linarith [hm.2]⟩, ?_⟩
          subst ej
          rw [← hjm]
          conv_rhs => rw [← sub_add_cancel m (n : ℝ), L'.curve_add_int]
        by_cases hyz : y = z
        · subst hyz
          obtain ⟨-, -, n', hn₀, hn₁⟩ := hE.exists_shift hY
          refine .inl ⟨m - n', ⟨by linarith [hm.1], by linarith [hm.2]⟩, ?_⟩
          subst ej
          rw [← hjm]
          conv_rhs => rw [← sub_add_cancel m (n' : ℝ), L'.curve_add_int]
        · exact .inr (.inr (.inl (mem_iUnion₂.2 ⟨y, hyz, hin⟩)))
      · exact .inr (.inr (.inr (mem_iUnion.2 ⟨k, hk ▸ ⟨m, hjm⟩⟩)))
    intro v hv
    by_contra hvP
    have hinner : ∀ x ∈ CP, x ∈ L.curve i '' Ioo a e → x ∈ P := by
      rintro x ⟨m, hm, rfl⟩ ⟨v', hv', he⟩
      refine ⟨m, ⟨hm.1.lt_of_ne fun em => ?_, hm.2.lt_of_ne fun em => ?_⟩, rfl⟩
      all_goals
        have hd : L'.IsDoublePoint (i', m) := by
          first
            | exact em ▸ V'.isDoublePoint_of_curve_eq hE.start
            | exact em ▸ V'.isDoublePoint_of_curve_eq hE.finish
        obtain ⟨c', hc'⟩ := V'.exists_crossingPoint_of_isDoublePoint hd
        obtain ⟨c, hc⟩ := h.crossing c'
        refine hW.clear v' hv' (V.isDoublePoint_of_shadow_eq_crossingPoint (c := c) ?_)
        rw [hc, hc']
        simp only [Link.shadow, he]
    have hu₁ : L.curve i u ∈ CP := hiu ▸ ⟨u₀, Ioo_subset_Icc_self hu₀, rfl⟩
    rcases hcov ⟨v, hv, rfl⟩ with hv' | hv'
    · exact hvP (hinner _ hv' ⟨v, hv, rfl⟩)
    obtain ⟨x, hx, hxC, hxB⟩ := isPreconnected_closed_iff.1
      (isPreconnected_Ioo.image _ (L.smooth i).continuous.continuousOn) CP B hCP hB hcov
      ⟨_, ⟨u, hua, rfl⟩, hu₁⟩ ⟨_, ⟨v, hv, rfl⟩, hv'⟩
    obtain ⟨m, hm, rfl⟩ := hinner x hxC hx
    rcases hxB with hxQ | hxE | hxk
    · exact hoff m hm hxQ
    · obtain ⟨y, hyz, p, hp, he⟩ := mem_iUnion₂.1 hxE
      rcases hp.1.eq_or_lt with ep | hp₁
      · refine hE.clear m hm (V'.isDoublePoint_of_curve_eq (z := y) ?_)
        rw [← he, ← ep]
      rcases hp.2.eq_or_lt with ep | hp₂
      · refine hE.clear m hm (V'.isDoublePoint_of_curve_eq (z := e' y) ?_)
        rw [← he, ep, (hF y).finish]
      · exact hyz ((hE.strand_eq (hF y) hm ⟨hp₁, hp₂⟩ he.symm).1.symm)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hxk
      exact hE.not_mem_free m k hk
  have hall : ∀ q, V.LiesOn (.inl (c, D.outSlot c b)) q → L.curve q.1 q.2 ∈ P := by
    intro q hq
    obtain ⟨w'', a', e₁, hW', hqa⟩ := V.exists_isEdge_of_liesOn hq
    obtain ⟨hW0, t₀, hW₀⟩ := V.exists_isEdge (c, b)
    obtain ⟨ei, -, k, hk, hk'⟩ := hW.exists_shift hW'
    have := hWP (q.2 - k) ⟨by linarith [hqa.1], by linarith [hqa.2]⟩
    rw [sub_eq_add_neg, ← Int.cast_neg, L.curve_add_int] at this
    rwa [show q.1 = i from ei]
  refine ⟨w, fun ⟨q, hq, hqQ⟩ => ?_, fun q hq => ?_⟩
  · obtain ⟨m, hm, he⟩ := hall q hq
    exact hoff m hm (by simpa [Link.shadow, he] using hqQ)
  · obtain ⟨m, hm, he⟩ := hall q hq
    exact ⟨(i', m), hE.liesOn hm, he⟩

end Canon.LinkDiagram.Drawing

end
