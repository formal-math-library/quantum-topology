import Canon.Bridge.Proofs.Knot.Movie.MissingEdges

/-!
# Places that two agreeing drawings share

Two drawings whose links have the same points off a closed region, and whose crossings are drawn
at the same places, agree off the region: their free circles that miss it are the same, and so are
their edges that miss it, point by point.

## Main results

* `Canon.LinkDiagram.Drawing.AgreesOff.of_same`;
* `Canon.LinkDiagram.Drawing.AgreesOff.exists_twin`;
* `Canon.LinkDiagram.Drawing.AgreesOff.meetsOver_of_two_places`: a place over the larger of two
  regions is over the smaller one, if the larger has at most two places in each drawing and the
  smaller two in one of them.
-/

noncomputable section

open Set

namespace Canon.LinkDiagram.Drawing

variable {D D' : LinkDiagram} {L L' : Link} {V : D.Drawing L} {V' : D'.Drawing L'}
  {Q : Set (ℝ × ℝ)}

/-- A parameter at the point of one on an edge or free circle is on it too. -/
theorem liesOn_of_curve_eq {r : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles}
    {p q : Fin L.numComponents × ℝ} (hp : V.LiesOn r p)
    (he : L.curve p.1 p.2 = L.curve q.1 q.2) : V.LiesOn r q := by
  obtain ⟨i, t⟩ := p
  obtain ⟨j, u⟩ := q
  obtain ⟨rfl, m, rfl⟩ := L.eq_imp _ _ _ _ he
  rcases r with x | k
  · obtain ⟨h₁, δ, hδ, ⟨k, hk⟩, hclear⟩ := hp
    refine ⟨h₁, δ, hδ, ⟨k + m, ?_⟩, hclear⟩
    simp only [Int.cast_add] at hk ⊢
    rw [hk]
    ring
  · exact hp

/-- A free circle of the second drawing that misses the region has the points of one of the
first that misses it. -/
theorem exists_freeCircle_of_same (hQ : IsClosed Q)
    (hsame : ∀ x : EuclideanSpace ℝ (Fin 3), (x 0, x 1) ∉ Q → (x ∈ L.image ↔ x ∈ L'.image))
    (hcr : ∀ c, ∃ c', V'.crossingPoint c' = V.crossingPoint c) {l : Fin D'.numFreeCircles}
    (hl : ¬ V'.MeetsOver Q (.inr l)) :
    ∃ k, ¬ V.MeetsOver Q (.inr k) ∧
      range (L'.curve (V'.freeCircle l).1) = range (L.curve (V.freeCircle k).1) := by
  set K := range (L'.curve (V'.freeCircle l).1)
  have hoff : ∀ x ∈ K, (x 0, x 1) ∉ Q := by
    rintro _ ⟨t, rfl⟩ hx
    exact hl ⟨((V'.freeCircle l).1, t), rfl, hx⟩
  have hclosed : ∀ m, IsClosed (range (L'.curve m)) := fun m => by
    rw [← (L'.periodic m).image_Icc one_pos 0]
    exact (isCompact_Icc.image (L'.smooth m).continuous).isClosed
  obtain ⟨i, hi⟩ := L.exists_subset_range (A := K)
    (isPreconnected_range (L'.smooth _).continuous) (range_nonempty _)
    fun x hx => (hsame x (hoff x hx)).2 (mem_iUnion.2 ⟨_, hx⟩)
  set B := {x : EuclideanSpace ℝ (Fin 3) | (x 0, x 1) ∈ Q} ∪
    ⋃ m ∈ {m | m ≠ (V'.freeCircle l).1}, range (L'.curve m)
  have hB : IsClosed B := (hQ.preimage (by fun_prop)).union
    ((Set.toFinite _).isClosed_biUnion fun m _ => hclosed m)
  have hcover : range (L.curve i) ⊆ K ∪ B := by
    rintro _ ⟨u, rfl⟩
    by_cases hu : L.shadow i u ∈ Q
    · exact .inr (.inl hu)
    obtain ⟨m, v, hv⟩ := mem_iUnion.1 ((hsame _ hu).1 (mem_iUnion.2 ⟨i, u, rfl⟩))
    by_cases hm : m = (V'.freeCircle l).1
    · exact .inl ⟨v, hm ▸ hv⟩
    · exact .inr (.inr (mem_iUnion₂.2 ⟨m, hm, v, hv⟩))
  have heq : K = range (L.curve i) := by
    refine hi.antisymm fun x hx => (hcover hx).resolve_right fun hxB => ?_
    obtain ⟨y, -, hy, hyB⟩ := isPreconnected_closed_iff.1
      (isPreconnected_range (L.smooth i).continuous) K B (hclosed _) hB hcover
      ((range_nonempty _).mono fun z hz => ⟨hi hz, hz⟩) ⟨x, hx, hxB⟩
    rcases hyB with hyQ | hym
    · exact hoff y hy hyQ
    · obtain ⟨m, hm, v, hv⟩ := mem_iUnion₂.1 hym
      obtain ⟨u, hu⟩ := hy
      exact hm (L'.eq_imp _ _ _ _ (hu.trans hv.symm)).1.symm
  have hfree : ∀ z, (V.strand z).1 ≠ i := by
    rintro ⟨c, b⟩ e
    obtain ⟨u, hu⟩ := heq.superset ⟨(V.strand (c, b)).2, congrArg (L.curve · _) e.symm⟩
    obtain ⟨c', hc'⟩ := hcr c
    refine V'.shadow_freeCircle_ne_crossingPoint l u c' ?_
    rw [hc']
    have hs : L'.shadow (V'.freeCircle l).1 u = L.shadow (V.strand (c, b)).1 (V.strand (c, b)).2 :=
      congrArg (fun x : EuclideanSpace ℝ (Fin 3) => (x 0, x 1)) hu
    rw [hs]
    cases b
    · exact (V.meets c).symm
    · rfl
  obtain ⟨k, hk⟩ := V.freeCircle.surjective ⟨i, hfree⟩
  have hki : (V.freeCircle k).1 = i := by rw [hk]
  refine ⟨k, fun ⟨q, hq, hqQ⟩ => hoff (L.curve q.1 q.2) (heq ▸ ⟨q.2, ?_⟩) hqQ, hki ▸ heq⟩
  rw [show q.1 = (V.freeCircle k).1 from hq, hki]

/-- Drawings of links with the same points off a closed region and with the crossings at the same
places agree off the region. -/
theorem AgreesOff.of_same (hQ : IsClosed Q)
    (hsame : ∀ x : EuclideanSpace ℝ (Fin 3), (x 0, x 1) ∉ Q → (x ∈ L.image ↔ x ∈ L'.image))
    (hcr : ∀ c', ∃ c, V.crossingPoint c = V'.crossingPoint c')
    (hcr' : ∀ c, ∃ c', V'.crossingPoint c' = V.crossingPoint c) : V.AgreesOff V' Q :=
  ⟨hsame, hcr, hcr', fun _ hl => exists_freeCircle_of_same hQ hsame hcr' hl,
    fun _ hk => exists_freeCircle_of_same hQ (fun x hx => (hsame x hx).symm) hcr hk⟩

/-- An edge or free circle that misses the region is, point by point, one of the agreeing
drawing, which misses it too. -/
theorem AgreesOff.exists_twin (h : V.AgreesOff V' Q) (hQ : IsClosed Q)
    {p : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles} (hp : ¬ V.MeetsOver Q p) :
    ∃ p', ¬ V'.MeetsOver Q p' ∧ ∀ q, V.LiesOn p q →
      ∃ q', V'.LiesOn p' q' ∧ L'.curve q'.1 q'.2 = L.curve q.1 q.2 := by
  rcases p with y | k
  · obtain ⟨c, b, hy⟩ := exists_outSlot_samePlace (D := D) y
    have hz : ¬ V.MeetsOver Q (.inl (c, D.outSlot c b)) := fun ⟨q, hq, hqQ⟩ =>
      hp ⟨q, V.liesOn_samePlace hy.symm hq, hqQ⟩
    obtain ⟨w, hw, hwz⟩ := h.symm.exists_missing_edge hQ (z := (c, b)) hz
    obtain ⟨v, -, hvw⟩ := h.exists_missing_edge hQ hw
    obtain ⟨z', t, hE⟩ := V.exists_isEdge v
    obtain ⟨u, hu⟩ := nonempty_Ioo.2 hE.lt
    obtain ⟨q₁, hq₁, e₁⟩ := hvw _ (hE.liesOn hu)
    obtain ⟨q₂, hq₂, e₂⟩ := hwz q₁ hq₁
    have hsp := V.samePlace_of_liesOn (liesOn_of_curve_eq hq₂ (e₂.trans e₁)) (hE.liesOn hu)
    exact ⟨_, hw, fun q hq => hvw q (V.liesOn_samePlace hsp (V.liesOn_samePlace hy hq))⟩
  · obtain ⟨l, hl, he⟩ := h.circle' k hp
    refine ⟨.inr l, hl, fun q hq => ?_⟩
    obtain ⟨u, hu⟩ := he.subset ⟨q.2, congrArg (L.curve · q.2) (show q.1 = _ from hq).symm⟩
    exact ⟨((V'.freeCircle l).1, u), rfl, hu⟩

/-- Among three places that are each one of at most two, two are one place. -/
theorem exists_samePlace_of_card_le_two
    {R : Finset ((Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles)} (hR : R.card ≤ 2)
    {a b c : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles}
    (ha : ∃ r ∈ R, D.SamePlace r a) (hb : ∃ r ∈ R, D.SamePlace r b)
    (hc : ∃ r ∈ R, D.SamePlace r c) :
    D.SamePlace a b ∨ D.SamePlace a c ∨ D.SamePlace b c := by
  classical
  obtain ⟨r, hr, hra⟩ := ha
  obtain ⟨s, hs, hsb⟩ := hb
  obtain ⟨t, ht, htc⟩ := hc
  by_contra hne
  push Not at hne
  have h₁ : r ≠ s := fun e => hne.1 (hra.symm.trans (e ▸ hsb))
  have h₂ : r ≠ t := fun e => hne.2.1 (hra.symm.trans (e ▸ htc))
  have h₃ : s ≠ t := fun e => hne.2.2 (hsb.symm.trans (e ▸ htc))
  have := Finset.card_le_card (s := {r, s, t}) (t := R)
    (by simp [Finset.subset_iff, hr, hs, ht])
  rw [Finset.card_eq_three.2 ⟨r, s, t, h₁, h₂, h₃, rfl⟩] at this
  omega

/-- A name of a place with a point over a region has one. -/
theorem MeetsOver.congr {a b : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles}
    (h : V.MeetsOver Q a) (hab : D.SamePlace a b) : V.MeetsOver Q b :=
  let ⟨q, hq, hqQ⟩ := h
  ⟨q, V.liesOn_samePlace hab hq, hqQ⟩

/-- Where agreeing drawings have each at most two places over a region, and one of them two over
a smaller region off which they agree, a place over the larger one is over the smaller one. -/
theorem AgreesOff.meetsOver_of_two_places {A : Set (ℝ × ℝ)} (h : V.AgreesOff V' Q)
    (hQ : IsClosed Q) (hsub : Q ⊆ A)
    (hV : ∃ R : Finset ((Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles),
      R.card ≤ 2 ∧ ∀ p, V.MeetsOver A p → ∃ r ∈ R, D.SamePlace r p)
    (hV' : ∃ R : Finset ((Fin D'.numCrossings × Fin 4) ⊕ Fin D'.numFreeCircles),
      R.card ≤ 2 ∧ ∀ p, V'.MeetsOver A p → ∃ r ∈ R, D'.SamePlace r p)
    {a a' : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles}
    {c c' : (Fin D'.numCrossings × Fin 4) ⊕ Fin D'.numFreeCircles}
    (ha : V.MeetsOver Q a) (ha' : V.MeetsOver Q a') (hc : V'.MeetsOver Q c)
    (hc' : V'.MeetsOver Q c') (hne : ¬ D.SamePlace a a' ∨ ¬ D'.SamePlace c c')
    {p : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles} (hp : V.MeetsOver A p) :
    V.MeetsOver Q p := by
  by_contra hn
  obtain ⟨p', hp', htwin⟩ := h.exists_twin hQ hn
  obtain ⟨q, hq, hqA⟩ := id hp
  obtain ⟨q', hq', he⟩ := htwin q hq
  have hpA' : V'.MeetsOver A p' := ⟨q', hq', by simpa [Link.shadow, he] using hqA⟩
  obtain ⟨R, hR, hcov⟩ := hV
  obtain ⟨R', hR', hcov'⟩ := hV'
  rcases hne with hne | hne
  · rcases exists_samePlace_of_card_le_two hR (hcov a (ha.imp fun _ => And.imp_right (hsub ·)))
      (hcov a' (ha'.imp fun _ => And.imp_right (hsub ·))) (hcov p hp) with e | e | e
    exacts [hne e, hn (ha.congr e), hn (ha'.congr e)]
  · rcases exists_samePlace_of_card_le_two hR' (hcov' c (hc.imp fun _ => And.imp_right (hsub ·)))
      (hcov' c' (hc'.imp fun _ => And.imp_right (hsub ·))) (hcov' p' hpA') with e | e | e
    exacts [hne e, hp' (hc.congr e), hp' (hc'.congr e)]

end Canon.LinkDiagram.Drawing

end
