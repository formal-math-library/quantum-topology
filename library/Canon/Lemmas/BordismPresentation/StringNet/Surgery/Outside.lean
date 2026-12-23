/-
The pieces of the edges outside a piece of a disc.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Local.DiscOpen
import Canon.Lemmas.BordismPresentation.StringNet.Value.Invariants

/-!
# The part of a graph outside a piece

When a graph meets the frontier of a piece of a disc crosswise at finitely many legs, its edges
fall into finitely many intervals outside the piece.  The legs correspond to the ends of these
intervals which are not ends of edges, the sign of a leg saying whether it is a start or a stop.

## Main definitions

* `BordismPresentation.StringNets.IsOutside`: an interval of an edge between breaks, outside.

## Main results

* `BordismPresentation.StringNets.exists_outside_of_leg`,
  `BordismPresentation.StringNets.exists_leg_of_outside`: legs and ends correspond.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology CategoryTheory MonoidalCategory
open BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s}

/-- The times at which an edge is on the frontier of the piece, and the two ends. -/
def breaks (G : GraphData C S) (h : ℂ → S) (Q : Set ℂ) (e : Fin G.numEdges) : Set ℝ :=
  {0, 1} ∪ {t ∈ Ioo (0 : ℝ) 1 | G.edge e t ∈ h '' frontier Q}

/-- An interval of an edge from one break to the next, outside the piece. -/
def IsOutside (G : GraphData C S) (h : ℂ → S) (Q : Set ℂ) (p : Fin G.numEdges × ℝ × ℝ) : Prop :=
  p.2.1 ∈ breaks G h Q p.1 ∧ p.2.2 ∈ breaks G h Q p.1 ∧ p.2.1 < p.2.2 ∧
    ∀ x ∈ Ioo p.2.1 p.2.2, x ∉ breaks G h Q p.1 ∧ G.edge p.1 x ∉ h '' Q

/-- The start or the stop of an interval. -/
abbrev endTime {n : ℕ} (p : Fin n × ℝ × ℝ) (b : Bool) : ℝ :=
  cond b p.2.1 p.2.2

/-- The breaks are times of the edge. -/
theorem breaks_subset (G : GraphData C S) (h : ℂ → S) (Q : Set ℂ) (e : Fin G.numEdges) :
    breaks G h Q e ⊆ Icc 0 1 := by
  rintro x ((rfl | rfl) | ⟨hx, -⟩)
  exacts [left_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one, Ioo_subset_Icc_self hx]

/-- A break which is not an end of the edge is on the frontier. -/
theorem mem_of_mem_breaks {G : GraphData C S} {h : ℂ → S} {Q : Set ℂ} {e : Fin G.numEdges}
    {t : ℝ} (ht : t ∈ breaks G h Q e) (ht' : t ∈ Ioo (0 : ℝ) 1) :
    G.edge e t ∈ h '' frontier Q := by
  rcases ht with (rfl | rfl) | ⟨-, ht⟩
  exacts [absurd ht'.1 (lt_irrefl _), absurd ht'.2 (lt_irrefl _), ht]

/-- Two overlapping intervals of one edge are equal. -/
theorem IsOutside.eq_of_lt {G : GraphData C S} {h : ℂ → S} {Q : Set ℂ}
    {p p' : Fin G.numEdges × ℝ × ℝ} (hp : IsOutside G h Q p) (hp' : IsOutside G h Q p')
    (he : p.1 = p'.1) {x : ℝ} (hx : x ∈ Ioo p.2.1 p.2.2) (hx' : x ∈ Ioo p'.2.1 p'.2.2) :
    p = p' := by
  obtain ⟨e, a, b⟩ := p
  obtain ⟨e', a', b'⟩ := p'
  obtain ⟨ha, hb, -, hno⟩ := hp
  obtain ⟨ha', hb', -, hno'⟩ := hp'
  simp only at *
  subst he
  have h1 : a = a' := by
    rcases lt_trichotomy a a' with h | h | h
    · exact absurd ha' (hno a' ⟨h, hx'.1.trans hx.2⟩).1
    · exact h
    · exact absurd ha (hno' a ⟨h, hx.1.trans hx'.2⟩).1
  have h2 : b = b' := by
    rcases lt_trichotomy b b' with h | h | h
    · exact absurd hb (hno' b ⟨hx'.1.trans hx.2, h⟩).1
    · exact h
    · exact absurd hb' (hno b' ⟨hx.1.trans hx'.2, h⟩).1
  rw [h1, h2]

/-- Two intervals of one edge with the same start, or the same stop, are equal. -/
theorem IsOutside.eq_of_endTime {G : GraphData C S} {h : ℂ → S} {Q : Set ℂ}
    {p p' : Fin G.numEdges × ℝ × ℝ} (hp : IsOutside G h Q p) (hp' : IsOutside G h Q p')
    (he : p.1 = p'.1) {b : Bool} (hb : endTime p b = endTime p' b) : p = p' := by
  obtain ⟨-, -, hlt, -⟩ := id hp
  obtain ⟨-, -, hlt', -⟩ := id hp'
  cases b <;> simp only [endTime, cond_false, cond_true] at hb
  · obtain ⟨x, hx, hxc⟩ := exists_between (max_lt hlt (hb ▸ hlt' : p'.2.1 < p.2.2))
    exact hp.eq_of_lt hp' he ⟨(le_max_left _ _).trans_lt hx, hxc⟩
      ⟨(le_max_right _ _).trans_lt hx, hb ▸ hxc⟩
  · obtain ⟨x, hxa, hx⟩ := exists_between (lt_min hlt (hb ▸ hlt' : p.2.1 < p'.2.2))
    exact hp.eq_of_lt hp' he ⟨hxa, hx.trans_le (min_le_left _ _)⟩
      ⟨hb ▸ hxa, hx.trans_le (min_le_right _ _)⟩

variable [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}
  {G : ColouredGraph C σ U} {Q : Set ℂ} {L : List (Leg C)}

omit [T2Space S] in
/-- An edge has finitely many breaks. -/
theorem finite_breaks (hP : HasLegs G.toGraphData h Q L) (e : Fin G.numEdges) :
    (breaks G.toGraphData h Q e).Finite := by
  refine (toFinite {(0 : ℝ), 1}).union ?_
  refine Finite.of_finite_image ((L.finite_toSet.image fun a => h a.point).subset ?_)
    ((G.edge_injOn e).mono fun t ht => ht.1)
  rintro _ ⟨t, ⟨ht, w, hw, hwt⟩, rfl⟩
  obtain ⟨a, ha, rfl⟩ := hP.exists_leg w hw
    (hwt ▸ .inr (mem_iUnion.2 ⟨e, mem_image_of_mem _ (Ioo_subset_Icc_self ht)⟩))
  exact ⟨a, ha, hwt⟩

omit [T2Space S] in
/-- There are finitely many intervals outside. -/
theorem finite_outside (hP : HasLegs G.toGraphData h Q L) :
    Finite {p // IsOutside G.toGraphData h Q p} := by
  refine Set.Finite.to_subtype (s := {p | IsOutside G.toGraphData h Q p}) ((finite_iUnion fun e =>
    (finite_singleton e).prod ((finite_breaks hP e).prod (finite_breaks hP e))).subset ?_)
  rintro ⟨e, a, b⟩ hp
  exact mem_iUnion.2 ⟨e, rfl, hp.1, hp.2.1⟩

variable (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
include hd hQ

omit [T2Space S] in
/-- The inside of the piece is open in the surface. -/
theorem isOpen_image_interior : IsOpen (h '' interior Q) :=
  isOpen_image_disc hd isOpen_interior hQ.interior_subset_openUnitSquare

/-- A stretch of an edge without breaks lies outside if one of its points does. -/
theorem forall_notMem {e : Fin G.numEdges} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hno : ∀ x ∈ Ioo a b, x ∉ breaks G.toGraphData h Q e) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo a b)
    (hout : G.edge e x₀ ∉ h '' Q) : ∀ x ∈ Ioo a b, G.edge e x ∉ h '' Q := by
  have hK : IsClosed (h '' Q) :=
    (hQ.isCompact.image_of_continuousOn ((continuousOn_disc hd).mono hQ.subset)).isClosed
  have hc : ContinuousOn (G.edge e) (Ioo a b) := (continuousOn_graph_edge G e).mono fun x hx =>
    ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩
  have ho₁ := hc.isOpen_inter_preimage isOpen_Ioo (isOpen_image_interior hd hQ)
  have ho₂ := hc.isOpen_inter_preimage isOpen_Ioo hK.isOpen_compl
  intro x hx
  refine (isPreconnected_Ioo.subset_left_of_subset_union ho₂ ho₁ ?_ ?_ ⟨x₀, hx₀, hx₀, hout⟩ hx).2
  · exact disjoint_left.2 fun y hy hy' => hy.2 (image_mono interior_subset hy'.2)
  · intro y hy
    by_cases hyQ : G.edge e y ∈ h '' Q
    · obtain ⟨w, hw, hwy⟩ := hyQ
      refine .inr ⟨hy, w, ?_, hwy⟩
      by_contra hwi
      exact hno y hy (.inr ⟨⟨ha.trans_lt hy.1, hy.2.trans_le hb⟩, w,
        ⟨subset_closure hw, hwi⟩, hwy⟩)
    · exact .inl ⟨hy, hyQ⟩

/-- An interval outside through a time just after a break. -/
theorem exists_outside_start (hP : HasLegs G.toGraphData h Q L) {e : Fin G.numEdges} {t : ℝ}
    (ht : t ∈ breaks G.toGraphData h Q e) (ht1 : t < 1)
    (hev : ∀ᶠ x in 𝓝[>] t, G.edge e x ∉ h '' Q) :
    ∃ b, IsOutside G.toGraphData h Q (e, t, b) := by
  obtain ⟨b, ⟨hb, htb⟩, hmin⟩ := exists_min_image {x ∈ breaks G.toGraphData h Q e | t < x}
    (fun x => x) ((finite_breaks hP e).subset fun x hx => hx.1) ⟨1, .inl (.inr rfl), ht1⟩
  obtain ⟨x, hx, hxI⟩ := (hev.and (Ioo_mem_nhdsGT htb)).exists
  have hno : ∀ y ∈ Ioo t b, y ∉ breaks G.toGraphData h Q e := fun y hy hyb =>
    (hmin y ⟨hyb, hy.1⟩).not_gt hy.2
  exact ⟨b, ht, hb, htb, fun y hy => ⟨hno y hy, forall_notMem hd hQ
    (breaks_subset _ _ _ _ ht).1 (breaks_subset _ _ _ _ hb).2 hno hxI hx y hy⟩⟩

/-- An interval outside through a time just before a break. -/
theorem exists_outside_stop (hP : HasLegs G.toGraphData h Q L) {e : Fin G.numEdges} {t : ℝ}
    (ht : t ∈ breaks G.toGraphData h Q e) (ht0 : 0 < t)
    (hev : ∀ᶠ x in 𝓝[<] t, G.edge e x ∉ h '' Q) :
    ∃ a, IsOutside G.toGraphData h Q (e, a, t) := by
  obtain ⟨a, ⟨ha, hat⟩, hmax⟩ := exists_max_image {x ∈ breaks G.toGraphData h Q e | x < t}
    (fun x => x) ((finite_breaks hP e).subset fun x hx => hx.1) ⟨0, .inl (.inl rfl), ht0⟩
  obtain ⟨x, hx, hxI⟩ := (hev.and (Ioo_mem_nhdsLT hat)).exists
  have hno : ∀ y ∈ Ioo a t, y ∉ breaks G.toGraphData h Q e := fun y hy hyb =>
    (hmax y ⟨hyb, hy.2⟩).not_gt hy.1
  exact ⟨a, ha, ht, hat, fun y hy => ⟨hno y hy, forall_notMem hd hQ
    (breaks_subset _ _ _ _ ha).1 (breaks_subset _ _ _ _ ht).2 hno hxI hx y hy⟩⟩

/-- An interval outside through a point outside. -/
theorem exists_outside_mem (hP : HasLegs G.toGraphData h Q L) {e : Fin G.numEdges} {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hxo : G.edge e x ∉ h '' Q) :
    ∃ a b, IsOutside G.toGraphData h Q (e, a, b) ∧ x ∈ Ioo a b := by
  have hfin := finite_breaks hP e
  have hxb : x ∉ breaks G.toGraphData h Q e := fun hb =>
    hxo (image_mono hQ.frontier_subset (mem_of_mem_breaks hb hx))
  obtain ⟨a, ⟨ha, hax⟩, hmax⟩ := exists_max_image {y ∈ breaks G.toGraphData h Q e | y < x}
    (fun y => y) (hfin.subset fun y hy => hy.1) ⟨0, .inl (.inl rfl), hx.1⟩
  obtain ⟨b, ⟨hb, hxb'⟩, hmin⟩ := exists_min_image {y ∈ breaks G.toGraphData h Q e | x < y}
    (fun y => y) (hfin.subset fun y hy => hy.1) ⟨1, .inl (.inr rfl), hx.2⟩
  have hno : ∀ y ∈ Ioo a b, y ∉ breaks G.toGraphData h Q e := fun y hy hyb => by
    rcases lt_trichotomy y x with h | rfl | h
    · exact (hmax y ⟨hyb, h⟩).not_gt hy.1
    · exact hxb hyb
    · exact (hmin y ⟨hyb, h⟩).not_gt hy.2
  exact ⟨a, b, ⟨ha, hb, hax.trans hxb', fun y hy => ⟨hno y hy, forall_notMem hd hQ
    (breaks_subset _ _ _ _ ha).1 (breaks_subset _ _ _ _ hb).2 hno ⟨hax, hxb'⟩ hxo y hy⟩⟩,
    hax, hxb'⟩

omit [T2Space S] in
/-- At an end of an edge an interval outside ends at a vertex outside. -/
theorem endTime_notMem {p : Fin G.numEdges × ℝ × ℝ} (hp : IsOutside G.toGraphData h Q p)
    (hP : HasLegs G.toGraphData h Q L) {b : Bool} (hb : endTime p b ∉ Ioo (0 : ℝ) 1) :
    endTime p b = cond b 0 1 ∧ G.edge p.1 (endTime p b) ∉ h '' Q := by
  obtain ⟨e, a, c⟩ := p
  obtain ⟨ha, hc, hac, hno⟩ := hp
  have ha' := breaks_subset _ _ _ _ ha
  have hc' := breaks_subset _ _ _ _ hc
  have he : endTime (e, a, c) b = cond b 0 1 := by
    cases b
    · exact le_antisymm hc'.2 (le_of_not_gt fun h => hb ⟨ha'.1.trans_lt hac, h⟩)
    · exact le_antisymm (le_of_not_gt fun h => hb ⟨h, hac.trans_le hc'.2⟩) ha'.1
  refine ⟨he, fun ⟨w, hw, hwe⟩ => ?_⟩
  obtain ⟨v, hv⟩ : ∃ v, G.edge e (cond b 0 1) = G.vertex v := by
    cases b
    exacts [⟨_, G.edge_one e⟩, ⟨_, G.edge_zero e⟩]
  have hwi : w ∈ interior Q := by
    by_contra hwi
    exact hP.vertex_ne w ⟨subset_closure hw, hwi⟩ v 
      (hv.symm.trans ((congrArg _ he.symm).trans hwe.symm))
  have hnear : ∀ᶠ x in 𝓝[Icc 0 1] endTime (e, a, c) b, G.edge e x ∈ h '' interior Q :=
    (continuousOn_graph_edge G e _ (by cases b <;> assumption)).eventually
      ((isOpen_image_interior hd hQ).mem_nhds ⟨w, hwi, hwe⟩)
  have hcl : endTime (e, a, c) b ∈ closure (Ioo a c) := by
    rw [closure_Ioo hac.ne]
    cases b <;> simp [hac.le]
  have : (𝓝[Ioo a c] endTime (e, a, c) b).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  obtain ⟨x, hx, hxI⟩ := ((hnear.filter_mono (nhdsWithin_mono _
    (show Ioo a c ⊆ Icc 0 1 from fun x hx => ⟨ha'.1.trans hx.1.le, hx.2.le.trans hc'.2⟩)))
    |>.and eventually_mem_nhdsWithin).exists
  exact (hno x hxI).2 (image_mono interior_subset hx)

/-- Each leg starts or stops an interval outside, according to its sign. -/
theorem exists_outside_of_leg (hP : HasLegs G.toGraphData h Q L) {a : Leg C} (ha : a ∈ L) :
    ∃ p, IsOutside G.toGraphData h Q p ∧ endTime p a.colour.2 ∈ Ioo (0 : ℝ) 1 ∧
      G.colour p.1 = a.colour.1 ∧ G.edge p.1 (endTime p a.colour.2) = h a.point := by
  obtain ⟨e, t, ht, het, hcol, hev⟩ := hP.isLegAt a ha
  have hbr : t ∈ breaks G.toGraphData h Q e :=
    .inr ⟨ht, het.symm ▸ mem_image_of_mem h (hP.mem_frontier a ha)⟩
  rcases a with ⟨w, X, _ | _⟩
  · obtain ⟨c, hc⟩ := exists_outside_stop hd hQ hP hbr ht.1
      (((hev.filter_mono (nhdsLT_le_nhdsNE t)).and eventually_mem_nhdsWithin).mono
        fun x hx hxQ => by simpa [mem_Iio.1 hx.2] using hx.1.1 hxQ)
    exact ⟨_, hc, ht, hcol, het⟩
  · obtain ⟨c, hc⟩ := exists_outside_start hd hQ hP hbr ht.2
      (((hev.filter_mono (nhdsGT_le_nhdsNE t)).and eventually_mem_nhdsWithin).mono
        fun x hx hxQ => by simpa [(mem_Ioi.1 hx.2).not_gt] using hx.1.1 hxQ)
    exact ⟨_, hc, ht, hcol, het⟩

omit [T2Space S] hd hQ in
/-- An interval outside which starts or stops inside its edge does so at a leg of this sign. -/
theorem exists_leg_of_outside (hP : HasLegs G.toGraphData h Q L) {p : Fin G.numEdges × ℝ × ℝ}
    (hp : IsOutside G.toGraphData h Q p) {b : Bool} (hb : endTime p b ∈ Ioo (0 : ℝ) 1) :
    ∃ a ∈ L, a.colour = (G.colour p.1, b) ∧ G.edge p.1 (endTime p b) = h a.point := by
  obtain ⟨w, hw, hwe⟩ := mem_of_mem_breaks
    (by cases b; exacts [hp.2.1, hp.1]) hb
  obtain ⟨a, ha, rfl⟩ := hP.exists_leg w hw (hwe ▸ .inr (mem_iUnion.2
    ⟨p.1, mem_image_of_mem _ (Ioo_subset_Icc_self hb)⟩))
  obtain ⟨e, t, ht, het, hcol, hev⟩ := hP.isLegAt a ha
  obtain rfl : e = p.1 := by
    by_contra hne
    exact G.edge_disjoint _ _ hne _ ht _ hb (het.trans hwe)
  obtain rfl : t = endTime p b := G.edge_injOn _ ht hb (het.trans hwe)
  refine ⟨a, ha, Prod.ext hcol.symm ?_, het⟩
  -- on the outer side of the crossing the edge is outside
  by_contra hne
  obtain ⟨-, -, hlt, hno⟩ := hp
  cases b
  · have h2 : a.colour.2 = true := by simpa using hne
    obtain ⟨x, hx, hxI⟩ := ((hev.filter_mono (nhdsLT_le_nhdsNE _)).and
      (Ioo_mem_nhdsLT hlt)).exists
    exact (hno x hxI).2 (hx.2 (by simpa [h2] using hxI.2))
  · have h2 : a.colour.2 = false := by simpa using hne
    obtain ⟨x, hx, hxI⟩ := ((hev.filter_mono (nhdsGT_le_nhdsNE _)).and
      (Ioo_mem_nhdsGT hlt)).exists
    exact (hno x hxI).2 (hx.2 (by simpa [h2] using hxI.1.le))

end BordismPresentation.StringNets
