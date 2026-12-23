/-
Two vertices joined across a straight cut in place of the part of a graph in a piece.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.SplitData
import Canon.Lemmas.BordismPresentation.StringNet.Value.Crossing

/-!
# Surgery: two vertices across a cut

The part of a coloured graph in a piece with a straight cut can be replaced by one vertex on each
side, with straight legs and any colours, joined by bent edges through any points of the cut with
any colours; outside nothing changes, and the value in the piece is the composite along the cut.

## Main results

* `BordismPresentation.StringNets.exists_splitReplace`: the graph and its value.
-/

namespace BordismPresentation.StringNets

open Set Function CategoryTheory MonoidalCategory
open BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The legs arranged for a cut lie on their sides of it and are counterclockwise there. -/
theorem IsCutLegs.sides {Q : Set ℂ} {n : ℂ} {b : ℝ} {V X W : List (Leg C)} (hQ : IsPiece Q)
    (hc : IsCutLegs Q n b V X W) (hfr : ∀ x ∈ V ++ W, x.point ∈ frontier Q)
    (hnd : ((V ++ W).map Leg.point).Nodup) (hl : ∃ m ∈ interior Q, (conj n * m).re = b) :
    (∀ x ∈ V, (conj n * x.point).re < b) ∧ (∀ x ∈ W, b < (conj n * x.point).re) ∧
      ∀ z ∈ interior Q, (conj n * z).re < b → IsCcwList z id ((V ++ X).map Leg.point) := by
  obtain ⟨m, s, t, H⟩ := exists_markedLine hQ hc.ne_zero hl
  have hp := (List.triplewise_cons.1 (hc.isCcwList hQ hfr hnd H H.mem_interior)).1
  obtain ⟨hpV, hpW, hVW⟩ := List.pairwise_append.1 hp
  have hV : ∀ x ∈ V, (conj n * x.point).re < b := fun x hx => by
    refine (lt_or_gt_of_ne (hc.off_line x (List.mem_append_left _ hx))).resolve_right fun hb => ?_
    exact (hVW _ (List.mem_map_of_mem hx) t List.mem_cons_self).asymm (H.ccw_upper hb)
  refine ⟨hV, fun x hx => ?_, fun z hz hzb => ?_⟩
  · refine (lt_or_gt_of_ne (hc.off_line x (List.mem_append_right _ hx))).resolve_left fun hb => ?_
    exact ((List.pairwise_cons.1 hpW).1 _ (List.mem_map_of_mem hx)).asymm (H.ccw_lower hb)
  · rw [List.map_append]
    refine isCcwList_side hQ H hz hzb (List.forall_mem_map.2 fun x hx =>
      ⟨hfr x (List.mem_append_left _ hx), hV x hx⟩) ?_ hpV (List.forall_mem_map.2 fun x hx => ?_)
      (List.pairwise_map.2 hc.ascending)
    · rw [List.map_append] at hnd
      exact hnd.of_append_left
    · exact ⟨(hc.interior_line x hx).2,
        H.between hQ (hc.interior_line x hx).1 (hc.interior_line x hx).2⟩

variable {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}
  {G : ColouredGraph C σ U} {Q : Set ℂ} {n : ℂ} {b : ℝ} {V X W : List (Leg C)} {z₁ z₂ : ℂ}
  {a₁ : 𝟙_ C ⟶ legsObj (V ++ X)}
  {a₂ : 𝟙_ C ⟶ lineObj ((oppositeLine (X.map Leg.colour)) ++ W.map Leg.colour)}
  {G' : GraphData C S} {v₁ v₂ : Fin G'.numVertices}

omit [T2Space S] in
/-- In the piece the split graph consists of straight segments to the legs of the two sides. -/
theorem IsSplit.exists_segment (hS : IsSplit G.toGraphData h Q n b V X W z₁ z₂ a₁ a₂ G' v₁ v₂)
    (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) (hP : HasLegs G.toGraphData h Q (V ++ W))
    (hV : ∀ x ∈ V, (conj n * x.point).re < b)
    (hW : ∀ x ∈ W, b < (conj n * x.point).re) {j : Fin G'.numEdges} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hj : G'.edge j t ∈ h '' Q) :
    (∃ y ∈ (V ++ X).map Leg.point, G'.edge j t ∈ h '' segment ℝ z₁ y) ∨
      ∃ y ∈ (X.map Leg.point).reverse ++ W.map Leg.point, G'.edge j t ∈ h '' segment ℝ z₂ y := by
  rcases hS.edge_cases j with ⟨x, hx, e⟩ | ⟨p, hp, e⟩
  · have ht' : cond x.colour.2 t (1 - t) ∈ Icc (0 : ℝ) 1 := by
      cases x.colour.2
      · exact ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
      · exact ht
    rw [e]
    rcases bentPath_cases h z₁ x.point z₂ ht' with ⟨r, hr, -, e'⟩ | ⟨r, hr, -, e'⟩
    · exact .inl ⟨x.point, List.mem_map_of_mem (List.mem_append_right _ hx), _,
        mem_segment_iff_exists.2 ⟨r, hr, rfl⟩, e'.symm⟩
    · exact .inr ⟨x.point, List.mem_append_left _ (List.mem_reverse.2 (List.mem_map_of_mem hx)), _,
        mem_segment_iff_exists.2 ⟨r, Ico_subset_Icc_self hr, rfl⟩, e'.symm⟩
  · rw [e] at hj ⊢
    rcases newEdge_cases hd hQ hp (sideCentre n b z₁ z₂) ht with ⟨-, -, -, hn⟩ |
      ⟨c, hc, r, hr, -, e'⟩ | ⟨c, hc, -, e'⟩
    · exact absurd hj hn
    · obtain ⟨x, hx, -, hxp⟩ := exists_leg_of_outside hP hp hc
      rw [hxp, invFunOn_disc_eq hd (hQ.subset (hQ.frontier_subset (hP.mem_frontier x hx)))] at e'
      rcases List.mem_append.1 hx with hx | hx
      · rw [sideCentre_of_lt (hV x hx)] at e'
        exact .inl ⟨x.point, List.mem_map_of_mem (List.mem_append_left _ hx), _,
          mem_segment_iff_exists.2 ⟨r, hr, rfl⟩, e'.symm⟩
      · rw [sideCentre_of_le (hW x hx).le] at e'
        exact .inr ⟨x.point, List.mem_append_right _ (List.mem_map_of_mem hx), _,
          mem_segment_iff_exists.2 ⟨r, hr, rfl⟩, e'.symm⟩
    · have hn := (endTime_notMem hd hQ hp hP (b := c) (by rw [hc]; cases c <;> simp)).2
      rw [hc] at hn
      exact absurd (e' ▸ hj) hn

omit [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- A star on one side of a line, from the straight legs and where the graph is in the piece. -/
theorem isStar_of_segments (hinj : InjOn h unitSquare) (hQ : IsPiece Q) {v w : Fin G'.numVertices}
    {z z' : ℂ} {q q' : List ℂ} (hn : n ≠ 0) (hz : z ∈ interior Q)
    (hzb : (conj n * z).re < b) (hz' : z' ∈ interior Q) (hz'b : b < (conj n * z').re)
    (hq : ∀ y ∈ q, (y ∈ frontier Q ∧ (conj n * y).re ≤ b) ∨
      (y ∈ interior Q ∧ (conj n * y).re = b))
    (hq' : ∀ y ∈ q', (y ∈ frontier Q ∨ y ∈ interior Q) ∧ b ≤ (conj n * y).re ∧
      ((conj n * y).re = b → y ∈ q))
    (hlen : q.length = (G'.halfEdges v).length) (hv : G'.vertex v = h z)
    (hw : G'.vertex w = h z') (hlegs : HasStraightLegs G' h v z q)
    (hcases : ∀ u, u = v ∨ u = w ∨ G'.vertex u ∉ h '' Q)
    (hseg : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, G'.edge j t ∈ h '' Q →
      (∃ y ∈ q, G'.edge j t ∈ h '' segment ℝ z y) ∨
        ∃ y ∈ q', G'.edge j t ∈ h '' segment ℝ z' y) :
    G'.IsStar h (Q ∩ lowerSide n b) v z q := by
  refine ⟨?_, fun y hy => ?_, hlen, hv, hlegs, fun u hu => ?_, fun j t ht hjt => ?_⟩
  · rw [interior_inter, interior_lowerSide hn]
    exact ⟨hz, hzb⟩
  · rcases hq y hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mem_frontier_inter h1 hQ.isClosed h2
    · exact mem_frontier_inter_lowerSide hn (interior_subset h1) h2
  · obtain ⟨y, ⟨hy, hyb⟩, e⟩ := hu
    rcases hcases u with rfl | rfl | hn'
    · rfl
    · rw [hw] at e
      exact absurd (hinj (hQ.subset hy) (hQ.subset (interior_subset hz')) e ▸ hyb) hz'b.not_ge
    · exact absurd ⟨y, hy, e⟩ hn'
  · obtain ⟨y, ⟨hy, hyb⟩, e⟩ := hjt
    rcases hseg j t ht ⟨y, hy, e⟩ with hl | ⟨y', hy', p, hp, hpe⟩
    · exact hl
    · obtain ⟨hy'Q, hy'b, hy'q⟩ := hq' y' hy'
      have hy'' : y' ∈ Q := hy'Q.elim (fun h => hQ.frontier_subset h) fun h => interior_subset h
      have hpQ := hQ.convex.segment_subset (interior_subset hz') hy'' hp
      have hyp := hinj (hQ.subset hpQ) (hQ.subset hy) (hpe.trans e.symm)
      obtain ⟨h1, h2⟩ := eq_right_of_mem_segment_le hz'b hy'b hp (hyp ▸ hyb)
      exact ⟨y', hy'q h2, p, h1 ▸ right_mem_segment ℝ _ _, hpe⟩

omit [T2Space S] in
/-- The vertices stars in their sides, and the laws away from them. -/
theorem IsSplit.isStar (hS : IsSplit G.toGraphData h Q n b V X W z₁ z₂ a₁ a₂ G' v₁ v₂)
    (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) (hP : HasLegs G.toGraphData h Q (V ++ W))
    (hn : n ≠ 0) (hX : ∀ x ∈ X, x.point ∈ interior Q ∧ (conj n * x.point).re = b)
    (hV : ∀ x ∈ V, (conj n * x.point).re < b) (hW : ∀ x ∈ W, b < (conj n * x.point).re)
    (hz₁ : z₁ ∈ interior Q) (hz₂ : z₂ ∈ interior Q) (h₁ : (conj n * z₁).re < b)
    (h₂ : b < (conj n * z₂).re) :
    G'.IsStar h (Q ∩ lowerSide n b) v₁ z₁ ((V ++ X).map Leg.point) ∧
      G'.IsStar h (Q ∩ upperSide n b) v₂ z₂
        ((X.map Leg.point).reverse ++ W.map Leg.point) := by
  have hfr : ∀ x ∈ V ++ W, x.point ∈ frontier Q := hP.mem_frontier
  obtain ⟨he₁, -⟩ := hS.colour_lower
  obtain ⟨he₂, -⟩ := hS.colour_upper
  have hseg := fun j t ht hj => hS.exists_segment hd hQ hP hV hW (j := j) (t := t) ht hj
  have lower : ∀ y ∈ (V ++ X).map Leg.point, (y ∈ frontier Q ∧ (conj n * y).re < b) ∨
      (y ∈ interior Q ∧ (conj n * y).re = b ∧ y ∈ X.map Leg.point) :=
    List.forall_mem_map.2 fun x hx => (List.mem_append.1 hx).elim
      (fun hx => .inl ⟨hfr x (List.mem_append_left _ hx), hV x hx⟩)
      fun hx => .inr ⟨(hX x hx).1, (hX x hx).2, List.mem_map_of_mem hx⟩
  have upper : ∀ y ∈ (X.map Leg.point).reverse ++ W.map Leg.point,
      (y ∈ frontier Q ∧ b < (conj n * y).re) ∨
      (y ∈ interior Q ∧ (conj n * y).re = b ∧ y ∈ X.map Leg.point) := fun y hy => by
    rcases List.mem_append.1 hy with hy | hy <;>
      simp only [List.mem_reverse, List.mem_map] at hy <;>
      obtain ⟨x, hx, rfl⟩ := hy
    · exact .inr ⟨(hX x hx).1, (hX x hx).2, List.mem_map_of_mem hx⟩
    · exact .inl ⟨hfr x (List.mem_append_right _ hx), hW x hx⟩
  constructor
  · refine isStar_of_segments hd.injOn hQ hn hz₁ h₁ hz₂ h₂
      (fun y hy => (lower y hy).imp (fun h => ⟨h.1, h.2.le⟩) fun h => ⟨h.1, h.2.1⟩)
      (q' := (X.map Leg.point).reverse ++ W.map Leg.point) (fun y hy => ?_)
      (by simpa [GraphData.ends] using (congrArg List.length he₁).symm)
      hS.vertex_lower hS.vertex_upper hS.legs_lower hS.vertex_cases hseg
    rcases upper y hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2, hy3⟩
    · exact ⟨.inl hy1, hy2.le, fun e => absurd e hy2.ne'⟩
    · exact ⟨.inr hy1, hy2.ge, fun _ => by rw [List.map_append]; exact List.mem_append_right _ hy3⟩
  · rw [upperSide_eq_lowerSide]
    refine isStar_of_segments hd.injOn hQ (neg_ne_zero.2 hn) hz₂
      (by rw [conj_neg_mul, Complex.neg_re]; exact neg_lt_neg h₂) hz₁
      (by rw [conj_neg_mul, Complex.neg_re]; exact neg_lt_neg h₁)
      (fun y hy => (upper y hy).imp (fun h => ⟨h.1, ?_⟩) fun h => ⟨h.1, ?_⟩)
      (q' := (V ++ X).map Leg.point) (fun y hy => ?_)
      (by simpa [GraphData.ends] using (congrArg List.length he₂).symm)
      hS.vertex_upper hS.vertex_lower hS.legs_upper
      (fun u => by rcases hS.vertex_cases u with h | h | h <;> simp [h])
      fun j t ht hj => (hseg j t ht hj).symm
    · rw [conj_neg_mul, Complex.neg_re]; exact neg_le_neg h.2.le
    · rw [conj_neg_mul, Complex.neg_re, h.2.1]
    simp only [conj_neg_mul, Complex.neg_re, neg_le_neg_iff, neg_inj]
    rcases lower y hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2, hy3⟩
    · exact ⟨.inl hy1, hy2.le, fun e => absurd e hy2.ne⟩
    · exact ⟨.inr hy1, hy2.le, fun _ => List.mem_append_left _ (List.mem_reverse.2 hy3)⟩

omit [T2Space S] in
/-- Away from its ends an edge of the split graph is in the part and off the vertices. -/
theorem IsSplit.edge_mem (hS : IsSplit G.toGraphData h Q n b V X W z₁ z₂ a₁ a₂ G' v₁ v₂)
    (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    (hX : ∀ x ∈ X, x.point ∈ interior Q ∧ (conj n * x.point).re = b) (hz₁ : z₁ ∈ interior Q)
    (hz₂ : z₂ ∈ interior Q) (h₁ : (conj n * z₁).re < b) (h₂ : b < (conj n * z₂).re)
    (j : Fin G'.numEdges) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    G'.edge j t ∈ U \ range G'.vertex := by
  have hf := isLegCentre_sideCentre (b := b) hz₁ hz₂ h₁ h₂
  have hzQ : ∀ {y : ℂ}, y = z₁ ∨ y = z₂ → y ∈ unitSquare := fun {y} hy =>
    hQ.subset (interior_subset (by rcases hy with rfl | rfl <;> assumption))
  have hvert : ∀ u {y : ℂ}, y ∈ Q → h y = G'.vertex u → y = z₁ ∨ y = z₂ := fun u y hy e => by
    rcases hS.vertex_cases u with rfl | rfl | hn
    · exact .inl (hd.injOn (hQ.subset hy) (hzQ (.inl rfl)) (e.trans hS.vertex_lower))
    · exact .inr (hd.injOn (hQ.subset hy) (hzQ (.inr rfl)) (e.trans hS.vertex_upper))
    · exact absurd ⟨y, hy, e⟩ hn
  rcases hS.edge_cases j with ⟨x, hx, e⟩ | ⟨p, hp, e⟩
  · have ht' : cond x.colour.2 t (1 - t) ∈ Ioo (0 : ℝ) 1 := by
      cases x.colour.2
      · exact ⟨sub_pos.2 ht.2, sub_lt_self _ ht.1⟩
      · exact ht
    rw [e]
    have hseg : ∀ {z : ℂ}, z ∈ interior Q → segment ℝ z x.point ⊆ Q := fun hz =>
      hQ.convex.segment_subset (interior_subset hz) (interior_subset (hX x hx).1)
    -- a point of a half is not its centre, and not the other one
    have key : ∀ {z : ℂ} {r : ℝ}, z ∈ interior Q → r ∈ Ioc (0 : ℝ) 1 →
        (z = z₁ ∨ z = z₂) → ∀ u, h (((1 - r : ℝ) : ℂ) * z + (r : ℂ) * x.point) ≠ G'.vertex u := by
      intro z r hz hr hzz u eu
      have hy := hseg hz (mem_segment_iff_exists.2 ⟨r, Ioc_subset_Icc_self hr, rfl⟩)
      rcases hvert u hy eu with e' | e' <;>
        have h3 := congrArg (fun y => (conj n * y).re) e' <;>
        simp only [re_conj_mul_combo, (hX x hx).2] at h3 <;>
        rcases hzz with rfl | rfl <;>
        nlinarith [hr.1, hr.2, mul_pos hr.1 (sub_pos.2 h₁), mul_pos hr.1 (sub_pos.2 h₂)]
    rcases bentPath_cases h z₁ x.point z₂ (Ioo_subset_Icc_self ht') with
      ⟨r, hr, hrt, e'⟩ | ⟨r, hr, hrt, e'⟩
    · rw [show (fun t => bentPath h z₁ x.point z₂ (cond x.colour.2 t (1 - t))) t = _ from e']
      refine ⟨hd.mapsTo (hQ.subset (hseg hz₁ (mem_segment_iff_exists.2 ⟨r, hr, rfl⟩))),
        fun ⟨u, hu⟩ => key hz₁ ⟨?_, hr.2⟩ (.inl rfl) u hu.symm⟩
      linarith [ht'.1]
    · rw [show (fun t => bentPath h z₁ x.point z₂ (cond x.colour.2 t (1 - t))) t = _ from e']
      refine ⟨hd.mapsTo (hQ.subset (hseg hz₂
        (mem_segment_iff_exists.2 ⟨r, Ico_subset_Icc_self hr, rfl⟩))),
        fun ⟨u, hu⟩ => key hz₂ ⟨?_, hr.2.le⟩ (.inr rfl) u hu.symm⟩
      linarith [ht'.2]
  · refine hS.completion.edge_mem hd hQ hf (fun u hu x hx y hy ey => ?_) hp e ht
    rcases lt_or_ge (conj n * x).re b with hxb | hxb
    · rw [sideCentre_of_lt hxb] at hy ⊢
      rcases hvert u (hQ.segment_subset hz₁ hx hy) ey with e' | rfl
      · exact e'
      · exfalso
        obtain ⟨r, hr, e'⟩ := mem_segment_iff_exists.1 hy
        have h3 := congrArg (fun y => (conj n * y).re) e'
        simp only [re_conj_mul_combo] at h3
        nlinarith [hr.1, hr.2]
    · rw [sideCentre_of_le hxb] at hy ⊢
      rcases hvert u (hQ.segment_subset hz₂ hx hy) ey with rfl | e'
      · exfalso
        obtain ⟨r, hr, e'⟩ := mem_segment_iff_exists.1 hy
        have h3 := congrArg (fun y => (conj n * y).re) e'
        simp only [re_conj_mul_combo] at h3
        nlinarith [hr.1, hr.2]
      · exact e'

omit [T2Space S] in
/-- The edges of the split graph meet one another and themselves at their ends only. -/
theorem IsSplit.eq_of_edge_eq (hS : IsSplit G.toGraphData h Q n b V X W z₁ z₂ a₁ a₂ G' v₁ v₂)
    (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) (hP : HasLegs G.toGraphData h Q (V ++ W))
    (hn : n ≠ 0) (hX : ∀ x ∈ X, x.point ∈ interior Q ∧ (conj n * x.point).re = b)
    (hXn : (X.map Leg.point).Nodup)
    (hV : ∀ x ∈ V, (conj n * x.point).re < b) (hW : ∀ x ∈ W, b < (conj n * x.point).re)
    (hz₁ : z₁ ∈ interior Q) (hz₂ : z₂ ∈ interior Q) (h₁ : (conj n * z₁).re < b)
    (h₂ : b < (conj n * z₂).re) {j j' : Fin G'.numEdges} {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (ht' : t' ∈ Ioo (0 : ℝ) 1) (e : G'.edge j t = G'.edge j' t') : j = j' ∧ t = t' := by
  have hf := isLegCentre_sideCentre (b := b) hz₁ hz₂ h₁ h₂
  have hsub : ∀ {z : ℂ}, z ∈ interior Q → ∀ x ∈ X, segment ℝ z x.point ⊆ unitSquare :=
    fun hz x hx => (hQ.convex.segment_subset (interior_subset hz)
      (interior_subset (hX x hx).1)).trans hQ.subset
  have hflip : ∀ {c : Bool} {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → cond c t (1 - t) ∈ Ioo (0 : ℝ) 1 :=
    fun {c t} ht => by cases c; exacts [⟨sub_pos.2 ht.2, sub_lt_self _ ht.1⟩, ht]
  -- a bent edge and a completed interval have no common point inside
  have mixed : ∀ {x : Leg C} {p : Fin G.numEdges × ℝ × ℝ} {t t' : ℝ}, x ∈ X →
      IsOutside G.toGraphData h Q p → t ∈ Ioo (0 : ℝ) 1 → t' ∈ Ioo (0 : ℝ) 1 →
      bentPath h z₁ x.point z₂ t ≠
        newEdge (G.edge p.1) h (sideCentre n b z₁ z₂) p.2.1 p.2.2 t' := by
    intro x p t t' hx hp ht ht' e
    have hxi := (hX x hx).1
    rcases newEdge_cases hd hQ hp (sideCentre n b z₁ z₂) (Ioo_subset_Icc_self ht') with
      ⟨-, -, -, hn'⟩ | ⟨c, hc, r, hr, hrt, e'⟩ | ⟨c, -, hct, -⟩
    · rcases bentPath_cases h z₁ x.point z₂ (Ioo_subset_Icc_self ht) with
        ⟨r, hr, -, e'⟩ | ⟨r, hr, -, e'⟩
      · exact hn' ⟨_, hQ.convex.segment_subset (interior_subset hz₁) (interior_subset hxi)
          (mem_segment_iff_exists.2 ⟨r, hr, rfl⟩), e'.symm.trans e⟩
      · exact hn' ⟨_, hQ.convex.segment_subset (interior_subset hz₂) (interior_subset hxi)
          (mem_segment_iff_exists.2 ⟨r, Ico_subset_Icc_self hr, rfl⟩), e'.symm.trans e⟩
    · have hr0 : 0 < r := hr.1.lt_of_ne (by rintro rfl; cases c <;> simp [hrt] at ht')
      obtain ⟨w, hw, -, hwp⟩ := exists_leg_of_outside hP hp hc
      have hwf := hP.mem_frontier w hw
      rw [hwp, invFunOn_disc_eq hd (hQ.subset (hQ.frontier_subset hwf))] at e'
      rw [e'] at e
      have hyQ := hQ.segment_subset (hf.mem_interior _ hwf) hwf
        (mem_segment_iff_exists.2 ⟨r, hr, rfl⟩)
      rcases bentPath_cases h z₁ x.point z₂ (Ioo_subset_Icc_self ht) with
        ⟨r', hr', -, e''⟩ | ⟨r', hr', -, e''⟩
      · have h0 := hd.injOn (hsub hz₁ x hx (mem_segment_iff_exists.2 ⟨r', hr', rfl⟩))
          (hQ.subset hyQ) (e''.symm.trans e)
        rcases List.mem_append.1 hw with hw | hw
        · rw [sideCentre_of_lt (hV w hw)] at h0
          have hi : z₁ ∈ interior (Q ∩ lowerSide n b) := by
            rw [interior_inter, interior_lowerSide hn]; exact ⟨hz₁, h₁⟩
          exact hwf.2 ((eq_of_combo_eq (hQ.inter_lowerSide n b) hi
            (mem_frontier_inter hwf hQ.isClosed (hV w hw).le)
            (mem_frontier_inter_lowerSide hn (interior_subset hxi) (hX x hx).2)
            hr0 hr'.1 h0.symm).1 ▸ hxi)
        · rw [sideCentre_of_le (hW w hw).le] at h0
          have h3 := congrArg (fun y => (conj n * y).re) h0
          simp only [re_conj_mul_combo, (hX x hx).2] at h3
          nlinarith [mul_nonneg (sub_nonneg.2 hr'.2) (sub_nonneg.2 h₁.le),
            mul_pos hr0 (sub_pos.2 (hW w hw)), mul_nonneg (sub_nonneg.2 hr.2) (sub_nonneg.2 h₂.le)]
      · have hr'' := Ico_subset_Icc_self hr'
        have h0 := hd.injOn (hsub hz₂ x hx (mem_segment_iff_exists.2 ⟨r', hr'', rfl⟩))
          (hQ.subset hyQ) (e''.symm.trans e)
        rcases List.mem_append.1 hw with hw | hw
        · rw [sideCentre_of_lt (hV w hw)] at h0
          have h3 := congrArg (fun y => (conj n * y).re) h0
          simp only [re_conj_mul_combo, (hX x hx).2] at h3
          nlinarith [mul_nonneg (sub_nonneg.2 hr''.2) (sub_nonneg.2 h₂.le),
            mul_pos hr0 (sub_pos.2 (hV w hw)), mul_nonneg (sub_nonneg.2 hr.2) (sub_nonneg.2 h₁.le)]
        · rw [sideCentre_of_le (hW w hw).le] at h0
          have hi : z₂ ∈ interior (Q ∩ upperSide n b) := by
            rw [interior_inter, interior_upperSide hn]; exact ⟨hz₂, h₂⟩
          exact hwf.2 ((eq_of_combo_eq (hQ.inter_upperSide n b) hi
            (mem_frontier_inter hwf hQ.isClosed (hW w hw).le)
            (mem_frontier_inter_upperSide hn (interior_subset hxi) (hX x hx).2)
            hr0 hr'.1 h0.symm).1 ▸ hxi)
    · cases c <;> simp [hct] at ht'
  rcases hS.edge_cases j with ⟨x, hx, ej⟩ | ⟨p, hp, ej⟩ <;>
    rcases hS.edge_cases j' with ⟨x', hx', ej'⟩ | ⟨p', hp', ej'⟩ <;> rw [ej, ej'] at e
  · obtain ⟨hxx, htt⟩ := bentPath_inj hd.injOn h₁ h₂ (hX x hx).2 (hX x' hx').2 (hsub hz₁ x hx)
      (hsub hz₂ x hx) (hsub hz₁ x' hx') (hsub hz₂ x' hx') (hflip ht)
      (Ioo_subset_Icc_self (hflip ht')) e
    obtain rfl := List.inj_on_of_nodup_map hXn hx hx' hxx
    refine ⟨hS.edge_injective (ej.trans ej'.symm), ?_⟩
    cases hs : x.colour.2 <;> simpa [hs] using htt
  · exact absurd e (mixed hx hp' (hflip ht) ht')
  · exact absurd e.symm (mixed hx' hp (hflip ht') ht)
  · obtain ⟨rfl, htt⟩ := eq_of_newEdge_eq hd hQ hP hf hp hp' ht ht' e
    exact ⟨hS.edge_injective (ej.trans ej'.symm), htt⟩

variable [PivotalCategoryB C] (G)

/-- **Two vertices joined across a cut**, in place of the part of a graph in a piece: outside
nothing changes, on either side is a star with the given colour, and the value in the piece is
the composite along the cut. -/
theorem exists_splitReplace (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    (hP : HasLegs G.toGraphData h Q (V ++ W)) (hc : IsCutLegs Q n b V X W)
    (hz₁ : z₁ ∈ interior (Q ∩ lowerSide n b)) (hz₂ : z₂ ∈ interior (Q ∩ upperSide n b))
    (a₁ : legCalculus.Val (V ++ X)) (a₂ : legCalculus.Val (revFlip flipLeg X ++ W)) :
    ∃ (G' : ColouredGraph C σ U) (v₁ v₂ : Fin G'.numVertices),
      G.AgreeOutside G'.toGraphData (h '' Q) ∧
        G'.IsStar h (Q ∩ lowerSide n b) v₁ z₁ ((V ++ X).map Leg.point) ∧
        G'.IsStar h (Q ∩ upperSide n b) v₂ z₂ ((revFlip flipLeg X ++ W).map Leg.point) ∧
        (∃ he, G'.vertexColour v₁ ≫ castLine he = (show 𝟙_ C ⟶ legsObj (V ++ X) from a₁)) ∧
        (∃ he, G'.vertexColour v₂ ≫ castLine he =
          (show 𝟙_ C ⟶ legsObj (revFlip flipLeg X ++ W) from a₂)) ∧
        HasValue G'.toGraphData h (Q ∩ lowerSide n b) (V ++ X) a₁ ∧
        HasValue G'.toGraphData h (Q ∩ upperSide n b) (revFlip flipLeg X ++ W) a₂ ∧
        HasValue G'.toGraphData h Q (V ++ W) (legCalculus.glue V X W a₁ a₂) := by
  have hn := hc.ne_zero
  rw [interior_inter, interior_lowerSide hn] at hz₁
  rw [interior_inter, interior_upperSide hn] at hz₂
  obtain ⟨hz₁, h₁⟩ : z₁ ∈ interior Q ∧ (conj n * z₁).re < b := hz₁
  obtain ⟨hz₂, h₂⟩ : z₂ ∈ interior Q ∧ b < (conj n * z₂).re := hz₂
  have hl : ∃ m ∈ interior Q, (conj n * m).re = b := by
    set r := (b - (conj n * z₁).re) / ((conj n * z₂).re - (conj n * z₁).re)
    have hd' : 0 < (conj n * z₂).re - (conj n * z₁).re := by linarith
    have hr : r ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hd'.le, (div_le_one hd').2 (by linarith)⟩
    refine ⟨_, hQ.convex.interior.segment_subset hz₁ hz₂
      (mem_segment_iff_exists.2 ⟨r, hr, rfl⟩), ?_⟩
    rw [re_conj_mul_combo]
    simp only [r]
    field_simp
    ring
  obtain ⟨hV, hW, hord⟩ := hc.sides hQ hP.mem_frontier hP.nodup hl
  obtain ⟨-, -, hord'⟩ := (hc.neg hQ hl hP.mem_frontier hP.nodup).sides hQ
    (fun x hx => hP.mem_frontier x ((List.perm_append_comm).mem_iff.1 hx))
    (((List.perm_append_comm).map _).nodup_iff.1 hP.nodup) (by
      obtain ⟨m, hm, e⟩ := hl
      exact ⟨m, hm, by rw [conj_neg_mul, Complex.neg_re, e]⟩)
  have hX := hc.interior_line
  have hXn : (X.map Leg.point).Nodup :=
    List.pairwise_map.2 (hc.ascending.imp fun {x y} h e => by rw [e] at h; exact lt_irrefl _ h)
  have hrev : (revFlip flipLeg X ++ W).map Leg.point =
      (X.map Leg.point).reverse ++ W.map Leg.point := by
    simp [revFlip, comp_def, List.map_reverse]
  have hcol : (revFlip flipLeg X ++ W).map Leg.colour =
      oppositeLine (X.map Leg.colour) ++ W.map Leg.colour := by
    simp [revFlip, comp_def, List.map_reverse, oppositeLine]
  obtain ⟨G₀, v₀, E, hR, -, -⟩ := exists_replacement G hd hQ hP hz₁ (legCalculus.glue V X W a₁ a₂)
  obtain ⟨G', v₁, v₂, hS, hinj, he0, he1, hnd, hmem⟩ := exists_splitData hd hQ hP hV hW
    (fun x hx => (hX x hx).1) hXn hz₁ hz₂ h₁ h₂ hR a₁
    ((show 𝟙_ C ⟶ legsObj (revFlip flipLeg X ++ W) from a₂) ≫ castLine hcol)
  obtain ⟨hs₁, hs₂⟩ := hS.isStar hd hQ hP hn hX hV hW hz₁ hz₂ h₁ h₂
  have hf := isLegCentre_sideCentre (b := b) hz₁ hz₂ h₁ h₂
  have hQ₁ := hQ.inter_lowerSide n b
  have hQ₂ := hQ.inter_upperSide n b
  have hnd₁ : ((V ++ X).map Leg.point).Nodup := by
    rw [List.map_append]
    refine List.nodup_append.2 ⟨(List.map_append ▸ hP.nodup).of_append_left, hXn, ?_⟩
    simp only [List.forall_mem_map]
    exact fun x hx y hy e => (hV x hx).ne (e ▸ (hX y hy).2)
  have hnd₂ : ((X.map Leg.point).reverse ++ W.map Leg.point).Nodup := by
    refine List.nodup_append.2 ⟨List.nodup_reverse.2 hXn,
      (List.map_append ▸ hP.nodup).of_append_right, ?_⟩
    simp only [List.mem_reverse, List.forall_mem_map]
    exact fun x hx y hy e => (hW y hy).ne (e ▸ (hX x hx).2).symm
  have hccw₂ : IsCcwList z₂ id ((X.map Leg.point).reverse ++ W.map Leg.point) := by
    refine IsCcwList.append_comm ?_
    have := hord' z₂ hz₂ (by rw [conj_neg_mul, Complex.neg_re]; exact neg_lt_neg h₂)
    simpa [revFlip, comp_def, List.map_reverse] using this
  let G'' : ColouredGraph C σ U :=
    { G' with
      vertex_injective := hinj
      vertex_mem := fun w => by
        rcases hS.vertex_cases w with rfl | rfl | hw
        · rw [hS.vertex_lower]; exact hd.mapsTo (hQ.subset (interior_subset hz₁))
        · rw [hS.vertex_upper]; exact hd.mapsTo (hQ.subset (interior_subset hz₂))
        · obtain ⟨w₀, -, e⟩ := hS.completion.vertex_outside w hw
          rw [e]; exact G.vertex_mem w₀
      isPLPath := fun j => by
        rcases hS.edge_cases j with ⟨x, hx, e⟩ | ⟨p, hp, e⟩
        · rw [e]
          exact isPLPath_bentPath hd
            ((hQ.convex.segment_subset (interior_subset hz₁)
              (interior_subset (hX x hx).1)).trans hQ.subset)
            ((hQ.convex.segment_subset (interior_subset hz₂)
              (interior_subset (hX x hx).1)).trans hQ.subset) _
        · rw [e]; exact isPLPath_newEdge hd hQ hf hp
      edge_zero := he0
      edge_one := he1
      edge_injOn := fun j t ht t' ht' e =>
        (hS.eq_of_edge_eq hd hQ hP hn hX hXn hV hW hz₁ hz₂ h₁ h₂ ht ht' e).2
      edge_mem := fun j t ht => hS.edge_mem hd hQ hX hz₁ hz₂ h₁ h₂ j ht
      edge_disjoint := fun j j' hjj t ht t' ht' e => hjj
        (hS.eq_of_edge_eq hd hQ hP hn hX hXn hV hW hz₁ hz₂ h₁ h₂ ht ht' e).1
      nodup_halfEdges := hnd
      mem_halfEdges := hmem
      star := fun w => by
        rcases hS.vertex_cases w with rfl | rfl | hw
        · simpa only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map,
            comp_def] using exists_isStar_disc hd hQ₁ hs₁ hnd₁ (hord z₁ hz₁ h₁)
        · simpa only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map,
            comp_def] using exists_isStar_disc hd hQ₂ hs₂ hnd₂ hccw₂
        · simpa only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map,
            comp_def] using hS.completion.exists_star hd hQ hf hinj hw }
  obtain ⟨he₁, hc₁⟩ := hS.colour_lower
  obtain ⟨he₂, hc₂⟩ := hS.colour_upper
  have v₁' : HasValue G' h (Q ∩ lowerSide n b) (V ++ X) a₁ :=
    hc₁ ▸ .vertex v₁ z₁ he₁ hs₁
  have hc₂' : G'.vertexColour v₂ ≫ castLine (he₂.trans hcol.symm) =
      (show 𝟙_ C ⟶ legsObj (revFlip flipLeg X ++ W) from a₂) := by
    have := congrArg (· ≫ castLine hcol.symm) hc₂
    simp only [castLine, Category.assoc, eqToHom_trans] at this
    exact this.trans ((Category.assoc _ _ _).trans
      ((congrArg _ (eqToHom_trans _ _)).trans (Category.comp_id _)))
  have v₂' : HasValue G' h (Q ∩ upperSide n b) (revFlip flipLeg X ++ W) a₂ := by
    have hv := HasValue.vertex (G := G') (h := h) (L := revFlip flipLeg X ++ W) v₂ z₂
      (he₂.trans hcol.symm) (hrev ▸ hs₂)
    exact hc₂' ▸ hv
  exact ⟨G'', v₁, v₂, hS.completion.agreeOutside hd hQ hP hf hinj, hs₁, hrev ▸ hs₂, ⟨he₁, hc₁⟩,
    ⟨he₂.trans hcol.symm, hc₂'⟩, v₁', v₂',
    hc.hasValue_glue v₁' v₂'⟩

end BordismPresentation.StringNets
