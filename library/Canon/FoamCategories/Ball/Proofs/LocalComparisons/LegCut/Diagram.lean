/-
Cutting a segment of a crossing near one of its corners, off the segment.
-/
import Canon.Lemmas.FloerLinks.InnerMoves.Inside
import Canon.Lemmas.FloerLinks.SameLink.Refinement
import Canon.Lemmas.FloerLinks.SameLink.ShrinkCorner
import Canon.Lemmas.FoamCategories.Lasagna.ClearResolutions

/-!
# Cutting at a corner of a crossing

A corner of a crossing is replaced by a point of the open quadrilateral near it, and a plain
segment joins the two.  The result is a diagram with the same crossings and signs, apart again.

## Main definitions

* `FloerLinks.InnerMoves.IsLegPoint`: the points at which one may cut.
* `FloerLinks.InnerMoves.legCut`: the diagram.

## Main results

* `FloerLinks.InnerMoves.exists_isLegPoint`: all points of the quadrilateral near the corner.
* `FloerLinks.InnerMoves.legEnd_eq`: the ends at the corners after the cut.
* `FloerLinks.InnerMoves.crossing_mem_interior`: the double point is inside.
-/

open Set Filter Topology AffineMap Metric GlFoam FoamCat

noncomputable section

namespace FloerLinks.InnerMoves

open SameLink

variable {D : DrawnDiagram}

/-- Where the segments start after the cut; the last is the plain one at the old corner. -/
def legTail (D : DrawnDiagram) (h : CrossingEnd D) (v : ℝ × ℝ) : Fin (D.numEdges + 1) → ℝ × ℝ :=
  Fin.snoc (α := fun _ => ℝ × ℝ) (bif h.2 then D.tail else Function.update D.tail h.edge v)
    (bif h.2 then v else h.corner)

/-- Where the segments end after the cut. -/
def legHead (D : DrawnDiagram) (h : CrossingEnd D) (v : ℝ × ℝ) : Fin (D.numEdges + 1) → ℝ × ℝ :=
  Fin.snoc (α := fun _ => ℝ × ℝ) (bif h.2 then Function.update D.head h.edge v else D.head)
    (bif h.2 then h.corner else v)

/-- The segment of which a segment of the cut diagram is left. -/
def legParent (D : DrawnDiagram) (h : CrossingEnd D) : Fin (D.numEdges + 1) → Fin D.numEdges :=
  Fin.snoc (α := fun _ => Fin D.numEdges) id h.edge

/-- The corners that stay. -/
def otherCorners (h : CrossingEnd D) : Set (ℝ × ℝ) :=
  corners D h.crossing \ {h.corner}

/-- The corners of the crossing after the cut. -/
def legCorners (D : DrawnDiagram) (h : CrossingEnd D) (v : ℝ × ℝ)
    (c : Fin D.numCrossings) : Set (ℝ × ℝ) :=
  {legTail D h v (D.overEdge c).castSucc, legHead D h v (D.overEdge c).castSucc,
    legTail D h v (D.underEdge c).castSucc, legHead D h v (D.underEdge c).castSucc}

/-- The point may replace the corner: it is inside the quadrilateral, the two strands still cross
with the same sign, and the new segment stays out of the new quadrilateral and off the other
strand. -/
structure IsLegPoint (D : DrawnDiagram) (h : CrossingEnd D) (v : ℝ × ℝ) : Prop where
  /-- The point is inside the quadrilateral. -/
  mem : v ∈ interior (convexHull ℝ (corners D h.crossing))
  /-- The strands keep their sense. -/
  turn : 0 < det2 (D.head (D.overEdge h.crossing) - D.tail (D.overEdge h.crossing))
        (D.head (D.underEdge h.crossing) - D.tail (D.underEdge h.crossing)) *
      det2 (legHead D h v (D.overEdge h.crossing).castSucc -
          legTail D h v (D.overEdge h.crossing).castSucc)
        (legHead D h v (D.underEdge h.crossing).castSucc -
          legTail D h v (D.underEdge h.crossing).castSucc)
  /-- They still cross. -/
  crosses : (openSegment ℝ (legTail D h v (D.overEdge h.crossing).castSucc)
      (legHead D h v (D.overEdge h.crossing).castSucc) ∩
    openSegment ℝ (legTail D h v (D.underEdge h.crossing).castSucc)
      (legHead D h v (D.underEdge h.crossing).castSucc)).Nonempty
  /-- The new segment reaches the new quadrilateral at its end alone. -/
  clean : ∀ y ∈ segment ℝ h.corner v, y ∈ convexHull ℝ (insert v (otherCorners h)) → y = v
  /-- It misses the hull of the corners that stay. -/
  apart : Disjoint (segment ℝ h.corner v) (convexHull ℝ (otherCorners h))

section Ends

variable (h : CrossingEnd D) (v : ℝ × ℝ)

/-- The other segments keep their ends. -/
theorem leg_castSucc_of_ne {x : Fin D.numEdges} (hx : x ≠ h.edge) :
    legTail D h v x.castSucc = D.tail x ∧ legHead D h v x.castSucc = D.head x := by
  obtain ⟨z, _ | _⟩ := h <;>
    simp [legTail, legHead, Function.update_of_ne hx]

/-- The ends of the cut segment. -/
theorem leg_ends_edge :
    ({legTail D h v h.edge.castSucc, legHead D h v h.edge.castSucc} : Set (ℝ × ℝ)) =
        {v, h.corner - h.inward} ∧
      ({D.tail h.edge, D.head h.edge} : Set (ℝ × ℝ)) = {h.corner, h.corner - h.inward} := by
  obtain ⟨z, _ | _⟩ := h <;>
    simp [legTail, legHead, CrossingEnd.corner, CrossingEnd.inward, pair_comm]

/-- The new segment. -/
theorem leg_ends_last :
    ({legTail D h v (Fin.last _), legHead D h v (Fin.last _)} : Set (ℝ × ℝ)) = {h.corner, v} := by
  obtain ⟨z, _ | _⟩ := h <;> simp [legTail, legHead, pair_comm]

/-- Segments by their sets of ends. -/
theorem segment_eq_of_pair {a b a' b' : ℝ × ℝ} (e : ({a, b} : Set (ℝ × ℝ)) = {a', b'}) :
    segment ℝ a b = segment ℝ a' b' := by
  rw [← convexHull_pair, e, convexHull_pair]

/-- The corners at other crossings stay. -/
theorem legCorners_of_ne {c : Fin D.numCrossings} (hc : c ≠ h.crossing) :
    legCorners D h v c = corners D c := by
  have ho : D.overEdge c ≠ h.edge := fun e => hc (h.eq_crossing (.inl e.symm))
  have hu : D.underEdge c ≠ h.edge := fun e => hc (h.eq_crossing (.inr e.symm))
  simp only [legCorners, corners, (leg_castSucc_of_ne h v ho).1, (leg_castSucc_of_ne h v ho).2,
    (leg_castSucc_of_ne h v hu).1, (leg_castSucc_of_ne h v hu).2]

end Ends

/-- The other strand at the crossing. -/
def partner (h : CrossingEnd D) : Fin D.numEdges :=
  Sum.elim D.overEdge D.underEdge h.1.swap

/-- It is the segment of the crossing other than the cut one. -/
theorem partner_spec (h : CrossingEnd D) :
    partner h ≠ h.edge ∧ (h.edge = D.overEdge h.crossing ∧ partner h = D.underEdge h.crossing ∨
      h.edge = D.underEdge h.crossing ∧ partner h = D.overEdge h.crossing) := by
  obtain ⟨c | c, b⟩ := h
  · exact ⟨fun e => Sum.inr_ne_inl (D.crossing_injective (a₁ := .inr c) (a₂ := .inl c) e),
      .inl ⟨rfl, rfl⟩⟩
  · exact ⟨fun e => Sum.inl_ne_inr (D.crossing_injective (a₁ := .inl c) (a₂ := .inr c) e),
      .inr ⟨rfl, rfl⟩⟩

/-- The ends of the other strand stay corners. -/
theorem partner_mem_otherCorners (hA : CrossingsApart D) (h : CrossingEnd D) :
    D.tail (partner h) ∈ otherCorners h ∧ D.head (partner h) ∈ otherCorners h := by
  obtain ⟨hne, hor⟩ := partner_spec h
  have hnext : partner h ≠ h.next := fun e => by
    rcases hor with ⟨-, hp⟩ | ⟨-, hp⟩
    · exact (h.isPlain_next hA h.crossing).2 (hp.symm.trans e)
    · exact (h.isPlain_next hA h.crossing).1 (hp.symm.trans e)
  have hoff := h.corner_notMem_segment hA hne hnext
  refine ⟨⟨?_, fun e => hoff ?_⟩, ⟨?_, fun e => hoff ?_⟩⟩
  · rcases hor with ⟨-, hp⟩ | ⟨-, hp⟩ <;> simp [corners, hp]
  · rw [← mem_singleton_iff.1 e]
    exact left_mem_segment ℝ _ _
  · rcases hor with ⟨-, hp⟩ | ⟨-, hp⟩ <;> simp [corners, hp]
  · rw [← mem_singleton_iff.1 e]
    exact right_mem_segment ℝ _ _

/-- The corners of the crossing after the cut. -/
theorem legCorners_crossing (hA : CrossingsApart D) (h : CrossingEnd D) (v : ℝ × ℝ) :
    legCorners D h v h.crossing = insert v (otherCorners h) := by
  obtain ⟨hne, hor⟩ := partner_spec h
  obtain ⟨hp₁, hp₂⟩ := partner_mem_otherCorners hA h
  obtain ⟨e₁, e₂⟩ := leg_ends_edge h v
  obtain ⟨p₁, p₂⟩ := leg_castSucc_of_ne h v hne
  have hnew : legCorners D h v h.crossing =
      {legTail D h v h.edge.castSucc, legHead D h v h.edge.castSucc} ∪
        {D.tail (partner h), D.head (partner h)} := by
    rcases hor with ⟨he, hp⟩ | ⟨he, hp⟩
    · simp only [legCorners, ← he, ← hp, p₁, p₂]
      grind
    · simp only [legCorners, ← he, ← hp, p₁, p₂]
      grind
  have hold : corners D h.crossing =
      {D.tail h.edge, D.head h.edge} ∪ {D.tail (partner h), D.head (partner h)} := by
    rcases hor with ⟨he, hp⟩ | ⟨he, hp⟩
    · simp only [corners, ← he, ← hp]
      grind
    · simp only [corners, ← he, ← hp]
      grind
  have hfar := h.corner_sub_inward_mem
  rw [otherCorners] at hp₁ hp₂ ⊢
  rw [hnew, hold, e₁, e₂]
  rw [hold, e₂] at hp₁ hp₂ hfar
  ext z
  simp only [mem_union, mem_insert_iff, mem_singleton_iff, Set.mem_sdiff] at hp₁ hp₂ hfar ⊢
  grind

/-- Two segments that cross go on crossing when an end of one moves a little. -/
theorem eventually_crossing {A B C E : ℝ × ℝ} (hd : det2 (B - A) (E - C) ≠ 0)
    (hX : (openSegment ℝ A B ∩ openSegment ℝ C E).Nonempty) :
    ∀ᶠ v in 𝓝 A, (openSegment ℝ v B ∩ openSegment ℝ C E).Nonempty := by
  obtain ⟨x, hx, hx'⟩ := hX
  rw [openSegment_eq_image'] at hx hx'
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨t, ht, e⟩ := hx'
  let den : ℝ × ℝ → ℝ := fun v => det2 (B - v) (E - C)
  let S : ℝ × ℝ → ℝ := fun v => det2 (C - v) (E - C) / den v
  let T : ℝ × ℝ → ℝ := fun v => det2 (C - v) (B - v) / den v
  have hcont : ∀ f g : ℝ × ℝ → ℝ × ℝ, Continuous f → Continuous g →
      Continuous fun v => det2 (f v) (g v) := fun f g hf hg => by
    unfold det2
    exact ((continuous_fst.comp hf).mul (continuous_snd.comp hg)).sub
      ((continuous_snd.comp hf).mul (continuous_fst.comp hg))
  have hden : ContinuousAt den A :=
    (hcont _ _ (continuous_const.sub continuous_id) continuous_const).continuousAt
  have hS : ContinuousAt S A :=
    (hcont _ _ (continuous_const.sub continuous_id) continuous_const).continuousAt.div hden hd
  have hT : ContinuousAt T A := (hcont _ _ (continuous_const.sub continuous_id)
    (continuous_const.sub continuous_id)).continuousAt.div hden hd
  have e₁ := congrArg Prod.fst e
  have e₂ := congrArg Prod.snd e
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul] at e₁ e₂
  have hS0 : S A = s := by
    show det2 (C - A) (E - C) / det2 (B - A) (E - C) = s
    rw [div_eq_iff hd]
    simp only [det2, Prod.fst_sub, Prod.snd_sub]
    linear_combination (E.2 - C.2) * e₁ - (E.1 - C.1) * e₂
  have hT0 : T A = t := by
    show det2 (C - A) (B - A) / det2 (B - A) (E - C) = t
    rw [div_eq_iff hd]
    simp only [det2, Prod.fst_sub, Prod.snd_sub]
    linear_combination (B.2 - A.2) * e₁ - (B.1 - A.1) * e₂
  filter_upwards [hden.eventually_ne hd, hS.preimage_mem_nhds (Ioo_mem_nhds (hS0 ▸ hs.1)
      (hS0 ▸ hs.2)), hT.preimage_mem_nhds (Ioo_mem_nhds (hT0 ▸ ht.1) (hT0 ▸ ht.2))]
    with v hv hSv hTv
  refine ⟨v + S v • (B - v), ?_, ?_⟩
  · rw [openSegment_eq_image']
    exact ⟨_, hSv, rfl⟩
  · rw [openSegment_eq_image']
    refine ⟨_, hTv, ?_⟩
    refine Prod.ext ?_ ?_ <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
        Prod.snd_sub, smul_eq_mul, S, T] <;>
      field_simp <;> simp only [den, det2, Prod.fst_sub, Prod.snd_sub] <;> ring

/-- An extreme point is not between another point of a hull and a point of the hull of the
others. -/
theorem notMem_openSegment_of_notMem_hull {z v u : ℝ × ℝ} {R : Set (ℝ × ℝ)}
    (hz : z ∉ convexHull ℝ R) (hv : v ∈ convexHull ℝ (insert z R)) (hvz : v ≠ z)
    (hu : u ∈ convexHull ℝ R) : z ∉ openSegment ℝ v u := by
  rintro ⟨a, b, ha, hb, hab, e⟩
  rw [convexHull_insert (convexHull_nonempty_iff.1 ⟨u, hu⟩)] at hv
  obtain ⟨_, hz', w, hw, p, q, hp, hq, hpq, rfl⟩ := mem_convexJoin.1 hv
  rw [mem_singleton_iff.1 hz'] at e hvz
  rcases hq.eq_or_lt with rfl | hq
  · exact hvz (by rw [show p = 1 by linarith]; simp)
  refine hz ?_
  obtain rfl : p = 1 - q := by linarith
  obtain rfl : b = 1 - a := by linarith
  have hpos : 0 < a * q + (1 - a) := by positivity
  have hmem := convex_convexHull ℝ R hw hu
    (a := a * q / (a * q + (1 - a))) (b := (1 - a) / (a * q + (1 - a)))
    (by positivity) (by positivity) (by rw [← add_div, div_self hpos.ne'])
  convert hmem using 1
  have e' : (a * q + (1 - a)) • z = (a * q) • w + (1 - a) • u := by
    linear_combination (norm := module) -e
  rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul ((a * q + (1 - a))⁻¹),
    mul_smul ((a * q + (1 - a))⁻¹), ← smul_add, ← e', inv_smul_smul₀ hpos.ne']

/-- **All points of the quadrilateral near the corner** may replace it. -/
theorem exists_isLegPoint (h : CrossingEnd D) :
    ∃ ε > 0, ∀ v ∈ interior (convexHull ℝ (corners D h.crossing)), dist v h.corner < ε →
      IsLegPoint D h v := by
  classical
  set c := h.crossing
  have hcl : IsClosed (convexHull ℝ (otherCorners h)) :=
    ((((finite_singleton _).insert _).insert _).insert _).subset sdiff_subset
      |>.isCompact_convexHull ℝ |>.isClosed
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl h.corner h.corner_notMem_others
  have hbase : ∀ x : Fin D.numEdges, legTail D h h.corner x.castSucc = D.tail x ∧
      legHead D h h.corner x.castSucc = D.head x := fun x => by
    rcases eq_or_ne x h.edge with rfl | hx
    · obtain ⟨z, _ | _⟩ := h <;>
        simp [legTail, legHead, CrossingEnd.corner, CrossingEnd.edge]
    · exact leg_castSucc_of_ne h _ hx
  have hct : ∀ x : Fin D.numEdges, Continuous (fun v => legTail D h v x.castSucc) ∧
      Continuous (fun v => legHead D h v x.castSucc) := fun x => by
    rcases eq_or_ne x h.edge with rfl | hx
    · obtain ⟨z, _ | _⟩ := h <;> refine ⟨?_, ?_⟩ <;>
        simp only [legTail, legHead, Fin.snoc_castSucc, Bool.cond_true, Bool.cond_false,
          Function.update_self] <;> fun_prop
    · exact ⟨continuous_const.congr fun v => (leg_castSucc_of_ne h v hx).1.symm,
        continuous_const.congr fun v => (leg_castSucc_of_ne h v hx).2.symm⟩
  have hturn : ∀ᶠ v in 𝓝 h.corner, 0 < det2 (D.head (D.overEdge c) - D.tail (D.overEdge c))
        (D.head (D.underEdge c) - D.tail (D.underEdge c)) *
      det2 (legHead D h v (D.overEdge c).castSucc - legTail D h v (D.overEdge c).castSucc)
        (legHead D h v (D.underEdge c).castSucc - legTail D h v (D.underEdge c).castSucc) := by
    refine Filter.Tendsto.eventually_const_lt ?_ (Continuous.continuousAt ?_).tendsto
    · rw [(hbase _).1, (hbase _).2, (hbase _).1, (hbase _).2]
      exact mul_self_pos.2 (D.crosses c).1
    · unfold det2
      have ho := hct (D.overEdge c)
      have hu := hct (D.underEdge c)
      have a := ho.2.sub ho.1
      have b := hu.2.sub hu.1
      exact continuous_const.mul (((continuous_fst.comp a).mul (continuous_snd.comp b)).sub
        ((continuous_snd.comp a).mul (continuous_fst.comp b)))
  have hcross : ∀ᶠ v in 𝓝 h.corner, (openSegment ℝ (legTail D h v (D.overEdge c).castSucc)
        (legHead D h v (D.overEdge c).castSucc) ∩
      openSegment ℝ (legTail D h v (D.underEdge c).castSucc)
        (legHead D h v (D.underEdge c).castSucc)).Nonempty := by
    obtain ⟨hne, hor⟩ := partner_spec h
    have hedge : ∀ v, openSegment ℝ (legTail D h v h.edge.castSucc)
        (legHead D h v h.edge.castSucc) = openSegment ℝ v (h.corner - h.inward) := fun v => by
      obtain ⟨z, _ | _⟩ := h <;>
        simp [legTail, legHead, CrossingEnd.corner, CrossingEnd.inward, openSegment_symm ℝ]
    have hold : openSegment ℝ h.corner (h.corner - h.inward) =
        openSegment ℝ (D.tail h.edge) (D.head h.edge) := by
      rw [← hedge, (hbase _).1, (hbase _).2]
    have hd : det2 (h.corner - h.inward - h.corner)
        (D.head (partner h) - D.tail (partner h)) ≠ 0 := by
      have hd := (D.crosses c).1
      have key : h.inward = D.head h.edge - D.tail h.edge ∨
          h.inward = D.tail h.edge - D.head h.edge := by
        obtain ⟨z, _ | _⟩ := h <;> simp [CrossingEnd.inward]
      rcases key with key | key <;> rcases hor with ⟨he, hp⟩ | ⟨he, hp⟩ <;>
        rw [key, he, hp] <;> simp only [det2, Prod.fst_sub, Prod.snd_sub] at hd ⊢ <;>
        exact fun e => hd (by linarith)
    have hX : (openSegment ℝ h.corner (h.corner - h.inward) ∩
        openSegment ℝ (D.tail (partner h)) (D.head (partner h))).Nonempty := by
      rw [hold]
      rcases hor with ⟨he, hp⟩ | ⟨he, hp⟩ <;> rw [he, hp]
      · exact (D.crosses c).2
      · rw [inter_comm]
        exact (D.crosses c).2
    filter_upwards [eventually_crossing hd hX] with v hv
    obtain ⟨p₁, p₂⟩ := leg_castSucc_of_ne h v hne
    rw [← hedge, ← p₁, ← p₂] at hv
    rcases hor with ⟨he, hp⟩ | ⟨he, hp⟩ <;> rw [he, hp] at hv
    · exact hv
    · rwa [inter_comm]
  obtain ⟨ε, hε, hev⟩ := Metric.eventually_nhds_iff.1 (hturn.and hcross)
  refine ⟨min ε δ, lt_min hε hδ, fun v hv hd => ?_⟩
  obtain ⟨ht, hc⟩ := hev (hd.trans_le (min_le_left _ _))
  have hsub : segment ℝ h.corner v ⊆ (convexHull ℝ (otherCorners h))ᶜ := fun y hy =>
    hball ((convex_ball h.corner δ).segment_subset (mem_ball_self hδ)
      (mem_ball.2 (hd.trans_le (min_le_right _ _))) hy)
  have hne : (convexHull ℝ (otherCorners h)).Nonempty :=
    ⟨_, subset_convexHull ℝ _ h.corner_sub_inward_mem⟩
  refine ⟨hv, ht, hc, fun y hy hy' => ?_, subset_compl_iff_disjoint_right.1 hsub⟩
  by_contra hyv
  rw [convexHull_insert (convexHull_nonempty_iff.1 hne)] at hy'
  obtain ⟨_, hv', u, hu, hyu⟩ := mem_convexJoin.1 hy'
  rw [mem_singleton_iff.1 hv', segment_eq_image'] at hyu
  rw [segment_symm, segment_eq_image'] at hy
  obtain ⟨α, hα, rfl⟩ := hy
  obtain ⟨β, hβ, hαβ⟩ := hyu
  have hα0 : 0 < α := hα.1.lt_of_ne fun e => hyv (by simp [← e])
  have hvc : v ≠ h.corner := fun e => hyv (by simp [e])
  have hβ0 : 0 < β := hβ.1.lt_of_ne fun e => by
    have h0 : α • (h.corner - v) = 0 := by
      have := hαβ
      simp only [← e, zero_smul, add_zero] at this
      exact left_eq_add.1 this
    exact (smul_eq_zero.1 h0).elim hα0.ne' fun e' => hvc (sub_eq_zero.1 e').symm
  have key : β • (u - v) = α • (h.corner - v) := add_left_cancel hαβ
  rcases le_or_gt α β with hle | hlt
  · refine hsub ?_ hu
    rw [segment_symm, segment_eq_image']
    refine ⟨α / β, ⟨by positivity, (div_le_one hβ0).2 hle⟩, ?_⟩
    show v + (α / β) • (h.corner - v) = u
    rw [div_eq_inv_mul, mul_smul, ← key, inv_smul_smul₀ hβ0.ne', add_sub_cancel]
  · refine notMem_openSegment_of_notMem_hull h.corner_notMem_others
      (convexHull_mono ?_ (interior_subset hv)) hvc hu ?_
    · intro z hz
      exact (em (z = h.corner)).imp id fun e => ⟨hz, e⟩
    · rw [openSegment_eq_image']
      refine ⟨β / α, ⟨by positivity, (div_lt_one hα0).2 hlt⟩, ?_⟩
      show v + (β / α) • (u - v) = h.corner
      rw [div_eq_inv_mul, mul_smul, key, inv_smul_smul₀ hα0.ne', add_sub_cancel]

/-- No corner lies inside the quadrilateral. -/
theorem corner_notMem_interior (h : CrossingEnd D) :
    h.corner ∉ interior (convexHull ℝ (corners D h.crossing)) := by
  intro hh
  let u := h.corner - h.inward
  have hu : u ∈ convexHull ℝ (otherCorners h) := subset_convexHull ℝ _ h.corner_sub_inward_mem
  have hne : u - h.corner ≠ 0 :=
    sub_ne_zero.2 fun e => h.corner_notMem_others (by have hu' := hu; rwa [e] at hu')
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 isOpen_interior _ hh
  set k := r / 2 / ‖u - h.corner‖ with hk'
  have hk : 0 < k := by positivity
  have hw : h.corner - k • (u - h.corner) ∈ convexHull ℝ (corners D h.crossing) :=
    interior_subset (hsub (by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos hk, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hne)]
      linarith))
  refine notMem_openSegment_of_notMem_hull h.corner_notMem_others
    (convexHull_mono (fun z hz => (em (z = h.corner)).imp id fun e => ⟨hz, e⟩) hw)
    (fun e' => hne ((smul_eq_zero.1 (sub_eq_self.1 e')).resolve_left hk.ne')) hu ?_
  rw [openSegment_eq_image']
  refine ⟨k / (1 + k), ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩, ?_⟩
  show _ + (k / (1 + k)) • _ = _
  match_scalars <;> field_simp <;> ring

/-- The first four nodes of a ladder are corners. -/
theorem node_mem_corners {c : Fin D.numCrossings} {k : Fin 8} (hk : k < 4) :
    D.node c k ∈ corners D c := by
  rw [corners, ← D.corner_set c]
  revert hk
  fin_cases k <;> intro hk <;>
    first
    | exact absurd hk (by decide)
    | simp [DrawnDiagram.node, ladderNode]

/-- Every corner of a crossing is the corner of an end. -/
theorem exists_crossingEnd {c : Fin D.numCrossings} {z : ℝ × ℝ} (hz : z ∈ corners D c) :
    ∃ g : CrossingEnd D, g.crossing = c ∧ g.corner = z := by
  rcases hz with rfl | rfl | rfl | rfl
  exacts [⟨(.inl c, false), rfl, rfl⟩, ⟨(.inl c, true), rfl, rfl⟩, ⟨(.inr c, false), rfl, rfl⟩,
    ⟨(.inr c, true), rfl, rfl⟩]

section Cut

variable {h : CrossingEnd D} {v : ℝ × ℝ}

/-- The new point is no corner and no end. -/
theorem IsLegPoint.ne_end (hv : IsLegPoint D h v) (x : Fin D.numEdges) :
    v ≠ D.tail x ∧ v ≠ D.head x := by
  have hcor : ∀ z ∈ corners D h.crossing, z ≠ v := fun z hz e => by
    obtain ⟨g, hg, rfl⟩ := exists_crossingEnd hz
    exact corner_notMem_interior g (by rw [hg, e]; exact hv.mem)
  have key : ∀ z, z = D.tail x ∨ z = D.head x → v ≠ z := fun z hz e => by
    subst e
    by_cases hx : x = D.overEdge h.crossing ∨ x = D.underEdge h.crossing
    · refine hcor v ?_ rfl
      rcases hz with rfl | rfl <;> rcases hx with rfl | rfl <;> simp [corners]
    · push Not at hx
      exact hcor v ((D.quad_edge h.crossing x hx.1 hx.2) ⟨interior_subset hv.mem,
        hz.elim (fun e => e ▸ left_mem_segment ℝ _ _) fun e => e ▸ right_mem_segment ℝ _ _⟩).1 rfl
  exact ⟨key _ (.inl rfl), key _ (.inr rfl)⟩

/-- The segment of the new piece and the moved segment lie in the quadrilateral. -/
theorem IsLegPoint.segments_subset (hv : IsLegPoint D h v) :
    segment ℝ h.corner v ⊆ convexHull ℝ (corners D h.crossing) ∧
      segment ℝ v (h.corner - h.inward) ⊆ convexHull ℝ (corners D h.crossing) :=
  ⟨(convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ h.corner_mem_corners)
      (interior_subset hv.mem),
    (convex_convexHull ℝ _).segment_subset (interior_subset hv.mem)
      (subset_convexHull ℝ _ h.corner_sub_inward_mem.1)⟩

/-- A corner of the old quadrilateral on the moved segment is its far end. -/
theorem IsLegPoint.eq_far (hv : IsLegPoint D h v) {y : ℝ × ℝ}
    (hy : y ∈ segment ℝ v (h.corner - h.inward)) (hy' : y ∈ corners D h.crossing) :
    y = h.corner - h.inward := by
  by_contra hne
  have hint : y ∈ interior (convexHull ℝ (corners D h.crossing)) := by
    rw [← insert_endpoints_openSegment] at hy
    rcases hy with rfl | rfl | hy
    · exact hv.mem
    · exact absurd rfl hne
    · exact (convex_convexHull ℝ _).openSegment_interior_self_subset_interior hv.mem
        (subset_convexHull ℝ _ h.corner_sub_inward_mem.1) hy
  obtain ⟨g, hg, rfl⟩ := exists_crossingEnd hy'
  exact corner_notMem_interior g (by rw [hg]; exact hint)

variable (hA : CrossingsApart D) (hv : IsLegPoint D h v)
include hA hv

omit hv in
/-- The other quadrilaterals miss that of the crossing. -/
theorem disjoint_hulls {c : Fin D.numCrossings} (hc : c ≠ h.crossing) :
    Disjoint (convexHull ℝ (corners D c)) (convexHull ℝ (corners D h.crossing)) := by
  refine disjoint_left.2 fun y hy hy' => ?_
  obtain ⟨h₁, h₂⟩ := D.quad_quad c h.crossing hc ⟨hy, hy'⟩
  obtain ⟨g, hg, rfl⟩ := exists_crossingEnd h₂
  exact g.corner_notMem_hull hA (hg.symm ▸ hc) (subset_convexHull ℝ _ h₁)

omit hA in
/-- The starts differ. -/
theorem legTail_injective : Function.Injective (legTail D h v) := by
  have ht := (isPosition_tail D).injective
  obtain ⟨z, b⟩ := h
  cases b
  · refine Fin.snoc_injective_iff.2 ⟨fun a a' e => ?_, ?_⟩
    · simp only [Bool.cond_false, Function.update_apply] at e
      split_ifs at e with h₁ h₂ h₂
      exacts [h₁.trans h₂.symm, absurd e (hv.ne_end a').1, absurd e.symm (hv.ne_end a).1, ht e]
    · rintro ⟨a, e⟩
      simp only [Bool.cond_false, Function.update_apply, CrossingEnd.corner] at e
      split_ifs at e with h₁
      exacts [(hv.ne_end _).1 e, h₁ (ht e)]
  · refine Fin.snoc_injective_iff.2 ⟨ht, ?_⟩
    rintro ⟨a, e⟩
    exact (hv.ne_end a).1 e.symm

omit hA in
/-- The ends differ. -/
theorem legHead_injective : Function.Injective (legHead D h v) := by
  have ht := D.head_injective
  obtain ⟨z, b⟩ := h
  cases b
  · refine Fin.snoc_injective_iff.2 ⟨fun a a' e => ht e, ?_⟩
    rintro ⟨a, e⟩
    exact (hv.ne_end a).2 e.symm
  · refine Fin.snoc_injective_iff.2 ⟨fun a a' e => ?_, ?_⟩
    · simp only [Bool.cond_true, Function.update_apply] at e
      split_ifs at e with h₁ h₂ h₂
      exacts [h₁.trans h₂.symm, absurd e (hv.ne_end a').2, absurd e.symm (hv.ne_end a).2, ht e]
    · rintro ⟨a, e⟩
      simp only [Bool.cond_true, Function.update_apply, CrossingEnd.corner] at e
      split_ifs at e with h₁
      exacts [(hv.ne_end _).2 e, h₁ (ht e)]

omit hA hv in
/-- A point is a start after the cut when it is the new one or was a start. -/
theorem range_legTail : range (legTail D h v) = insert v (range D.tail) ∧
    range (legHead D h v) = insert v (range D.head) := by
  obtain ⟨z, b⟩ := h
  have key : ∀ (f : Fin D.numEdges → ℝ × ℝ) (e : Fin D.numEdges),
      range (Fin.snoc (α := fun _ => ℝ × ℝ) (Function.update f e v) (f e)) =
        insert v (range f) := fun f e => by
    rw [Fin.range_snoc]
    ext y
    simp only [mem_insert_iff, mem_range, Function.update_apply]
    constructor
    · rintro (rfl | ⟨a, rfl⟩)
      · exact .inr ⟨e, rfl⟩
      · split_ifs
        exacts [.inl rfl, .inr ⟨a, rfl⟩]
    · rintro (rfl | ⟨a, rfl⟩)
      · exact .inr ⟨e, if_pos rfl⟩
      · rcases eq_or_ne a e with rfl | hne
        exacts [.inl rfl, .inr ⟨a, if_neg hne⟩]
  cases b
  · exact ⟨key _ _, Fin.range_snoc ..⟩
  · exact ⟨Fin.range_snoc .., key _ _⟩

omit hA hv in
/-- Starts and ends are those of the parent, or the new point. -/
theorem legTail_parent (x : Fin (D.numEdges + 1)) :
    (legTail D h v x = v ∧ legParent D h x = h.edge ∨
        legTail D h v x = D.tail (legParent D h x)) ∧
      (legHead D h v x = v ∧ legParent D h x = h.edge ∨
        legHead D h v x = D.head (legParent D h x)) := by
  obtain ⟨z, b⟩ := h
  induction x using Fin.lastCases with
  | last => cases b <;> simp [legTail, legHead, legParent, CrossingEnd.corner]
  | cast x =>
    cases b <;> simp [legTail, legHead, legParent, Function.update_apply] <;> tauto

/-- **The cut diagram.** -/
def legCut : DrawnDiagram where
  numEdges := D.numEdges + 1
  tail := legTail D h v
  head := legHead D h v
  colour x := D.colour (legParent D h x)
  colour_pos _ := D.colour_pos _
  tail_ne_head x := by
    induction x using Fin.lastCases with
    | last =>
      intro e
      have h2 : ({h.corner, v} : Set (ℝ × ℝ)).Subsingleton := by
        rw [← leg_ends_last h v, e]
        simp
      obtain ⟨z, b⟩ := h
      cases b
      exacts [(hv.ne_end _).1 (h2 (mem_insert _ _) (mem_insert_of_mem _ rfl)).symm,
        (hv.ne_end _).2 (h2 (mem_insert _ _) (mem_insert_of_mem _ rfl)).symm]
    | cast x =>
      rcases eq_or_ne x h.edge with rfl | hx
      · intro e
        have h2 : ({v, h.corner - h.inward} : Set (ℝ × ℝ)).Subsingleton := by
          rw [← (leg_ends_edge h v).1, e]
          simp
        have hh := h2 (mem_insert v _) (mem_insert_of_mem _ rfl)
        exact disjoint_left.1 hv.apart (right_mem_segment ℝ _ _)
          (hh ▸ subset_convexHull ℝ _ h.corner_sub_inward_mem)
      · rw [(leg_castSucc_of_ne h v hx).1, (leg_castSucc_of_ne h v hx).2]
        exact D.tail_ne_head x
  existsUnique_next x := by
    have hm : legHead D h v x ∈ range (legTail D h v) := by
      rw [range_legTail.1]
      have := (range_legTail (h := h) (v := v)).2.subset (mem_range_self x)
      refine this.imp id ?_
      rintro ⟨a, ha⟩
      exact ⟨D.succEdge a, (D.tail_succEdge a).trans ha⟩
    obtain ⟨y, hy⟩ := hm
    exact ⟨y, hy, fun y' hy' => legTail_injective hv (hy'.trans hy.symm)⟩
  existsUnique_prev x := by
    have hm : legTail D h v x ∈ range (legHead D h v) := by
      rw [range_legTail.2]
      have := (range_legTail (h := h) (v := v)).1.subset (mem_range_self x)
      refine this.imp id ?_
      rintro ⟨a, ha⟩
      obtain ⟨z, hz, -⟩ := D.existsUnique_prev a
      exact ⟨z, hz.trans ha⟩
    obtain ⟨y, hy⟩ := hm
    exact ⟨y, hy, fun y' hy' => legHead_injective hv (hy'.trans hy.symm)⟩
  colour_next x x' e := by
    rcases (legTail_parent (v := v) x').1 with ⟨h₁, p₁⟩ | h₁ <;>
      rcases (legTail_parent (v := v) x).2 with ⟨h₂, p₂⟩ | h₂
    · rw [p₁, p₂]
    · exact absurd (h₁.symm.trans (e.trans h₂)) (hv.ne_end _).2
    · exact absurd (h₂.symm.trans (e.symm.trans h₁)) (hv.ne_end _).1
    · exact D.colour_next _ _ (h₁.symm.trans (e.trans h₂))
  numCrossings := D.numCrossings
  overEdge c := (D.overEdge c).castSucc
  underEdge c := (D.underEdge c).castSucc
  crossing_injective := by
    convert (Fin.castSucc_injective _).comp D.crossing_injective using 1
    funext x
    rcases x with c | c <;> rfl
  crosses c := by
    rcases eq_or_ne c h.crossing with rfl | hc
    · exact ⟨fun e => by simpa [e] using hv.turn, hv.crosses⟩
    · have ho : D.overEdge c ≠ h.edge := fun e => hc (h.eq_crossing (.inl e.symm))
      have hu : D.underEdge c ≠ h.edge := fun e => hc (h.eq_crossing (.inr e.symm))
      rw [(leg_castSucc_of_ne h v ho).1, (leg_castSucc_of_ne h v ho).2,
        (leg_castSucc_of_ne h v hu).1, (leg_castSucc_of_ne h v hu).2]
      exact D.crosses c
  meet x x' hne hc := by
    -- a point of a segment at the cut crossing and of a segment that is none
    have others : ∀ a : Fin D.numEdges, a ≠ h.edge → a ≠ partner h → ∀ y ∈ segment ℝ (D.tail a)
        (D.head a), y ∈ convexHull ℝ (corners D h.crossing) →
        y ∈ corners D h.crossing ∧ y ∈ ({D.tail a, D.head a} : Set (ℝ × ℝ)) := by
      intro a h₁ h₂ y hy hy'
      obtain ⟨-, hor⟩ := partner_spec h
      rcases hor with ⟨he, hp⟩ | ⟨he, hp⟩
      · exact D.quad_edge h.crossing a (he ▸ h₁) (hp ▸ h₂) ⟨hy', hy⟩
      · exact D.quad_edge h.crossing a (hp ▸ h₂) (he ▸ h₁) ⟨hy', hy⟩
    obtain ⟨hsub, hsub'⟩ := hv.segments_subset
    have pe : ∀ a b, (∀ c, ¬((D.overEdge c).castSucc = a ∧ (D.underEdge c).castSucc = b) ∧
        ¬((D.overEdge c).castSucc = b ∧ (D.underEdge c).castSucc = a)) →
        (a = h.edge.castSucc ∧ b = (partner h).castSucc) → False := by
      rintro a b hc ⟨rfl, rfl⟩
      obtain ⟨-, ⟨he, hp⟩ | ⟨he, hp⟩⟩ := partner_spec h
      · exact (hc h.crossing).1 ⟨by rw [he], by rw [hp]⟩
      · exact (hc h.crossing).2 ⟨by rw [hp], by rw [he]⟩
    have main : ∀ a : Fin D.numEdges, ∀ b : Fin (D.numEdges + 1), a.castSucc ≠ b →
        (∀ c, ¬((D.overEdge c).castSucc = a.castSucc ∧ (D.underEdge c).castSucc = b) ∧
          ¬((D.overEdge c).castSucc = b ∧ (D.underEdge c).castSucc = a.castSucc)) →
        (b = Fin.last _ ∨ a = h.edge ∨ ∃ b', b' ≠ h.edge ∧ b = b'.castSucc ∧ a ≠ h.edge) →
        segment ℝ (legTail D h v a.castSucc) (legHead D h v a.castSucc) ∩
            segment ℝ (legTail D h v b) (legHead D h v b) ⊆
          ({legTail D h v a.castSucc, legHead D h v a.castSucc} : Set (ℝ × ℝ)) ∩
            {legTail D h v b, legHead D h v b} := by
      rintro a b hab hc hcase y ⟨hy, hy'⟩
      obtain ⟨ed, ed'⟩ := leg_ends_edge h v
      induction b using Fin.lastCases with
      | last =>
        rw [leg_ends_last]
        rw [segment_eq_of_pair (leg_ends_last h v)] at hy'
        rcases eq_or_ne a h.edge with rfl | ha
        · rw [ed]
          rw [segment_eq_of_pair ed] at hy
          obtain rfl := hv.clean y hy' ((convex_convexHull ℝ _).segment_subset
            (subset_convexHull ℝ _ (mem_insert _ _))
            (subset_convexHull ℝ _ (mem_insert_of_mem _ h.corner_sub_inward_mem)) hy)
          exact ⟨mem_insert _ _, mem_insert_of_mem _ rfl⟩
        · obtain ⟨t, t'⟩ := leg_castSucc_of_ne h v ha
          rw [t, t'] at hy ⊢
          rcases eq_or_ne a (partner h) with rfl | hp
          · obtain ⟨hp₁, hp₂⟩ := partner_mem_otherCorners hA h
            exact absurd ((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hp₁)
              (subset_convexHull ℝ _ hp₂) hy) (disjoint_left.1 hv.apart hy')
          · obtain ⟨h₁, h₂⟩ := others a ha hp y hy (hsub hy')
            refine ⟨h₂, ?_⟩
            by_contra hyc
            refine disjoint_left.1 hv.apart hy' (subset_convexHull ℝ _ ⟨h₁, fun e => ?_⟩)
            exact hyc (.inl e)
      | cast b =>
        rcases eq_or_ne a h.edge with rfl | ha
        · have hb : b ≠ h.edge := fun e => hab (by rw [e])
          have hb' : b ≠ partner h := fun e => pe _ _ hc ⟨rfl, by rw [e]⟩
          obtain ⟨t, t'⟩ := leg_castSucc_of_ne h v hb
          rw [t, t'] at hy' ⊢
          rw [ed]
          rw [segment_eq_of_pair ed] at hy
          obtain ⟨h₁, h₂⟩ := others b hb hb' y hy' (hsub' hy)
          exact ⟨mem_insert_of_mem _ (hv.eq_far hy h₁), h₂⟩
        · obtain ⟨b', hb', hbb, -⟩ :=
            (hcase.resolve_left (Fin.castSucc_lt_last b).ne).resolve_left ha
          obtain rfl := Fin.castSucc_injective _ hbb
          obtain ⟨t, t'⟩ := leg_castSucc_of_ne h v ha
          obtain ⟨u, u'⟩ := leg_castSucc_of_ne h v hb'
          rw [t, t'] at hy ⊢
          rw [u, u'] at hy' ⊢
          refine D.meet a b (fun e => hab (by rw [e])) (fun c => ⟨fun e => ?_, fun e => ?_⟩)
            ⟨hy, hy'⟩
          exacts [(hc c).1 ⟨by rw [e.1], by rw [e.2]⟩, (hc c).2 ⟨by rw [e.1], by rw [e.2]⟩]
    induction x using Fin.lastCases with
    | last =>
      induction x' using Fin.lastCases with
      | last => exact absurd rfl hne
      | cast b =>
        rw [inter_comm, inter_comm ({_, _} : Set (ℝ × ℝ))]
        exact main b _ (Ne.symm hne) (fun c => ⟨(hc c).2, (hc c).1⟩) (.inl rfl)
    | cast a =>
      induction x' using Fin.lastCases with
      | last => exact main a _ hne hc (.inl rfl)
      | cast b =>
        rcases eq_or_ne a h.edge with ha | ha
        · exact main a _ hne hc (.inr (.inl ha))
        rcases eq_or_ne b h.edge with hb | hb
        · rw [inter_comm, inter_comm ({_, _} : Set (ℝ × ℝ))]
          exact main b _ (Ne.symm hne) (fun c => ⟨(hc c).2, (hc c).1⟩) (.inr (.inl hb))
        · exact main a _ hne hc (.inr (.inr ⟨b, hb, rfl, ha⟩))
  quad_edge c x ho hu := by
    show convexHull ℝ (legCorners D h v c) ∩ _ ⊆ legCorners D h v c ∩ _
    rintro y ⟨hy, hy'⟩
    obtain ⟨hsub, hsub'⟩ := hv.segments_subset
    obtain ⟨ed, -⟩ := leg_ends_edge h v
    rcases eq_or_ne c h.crossing with rfl | hc
    · have hC := legCorners_crossing hA h v
      rw [hC] at hy ⊢
      have hold : convexHull ℝ (insert v (otherCorners h)) ⊆
          convexHull ℝ (corners D h.crossing) :=
        convexHull_min (insert_subset (interior_subset hv.mem)
          (sdiff_subset.trans (subset_convexHull ℝ _))) (convex_convexHull ℝ _)
      induction x using Fin.lastCases with
      | last =>
        rw [leg_ends_last]
        rw [segment_eq_of_pair (leg_ends_last h v)] at hy'
        obtain rfl := hv.clean y hy' hy
        exact ⟨mem_insert _ _, mem_insert_of_mem _ rfl⟩
      | cast a =>
        have ha : a ≠ D.overEdge h.crossing ∧ a ≠ D.underEdge h.crossing :=
          ⟨fun e => ho (by rw [e]), fun e => hu (by rw [e])⟩
        have hae : a ≠ h.edge := fun e => by
          obtain ⟨-, ⟨he, -⟩ | ⟨he, -⟩⟩ := partner_spec h
          exacts [ha.1 (e.trans he), ha.2 (e.trans he)]
        rw [(leg_castSucc_of_ne h v hae).1, (leg_castSucc_of_ne h v hae).2] at hy' ⊢
        obtain ⟨h₁, h₂⟩ := D.quad_edge h.crossing a ha.1 ha.2 ⟨hold hy, hy'⟩
        refine ⟨mem_insert_of_mem _ ⟨h₁, ?_⟩, h₂⟩
        rintro rfl
        exact (hv.ne_end h.edge).elim fun e₁ e₂ => by
          have := hv.clean _ (left_mem_segment ℝ _ _) hy
          rcases h.corner_mem_edge with e | e
          exacts [e₁ (this.symm.trans e), e₂ (this.symm.trans e)]
    · have hdis := disjoint_left.1 (disjoint_hulls hA hc)
      rw [legCorners_of_ne h v hc] at hy ⊢
      induction x using Fin.lastCases with
      | last =>
        rw [segment_eq_of_pair (leg_ends_last h v)] at hy'
        exact absurd (hsub hy') (hdis hy)
      | cast a =>
        rcases eq_or_ne a h.edge with rfl | hae
        · rw [segment_eq_of_pair ed] at hy'
          exact absurd (hsub' hy') (hdis hy)
        rw [(leg_castSucc_of_ne h v hae).1, (leg_castSucc_of_ne h v hae).2] at hy' ⊢
        exact D.quad_edge c a (fun e => ho (by rw [e])) (fun e => hu (by rw [e])) ⟨hy, hy'⟩
  quad_quad c c' hne := by
    show convexHull ℝ (legCorners D h v c) ∩ convexHull ℝ (legCorners D h v c') ⊆
      legCorners D h v c ∩ legCorners D h v c'
    have hold : convexHull ℝ (legCorners D h v h.crossing) ⊆
        convexHull ℝ (corners D h.crossing) := by
      rw [legCorners_crossing hA h v]
      exact convexHull_min (insert_subset (interior_subset hv.mem)
        (sdiff_subset.trans (subset_convexHull ℝ _))) (convex_convexHull ℝ _)
    rintro y ⟨hy, hy'⟩
    rcases eq_or_ne c h.crossing with rfl | hc
    · rw [legCorners_of_ne h v hne.symm] at hy'
      exact absurd (hold hy) (disjoint_left.1 (disjoint_hulls hA hne.symm) hy')
    · rw [legCorners_of_ne h v hc] at hy ⊢
      rcases eq_or_ne c' h.crossing with rfl | hc'
      · exact absurd (hold hy') (disjoint_left.1 (disjoint_hulls hA hc) hy)
      · rw [legCorners_of_ne h v hc'] at hy' ⊢
        exact D.quad_quad c c' hne ⟨hy, hy'⟩

/-- The new segment is plain, and no other segment changes its kind. -/
theorem isPlain_legCut :
    (legCut hA hv).IsPlain (Fin.last _) ∧
      ∀ a : Fin D.numEdges, (legCut hA hv).IsPlain a.castSucc ↔ D.IsPlain a :=
  ⟨fun _ => ⟨(Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne⟩,
    fun _ => ⟨fun hp c => ⟨fun e => (hp c).1 (congrArg Fin.castSucc e),
        fun e => (hp c).2 (congrArg Fin.castSucc e)⟩,
      fun hp c => ⟨fun e => (hp c).1 (Fin.castSucc_injective _ e),
        fun e => (hp c).2 (Fin.castSucc_injective _ e)⟩⟩⟩

/-- Colours are kept. -/
theorem isUncoloured_legCut (hD : D.IsUncoloured) : (legCut hA hv).IsUncoloured :=
  fun _ => hD _

/-- A segment whose parent is plain is plain. -/
theorem isPlain_of_legParent {x : Fin (D.numEdges + 1)} (hx : D.IsPlain (legParent D h x)) :
    (legCut hA hv).IsPlain x := by
  induction x using Fin.lastCases with
  | last => exact (isPlain_legCut hA hv).1
  | cast a => exact ((isPlain_legCut hA hv).2 a).2 (by simpa [legParent] using hx)

/-- Crossings stay apart. -/
theorem crossingsApart_legCut : CrossingsApart (legCut hA hv) := by
  intro x x' e
  change legTail D h v x' = legHead D h v x at e
  rcases (legTail_parent (v := v) x').1 with ⟨h₁, -⟩ | h₁ <;>
    rcases (legTail_parent (v := v) x).2 with ⟨h₂, -⟩ | h₂
  · -- of the two segments at the new point one is new
    by_contra hno
    push Not at hno
    induction x using Fin.lastCases with
    | last => exact hno.1 (isPlain_legCut hA hv).1
    | cast a =>
      induction x' using Fin.lastCases with
      | last => exact hno.2 (isPlain_legCut hA hv).1
      | cast b =>
        have key : ∀ c : Fin D.numEdges, c ≠ h.edge → v ≠ legTail D h v c.castSucc ∧
            v ≠ legHead D h v c.castSucc := fun c hc => by
          rw [(leg_castSucc_of_ne h v hc).1, (leg_castSucc_of_ne h v hc).2]
          exact hv.ne_end c
        rcases eq_or_ne b h.edge with rfl | hb
        · rcases eq_or_ne a h.edge with rfl | ha
          · exact (legCut hA hv).tail_ne_head _ (h₁.trans h₂.symm)
          · exact (key a ha).2 h₂.symm
        · exact (key b hb).1 h₁.symm
  · exact absurd (h₁.symm.trans (e.trans h₂)) (hv.ne_end _).2
  · exact absurd (h₂.symm.trans (e.symm.trans h₁)) (hv.ne_end _).1
  · exact (hA _ _ (h₁.symm.trans (e.trans h₂))).imp (isPlain_of_legParent hA hv)
      (isPlain_of_legParent hA hv)

/-- The signs are kept. -/
theorem isPositive_legCut (c : Fin D.numCrossings) :
    (legCut hA hv).IsPositive c ↔ D.IsPositive c := by
  show 0 < det2 _ _ ↔ 0 < det2 _ _
  rcases eq_or_ne c h.crossing with rfl | hc
  · rcases mul_pos_iff.1 hv.turn with h1 | h1
    exacts [iff_of_true h1.2 h1.1, iff_of_false h1.2.not_gt h1.1.not_gt]
  · have ho : D.overEdge c ≠ h.edge := fun e => hc (h.eq_crossing (.inl e.symm))
    have hu : D.underEdge c ≠ h.edge := fun e => hc (h.eq_crossing (.inr e.symm))
    show 0 < det2 (legHead D h v (D.overEdge c).castSucc - legTail D h v (D.overEdge c).castSucc)
      (legHead D h v (D.underEdge c).castSucc - legTail D h v (D.underEdge c).castSucc) ↔ _
    rw [(leg_castSucc_of_ne h v ho).1, (leg_castSucc_of_ne h v ho).2,
      (leg_castSucc_of_ne h v hu).1, (leg_castSucc_of_ne h v hu).2]

omit hv in
/-- The corners after the cut. -/
theorem legEnd_eq (v : ℝ × ℝ) (g : CrossingEnd D) :
    (bif g.2 then legHead D h v g.edge.castSucc else legTail D h v g.edge.castSucc) =
      if g.corner = h.corner then v else g.corner := by
  rcases eq_or_ne g h with rfl | hgh
  · obtain ⟨z, b⟩ := g
    cases b <;> simp [legTail, legHead, CrossingEnd.corner]
  rw [if_neg fun e => hgh (CrossingEnd.corner_injective hA e)]
  rcases eq_or_ne g.edge h.edge with he | he
  · have hb : g.2 ≠ h.2 := fun hb => hgh (g.eq_of_edge_eq he hb)
    obtain ⟨z, b⟩ := g
    obtain ⟨z', b'⟩ := h
    cases b <;> cases b' <;>
      simp [legTail, legHead, CrossingEnd.corner, he] at hb ⊢
  · obtain ⟨z, b⟩ := g
    cases b <;> simp [(leg_castSucc_of_ne h v he).1, (leg_castSucc_of_ne h v he).2,
      CrossingEnd.corner]

/-- The corners of the ladders are those of the ends, before and after the cut; the lower two are
starts. -/
theorem exists_end_node (d : Fin D.numCrossings) {j : Fin 8} (hj : j < 4) :
    ∃ g : CrossingEnd D, g.crossing = d ∧ D.node d j = g.corner ∧
      (legCut hA hv).node d j =
        (bif g.2 then legHead D h v g.edge.castSucc else legTail D h v g.edge.castSucc) ∧
      (j < 2 ↔ g.2 = false) := by
  classical
  have hl : (legCut hA hv).leftStrand d = (D.leftStrand d).castSucc := by
    unfold DrawnDiagram.leftStrand
    simp only [isPositive_legCut hA hv d]
    split_ifs <;> rfl
  have hr : (legCut hA hv).rightStrand d = (D.rightStrand d).castSucc := by
    unfold DrawnDiagram.rightStrand
    simp only [isPositive_legCut hA hv d]
    split_ifs <;> rfl
  unfold DrawnDiagram.node
  rw [hl, hr]
  rcases D.strands d with ⟨-, hL, hR⟩ | ⟨-, hL, hR⟩ <;> rw [hL, hR] <;> fin_cases j <;>
    first
    | exact absurd hj (by decide)
    | exact ⟨(.inl d, false), rfl, rfl, rfl,
        iff_of_true (by decide) rfl⟩
    | exact ⟨(.inr d, false), rfl, rfl, rfl,
        iff_of_true (by decide) rfl⟩
    | exact ⟨(.inl d, true), rfl, rfl, rfl,
        iff_of_false (by decide) Bool.noConfusion⟩
    | exact ⟨(.inr d, true), rfl, rfl, rfl,
        iff_of_false (by decide) Bool.noConfusion⟩

omit hA in
/-- Moving the new point moves the starts and ends at it alone. -/
theorem leg_eq_update (w : ℝ × ℝ) (x : Fin (D.numEdges + 1)) :
    legTail D h w x = Function.update (fun y => y) v w (legTail D h v x) ∧
      legHead D h w x = Function.update (fun y => y) v w (legHead D h v x) := by
  obtain ⟨ha, hb⟩ : (∀ z, v ≠ D.tail z) ∧ ∀ z, v ≠ D.head z :=
    ⟨fun z => (hv.ne_end z).1, fun z => (hv.ne_end z).2⟩
  obtain ⟨z, b⟩ := h
  induction x using Fin.lastCases with
  | last =>
    cases b <;> simp [legTail, legHead, CrossingEnd.corner, Function.update_apply,
      (ha _).symm, (hb _).symm]
  | cast a =>
    rcases eq_or_ne a (CrossingEnd.edge (z, b)) with e | e <;> cases b <;>
      simp_all [legTail, legHead, Function.update_apply, eq_comm]

end Cut

/-- The crossing point is inside the quadrilateral. -/
theorem crossing_mem_interior (c : Fin D.numCrossings) :
    point D (D.overEdge c) (overParam D c) ∈ interior (convexHull ℝ (corners D c)) := by
  set X := point D (D.overEdge c) (overParam D c) with hX
  set H := convexHull ℝ (corners D c)
  have hne : (interior H).Nonempty := ⟨_, node_mem_interior c (k := 4) le_rfl⟩
  by_contra hno
  obtain ⟨ℓ, hℓ⟩ := geometric_hahn_banach_open_point
    (convex_convexHull ℝ _).interior isOpen_interior hno
  have hle : ∀ z ∈ H, ℓ z ≤ ℓ X := fun z hz =>
    closure_minimal (fun w hw => (hℓ w hw).le) (isClosed_le ℓ.continuous continuous_const)
      ((convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hne ▸
        subset_closure hz)
  have hzero : ∀ (e : Fin D.numEdges) (s : ℝ), s ∈ Ioo (0 : ℝ) 1 → point D e s = X →
      D.tail e ∈ H → D.head e ∈ H → ℓ (D.head e - D.tail e) = 0 := fun e s hs he ht hh => by
    have h₁ := hle _ ht
    have h₂ := hle _ hh
    have e' : ℓ X = ℓ (D.tail e) + s * (ℓ (D.head e) - ℓ (D.tail e)) := by
      rw [← he, point_eq, map_add, map_smul, map_sub, smul_eq_mul]
    rw [map_sub]
    nlinarith [hs.1, hs.2]
  have h₁ := hzero _ _ (overParam_mem c) rfl (subset_convexHull ℝ _ (by simp [corners]))
    (subset_convexHull ℝ _ (by simp [corners]))
  have h₂ := hzero _ _ (underParam_mem c) (point_overParam c).symm
    (subset_convexHull ℝ _ (by simp [corners])) (subset_convexHull ℝ _ (by simp [corners]))
  obtain ⟨w, hw⟩ := hne
  have hd := (D.crosses c).1
  set u := D.head (D.overEdge c) - D.tail (D.overEdge c)
  set u' := D.head (D.underEdge c) - D.tail (D.underEdge c)
  have key : det2 u u' • (w - X) = det2 (w - X) u' • u + det2 u (w - X) • u' := by
    refine Prod.ext ?_ ?_ <;>
      simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_sub, Prod.snd_sub] <;> ring
  have e := congrArg ℓ key
  rw [map_add, map_smul, map_smul, map_smul, h₁, h₂, map_sub] at e
  simp only [smul_eq_mul, mul_zero, add_zero] at e
  exact (hℓ w hw).ne (sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left hd))

end FloerLinks.InnerMoves

end
