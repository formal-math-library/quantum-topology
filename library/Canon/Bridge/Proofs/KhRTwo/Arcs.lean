/-
The segments of a drawn link named in the record of its mirror image.
-/
import Canon.Bridge.Proofs.KhRTwo.Over
import Canon.Lemmas.FloerLinks.Picture.CrossingSign

/-!
# Arcs of a drawn link and of its mirror image

The record of the mirror image of a drawn link is drawn on the mirrored link, over the same points
of the plane.  So its crossings are those of the drawn link, with the other sign, and a segment of
the drawn link starts on an edge or a free circle of the record.

## Main definitions

* `KhRTwo.startMark`: the marked point of the record at the start of a segment.

## Main results

* `KhRTwo.exists_crossings`: the crossings.
* `KhRTwo.exists_isAt`: every crossing of the record is at one of the drawn link.
* `KhRTwo.isOver_startMark`: the marked point of a plain segment lies over it.
* `KhRTwo.startMark_succEdge_strand`, `KhRTwo.edge_startMark_strand`: marked points at crossings.
-/

noncomputable section

open FoamCat FoamCat.DrawingCode GlFoam Set Real
open Canon.LinkHomology (MarkedPoint)

namespace KhRTwo

variable {X : DrawnLink}

/-- The mirrored link has the projection of the link. -/
theorem mirrorDrawn_shadow (i : Fin X.numComponents) (t : ℝ) :
    (mirrorDrawn X).link.shadow i t = planeProj (X.link i (2 * π * t)) := rfl

/-- Double points of the mirrored link are those of the link. -/
theorem isDoublePoint_iff {i : Fin X.numComponents} {t : ℝ} :
    (mirrorDrawn X).link.IsDoublePoint (i, t) ↔ IsDouble X.link (X.link i (2 * π * t)) := by
  refine isDoublePoint_iff_exists_ne.trans ⟨?_, ?_⟩
  · rintro ⟨j, s, hs, hne⟩
    exact ⟨mem_iUnion.2 ⟨i, _, rfl⟩, X.link j (2 * π * s), mem_iUnion.2 ⟨j, _, rfl⟩,
      fun e => hne (congrArg Knot.mirrorMap e), hs⟩
  · rintro ⟨-, y, hy, hne, e⟩
    obtain ⟨j, θ, rfl⟩ := mem_iUnion.1 hy
    rw [← mul_div_cancel₀ θ two_pi_pos.ne'] at hne e
    exact ⟨j, θ / (2 * π), e, fun h => hne (Knot.mirrorMap.injective h)⟩

/-! ### Crossings -/

variable {comp : Fin X.diagram.numEdges → Fin X.numComponents} {u : Fin X.diagram.numEdges → ℝ → ℝ}
  (H : IsTracing X.diagram X.link X.chart comp u)

/-- The place of a strand on the mirrored link. -/
def strandParam (H : IsTracing X.diagram X.link X.chart comp u)
    (x : Fin X.diagram.numCrossings × Bool) : Fin X.numComponents × ℝ :=
  (comp (X.diagram.strand x), u (X.diagram.strand x) (H.crossParam x) / (2 * π))

/-- The point of the link at the place of a strand. -/
theorem link_strandParam (x : Fin X.diagram.numCrossings × Bool) :
    X.link (strandParam H x).1 (2 * π * (strandParam H x).2) = H.strandPoint x := by
  rw [strandParam, mul_div_cancel₀ _ two_pi_pos.ne']
  rfl

/-- **The crossings of the record** are those of the diagram, with the other sign. -/
theorem exists_crossings :
    ∃ σ : Fin X.diagram.numCrossings ≃ Fin (mirrorDrawn X).diagram.numCrossings, ∀ c,
      IsAt X c (σ c) ∧ ((mirrorDrawn X).diagram.isPositive (σ c) = true ↔ ¬X.diagram.IsPositive c) ∧
      ∀ l, Canon.SameParam ((mirrorDrawn X).drawing.strand
        (σ c, l == (mirrorDrawn X).diagram.isPositive (σ c))) (strandParam H (c, l)) := by
  set V := (mirrorDrawn X).drawing with hV
  have hsh : ∀ {p q : Fin X.numComponents × ℝ}, Canon.SameParam p q →
      (mirrorDrawn X).link.shadow p.1 p.2 = (mirrorDrawn X).link.shadow q.1 q.2 := by
    rintro ⟨i, s⟩ ⟨j, t⟩ ⟨hij, k, hk⟩
    obtain rfl : i = j := hij
    exact (hk ▸ shadow_add_int (mirrorDrawn X).link i s k).symm
  have hplace : ∀ x p, Placement.IsCrossPoint X.diagram x.1 p →
      (mirrorDrawn X).link.shadow (strandParam H x).1 (strandParam H x).2 = X.chart p :=
    fun x p hp => by rw [mirrorDrawn_shadow, link_strandParam, H.planeProj_strandPoint x hp]
  have hvisit : ∀ x, ∃ y, Canon.SameParam (V.strand y) (strandParam H x) := fun x =>
    (isDoublePoint_iff_strand V).1
      (isDoublePoint_iff.2 (link_strandParam H x ▸ H.isDouble_strandPoint x))
  have fwd : ∀ c, ∃ c', ∀ p, Placement.IsCrossPoint X.diagram c p →
      V.crossingPoint c' = X.chart p := by
    intro c
    obtain ⟨y, hy⟩ := hvisit (c, true)
    exact ⟨y.1, fun p hp => ((shadow_strand V y).symm.trans (hsh hy)).trans
      (hplace (c, true) p hp)⟩
  choose σ hσ using fwd
  have hbij : Function.Bijective σ := by
    refine ⟨fun c d hcd => ?_, fun c' => ?_⟩
    · obtain ⟨p, hp, -⟩ := Placement.exists_crossPoint c
      obtain ⟨q, hq, -⟩ := Placement.exists_crossPoint d
      obtain rfl : p = q := X.chart.injective ((hσ c p hp).symm.trans (hcd ▸ hσ d q hq))
      exact Placement.crossPoint_injective hp hq
    · obtain ⟨x, hx⟩ := H.exists_eq_strandPoint
        (isDoublePoint_iff.1 ((V.mem_range _).1 ⟨(c', true), rfl⟩).2)
      obtain ⟨p, hp, -⟩ := Placement.exists_crossPoint x.1
      refine ⟨x.1, crossingPoint_injective V ((hσ x.1 p hp).trans ?_)⟩
      rw [← H.planeProj_strandPoint x hp, hx, ← shadow_strand V (c', true)]
      rfl
  refine ⟨Equiv.ofBijective σ hbij, fun c => ?_⟩
  change IsAt X c (σ c) ∧ ((mirrorDrawn X).diagram.isPositive (σ c) = true ↔ _) ∧ ∀ l,
    Canon.SameParam (V.strand (σ c, l == (mirrorDrawn X).diagram.isPositive (σ c))) _
  obtain ⟨p, hp, -⟩ := Placement.exists_crossPoint c
  obtain ⟨l₀, hl₀, hover, hunder⟩ := exists_over_under X.diagram c
  have hb : ∀ l, ∃ b, Canon.SameParam (V.strand (σ c, b)) (strandParam H (c, l)) := fun l => by
    obtain ⟨⟨c', b⟩, hy⟩ := hvisit (c, l)
    obtain rfl : c' = σ c := crossingPoint_injective V ((shadow_strand V (c', b)).symm.trans
      ((hsh hy).trans ((hplace (c, l) p hp).trans (hσ c p hp).symm)))
    exact ⟨b, hy⟩
  have hheight : ∀ {l b}, Canon.SameParam (V.strand (σ c, b)) (strandParam H (c, l)) →
      (mirrorDrawn X).link.curve (V.strand (σ c, b)).1 (V.strand (σ c, b)).2 2 =
        -(H.strandPoint (c, l) 2) := by
    rintro l b ⟨hi, k, hk⟩
    rw [← link_strandParam H, ← curve_add_int (mirrorDrawn X).link _ _ k, ← hk, hi]
    rfl
  obtain ⟨b₀, h₀⟩ := hb l₀
  obtain ⟨b₁, h₁⟩ := hb (!l₀)
  have hlt := H.strandPoint_lt c hover hunder
  have hup := V.higher (σ c)
  obtain ⟨rfl, rfl⟩ : b₀ = false ∧ b₁ = true := by
    have e₀ := hheight h₀
    have e₁ := hheight h₁
    cases b₀ <;> cases b₁ <;> first | exact ⟨rfl, rfl⟩ | (exfalso; linarith)
  have hsign : (mirrorDrawn X).diagram.isPositive (σ c) = true ↔ ¬X.diagram.IsPositive c := by
    obtain ⟨P, hP⟩ := X.draws.2.1
    have hderiv : ∀ {l b}, Canon.SameParam (V.strand (σ c, b)) (strandParam H (c, l)) →
        deriv ((mirrorDrawn X).link.shadow (V.strand (σ c, b)).1) (V.strand (σ c, b)).2 =
          deriv (X.link.mirror.toPeriodOne.shadow (strandParam H (c, l)).1)
            (strandParam H (c, l)).2 := by
      rintro l b ⟨hi, k, hk⟩
      rw [hk, ← hi]
      exact (deriv_shadow_add_int (mirrorDrawn X).link _ _ k).symm
    have key := FloerLinks.Picture.det2_pos_iff_planeDet H hP c (!l₀)
    rw [Bool.not_not, hunder, hover] at key
    have hne := (X.diagram.crosses c).1
    rw [V.positive, hderiv h₀, hderiv h₁, Diagram.planeCross_deriv_shadow hP.mirror,
      mul_pos_iff_of_pos_left (by positivity)]
    simp only [strandParam, mul_div_cancel₀ _ two_pi_pos.ne', hunder, hover]
    refine key.symm.trans ?_
    rw [DrawnDiagram.IsPositive, not_lt, hne.le_iff_lt]
    simp only [det2]
    constructor <;> intro h <;> linarith
  refine ⟨⟨p, hp, hσ c p hp⟩, hsign, fun l => ?_⟩
  have hl : ∀ l, (l == (mirrorDrawn X).diagram.isPositive (σ c)) = (l != l₀) := fun l => by
    have : (mirrorDrawn X).diagram.isPositive (σ c) = !l₀ := by
      rw [Bool.eq_iff_iff, hsign, hl₀]; simp
    rw [this]; cases l <;> cases l₀ <;> rfl
  rw [hl]
  rcases eq_or_ne l l₀ with rfl | hne
  · simpa using h₀
  · rwa [bne_iff_ne.2 hne, show l = !l₀ by cases l <;> cases l₀ <;> simp_all]

include H in
/-- The segments after a segment run through its whole component. -/
theorem exists_iterate_param (e : Fin X.diagram.numEdges) (θ : ℝ) :
    ∃ m, ∃ s ∈ Icc (0 : ℝ) 1, X.link (comp e) θ =
      X.link (comp (X.diagram.succEdge^[m] e)) (u (X.diagram.succEdge^[m] e) s) := by
  obtain ⟨m, hm⟩ := X.diagram.exists_iterate_succEdge e
  obtain ⟨T, -, hT, hend, hcov⟩ := H.exists_walk e (i := comp e) (t := u e 0) rfl (m + 1)
  rw [hm] at hend
  obtain ⟨-, k, hk⟩ := X.link.injective hend
  have hk1 : (1 : ℤ) ≤ k := by
    by_contra hk0
    have : (k : ℝ) ≤ 0 := by exact_mod_cast (by omega : k ≤ 0)
    nlinarith [pi_pos, hT m.succ_pos]
  have hperiod : 2 * π ≤ T := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    nlinarith [pi_pos]
  obtain ⟨l, hl⟩ := Reidemeister.exists_int_sub_mem_Ico two_pi_pos (θ - u e 0)
  obtain ⟨j, -, s, hs, he⟩ := hcov (θ - l * (2 * π)) ⟨by linarith [hl.1], by linarith [hl.2]⟩
  exact ⟨j, s, hs, ((X.link.periodic _).sub_int_mul_eq l).symm.trans he⟩

include H in
/-- A plain segment comes after every segment of its component. -/
theorem exists_iterate_eq {e f : Fin X.diagram.numEdges} (hf : X.diagram.IsPlain f)
    (hef : comp e = comp f) : ∃ m, X.diagram.succEdge^[m] e = f := by
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨m, s, hs, hθ⟩ := exists_iterate_param H e (u f (1 / 2))
  refine ⟨m, ?_⟩
  set g := X.diagram.succEdge^[m] e
  have heq : AffineMap.lineMap (X.diagram.tail f) (X.diagram.head f) (1 / 2 : ℝ) =
      AffineMap.lineMap (X.diagram.tail g) (X.diagram.head g) s :=
    X.chart.injective (by rw [← H.proj _ _ hhalf, ← H.proj _ _ hs, ← hθ, hef])
  by_contra hne
  have hmem := (X.diagram.meet f g (Ne.symm hne)
    (fun c => ⟨fun h => (hf c).1 h.1, fun h => (hf c).2 h.2⟩)
    (a := AffineMap.lineMap (X.diagram.tail f) (X.diagram.head f) (1 / 2 : ℝ))
    ⟨by rw [segment_eq_image_lineMap]; exact ⟨_, hhalf, rfl⟩,
      by rw [heq, segment_eq_image_lineMap]; exact ⟨_, hs, rfl⟩⟩).1
  have inj := AffineMap.lineMap_injective ℝ (X.diagram.tail_ne_head f)
  rcases hmem with h0 | h0
  · have := inj (h0.trans (AffineMap.lineMap_apply_zero _ _).symm); norm_num at this
  · have := inj (h0.trans (AffineMap.lineMap_apply_one _ _).symm); norm_num at this

/-- Every crossing of the record is at one of the drawn link. -/
theorem exists_isAt (x : Fin (mirrorDrawn X).diagram.numCrossings) : ∃ c, IsAt X c x := by
  obtain ⟨comp, u, H⟩ := exists_isTracing X.draws
  obtain ⟨σ, hσ⟩ := exists_crossings H
  obtain ⟨c, rfl⟩ := σ.surjective x
  exact ⟨c, (hσ c).1⟩

/-! ### Marked points of segments -/

/-- Points of the link have one marked point. -/
theorem pointAt_congr {i j : Fin X.numComponents} {s t : ℝ} (h : X.link i s = X.link j t) :
    pointAt (mirrorDrawn X) i (s / (2 * π)) = pointAt (mirrorDrawn X) j (t / (2 * π)) := by
  obtain ⟨rfl, k, hk⟩ := X.link.injective h
  rw [show s / (2 * π) = t / (2 * π) + k by
    rw [show s = t + k * (2 * π) by linarith]; field_simp]
  exact pointAt_add_int _ _ k

include H in
/-- Along a stretch of a segment without crossings the marked point is kept. -/
theorem pointAt_stretch (e : Fin X.diagram.numEdges) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b)
    (h : ∀ s ∈ Ioc a b, ¬IsDouble X.link (X.link (comp e) (u e s))) :
    pointAt (mirrorDrawn X) (comp e) (u e b / (2 * π)) =
      pointAt (mirrorDrawn X) (comp e) (u e a / (2 * π)) := by
  have hmono := (H.strictMonoOn e).monotoneOn ha hb hab
  refine pointAt_eq_of_gap (by gcongr) fun w hw hd => ?_
  rw [mem_Ioc, div_lt_iff₀ two_pi_pos, le_div_iff₀ two_pi_pos, mul_comm] at hw
  obtain ⟨s, hs, hsw⟩ := H.exists_param e ha hb hab ⟨hw.1.le, hw.2⟩
  refine h s ⟨hs.1.lt_of_ne ?_, hs.2⟩ (hsw ▸ isDoublePoint_iff.1 hd)
  rintro rfl
  exact hw.1.ne hsw

/-- The marked point at the start of a segment. -/
def startMark (_H : IsTracing X.diagram X.link X.chart comp u) (e : Fin X.diagram.numEdges) :
    MarkedPoint (mirrorDrawn X).diagram.toUnorientedDiagram :=
  pointAt (mirrorDrawn X) (comp e) (u e 0 / (2 * π))

/-- The marked point at the end of a segment. -/
theorem startMark_succEdge (e : Fin X.diagram.numEdges) :
    startMark H (X.diagram.succEdge e) = pointAt (mirrorDrawn X) (comp e) (u e 1 / (2 * π)) :=
  pointAt_congr (H.next _ _ (X.diagram.tail_succEdge e))

/-- A plain segment has one marked point. -/
theorem pointAt_of_isPlain {e : Fin X.diagram.numEdges} (he : X.diagram.IsPlain e) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    pointAt (mirrorDrawn X) (comp e) (u e s / (2 * π)) = startMark H e :=
  pointAt_stretch H e (left_mem_Icc.2 zero_le_one) hs hs.1 fun _ ht =>
    H.not_isDouble_of_isPlain he ⟨ht.1.le, ht.2.trans hs.2⟩

/-- **It lies over the segment.** -/
theorem isOver_startMark {e : Fin X.diagram.numEdges} (he : X.diagram.IsPlain e) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : IsOver (mirrorDrawn X) (startMark H e)
      (X.chart (AffineMap.lineMap (X.diagram.tail e) (X.diagram.head e) s)) := by
  rw [← pointAt_of_isPlain H he hs, ← H.proj e s hs]
  have h := isOver_pointAt (Z := mirrorDrawn X) (i := comp e) (t := u e s / (2 * π)) (by
    rw [isDoublePoint_iff, mul_div_cancel₀ _ two_pi_pos.ne']
    exact H.not_isDouble_of_isPlain he hs)
  rwa [mirrorDrawn_shadow, mul_div_cancel₀ _ two_pi_pos.ne'] at h

section Strand

variable {x : Fin X.diagram.numCrossings × Bool}
  {x' : Fin (mirrorDrawn X).diagram.numCrossings × Bool}
  (hx : Canon.SameParam ((mirrorDrawn X).drawing.strand x') (strandParam H x))
include hx

/-- The segment after a strand starts on the edge by which the strand leaves its crossing. -/
theorem startMark_succEdge_strand : startMark H (X.diagram.succEdge (X.diagram.strand x)) =
    .inl (x'.1, (mirrorDrawn X).diagram.outSlot x'.1 x'.2) := by
  rw [startMark_succEdge, pointAt_stretch H _ (Ioo_subset_Icc_self (H.crossParam_mem x))
    (right_mem_Icc.2 zero_le_one) (H.crossParam_mem x).2.le fun s hs hd =>
      hs.1.ne' (H.eq_crossParam x ⟨(H.crossParam_mem x).1.le.trans hs.1.le, hs.2⟩ hd)]
  exact pointAt_of_isLast ⟨_, le_rfl, hx, by simp⟩

/-- A strand starts on the edge by which it enters its crossing. -/
theorem edge_startMark_strand : ∃ z, startMark H (X.diagram.strand x) = .inl z ∧
    (mirrorDrawn X).diagram.edge z = (x'.1, (mirrorDrawn X).diagram.inSlot x'.1 x'.2) := by
  have hmem := H.crossParam_mem x
  obtain ⟨y, hy⟩ := exists_isLast hx.1 (u (X.diagram.strand x) 0 / (2 * π))
  refine ⟨_, pointAt_of_isLast hy, hy.edge_eq hx (div_lt_div_of_pos_right (H.strictMonoOn _
    (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self hmem) hmem.1) two_pi_pos) fun w hw hd => ?_⟩
  rw [mem_Ioo, div_lt_iff₀ two_pi_pos, lt_div_iff₀ two_pi_pos, mul_comm] at hw
  obtain ⟨s, hs, hsw⟩ := H.exists_param _ (left_mem_Icc.2 zero_le_one)
    (Ioo_subset_Icc_self hmem) hmem.1.le ⟨hw.1.le, hw.2.le⟩
  rw [H.eq_crossParam x ⟨hs.1, hs.2.trans hmem.2.le⟩ (hsw ▸ isDoublePoint_iff.1 hd)] at hsw
  exact hw.2.ne' hsw

end Strand

section Free

variable {e : Fin X.diagram.numEdges} {k : Fin (mirrorDrawn X).diagram.numFreeCircles}

/-- A segment on a free circle is on its component. -/
theorem comp_eq_of_startMark (he : startMark H e = .inr k) :
    ((mirrorDrawn X).drawing.freeCircle k).1 = comp e :=
  freeCircle_of_pointAt_eq he

/-- It is plain. -/
theorem isPlain_of_startMark (he : startMark H e = .inr k) : X.diagram.IsPlain e := by
  by_contra hp
  obtain ⟨x, rfl⟩ := X.diagram.not_isPlain_iff.1 hp
  have h := not_isDoublePoint_freeCircle (mirrorDrawn X).drawing k (strandParam H x).2
  rw [comp_eq_of_startMark H he] at h
  exact h (isDoublePoint_iff.2 (link_strandParam H x ▸ H.isDouble_strandPoint x))

/-- Every free circle has a segment. -/
theorem exists_startMark_eq_inr (k : Fin (mirrorDrawn X).diagram.numFreeCircles) :
    ∃ e, startMark H e = .inr k := by
  obtain ⟨e, s, hs, he⟩ := H.cover ((mirrorDrawn X).drawing.freeCircle k).1 0
  refine ⟨e, ?_⟩
  rw [startMark, ← (X.link.injective he).1]
  exact pointAt_freeCircle k _

/-- The segments of a free circle follow each other. -/
theorem exists_iterate_of_startMark {f : Fin X.diagram.numEdges} (he : startMark H e = .inr k)
    (hf : startMark H f = .inr k) : ∃ m, X.diagram.succEdge^[m] e = f :=
  exists_iterate_eq H (isPlain_of_startMark H hf)
    ((comp_eq_of_startMark H he).symm.trans (comp_eq_of_startMark H hf))

end Free

end KhRTwo

end
