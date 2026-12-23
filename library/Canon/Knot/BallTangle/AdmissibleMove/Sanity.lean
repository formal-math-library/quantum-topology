/-
Tests for the relation between framed oriented tangles given by an admissible local move.
-/
import Canon.Knot.BallTangle.AdmissibleMove
import Canon.Knot.BallTangle.Admissible.Sanity
import Canon.Lemmas.ComplementaryLemmas.Knot.EmbeddedBallIsotopy
import Canon.Lemmas.ComplementaryLemmas.Knot.FramedBow
import Canon.Lemmas.Knot.BallScaling
import Canon.Lemmas.Knot.FramedSwirl
import Canon.Lemmas.Knot.FramedTangleTurn

/-!
# Tests for tangles related by an admissible local move

The marked points of a framed tangle give back its points, its orientation and, on the arcs, the
vectors that point towards the parallel.  Isotopy of framed tangles is reflexive and forgets to
isotopy of the underlying tangles.  A full twist of the framing inside a ball of half the radius
is an admissible local move between two different framed tangles; a move finds a copy of `t` in
the first tangle and leaves a copy of `t'` in the second, and changes nothing outside the ball.
An admissible local move relates the empty tangle to the empty tangle only.  The result of a
move is determined up to isotopy: a tangle isotopic to it and compatible with the first tangle
is a result as well, and the framed swirl comes from the framed diameter, to which it is
isotopic, by the move that changes nothing.  The tangle that is put in is taken up to isotopy too:
a diameter may be replaced by a bow with the same ends that leaves the sphere in another
direction.  A move that replaces a tangle by an isotopic one changes nothing up to a continuous
motion of the ball that fixes the sphere.
-/

namespace Knot.AdmissibleMoveSanity

open Set Metric Knot.BallCurve Knot.BallTangleSanity Knot.FramedBallTangleSanity Knot.FramedExample
  Knot.FramedBallTangle
open scoped ContDiff

variable {c d : EuclideanSpace ℝ (Fin 3)} {r s : ℝ}
  {PI PO QI QO : Set (EuclideanSpace ℝ (Fin 3))}

/-! ### The marked points of a framed tangle -/

/-- The first two entries of a marked point: a point of the tangle with a vector in the direction
of the orientation. -/
theorem mem_tangents_of_mem_figure (T : FramedBallTangle c r PI PO)
    {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ T.figure) : (q.1, q.2.1) ∈ T.toBallTangle.tangents := by
  rcases hq with ⟨i, t, ht, e, a, b, he, -, rfl⟩ | ⟨j, t, e, a, b, he, -, rfl⟩
  · exact Or.inl ⟨i, t, ht, e, he, rfl⟩
  · exact Or.inr ⟨j, t, e, he, rfl⟩

/-- The marked points give back the orientation: the pairs of their first two entries are the
vectors in the direction of the orientation of the underlying tangle. -/
theorem image_figure_eq_tangents (T : FramedBallTangle c r PI PO) :
    (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      (q.1, q.2.1)) '' T.figure = T.toBallTangle.tangents := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact mem_tangents_of_mem_figure T hq
  · rintro (⟨i, t, ht, e, he, rfl⟩ | ⟨j, t, e, he, rfl⟩)
    · exact ⟨_, Or.inl ⟨i, t, ht, e, 1, 0, he, one_pos, rfl⟩, rfl⟩
    · exact ⟨_, Or.inr ⟨j, t, e, 1, 0, he, one_pos, rfl⟩, rfl⟩

/-- The marked points give back the points of the tangle. -/
theorem image_fst_figure (T : FramedBallTangle c r PI PO) :
    Prod.fst '' T.figure = T.toBallTangle.carrier := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact fst_mem_carrier_of_mem_tangents (mem_tangents_of_mem_figure T hq)
  · rintro (hp | hp)
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
      exact ⟨_, Or.inl ⟨i, t, ht, 1, 1, 0, one_pos, one_pos, rfl⟩, rfl⟩
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
      exact ⟨_, Or.inr ⟨j, t, 1, 1, 0, one_pos, one_pos, rfl⟩, rfl⟩

/-- On a tangle without closed components the marked points give back the vectors that point
towards the parallels, which compatibility compares. -/
theorem image_figure_eq_arcFramings (T : FramedBallTangle c r PI PO) (h : T.circles = 0) :
    (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      (q.1, q.2.2)) '' T.figure = T.arcFramings := by
  ext p
  constructor
  · rintro ⟨q, ⟨i, t, ht, e, a, b, -, ha, rfl⟩ | ⟨j, -⟩, rfl⟩
    · exact ⟨i, t, ht, a, b, ha, rfl⟩
    · exact (h ▸ j).elim0
  · rintro ⟨i, t, ht, a, b, ha, rfl⟩
    exact ⟨_, Or.inl ⟨i, t, ht, 1, a, b, one_pos, ha, rfl⟩, rfl⟩

/-- A framed tangle has no marked points exactly when it has no components. -/
theorem figure_eq_empty_iff (T : FramedBallTangle c r PI PO) :
    T.figure = ∅ ↔ T.arcs = 0 ∧ T.circles = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra h0
      have i : Fin T.arcs := ⟨0, Nat.pos_of_ne_zero h0⟩
      have hm : (T.arc i 0, (1 : ℝ) • deriv (T.arc i) 0,
          (1 : ℝ) • T.arcFrame i 0 + (0 : ℝ) • deriv (T.arc i) 0) ∈ T.figure :=
        Or.inl ⟨i, 0, left_mem_Icc.2 zero_le_one, 1, 1, 0, one_pos, one_pos, rfl⟩
      rw [h] at hm
      exact hm
    · by_contra h0
      have j : Fin T.circles := ⟨0, Nat.pos_of_ne_zero h0⟩
      have hm : (T.circle j 0, (1 : ℝ) • deriv (T.circle j) 0,
          (1 : ℝ) • T.circleFrame j 0 + (0 : ℝ) • deriv (T.circle j) 0) ∈ T.figure :=
        Or.inr ⟨j, 0, 1, 1, 0, one_pos, one_pos, rfl⟩
      rw [h] at hm
      exact hm
  · rintro ⟨ha, hc⟩
    refine eq_empty_of_forall_notMem fun q hq => ?_
    rcases hq with ⟨i, -⟩ | ⟨j, -⟩
    · exact (ha ▸ i).elim0
    · exact (hc ▸ j).elim0

/-- The framing is recorded with its side: the opposite of the vector of the framing of an arc is
not among the vectors of its marked points. -/
theorem neg_arcFrame_notMem_figure (T : FramedBallTangle c r PI PO) (i : Fin T.arcs) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (v : EuclideanSpace ℝ (Fin 3)) :
    (T.arc i t, v, -T.arcFrame i t) ∉ T.figure := by
  rintro (⟨i', t', ht', e, a, b, -, ha, h⟩ | ⟨j, t', e, a, b, -, -, h⟩)
  · have h1 : T.arc i t = T.arc i' t' := congrArg Prod.fst h
    have h2 : -T.arcFrame i t = a • T.arcFrame i' t' + b • deriv (T.arc i') t' :=
      congrArg (fun q => q.2.2) h
    exact Knot.AdmissibleSanity.neg_arcFrame_notMem_arcFramings T i ht
      ⟨i', t', ht', a, b, ha, Prod.ext h1 h2⟩
  · exact T.arc_ne_circle i j t ht t' (congrArg Prod.fst h)

/-- The marked points of a tangle lie in its ball, which then has a positive radius. -/
theorem mem_closedBall_of_mem_figure (T : FramedBallTangle c r PI PO)
    {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ T.figure) : q.1 ∈ closedBall c r ∧ 0 < r :=
  ⟨carrier_subset_closedBall _ (fst_mem_carrier_of_mem_tangents
    (mem_tangents_of_mem_figure T hq)),
    radius_pos_of_mem_tangents (mem_tangents_of_mem_figure T hq)⟩

/-! ### Isotopy of framed tangles -/

/-- The image of the marked points of a tangle under the multiplication by a number: the points
and the vectors are multiplied by the number. -/
theorem pushWithin_smul_figure (k : ℝ) (T : FramedBallTangle c r PI PO) :
    pushWithin (closedBall c r) (fun y => k • y) T.figure =
      (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
        (k • q.1, k • q.2.1, k • q.2.2)) '' T.figure := by
  refine image_congr fun q hq => ?_
  obtain ⟨hqB, hr⟩ := mem_closedBall_of_mem_figure T hq
  rw [fderivWithin_smul_closedBall k hr hqB]
  rfl

/-- The identity map moves no marked point. -/
theorem pushWithin_id_figure (T : FramedBallTangle c r PI PO) :
    pushWithin (closedBall c r) (fun y => y) T.figure = T.figure := by
  have h := pushWithin_smul_figure 1 T
  simp only [one_smul] at h
  rw [h]
  exact image_id' _

/-- Every framed tangle is isotopic to itself. -/
theorem isotopic_refl (T : FramedBallTangle c r PI PO) : T.Isotopic T :=
  ⟨Prod.fst, contDiff_fst.contDiffOn, fun _ _ => ⟨contDiff_id.contDiffOn, fun _ hx => hx,
    id, contDiff_id.contDiffOn, fun _ hx => hx, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl,
    fun _ _ _ _ => rfl, pushWithin_id_figure T⟩

/-- Isotopic framed tangles have isotopic underlying tangles: the isotopy of framed tangles is
an isotopy of tangles that carries the framing as well. -/
theorem isotopic_toBallTangle {T T' : FramedBallTangle c r PI PO} (h : T.Isotopic T') :
    T.toBallTangle.Isotopic T'.toBallTangle := by
  obtain ⟨H, hH, hd, h0, hs, hp⟩ := h
  refine ⟨H, hH, hd, h0, hs, ?_, fun q hq => ?_⟩
  · rw [← image_fst_figure T, ← image_fst_figure T', ← hp, pushWithin, image_image, image_image]
  · rw [← image_figure_eq_tangents T] at hq
    obtain ⟨Q, hQ, rfl⟩ := hq
    rw [← image_figure_eq_tangents T', ← hp]
    exact ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩

/-- Isotopy of framed tangles is transitive: the diffeomorphisms of the two families are
composed time by time. -/
theorem isotopic_trans {T T' T'' : FramedBallTangle c r PI PO} (h : T.Isotopic T')
    (h' : T'.Isotopic T'') : T.Isotopic T'' := by
  obtain ⟨H, hH, hd, h0, hs, hp⟩ := h
  obtain ⟨K, hK, kd, k0, ks, kp⟩ := h'
  refine ⟨fun p => K (H p, p.2), ?_, fun u hu => ?_, fun x hx => ?_, fun u hu x hx => ?_, ?_⟩
  · refine hK.comp (hH.prodMk contDiff_snd.contDiffOn) ?_
    rintro ⟨x, u⟩ ⟨hx, hu⟩
    exact ⟨(hd u hu).2.1 hx, hu⟩
  · obtain ⟨h1, h2, g, g1, g2, g3, g4⟩ := hd u hu
    obtain ⟨k1, k2, g', g'1, g'2, g'3, g'4⟩ := kd u hu
    exact ⟨k1.comp h1 h2, fun x hx => k2 (h2 hx), fun x => g (g' x), g1.comp g'1 g'2,
      fun x hx => g2 (g'2 hx), fun x hx => by
        have a : g' (K (H (x, u), u)) = H (x, u) := g'3 (h2 hx)
        have b : g (H (x, u)) = x := g3 hx
        show g (g' (K (H (x, u), u))) = x
        rw [a, b], fun x hx => by
        have a : H (g (g' x), u) = g' x := g4 (g'2 hx)
        have b : K (g' x, u) = x := g'4 hx
        show K (H (g (g' x), u), u) = x
        rw [a, b]⟩
  · show K (H (x, 0), 0) = x
    rw [h0 x hx, k0 x hx]
  · show K (H (x, u), u) = x
    rw [hs u hu x hx, ks u hu x hx]
  · rw [← kp, ← hp]
    simp only [pushWithin, image_image]
    refine image_congr fun q hq => ?_
    obtain ⟨hq1, hr⟩ := mem_closedBall_of_mem_figure T hq
    have e1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have hc := fderivWithin_comp (𝕜 := ℝ) (g := fun x => K (x, 1)) (f := fun x => H (x, 1))
      (s := closedBall c r) (t := closedBall c r) (x := q.1)
      (((kd 1 e1).1.differentiableOn (by simp)) _ ((hd 1 e1).2.1 hq1))
      (((hd 1 e1).1.differentiableOn (by simp)) _ hq1) (hd 1 e1).2.1
      (uniqueDiffWithinAt_closedBall hr hq1)
    show (K (H (q.1, 1), 1),
      fderivWithin ℝ ((fun x => K (x, 1)) ∘ fun x => H (x, 1)) (closedBall c r) q.1 q.2.1,
      fderivWithin ℝ ((fun x => K (x, 1)) ∘ fun x => H (x, 1)) (closedBall c r) q.1 q.2.2) = _
    rw [hc]
    rfl

/-- Isotopic framed tangles have the same number of marked points, none or some: a tangle
isotopic to the empty tangle is empty. -/
theorem figure_eq_empty_iff_of_isotopic {T T' : FramedBallTangle c r PI PO} (h : T.Isotopic T') :
    T.figure = ∅ ↔ T'.figure = ∅ := by
  obtain ⟨H, -, -, -, -, hp⟩ := h
  rw [← hp, pushWithin, image_eq_empty]

/-! ### Moves -/

/-- A move finds a copy of `t` in the first tangle: if the first tangle is empty, then so is
`t`. -/
theorem eq_zero_of_isMove_left {t t' : FramedBallTangle c r PI PO}
    {u u' : FramedBallTangle d s QI QO} (h : IsMove t t' u u')
    (hu : u.arcs = 0 ∧ u.circles = 0) : t.arcs = 0 ∧ t.circles = 0 := by
  obtain ⟨-, -, f, -, -, -, -, -, -, u'', -, h1, -, -⟩ := h
  rw [← figure_eq_empty_iff] at hu ⊢
  rw [hu, pushWithin] at h1
  exact image_eq_empty.1 (h1.trans (eq_empty_of_forall_notMem fun q hq => hq.1))

/-- A move leaves a copy of `t'` in the second tangle: if the second tangle is empty, then so is
`t'`. -/
theorem eq_zero_of_isMove_right {t t' : FramedBallTangle c r PI PO}
    {u u' : FramedBallTangle d s QI QO} (h : IsMove t t' u u')
    (hu : u'.arcs = 0 ∧ u'.circles = 0) : t'.arcs = 0 ∧ t'.circles = 0 := by
  obtain ⟨-, -, f, -, -, -, -, t'', ht, u'', hi, -, h2, -⟩ := h
  rw [← figure_eq_empty_iff] at hu ⊢
  rw [(figure_eq_empty_iff_of_isotopic hi).2 hu, pushWithin] at h2
  exact (figure_eq_empty_iff_of_isotopic ht).2
    (image_eq_empty.1 (h2.trans (eq_empty_of_forall_notMem fun q hq => hq.1)))

/-- A move changes nothing but the copy of `t`: if `t` and `t'` have no marked points, then the
second tangle is isotopic to the first. -/
theorem isotopic_of_isMove_of_figure_eq_empty {t t' : FramedBallTangle c r PI PO}
    {u u' : FramedBallTangle d s QI QO} (h : IsMove t t' u u') (ht : t.figure = ∅)
    (ht' : t'.figure = ∅) : u.Isotopic u' := by
  obtain ⟨-, -, f, -, -, -, -, t'', hi', u'', hi, h1, h2, h3⟩ := h
  have h12 : {q ∈ u.figure | q.1 ∈ f '' closedBall c r} =
      {q ∈ u''.figure | q.1 ∈ f '' closedBall c r} := by
    rw [← h1, ← h2, ht, (figure_eq_empty_iff_of_isotopic hi').1 ht']
  have hu : u.figure = u''.figure := by
    ext q
    by_cases hq : q.1 ∈ f '' closedBall c r
    · exact ⟨fun hm => ((Set.ext_iff.1 h12 q).1 ⟨hm, hq⟩).1,
        fun hm => ((Set.ext_iff.1 h12 q).2 ⟨hm, hq⟩).1⟩
    · have hq' : q.1 ∉ f '' ball c r := fun hb => hq (image_mono ball_subset_closedBall hb)
      exact ⟨fun hm => ((Set.ext_iff.1 h3 q).1 ⟨hm, hq'⟩).1,
        fun hm => ((Set.ext_iff.1 h3 q).2 ⟨hm, hq'⟩).1⟩
  obtain ⟨H, hH, hd, h0, hs, hp⟩ := hi
  exact ⟨H, hH, hd, h0, hs, by rw [hu]; exact hp⟩

/-- There is no move out of a ball without interior. -/
theorem not_isMove_of_nonpos (hr : r ≤ 0) (t t' : FramedBallTangle c r PI PO)
    (u u' : FramedBallTangle d s QI QO) : ¬ IsMove t t' u u' :=
  fun h => absurd h.1 (not_lt.2 hr)

/-- There is no move inside a ball without interior. -/
theorem not_isMove_of_nonpos' (hs : s ≤ 0) (t t' : FramedBallTangle c r PI PO)
    (u u' : FramedBallTangle d s QI QO) : ¬ IsMove t t' u u' :=
  fun h => absurd h.2.1 (not_lt.2 hs)

/-- The empty tangle of the unit ball comes from itself by an admissible local move: the move
that replaces the empty tangle of a ball by itself. -/
theorem isAdmissibleMove_void : void.IsAdmissibleMove void := by
  have hv : void.figure = ∅ := (figure_eq_empty_iff void).2 ⟨rfl, rfl⟩
  have he : ∀ f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      pushWithin (closedBall 0 1) f void.figure =
        {q ∈ void.figure | q.1 ∈ f '' closedBall 0 1} := fun f => by
    rw [hv, pushWithin, image_empty]
    exact (eq_empty_of_forall_notMem fun q hq => hq.1).symm
  exact ⟨Knot.AdmissibleSanity.isCompatible_refl _, 0, 1, ∅, ∅, void, void,
    ⟨Knot.AdmissibleSanity.isCompatible_refl _, isTrivial_void, isTrivial_void⟩, one_pos,
    one_pos, fun x => (1 / 2 : ℝ) • x, contDiffOn_smul _ _, injOn_smul (by norm_num) _,
    fun _ hx => det_fderivWithin_smul_closedBall_pos (by norm_num) one_pos hx,
    mapsTo_smul_closedBall (by norm_num) (by norm_num), void, isotopic_refl _, void,
    isotopic_refl _, he _, he _, rfl⟩

/-- In an admissible pair with an empty first tangle the second tangle is empty as well: it has
the same ends and no closed component. -/
theorem figure_eq_empty_of_isAdmissiblePair {t t' : FramedBallTangle c r PI PO}
    (h : t.IsAdmissiblePair t') (ht : t.figure = ∅) : t'.figure = ∅ := by
  rw [figure_eq_empty_iff] at ht ⊢
  refine ⟨?_, h.2.2.1⟩
  by_contra h0
  have hm : t'.arc ⟨0, Nat.pos_of_ne_zero h0⟩ 0 ∈ PI :=
    t'.range_arc_zero.subset (mem_range_self _)
  obtain ⟨i, -⟩ := t.range_arc_zero.superset hm
  exact (ht.1 ▸ i).elim0

/-- An admissible local move does not create a closed component out of nothing, and does not
delete the only component of a tangle when it is closed. -/
theorem not_isAdmissibleMove_void_loop :
    ¬ void.IsAdmissibleMove loop ∧ ¬ loop.IsAdmissibleMove void := by
  have hv : void.figure = ∅ := (figure_eq_empty_iff void).2 ⟨rfl, rfl⟩
  have hl : loop.figure ≠ ∅ := fun h => one_ne_zero ((figure_eq_empty_iff loop).1 h).2
  constructor
  · rintro ⟨-, c, r, PI, PO, t, t', hp, hm⟩
    have ht : t.figure = ∅ := (figure_eq_empty_iff t).2 (eq_zero_of_isMove_left hm ⟨rfl, rfl⟩)
    have ht' := figure_eq_empty_of_isAdmissiblePair hp ht
    exact hl ((figure_eq_empty_iff_of_isotopic
      (isotopic_of_isMove_of_figure_eq_empty hm ht ht')).1 hv)
  · rintro ⟨-, c, r, PI, PO, t, t', hp, hm⟩
    have ht' : t'.figure = ∅ :=
      (figure_eq_empty_iff t').2 (eq_zero_of_isMove_right hm ⟨rfl, rfl⟩)
    have ht := figure_eq_empty_of_isAdmissiblePair
      (Knot.AdmissibleSanity.isAdmissiblePair_symm hp) ht'
    exact hl ((figure_eq_empty_iff_of_isotopic
      (isotopic_of_isMove_of_figure_eq_empty hm ht ht')).2 hv)

/-- An admissible local move neither makes a tangle out of nothing nor deletes a whole tangle:
of two tangles related by an admissible local move, one is empty exactly when the other is. -/
theorem isAdmissibleMove_empty_iff {u u' : FramedBallTangle d s QI QO}
    (h : u.IsAdmissibleMove u') :
    u.arcs = 0 ∧ u.circles = 0 ↔ u'.arcs = 0 ∧ u'.circles = 0 := by
  obtain ⟨-, c, r, PI, PO, t, t', hp, hm⟩ := h
  rw [← figure_eq_empty_iff, ← figure_eq_empty_iff]
  constructor
  · intro hu
    have ht : t.figure = ∅ :=
      (figure_eq_empty_iff t).2 (eq_zero_of_isMove_left hm ((figure_eq_empty_iff u).1 hu))
    have ht' := figure_eq_empty_of_isAdmissiblePair hp ht
    exact (figure_eq_empty_iff_of_isotopic
      (isotopic_of_isMove_of_figure_eq_empty hm ht ht')).1 hu
  · intro hu
    have ht' : t'.figure = ∅ :=
      (figure_eq_empty_iff t').2 (eq_zero_of_isMove_right hm ((figure_eq_empty_iff u').1 hu))
    have ht := figure_eq_empty_of_isAdmissiblePair
      (Knot.AdmissibleSanity.isAdmissiblePair_symm hp) ht'
    exact (figure_eq_empty_iff_of_isotopic
      (isotopic_of_isMove_of_figure_eq_empty hm ht ht')).2 hu

/-- The result of an admissible local move is determined up to isotopy: a tangle that is isotopic
to the result and compatible with the first tangle comes from the first tangle by an admissible
local move as well. -/
theorem isAdmissibleMove_of_isotopic {u u' u'' : FramedBallTangle d s QI QO}
    (h : u.IsAdmissibleMove u') (hi : u'.Isotopic u'') (hc : u.IsCompatible u'') :
    u.IsAdmissibleMove u'' := by
  obtain ⟨-, c, r, PI, PO, t, t', hp, hr, hs, f, f1, f2, f3, f4, t'', ht, v, hv, e⟩ := h
  exact ⟨hc, c, r, PI, PO, t, t', hp, hr, hs, f, f1, f2, f3, f4, t'', ht, v,
    isotopic_trans hv hi, e⟩

/-- There is no admissible local move on tangles in a ball without interior. -/
theorem not_isAdmissibleMove_of_nonpos (hs : s ≤ 0) (u u' : FramedBallTangle d s QI QO) :
    ¬ u.IsAdmissibleMove u' := by
  rintro ⟨-, c, r, PI, PO, t, t', -, hm⟩
  exact not_isMove_of_nonpos' hs t t' u u' hm

/-- A tangle comes by an admissible local move only from a tangle compatible with it: a quarter
turn of the framing at the ends is not an admissible local move. -/
theorem not_isAdmissibleMove_framedChord_turn :
    ¬ (framedChord 0 one_pos norm_vec_one_zero_zero
        (Knot.AdmissibleSanity.vec_ne_smul_axis (y := 1) (z := 0)
          (Or.inl one_ne_zero))).IsAdmissibleMove
      (framedChord 0 one_pos norm_vec_one_zero_zero
        (Knot.AdmissibleSanity.vec_ne_smul_axis (y := 0) (z := 1) (Or.inr one_ne_zero))) := by
  rintro ⟨hc, -⟩
  rw [Knot.AdmissibleSanity.isCompatible_framedChord_iff 0 one_pos norm_vec_one_zero_zero _ _
    (by rw [inner_vec]; norm_num) (by rw [inner_vec]; norm_num)] at hc
  obtain ⟨a, -, e⟩ := hc
  rw [smul_vec, vec_eq_iff] at e
  norm_num at e

/-! ### A full twist of the framing inside a smaller ball -/

/-- The marked points of the first diameter of the unit ball framed by the vectors
`(0, y t, z t)`, in coordinates. -/
theorem mem_figure_framedAxis_iff {y z : ℝ → ℝ} (hy : ContDiff ℝ ∞ y) (hz : ContDiff ℝ ∞ z)
    (hyz : ∀ t, y t ≠ 0 ∨ z t ≠ 0)
    {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} :
    q ∈ (framedAxis y z hy hz hyz).figure ↔ ∃ t ∈ Icc (0 : ℝ) 1, ∃ e a b : ℝ, 0 < e ∧ 0 < a ∧
      q = (chord 0 1 (vec 1 0 0) t, vec (2 * e) 0 0, vec (2 * b) (a * y t) (a * z t)) := by
  have key : ∀ t e a b : ℝ, (chord 0 1 (vec 1 0 0) t, e • deriv (chord 0 1 (vec 1 0 0)) t,
      a • vec 0 (y t) (z t) + b • deriv (chord 0 1 (vec 1 0 0)) t) =
      (chord 0 1 (vec 1 0 0) t, vec (2 * e) 0 0, vec (2 * b) (a * y t) (a * z t)) := by
    intro t e a b
    rw [deriv_chord_axis]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show e • vec 2 0 0 = vec (2 * e) 0 0
      rw [smul_vec, vec_eq_iff]
      exact ⟨mul_comm _ _, mul_zero _, mul_zero _⟩
    · show a • vec 0 (y t) (z t) + b • vec 2 0 0 = vec (2 * b) (a * y t) (a * z t)
      ext i
      fin_cases i <;> simp [mul_comm]
  constructor
  · rintro (⟨i, t, ht, e, a, b, he, ha, rfl⟩ | ⟨j, -⟩)
    · exact ⟨t, ht, e, a, b, he, ha, key t e a b⟩
    · exact j.elim0
  · rintro ⟨t, ht, e, a, b, he, ha, rfl⟩
    exact Or.inl ⟨(⟨0, one_pos⟩ : Fin 1), t, ht, e, a, b, he, ha, (key t e a b).symm⟩

/-- The multiplication by `1 / 2` moves the point of the first diameter at the time `t` to its
point at the time `t / 2 + 1 / 4`. -/
theorem half_smul_chord (t : ℝ) :
    (1 / 2 : ℝ) • chord 0 1 (vec 1 0 0) t = chord 0 1 (vec 1 0 0) (t / 2 + 1 / 4) := by
  simp only [chord, zero_add, smul_smul]
  congr 1
  ring

/-- The copy of a framed diameter in the ball of half the radius is the part in this ball of
the diameter with the framing run through at twice the speed. -/
theorem pushWithin_half_framedAxis {y z Y Z : ℝ → ℝ} (hy : ContDiff ℝ ∞ y) (hz : ContDiff ℝ ∞ z)
    (hyz : ∀ t, y t ≠ 0 ∨ z t ≠ 0) (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z)
    (hYZ : ∀ t, Y t ≠ 0 ∨ Z t ≠ 0)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, Y (t / 2 + 1 / 4) = y t ∧ Z (t / 2 + 1 / 4) = z t) :
    pushWithin (closedBall 0 1) (fun x => (1 / 2 : ℝ) • x) (framedAxis y z hy hz hyz).figure =
      {q ∈ (framedAxis Y Z hY hZ hYZ).figure |
        q.1 ∈ (fun x : EuclideanSpace ℝ (Fin 3) => (1 / 2 : ℝ) • x) '' closedBall 0 1} := by
  rw [pushWithin_smul_figure]
  ext q
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    obtain ⟨t, ht, e, a, b, he, ha, rfl⟩ := (mem_figure_framedAxis_iff hy hz hyz).1 hQ
    refine ⟨(mem_figure_framedAxis_iff hY hZ hYZ).2 ⟨t / 2 + 1 / 4,
      ⟨by linarith [ht.1], by linarith [ht.2]⟩, e / 2, a / 2, b / 2, by positivity, by positivity,
      ?_⟩, ?_⟩
    · rw [(h t ht).1, (h t ht).2]
      refine Prod.ext (half_smul_chord t) (Prod.ext ?_ ?_)
      · show (1 / 2 : ℝ) • vec (2 * e) 0 0 = vec (2 * (e / 2)) 0 0
        rw [smul_vec, vec_eq_iff]
        refine ⟨by ring, by ring, by ring⟩
      · show (1 / 2 : ℝ) • vec (2 * b) (a * y t) (a * z t) =
          vec (2 * (b / 2)) (a / 2 * y t) (a / 2 * z t)
        rw [smul_vec, vec_eq_iff]
        refine ⟨by ring, by ring, by ring⟩
    · refine mem_image_of_mem _ ?_
      show chord 0 1 (vec 1 0 0) t ∈ closedBall 0 1
      rw [mem_closedBall, dist_chord norm_vec_one_zero_zero, abs_one, one_mul, abs_le]
      constructor <;> linarith [ht.1, ht.2]
  · rintro ⟨hQ, hq⟩
    obtain ⟨σ, hσ, e, a, b, he, ha, rfl⟩ := (mem_figure_framedAxis_iff hY hZ hYZ).1 hQ
    have hd : dist (chord 0 1 (vec 1 0 0) σ) 0 ≤ 1 / 2 :=
      (mem_image_smul_closedBall (by norm_num)).1 hq
    rw [dist_chord norm_vec_one_zero_zero, abs_one, one_mul, abs_le] at hd
    have ht : 2 * σ - 1 / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hd.1], by linarith [hd.2]⟩
    have hσ' : (2 * σ - 1 / 2) / 2 + 1 / 4 = σ := by ring
    have hY' := (h _ ht).1
    have hZ' := (h _ ht).2
    rw [hσ'] at hY' hZ'
    refine ⟨(chord 0 1 (vec 1 0 0) (2 * σ - 1 / 2), vec (2 * (2 * e)) 0 0,
      vec (2 * (2 * b)) (2 * a * y (2 * σ - 1 / 2)) (2 * a * z (2 * σ - 1 / 2))),
      (mem_figure_framedAxis_iff hy hz hyz).2 ⟨_, ht, 2 * e, 2 * a, 2 * b, by positivity,
        by positivity, rfl⟩, ?_⟩
    rw [hY', hZ']
    refine Prod.ext ((half_smul_chord _).trans (by rw [hσ'])) (Prod.ext ?_ ?_)
    · show (1 / 2 : ℝ) • vec (2 * (2 * e)) 0 0 = vec (2 * e) 0 0
      rw [smul_vec, vec_eq_iff]
      refine ⟨by ring, by ring, by ring⟩
    · show (1 / 2 : ℝ) • vec (2 * (2 * b)) (2 * a * y (2 * σ - 1 / 2))
        (2 * a * z (2 * σ - 1 / 2)) = vec (2 * b) (a * y (2 * σ - 1 / 2)) (a * z (2 * σ - 1 / 2))
      rw [smul_vec, vec_eq_iff]
      refine ⟨by ring, by ring, by ring⟩

/-- Two framings of the first diameter that agree outside the open ball of half the radius give
the same marked points there. -/
theorem outside_half_framedAxis {Y Z Y' Z' : ℝ → ℝ} (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z)
    (hYZ : ∀ t, Y t ≠ 0 ∨ Z t ≠ 0) (hY' : ContDiff ℝ ∞ Y') (hZ' : ContDiff ℝ ∞ Z')
    (hYZ' : ∀ t, Y' t ≠ 0 ∨ Z' t ≠ 0)
    (h : ∀ σ ∈ Icc (0 : ℝ) 1, σ ∉ Ioo (1 / 4 : ℝ) (3 / 4) → Y σ = Y' σ ∧ Z σ = Z' σ) :
    {q ∈ (framedAxis Y Z hY hZ hYZ).figure |
        q.1 ∉ (fun x : EuclideanSpace ℝ (Fin 3) => (1 / 2 : ℝ) • x) '' ball 0 1} =
      {q ∈ (framedAxis Y' Z' hY' hZ' hYZ').figure |
        q.1 ∉ (fun x : EuclideanSpace ℝ (Fin 3) => (1 / 2 : ℝ) • x) '' ball 0 1} := by
  have key : ∀ {Y Z Y' Z' : ℝ → ℝ} (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z)
      (hYZ : ∀ t, Y t ≠ 0 ∨ Z t ≠ 0) (hY' : ContDiff ℝ ∞ Y') (hZ' : ContDiff ℝ ∞ Z')
      (hYZ' : ∀ t, Y' t ≠ 0 ∨ Z' t ≠ 0),
      (∀ σ ∈ Icc (0 : ℝ) 1, σ ∉ Ioo (1 / 4 : ℝ) (3 / 4) → Y σ = Y' σ ∧ Z σ = Z' σ) →
      {q ∈ (framedAxis Y Z hY hZ hYZ).figure |
        q.1 ∉ (fun x : EuclideanSpace ℝ (Fin 3) => (1 / 2 : ℝ) • x) '' ball 0 1} ⊆
      {q ∈ (framedAxis Y' Z' hY' hZ' hYZ').figure |
        q.1 ∉ (fun x : EuclideanSpace ℝ (Fin 3) => (1 / 2 : ℝ) • x) '' ball 0 1} := by
    rintro Y Z Y' Z' hY hZ hYZ hY' hZ' hYZ' h q ⟨hQ, hq⟩
    obtain ⟨σ, hσ, e, a, b, he, ha, rfl⟩ := (mem_figure_framedAxis_iff hY hZ hYZ).1 hQ
    have hσ' : σ ∉ Ioo (1 / 4 : ℝ) (3 / 4) := fun hI => hq ((mem_image_smul_ball
      (by norm_num)).2 (by
        show dist (chord 0 1 (vec 1 0 0) σ) 0 < 1 / 2
        rw [dist_chord norm_vec_one_zero_zero, abs_one, one_mul, abs_lt]
        constructor <;> linarith [hI.1, hI.2]))
    refine ⟨(mem_figure_framedAxis_iff hY' hZ' hYZ').2 ⟨σ, hσ, e, a, b, he, ha, ?_⟩, hq⟩
    rw [(h σ hσ hσ').1, (h σ hσ hσ').2]
  exact Subset.antisymm (key hY hZ hYZ hY' hZ' hYZ' h)
    (key hY' hZ' hYZ' hY hZ hYZ fun σ hσ hσ' => ⟨(h σ hσ hσ').1.symm, (h σ hσ hσ').2.symm⟩)

/-- A change of the framing of the first diameter inside the ball of half the radius is a move:
the two framed diameters contain the copies in the smaller ball of the diameters `t` and `t'`
whose framings are run through at half the speed. -/
theorem isMove_framedAxis {y z y' z' Y Z Y' Z' : ℝ → ℝ} (hy : ContDiff ℝ ∞ y)
    (hz : ContDiff ℝ ∞ z) (hyz : ∀ t, y t ≠ 0 ∨ z t ≠ 0) (hy' : ContDiff ℝ ∞ y')
    (hz' : ContDiff ℝ ∞ z') (hyz' : ∀ t, y' t ≠ 0 ∨ z' t ≠ 0) (hY : ContDiff ℝ ∞ Y)
    (hZ : ContDiff ℝ ∞ Z) (hYZ : ∀ t, Y t ≠ 0 ∨ Z t ≠ 0) (hY' : ContDiff ℝ ∞ Y')
    (hZ' : ContDiff ℝ ∞ Z') (hYZ' : ∀ t, Y' t ≠ 0 ∨ Z' t ≠ 0)
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, Y (t / 2 + 1 / 4) = y t ∧ Z (t / 2 + 1 / 4) = z t)
    (h2 : ∀ t ∈ Icc (0 : ℝ) 1, Y' (t / 2 + 1 / 4) = y' t ∧ Z' (t / 2 + 1 / 4) = z' t)
    (h3 : ∀ σ ∈ Icc (0 : ℝ) 1, σ ∉ Ioo (1 / 4 : ℝ) (3 / 4) → Y σ = Y' σ ∧ Z σ = Z' σ) :
    IsMove (framedAxis y z hy hz hyz) (framedAxis y' z' hy' hz' hyz')
      (framedAxis Y Z hY hZ hYZ) (framedAxis Y' Z' hY' hZ' hYZ') :=
  ⟨one_pos, one_pos, fun x => (1 / 2 : ℝ) • x, contDiffOn_smul _ _, injOn_smul (by norm_num) _,
    fun _ hx => det_fderivWithin_smul_closedBall_pos (by norm_num) one_pos hx,
    mapsTo_smul_closedBall (by norm_num) (by norm_num), _, isotopic_refl _, _, isotopic_refl _,
    pushWithin_half_framedAxis hy hz hyz hY hZ hYZ h1,
    pushWithin_half_framedAxis hy' hz' hyz' hY' hZ' hYZ' h2,
    outside_half_framedAxis hY hZ hYZ hY' hZ' hYZ' h3⟩

/-- Two turned framings of the first diameter that are the second coordinate vector at the ends
form an admissible pair. -/
theorem isAdmissiblePair_turnedAxis {φ φ' : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ' : ContDiff ℝ ∞ φ')
    (h0 : Real.cos (φ 0) = 1 ∧ Real.sin (φ 0) = 0) (h1 : Real.cos (φ 1) = 1 ∧ Real.sin (φ 1) = 0)
    (h0' : Real.cos (φ' 0) = 1 ∧ Real.sin (φ' 0) = 0)
    (h1' : Real.cos (φ' 1) = 1 ∧ Real.sin (φ' 1) = 0) :
    (turnedAxis φ hφ).IsAdmissiblePair (turnedAxis φ' hφ') :=
  ⟨Knot.AdmissibleSanity.isCompatible_of_arcFrame_eq (F := vec 0 1 0) _ _
      (fun _ => by
        show vec 0 (Real.cos (φ 0)) (Real.sin (φ 0)) = vec 0 1 0
        rw [h0.1, h0.2])
      (fun _ => by
        show vec 0 (Real.cos (φ 1)) (Real.sin (φ 1)) = vec 0 1 0
        rw [h1.1, h1.2])
      (fun _ => by
        show vec 0 (Real.cos (φ' 0)) (Real.sin (φ' 0)) = vec 0 1 0
        rw [h0'.1, h0'.2])
      (fun _ => by
        show vec 0 (Real.cos (φ' 1)) (Real.sin (φ' 1)) = vec 0 1 0
        rw [h1'.1, h1'.2])
      fun _ hp => Knot.AdmissibleSanity.inner_chord_end (by rw [inner_vec]; norm_num) hp,
    isTrivial_framedAxis _ _ _ _ _, isTrivial_framedAxis _ _ _ _ _⟩

/-- The diameter with the constant framing comes from itself by an admissible local move: the
move that replaces the diameter with the constant framing by itself. -/
theorem isAdmissibleMove_turnedAxis_zero :
    (turnedAxis (fun _ => 0) contDiff_const).IsAdmissibleMove
      (turnedAxis (fun _ => 0) contDiff_const) :=
  ⟨Knot.AdmissibleSanity.isCompatible_refl _, 0, 1, _, _, turnedAxis (fun _ => 0) contDiff_const,
    turnedAxis (fun _ => 0) contDiff_const,
    (Knot.AdmissibleSanity.isAdmissiblePair_self_iff _).2 (isTrivial_framedAxis _ _ _ _ _),
    isMove_framedAxis _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩)
      fun _ _ _ => ⟨rfl, rfl⟩⟩

/-- A full twist of the framing inside the ball of half the radius is a move: the diameter whose
framing makes a full turn between the times `1 / 4` and `3 / 4` comes from the diameter with the
constant framing by the move that replaces the diameter with the constant framing by the
diameter with a full turn of the framing. -/
theorem isMove_turnedAxis_turn :
    IsMove (turnedAxis (fun _ => 0) contDiff_const) (turnedAxis turn contDiff_turn)
      (turnedAxis (fun _ => 0) contDiff_const)
      (turnedAxis (fun σ => turn (2 * σ - 1 / 2)) contDiff_turn_comp) := by
  refine isMove_framedAxis _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ => ⟨rfl, rfl⟩) (fun t _ => ?_)
    fun σ hσ hσ' => ?_
  · have e : 2 * (t / 2 + 1 / 4) - 1 / 2 = t := by ring
    show Real.cos (turn (2 * (t / 2 + 1 / 4) - 1 / 2)) = Real.cos (turn t) ∧
      Real.sin (turn (2 * (t / 2 + 1 / 4) - 1 / 2)) = Real.sin (turn t)
    rw [e]
    exact ⟨rfl, rfl⟩
  · show Real.cos 0 = Real.cos (turn (2 * σ - 1 / 2)) ∧
      Real.sin 0 = Real.sin (turn (2 * σ - 1 / 2))
    rcases le_or_gt σ (1 / 4) with h | h
    · rw [turn_of_nonpos (by linarith)]
      exact ⟨rfl, rfl⟩
    · have h' : 3 / 4 ≤ σ := not_lt.1 fun h' => hσ' ⟨h, h'⟩
      rw [turn_of_one_le (by linarith), Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero,
        Real.sin_zero]
      exact ⟨rfl, rfl⟩

/-- The move of a full twist changes the framed tangle: in the middle of the diameter the turned
framing is opposite to the constant framing, so that the two framed diameters do not have the
same marked points. -/
theorem figure_turnedAxis_turn_ne :
    (turnedAxis (fun σ => turn (2 * σ - 1 / 2)) contDiff_turn_comp).figure ≠
      (turnedAxis (fun _ => 0) contDiff_const).figure := by
  intro h
  have hm : (chord 0 1 (vec 1 0 0) (1 / 2), (1 : ℝ) • deriv (chord 0 1 (vec 1 0 0)) (1 / 2),
      -vec 0 (Real.cos 0) (Real.sin 0)) ∈
      (turnedAxis (fun σ => turn (2 * σ - 1 / 2)) contDiff_turn_comp).figure := by
    refine Or.inl ⟨(⟨0, one_pos⟩ : Fin 1), 1 / 2, ⟨by norm_num, by norm_num⟩, 1, 1, 0, one_pos,
      one_pos, ?_⟩
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show -vec 0 (Real.cos 0) (Real.sin 0) =
      (1 : ℝ) • vec 0 (Real.cos (turn (2 * (1 / 2) - 1 / 2)))
        (Real.sin (turn (2 * (1 / 2) - 1 / 2))) + (0 : ℝ) • deriv (chord 0 1 (vec 1 0 0)) (1 / 2)
    rw [show (2 : ℝ) * (1 / 2) - 1 / 2 = 1 / 2 by norm_num, turn_half, Real.cos_pi, Real.sin_pi,
      Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, ← neg_one_smul ℝ (vec 0 1 0),
      smul_vec, vec_eq_iff]
    norm_num
  rw [h] at hm
  exact neg_arcFrame_notMem_figure (turnedAxis (fun _ => 0) contDiff_const)
    (⟨0, one_pos⟩ : Fin 1) ⟨by norm_num, by norm_num⟩ _ hm

/-- A full twist of the framing is an admissible local move on tangles that changes the framed
tangle: the diameter whose framing makes a full turn inside the ball of half the radius comes
from the diameter with the constant framing by an admissible local move, and the two framed
diameters do not have the same marked points. -/
theorem isAdmissibleMove_turnedAxis_turn :
    (turnedAxis (fun _ => 0) contDiff_const).IsAdmissibleMove
        (turnedAxis (fun σ => turn (2 * σ - 1 / 2)) contDiff_turn_comp) ∧
      (turnedAxis (fun σ => turn (2 * σ - 1 / 2)) contDiff_turn_comp).figure ≠
        (turnedAxis (fun _ => 0) contDiff_const).figure := by
  have h0 : Real.cos (0 : ℝ) = 1 ∧ Real.sin (0 : ℝ) = 0 := ⟨Real.cos_zero, Real.sin_zero⟩
  have h2 : Real.cos (2 * Real.pi) = 1 ∧ Real.sin (2 * Real.pi) = 0 :=
    ⟨Real.cos_two_pi, Real.sin_two_pi⟩
  refine ⟨⟨(isAdmissiblePair_turnedAxis contDiff_const contDiff_turn_comp h0 h0 ?_ ?_).1, 0, 1, _,
    _, turnedAxis (fun _ => 0) contDiff_const, turnedAxis turn contDiff_turn,
    isAdmissiblePair_turnedAxis contDiff_const contDiff_turn h0 h0 ?_ ?_,
    isMove_turnedAxis_turn⟩, figure_turnedAxis_turn_ne⟩
  · show Real.cos (turn (2 * 0 - 1 / 2)) = 1 ∧ Real.sin (turn (2 * 0 - 1 / 2)) = 0
    rw [turn_of_nonpos (by norm_num)]
    exact h0
  · show Real.cos (turn (2 * 1 - 1 / 2)) = 1 ∧ Real.sin (turn (2 * 1 - 1 / 2)) = 0
    rw [turn_of_one_le (by norm_num)]
    exact h2
  · rw [turn_of_nonpos le_rfl]
    exact h0
  · rw [turn_of_one_le le_rfl]
    exact h2

/-! ### Moves up to isotopy -/

/-- The framed diameter and the framed swirl are isotopic: the differential rotation that twists
the middle of the ball carries the one onto the other, with its orientation and its framing. -/
theorem isotopic_framedAxis_framedSwirl :
    (framedAxis (fun _ => 1) (fun _ => 0) contDiff_const contDiff_const
      fun _ => Or.inl one_ne_zero).Isotopic framedSwirl := by
  have hs : ∀ u : ℝ, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => spin twistProfile (x, u) :=
    fun u => (contDiff_spin contDiff_twistProfile).comp (contDiff_id.prodMk contDiff_const)
  have hmaps : ∀ u : ℝ, MapsTo (fun x => spin twistProfile (x, u))
      (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (closedBall 0 1) := by
    intro u x hx
    rw [mem_closedBall, dist_zero_right] at hx ⊢
    rwa [norm_spin]
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ e a b : ℝ,
      (spin twistProfile (chord 0 1 (vec 1 0 0) t, 1),
        fderivWithin ℝ (fun x => spin twistProfile (x, 1)) (closedBall 0 1)
          (chord 0 1 (vec 1 0 0) t) (e • deriv (chord 0 1 (vec 1 0 0)) t),
        fderivWithin ℝ (fun x => spin twistProfile (x, 1)) (closedBall 0 1)
          (chord 0 1 (vec 1 0 0) t) (a • vec 0 1 0 + b • deriv (chord 0 1 (vec 1 0 0)) t)) =
      (swirl t, e • deriv swirl t, a • swirlFrame t + b • deriv swirl t) := by
    intro t ht e a b
    have hmem : chord 0 1 (vec 1 0 0) t ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      rw [mem_closedBall, dist_chord norm_vec_one_zero_zero, abs_one, one_mul, abs_le]
      constructor <;> linarith [ht.1, ht.2]
    have hdiff : DifferentiableAt ℝ (fun x => spin twistProfile (x, 1))
        (chord 0 1 (vec 1 0 0) t) := ((hs 1).differentiable (by simp)).differentiableAt
    rw [hdiff.fderivWithin (uniqueDiffWithinAt_closedBall one_pos hmem), map_smul, map_add,
      map_smul, map_smul, deriv_swirl]
    rfl
  refine ⟨spin twistProfile, (contDiff_spin contDiff_twistProfile).contDiffOn,
    fun u _ => ⟨(hs u).contDiffOn, hmaps u, fun x => spin twistProfile (x, -u),
      (hs (-u)).contDiffOn, hmaps (-u), fun x _ => spin_neg_spin _ x u, fun x _ => ?_⟩,
    fun x _ => spin_zero _ x, fun u _ x hx => ?_, ?_⟩
  · have h := spin_neg_spin twistProfile x (-u)
    rwa [neg_neg] at h
  · refine spin_of_eq_zero (twistProfile_of_ge ?_) u
    rw [mem_sphere, dist_zero_right] at hx
    rw [hx]
    norm_num
  · ext q
    constructor
    · rintro ⟨Q, ⟨i, t, ht, e, a, b, he, ha, rfl⟩ | ⟨j, -⟩, rfl⟩
      · exact Or.inl ⟨(⟨0, one_pos⟩ : Fin 1), t, ht, e, a, b, he, ha, key t ht e a b⟩
      · exact j.elim0
    · rintro (⟨i, t, ht, e, a, b, he, ha, rfl⟩ | ⟨j, -⟩)
      · exact ⟨(chord 0 1 (vec 1 0 0) t, e • deriv (chord 0 1 (vec 1 0 0)) t,
          a • vec 0 1 0 + b • deriv (chord 0 1 (vec 1 0 0)) t),
          Or.inl ⟨(⟨0, one_pos⟩ : Fin 1), t, ht, e, a, b, he, ha, rfl⟩, key t ht e a b⟩
      · exact j.elim0

/-- The framed swirl is not the framed diameter: it passes through a point off the first
coordinate axis, so that isotopic framed tangles need not have the same marked points. -/
theorem figure_framedSwirl_ne :
    framedSwirl.figure ≠ (framedAxis (fun _ => 1) (fun _ => 0) contDiff_const contDiff_const
      fun _ => Or.inl one_ne_zero).figure := by
  intro h
  have hm : (swirl (5 / 8), (1 : ℝ) • deriv swirl (5 / 8),
      (1 : ℝ) • swirlFrame (5 / 8) + (0 : ℝ) • deriv swirl (5 / 8)) ∈ framedSwirl.figure :=
    Or.inl ⟨(⟨0, one_pos⟩ : Fin 1), 5 / 8, ⟨by norm_num, by norm_num⟩, 1, 1, 0, one_pos, one_pos,
      rfl⟩
  rw [h] at hm
  obtain ⟨t, -, e, a, b, -, -, hq⟩ := (mem_figure_framedAxis_iff _ _ _).1 hm
  have h1 : swirl (5 / 8) = chord 0 1 (vec 1 0 0) t := congrArg Prod.fst hq
  rw [swirl_five_eighths, chord_zero_one_vec, vec_eq_iff] at h1
  norm_num at h1

/-- The result of a move is determined up to isotopy only: the framed swirl comes from the
framed diameter by the move that replaces the framed diameter of a ball by itself, although its
marked points are not those of the framed diameter. -/
theorem isMove_framedAxis_framedSwirl :
    IsMove (framedAxis (fun _ => 1) (fun _ => 0) contDiff_const contDiff_const
        fun _ => Or.inl one_ne_zero)
      (framedAxis (fun _ => 1) (fun _ => 0) contDiff_const contDiff_const
        fun _ => Or.inl one_ne_zero)
      (framedAxis (fun _ => 1) (fun _ => 0) contDiff_const contDiff_const
        fun _ => Or.inl one_ne_zero) framedSwirl :=
  ⟨one_pos, one_pos, fun x => (1 / 2 : ℝ) • x, contDiffOn_smul _ _, injOn_smul (by norm_num) _,
    fun _ hx => det_fderivWithin_smul_closedBall_pos (by norm_num) one_pos hx,
    mapsTo_smul_closedBall (by norm_num) (by norm_num), _, isotopic_refl _, _,
    isotopic_framedAxis_framedSwirl,
    pushWithin_half_framedAxis _ _ _ _ _ _ fun _ _ => ⟨rfl, rfl⟩,
    pushWithin_half_framedAxis _ _ _ _ _ _ fun _ _ => ⟨rfl, rfl⟩, rfl⟩

/-- The result of an admissible local move is taken up to isotopy: the framed swirl comes from
the framed diameter by an admissible local move, the move that replaces the framed diameter of
a ball by itself, although the marked points of the swirl are not those of the diameter. -/
theorem isAdmissibleMove_framedAxis_framedSwirl :
    (framedAxis (fun _ => 1) (fun _ => 0) contDiff_const contDiff_const
        fun _ => Or.inl one_ne_zero).IsAdmissibleMove framedSwirl ∧
      IsMove (framedAxis (fun _ => 1) (fun _ => 0) contDiff_const contDiff_const
          fun _ => Or.inl one_ne_zero)
        (framedAxis (fun _ => 1) (fun _ => 0) contDiff_const contDiff_const
          fun _ => Or.inl one_ne_zero)
        (framedAxis (fun _ => 1) (fun _ => 0) contDiff_const contDiff_const
          fun _ => Or.inl one_ne_zero) framedSwirl ∧
      framedSwirl.figure ≠ (framedAxis (fun _ => 1) (fun _ => 0) contDiff_const contDiff_const
        fun _ => Or.inl one_ne_zero).figure :=
  ⟨⟨Knot.AdmissibleSanity.isCompatible_of_arcFrame_eq (F := vec 0 1 0) _ _ (fun _ => rfl)
      (fun _ => rfl) (fun _ => swirlFrame_of_le (by norm_num))
      (fun _ => swirlFrame_of_le (by norm_num))
      fun _ hp => Knot.AdmissibleSanity.inner_chord_end (by rw [inner_vec]; norm_num) hp,
    0, 1, _, _, _, _,
    (Knot.AdmissibleSanity.isAdmissiblePair_self_iff _).2 (isTrivial_framedAxis _ _ _ _ _),
    isMove_framedAxis_framedSwirl⟩, isMove_framedAxis_framedSwirl, figure_framedSwirl_ne⟩

end Knot.AdmissibleMoveSanity

/-! ### Tangles that leave the sphere in different directions -/

namespace ComplementaryLemmas.AdmissibleMoveSanity

open Set Metric Knot Knot.BallCurve Knot.BallTangleSanity Knot.FramedBallTangleSanity
  Knot.FramedExample Knot.FramedBallTangle Knot.AdmissibleMoveSanity FramedBow
open scoped ContDiff

variable {c d : EuclideanSpace ℝ (Fin 3)} {r s : ℝ}
  {PI PO QI QO : Set (EuclideanSpace ℝ (Fin 3))}

/-- The tangle that a move puts in is taken up to isotopy relative to the boundary: a tangle that
is isotopic to `t'` gives the same move as `t'`. -/
theorem isMove_of_isotopic {t t' t₁ : FramedBallTangle c r PI PO}
    {u u' : FramedBallTangle d s QI QO} (h : IsMove t t' u u') (h₁ : t₁.Isotopic t') :
    IsMove t t₁ u u' := by
  obtain ⟨hr, hs, f, f1, f2, f3, f4, t'', ht, e⟩ := h
  exact ⟨hr, hs, f, f1, f2, f3, f4, t'', isotopic_trans h₁ ht, e⟩

/-- The result of a move is taken up to isotopy: a tangle to which the second tangle is isotopic
comes from the first tangle by the same move. -/
theorem isMove_of_isotopic_right {t t' : FramedBallTangle c r PI PO}
    {u u' u₁ : FramedBallTangle d s QI QO} (h : IsMove t t' u u') (h₁ : u'.Isotopic u₁) :
    IsMove t t' u u₁ := by
  obtain ⟨hr, hs, f, f1, f2, f3, f4, t'', ht, u'', hu, e⟩ := h
  exact ⟨hr, hs, f, f1, f2, f3, f4, t'', ht, u'', isotopic_trans hu h₁, e⟩

/-- When the marked points of `T` are taken to those marked points of `U` that lie in a set, the
points of `T` are taken to the points of `U` in this set. -/
theorem image_carrier_of_pushWithin {T : FramedBallTangle c r PI PO}
    {U : FramedBallTangle d s QI QO} {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {A S : Set (EuclideanSpace ℝ (Fin 3))}
    (h : pushWithin A f T.figure = {q ∈ U.figure | q.1 ∈ S}) :
    f '' T.toBallTangle.carrier = U.toBallTangle.carrier ∩ S := by
  rw [← image_fst_figure T, ← image_fst_figure U]
  ext x
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    have hm := h.subset (mem_image_of_mem _ hq)
    exact ⟨⟨_, hm.1, rfl⟩, hm.2⟩
  · rintro ⟨⟨q, hq, rfl⟩, hS⟩
    obtain ⟨q', hq', rfl⟩ := h.superset ⟨hq, hS⟩
    exact ⟨_, ⟨q', hq', rfl⟩, rfl⟩

/-- A move changes nothing but the copy of `t`: when `t` is isotopic to `t'`, in particular when
`t' = t`, a continuous motion of the ball that fixes the sphere takes the points of the first
tangle to those of the second. -/
theorem exists_motion_of_isMove {t t' : FramedBallTangle c r PI PO}
    {u u' : FramedBallTangle d s QI QO} (h : IsMove t t' u u') (ht : t.Isotopic t') :
    ∃ H : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3),
      ContinuousOn H (closedBall d s ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, BijOn (fun x => H (x, v)) (closedBall d s) (closedBall d s)) ∧
      (∀ x ∈ closedBall d s, H (x, 0) = x) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphere d s, H (x, v) = x) ∧
      (fun x => H (x, 1)) '' u.toBallTangle.carrier = u'.toBallTangle.carrier := by
  obtain ⟨-, -, f, f1, f2, f3, f4, t'', ht'', u'', hu, e1, e2, e3⟩ := h
  obtain ⟨h, hh, hd, h0, hfix, hp⟩ := isotopic_trans ht ht''
  obtain ⟨K, hK, kd, k0, kfix, kp⟩ := hu
  have hbij : ∀ v ∈ Icc (0 : ℝ) 1, BijOn (fun x => h (x, v)) (closedBall c r) (closedBall c r) :=
    fun v hv => by
      obtain ⟨-, hm, g, -, hm', hi⟩ := hd v hv
      exact hi.bijOn hm hm'
  have kbij : ∀ v ∈ Icc (0 : ℝ) 1, BijOn (fun x => K (x, v)) (closedBall d s) (closedBall d s) :=
    fun v hv => by
      obtain ⟨-, hm, g, -, hm', hi⟩ := kd v hv
      exact hi.bijOn hm hm'
  obtain ⟨G, hG, gbij, g0, gfix, gf⟩ := EmbeddedBall.exists_extension f1 f2 f3 f4
    hh.continuousOn hbij h0 hfix
  have hs : ∀ x ∈ sphere d s, x ∉ f '' ball c r := by
    rintro _ hx ⟨y, hy, rfl⟩
    exact absurd (f4 (ball_subset_closedBall hy)) (by
      rw [mem_ball, not_lt]
      exact le_of_eq (mem_sphere.1 hx).symm)
  have c1 := image_carrier_of_pushWithin e1
  have c2 := image_carrier_of_pushWithin e2
  have c3 : ∀ x ∉ f '' ball c r,
      (x ∈ u.toBallTangle.carrier ↔ x ∈ u''.toBallTangle.carrier) := by
    intro x hx
    rw [← image_fst_figure u, ← image_fst_figure u'']
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, (e3.subset ⟨hq, hx⟩).1, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, (e3.superset ⟨hq, hx⟩).1, rfl⟩
  have c4 : (fun x => h (x, 1)) '' t.toBallTangle.carrier = t''.toBallTangle.carrier := by
    rw [← image_fst_figure t, ← image_fst_figure t'', ← hp, pushWithin, image_image, image_image]
  have c5 : (fun x => K (x, 1)) '' u''.toBallTangle.carrier = u'.toBallTangle.carrier := by
    rw [← image_fst_figure u'', ← image_fst_figure u', ← kp, pushWithin, image_image, image_image]
  have c6 : (fun x => G (x, 1)) '' u.toBallTangle.carrier = u''.toBallTangle.carrier := by
    have e1' : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have ho : ∀ x ∉ f '' closedBall c r, x ∉ f '' ball c r := fun x hx hb =>
      hx (image_mono ball_subset_closedBall hb)
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      by_cases hx' : x ∈ f '' closedBall c r
      · obtain ⟨y, hy, rfl⟩ := c1.superset ⟨hx, hx'⟩
        show G (f y, 1) ∈ _
        rw [gf 1 y (carrier_subset_closedBall _ hy)]
        exact (c2.subset (mem_image_of_mem f (c4.subset ⟨y, hy, rfl⟩))).1
      · show G (x, 1) ∈ _
        rw [gfix 1 e1' x (ho x hx')]
        exact (c3 x (ho x hx')).1 hx
    · intro x hx
      by_cases hx' : x ∈ f '' closedBall c r
      · obtain ⟨y, hy, rfl⟩ := c2.superset ⟨hx, hx'⟩
        obtain ⟨z, hz, rfl⟩ := c4.superset hy
        exact ⟨f z, (c1.subset (mem_image_of_mem f hz)).1,
          gf 1 z (carrier_subset_closedBall _ hz)⟩
      · exact ⟨x, (c3 x (ho x hx')).2 hx, gfix 1 e1' x (ho x hx')⟩
  refine ⟨fun p => K (G p, p.2), hK.continuousOn.comp (hG.prodMk continuousOn_snd) fun p hp =>
    ⟨(gbij p.2 hp.2).mapsTo hp.1, hp.2⟩, fun v hv => (kbij v hv).comp (gbij v hv), fun x hx => ?_,
    fun v hv x hx => ?_, ?_⟩
  · show K (G (x, 0), 0) = x
    rw [g0, k0 x hx]
  · show K (G (x, v), v) = x
    rw [gfix v hv x (hs x hx), kfix v hv x hx]
  · rw [← c5, ← c6, image_image]

/-- A map of the ball that moves the marked points of a tangle, followed by a second one, moves
them as the composition does. -/
theorem pushWithin_pushWithin_figure (T : FramedBallTangle c r PI PO)
    {f g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : DifferentiableOn ℝ f (closedBall c r)) (hg : DifferentiableOn ℝ g (closedBall c r))
    (hm : MapsTo f (closedBall c r) (closedBall c r)) :
    pushWithin (closedBall c r) g (pushWithin (closedBall c r) f T.figure) =
      pushWithin (closedBall c r) (fun x => g (f x)) T.figure := by
  simp only [pushWithin, image_image]
  refine image_congr fun q hq => ?_
  obtain ⟨hq1, hr⟩ := mem_closedBall_of_mem_figure T hq
  have hc := fderivWithin_comp (𝕜 := ℝ) (g := g) (f := f) (s := closedBall c r)
    (t := closedBall c r) (x := q.1) (hg _ (hm hq1)) (hf _ hq1) hm
    (uniqueDiffWithinAt_closedBall hr hq1)
  show _ = (g (f q.1), fderivWithin ℝ (g ∘ f) (closedBall c r) q.1 q.2.1,
    fderivWithin ℝ (g ∘ f) (closedBall c r) q.1 q.2.2)
  rw [hc]
  rfl

/-- A differential rotation that fixes the unit sphere is an isotopy from a tangle in the unit ball
to its image. -/
theorem isotopic_of_pushWithin_spin {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (h1 : φ 1 = 0) (u : ℝ)
    {T T' : FramedBallTangle 0 1 PI PO}
    (h : pushWithin (closedBall 0 1) (fun x => spin φ (x, u)) T.figure = T'.figure) :
    T.Isotopic T' := by
  have hs : ∀ v : ℝ, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => spin φ (x, v) :=
    fun v => (contDiff_spin hφ).comp (contDiff_id.prodMk contDiff_const)
  have hmaps : ∀ v : ℝ, MapsTo (fun x => spin φ (x, v))
      (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (closedBall 0 1) := by
    intro v x hx
    rw [mem_closedBall, dist_zero_right] at hx ⊢
    rwa [norm_spin]
  have hd : ∀ v : ℝ, IsBallDiffeomorphism (0 : EuclideanSpace ℝ (Fin 3)) 1
      fun x => spin φ (x, v) := fun v =>
    ⟨(hs v).contDiffOn, hmaps v, fun x => spin φ (x, -v), (hs (-v)).contDiffOn, hmaps (-v),
      fun x _ => spin_neg_spin φ x v, fun x _ => by
        have h := spin_neg_spin φ x (-v)
        rwa [neg_neg] at h⟩
  have hH : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) × ℝ => spin φ (p.1, u * p.2) :=
    (contDiff_spin hφ).comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
  refine ⟨fun p => spin φ (p.1, u * p.2), hH.contDiffOn, fun v _ => hd (u * v), fun x _ => ?_,
    fun v _ x hx => ?_, ?_⟩
  · show spin φ (x, u * 0) = x
    rw [mul_zero, spin_zero]
  · refine spin_of_eq_zero ?_ (u * v)
    rw [mem_sphere, dist_zero_right] at hx
    rw [hx, one_pow, h1]
  · rw [← h]
    show pushWithin (closedBall 0 1) (fun x => spin φ (x, u * 1)) T.figure = _
    rw [mul_one]

/-- The rotation that bends the diameter carries the diameter, framed by the third coordinate
vector, onto the bow, with its orientation and its framing. -/
theorem pushWithin_figure_upAxis :
    pushWithin (closedBall 0 1) (fun x => spin bendProfile (x, 1)) upAxis.figure =
      framedBow.figure := by
  have hs : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => spin bendProfile (x, 1) :=
    (contDiff_spin contDiff_bendProfile).comp (contDiff_id.prodMk contDiff_const)
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ e a b : ℝ,
      (spin bendProfile (chord 0 1 (vec 1 0 0) t, 1),
        fderivWithin ℝ (fun x => spin bendProfile (x, 1)) (closedBall 0 1)
          (chord 0 1 (vec 1 0 0) t) (e • deriv (chord 0 1 (vec 1 0 0)) t),
        fderivWithin ℝ (fun x => spin bendProfile (x, 1)) (closedBall 0 1)
          (chord 0 1 (vec 1 0 0) t) (a • vec 0 0 1 + b • deriv (chord 0 1 (vec 1 0 0)) t)) =
      (bow t, e • deriv bow t, a • vec 0 0 1 + b • deriv bow t) := by
    intro t ht e a b
    have hmem : chord 0 1 (vec 1 0 0) t ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      rw [mem_closedBall, dist_chord norm_vec_one_zero_zero, abs_one, one_mul, abs_le]
      constructor <;> linarith [ht.1, ht.2]
    have hdiff : DifferentiableAt ℝ (fun x => spin bendProfile (x, 1))
        (chord 0 1 (vec 1 0 0) t) := (hs.differentiable (by simp)).differentiableAt
    have hb : deriv bow t = fderiv ℝ (fun x => spin bendProfile (x, 1)) (chord 0 1 (vec 1 0 0) t)
        (deriv (chord 0 1 (vec 1 0 0)) t) :=
      fderiv_comp_deriv t hdiff (hasDerivAt_chord t).differentiableAt
    have hz : chord 0 1 (vec 1 0 0) t 2 = 0 := by
      rw [chord_zero_one_vec, vec_apply_two, mul_zero]
    rw [hdiff.fderivWithin (uniqueDiffWithinAt_closedBall one_pos hmem), map_smul, map_add,
      map_smul, map_smul, fderiv_bend_vec _ hz, hb]
    rfl
  ext q
  constructor
  · rintro ⟨Q, ⟨i, t, ht, e, a, b, he, ha, rfl⟩ | ⟨j, -⟩, rfl⟩
    · exact Or.inl ⟨(⟨0, one_pos⟩ : Fin 1), t, ht, e, a, b, he, ha, key t ht e a b⟩
    · exact j.elim0
  · rintro (⟨i, t, ht, e, a, b, he, ha, rfl⟩ | ⟨j, -⟩)
    · exact ⟨(chord 0 1 (vec 1 0 0) t, e • deriv (chord 0 1 (vec 1 0 0)) t,
        a • vec 0 0 1 + b • deriv (chord 0 1 (vec 1 0 0)) t),
        Or.inl ⟨(⟨0, one_pos⟩ : Fin 1), t, ht, e, a, b, he, ha, rfl⟩, key t ht e a b⟩
    · exact j.elim0

/-- The bow is isotopic to the diameter, relative to the boundary. -/
theorem isotopic_framedBow_upAxis : framedBow.Isotopic upAxis := by
  refine isotopic_of_pushWithin_spin contDiff_bendProfile (sub_self 1) (-1) ?_
  have hs : ∀ v : ℝ, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => spin bendProfile (x, v) :=
    fun v => (contDiff_spin contDiff_bendProfile).comp (contDiff_id.prodMk contDiff_const)
  have hd : ∀ v : ℝ, DifferentiableOn ℝ
      (fun x : EuclideanSpace ℝ (Fin 3) => spin bendProfile (x, v)) (closedBall 0 1) := fun v =>
    ((hs v).differentiable (by simp)).differentiableOn
  rw [← pushWithin_figure_upAxis, pushWithin_pushWithin_figure _ (hd 1) (hd (-1))]
  · simp only [spin_neg_spin]
    exact pushWithin_id_figure upAxis
  · intro x hx
    rw [mem_closedBall, dist_zero_right] at hx ⊢
    rwa [norm_spin]

/-- The diameter and the bow are an admissible pair, although they leave the sphere in different
directions: their ends agree, with the orientation and the framing. -/
theorem isAdmissiblePair_upAxis_framedBow :
    upAxis.IsAdmissiblePair framedBow ∧
      ∀ e : ℝ, deriv bow 0 ≠ e • deriv (chord 0 1 (vec 1 0 0)) 0 := by
  refine ⟨⟨Knot.AdmissibleSanity.isCompatible_of_arcFrame_eq (F := vec 0 0 1) _ _ (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ hp =>
      Knot.AdmissibleSanity.inner_chord_end (by rw [inner_vec]; norm_num) hp,
    isTrivial_framedAxis _ _ _ _ _, isTrivial_framedBow⟩, fun e h => ?_⟩
  rw [deriv_bow_zero, deriv_chord_axis, smul_vec, vec_eq_iff] at h
  norm_num at h

/-- A tangle need not leave the sphere in the direction of the tangle that it replaces: the move
that replaces the diameter of a ball by the bow, which is isotopic to it, relates the diameter to
itself. -/
theorem isMove_upAxis_framedBow : IsMove upAxis framedBow upAxis upAxis :=
  isMove_of_isotopic (isMove_framedAxis _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ => ⟨rfl, rfl⟩)
    (fun _ _ => ⟨rfl, rfl⟩) fun _ _ _ => ⟨rfl, rfl⟩) isotopic_framedBow_upAxis

end ComplementaryLemmas.AdmissibleMoveSanity
