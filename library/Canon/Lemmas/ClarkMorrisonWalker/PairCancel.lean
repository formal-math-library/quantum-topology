/-
Two neighbouring marks with opposite fringes cancel.
-/
import Canon.Lemmas.ClarkMorrisonWalker.SeamReconnect
import Canon.Lemmas.ClarkMorrisonWalker.SeamedDisc

/-!
# Cancelling a pair of marks

If an interval of a smoothing sees its two ends from sides of one kind, the fringes at them point
opposite ways along the curve.  The smoothing is then isomorphic to the one without these two
marks, the three intervals at them made one, or made a circle without marks if there are no
others on their circle: half of the product turned at the interval is the isomorphism, for every
ring and every unit `ω`.

## Main definitions and results

* `ClarkMorrisonWalker.PairCancel.cancel`: the smoothing without the two marks.
* `ClarkMorrisonWalker.PairCancel.cap`, `PairCancel.cup`: the surfaces to and from it.
* `ClarkMorrisonWalker.PairCancel.cancelIso`: the isomorphism.
-/

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker.PairCancel

open CategoryTheory Sum Function Relation DisorientedSurface SeamTurn

variable {S : DisorientedSmoothing} (x : S.Source × Bool) (hx : (S.interval x).2 = x.2)

include hx in
/-- An interval from a source that stays and to the sink that goes is the one beside. -/
theorem eq_sinkSide {y : S.Source × Bool} (hy : y.1 ≠ x.1) (h : (S.interval y).1 = snk x) :
    y = sinkSide x := by
  rcases Bool.eq_or_eq_not (S.interval y).2 x.2 with e | e
  · exact absurd (congrArg Prod.fst (S.interval.injective (Prod.ext h (e.trans hx.symm)))) hy
  · exact (Equiv.eq_symm_apply _).2 (Prod.ext h e)

/-- An interval to a sink that stays and from the source that goes is the one beside. -/
theorem eq_sourceSide {y : S.Source × Bool} (hy : (S.interval y).1 ≠ snk x) (h : y.1 = x.1) :
    y = sourceSide x := by
  refine Prod.ext h (Bool.eq_not.2 fun e => hy ?_)
  rw [show y = x from Prod.ext h e]

include hx in
/-- The intervals beside differ if the one at the sink starts at a source that stays. -/
theorem sinkSide_fst_ne (h : sinkSide x ≠ sourceSide x) : (sinkSide x).1 ≠ x.1 := fun e => by
  rcases Bool.eq_or_eq_not (sinkSide x).2 x.2 with e' | e'
  · exact sinkSide_ne x hx (Prod.ext e e')
  · exact h (Prod.ext e e')

/-- Where the merged interval ends, starting from a side of a source that stays. -/
def toSink (y : S.Source × Bool) : S.Sink × Bool :=
  if (S.interval y).1 = snk x then S.interval (sourceSide x) else S.interval y

/-- Where the merged interval starts, ending at a side of a sink that stays. -/
def fromSink (q : S.Sink × Bool) : S.Source × Bool :=
  if (S.interval.symm q).1 = x.1 then sinkSide x else S.interval.symm q

include hx in
theorem toSink_fst_ne {y : S.Source × Bool} (hy : y.1 ≠ x.1) : (toSink x y).1 ≠ snk x := by
  unfold toSink
  split_ifs with h
  · intro e
    have hy' := eq_sinkSide x hx hy h
    have : S.interval (sourceSide x) = S.interval y ∨ S.interval (sourceSide x) = S.interval x := by
      rcases Bool.eq_or_eq_not (S.interval (sourceSide x)).2 x.2 with e' | e'
      · exact .inr (Prod.ext e (e'.trans hx.symm))
      · exact .inl (by rw [hy', Equiv.apply_symm_apply]; exact Prod.ext e e')
    rcases this with h' | h'
    · exact hy (congrArg Prod.fst (S.interval.injective h')).symm
    · exact sourceSide_ne x (S.interval.injective h')
  · exact h

include hx in
theorem fromSink_fst_ne {q : S.Sink × Bool} (hq : q.1 ≠ snk x) : (fromSink x q).1 ≠ x.1 := by
  unfold fromSink
  split_ifs with h
  · refine sinkSide_fst_ne x hx fun e => hq ?_
    have hs : S.interval.symm q = sinkSide x :=
      (eq_sourceSide x (by rwa [Equiv.apply_symm_apply]) h).trans e.symm
    rw [S.interval.symm.injective (a₂ := (snk x, !x.2)) hs]
  · exact h

include hx in
theorem fromSink_toSink {y : S.Source × Bool} (hy : y.1 ≠ x.1) :
    fromSink x (toSink x y) = y := by
  unfold fromSink toSink
  split_ifs with h h' h'
  · exact (eq_sinkSide x hx hy h).symm
  · exact absurd (by simp) h'
  · exact absurd (by simpa using h') hy
  · simp

theorem toSink_fromSink {q : S.Sink × Bool} (hq : q.1 ≠ snk x) :
    toSink x (fromSink x q) = q := by
  unfold fromSink toSink
  split_ifs with h h' h'
  · rw [← eq_sourceSide x (by rwa [Equiv.apply_symm_apply]) h]
    simp
  · exact absurd (by simp) h'
  · exact absurd (by simpa using h') hq
  · simp

/-- **The smoothing with the two marks at the ends of the interval cancelled.** -/
def cancel : DisorientedSmoothing where
  Circle := S.Circle ⊕ {_u : Unit // sinkSide x = sourceSide x}
  Source := {s : S.Source // s ≠ x.1}
  Sink := {t : S.Sink // t ≠ snk x}
  interval :=
    { toFun := fun y =>
        (⟨(toSink x (y.1.1, y.2)).1, toSink_fst_ne x hx y.1.2⟩, (toSink x (y.1.1, y.2)).2)
      invFun := fun q =>
        (⟨(fromSink x (q.1.1, q.2)).1, fromSink_fst_ne x hx q.1.2⟩, (fromSink x (q.1.1, q.2)).2)
      left_inv := fun y => by
        have h := fromSink_toSink x hx (y := (y.1.1, y.2)) y.1.2
        exact Prod.ext (Subtype.ext (congrArg Prod.fst h :)) (congrArg Prod.snd h :)
      right_inv := fun q => by
        have h := toSink_fromSink x (q := (q.1.1, q.2)) q.1.2
        exact Prod.ext (Subtype.ext (congrArg Prod.fst h :)) (congrArg Prod.snd h :) }

/-- A mark that stays, in the smoothing. -/
def markOf : (cancel x hx).Mark → S.Mark := Sum.map Subtype.val Subtype.val

include hx in
/-- The lower seam at a mark runs along its merged interval. -/
theorem merge_lowerSeam (m : S.Mark) (i : Bool) :
    merge x (stripOf (lowerSeam x m) i) = merge x (stripOf m i) := by
  unfold lowerSeam
  split_ifs with h
  · subst h
    rcases Bool.eq_or_eq_not i x.2 with rfl | rfl
    · simp only [stripOf]
      rw [interval_symm_snk x hx]
    · exact (merge_sinkSide x).symm
  · rfl

include hx in
/-- The upper seam at a mark runs along its merged interval. -/
theorem merge_upperSeam (m : S.Mark) (i : Bool) :
    merge x (stripOf (upperSeam x m) i) = merge x (stripOf m i) := by
  unfold upperSeam
  split_ifs with h
  · subst h
    rcases Bool.eq_or_eq_not i x.2 with rfl | rfl
    · simp only [stripOf]
      rw [interval_symm_snk x hx]
    · exact merge_sinkSide x
  · rfl

/-- The curves of a half of the turn: two over each circle, one along each merged interval, and
the new circle. -/
abbrev HalfCurve : Type :=
  (S.Circle ⊕ S.Circle) ⊕ (Merged x ⊕ {_u : Unit // sinkSide x = sourceSide x})

/-- The region of a curve. -/
def curveRegion : HalfCurve x → S.Circle ⊕ Merged x
  | inl (inl c) => inl c
  | inl (inr c) => inl c
  | inr (inl y) => inr y
  | inr (inr _) => inr (merge x (sourceSide x))

/-- The Euler characteristic of a region of a half of the turn. -/
def halfEuler : S.Circle ⊕ Merged x → ℤ
  | inl _ => 0
  | inr y => if y.1 = sourceSide x ∧ sinkSide x = sourceSide x then 0 else 1

/-- The regions are spheres with holes. -/
theorem natCard_halfCurve (r : S.Circle ⊕ Merged x) :
    halfEuler x r = 2 - 2 * ((0 : ℕ) : ℤ) - Nat.card {C // curveRegion x C = r} := by
  rcases r with c | y
  · rw [show Nat.card {C // curveRegion x C = inl c} = 2 from
      Nat.card_eq_two_iff.2 ⟨⟨inl (inl c), rfl⟩, ⟨inl (inr c), rfl⟩,
        fun e => (by cases congrArg Subtype.val e), Set.eq_univ_of_forall fun p => ?_⟩]
    · simp [halfEuler]
    · obtain ⟨(c' | c') | (y | y), h⟩ := p <;> simp [curveRegion] at h <;> subst h <;> simp
  · have hy : y.1 = sourceSide x ↔ merge x (sourceSide x) = y := by
      refine ⟨fun h => h ▸ merge_val x y, fun h => ?_⟩
      rw [← h, merge]
      split_ifs <;> rfl
    by_cases h : y.1 = sourceSide x ∧ sinkSide x = sourceSide x
    · rw [show Nat.card {C // curveRegion x C = inr y} = 2 from
        Nat.card_eq_two_iff.2 ⟨⟨inr (inl y), rfl⟩,
          ⟨inr (inr ⟨(), h.2⟩), congrArg inr (hy.1 h.1)⟩,
          fun e => (by cases congrArg Subtype.val e), Set.eq_univ_of_forall fun p => ?_⟩]
      · simp [halfEuler, h]
      · obtain ⟨(c' | c') | (y' | y'), h'⟩ := p <;> simp [curveRegion] at h' <;> simp [h']
    · rw [show Nat.card {C // curveRegion x C = inr y} = 1 from Nat.card_eq_one_iff_exists.2
        ⟨⟨inr (inl y), rfl⟩, fun p => Subtype.ext ?_⟩]
      · simp [halfEuler, h]
      · obtain ⟨(c' | c') | (y' | ⟨u, hu⟩), h'⟩ := p <;> simp [curveRegion] at h'
        · simp [h']
        · exact absurd ⟨hy.2 h', hu⟩ h

/-- Every side is joined to the side at the source of its merged interval. -/
theorem connected_strip {α : Type} (r : α → α → Prop) (P : S.Mark → Bool → α)
    (hstep : ∀ y : S.Source × Bool,
      EqvGen r (P (inl y.1) y.2) (P (inr (S.interval y).1) (S.interval y).2))
    (hend : P (inr (snk x)) (!x.2) = P (inl x.1) (!x.2)) (m : S.Mark) (i : Bool) :
    EqvGen r (P m i)
      (P (inl (merge x (stripOf m i)).1.1) (merge x (stripOf m i)).1.2) := by
  have key : ∀ y : S.Source × Bool,
      EqvGen r (P (inl y.1) y.2) (P (inl (merge x y).1.1) (merge x y).1.2) := fun y => by
    by_cases h : y = sinkSide x
    · subst h
      rw [merge, dif_pos rfl]
      have := hstep (sinkSide x)
      rw [Equiv.apply_symm_apply] at this
      rw [← hend]
      exact this
    · rw [merge, dif_neg h]
      exact .refl _
  rcases m with s | t
  · exact key (s, i)
  · have h : S.interval (S.interval.symm (t, i)) = (t, i) := Equiv.apply_symm_apply _ _
    have := hstep (S.interval.symm (t, i))
    rw [h] at this
    exact .trans _ _ _ (.symm _ _ this) (key _)

include hx in
/-- An interval of the smoothing without the marks lies along one merged interval. -/
theorem merge_interval_cancel (y : (cancel x hx).Source × Bool) :
    merge x (stripOf (markOf x hx (inr ((cancel x hx).interval y).1)) ((cancel x hx).interval y).2) =
      merge x (y.1.1, y.2) := by
  show merge x (stripOf (inr (toSink x (y.1.1, y.2)).1) (toSink x (y.1.1, y.2)).2) = _
  unfold toSink
  split_ifs with h
  · rw [stripOf_interval, eq_sinkSide x hx (y := (y.1.1, y.2)) y.1.2 h, merge_sinkSide]
    rfl
  · rw [stripOf_interval]
    rfl

/-! ### The surface to the smoothing without the marks -/

/-- The seams of the cap at the marks of the two ends. -/
def capSeamOf : EndMark S (cancel x hx) → {m : S.Mark // m ≠ inr (snk x)}
  | inl m => ⟨lowerSeam x m, by unfold lowerSeam; split_ifs with h <;> simp [h]⟩
  | inr m => ⟨markOf x hx m, by
      rcases m with s | t
      · exact inl_ne_inr
      · exact fun e => t.2 (inr.inj e)⟩

/-- The curves of the cap. -/
def capCurve : BoundaryPiece S (cancel x hx) {m : S.Mark // m ≠ inr (snk x)} → HalfCurve x
  | inl c => inl (inl c)
  | inr (inl (inl c)) => inl (inr c)
  | inr (inl (inr h)) => inr (inr h)
  | inr (inr (z, i)) => inr (inl (merge x (stripOf z.1 i)))

/-- The first piece of a curve of the cap. -/
def capRep : HalfCurve x → BoundaryPiece S (cancel x hx) {m : S.Mark // m ≠ inr (snk x)}
  | inl (inl c) => inl c
  | inl (inr c) => inr (inl (inl c))
  | inr (inl y) => inr (inr (capSeamOf x hx (inl (inl y.1.1)), y.1.2))
  | inr (inr h) => inr (inl (inr h))

theorem capCurve_step (p q) (h : IntervalStep (capSeamOf x hx) p q) :
    capCurve x hx p = capCurve x hx q := by
  rcases h with ⟨y, rfl, rfl⟩ | ⟨y, rfl, rfl⟩ <;> refine congrArg (inr ∘ inl) ?_
  · refine (merge_lowerSeam x hx (inl y.1) y.2).trans (Eq.trans ?_
      (merge_lowerSeam x hx (inr (S.interval y).1) (S.interval y).2).symm)
    rw [stripOf_interval]
  · exact (merge_interval_cancel x hx y).symm

theorem capCurve_rep (C) : capCurve x hx (capRep x hx C) = C := by
  rcases C with (c | c) | (y | h) <;> try rfl
  exact congrArg (inr ∘ inl) ((merge_lowerSeam x hx (inl y.1.1) y.1.2).trans (merge_val x y))

theorem cap_connected (p) :
    EqvGen (IntervalStep (capSeamOf x hx)) p (capRep x hx (capCurve x hx p)) := by
  rcases p with c | (c | h) | ⟨⟨m, hm⟩, i⟩
  iterate 3 exact .refl _
  have h := connected_strip x (IntervalStep (capSeamOf x hx))
    (fun m i => inr (inr (capSeamOf x hx (inl m), i))) (fun y => .rel _ _ (.inl ⟨y, rfl, rfl⟩))
    (congrArg (fun z => inr (inr (z, !x.2))) (Subtype.ext (by simp [capSeamOf, lowerSeam]))) m i
  have e : capSeamOf x hx (inl m) = ⟨m, hm⟩ := Subtype.ext (by simp [capSeamOf, lowerSeam, hm])
  rw [e] at h
  exact h

/-- **The cap**: the seam that joins the two marks bounds the disc over the interval between
them. -/
def cap : DisorientedSurface S (cancel x hx) where
  Seam := {m : S.Mark // m ≠ inr (snk x)}
  Region := S.Circle ⊕ Merged x
  seamOf := capSeamOf x hx
  regionOf p := curveRegion x (capCurve x hx p)
  regionOf_step p q h := congrArg (curveRegion x) (capCurve_step x hx p q h)
  euler := halfEuler x
  dots _ := 0
  seam_ends z := by
    obtain ⟨(s | t), hz⟩ := z
    · by_cases hs : s = x.1
      · subst hs
        refine .inr ⟨inl (inr (snk x)), inl (inl x.1), rfl, rfl, fun m => ?_⟩
        rcases m with (m | m) | (⟨m, hm⟩ | ⟨m, hm⟩) <;>
          simp [capSeamOf, lowerSeam, markOf, Subtype.ext_iff, cancel] <;>
          simp_all
      · refine .inr ⟨inr (inl ⟨s, hs⟩), inl (inl s), rfl, rfl, fun m => ?_⟩
        rcases m with (m | m) | (⟨m, hm⟩ | ⟨m, hm⟩) <;>
          simp [capSeamOf, lowerSeam, markOf, Subtype.ext_iff, cancel] <;>
          (try split_ifs) <;> simp_all [Ne.symm hs]
    · have ht : t ≠ snk x := fun e => hz (congrArg inr e)
      refine .inr ⟨inl (inr t), inr (inr ⟨t, ht⟩), rfl, rfl, fun m => ?_⟩
      rcases m with (m | m) | (⟨m, hm⟩ | ⟨m, hm⟩) <;>
        simp [capSeamOf, lowerSeam, markOf, Subtype.ext_iff, cancel] <;>
        (try split_ifs) <;> simp_all [Ne.symm ht]
  exists_genus r := ⟨0, by
    rw [natCard_curves (fun p q h => congrArg (curveRegion x) (capCurve_step x hx p q h))
      (capCurve x hx) (capRep x hx) (capCurve_step x hx) (capCurve_rep x hx)
      (cap_connected x hx) r, natCard_halfCurve x r]
    simp only [capCurve_rep]⟩

/-! ### The surface from the smoothing without the marks -/

/-- The seams of the cup at the marks of the two ends. -/
def cupSeamOf : EndMark (cancel x hx) S → {m : S.Mark // m ≠ inl x.1}
  | inr m => ⟨upperSeam x m, by unfold upperSeam; split_ifs with h <;> simp [h]⟩
  | inl m => ⟨markOf x hx m, by
      rcases m with s | t
      · exact fun e => s.2 (inl.inj e)
      · exact inr_ne_inl⟩

/-- The curves of the cup. -/
def cupCurve : BoundaryPiece (cancel x hx) S {m : S.Mark // m ≠ inl x.1} → HalfCurve x
  | inl (inl c) => inl (inl c)
  | inl (inr h) => inr (inr h)
  | inr (inl c) => inl (inr c)
  | inr (inr (z, i)) => inr (inl (merge x (stripOf z.1 i)))

/-- The first piece of a curve of the cup. -/
def cupRep : HalfCurve x → BoundaryPiece (cancel x hx) S {m : S.Mark // m ≠ inl x.1}
  | inl (inl c) => inl (inl c)
  | inl (inr c) => inr (inl c)
  | inr (inl y) => inr (inr (cupSeamOf x hx (inr (inl y.1.1)), y.1.2))
  | inr (inr h) => inl (inr h)

theorem cupCurve_step (p q) (h : IntervalStep (cupSeamOf x hx) p q) :
    cupCurve x hx p = cupCurve x hx q := by
  rcases h with ⟨y, rfl, rfl⟩ | ⟨y, rfl, rfl⟩ <;> refine congrArg (inr ∘ inl) ?_
  · exact (merge_interval_cancel x hx y).symm
  · refine (merge_upperSeam x hx (inl y.1) y.2).trans (Eq.trans ?_
      (merge_upperSeam x hx (inr (S.interval y).1) (S.interval y).2).symm)
    rw [stripOf_interval]

theorem cupCurve_rep (C) : cupCurve x hx (cupRep x hx C) = C := by
  rcases C with (c | c) | (y | h) <;> try rfl
  exact congrArg (inr ∘ inl) ((merge_upperSeam x hx (inl y.1.1) y.1.2).trans (merge_val x y))

theorem cup_connected (p) :
    EqvGen (IntervalStep (cupSeamOf x hx)) p (cupRep x hx (cupCurve x hx p)) := by
  rcases p with (c | h) | c | ⟨⟨m, hm⟩, i⟩
  iterate 3 exact .refl _
  have h := connected_strip x (IntervalStep (cupSeamOf x hx))
    (fun m i => inr (inr (cupSeamOf x hx (inr m), i))) (fun y => .rel _ _ (.inr ⟨y, rfl, rfl⟩))
    (congrArg (fun z => inr (inr (z, !x.2))) (Subtype.ext (by simp [cupSeamOf, upperSeam]))) m i
  have e : cupSeamOf x hx (inr m) = ⟨m, hm⟩ := Subtype.ext (by simp [cupSeamOf, upperSeam, hm])
  rw [e] at h
  exact h

/-- **The cup**: the cap upside down. -/
def cup : DisorientedSurface (cancel x hx) S where
  Seam := {m : S.Mark // m ≠ inl x.1}
  Region := S.Circle ⊕ Merged x
  seamOf := cupSeamOf x hx
  regionOf p := curveRegion x (cupCurve x hx p)
  regionOf_step p q h := congrArg (curveRegion x) (cupCurve_step x hx p q h)
  euler := halfEuler x
  dots _ := 0
  seam_ends z := by
    obtain ⟨(s | t), hz⟩ := z
    · have hs : s ≠ x.1 := fun e => hz (congrArg inl e)
      refine .inr ⟨inr (inl s), inl (inl ⟨s, hs⟩), rfl, rfl, fun m => ?_⟩
      rcases m with (⟨m, hm⟩ | ⟨m, hm⟩) | (m | m) <;>
        simp [cupSeamOf, upperSeam, markOf, Subtype.ext_iff, cancel] <;>
        (try split_ifs) <;> simp_all [Ne.symm hs]
    · by_cases ht : t = snk x
      · subst ht
        refine .inr ⟨inr (inl x.1), inr (inr (snk x)), rfl, rfl, fun m => ?_⟩
        rcases m with (⟨m, hm⟩ | ⟨m, hm⟩) | (m | m) <;>
          simp [cupSeamOf, upperSeam, markOf, Subtype.ext_iff, cancel] <;>
          simp_all
      · refine .inr ⟨inl (inr ⟨t, ht⟩), inr (inr t), rfl, rfl, fun m => ?_⟩
        rcases m with (⟨m, hm⟩ | ⟨m, hm⟩) | (m | m) <;>
          simp [cupSeamOf, upperSeam, markOf, Subtype.ext_iff, cancel] <;>
          (try split_ifs) <;> simp_all [Ne.symm ht]
  exists_genus r := ⟨0, by
    rw [natCard_curves (fun p q h => congrArg (curveRegion x) (cupCurve_step x hx p q h))
      (cupCurve x hx) (cupRep x hx) (cupCurve_step x hx) (cupCurve_rep x hx)
      (cup_connected x hx) r, natCard_halfCurve x r]
    simp only [cupCurve_rep]⟩

/-! ### The two ways round -/

/-- The intervals beside, the merged one being that at the source. -/
theorem merge_sourceSide_val : (merge x (sourceSide x)).1 = sourceSide x := by
  unfold merge
  split_ifs <;> rfl

include hx in
/-- The turned interval is merged with no other. -/
theorem merge_self_val : (merge x x).1 = x := by
  rw [merge, dif_neg (sinkSide_ne x hx).symm]

/-- A merged interval at the source that goes. -/
theorem eq_merge_sourceSide {y : Merged x} (hy : y.1 ≠ x) (h : y.1.1 = x.1) :
    y = merge x (sourceSide x) := by
  have e : y.1 = sourceSide x := Prod.ext h (Bool.eq_not.2 fun e => hy (Prod.ext h e))
  exact Subtype.ext (e.trans (merge_sourceSide_val x).symm)

/-- Sums over intervals, read on merged intervals. -/
theorem sum_merge [Fintype S.Source] (G : Merged x → ℤ) :
    (∑ y, G (merge x y)) = (∑ y, G y) +
      if sinkSide x = sourceSide x then 0 else G (merge x (sourceSide x)) := by
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun y => y ≠ sinkSide x ∨ sinkSide x = sourceSide x) fun y => G (merge x y)]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Fintype.sum_congr _ _ fun y => ?_
    rw [merge_val]
  · split_ifs with h
    · exact Finset.sum_eq_zero fun y _ => absurd (.inr h) y.2
    · rw [Finset.sum_eq_single ⟨sinkSide x, by simp [h]⟩
        (fun y _ hy => (hy (Subtype.ext (by simpa [h] using y.2))).elim) (by simp), merge_sinkSide]

include hx in
/-- Sums over the intervals, split off those at the source that goes. -/
theorem sum_cancel [Fintype S.Source] [Fintype ((cancel x hx).Source × Bool)]
    (G : Merged x → ℤ) :
    (∑ y : (cancel x hx).Source × Bool, G (merge x (y.1.1, y.2))) + G (merge x x) +
      G (merge x (sourceSide x)) = ∑ y, G (merge x y) := by
  let e : S.Source × Bool ≃ (cancel x hx).Source × Bool ⊕ Bool :=
    { toFun := fun y => if h : y.1 = x.1 then inr y.2 else inl (⟨y.1, h⟩, y.2)
      invFun := Sum.elim (fun y => (y.1.1, y.2)) fun i => (x.1, i)
      left_inv := fun y => by
        dsimp only
        split_ifs with h
        · exact Prod.ext h.symm rfl
        · rfl
      right_inv := by
        rintro (⟨⟨s, hs⟩, i⟩ | i)
        · exact dif_neg hs
        · exact dif_pos rfl }
  rw [← e.symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_bool, add_assoc]
  refine congrArg _ ?_
  have two : ∀ (b : Bool) (G' : Bool → ℤ), G' true + G' false = G' b + G' (!b) := fun b G' => by
    cases b <;> simp [add_comm]
  exact (two x.2 fun i => G (merge x (x.1, i))).symm

/-- The merged interval seen from a sink that stays. -/
theorem merge_fromSink {q : S.Sink × Bool} (hq : q.1 ≠ snk x) :
    merge x (fromSink x q) = merge x (S.interval.symm q) := by
  unfold fromSink
  split_ifs with h
  · rw [eq_sourceSide x (by rwa [Equiv.apply_symm_apply]) h, merge_sinkSide]
  · rfl

/-- The euler characteristic of a merged interval. -/
theorem halfEuler_inr (y : Merged x) : halfEuler x (inr y) = 1 -
    if merge x (sourceSide x) = y ∧ sinkSide x = sourceSide x then 1 else 0 := by
  have hy : y.1 = sourceSide x ↔ merge x (sourceSide x) = y :=
    ⟨fun h => h ▸ merge_val x y, fun h => by rw [← h, merge_sourceSide_val]⟩
  simp only [halfEuler, hy]
  split_ifs <;> rfl

/-- The sum of the Euler characteristics of the merged intervals in one region. -/
theorem sum_halfEuler [Fintype S.Source] (G : Merged x → ℤ) :
    (∑ y, halfEuler x (inr y) * G y) = (∑ y, G y) -
      if sinkSide x = sourceSide x then G (merge x (sourceSide x)) else 0 := by
  simp only [halfEuler_inr, sub_mul, one_mul, Finset.sum_sub_distrib]
  congr 1
  by_cases h : sinkSide x = sourceSide x <;> simp [h]

/-- **The cap followed by the cup is the turn.** -/
theorem cap_comp_cup : ((cap x hx).comp (cup x hx)).IsHomeomorphic (turn x hx) := by
  let f := cap x hx
  let g := cup x hx
  let _ : Fintype S.Circle := Fintype.ofFinite _
  let _ : Fintype S.Source := Fintype.ofFinite _
  let _ : Fintype f.Region := (inferInstance : Fintype (S.Circle ⊕ Merged x))
  let _ : Fintype g.Region := (inferInstance : Fintype (S.Circle ⊕ Merged x))
  let _ : Fintype ((cancel x hx).Source × Bool) := Fintype.ofFinite _
  let top : Merged x → Merged x ⊕ Unit := fun y => if y.1 = x then inr () else inl y
  let φ : f.Seam ⊕ g.Seam → S.Mark := Sum.elim Subtype.val Subtype.val
  let φ' : S.Mark → f.Seam ⊕ g.Seam := fun m =>
    if h : m = inr (snk x) then inr ⟨m, by rw [h]; exact inr_ne_inl⟩ else inl ⟨m, h⟩
  let ψ : f.Region ⊕ g.Region → S.Circle ⊕ (Merged x ⊕ Unit) :=
    Sum.elim (Sum.map id inl) (Sum.map id top)
  let ψ' : S.Circle ⊕ (Merged x ⊕ Unit) → f.Region ⊕ g.Region :=
    Sum.elim (fun c => inl (inl c))
      (Sum.elim (fun y => inl (inr y)) fun _ => inr (inr (merge x x)))
  have hne : ∀ y : (cancel x hx).Source × Bool, (merge x (y.1.1, y.2)).1 ≠ x := fun y e => by
    by_cases h : (y.1.1, y.2) = sinkSide x
    · rw [h, merge_sinkSide, merge_sourceSide_val] at e
      exact sourceSide_ne x e
    · rw [merge, dif_neg h] at e
      exact y.1.2 (congrArg Prod.fst e)
  have hmark : ∀ m : (cancel x hx).Mark, ∀ i,
      (merge x (stripOf (markOf x hx m) i)).1 ≠ x := by
    rintro (s | t) i
    · exact hne (s, i)
    · show (merge x (S.interval.symm (t.1, i))).1 ≠ x
      rw [← merge_fromSink x (q := (t.1, i)) t.2]
      exact hne ((cancel x hx).interval.symm (t, i))
  refine comp_isHomeomorphic_of (f := f) (g := g) (M := turn x hx) φ φ' ψ ψ' (fun m => rfl)
    (fun c => ?_) (fun m i => ?_) ?_ ?_ ?_ ?_ (fun m => rfl) (fun m => rfl) (fun c => rfl)
    (fun c => rfl) ?_ ?_ (fun r => ?_) fun r => ?_
  · rcases c with c | h
    · rfl
    · show inr (inl (merge x (sourceSide x))) = inr (top (merge x (sourceSide x)))
      rw [show top (merge x (sourceSide x)) = inl (merge x (sourceSide x)) from
        if_neg (by rw [merge_sourceSide_val]; exact sourceSide_ne x)]
  · exact congrArg inr (if_neg (hmark m i)).symm
  · intro m
    simp only [φ']
    split_ifs <;> rfl
  · rintro (c | y | u)
    · rfl
    · rfl
    · exact congrArg inr (if_pos (merge_self_val x hx))
  · rintro (⟨m, hm⟩ | ⟨m, hm⟩)
    · show _ = Quot.mk _ (φ' m)
      rw [show φ' m = inl ⟨m, hm⟩ from dif_neg hm]
    · show _ = Quot.mk _ (φ' m)
      by_cases h : m = inr (snk x)
      · rw [show φ' m = inr ⟨m, hm⟩ from dif_pos h]
      · rw [show φ' m = inl ⟨m, h⟩ from dif_neg h]
        rcases m with s | t
        · exact (Quot.sound ⟨inl ⟨s, fun e => hm (congrArg inl e)⟩, rfl, rfl⟩).symm
        · exact (Quot.sound ⟨inr ⟨t, fun e => h (congrArg inr e)⟩, rfl, rfl⟩).symm
  · rintro ((c | y) | (c | y))
    · rfl
    · rfl
    · exact (Quot.sound (.inl ⟨inl c, rfl, rfl⟩)).symm
    · by_cases hy : y.1 = x
      · show _ = Quot.mk _ (ψ' (inr (top y)))
        rw [show top y = inr () from if_pos hy,
          show y = merge x x from Subtype.ext (hy.trans (merge_self_val x hx).symm)]
        rfl
      · show _ = Quot.mk _ (ψ' (inr (top y)))
        rw [show top y = inl y from if_neg hy]
        show _ = Quot.mk (f.RegionJoined g) (inl (inr y))
        by_cases h : y.1.1 = x.1
        · rw [eq_merge_sourceSide x hy h]
          by_cases hB : sinkSide x = sourceSide x
          · exact (Quot.sound (.inl ⟨inr ⟨(), hB⟩, rfl, rfl⟩)).symm
          · rw [← merge_sinkSide]
            exact (Quot.sound (.inr ⟨inl ⟨(sinkSide x).1, sinkSide_fst_ne x hx hB⟩,
              (sinkSide x).2, rfl, rfl⟩)).symm
        · rw [← merge_val x y]
          exact (Quot.sound (.inr ⟨inl ⟨y.1.1, h⟩, y.1.2, rfl, rfl⟩)).symm
  · rintro ⟨z, hz⟩ i
    show inr (inl (merge x (stripOf z i))) = inr (turnSide x (z, i))
    simp [turnSide, hz]
  · rintro ⟨z, hz⟩ i
    show inr (top (merge x (stripOf z i))) = inr (turnSide x (z, i))
    by_cases h : z = inr (snk x) ∧ i = x.2
    · obtain ⟨rfl, rfl⟩ := h
      rw [show stripOf (inr (snk x)) x.2 = x from interval_symm_snk x hx]
      simp [turnSide, top, merge_self_val x hx]
    · have hv : (merge x (stripOf z i)).1 ≠ x := by
        have hne' : stripOf z i ≠ x := by
          rcases z with s | t
          · exact fun e => hz (congrArg inl (congrArg Prod.fst e))
          · exact fun e => h ⟨congrArg inr ((stripOf_inr_eq_iff x hx t i).1 e).1,
              ((stripOf_inr_eq_iff x hx t i).1 e).2⟩
        intro e
        by_cases h' : stripOf z i = sinkSide x
        · rw [h', merge_sinkSide, merge_sourceSide_val] at e
          exact sourceSide_ne x e
        · rw [merge, dif_neg h'] at e
          exact hne' e
      simp [turnSide, top, h, hv]
  · show turnEuler x r =
      (∑ a : S.Circle ⊕ Merged x, if ψ (inl a) = r then halfEuler x a else 0) +
        (∑ a : S.Circle ⊕ Merged x, if ψ (inr a) = r then halfEuler x a else 0) -
      ∑ y : (cancel x hx).Source × Bool,
        if inr (inl (merge x (y.1.1, y.2))) = r then 1 else 0
    let G : Merged x → ℤ := fun y => if inr (inl y) = r then 1 else 0
    let H : Merged x → ℤ := fun y => if inr (top y) = r then 1 else 0
    have e₁ : (∑ a : S.Circle ⊕ Merged x, if ψ (inl a) = r then halfEuler x a else 0) =
        ∑ y, halfEuler x (inr y) * G y := by
      rw [Fintype.sum_sum_type]
      refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun c _ => ite_self 0) ?_).trans (zero_add _)
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [G, mul_ite, mul_one, mul_zero]
      rfl
    have e₂ : (∑ a : S.Circle ⊕ Merged x, if ψ (inr a) = r then halfEuler x a else 0) =
        ∑ y, halfEuler x (inr y) * H y := by
      rw [Fintype.sum_sum_type]
      refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun c _ => ite_self 0) ?_).trans (zero_add _)
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [H, mul_ite, mul_one, mul_zero]
      rfl
    have e₃ := sum_cancel x hx G
    rw [sum_merge] at e₃
    rw [e₁, e₂, sum_halfEuler, sum_halfEuler,
      show (∑ y : (cancel x hx).Source × Bool, if inr (inl (merge x (y.1.1, y.2))) = r
        then (1 : ℤ) else 0) = ∑ y : (cancel x hx).Source × Bool, G (merge x (y.1.1, y.2)) from rfl]
    have hm : top (merge x (sourceSide x)) = inl (merge x (sourceSide x)) :=
      if_neg (by rw [merge_sourceSide_val]; exact sourceSide_ne x)
    have hH : H (merge x (sourceSide x)) = G (merge x (sourceSide x)) := by simp only [H, G, hm]
    have hsum : (∑ y, H y) = (∑ y, G y) - G (merge x x) + if inr (inr ()) = r then 1 else 0 := by
      have htop : top (merge x x) = inr () := if_pos (merge_self_val x hx)
      rw [← Finset.add_sum_erase _ H (Finset.mem_univ (merge x x)),
        ← Finset.add_sum_erase _ G (Finset.mem_univ (merge x x))]
      rw [Finset.sum_congr rfl fun y hy => (show H y = G y by
        simp only [H, G, top, if_neg fun e : y.1 = x => Finset.ne_of_mem_erase hy
          (Subtype.ext (e.trans (merge_self_val x hx).symm))])]
      simp only [H, htop]
      ring
    rw [hH, hsum]
    change S.Circle ⊕ (Merged x ⊕ Unit) at r
    rcases r with c | y | u
    · simp [G, turnEuler] at *
      try omega
    · have hy : y.1 = sourceSide x ↔ merge x (sourceSide x) = y :=
        ⟨fun h => h ▸ merge_val x y, fun h => by rw [← h, merge_sourceSide_val]⟩
      simp only [turnEuler, hy]
      by_cases hB : sinkSide x = sourceSide x <;>
        by_cases hP : merge x (sourceSide x) = y <;> simp [G, hB, hP] at * <;> omega
    · simp [G, turnEuler] at *
      try omega
  · exact ((zero_add _).symm.trans (congrArg₂ (· + ·)
      (Finset.sum_eq_zero fun a _ => ite_self 0).symm
      (Finset.sum_eq_zero fun a _ => ite_self 0).symm) :)

/-- The region of the smoothing without the marks that runs along the intervals beside. -/
def besideRegion : (cancel x hx).Circle ⊕ (cancel x hx).Source × Bool :=
  if h : sinkSide x = sourceSide x then inl (inr ⟨(), h⟩)
  else inr (⟨(sinkSide x).1, sinkSide_fst_ne x hx h⟩, (sinkSide x).2)

/-- The region of the product of the smoothing without the marks along a merged interval, `none`
standing for the disc over the interval between the marks. -/
def restRegion (y : Merged x) : Option ((cancel x hx).Circle ⊕ (cancel x hx).Source × Bool) :=
  if y.1 = x then none
  else if h : y.1.1 = x.1 then some (besideRegion x hx) else some (inr (⟨y.1.1, h⟩, y.1.2))

theorem besideRegion_of_eq (h : sinkSide x = sourceSide x) :
    besideRegion x hx = inl (inr ⟨(), h⟩) := dif_pos h

theorem besideRegion_of_ne (h : sinkSide x ≠ sourceSide x) :
    besideRegion x hx = inr (⟨(sinkSide x).1, sinkSide_fst_ne x hx h⟩, (sinkSide x).2) := dif_neg h

theorem restRegion_merge_self : restRegion x hx (merge x x) = none :=
  if_pos (merge_self_val x hx)

theorem restRegion_merge_sourceSide :
    restRegion x hx (merge x (sourceSide x)) = some (besideRegion x hx) := by
  rw [restRegion, if_neg (by rw [merge_sourceSide_val]; exact sourceSide_ne x),
    dif_pos (by rw [merge_sourceSide_val])]

theorem restRegion_merge (z : (cancel x hx).Source × Bool) :
    restRegion x hx (merge x (z.1.1, z.2)) = some (inr z) := by
  by_cases h : (z.1.1, z.2) = sinkSide x
  · have hB : sinkSide x ≠ sourceSide x := fun e => z.1.2 (congrArg Prod.fst (h.trans e) :)
    rw [h, merge_sinkSide, restRegion_merge_sourceSide, besideRegion_of_ne x hx hB]
    exact congrArg (some ∘ inr) (Prod.ext (Subtype.ext (congrArg Prod.fst h).symm)
      (congrArg Prod.snd h).symm)
  · rw [merge, dif_neg h, restRegion, if_neg fun e => z.1.2 (congrArg Prod.fst e),
      dif_neg z.1.2]
    rfl

/-- The seam of the product of the smoothing without the marks over a mark, the new seam over the
two that go. -/
def restSeam : S.Mark → (cancel x hx).Mark ⊕ Unit
  | inl s => if h : s = x.1 then inr () else inl (inl ⟨s, h⟩)
  | inr t => if h : t = snk x then inr () else inl (inr ⟨t, h⟩)

theorem restSeam_source : restSeam x hx (inl x.1) = inr () := dif_pos (Eq.refl x.1)

theorem restSeam_sink : restSeam x hx (inr (snk x)) = inr () := dif_pos (Eq.refl (snk x))

theorem restSeam_markOf (m : (cancel x hx).Mark) : restSeam x hx (markOf x hx m) = inl m := by
  rcases m with ⟨s, h⟩ | ⟨t, h⟩ <;> exact dif_neg h

theorem restSeam_lowerSeam (m : S.Mark) :
    restSeam x hx (lowerSeam x m) = restSeam x hx m := by
  unfold lowerSeam
  split_ifs with h
  · subst h
    rw [restSeam_source, restSeam_sink]
  · rfl

theorem restSeam_upperSeam (m : S.Mark) :
    restSeam x hx (upperSeam x m) = restSeam x hx m := by
  unfold upperSeam
  split_ifs with h
  · subst h
    rw [restSeam_source, restSeam_sink]
  · rfl

/-- The product of the smoothing without the marks with a seam around a disc beside. -/
abbrev seamedProduct : DisorientedSurface (cancel x hx) (cancel x hx) :=
  (DisorientedSurface.product (cancel x hx)).withSeamedDisc (besideRegion x hx) x.2

/-- The side of a seam of the product with the disc. -/
theorem restRegion_side (z : S.Mark) (i : Bool) : restRegion x hx (merge x (stripOf z i)) =
    (seamedProduct x hx).regionOf (inr (inr (restSeam x hx z, i))) := by
  have corner : ∀ (m : S.Mark), restSeam x hx m = inr () →
      merge x (stripOf m x.2) = merge x x → merge x (stripOf m (!x.2)) = merge x (sourceSide x) →
      ∀ i, restRegion x hx (merge x (stripOf m i)) =
        (seamedProduct x hx).regionOf (inr (inr (restSeam x hx m, i))) := fun m hm h₁ h₂ i => by
    rw [hm]
    rcases Bool.eq_or_eq_not i x.2 with rfl | rfl
    · rw [h₁, restRegion_merge_self]
      exact (if_pos rfl).symm
    · rw [h₂, restRegion_merge_sourceSide]
      exact (if_neg (Bool.not_ne_self x.2)).symm
  rcases z with s | t
  · by_cases hs : s = x.1
    · subst hs
      exact corner (inl x.1) (restSeam_source x hx) rfl rfl i
    · rw [show restSeam x hx (inl s) = inl (inl ⟨s, hs⟩) from dif_neg hs]
      exact restRegion_merge x hx (⟨s, hs⟩, i)
  · by_cases ht : t = snk x
    · subst ht
      exact corner (inr (snk x)) (restSeam_sink x hx) (congrArg (merge x) (interval_symm_snk x hx))
        (merge_sinkSide x) i
    · rw [show restSeam x hx (inr t) = inl (inr ⟨t, ht⟩) from dif_neg ht]
      rw [show merge x (stripOf (inr t) i) = merge x (S.interval.symm (t, i)) from rfl,
        ← merge_fromSink x (q := (t, i)) ht]
      exact restRegion_merge x hx ((cancel x hx).interval.symm (⟨t, ht⟩, i))

/-- **The cup followed by the cap is the product with a seam around a disc.** -/
theorem cup_comp_cap : ((cup x hx).comp (cap x hx)).IsHomeomorphic (seamedProduct x hx) := by
  let f := cup x hx
  let g := cap x hx
  let M := seamedProduct x hx
  let _ : Fintype S.Circle := Fintype.ofFinite _
  let _ : Fintype S.Source := Fintype.ofFinite _
  let _ : Fintype f.Region := (inferInstance : Fintype (S.Circle ⊕ Merged x))
  let _ : Fintype g.Region := (inferInstance : Fintype (S.Circle ⊕ Merged x))
  let φ : f.Seam ⊕ g.Seam → M.Seam :=
    Sum.elim (fun z => restSeam x hx z.1) fun z => restSeam x hx z.1
  let φ' : M.Seam → f.Seam ⊕ g.Seam := fun z =>
    inl (z.elim (fun m => f.seamOf (inl m)) fun _ => f.seamOf (inr (inr (snk x))))
  let ψ₀ : S.Circle ⊕ Merged x → M.Region :=
    Sum.elim (fun c => some (inl (inl c))) (restRegion x hx)
  let ψ : f.Region ⊕ g.Region → M.Region := Sum.elim ψ₀ ψ₀
  let back : (cancel x hx).Circle ⊕ (cancel x hx).Source × Bool → S.Circle ⊕ Merged x :=
    Sum.elim (Sum.map id fun _ => merge x (sourceSide x)) fun z => inr (merge x (z.1.1, z.2))
  let ψ' : M.Region → f.Region ⊕ g.Region := fun r => inl (r.elim (inr (merge x x)) back)
  have hback : ∀ r, ψ₀ (back r) = some r := by
    rintro ((c | ⟨u, hu⟩) | z)
    · rfl
    · show restRegion x hx (merge x (sourceSide x)) = _
      rw [restRegion_merge_sourceSide, besideRegion_of_eq x hx hu]
      rfl
    · exact restRegion_merge x hx z
  have hrest : ∀ y, ψ' (restRegion x hx y) = inl (inr y) := fun y => by
    by_cases hy : y.1 = x
    · rw [show y = merge x x from Subtype.ext (hy.trans (merge_self_val x hx).symm),
        restRegion_merge_self]
      rfl
    by_cases h : y.1.1 = x.1
    · rw [eq_merge_sourceSide x hy h, restRegion_merge_sourceSide]
      by_cases hB : sinkSide x = sourceSide x
      · rw [besideRegion_of_eq x hx hB]
        rfl
      · rw [besideRegion_of_ne x hx hB]
        exact congrArg (inl ∘ inr) (merge_sinkSide x)
    · rw [show restRegion x hx y = some (inr (⟨y.1.1, h⟩, y.1.2)) from
        (if_neg hy).trans (dif_neg h)]
      exact congrArg (inl ∘ inr) (merge_val x y)
  refine comp_isHomeomorphic_of (f := f) (g := g) (M := M) φ φ' ψ ψ' ?_ (fun c => rfl) ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun r => ?_) fun r => ?_
  · exact fun m => (restSeam_upperSeam x hx m).trans (restSeam_lowerSeam x hx m).symm
  · intro m i
    exact congrArg (restRegion x hx)
      ((merge_upperSeam x hx m i).trans (merge_lowerSeam x hx m i).symm)
  · rintro (m | u)
    · exact restSeam_markOf x hx m
    · exact (restSeam_upperSeam x hx (inr (snk x))).trans (restSeam_sink x hx)
  · rintro (_ | r)
    · exact restRegion_merge_self x hx
    · exact hback r
  · have key : ∀ m : S.Mark, φ' (restSeam x hx m) = inl (f.seamOf (inr m)) := fun m => by
      refine congrArg inl (Subtype.ext ?_)
      rcases m with s | t
      · by_cases hs : s = x.1
        · simp [restSeam, hs, f, cup, cupSeamOf, upperSeam]
        · rw [show restSeam x hx (inl s) = inl (inl ⟨s, hs⟩) from dif_neg hs]
          exact (if_neg fun e => hs (inl_injective e)).symm
      · by_cases ht : t = snk x
        · simp [restSeam, ht, f, cup, cupSeamOf, upperSeam]
        · rw [show restSeam x hx (inr t) = inl (inr ⟨t, ht⟩) from dif_neg ht]
          rfl
    rintro (⟨m, hm⟩ | ⟨m, hm⟩) <;> show _ = Quot.mk _ (φ' (restSeam x hx m)) <;> rw [key]
    · exact congrArg (Quot.mk _ ∘ inl) (Subtype.ext (if_neg hm).symm)
    · refine Eq.trans ?_ (Quot.sound ⟨m, rfl, rfl⟩).symm
      exact congrArg (Quot.mk _ ∘ inr) (Subtype.ext (if_neg hm).symm)
  · rintro ((c | y) | (c | y))
    · rfl
    · exact congrArg (Quot.mk _) (hrest y).symm
    · exact (Quot.sound (.inl ⟨c, rfl, rfl⟩)).symm
    · refine Eq.trans ?_ (congrArg (Quot.mk _) (hrest y).symm)
      have h := Quot.sound (r := f.RegionJoined g) (.inr ⟨inl y.1.1, y.1.2, rfl, rfl⟩)
      have hu : merge x (stripOf (upperSeam x (inl y.1.1)) y.1.2) = y :=
        (merge_upperSeam x hx (inl y.1.1) y.1.2).trans (merge_val x y)
      have hl : merge x (stripOf (lowerSeam x (inl y.1.1)) y.1.2) = y :=
        (merge_lowerSeam x hx (inl y.1.1) y.1.2).trans (merge_val x y)
      refine Eq.trans ?_ (h.symm.trans ?_)
      · exact congrArg (Quot.mk _ ∘ inr ∘ inr) hl.symm
      · exact congrArg (Quot.mk _ ∘ inl ∘ inr) hu
  · exact fun m => restSeam_markOf x hx m
  · exact fun m => restSeam_markOf x hx m
  · rintro (c | ⟨u, hu⟩)
    · rfl
    · exact hback (inl (inr ⟨u, hu⟩))
  · rintro (c | ⟨u, hu⟩)
    · rfl
    · exact hback (inl (inr ⟨u, hu⟩))
  · exact fun z i => restRegion_side x hx z.1 i
  · exact fun z i => restRegion_side x hx z.1 i
  · let G : Merged x → ℤ := fun y => if restRegion x hx y = r then 1 else 0
    have e : (∑ a : S.Circle ⊕ Merged x, if ψ₀ a = r then halfEuler x a else 0) =
        ∑ y, halfEuler x (inr y) * G y := by
      rw [Fintype.sum_sum_type]
      refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun c _ => ite_self 0) ?_).trans (zero_add _)
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [G, mul_ite, mul_one, mul_zero]
      rfl
    have e' : (∑ y : S.Source × Bool,
        if ψ (inl (f.regionOf (sidePiece f.seamOf (inr (inl y.1)) y.2))) = r then (1 : ℤ) else 0) =
        ∑ y, G (merge x y) := Fintype.sum_congr _ _ fun y => by
      show (if restRegion x hx (merge x (stripOf (upperSeam x (inl y.1)) y.2)) = r then (1 : ℤ)
        else 0) = _
      rw [merge_upperSeam x hx]
      rfl
    show M.euler r = (∑ a : S.Circle ⊕ Merged x, if ψ₀ a = r then halfEuler x a else 0) +
      (∑ a : S.Circle ⊕ Merged x, if ψ₀ a = r then halfEuler x a else 0) - _
    rw [e, e', sum_halfEuler, sum_merge]
    have hm : G (merge x (sourceSide x)) = if some (besideRegion x hx) = r then 1 else 0 := by
      simp only [G, restRegion_merge_sourceSide]
    have hG : (∑ y, G y) = if ∃ c, r = some (inl (inl c)) then 0 else 1 := by
      split_ifs with hc
      · obtain ⟨c, rfl⟩ := hc
        refine Finset.sum_eq_zero fun y _ => if_neg fun e => ?_
        have := hrest y
        rw [e] at this
        exact inl_ne_inr (inl_injective this)
      · obtain ⟨y, hy⟩ : ∃ y, restRegion x hx y = r := by
          rcases r with _ | ((c | h) | z)
          · exact ⟨_, restRegion_merge_self x hx⟩
          · exact absurd ⟨c, rfl⟩ hc
          · exact ⟨_, hback (inl (inr h))⟩
          · exact ⟨_, hback (inr z)⟩
        rw [Finset.sum_eq_single y (fun y' _ hne => if_neg fun e => hne ?_) (by simp)]
        · exact if_pos hy
        · have := (hrest y').symm.trans ((congrArg ψ' (e.trans hy.symm)).trans (hrest y))
          exact inr_injective (inl_injective this)
    have hnot : ∀ c, besideRegion x hx ≠ inl (inl c) := fun c e => by
      by_cases hB : sinkSide x = sourceSide x
      · rw [besideRegion_of_eq x hx hB] at e
        exact inr_ne_inl (inl_injective e)
      · rw [besideRegion_of_ne x hx hB] at e
        exact inr_ne_inl e
    rcases r with _ | ((c | ⟨u, hu⟩) | z)
    · rw [hG.trans (if_neg fun ⟨c, h⟩ => Option.some_ne_none _ h.symm),
        hm.trans (if_neg (Option.some_ne_none _))]
      show (1 : ℤ) = _
      simp
    · rw [hG.trans (if_pos ⟨c, rfl⟩), hm.trans (if_neg fun e => hnot c (Option.some.inj e)),
        show M.euler (some (inl (inl c))) = 0 from
          (congrArg ((0 : ℤ) - ·) (if_neg (hnot c))).trans (sub_zero 0)]
      simp
    · obtain rfl : u = () := rfl
      have he := besideRegion_of_eq x hx hu
      rw [hG.trans (if_neg fun ⟨c, h⟩ => inr_ne_inl (inl_injective (Option.some.inj h))),
        hm.trans (if_pos (congrArg some he)),
        show M.euler (some (inl (inr ⟨(), hu⟩))) = 0 - 1 from
          congrArg ((0 : ℤ) - ·) (if_pos he)]
      simp [hu]
    · rw [hG.trans (if_neg fun ⟨c, h⟩ => inr_ne_inl (Option.some.inj h))]
      by_cases hz : besideRegion x hx = inr z
      · have hB : sinkSide x ≠ sourceSide x := fun hB => by
          rw [besideRegion_of_eq x hx hB] at hz
          exact inl_ne_inr hz
        rw [hm.trans (if_pos (congrArg some hz)),
          show M.euler (some (inr z)) = 1 - 1 from congrArg ((1 : ℤ) - ·) (if_pos hz)]
        simp [hB]
      · rw [hm.trans (if_neg fun e => hz (Option.some.inj e)),
          show M.euler (some (inr z)) = 1 - 0 from congrArg ((1 : ℤ) - ·) (if_neg hz)]
        simp
  · exact (by rcases r with _ | r <;> rfl : M.dots r = 0).trans
      (((zero_add _).symm.trans (congrArg₂ (· + ·)
        (Finset.sum_eq_zero fun a _ => ite_self 0).symm
        (Finset.sum_eq_zero fun a _ => ite_self 0).symm)) :)

/-! ### The isomorphism -/

/-- The cap has degree zero. -/
theorem degree_cap : (cap x hx).degree = 0 := by
  let _ : Fintype S.Circle := Fintype.ofFinite _
  let _ : Fintype S.Source := Fintype.ofFinite _
  let _ : Fintype S.Sink := Fintype.ofFinite _
  let _ : Fintype (cap x hx).Region := (inferInstance : Fintype (S.Circle ⊕ Merged x))
  have hd : (∑ᶠ r, ((cap x hx).dots r : ℤ)) = 0 := finsum_eq_zero_of_forall_eq_zero fun _ => rfl
  have hn : (Nat.card {m : EndMark S (cancel x hx) // m.isEntry = true} : ℤ) =
      Nat.card S.Sink + (Nat.card S.Source - 1) := by
    let e : {m : EndMark S (cancel x hx) // m.isEntry = true} ≃
        S.Sink ⊕ {s : S.Source // s ≠ x.1} :=
      { toFun := fun m => match m with
          | ⟨inl (inr t), _⟩ => inl t
          | ⟨inr (inl s), _⟩ => inr s
          | ⟨inl (inl _), h⟩ => absurd h Bool.false_ne_true
          | ⟨inr (inr _), h⟩ => absurd h Bool.false_ne_true
        invFun := Sum.elim (fun t => ⟨inl (inr t), rfl⟩) fun s => ⟨inr (inl s), rfl⟩
        left_inv := by
          rintro ⟨(m | m) | (m | m), h⟩ <;> first | rfl | exact absurd h Bool.false_ne_true
        right_inv := by rintro (t | s) <;> rfl }
    have h := Nat.card_congr (Equiv.sumCompl fun s : S.Source => s = x.1)
    rw [Nat.card_sum, Nat.card_unique] at h
    rw [Nat.card_congr e, Nat.card_sum]
    push_cast [← h]
    ring
  have hs : (∑ᶠ r, (cap x hx).euler r) = 2 * (Nat.card S.Source : ℤ) - 1 := by
    have h₁ := sum_halfEuler x fun _ => 1
    have h₂ := sum_merge x fun _ => 1
    simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      nsmul_eq_mul] at h₁ h₂
    rw [finsum_eq_sum_of_fintype]
    refine Eq.trans (b := ∑ a : S.Circle ⊕ Merged x, halfEuler x a) rfl ?_
    rw [Fintype.sum_sum_type,
      show (∑ c : S.Circle, halfEuler x (inl c)) = 0 from Finset.sum_eq_zero fun c _ => rfl,
      zero_add, h₁, Nat.card_eq_fintype_card]
    push_cast at h₂
    split_ifs at h₂ ⊢ <;> omega
  rw [degree, eulerChar, hd, hs, hn, S.natCard_source]
  ring

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- **A pair of neighbouring marks with opposite fringes cancels**: the cap is an isomorphism to
the smoothing without them, its inverse a unit times the cup. -/
def cancelIso : (DisCob.of S : DisCob R ω) ≅ DisCob.of (cancel x hx) where
  hom := DisCob.ofSurface (cap x hx)
  inv := ((if x.2 then ω⁻¹ else ω : Rˣ) : R) • DisCob.ofSurface (cup x hx)
  hom_inv_id := by
    rw [Linear.comp_smul, SplitSlide.ofSurface_comp (cap_comp_cup x hx), id_eq_smul_turn x hx]
  inv_hom_id := by
    rw [Linear.smul_comp, SplitSlide.ofSurface_comp (cup_comp_cap x hx),
      show (DisCob.ofSurface (seamedProduct x hx) : (_ : DisCob R ω) ⟶ _) = _ from
        DisCob.ofSurface_withSeamedDisc _ _ _, smul_smul, DisCob.ofSurface_product]
    cases x.2 <;> simp

/-- The isomorphism has degree zero. -/
theorem cancelIso_hom_mem_ofDegree :
    (cancelIso x hx (R := R) (ω := ω)).hom ∈ DisCob.ofDegree R ω 0 S (cancel x hx) :=
  Submodule.subset_span ⟨DisorientedCobordism.mk (cap x hx), degree_cap x hx, rfl⟩

end ClarkMorrisonWalker.PairCancel

end
