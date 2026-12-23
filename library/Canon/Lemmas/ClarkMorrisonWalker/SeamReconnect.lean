/-
Adjacent vertical seams of a product, reconnected.
-/
import Canon.Lemmas.ClarkMorrisonWalker.SplitSlide

/-!
# Turning two adjacent seams of a product

If both ends of an interval of a smoothing see it from sides of one kind, the seams over these
ends in the product face each other, with their fringes or with their backs.  A disc across both
shows that the product is a unit times the turn at the interval: the surface with one seam at
each end of the product in place of the two, and the product elsewhere.

## Main definitions and results

* `ClarkMorrisonWalker.SeamTurn.turn`: the product turned at an interval.
* `ClarkMorrisonWalker.SeamTurn.id_eq_smul_turn`: the identity is a unit times a turn.
-/

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker.SeamTurn

open CategoryTheory Sum Function Relation LocalPicture DisorientedSurface

variable {S : DisorientedSmoothing} (x : S.Source × Bool)

/-- The interval at a side of a mark, named by its source side. -/
def stripOf : S.Mark → Bool → S.Source × Bool
  | inl s, i => (s, i)
  | inr t, i => S.interval.symm (t, i)

/-- The sink at the far end of the interval. -/
abbrev snk : S.Sink := (S.interval x).1

/-- The interval on the other side of the sink. -/
abbrev sinkSide : S.Source × Bool := S.interval.symm (snk x, !x.2)

/-- The interval on the other side of the source. -/
abbrev sourceSide : S.Source × Bool := (x.1, !x.2)

variable (hx : (S.interval x).2 = x.2)

include hx in
/-- The interval arrives at its sink on its side. -/
theorem interval_symm_snk : S.interval.symm (snk x, x.2) = x := by
  rw [Equiv.symm_apply_eq]
  exact Prod.ext rfl hx.symm

/-- The interval beside the turned one at its source is another one. -/
theorem sourceSide_ne : sourceSide x ≠ x := fun h => by
  have := congrArg Prod.snd h
  simp at this

include hx in
/-- The interval beside the turned one at its sink is another one. -/
theorem sinkSide_ne : sinkSide x ≠ x := fun h => by
  have h' : (snk x, !x.2) = S.interval x := (Equiv.symm_apply_eq _).1 h
  have := congrArg Prod.snd h'
  simp [hx] at this

include hx in
/-- The sink sides that lie on the interval. -/
theorem stripOf_inr_eq_iff (t : S.Sink) (i : Bool) :
    stripOf (inr t) i = x ↔ t = snk x ∧ i = x.2 := by
  constructor
  · intro h
    have h' : (t, i) = S.interval x := by rw [← h]; exact (Equiv.apply_symm_apply _ _).symm
    exact ⟨congrArg Prod.fst h', (congrArg Prod.snd h').trans hx⟩
  · rintro ⟨rfl, rfl⟩
    exact interval_symm_snk x hx

/-! ### The product with a disc cut out across the two seams -/

/-- The mark over which a half of a cut seam runs: `true` is the half above the disc at the
sink. -/
def halfMark (j : Bool) : S.Mark := if j then inr (snk x) else inl x.1

/-- The seams with a disc cut out. -/
def cutSeamOf : EndMark S (S.disjointUnion fourMarks) → S.Mark ⊕ Bool
  | inl m => inl m
  | inr (inl (inl s)) => if s = x.1 then inr false else inl (inl s)
  | inr (inr (inl t)) => if t = snk x then inr true else inl (inr t)
  | inr (inl (inr u)) => if u = true then inr true else inl (inl x.1)
  | inr (inr (inr u)) => if u = x.2 then inr false else inl (inr (snk x))

/-- The region at a side of a seam with a disc cut out: the upper half of the interval is apart. -/
def cutSide : (S.Mark ⊕ Bool) × Bool → (S.Source × Bool) ⊕ Unit
  | (inl m, i) => inl (stripOf m i)
  | (inr j, i) => if i = x.2 then inr () else inl (stripOf (halfMark x j) i)

/-- The regions with a disc cut out. -/
def cutRegionOf : BoundaryPiece S (S.disjointUnion fourMarks) (S.Mark ⊕ Bool) →
    S.Circle ⊕ ((S.Source × Bool) ⊕ Unit)
  | inl c => inl c
  | inr (inl (inl c)) => inl c
  | inr (inl (inr c)) => c.elim
  | inr (inr p) => inr (cutSide x p)

/-- The region over an interval of the upper end. -/
def topStrip (y : S.Source × Bool) : (S.Source × Bool) ⊕ Unit :=
  if y = x then inr () else inl y

include hx in
/-- The region at a side of a mark of the upper end is that over its interval. -/
theorem cutSide_top (m : S.Mark) (i : Bool) :
    cutSide x (cutSeamOf x (inr (Sum.map inl inl m)), i) = topStrip x (stripOf m i) := by
  rcases m with s | t
  · show cutSide x (if s = x.1 then inr false else inl (inl s), i) = topStrip x (s, i)
    by_cases hs : s = x.1
    · subst hs
      by_cases hi : i = x.2
      · subst hi
        simp [cutSide, topStrip]
      · have : (x.1, i) ≠ x := fun h => hi (congrArg Prod.snd h)
        simp [cutSide, topStrip, stripOf, hi, this, halfMark]
    · have : (s, i) ≠ x := fun h => hs (congrArg Prod.fst h)
      simp [cutSide, topStrip, stripOf, hs, this]
  · show cutSide x (if t = snk x then inr true else inl (inr t), i) =
      topStrip x (stripOf (inr t) i)
    by_cases ht : t = snk x
    · subst ht
      by_cases hi : i = x.2
      · subst hi
        simp [cutSide, topStrip, stripOf, interval_symm_snk x hx]
      · have : stripOf (inr (snk x)) i ≠ x := fun h => hi ((stripOf_inr_eq_iff x hx _ _).1 h).2
        simp [cutSide, topStrip, hi, this, halfMark]
    · have : stripOf (inr t) i ≠ x := fun h => ht ((stripOf_inr_eq_iff x hx _ _).1 h).1
      simp [cutSide, topStrip, ht, this]

/-- The two ends of an interval lie on it. -/
theorem stripOf_interval (y : S.Source × Bool) :
    stripOf (inr (S.interval y).1) (S.interval y).2 = stripOf (inl y.1) y.2 := by
  simp [stripOf]

include hx in
/-- Intervals keep the regions with a disc cut out. -/
theorem cutRegionOf_step (p q) (h : IntervalStep (cutSeamOf x) p q) :
    cutRegionOf x p = cutRegionOf x q := by
  rcases h with ⟨y, rfl, rfl⟩ | ⟨⟨s | u, i⟩, rfl, rfl⟩
  · exact congrArg (inr ∘ inl) (stripOf_interval y).symm
  · refine congrArg inr ((cutSide_top x hx (inl s) i).trans ?_)
    refine Eq.trans ?_ (cutSide_top x hx (inr (S.interval (s, i)).1) (S.interval (s, i)).2).symm
    rw [stripOf_interval]
  · show inr (cutSide x (cutSeamOf x (inr (inl (inr u))), i)) =
      inr (cutSide x (cutSeamOf x (inr (inr (inr (if i then u else !u)))), i))
    have h₁ := interval_symm_snk x hx
    rcases hb : x.2 <;> cases u <;> cases i <;>
      simp [cutSeamOf, cutSide, halfMark, stripOf, hb] <;>
      simp_all [Prod.ext_iff]

/-- Each cut seam has two ends. -/
theorem cut_seam_ends (z : S.Mark ⊕ Bool) : (∀ m, cutSeamOf x m ≠ z) ∨
    ∃ a b : EndMark S (S.disjointUnion fourMarks), a.isEntry = true ∧ b.isEntry = false ∧
      ∀ m, cutSeamOf x m = z ↔ m = a ∨ m = b := by
  rcases z with (s | t) | (_ | _)
  · by_cases hs : s = x.1
    · subst hs
      refine .inr ⟨inr (inl (inr false)), inl (inl x.1), rfl, rfl, fun m => ?_⟩
      rcases m with (m | m) | ((m | m) | (m | m)) <;> simp only [cutSeamOf] <;> (try split_ifs) <;>
        simp_all [DisorientedSmoothing.disjointUnion]
    · refine .inr ⟨inr (inl (inl s)), inl (inl s), rfl, rfl, fun m => ?_⟩
      rcases m with (m | m) | ((m | m) | (m | m)) <;> simp only [cutSeamOf] <;> (try split_ifs) <;>
        simp_all [DisorientedSmoothing.disjointUnion, Ne.symm hs]
  · by_cases ht : t = snk x
    · subst ht
      refine .inr ⟨inl (inr (snk x)), inr (inr (inr (!x.2))), rfl, rfl, fun m => ?_⟩
      rcases m with (m | m) | ((m | m) | (m | m)) <;> simp only [cutSeamOf] <;> (try split_ifs) <;>
        simp_all [DisorientedSmoothing.disjointUnion, Bool.eq_not]
    · refine .inr ⟨inl (inr t), inr (inr (inl t)), rfl, rfl, fun m => ?_⟩
      rcases m with (m | m) | ((m | m) | (m | m)) <;> simp only [cutSeamOf] <;> (try split_ifs) <;>
        simp_all [DisorientedSmoothing.disjointUnion, Ne.symm ht]
  · refine .inr ⟨inr (inl (inl x.1)), inr (inr (inr x.2)), rfl, rfl, fun m => ?_⟩
    rcases m with (m | m) | ((m | m) | (m | m)) <;> simp only [cutSeamOf] <;> (try split_ifs) <;>
      simp_all [DisorientedSmoothing.disjointUnion]
  · refine .inr ⟨inr (inl (inr true)), inr (inr (inl (snk x))), rfl, rfl, fun m => ?_⟩
    rcases m with (m | m) | ((m | m) | (m | m)) <;> simp only [cutSeamOf] <;> (try split_ifs) <;>
      simp_all [DisorientedSmoothing.disjointUnion]

/-- The Euler characteristics with a disc cut out: annuli and discs. -/
def cutEuler : S.Circle ⊕ ((S.Source × Bool) ⊕ Unit) → ℤ := Sum.elim (fun _ => 0) fun _ => 1

include hx in
/-- A piece is joined by intervals to the first piece of its curve. -/
theorem cut_connected (z : S.Mark ⊕ Bool) (i : Bool) :
    EqvGen (IntervalStep (cutSeamOf x)) (inr (inr (z, i)))
      (match cutSide x (z, i) with
        | inl y => inr (inr (inl (inl y.1), y.2))
        | inr _ => inr (inr (inr true, x.2))) := by
  have lower : ∀ t j, EqvGen (IntervalStep (cutSeamOf x)) (inr (inr (inl (inr t), j)))
      (inr (inr (inl (inl (stripOf (inr t) j).1), (stripOf (inr t) j).2))) := fun t j =>
    .symm _ _ (.rel _ _ (.inl ⟨S.interval.symm (t, j), rfl, by simp [sidePiece, cutSeamOf]⟩))
  rcases z with (s | t) | j
  · exact .refl _
  · exact lower t i
  by_cases hi : i = x.2
  · subst hi
    simp only [cutSide, if_true]
    cases j
    · refine .rel _ _ (.inr ⟨(inl x.1, x.2), ?_, ?_⟩)
      · simp [sidePiece, cutSeamOf]
      · show _ = sidePiece (cutSeamOf x) (inr (inr (inl (S.interval x).1))) (S.interval x).2
        simp [sidePiece, cutSeamOf, hx]
    · exact .refl _
  · obtain rfl : i = !x.2 := Bool.eq_not.2 hi
    simp only [cutSide, if_neg hi]
    cases j
    · refine .symm _ _ (.rel _ _ (.inr ⟨(inr false, !x.2), ?_, ?_⟩))
      · simp [sidePiece, cutSeamOf, halfMark, stripOf]
      · show _ = sidePiece (cutSeamOf x)
          (inr (inr (inr (if !x.2 then false else !false)))) (!x.2)
        rcases hb : x.2 <;> simp [sidePiece, cutSeamOf, hb]
    · refine .trans _ _ _ (.rel _ _ (.inr ⟨(inr true, !x.2), ?_, ?_⟩)) (lower _ _)
      · simp [sidePiece, cutSeamOf]
      · show _ = sidePiece (cutSeamOf x) (inr (inr (inr (if !x.2 then true else !true)))) (!x.2)
        rcases hb : x.2 <;> simp [sidePiece, cutSeamOf, hb]

/-- The product with a disc cut out across the seams at the ends of the interval. -/
def cut : DisorientedSurface S (S.disjointUnion fourMarks) where
  Seam := S.Mark ⊕ Bool
  Region := S.Circle ⊕ ((S.Source × Bool) ⊕ Unit)
  seamOf := cutSeamOf x
  regionOf := cutRegionOf x
  regionOf_step := cutRegionOf_step x hx
  euler := cutEuler
  dots _ := 0
  seam_ends := cut_seam_ends x
  exists_genus r := by
    refine ⟨0, ?_⟩
    let κ : BoundaryPiece S (S.disjointUnion fourMarks) (S.Mark ⊕ Bool) →
        (S.Circle ⊕ S.Circle) ⊕ ((S.Source × Bool) ⊕ Unit) := fun
      | inl c => inl (inl c)
      | inr (inl (inl c)) => inl (inr c)
      | inr (inl (inr c)) => c.elim
      | inr (inr p) => inr (cutSide x p)
    rw [natCard_curves (cutRegionOf_step x hx) κ
      (fun
        | inl (inl c) => inl c
        | inl (inr c) => inr (inl (inl c))
        | inr (inl y) => inr (inr (inl (inl y.1), y.2))
        | inr (inr _) => inr (inr (inr true, x.2)))
      (fun p q h => by
        have h' := cutRegionOf_step x hx p q h
        rcases h with ⟨y, rfl, rfl⟩ | ⟨y, rfl, rfl⟩ <;> exact congrArg inr (inr.inj h'))
      (by rintro ((c | c) | (⟨s, i⟩ | _)) <;> simp [κ, cutSide, stripOf])
      (by
        rintro (c | (c | c) | ⟨z, i⟩)
        exacts [.refl _, .refl _, c.elim, by
          have h := cut_connected x hx z i
          show EqvGen _ _ (match (inr (cutSide x (z, i)) :
            (S.Circle ⊕ S.Circle) ⊕ ((S.Source × Bool) ⊕ Unit)) with
            | inl (inl c) => _ | inl (inr c) => _ | inr (inl y) => _ | inr (inr _) => _)
          revert h
          cases cutSide x (z, i) <;> exact id]) r]
    rcases r with c | w
    · rw [show Nat.card _ = 2 from Nat.card_eq_two_iff.2 ⟨⟨inl (inl c), rfl⟩, ⟨inl (inr c), rfl⟩,
        fun e => (by cases congrArg Subtype.val e), Set.eq_univ_of_forall fun p => ?_⟩]
      · simp [cutEuler]
      · obtain ⟨(c' | c') | (y | y), h⟩ := p <;> simp [cutRegionOf] at h <;> subst h <;> simp
    · rw [show Nat.card _ = 1 from Nat.card_eq_one_iff_exists.2 ⟨⟨inr w, by
        rcases w with y | ⟨⟨⟩⟩ <;> simp [cutRegionOf, cutSide, stripOf]⟩, fun p => ?_⟩]
      · simp [cutEuler]
      · obtain ⟨(c' | c') | (y | y), h⟩ := p <;>
          simp [cutRegionOf, cutSide, stripOf] at h <;> subst h <;> rfl

/-! ### The turn -/

/-- The intervals, the two beside the turned one counted once. -/
abbrev Merged : Type := {y : S.Source × Bool // y ≠ sinkSide x ∨ sinkSide x = sourceSide x}

/-- The merged interval of an interval. -/
def merge (y : S.Source × Bool) : Merged x :=
  if h : y = sinkSide x then
    ⟨sourceSide x, (em (sourceSide x = sinkSide x)).symm.imp id Eq.symm⟩
  else ⟨y, .inl h⟩

/-- A merged interval is merged into itself. -/
theorem merge_val (y : Merged x) : merge x y.1 = y := by
  unfold merge
  split_ifs with h
  · rcases y.2 with h' | h'
    · exact absurd h h'
    · exact Subtype.ext (h'.symm.trans h.symm)
  · rfl

/-- The two intervals beside the turned one are merged. -/
theorem merge_sinkSide : merge x (sinkSide x) = merge x (sourceSide x) := by
  unfold merge
  rw [dif_pos rfl]
  split_ifs <;> rfl

/-- The seam of a turn at a mark of the lower end. -/
def lowerSeam (m : S.Mark) : S.Mark := if m = inr (snk x) then inl x.1 else m

/-- The seam of a turn at a mark of the upper end. -/
def upperSeam (m : S.Mark) : S.Mark := if m = inl x.1 then inr (snk x) else m

/-- The region at a side of a seam of a turn. -/
def turnSide : S.Mark × Bool → Merged x ⊕ Unit
  | (z, i) => if z = inr (snk x) ∧ i = x.2 then inr () else inl (merge x (stripOf z i))

/-- The regions of a turn. -/
def turnRegionOf : BoundaryPiece S S S.Mark → S.Circle ⊕ (Merged x ⊕ Unit)
  | inl c => inl c
  | inr (inl c) => inl c
  | inr (inr p) => inr (turnSide x p)

include hx in
/-- The region at a lower mark of a turn is that of the merged interval. -/
theorem turnSide_lower (m : S.Mark) (i : Bool) :
    turnSide x (lowerSeam x m, i) = inl (merge x (stripOf m i)) := by
  by_cases h : m = inr (snk x)
  · subst h
    by_cases hi : i = x.2
    · subst hi
      simp [turnSide, lowerSeam, stripOf, interval_symm_snk x hx]
    · obtain rfl : i = !x.2 := Bool.eq_not.2 hi
      simp [turnSide, lowerSeam, stripOf, ← merge_sinkSide]
  · simp [turnSide, lowerSeam, h]

include hx in
/-- The region at an upper mark of a turn, the turned interval being apart. -/
theorem turnSide_upper (m : S.Mark) (i : Bool) :
    turnSide x (upperSeam x m, i) = Sum.map (merge x) id (topStrip x (stripOf m i)) := by
  by_cases h : m = inl x.1
  · subst h
    by_cases hi : i = x.2
    · subst hi
      simp [turnSide, upperSeam, topStrip, stripOf]
    · obtain rfl : i = !x.2 := Bool.eq_not.2 hi
      simp [turnSide, upperSeam, topStrip, stripOf, sourceSide_ne x, ← merge_sinkSide]
  · simp only [upperSeam, if_neg h, turnSide, topStrip]
    rcases m with s | t
    · have : (s, i) ≠ x := fun e => h (congrArg inl (congrArg Prod.fst e))
      simp [stripOf, this]
    · by_cases hti : t = snk x ∧ i = x.2
      · simp [hti.1, hti.2, stripOf, interval_symm_snk x hx]
      · simp [(stripOf_inr_eq_iff x hx t i).not.2 hti, hti]

include hx in
/-- Intervals keep the regions of a turn. -/
theorem turnRegionOf_step (p q)
    (h : IntervalStep (Sum.elim (lowerSeam x) (upperSeam x)) p q) :
    turnRegionOf x p = turnRegionOf x q := by
  rcases h with ⟨y, rfl, rfl⟩ | ⟨y, rfl, rfl⟩ <;> refine congrArg inr ?_
  · refine (turnSide_lower x hx _ _).trans (Eq.trans ?_ (turnSide_lower x hx _ _).symm)
    rw [stripOf_interval]
  · refine (turnSide_upper x hx _ _).trans (Eq.trans ?_ (turnSide_upper x hx _ _).symm)
    rw [stripOf_interval]

/-- The Euler characteristics of a turn. -/
def turnEuler : S.Circle ⊕ (Merged x ⊕ Unit) → ℤ
  | inl _ => 0
  | inr (inl y) => if y.1 = sourceSide x ∧ sinkSide x = sourceSide x then 0 else 1
  | inr (inr _) => 1

/-- The curves of a turn. -/
def turnCurve : BoundaryPiece S S S.Mark →
    (S.Circle ⊕ S.Circle) ⊕ (Merged x ⊕ (Unit ⊕ {_u : Unit // sinkSide x = sourceSide x}))
  | inl c => inl (inl c)
  | inr (inl c) => inl (inr c)
  | inr (inr (z, i)) =>
    if h : z = inr (snk x) ∧ i ≠ x.2 ∧ sinkSide x = sourceSide x then
      inr (inr (inr ⟨(), h.2.2⟩))
    else inr (Sum.map id inl (turnSide x (z, i)))

/-- The first piece of a curve of a turn. -/
def turnRep :
    (S.Circle ⊕ S.Circle) ⊕ (Merged x ⊕ (Unit ⊕ {_u : Unit // sinkSide x = sourceSide x})) →
      BoundaryPiece S S S.Mark
  | inl (inl c) => inl c
  | inl (inr c) => inr (inl c)
  | inr (inl y) => inr (inr (inl y.1.1, y.1.2))
  | inr (inr (inl _)) => inr (inr (inr (snk x), x.2))
  | inr (inr (inr _)) => inr (inr (inr (snk x), !x.2))

/-- The first piece of a curve lies on it. -/
theorem turnCurve_rep (C) : turnCurve x (turnRep x C) = C := by
  rcases C with (c | c) | (y | (_ | ⟨_, h⟩))
  · rfl
  · rfl
  · simp [turnRep, turnCurve, turnSide, stripOf, merge_val]
  · simp [turnRep, turnCurve, turnSide]
  · simp [turnRep, turnCurve, h]

include hx in
/-- Intervals keep the curves of a turn. -/
theorem turnCurve_step (p q) (h : IntervalStep (Sum.elim (lowerSeam x) (upperSeam x)) p q) :
    turnCurve x p = turnCurve x q := by
  rcases h with ⟨y, rfl, rfl⟩ | ⟨y, rfl, rfl⟩
  · have hne : ∀ m, lowerSeam x m ≠ inr (snk x) := fun m => by
      unfold lowerSeam; split_ifs with h <;> simp [h]
    simp only [sidePiece, Sum.elim_inl, turnCurve, hne, false_and, dite_false]
    rw [turnSide_lower x hx, turnSide_lower x hx, stripOf_interval]
  · have key : ∀ m i, turnCurve x (sidePiece (Sum.elim (lowerSeam x) (upperSeam x)) (inr m) i) =
        if h : stripOf m i ≠ x ∧ sinkSide x = sourceSide x ∧ stripOf m i = sourceSide x then
          inr (inr (inr ⟨(), h.2.1⟩))
        else inr (Sum.map id inl (Sum.map (merge x) id (topStrip x (stripOf m i)))) := fun m i => by
      simp only [sidePiece, Sum.elim_inr, turnCurve, turnSide_upper x hx]
      refine dite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
      constructor
      · rintro ⟨hm, hi, he⟩
        obtain rfl : i = !x.2 := Bool.eq_not.2 hi
        have : stripOf m (!x.2) = sourceSide x := by
          unfold upperSeam at hm
          split_ifs at hm with h
          · subst h; rfl
          · subst hm; exact he
        exact ⟨this.symm ▸ sourceSide_ne x, he, this⟩
      · rintro ⟨hne, he, hy⟩
        rcases m with s | t
        · obtain ⟨rfl, rfl⟩ : s = x.1 ∧ i = !x.2 :=
            ⟨congrArg Prod.fst hy, congrArg Prod.snd hy⟩
          simp [upperSeam, he]
        · have h₂ : (t, i) = (snk x, !x.2) := by
            refine S.interval.symm.injective ?_
            exact hy.trans he.symm
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h₂
          simp [upperSeam, he]
    rw [key (inl y.1), key (inr (S.interval y).1)]
    simp only [stripOf_interval]

include hx in
/-- Every piece is joined by intervals to the first one of its curve. -/
theorem turn_connected (p) : EqvGen (IntervalStep (Sum.elim (lowerSeam x) (upperSeam x))) p
    (turnRep x (turnCurve x p)) := by
  have low : ∀ (s : S.Source) i, EqvGen (IntervalStep (Sum.elim (lowerSeam x) (upperSeam x)))
      (inr (inr (inl s, i))) (turnRep x (inr (inl (merge x (s, i))))) := fun s i => by
    by_cases h : (s, i) = sinkSide x
    · rw [merge, dif_pos h]
      refine .rel _ _ (.inl ⟨(s, i), by simp [sidePiece, lowerSeam], ?_⟩)
      have e : S.interval (s, i) = (snk x, !x.2) := by rw [h, Equiv.apply_symm_apply]
      simp [sidePiece, lowerSeam, turnRep, e]
    · rw [merge, dif_neg h]
      exact .refl _
  rcases p with c | c | ⟨z, i⟩
  · exact .refl _
  · exact .refl _
  rcases z with s | t
  · have : turnCurve x (inr (inr (inl s, i))) = inr (inl (merge x (s, i))) := by
      simp [turnCurve, turnSide, stripOf]
    rw [this]
    exact low s i
  · by_cases ht : t = snk x
    · subst ht
      by_cases hi : i = x.2
      · subst hi
        simp [turnCurve, turnSide, turnRep]
        exact .refl _
      · obtain rfl : i = !x.2 := Bool.eq_not.2 hi
        by_cases he : sinkSide x = sourceSide x
        · simp [turnCurve, he, turnRep]
          exact .refl _
        · have : turnCurve x (inr (inr (inr (snk x), !x.2))) =
              inr (inl (merge x (sinkSide x))) := by
            simp [turnCurve, turnSide, he, stripOf]
          rw [this]
          refine .trans _ _ _ (.symm _ _ (.rel _ _ (.inr ⟨sinkSide x, rfl, ?_⟩))) ?_
          · simp [sidePiece, upperSeam]
          · have hne : (sinkSide x).1 ≠ x.1 := fun e => by
              rcases Bool.eq_or_eq_not (sinkSide x).2 x.2 with e' | e'
              · exact sinkSide_ne x hx (Prod.ext e e')
              · exact he (Prod.ext e e')
            simpa [sidePiece, upperSeam, hne] using low (sinkSide x).1 (sinkSide x).2
    · have hc : turnCurve x (inr (inr (inr t, i))) =
          inr (inl (merge x (stripOf (inr t) i))) := by
        simp [turnCurve, turnSide, ht]
      rw [hc]
      refine .trans _ _ _ (.symm _ _ (.rel _ _ (.inl ⟨S.interval.symm (t, i), rfl, ?_⟩))) ?_
      · simp [sidePiece, lowerSeam, ht]
      · simpa [sidePiece, lowerSeam, stripOf] using
          low (S.interval.symm (t, i)).1 (S.interval.symm (t, i)).2

/-- The product turned at an interval: in place of the two seams at its ends one seam at each
end. -/
def turn : DisorientedSurface S S where
  Seam := S.Mark
  Region := S.Circle ⊕ (Merged x ⊕ Unit)
  seamOf := Sum.elim (lowerSeam x) (upperSeam x)
  regionOf := turnRegionOf x
  regionOf_step := turnRegionOf_step x hx
  euler := turnEuler x
  dots _ := 0
  seam_ends z := by
    rcases z with s | t
    · by_cases hs : s = x.1
      · subst hs
        refine .inr ⟨inl (inr (snk x)), inl (inl x.1), rfl, rfl, fun m => ?_⟩
        rcases m with (m | m) | (m | m) <;>
          simp [lowerSeam, upperSeam] <;> (try split_ifs) <;> simp_all
      · refine .inr ⟨inr (inl s), inl (inl s), rfl, rfl, fun m => ?_⟩
        rcases m with (m | m) | (m | m) <;>
          simp [lowerSeam, upperSeam] <;> (try split_ifs) <;> simp_all [Ne.symm hs]
    · by_cases ht : t = snk x
      · subst ht
        refine .inr ⟨inr (inl x.1), inr (inr (snk x)), rfl, rfl, fun m => ?_⟩
        rcases m with (m | m) | (m | m) <;>
          simp [lowerSeam, upperSeam] <;> (try split_ifs) <;> simp_all
      · refine .inr ⟨inl (inr t), inr (inr t), rfl, rfl, fun m => ?_⟩
        rcases m with (m | m) | (m | m) <;>
          simp [lowerSeam, upperSeam] <;> (try split_ifs) <;> simp_all [Ne.symm ht]
  exists_genus r := by
    refine ⟨0, ?_⟩
    rw [natCard_curves (turnRegionOf_step x hx) (turnCurve x) (turnRep x) (turnCurve_step x hx)
      (turnCurve_rep x) (turn_connected x hx) r]
    have hf : ∀ C, turnRegionOf x (turnRep x C) =
        Sum.map (Sum.elim id id) (Sum.elim inl (Sum.elim inr fun _ => inl (merge x (sourceSide x))))
          C := by
      rintro ((c | c) | (y | (_ | ⟨_, h⟩)))
      · rfl
      · rfl
      · simp [turnRep, turnRegionOf, turnSide, stripOf, merge_val]
      · simp [turnRep, turnRegionOf, turnSide]
      · simp [turnRep, turnRegionOf, turnSide, stripOf, ← merge_sinkSide]
    simp only [hf]
    rcases r with c | (y | _)
    · rw [show Nat.card _ = 2 from Nat.card_eq_two_iff.2 ⟨⟨inl (inl c), rfl⟩, ⟨inl (inr c), rfl⟩,
        fun e => (by cases congrArg Subtype.val e), Set.eq_univ_of_forall fun p => ?_⟩]
      · simp [turnEuler]
      · obtain ⟨(c' | c') | (y | (z | z)), h⟩ := p <;> simp at h <;> subst h <;> simp
    · by_cases hy : y.1 = sourceSide x ∧ sinkSide x = sourceSide x
      · have hm : merge x (sourceSide x) = y := hy.1 ▸ merge_val x y
        rw [show Nat.card _ = 2 from Nat.card_eq_two_iff.2 ⟨⟨inr (inl y), rfl⟩,
          ⟨inr (inr (inr ⟨(), hy.2⟩)), by simp [hm]⟩,
          fun e => (by cases congrArg Subtype.val e),
          Set.eq_univ_of_forall fun p => ?_⟩]
        · simp [turnEuler, hy]
        · obtain ⟨(c' | c') | (y' | (z | ⟨z, hz⟩)), h⟩ := p <;> simp at h
          · subst h; simp
          · simp
      · rw [show Nat.card _ = 1 from Nat.card_eq_one_iff_exists.2
          ⟨⟨inr (inl y), rfl⟩, fun p => ?_⟩]
        · simp [turnEuler, hy]
        · obtain ⟨(c' | c') | (y' | (z | ⟨z, hz⟩)), h⟩ := p <;> simp at h
          · subst h; rfl
          · refine absurd ⟨?_, hz⟩ hy
            rw [← h, merge]
            split_ifs <;> rfl
    · rw [show Nat.card _ = 1 from Nat.card_eq_one_iff_exists.2
        ⟨⟨inr (inr (inl ())), rfl⟩, fun p => ?_⟩]
      · simp [turnEuler]
      · obtain ⟨(c' | c') | (y' | (z | z)), h⟩ := p <;> simp at h
        rfl

/-! ### The turn as a surface of a pairing and joins -/

/-- A turn has genus zero. -/
theorem genus_turn (r : S.Circle ⊕ (Merged x ⊕ Unit)) (g : ℕ)
    (hg : (turn x hx).euler r = 2 - 2 * (g : ℤ) - Nat.card ((turn x hx).BoundaryCurve r)) :
    g = 0 := by
  have hpos : 0 < Nat.card ((turn x hx).BoundaryCurve r) := by
    have : Finite ((turn x hx).BoundaryCurve r) :=
      Finite.of_surjective (Quot.mk _) Quot.mk_surjective
    refine Nat.card_pos_iff.2 ⟨?_, this⟩
    rcases r with c | (y | u)
    · exact ⟨Quot.mk _ ⟨inl c, rfl⟩⟩
    · exact ⟨Quot.mk _ ⟨inr (inr (inl y.1.1, y.1.2)), by
        simp [turn, turnRegionOf, turnSide, stripOf, merge_val]⟩⟩
    · exact ⟨Quot.mk _ ⟨inr (inr (inr (snk x), x.2)), by
        simp [turn, turnRegionOf, turnSide]⟩⟩
  have h0 : 0 ≤ turnEuler x r := by
    rcases r with c | (y | u) <;> simp only [turnEuler] <;> (try split_ifs) <;> norm_num
  change turnEuler x r = _ at hg
  omega

/-- Renaming the seams keeps the steps along intervals. -/
theorem intervalStep_map_iff {Z Z' : Type} (e : Z ≃ Z') {f : EndMark S S → Z}
    {f' : EndMark S S → Z'} (hf : ∀ m, e (f m) = f' m) (p q : BoundaryPiece S S Z) :
    IntervalStep f p q ↔ IntervalStep f' (Sum.map id (Sum.map id (Prod.map e id)) p)
      (Sum.map id (Sum.map id (Prod.map e id)) q) := by
  have key : ∀ (p : BoundaryPiece S S Z) m i, p = sidePiece f m i ↔
      Sum.map id (Sum.map id (Prod.map e id)) p = sidePiece f' m i := fun p m i => by
    refine ⟨fun h => by simp [h, sidePiece, hf], fun h => ?_⟩
    rcases p with c | c | ⟨z, j⟩ <;> simp [sidePiece] at h ⊢
    exact ⟨e.injective (h.1.trans (hf m).symm), h.2⟩
  simp only [IntervalStep, ← key]

/-- The seams of a turn as a pairing of the marks. -/
def turnMate : EndMark S S → EndMark S S
  | inl m =>
    if m = inl x.1 then inl (inr (snk x)) else if m = inr (snk x) then inl (inl x.1) else inr m
  | inr m =>
    if m = inl x.1 then inr (inr (snk x)) else if m = inr (snk x) then inr (inl x.1) else inl m

include hx in
/-- The turn is the surface of its pairing that joins the two ends of every circle and interval
but the turned one. -/
theorem ofJoins_isHomeomorphic_turn {mate : EndMark S S → EndMark S S} (h : IsSeamPairing mate)
    (hmate : ∀ m, mate m = turnMate x m) {join : Piece S ⊕ Piece S → Piece S ⊕ Piece S → Prop}
    (hjoin : ∀ a b, join a b ↔ ∃ p, p ≠ inr x ∧ a = inl p ∧ b = inr p) :
    (DisorientedSurface.ofJoins h join).IsHomeomorphic (turn x hx) := by
  have hz : ∀ m, (turn x hx).seamOf (mate m) = (turn x hx).seamOf m := by
    rintro (m | m) <;> rw [hmate] <;> simp only [turnMate] <;> split_ifs <;>
      simp_all [turn, lowerSeam, upperSeam]
  have hend : ∀ m, (turn x hx).seamOf (h.seamOf m).1 = (turn x hx).seamOf m := fun m => by
    rcases (h.seamOf_eq_iff m _).1 rfl with e | e
    · exact congrArg _ e.symm
    · conv_rhs => rw [e]
      exact (hz _).symm
  let eZ : PairingSeam S S ≃ S.Mark := Equiv.ofBijective (fun z => (turn x hx).seamOf z.1)
    ⟨fun z z' e => Subtype.ext ((turn x hx).eq_of_seamOf_eq e (z.2.trans z'.2.symm)), fun w => by
      rcases (turn x hx).seam_ends w with hw | ⟨a, b, ha, -, hw⟩
      · exact absurd (show (turn x hx).seamOf
            (match w with | inl s => inl (inl s) | inr t => inr (inr t)) = w by
          rcases w with s | t <;> simp [turn, lowerSeam, upperSeam]) (hw _)
      · exact ⟨⟨a, ha⟩, (hw a).2 (.inl rfl)⟩⟩
  let col : BoundaryPiece S S (PairingSeam S S) → S.Circle ⊕ (Merged x ⊕ Unit) := fun p =>
    turnRegionOf x (Sum.map id (Sum.map id (Prod.map eZ id)) p)
  have hbot : ∀ m i, col (sidePiece h.seamOf (inl m) i) = inr (inl (merge x (stripOf m i))) :=
    fun m i => congrArg inr ((congrArg (fun z => turnSide x (z, i)) (hend (inl m))).trans
      (turnSide_lower x hx m i))
  have htop : ∀ m i, col (sidePiece h.seamOf (inr m) i) =
      inr (Sum.map (merge x) id (topStrip x (stripOf m i))) :=
    fun m i => congrArg inr ((congrArg (fun z => turnSide x (z, i)) (hend (inr m))).trans
      (turnSide_upper x hx m i))
  have hcol : ∀ p q, JoinStep h.seamOf join p q → col p = col q := by
    rintro p q ((⟨y, rfl, rfl⟩ | ⟨y, rfl, rfl⟩) | ⟨a, b, hab, rfl, rfl⟩)
    · rw [hbot, hbot, stripOf_interval]
    · rw [htop, htop, stripOf_interval]
    · obtain ⟨p, hp, rfl, rfl⟩ := (hjoin a b).1 hab
      rcases p with c | y
      · rfl
      · refine (hbot (inl y.1) y.2).trans (Eq.trans ?_ (htop (inl y.1) y.2).symm)
        have : y ≠ x := fun e => hp (congrArg inr e)
        simp [topStrip, stripOf, this]
  let rep : S.Circle ⊕ (Merged x ⊕ Unit) → BoundaryPiece S S (PairingSeam S S) := fun
    | inl c => inl c
    | inr (inl y) => sidePiece h.seamOf (inl (inl y.1.1)) y.1.2
    | inr (inr _) => sidePiece h.seamOf (inr (inl x.1)) x.2
  let q₀ := Quot.mk (JoinStep h.seamOf join)
  have low : ∀ m i, q₀ (sidePiece h.seamOf (inl m) i) =
      q₀ (sidePiece h.seamOf (inl (inl (stripOf m i).1)) (stripOf m i).2) := by
    rintro (s | t) i
    · rfl
    · exact (Quot.sound (.inl (.inl ⟨S.interval.symm (t, i), rfl, by simp⟩))).symm
  have high : ∀ m i, q₀ (sidePiece h.seamOf (inr m) i) =
      q₀ (sidePiece h.seamOf (inr (inl (stripOf m i).1)) (stripOf m i).2) := by
    rintro (s | t) i
    · rfl
    · exact (Quot.sound (.inl (.inr ⟨S.interval.symm (t, i), rfl, by simp⟩))).symm
  have strip : ∀ y, q₀ (sidePiece h.seamOf (inl (inl y.1)) y.2) = q₀ (rep (inr (inl (merge x y)))) :=
    fun y => by
      by_cases hy : y = sinkSide x
      · subst hy
        show _ = q₀ (sidePiece h.seamOf (inl (inl (merge x (sinkSide x)).1.1))
          (merge x (sinkSide x)).1.2)
        rw [merge, dif_pos rfl]
        refine (Quot.sound (.inl (.inl ⟨sinkSide x, rfl, rfl⟩))).trans ?_
        rw [Equiv.apply_symm_apply]
        refine congrArg (fun z => q₀ (inr (inr (z, !x.2)))) ?_
        refine eZ.injective ?_
        refine (hend (inl (inr (snk x)))).trans (Eq.trans ?_ (hend (inl (inl x.1))).symm)
        simp [turn, lowerSeam]
      · show _ = q₀ (sidePiece h.seamOf (inl (inl (merge x y).1.1)) (merge x y).1.2)
        rw [merge, dif_neg hy]
  have upper : ∀ y, q₀ (sidePiece h.seamOf (inr (inl y.1)) y.2) =
      q₀ (rep (inr (Sum.map (merge x) id (topStrip x y)))) := fun y => by
    by_cases hy : y = x
    · subst hy
      simp [topStrip, rep]
    · rw [topStrip, if_neg hy]
      refine Eq.trans ?_ (strip y)
      exact (Quot.sound (.inr ⟨inl (inr y), inr (inr y),
        (hjoin _ _).2 ⟨inr y, fun e => hy (inr.inj e), rfl, rfl⟩, rfl, rfl⟩)).symm
  have side : ∀ m i, q₀ (sidePiece h.seamOf m i) = q₀ (rep (col (sidePiece h.seamOf m i))) := by
    rintro (m | m) i
    · rw [hbot]; exact (low m i).trans (strip _)
    · rw [htop]; exact (high m i).trans (upper _)
  let eR : Quot (JoinStep h.seamOf join) ≃ S.Circle ⊕ (Merged x ⊕ Unit) :=
    { toFun := Quot.lift col hcol
      invFun := fun r => q₀ (rep r)
      left_inv := Quot.ind fun p => by
        rcases p with c | c | ⟨⟨m, hm⟩, i⟩
        · rfl
        · exact Quot.sound (.inr ⟨inl (inl c), inr (inl c),
            (hjoin _ _).2 ⟨inl c, inl_ne_inr, rfl, rfl⟩, rfl, rfl⟩)
        · have e : h.seamOf m = ⟨m, hm⟩ := (h.seamOf_eq_iff _ _).2 (.inl rfl)
          have hs := (side m i).symm
          simp only [sidePiece, e] at hs
          exact hs
      right_inv := fun r => by
        rcases r with c | (y | _)
        · rfl
        · show col (sidePiece h.seamOf (inl (inl y.1.1)) y.1.2) = _
          rw [hbot]
          exact congrArg (inr ∘ inl) (merge_val x y)
        · show col (sidePiece h.seamOf (inr (inl x.1)) x.2) = _
          rw [htop]
          simp [topStrip, stripOf] }
  refine ⟨eZ, eR, hend, fun p => rfl, fun r => ?_, fun _ => rfl⟩
  obtain ⟨g, hg⟩ := (turn x hx).exists_genus (eR r)
  have hg0 : g = 0 := by
    rcases hr : eR r with c | (y | u) <;> rw [hr] at hg <;>
      exact (genus_turn x hx _ g hg)
  refine hg.trans ?_
  subst hg0
  show (2 : ℤ) - 2 * (0 : ℕ) - _ = 2 - _
  rw [Nat.cast_zero, mul_zero, sub_zero]
  refine congrArg (fun n : ℕ => (2 : ℤ) - n) (Nat.card_congr ?_).symm
  exact Quot.congr (((Equiv.refl _).sumCongr ((Equiv.refl _).sumCongr
    (eZ.prodCongr (Equiv.refl _)))).subtypeEquiv fun p => by
      constructor
      · rintro rfl; rfl
      · intro e; exact eR.injective e) fun p q => intervalStep_map_iff eZ hend p.1 q.1

/-! ### The disc filled in again -/

/-- The ends of two upright seams. -/
theorem upright_ends (z : Bool) :
    ∃ s t, ∀ m, uprightSeam m = z ↔ m = inl (inr t) ∨ m = inl (inl s) := by
  refine ⟨z, !z, ?_⟩
  rintro ((s | t) | (e | e))
  · simp [uprightSeam]
  · cases z <;> cases t <;> simp [uprightSeam]
  · exact e.elim
  · exact e.elim

/-- The ends of the turned seams. -/
theorem turned_ends (z : Bool) :
    ∃ s t, ∀ m, turnedSeam m = z ↔ m = inl (inr t) ∨ m = inl (inl s) := by
  refine ⟨z, z, ?_⟩
  rintro ((s | t) | (e | e))
  · simp [turnedSeam]
  · simp [turnedSeam]
  · exact e.elim
  · exact e.elim

variable (seamOf : EndMark fourMarks DisorientedSmoothing.empty → Bool) (middle : Bool)
  (hstep : ∀ y : Bool × Bool, twoSeamPiece middle (sidePiece seamOf (inl (inl y.1)) y.2) =
    twoSeamPiece middle
      (sidePiece seamOf (inl (inr (fourMarks.interval y).1)) (fourMarks.interval y).2))
  (hmiddle : ∃ s, seamOf (inl (inl s)) = true ∧
    seamOf (inl (inr (fourMarks.interval (s, middle)).1)) = false)
  (hends : ∀ z, ∃ s t, ∀ m, seamOf m = z ↔ m = inl (inr t) ∨ m = inl (inl s))
  (hsrc : ∀ u, seamOf (inl (inl u)) = u)

include hsrc in
/-- **Upright seams in the disc give the product.** -/
theorem cut_comp_product (hmid : middle = x.2)
    (hsnk : ∀ u, seamOf (inl (inr u)) = !decide (u = x.2)) :
    ((cut x hx).comp ((twoSeams seamOf middle hstep hmiddle hends).insertPicture S)).IsHomeomorphic
      (DisorientedSurface.product S) := by
  let g := (twoSeams seamOf middle hstep hmiddle hends).insertPicture S
  let f := cut x hx
  let : Fintype S.Circle := Fintype.ofFinite _
  let : Fintype S.Source := Fintype.ofFinite _
  let : Fintype g.Region :=
    (inferInstance : Fintype ((S.Circle ⊕ S.Source × Bool) ⊕ Option Bool))
  let : Fintype f.Region :=
    (inferInstance : Fintype (S.Circle ⊕ ((S.Source × Bool) ⊕ Unit)))
  let : Fintype ((S.disjointUnion fourMarks).Source × Bool) :=
    (inferInstance : Fintype ((S.Source ⊕ Bool) × Bool))
  let φ : (S.Mark ⊕ Bool) ⊕ (S.Mark ⊕ Bool) → S.Mark :=
    Sum.elim (Sum.elim id (halfMark x)) (Sum.elim id (halfMark x))
  let strip : (S.Source × Bool) ⊕ Unit → S.Circle ⊕ S.Source × Bool :=
    fun w => inr (Sum.elim id (fun _ => x) w)
  let pic : Option Bool → S.Circle ⊕ S.Source × Bool := fun w =>
    inr (w.elim x fun z => if z then sinkSide x else sourceSide x)
  let ψ : (S.Circle ⊕ ((S.Source × Bool) ⊕ Unit)) ⊕
      ((S.Circle ⊕ S.Source × Bool) ⊕ Option Bool) → S.Circle ⊕ S.Source × Bool :=
    Sum.elim (Sum.elim inl strip) (Sum.elim id pic)
  have hstrip : ∀ m i, productRegionOf S (inr (inr (m, i))) = inr (stripOf m i) := by
    rintro (s | t) i <;> rfl
  have htop : ∀ m i, strip (topStrip x (stripOf m i)) = inr (stripOf m i) := fun m i => by
    by_cases h : stripOf m i = x <;> simp [strip, topStrip, h]
  have hside : ∀ z i, strip (cutSide x (z, i)) = inr (stripOf (Sum.elim id (halfMark x) z) i) := by
    rintro (m | j) i
    · rfl
    · by_cases hi : i = x.2
      · subst hi
        cases j <;> simp [cutSide, strip, halfMark, stripOf, interval_symm_snk x hx]
      · simp [cutSide, strip, hi]
  have hpic : ∀ z i, pic (twoSeamPiece middle (inr (inr (z, i)))) =
      inr (stripOf (halfMark x z) i) := fun z i => by
    by_cases hi : i = x.2
    · subst hi
      cases z <;> simp [twoSeamPiece, pic, hmid, halfMark, stripOf, interval_symm_snk x hx]
    · obtain rfl : i = !x.2 := Bool.eq_not.2 hi
      cases z <;> simp [twoSeamPiece, pic, hmid, halfMark, stripOf]
  have hseam : ∀ m : (S.disjointUnion fourMarks).Mark,
      φ (inl (f.seamOf (inr m))) = φ (inr (g.seamOf (inl m))) := by
    rintro ((s | u) | (t | u))
    · show φ (inl (if s = x.1 then inr false else inl (inl s))) = inl s
      by_cases hs : s = x.1 <;> simp [φ, halfMark, hs]
    · show φ (inl (if u = true then inr true else inl (inl x.1))) =
        halfMark x (seamOf (inl (inl u)))
      rw [hsrc]
      cases u <;> rfl
    · show φ (inl (if t = snk x then inr true else inl (inr t))) = inr t
      by_cases ht : t = snk x <;> simp [φ, halfMark, ht]
    · show φ (inl (if u = x.2 then inr false else inl (inr (snk x)))) =
        halfMark x (seamOf (inl (inr u)))
      rw [hsnk]
      by_cases hu : u = x.2 <;> simp [φ, halfMark, hu]
  have joined := fun m => Quot.sound (r := f.SeamJoined g) ⟨m, rfl, rfl⟩
  have jsrc : ∀ u, Quot.mk (f.SeamJoined g)
      (inl (if u = true then inr true else inl (inl x.1))) = Quot.mk _ (inr (inr u)) := fun u =>
    (joined (inl (inr u))).trans (congrArg (fun z => Quot.mk _ (inr (inr z))) (hsrc u))
  have jsnk : ∀ u, Quot.mk (f.SeamJoined g)
      (inl (if u = x.2 then inr false else inl (inr (snk x)))) =
        Quot.mk _ (inr (inr (!decide (u = x.2)))) := fun u =>
    (joined (inr (inr u))).trans (congrArg (fun z => Quot.mk _ (inr (inr z))) (hsnk u))
  have hupper : Quot.mk (f.SeamJoined g) (inl (inr true)) =
      Quot.mk _ (inl (inl (inr (snk x)))) := by
    have h₁ := jsrc true
    have h₂ := jsnk (!x.2)
    simp only [Bool.not_eq_self, decide_false, Bool.not_false] at h₁ h₂
    exact h₁.trans h₂.symm
  have hlower : Quot.mk (f.SeamJoined g) (inl (inr false)) =
      Quot.mk _ (inl (inl (inl x.1))) := by
    have h₁ := jsnk x.2
    have h₂ := jsrc false
    simp only [Bool.false_eq_true, decide_true, Bool.not_true] at h₁ h₂
    exact h₁.trans h₂.symm
  have regions := fun m i => Quot.sound (r := f.RegionJoined g) (.inr ⟨m, i, rfl, rfl⟩)
  have rsrc : ∀ u i, Quot.mk (f.RegionJoined g)
      (inl (inr (cutSide x (if u = true then inr true else inl (inl x.1), i)))) =
        Quot.mk _ (inr (inr (twoSeamPiece middle (inr (inr (u, i)))))) := fun u i =>
    (regions (inl (inr u)) i).trans
      (congrArg (fun z => Quot.mk _ (inr (inr (twoSeamPiece middle (inr (inr (z, i)))))))
        (hsrc u))
  refine comp_isHomeomorphic_of φ (fun m => inl (inl m)) ψ
    (fun r => inl (Sum.elim inl (fun y => inr (inl y)) r)) hseam ?_ ?_ (fun _ => rfl) ?_ ?_ ?_
    (fun m => rfl) ?_ (fun _ => rfl) (fun _ => rfl) ?_ ?_ ?_ ?_
  · rintro (c | c)
    exacts [rfl, c.elim]
  · intro m i
    show strip (cutSide x (cutSeamOf x (inr m), i)) = _
    rcases m with (s | u) | (t | u) <;> refine (hside _ i).trans ?_
    · show inr (stripOf (Sum.elim id (halfMark x)
        (if s = x.1 then inr false else inl (inl s))) i) = inr (s, i)
      by_cases hs : s = x.1 <;> simp [halfMark, stripOf, hs]
    · show inr (stripOf (Sum.elim id (halfMark x)
        (if u = true then inr true else inl (inl x.1))) i) =
          pic (twoSeamPiece middle (inr (inr (seamOf (inl (inl u)), i))))
      rw [hpic, hsrc]
      cases u <;> rfl
    · show inr (stripOf (Sum.elim id (halfMark x)
        (if t = snk x then inr true else inl (inr t))) i) = inr (stripOf (inr t) i)
      by_cases ht : t = snk x <;> simp [halfMark, ht]
    · show inr (stripOf (Sum.elim id (halfMark x)
        (if u = x.2 then inr false else inl (inr (snk x)))) i) =
          pic (twoSeamPiece middle (inr (inr (seamOf (inl (inr u)), i))))
      rw [hpic, hsnk]
      by_cases hu : u = x.2 <;> simp [halfMark, hu]
  · rintro (c | y) <;> rfl
  · rintro ((m | j) | (m | z))
    · rfl
    · cases j
      exacts [hlower, hupper]
    · refine (joined (Sum.map inl inl m)).symm.trans ?_ |> (Eq.trans ?_)
      · rcases m with s | t <;> rfl
      · rcases m with s | t
        · show Quot.mk _ (inl (if s = x.1 then inr false else inl (inl s))) =
            Quot.mk _ (inl (inl (inl s)))
          by_cases hs : s = x.1
          · rw [if_pos hs, hs]; exact hlower
          · rw [if_neg hs]
        · show Quot.mk _ (inl (if t = snk x then inr true else inl (inr t))) =
            Quot.mk _ (inl (inl (inr t)))
          by_cases ht : t = snk x
          · rw [if_pos ht, ht]; exact hupper
          · rw [if_neg ht]
    · cases z
      exacts [(jsrc false).symm, (jsrc true).symm.trans hupper]
  · have topEq : Quot.mk (f.RegionJoined g) (inl (inr (inr ()))) =
        Quot.mk _ (inl (inr (inl x))) := by
      have h₁ := rsrc true x.2
      have h₂ := rsrc false x.2
      simp [cutSide, stripOf, twoSeamPiece, hmid] at h₁ h₂
      exact h₁.trans h₂.symm
    have top : ∀ w, Quot.mk (f.RegionJoined g) (inl (inr w)) =
        Quot.mk _ (inl (inr (inl (Sum.elim id (fun _ => x) w)))) := fun w => by
      rcases w with y | _
      exacts [rfl, topEq]
    rintro ((c | w) | ((c | y) | w))
    · rfl
    · exact top w
    · exact (Quot.sound (.inl ⟨inl c, rfl, rfl⟩)).symm
    · refine (regions (inl (inl y.1)) y.2).symm.trans ?_
      refine Eq.trans (congrArg (fun w => Quot.mk _ (inl (inr w))) (cutSide_top x hx (inl y.1) y.2))
        ((top _).trans (congrArg (fun z => Quot.mk _ (inl (inr (inl z)))) ?_))
      show Sum.elim id (fun _ => x) (topStrip x y) = y
      by_cases h : y = x <;> simp [topStrip, h]
    · rcases w with _ | (_ | _)
      · refine Eq.trans (congrArg (fun z => Quot.mk _ (inr (inr z))) ?_)
          ((rsrc false x.2).symm.trans (congrArg (fun z => Quot.mk _ (inl (inr z))) ?_))
        · simp [twoSeamPiece, hmid] <;> rfl
        · simp [cutSide, stripOf]
      · refine Eq.trans (congrArg (fun z => Quot.mk _ (inr (inr z))) ?_)
          ((rsrc false (!x.2)).symm.trans (congrArg (fun z => Quot.mk _ (inl (inr z))) ?_))
        · simp [twoSeamPiece, hmid] <;> rfl
        · simp [cutSide, stripOf]
      · refine Eq.trans (congrArg (fun z => Quot.mk _ (inr (inr z))) ?_)
          ((rsrc true (!x.2)).symm.trans (congrArg (fun z => Quot.mk _ (inl (inr z))) ?_))
        · simp [twoSeamPiece, hmid] <;> rfl
        · simp [cutSide, stripOf, halfMark]
  · rintro (s | t) <;> rfl
  · intro z i
    exact (hside z i).trans (hstrip _ i).symm
  · rintro (m | z) i
    · exact rfl
    · exact (hpic z i).trans (hstrip _ i).symm
  · intro r
    show Sum.elim (fun _ => 0) (fun _ => 1) r =
      (∑ a : S.Circle ⊕ ((S.Source × Bool) ⊕ Unit), if ψ (inl a) = r then cutEuler a else 0) +
        (∑ a : (S.Circle ⊕ S.Source × Bool) ⊕ Option Bool,
          if ψ (inr a) = r then g.euler a else 0) -
      ∑ y : (S.Source ⊕ Bool) × Bool,
        if strip (cutSide x (cutSeamOf x (inr (inl y.1)), y.2)) = r then 1 else 0
    have h₁ : ∀ y : S.Source × Bool,
        strip (cutSide x (cutSeamOf x (inr (inl (inl y.1))), y.2)) = inr y := fun y =>
      (congrArg strip (cutSide_top x hx (inl y.1) y.2)).trans (htop (inl y.1) y.2)
    have h₂ : ∀ (u i : Bool),
        strip (cutSide x (cutSeamOf x (inr (inl (inr u))), i)) = inr (stripOf (halfMark x u) i) :=
      fun u i => (hside _ i).trans (by cases u <;> rfl)
    let at_ : S.Source × Bool → ℤ := fun y => if inr y = r then 1 else 0
    have corner : ∀ j, at_ (stripOf (halfMark x j) true) + at_ (stripOf (halfMark x j) false) =
        at_ x + at_ (if j then sinkSide x else sourceSide x) := fun j => by
      obtain ⟨s₀, b₀⟩ := x
      have h := interval_symm_snk (s₀, b₀) hx
      cases j <;> cases b₀ <;> simp_all [halfMark, stripOf, sinkSide, sourceSide, add_comm]
    have e₁ : (∑ a : S.Circle ⊕ ((S.Source × Bool) ⊕ Unit),
        if ψ (inl a) = r then cutEuler a else 0) = (∑ y, at_ y) + at_ x := by
      simp only [Fintype.sum_sum_type, Fintype.sum_unique]
      refine Eq.trans ?_ (zero_add _)
      exact congrArg₂ (· + ·) (Finset.sum_eq_zero fun _ _ => ite_self 0) rfl
    have e₂ : (∑ a : (S.Circle ⊕ S.Source × Bool) ⊕ Option Bool,
        if ψ (inr a) = r then g.euler a else 0) =
        (∑ y, at_ y) + (at_ x + (at_ (sinkSide x) + at_ (sourceSide x))) := by
      simp only [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_bool]
      refine congrArg₂ (· + ·) (Eq.trans ?_ (zero_add _)) rfl
      exact congrArg₂ (· + ·) (Finset.sum_eq_zero fun _ _ => ite_self 0) rfl
    have e₃ : (∑ y : (S.Source ⊕ Bool) × Bool,
        if strip (cutSide x (cutSeamOf x (inr (inl y.1)), y.2)) = r then (1 : ℤ) else 0) =
        (∑ y, at_ y) + ((at_ x + at_ (sinkSide x)) + (at_ x + at_ (sourceSide x))) := by
      rw [← (Equiv.sumProdDistrib S.Source Bool Bool).symm.sum_comp, Fintype.sum_sum_type,
        Fintype.sum_prod_type (f := fun q : Bool × Bool => _), Fintype.sum_bool, Fintype.sum_bool,
        Fintype.sum_bool]
      simp only [Equiv.sumProdDistrib_symm_apply_left, Equiv.sumProdDistrib_symm_apply_right, h₁,
        h₂]
      exact congrArg _ (congrArg₂ (· + ·) (corner true) (corner false))
    rw [e₁, e₂, e₃]
    change S.Circle ⊕ S.Source × Bool at r
    rcases r with c | y
    · simp [at_]
    · have : (∑ y', at_ y') = 1 := by simp [at_]
      simp only [this, Sum.elim_inr]
      ring
  · intro r
    show 0 = (∑ a : S.Circle ⊕ ((S.Source × Bool) ⊕ Unit), if ψ (inl a) = r then 0 else 0) +
      ∑ a : (S.Circle ⊕ S.Source × Bool) ⊕ Option Bool, if ψ (inr a) = r then g.dots a else 0
    have : ∀ a, g.dots a = 0 := by rintro ((c | y) | w) <;> rfl
    rw [Finset.sum_eq_zero fun a _ => ite_self 0, Finset.sum_eq_zero fun a _ => ?_, add_zero]
    split_ifs
    exacts [this a, rfl]

include hsrc in
/-- **Turned seams in the disc give the turn.** -/
theorem cut_comp_turn (hmid : middle = !x.2)
    (hsnk : ∀ u, seamOf (inl (inr u)) = decide (u = x.2)) :
    ((cut x hx).comp ((twoSeams seamOf middle hstep hmiddle hends).insertPicture S)).IsHomeomorphic
      (turn x hx) := by
  let g := (twoSeams seamOf middle hstep hmiddle hends).insertPicture S
  let f := cut x hx
  let : Fintype S.Circle := Fintype.ofFinite _
  let : Fintype S.Source := Fintype.ofFinite _
  let : Fintype g.Region :=
    (inferInstance : Fintype ((S.Circle ⊕ S.Source × Bool) ⊕ Option Bool))
  let : Fintype f.Region :=
    (inferInstance : Fintype (S.Circle ⊕ ((S.Source × Bool) ⊕ Unit)))
  let : Fintype ((S.disjointUnion fourMarks).Source × Bool) :=
    (inferInstance : Fintype ((S.Source ⊕ Bool) × Bool))
  let φ : (S.Mark ⊕ Bool) ⊕ (S.Mark ⊕ Bool) → S.Mark :=
    Sum.elim (Sum.elim (lowerSeam x) fun _ => inr (snk x)) (Sum.elim (upperSeam x) (halfMark x))
  let φ' : S.Mark → (S.Mark ⊕ Bool) ⊕ (S.Mark ⊕ Bool) := fun m =>
    if m = inr (snk x) then inl (inr true) else inl (inl m)
  let strip : (S.Source × Bool) ⊕ Unit → Merged x ⊕ Unit := Sum.map (merge x) id
  let pic : Option Bool → Merged x ⊕ Unit := fun w =>
    w.elim (inl (merge x (sourceSide x))) fun z => if z then inr () else inl (merge x x)
  let ψ : (S.Circle ⊕ ((S.Source × Bool) ⊕ Unit)) ⊕
      ((S.Circle ⊕ S.Source × Bool) ⊕ Option Bool) → S.Circle ⊕ (Merged x ⊕ Unit) :=
    Sum.elim (Sum.map id strip) (Sum.elim (Sum.map id fun y => strip (topStrip x y)) (inr ∘ pic))
  have hstrip : ∀ m i, productRegionOf S (inr (inr (m, i))) = inr (stripOf m i) := by
    rintro (s | t) i <;> rfl
  have hx₀ : turnSide x (inr (snk x), !x.2) = inl (merge x (sourceSide x)) := by
    simp [turnSide, stripOf, ← merge_sinkSide]
  have hside : ∀ z i, strip (cutSide x (z, i)) =
      turnSide x (Sum.elim (lowerSeam x) (fun _ => inr (snk x)) z, i) := by
    rintro (m | j) i
    · exact (turnSide_lower x hx m i).symm
    · by_cases hi : i = x.2
      · subst hi
        simp [cutSide, strip, turnSide]
      · obtain rfl : i = !x.2 := Bool.eq_not.2 hi
        cases j <;> simp [cutSide, strip, halfMark, stripOf, hx₀, merge_sinkSide]
  have hpic : ∀ z i, pic (twoSeamPiece middle (inr (inr (z, i)))) =
      turnSide x (halfMark x z, i) := fun z i => by
    by_cases hi : i = x.2
    · subst hi
      cases z <;> simp [twoSeamPiece, pic, hmid, halfMark, turnSide, stripOf]
    · obtain rfl : i = !x.2 := Bool.eq_not.2 hi
      cases z <;> simp [twoSeamPiece, pic, hmid, halfMark, turnSide, stripOf, ← merge_sinkSide]
  have hseam : ∀ m : (S.disjointUnion fourMarks).Mark,
      φ (inl (f.seamOf (inr m))) = φ (inr (g.seamOf (inl m))) := by
    rintro ((s | u) | (t | u))
    · show φ (inl (if s = x.1 then inr false else inl (inl s))) = upperSeam x (inl s)
      by_cases hs : s = x.1 <;> simp [φ, lowerSeam, upperSeam, hs]
    · show φ (inl (if u = true then inr true else inl (inl x.1))) =
        halfMark x (seamOf (inl (inl u)))
      rw [hsrc]
      cases u <;> simp [φ, lowerSeam, halfMark]
    · show φ (inl (if t = snk x then inr true else inl (inr t))) = upperSeam x (inr t)
      by_cases ht : t = snk x <;> simp [φ, lowerSeam, upperSeam, ht]
    · show φ (inl (if u = x.2 then inr false else inl (inr (snk x)))) =
        halfMark x (seamOf (inl (inr u)))
      rw [hsnk]
      by_cases hu : u = x.2 <;> simp [φ, lowerSeam, halfMark, hu]
  have joined := fun m => Quot.sound (r := f.SeamJoined g) ⟨m, rfl, rfl⟩
  have jsrc : ∀ u, Quot.mk (f.SeamJoined g)
      (inl (if u = true then inr true else inl (inl x.1))) = Quot.mk _ (inr (inr u)) := fun u =>
    (joined (inl (inr u))).trans (congrArg (fun z => Quot.mk _ (inr (inr z))) (hsrc u))
  have jsnk : ∀ u, Quot.mk (f.SeamJoined g)
      (inl (if u = x.2 then inr false else inl (inr (snk x)))) =
        Quot.mk _ (inr (inr (decide (u = x.2)))) := fun u =>
    (joined (inr (inr u))).trans (congrArg (fun z => Quot.mk _ (inr (inr z))) (hsnk u))
  have hupper : Quot.mk (f.SeamJoined g) (inl (inr false)) =
      Quot.mk _ (inl (inr true)) := by
    have h₁ := jsnk x.2
    have h₂ := jsrc true
    simp only [decide_true] at h₁ h₂
    exact h₁.trans h₂.symm
  have hlower : Quot.mk (f.SeamJoined g) (inl (inl (inr (snk x)))) =
      Quot.mk _ (inl (inl (inl x.1))) := by
    have h₁ := jsnk (!x.2)
    have h₂ := jsrc false
    simp only [Bool.not_eq_self, Bool.false_eq_true, decide_false] at h₁ h₂
    exact h₁.trans h₂.symm
  have regions := fun m i => Quot.sound (r := f.RegionJoined g) (.inr ⟨m, i, rfl, rfl⟩)
  have rsrc : ∀ u i, Quot.mk (f.RegionJoined g)
      (inl (inr (cutSide x (if u = true then inr true else inl (inl x.1), i)))) =
        Quot.mk _ (inr (inr (twoSeamPiece middle (inr (inr (u, i)))))) := fun u i =>
    (regions (inl (inr u)) i).trans
      (congrArg (fun z => Quot.mk _ (inr (inr (twoSeamPiece middle (inr (inr (z, i)))))))
        (hsrc u))
  refine comp_isHomeomorphic_of φ φ' ψ
    (fun r => inl (Sum.map id (Sum.map Subtype.val id) r)) hseam ?_ ?_ ?_ ?_ ?_ ?_
    (fun m => rfl) ?_ (fun _ => rfl) (fun _ => rfl) ?_ ?_ ?_ ?_
  · rintro (c | c)
    exacts [rfl, c.elim]
  · intro m i
    show inr (strip (cutSide x (cutSeamOf x (inr m), i))) = _
    rcases m with (s | u) | (t | u) <;>
      refine (congrArg inr (hside _ i)).trans ?_
    · show inr (turnSide x (φ (inl (f.seamOf (inr (inl (inl s))))), i)) =
        inr (strip (topStrip x (stripOf (inl s) i)))
      rw [hseam (inl (inl s))]
      exact congrArg inr (turnSide_upper x hx (inl s) i)
    · show inr (turnSide x (φ (inl (f.seamOf (inr (inl (inr u))))), i)) =
        inr (pic (twoSeamPiece middle (inr (inr (seamOf (inl (inl u)), i)))))
      rw [hseam (inl (inr u)), hpic]
      rfl
    · show inr (turnSide x (φ (inl (f.seamOf (inr (inr (inl t))))), i)) =
        inr (strip (topStrip x (stripOf (inr t) i)))
      rw [hseam (inr (inl t))]
      exact congrArg inr (turnSide_upper x hx (inr t) i)
    · show inr (turnSide x (φ (inl (f.seamOf (inr (inr (inr u))))), i)) =
        inr (pic (twoSeamPiece middle (inr (inr (seamOf (inl (inr u)), i)))))
      rw [hseam (inr (inr u)), hpic]
      rfl
  · intro z
    show φ (φ' z) = z
    by_cases hz : z = inr (snk x)
    · rw [show φ' z = inl (inr true) from if_pos hz]
      exact hz.symm
    · rw [show φ' z = inl (inl z) from if_neg hz]
      exact if_neg hz
  · rintro (c | (y | w))
    · rfl
    · exact congrArg (fun y => inr (inl y)) (merge_val x y)
    · rfl
  · rintro ((m | j) | (m | z))
    · show Quot.mk _ (inl (inl m)) = Quot.mk _ (φ' (lowerSeam x m))
      by_cases hm : m = inr (snk x)
      · subst hm
        simp only [φ', lowerSeam, if_true, reduceCtorEq, if_false]
        exact hlower
      · simp only [φ', lowerSeam, if_neg hm]
    · show Quot.mk _ (inl (inr j)) = Quot.mk _ (φ' (inr (snk x)))
      simp only [φ', if_true]
      cases j
      exacts [hupper, rfl]
    · refine (joined (Sum.map inl inl m)).symm.trans ?_ |> (Eq.trans ?_)
      · rcases m with s | t <;> rfl
      · rcases m with s | t
        · show Quot.mk _ (inl (if s = x.1 then inr false else inl (inl s))) =
            Quot.mk _ (φ' (upperSeam x (inl s)))
          by_cases hs : s = x.1
          · rw [if_pos hs, hs]
            simp only [φ', upperSeam, if_true]
            exact hupper
          · rw [if_neg hs]
            simp only [φ', upperSeam, inl.injEq, if_neg hs, reduceCtorEq, if_false]
        · show Quot.mk _ (inl (if t = snk x then inr true else inl (inr t))) =
            Quot.mk _ (φ' (upperSeam x (inr t)))
          by_cases ht : t = snk x
          · rw [if_pos ht, ht]
            simp only [φ', upperSeam, reduceCtorEq, if_false, if_true]
          · rw [if_neg ht]
            simp only [φ', upperSeam, reduceCtorEq, if_false, inr.injEq, if_neg ht]
    · show Quot.mk _ (inr (inr z)) = Quot.mk _ (φ' (halfMark x z))
      refine (jsrc z).symm.trans ?_
      cases z <;> simp only [φ', halfMark, Bool.false_eq_true, reduceCtorEq, if_false, if_true] <;>
        rfl
  · have none_ : ∀ u, Quot.mk (f.RegionJoined g) (inl (inr (inl (stripOf (halfMark x u) (!x.2))))) =
        Quot.mk _ (inr (inr none)) := fun u => by
      refine Eq.trans (congrArg (fun w => Quot.mk _ (inl (inr w))) ?_)
        ((rsrc u (!x.2)).trans (congrArg (fun w => Quot.mk _ (inr (inr w))) ?_))
      · cases u <;> simp [cutSide, halfMark]
      · simp [twoSeamPiece, hmid] <;> rfl
    have merged : ∀ w, Quot.mk (f.RegionJoined g) (inl (inr w)) =
        Quot.mk _ (inl (inr (Sum.map Subtype.val id (strip w)))) := fun w => by
      rcases w with y | _
      · show _ = Quot.mk _ (inl (inr (inl (merge x y).1)))
        by_cases hy : y = sinkSide x
        · rw [merge, dif_pos hy, hy]
          exact (none_ true).trans (none_ false).symm
        · rw [merge, dif_neg hy]
          rfl
      · rfl
    rintro ((c | w) | ((c | y) | w))
    · rfl
    · exact merged w
    · exact (Quot.sound (.inl ⟨inl c, rfl, rfl⟩)).symm
    · refine (regions (inl (inl y.1)) y.2).symm.trans ?_
      exact (congrArg (fun w => Quot.mk _ (inl (inr w))) (cutSide_top x hx (inl y.1) y.2)).trans
        (merged _)
    · have corner : ∀ (u : Bool) i, Quot.mk (f.RegionJoined g)
          (inr (inr (twoSeamPiece middle (inr (inr (u, i)))))) =
            Quot.mk _ (inl (inr (Sum.map Subtype.val id (turnSide x (halfMark x u, i))))) :=
        fun u i => (rsrc u i).symm.trans ((merged _).trans (congrArg
          (fun w => Quot.mk _ (inl (inr (Sum.map Subtype.val id w)))) ((hside _ i).trans (by
            cases u <;> simp [lowerSeam, halfMark]))))
      rcases w with _ | (_ | _)
      · have h := corner false (!x.2)
        rw [← hpic, show twoSeamPiece middle (inr (inr (false, !x.2))) = none by
          simp [twoSeamPiece, hmid]] at h
        exact h
      · have h := corner false x.2
        rw [← hpic, show twoSeamPiece middle (inr (inr (false, x.2))) = some false by
          simp [twoSeamPiece, hmid]] at h
        exact h
      · have h := corner true x.2
        rw [← hpic, show twoSeamPiece middle (inr (inr (true, x.2))) = some true by
          simp [twoSeamPiece, hmid]] at h
        exact h
  · intro m
    rfl
  · intro z i
    exact congrArg inr (hside z i)
  · rintro (m | z) i
    · show Sum.map id (fun y => strip (topStrip x y)) (productRegionOf S (inr (inr (m, i)))) = _
      rw [hstrip]
      exact congrArg inr (turnSide_upper x hx m i).symm
    · exact congrArg inr (hpic z i)
  · intro r
    show turnEuler x r =
      (∑ a : S.Circle ⊕ ((S.Source × Bool) ⊕ Unit), if ψ (inl a) = r then cutEuler a else 0) +
        (∑ a : (S.Circle ⊕ S.Source × Bool) ⊕ Option Bool,
          if ψ (inr a) = r then g.euler a else 0) -
      ∑ y : (S.Source ⊕ Bool) × Bool,
        if inr (strip (cutSide x (cutSeamOf x (inr (inl y.1)), y.2))) = r then 1 else 0
    let at_ : Merged x ⊕ Unit → ℤ := fun w => if inr w = r then 1 else 0
    have h₁ : ∀ y : S.Source × Bool,
        strip (cutSide x (cutSeamOf x (inr (inl (inl y.1))), y.2)) = strip (topStrip x y) :=
      fun y => congrArg strip (cutSide_top x hx (inl y.1) y.2)
    have h₂ : ∀ (u i : Bool),
        strip (cutSide x (cutSeamOf x (inr (inl (inr u))), i)) = turnSide x (halfMark x u, i) :=
      fun u i => (hside _ i).trans (by cases u <;> simp [cutSeamOf, lowerSeam, halfMark])
    have corner : ∀ j, at_ (turnSide x (halfMark x j, true)) +
        at_ (turnSide x (halfMark x j, false)) =
        at_ (if j then inr () else inl (merge x x)) + at_ (inl (merge x (sourceSide x))) := fun j => by
      have two : ∀ (b : Bool) (G : Bool → ℤ), G true + G false = G b + G (!b) := fun b G => by
        cases b <;> simp [add_comm]
      refine (two x.2 fun i => at_ (turnSide x (halfMark x j, i))).trans ?_
      cases j
      · simp [halfMark, turnSide, stripOf]
      · simp [halfMark, turnSide, stripOf, ← merge_sinkSide]
    have e₁ : (∑ a : S.Circle ⊕ ((S.Source × Bool) ⊕ Unit),
        if ψ (inl a) = r then cutEuler a else 0) =
          (∑ y, at_ (inl (merge x y))) + at_ (inr ()) := by
      simp only [Fintype.sum_sum_type, Fintype.sum_unique]
      refine Eq.trans ?_ (zero_add _)
      exact congrArg₂ (· + ·) (Finset.sum_eq_zero fun _ _ => ite_self 0) rfl
    have e₂ : (∑ a : (S.Circle ⊕ S.Source × Bool) ⊕ Option Bool,
        if ψ (inr a) = r then g.euler a else 0) =
        (∑ y, at_ (strip (topStrip x y))) + (at_ (inl (merge x (sourceSide x))) +
          (at_ (inr ()) + at_ (inl (merge x x)))) := by
      simp only [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_bool]
      refine congrArg₂ (· + ·) (Eq.trans ?_ (zero_add _)) rfl
      exact congrArg₂ (· + ·) (Finset.sum_eq_zero fun _ _ => ite_self 0) rfl
    have e₃ : (∑ y : (S.Source ⊕ Bool) × Bool,
        if inr (strip (cutSide x (cutSeamOf x (inr (inl y.1)), y.2))) = r then (1 : ℤ) else 0) =
        (∑ y, at_ (strip (topStrip x y))) + ((at_ (inr ()) + at_ (inl (merge x (sourceSide x)))) +
          (at_ (inl (merge x x)) + at_ (inl (merge x (sourceSide x))))) := by
      rw [← (Equiv.sumProdDistrib S.Source Bool Bool).symm.sum_comp, Fintype.sum_sum_type,
        Fintype.sum_prod_type (f := fun q : Bool × Bool => _), Fintype.sum_bool, Fintype.sum_bool,
        Fintype.sum_bool]
      simp only [Equiv.sumProdDistrib_symm_apply_left, Equiv.sumProdDistrib_symm_apply_right, h₁,
        h₂]
      exact congrArg _ (congrArg₂ (· + ·) (corner true) (corner false))
    rw [e₁, e₂, e₃]
    change S.Circle ⊕ (Merged x ⊕ Unit) at r
    have fibre : ∀ y : Merged x, (∑ y', if merge x y' = y then (1 : ℤ) else 0) =
        1 + if merge x (sourceSide x) = y ∧ sinkSide x ≠ sourceSide x then 1 else 0 := fun y => by
      have split : ∀ y', (if merge x y' = y then (1 : ℤ) else 0) =
          (if y' = y.1 then 1 else 0) + if y' = sinkSide x ∧ merge x (sourceSide x) = y ∧
            sinkSide x ≠ sourceSide x then 1 else 0 := fun y' => by
        by_cases hy : y' = sinkSide x
        · subst hy
          rw [merge_sinkSide]
          by_cases he : sinkSide x = sourceSide x
          · have : merge x (sourceSide x) = y ↔ sinkSide x = y.1 := by
              constructor
              · intro h
                rw [← h, merge]
                split_ifs <;> exact he
              · intro h
                rw [← merge_sinkSide, h, merge_val]
            simp [this, he]
          · have hne : sinkSide x ≠ y.1 := fun h => (y.2.resolve_right he) h.symm
            simp [he, hne]
        · have : merge x y' = y ↔ y' = y.1 := by
            rw [merge, dif_neg hy]
            exact Subtype.ext_iff
          simp [this, hy]
      simp [split, Finset.sum_add_distrib, ite_and]
    rcases r with c | (y | u)
    · simp [at_, turnEuler]
    · have : (∑ y', at_ (inl (merge x y'))) =
          1 + if merge x (sourceSide x) = y ∧ sinkSide x ≠ sourceSide x then 1 else 0 := by
        rw [← fibre]
        refine Finset.sum_congr rfl fun y' _ => ?_
        simp only [at_]
        split_ifs <;> simp_all
      have hy : y.1 = sourceSide x ↔ merge x (sourceSide x) = y := by
        refine ⟨fun h => h ▸ merge_val x y, fun h => ?_⟩
        rw [← h, merge]
        split_ifs <;> rfl
      rw [this]
      generalize (∑ y', at_ (strip (topStrip x y'))) = N
      simp only [turnEuler, hy, at_, inr.injEq, inl.injEq, reduceCtorEq, if_false]
      generalize (if merge x x = y then (1 : ℤ) else 0) = M
      by_cases hP : merge x (sourceSide x) = y <;> by_cases hQ : sinkSide x = sourceSide x <;>
        simp only [hP, hQ, and_true, and_false, ne_eq, not_true, not_false_eq_true, if_true,
          if_false] <;> ring
    · simp [at_, turnEuler]
  · intro r
    show 0 = (∑ a : S.Circle ⊕ ((S.Source × Bool) ⊕ Unit), if ψ (inl a) = r then 0 else 0) +
      ∑ a : (S.Circle ⊕ S.Source × Bool) ⊕ Option Bool, if ψ (inr a) = r then g.dots a else 0
    have : ∀ a, g.dots a = 0 := by rintro ((c | y) | w) <;> rfl
    rw [Finset.sum_eq_zero fun a _ => ite_self 0, Finset.sum_eq_zero fun a _ => ?_, add_zero]
    split_ifs
    exacts [this a, rfl]

section Identity

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- **The identity is a unit times the turn** at an interval that sees both its ends from sides of
one kind. -/
theorem id_eq_smul_turn :
    𝟙 (DisCob.of S : DisCob R ω) =
      ((if x.2 then ω⁻¹ else ω : Rˣ) : R) • DisCob.ofSurface (turn x hx) := by
  have hrel := SplitSlide.ofSurface_insertPicture_eq (R := R) (ω := ω) (P := facingSeams)
    (Q := turnedSeams) (a := ((ω⁻¹ : Rˣ) : R)) (by simp [localRelations]) S
  rcases hb : x.2
  · have h₁ := cut_comp_product x hx turnedSeam false (by decide) ⟨true, rfl, rfl⟩
      turned_ends (fun _ => rfl) hb.symm fun u => by
        rw [hb]; cases u <;> rfl
    have h₂ := cut_comp_turn x hx uprightSeam true (by decide) ⟨true, rfl, rfl⟩
      upright_ends (fun _ => rfl) (by rw [hb]; rfl) fun u => by
        rw [hb]; cases u <;> rfl
    simp only [Bool.false_eq_true, if_false]
    rw [← DisCob.ofSurface_product, ← SplitSlide.ofSurface_comp h₁,
      ← SplitSlide.ofSurface_comp h₂]
    erw [hrel]
    rw [Linear.comp_smul, smul_smul, Units.mul_inv, one_smul]
    rfl
  · have h₁ := cut_comp_product x hx uprightSeam true (by decide) ⟨true, rfl, rfl⟩
      upright_ends (fun _ => rfl) hb.symm fun u => by
        rw [hb]; cases u <;> rfl
    have h₂ := cut_comp_turn x hx turnedSeam false (by decide) ⟨true, rfl, rfl⟩
      turned_ends (fun _ => rfl) (by rw [hb]; rfl) fun u => by
        rw [hb]; cases u <;> rfl
    simp only [if_true]
    rw [← DisCob.ofSurface_product, ← SplitSlide.ofSurface_comp h₁,
      ← SplitSlide.ofSurface_comp h₂]
    erw [hrel]
    rw [Linear.comp_smul]
    rfl

end Identity

end ClarkMorrisonWalker.SeamTurn

end
