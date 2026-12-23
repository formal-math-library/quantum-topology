/-
Gluing disoriented surfaces along a middle smoothing.
-/
import Canon.ClarkMorrisonWalker.Surface
import Canon.Lemmas.ClarkMorrisonWalker.SwapOrbits
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

/-!
# Composition of disoriented surfaces

A surface from `S` to `T` and one from `T` to `U` are glued along `T`: seams are joined at the
marks of `T`, and regions along the circles and the intervals of `T`.  The Euler characteristic of
a glued region is the sum over its pieces less one for each interval along which they are glued,
and its dots are those of its pieces.

## Main definitions

* `ClarkMorrisonWalker.DisorientedSurface.comp`: the glued surface, again a disoriented surface.
-/

namespace ClarkMorrisonWalker

open Sum

variable {S T U V : DisorientedSmoothing}

open scoped Classical in
/-- The sum of the values of `e` at the points that `φ` sends to `c`. -/
noncomputable def fiberSum {α β M : Type*} [AddCommMonoid M] (e : α → M) (φ : α → β) (c : β) : M :=
  ∑ᶠ a, if φ a = c then e a else 0

namespace DisorientedSurface

variable (f : DisorientedSurface S T) (g : DisorientedSurface T U)

/-- A seam of the lower surface and one of the upper surface end at one middle mark. -/
def SeamJoined (a b : f.Seam ⊕ g.Seam) : Prop :=
  ∃ m : T.Mark, a = inl (f.seamOf (inr m)) ∧ b = inr (g.seamOf (inl m))

/-- A region of the lower surface and one of the upper surface contain one middle circle, or the
two sides of seams at one side of a middle mark. -/
def RegionJoined (a b : f.Region ⊕ g.Region) : Prop :=
  (∃ c : T.Circle, a = inl (f.regionOf (inr (inl c))) ∧ b = inr (g.regionOf (inl c))) ∨
    ∃ (m : T.Mark) (i : Bool), a = inl (f.regionOf (sidePiece f.seamOf (inr m) i)) ∧
      b = inr (g.regionOf (sidePiece g.seamOf (inl m) i))

/-- The glued region on the given side of a glued seam. -/
def sideRegion (i : Bool) : Quot (f.SeamJoined g) → Quot (f.RegionJoined g) :=
  Quot.lift
    (Sum.elim (fun z => Quot.mk _ (inl (f.regionOf (inr (inr (z, i))))))
      fun z => Quot.mk _ (inr (g.regionOf (inr (inr (z, i))))))
    (by rintro _ _ ⟨m, rfl, rfl⟩; exact Quot.sound (.inr ⟨m, i, rfl, rfl⟩))

/-- The glued region along a middle interval, named by its source side. -/
def middleRegion (x : T.Source × Bool) : Quot (f.RegionJoined g) :=
  Quot.mk _ (inl (f.regionOf (sidePiece f.seamOf (inr (inl x.1)) x.2)))

/-- The seam of the glued surface at an outer mark. -/
def glueSeamOf : EndMark S U → Quot (f.SeamJoined g) :=
  Sum.elim (fun m => Quot.mk _ (inl (f.seamOf (inl m)))) fun m => Quot.mk _ (inr (g.seamOf (inr m)))

/-- The region of the glued surface at a piece of its boundary. -/
def glueRegionOf : BoundaryPiece S U (Quot (f.SeamJoined g)) → Quot (f.RegionJoined g)
  | inl c => Quot.mk _ (inl (f.regionOf (inl c)))
  | inr (inl c) => Quot.mk _ (inr (g.regionOf (inr (inl c))))
  | inr (inr (z, i)) => f.sideRegion g i z

/-- The two ends of an interval of an outer end lie on one glued region. -/
theorem glueRegionOf_step (p q : BoundaryPiece S U (Quot (f.SeamJoined g)))
    (h : IntervalStep (f.glueSeamOf g) p q) : f.glueRegionOf g p = f.glueRegionOf g q := by
  rcases h with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
  · exact congrArg (fun r => Quot.mk _ (inl r)) (f.regionOf_step _ _ (.inl ⟨x, rfl, rfl⟩))
  · exact congrArg (fun r => Quot.mk _ (inr r)) (g.regionOf_step _ _ (.inr ⟨x, rfl, rfl⟩))

/-- The Euler characteristic of a glued region: that of its pieces less one for each middle
interval in it. -/
noncomputable def glueEuler (C : Quot (f.RegionJoined g)) : ℤ :=
  fiberSum (Sum.elim f.euler g.euler) (Quot.mk _) C -
    fiberSum (fun _ => (1 : ℤ)) (f.middleRegion g) C

section gluing

/-- The other end of the interval at a side of a mark of a smoothing. -/
def markMate (A : DisorientedSmoothing) : A.Mark × Bool → A.Mark × Bool
  | (inl s, i) => (inr (A.interval (s, i)).1, (A.interval (s, i)).2)
  | (inr t, i) => (inl (A.interval.symm (t, i)).1, (A.interval.symm (t, i)).2)

theorem markMate_markMate (A : DisorientedSmoothing) (x : A.Mark × Bool) :
    markMate A (markMate A x) = x := by
  rcases x with ⟨s | t, i⟩ <;> simp [markMate]

/-- The other end of the interval at a side of a mark at either end. -/
def endMate (x : EndMark S T × Bool) : EndMark S T × Bool :=
  Sum.elim (fun m => (inl (markMate S (m, x.2)).1, (markMate S (m, x.2)).2))
    (fun m => (inr (markMate T (m, x.2)).1, (markMate T (m, x.2)).2)) x.1

theorem endMate_endMate (x : EndMark S T × Bool) : endMate (endMate x) = x := by
  rcases x with ⟨(m | m), i⟩ <;>
    simp [endMate, show ∀ (A : DisorientedSmoothing) (y : A.Mark × Bool),
      markMate A ((markMate A y).1, (markMate A y).2) = y from fun A y => markMate_markMate A y]

theorem isEntry_endMate (x : EndMark S T × Bool) :
    (endMate x).1.isEntry = !x.1.isEntry := by
  rcases x with ⟨(s | t) | (s | t), i⟩ <;> simp [endMate, markMate, EndMark.isEntry]

/-- An interval leads from a side of a mark to that of the other end, or back. -/
theorem intervalStep_endMate {Z : Type} (seamOf : EndMark S T → Z) (x : EndMark S T × Bool) :
    IntervalStep seamOf (sidePiece seamOf x.1 x.2)
        (sidePiece seamOf (endMate x).1 (endMate x).2) ∨
      IntervalStep seamOf (sidePiece seamOf (endMate x).1 (endMate x).2)
        (sidePiece seamOf x.1 x.2) := by
  rcases x with ⟨(s | t) | (s | t), i⟩
  · exact .inl (.inl ⟨(s, i), rfl, rfl⟩)
  · exact .inr (.inl ⟨S.interval.symm (t, i), rfl, by simp⟩)
  · exact .inl (.inr ⟨(s, i), rfl, rfl⟩)
  · exact .inr (.inr ⟨T.interval.symm (t, i), rfl, by simp⟩)

/-- A seam has one mark at which it enters and one at which it leaves. -/
theorem eq_of_seamOf_eq (Y : DisorientedSurface S T) {m m' : EndMark S T}
    (h : Y.seamOf m = Y.seamOf m') (he : m.isEntry = m'.isEntry) : m = m' := by
  rcases Y.seam_ends (Y.seamOf m) with hz | ⟨a, b, ha, hb, hz⟩
  · exact absurd rfl (hz m)
  · rcases (hz m).1 rfl with rfl | rfl <;> rcases (hz m').1 h.symm with rfl | rfl <;> simp_all

/-- A seam with a mark has one of each kind. -/
theorem exists_mark (Y : DisorientedSurface S T) {m : EndMark S T} (e : Bool) :
    ∃ m', Y.seamOf m' = Y.seamOf m ∧ m'.isEntry = e := by
  rcases Y.seam_ends (Y.seamOf m) with hz | ⟨a, b, ha, hb, hz⟩
  · exact absurd rfl (hz m)
  · cases e
    exacts [⟨b, (hz b).2 (.inr rfl), hb⟩, ⟨a, (hz a).2 (.inl rfl), ha⟩]

open scoped Classical in
/-- The side of a seam that comes after, or before, a side of a seam around a boundary curve. -/
noncomputable def turn (Y : DisorientedSurface S T) (e : Bool) :
    BoundaryPiece S T Y.Seam → BoundaryPiece S T Y.Seam
  | inr (inr (z, i)) => if h : ∃ m, Y.seamOf m = z ∧ m.isEntry = e then
      sidePiece Y.seamOf (endMate (h.choose, i)).1 (endMate (h.choose, i)).2
    else inr (inr (z, i))
  | p => p

theorem turn_sidePiece (Y : DisorientedSurface S T) (e : Bool) {m : EndMark S T}
    (hm : m.isEntry = e) (i : Bool) :
    Y.turn e (sidePiece Y.seamOf m i) =
      sidePiece Y.seamOf (endMate (m, i)).1 (endMate (m, i)).2 := by
  have h : ∃ m', Y.seamOf m' = Y.seamOf m ∧ m'.isEntry = e := ⟨m, rfl, hm⟩
  simp only [turn, sidePiece, dif_pos h]
  rw [Y.eq_of_seamOf_eq h.choose_spec.1 (h.choose_spec.2.trans hm.symm)]

theorem turn_turn (Y : DisorientedSurface S T) (e : Bool) (p : BoundaryPiece S T Y.Seam) :
    Y.turn (!e) (Y.turn e p) = p := by
  rcases p with c | c | ⟨z, i⟩
  · rfl
  · rfl
  · by_cases h : ∃ m, Y.seamOf m = z ∧ m.isEntry = e
    · obtain ⟨m, rfl, hm⟩ := h
      show Y.turn (!e) (Y.turn e (sidePiece Y.seamOf m i)) = _
      rw [Y.turn_sidePiece e hm, Y.turn_sidePiece (!e) (by rw [isEntry_endMate, hm]),
        endMate_endMate]
      rfl
    · have h' : ¬∃ m, Y.seamOf m = z ∧ m.isEntry = !e := fun ⟨m, hz, _⟩ =>
        h (by obtain ⟨m', h1, h2⟩ := Y.exists_mark (m := m) e; exact ⟨m', h1.trans hz, h2⟩)
      simp [turn, dif_neg h, dif_neg h']

/-- Around the boundary curves: from a side of a seam to the next, the circles fixed. -/
noncomputable def curvePerm (Y : DisorientedSurface S T) :
    Equiv.Perm (BoundaryPiece S T Y.Seam) where
  toFun := Y.turn false
  invFun := Y.turn true
  left_inv := Y.turn_turn false
  right_inv := Y.turn_turn true

/-- A step around a boundary curve stays in one region. -/
theorem regionOf_curvePerm (Y : DisorientedSurface S T) (p : BoundaryPiece S T Y.Seam) :
    Y.regionOf (Y.curvePerm p) = Y.regionOf p := by
  rcases p with c | c | ⟨z, i⟩
  · rfl
  · rfl
  · by_cases h : ∃ m, Y.seamOf m = z ∧ m.isEntry = false
    · obtain ⟨m, rfl, hm⟩ := h
      show Y.regionOf (Y.turn false (sidePiece Y.seamOf m i)) = _
      rw [Y.turn_sidePiece _ hm]
      rcases intervalStep_endMate Y.seamOf (m, i) with h | h
      exacts [(Y.regionOf_step _ _ h).symm, Y.regionOf_step _ _ h]
    · exact congrArg Y.regionOf (by simp [curvePerm, turn, dif_neg h])

/-- The boundary curves of a region are the orbits of the steps around them. -/
theorem natCard_boundaryCurve_eq (Y : DisorientedSurface S T) (r : Y.Region) :
    Nat.card (Y.BoundaryCurve r) =
      Nat.card (Quot fun p q : {p // Y.regionOf p = r} => Y.curvePerm p.1 = q.1) := by
  refine natCard_quot_congr ?_ ?_
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ h
    have key : ∀ (x : EndMark S T × Bool), x.1.isEntry = false →
        Y.curvePerm (sidePiece Y.seamOf x.1 x.2) =
          sidePiece Y.seamOf (endMate x).1 (endMate x).2 := fun x hx => Y.turn_sidePiece _ hx x.2
    rcases h with ⟨x, h1, h2⟩ | ⟨x, h1, h2⟩ <;> simp only at h1 h2 <;> subst h1 h2
    · exact Quot.sound (key (inl (inl x.1), x.2) rfl)
    · refine (Quot.sound ?_).symm
      refine (key (inr (inr (T.interval x).1), (T.interval x).2) rfl).trans ?_
      simp [endMate, markMate]
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ (h : Y.curvePerm p = q)
    subst h
    rcases p with c | c | ⟨z, i⟩
    · rfl
    · rfl
    · by_cases h : ∃ m, Y.seamOf m = z ∧ m.isEntry = false
      · obtain ⟨m, rfl, hm⟩ := h
        have e : Y.curvePerm (inr (inr (Y.seamOf m, i))) =
            sidePiece Y.seamOf (endMate (m, i)).1 (endMate (m, i)).2 := Y.turn_sidePiece _ hm i
        rcases intervalStep_endMate Y.seamOf (m, i) with h | h
        · exact Quot.sound (show IntervalStep Y.seamOf _ (Y.curvePerm _) by rw [e]; exact h)
        · exact (Quot.sound (r := fun p q : {p // Y.regionOf p = _} =>
            IntervalStep Y.seamOf p.1 q.1) (a := ⟨_, hq⟩) (b := ⟨_, hp⟩)
            (show IntervalStep Y.seamOf (Y.curvePerm _) _ by rw [e]; exact h)).symm
      · exact congrArg (Quot.mk _) (Subtype.ext (by simp [curvePerm, turn, dif_neg h]))

/-- The ends of the seams of both surfaces. -/
abbrev PairEnd (S T U : DisorientedSmoothing) : Type := EndMark S T ⊕ EndMark T U

/-- An outer mark as an end of a seam of one of the two surfaces. -/
def outerEnd : EndMark S U → PairEnd S T U :=
  Sum.elim (fun m => inl (inl m)) fun m => inr (inr m)

theorem glueSeamOf_eq (m : EndMark S U) :
    f.glueSeamOf g m = Quot.mk _ (Sum.map f.seamOf g.seamOf (outerEnd m)) := by
  rcases m with m | m <;> rfl

/-- A glued seam has no ends, or one entry and one exit. -/
theorem glue_seam_ends (z : Quot (f.SeamJoined g)) :
    (∀ m, f.glueSeamOf g m ≠ z) ∨ ∃ a b : EndMark S U,
      a.isEntry = true ∧ b.isEntry = false ∧ ∀ m, f.glueSeamOf g m = z ↔ m = a ∨ m = b := by
  let sm : PairEnd S T U → f.Seam ⊕ g.Seam := Sum.map f.seamOf g.seamOf
  let en : PairEnd S T U → Bool := Sum.elim EndMark.isEntry EndMark.isEntry
  let Twin : PairEnd S T U → PairEnd S T U → Prop := fun x y => ∃ m : T.Mark,
    (x = inl (inr m) ∧ y = inr (inl m)) ∨ (x = inr (inl m) ∧ y = inl (inr m))
  have twin_symm : ∀ x y, Twin x y → Twin y x := fun x y ⟨m, h⟩ =>
    ⟨m, h.elim (fun h => .inr ⟨h.2, h.1⟩) fun h => .inl ⟨h.2, h.1⟩⟩
  have twin_unique : ∀ x y y', Twin x y → Twin x y' → y = y' := by
    rintro x y y' ⟨m, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ ⟨m', ⟨h, rfl⟩ | ⟨h, rfl⟩⟩ <;> simp_all
  have twin_entry : ∀ x y, Twin x y → en y = !en x := by
    rintro x y ⟨m | m, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> rfl
  have outer : ∀ m y, ¬Twin (outerEnd m) y := by
    rintro (m | m) y ⟨m', ⟨h, -⟩ | ⟨h, -⟩⟩ <;> simp [outerEnd] at h
  have split : ∀ x : PairEnd S T U, (∃ m, x = outerEnd m) ∨ ∃ y, Twin x y := by
    rintro ((m | m) | (m | m))
    exacts [.inl ⟨inl m, rfl⟩, .inr ⟨_, m, .inl ⟨rfl, rfl⟩⟩, .inr ⟨_, m, .inr ⟨rfl, rfl⟩⟩,
      .inl ⟨inr m, rfl⟩]
  have unique : ∀ x y, sm x = sm y → en x = en y → x = y := by
    rintro (x | x) (y | y) h he <;> simp [sm] at h
    exacts [congrArg inl (f.eq_of_seamOf_eq h he), congrArg inr (g.eq_of_seamOf_eq h he)]
  have both : ∀ x e, ∃ y, sm y = sm x ∧ en y = e := by
    rintro (x | x) e
    · obtain ⟨y, hy, hy'⟩ := f.exists_mark (m := x) e
      exact ⟨inl y, congrArg inl hy, hy'⟩
    · obtain ⟨y, hy, hy'⟩ := g.exists_mark (m := x) e
      exact ⟨inr y, congrArg inr hy, hy'⟩
  -- the seam after a seam, across a middle mark
  let N : f.Seam ⊕ g.Seam → f.Seam ⊕ g.Seam → Prop := fun a b =>
    ∃ x y, Twin x y ∧ en x = false ∧ sm x = a ∧ sm y = b
  have hs : ∀ a b c, N a b → N a c → b = c := by
    rintro a b c ⟨x, y, h, hx, rfl, rfl⟩ ⟨x', y', h', hx', e, rfl⟩
    obtain rfl := unique x' x e (hx'.trans hx.symm)
    exact congrArg sm (twin_unique _ _ _ h h')
  have hp : ∀ a b c, N a c → N b c → a = b := by
    rintro a b c ⟨x, y, h, hx, rfl, rfl⟩ ⟨x', y', h', hx', rfl, e⟩
    obtain rfl := unique y' y e (by rw [twin_entry _ _ h, twin_entry _ _ h', hx, hx'])
    exact congrArg sm (twin_unique _ _ _ (twin_symm _ _ h) (twin_symm _ _ h'))
  have toJ : ∀ a b, Quot.mk N a = Quot.mk N b →
      Quot.mk (f.SeamJoined g) a = Quot.mk _ b := fun a b h =>
    congrArg (Quot.lift (Quot.mk (f.SeamJoined g)) (by
      rintro _ _ ⟨_, _, ⟨m, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, -, rfl, rfl⟩
      exacts [Quot.sound ⟨m, rfl, rfl⟩, (Quot.sound ⟨m, rfl, rfl⟩).symm])) h
  have toN : ∀ a b, Quot.mk (f.SeamJoined g) a = Quot.mk _ b →
      Quot.mk N a = Quot.mk N b := fun a b h =>
    congrArg (Quot.lift (Quot.mk N) (by
      rintro _ _ ⟨m, rfl, rfl⟩
      rcases m with s | t
      exacts [(Quot.sound ⟨inr (inl (inl s)), inl (inr (inl s)), ⟨inl s, .inr ⟨rfl, rfl⟩⟩,
          rfl, rfl, rfl⟩).symm,
        Quot.sound ⟨inl (inr (inr t)), inr (inl (inr t)), ⟨inr t, .inl ⟨rfl, rfl⟩⟩,
          rfl, rfl, rfl⟩])) h
  -- an outer entry has no seam before it, and an outer exit none after it
  have no_pred : ∀ m, en (outerEnd m) = true → ∀ a, ¬N a (sm (outerEnd m)) := by
    rintro m hm a ⟨x, y, h, hx, -, hy⟩
    obtain rfl := unique y _ hy (by rw [twin_entry _ _ h, hx, hm]; rfl)
    exact outer _ _ (twin_symm _ _ h)
  have no_succ : ∀ m, en (outerEnd m) = false → ∀ a, ¬N (sm (outerEnd m)) a := by
    rintro m hm a ⟨x, y, h, hx, hx', -⟩
    obtain rfl := unique x _ hx' (hx.trans hm.symm)
    exact outer _ _ h
  have en_outer : ∀ m : EndMark S U, en (outerEnd m) = m.isEntry := by
    rintro ((m | m) | (m | m)) <;> rfl
  have outer_inj : ∀ m m' : EndMark S U,
      (outerEnd m : PairEnd S T U) = outerEnd m' → m = m' := by
    rintro (m | m) (m' | m') h <;> simp [outerEnd] at h <;> simp [h]
  by_cases hm : ∀ m, f.glueSeamOf g m ≠ z
  · exact .inl hm
  obtain ⟨m, rfl⟩ : ∃ m, f.glueSeamOf g m = z := by
    simpa only [not_forall, ne_eq, not_not] using hm
  rw [glueSeamOf_eq]
  -- some outer entry lies on the glued seam
  obtain ⟨a, ha, hza⟩ : ∃ a : EndMark S U, a.isEntry = true ∧
      Quot.mk N (sm (outerEnd a)) = Quot.mk N (sm (outerEnd m)) := by
    cases hm : m.isEntry
    · obtain ⟨-, w, hw, hw', -⟩ := exists_chain_end (fun a b => N b a)
        (fun a b c h h' => hp b c a h h') (fun a b c h h' => hs c a b h h')
        (no_succ m ((en_outer m).trans hm))
      have hw'' : Quot.mk N w = Quot.mk N (sm (outerEnd m)) :=
        congrArg (Quot.lift (Quot.mk N) fun a b (h : N b a) => (Quot.sound h).symm) hw
      obtain ⟨x, hx, hxe⟩ : ∃ x, sm x = w ∧ en x = true := by
        by_cases he : w = sm (outerEnd m)
        · obtain ⟨x, hx, hx'⟩ := both (outerEnd m) true
          exact ⟨x, hx.trans he.symm, hx'⟩
        · obtain ⟨b, hb⟩ : ∃ b, N w b := by
            by_contra hno
            exact he ((exists_chain_end (fun a b => N b a) (fun a b c h h' => hp b c a h h')
              (fun a b c h h' => hs c a b h h') (no_succ m ((en_outer m).trans hm))).1 w hw
              fun b hb => hno ⟨b, hb⟩)
          obtain ⟨x', y', -, -, hx', -⟩ := hb
          obtain ⟨x, hx, hxe⟩ := both x' true
          exact ⟨x, hx.trans hx', hxe⟩
      obtain ⟨a, rfl⟩ | ⟨y, hy⟩ := split x
      · exact ⟨a, (en_outer a).symm.trans hxe, by rw [hx]; exact hw''⟩
      · exact absurd ⟨y, x, twin_symm _ _ hy, by rw [twin_entry _ _ hy, hxe]; rfl, rfl, hx⟩
          (hw' (sm y))
    · exact ⟨m, hm, rfl⟩
  obtain ⟨first, w, hw, hw', last⟩ :=
    exists_chain_end N hs hp (no_pred a ((en_outer a).trans ha))
  obtain ⟨x, hx, hxe⟩ : ∃ x, sm x = w ∧ en x = false := by
    by_cases he : w = sm (outerEnd a)
    · obtain ⟨x, hx, hx'⟩ := both (outerEnd a) false
      exact ⟨x, hx.trans he.symm, hx'⟩
    · obtain ⟨b, hb⟩ : ∃ b, N b w := by
        by_contra hno
        exact he (first w hw fun b hb => hno ⟨b, hb⟩)
      obtain ⟨x', y', -, -, -, hy'⟩ := hb
      obtain ⟨x, hx, hxe⟩ := both y' false
      exact ⟨x, hx.trans hy', hxe⟩
  obtain ⟨b, rfl⟩ | ⟨y, hy⟩ := split x
  swap
  · exact absurd ⟨x, y, hy, hxe, hx, rfl⟩ (hw' (sm y))
  refine .inr ⟨a, b, ha, (en_outer b).symm.trans hxe, fun m' => ?_⟩
  rw [glueSeamOf_eq]
  constructor
  · intro h
    have h' : Quot.mk N (sm (outerEnd m')) = Quot.mk N (sm (outerEnd a)) :=
      (toN _ _ h).trans hza.symm
    cases he : m'.isEntry
    · refine .inr (outer_inj _ _ (unique _ _ ?_ (((en_outer m').trans he).trans hxe.symm)))
      exact (last _ h' (no_succ m' ((en_outer m').trans he))).trans hx.symm
    · refine .inl (outer_inj _ _ (unique _ _ ?_ ?_))
      · exact first _ h' (no_pred m' ((en_outer m').trans he))
      · rw [en_outer, en_outer, he, ha]
  · rintro (rfl | rfl)
    · exact toJ _ _ hza
    · exact toJ _ _ ((congrArg (Quot.mk N) hx).trans (hw.trans hza))

/-- Two points of the pieces of two surfaces come to one boundary curve of the glued surface, or
lie on one middle circle. -/
def GlueStep (x y : BoundaryPiece S T f.Seam ⊕ BoundaryPiece T U g.Seam) : Prop :=
  (∃ c : T.Circle, x = inl (inr (inl c)) ∧ y = inr (inl c)) ∨
    (∃ (m : T.Mark) (i : Bool), x = inl (sidePiece f.seamOf (inr m) i) ∧
      y = inr (sidePiece g.seamOf (inl m) i)) ∨
    (∃ (m : S.Mark) (i : Bool), x = inl (sidePiece f.seamOf (inl m) i) ∧
      y = inl (sidePiece f.seamOf (inl (markMate S (m, i)).1) (markMate S (m, i)).2)) ∨
    ∃ (m : U.Mark) (i : Bool), x = inr (sidePiece g.seamOf (inr m) i) ∧
      y = inr (sidePiece g.seamOf (inr (markMate U (m, i)).1) (markMate U (m, i)).2)

/-- The glued region of a piece of either surface. -/
def pieceRegion (x : BoundaryPiece S T f.Seam ⊕ BoundaryPiece T U g.Seam) :
    Quot (f.RegionJoined g) :=
  Quot.mk _ (Sum.map f.regionOf g.regionOf x)

theorem pieceRegion_glueStep (x y : BoundaryPiece S T f.Seam ⊕ BoundaryPiece T U g.Seam)
    (h : f.GlueStep g x y) : f.pieceRegion g x = f.pieceRegion g y := by
  rcases h with ⟨c, rfl, rfl⟩ | ⟨m, i, rfl, rfl⟩ | ⟨m, i, rfl, rfl⟩ | ⟨m, i, rfl, rfl⟩
  · exact Quot.sound (.inl ⟨c, rfl, rfl⟩)
  · exact Quot.sound (.inr ⟨m, i, rfl, rfl⟩)
  · rcases intervalStep_endMate f.seamOf (inl m, i) with h | h
    · exact congrArg (fun r => Quot.mk _ (inl r)) (f.regionOf_step _ _ h)
    · exact congrArg (fun r => Quot.mk _ (inl r)) (f.regionOf_step _ _ h).symm
  · rcases intervalStep_endMate g.seamOf (inr m, i) with h | h
    · exact congrArg (fun r => Quot.mk _ (inr r)) (g.regionOf_step _ _ h)
    · exact congrArg (fun r => Quot.mk _ (inr r)) (g.regionOf_step _ _ h).symm

/-- A middle circle or interval, at the lower surface. -/
def lowerEnd : T.Circle ⊕ T.Source × Bool → BoundaryPiece S T f.Seam ⊕ BoundaryPiece T U g.Seam :=
  Sum.elim (fun c => inl (inr (inl c))) fun x => inl (sidePiece f.seamOf (inr (inl x.1)) x.2)

/-- A middle circle or interval, at the upper surface. -/
def upperEnd : T.Circle ⊕ T.Source × Bool → BoundaryPiece S T f.Seam ⊕ BoundaryPiece T U g.Seam :=
  Sum.elim (fun c => inr (inl c))
    fun x => inr (sidePiece g.seamOf (inl (inr (T.interval x).1)) (T.interval x).2)

theorem injective_elim_ends :
    Function.Injective (Sum.elim (f.lowerEnd g) (f.upperEnd g)) := by
  rintro ((c | x) | (c | x)) ((c' | y) | (c' | y)) h <;>
    simp [lowerEnd, upperEnd, sidePiece] at h ⊢
  · exact h
  · obtain ⟨hz, hb⟩ := h
    have := f.eq_of_seamOf_eq hz rfl
    simp at this
    exact Prod.ext this hb
  · exact h
  · obtain ⟨hz, hb⟩ := h
    have := g.eq_of_seamOf_eq hz rfl
    simp at this
    exact T.interval.injective (Prod.ext this hb)

/-- Around the curves of both surfaces. -/
noncomputable def pairPerm :
    Equiv.Perm (BoundaryPiece S T f.Seam ⊕ BoundaryPiece T U g.Seam) :=
  Equiv.sumCongr f.curvePerm g.curvePerm

/-- The exchange of the two sides of the middle circles and intervals. -/
noncomputable def middleSwap :
    Equiv.Perm (BoundaryPiece S T f.Seam ⊕ BoundaryPiece T U g.Seam) :=
  Equiv.Perm.viaEmbedding (Equiv.sumComm _ _) ⟨_, f.injective_elim_ends g⟩

theorem middleSwap_lowerEnd (j : T.Circle ⊕ T.Source × Bool) :
    f.middleSwap g (f.lowerEnd g j) = f.upperEnd g j :=
  Equiv.Perm.viaEmbedding_apply (Equiv.sumComm _ _) ⟨_, f.injective_elim_ends g⟩ (inl j)

theorem middleSwap_upperEnd (j : T.Circle ⊕ T.Source × Bool) :
    f.middleSwap g (f.upperEnd g j) = f.lowerEnd g j :=
  Equiv.Perm.viaEmbedding_apply (Equiv.sumComm _ _) ⟨_, f.injective_elim_ends g⟩ (inr j)

theorem middleSwap_of_ne {x : BoundaryPiece S T f.Seam ⊕ BoundaryPiece T U g.Seam}
    (h : ∀ j, x ≠ f.lowerEnd g j ∧ x ≠ f.upperEnd g j) : f.middleSwap g x = x :=
  Equiv.Perm.viaEmbedding_apply_of_notMem _ _ x fun ⟨k, hk⟩ => by
    rcases k with j | j
    exacts [(h j).1 hk.symm, (h j).2 hk.symm]

/-- The steps around glued curves generate the same classes as the glued curves. -/
theorem quot_glueStep (x y : BoundaryPiece S T f.Seam ⊕ BoundaryPiece T U g.Seam) :
    ((f.middleSwap g * f.pairPerm g) x = y →
      Quot.mk (f.GlueStep g) x = Quot.mk _ y) ∧
    (f.GlueStep g x y →
      Quot.mk (fun x y => (f.middleSwap g * f.pairPerm g) x = y) x = Quot.mk _ y) := by
  set π' := f.middleSwap g * f.pairPerm g
  have lowerOuter : ∀ (m : S.Mark) i, EndMark.isEntry (inl m : EndMark S T) = false →
      π' (inl (sidePiece f.seamOf (inl m) i)) =
        inl (sidePiece f.seamOf (inl (markMate S (m, i)).1) (markMate S (m, i)).2) := by
    intro m i hm
    show f.middleSwap g (inl (f.turn false (sidePiece f.seamOf (inl m) i))) = _
    rw [f.turn_sidePiece _ hm]
    refine f.middleSwap_of_ne g fun j => ?_
    rcases j with c | ⟨s, b⟩ <;> simp [lowerEnd, upperEnd, sidePiece, endMate]
    intro h
    have := f.eq_of_seamOf_eq h (by
      refine (isEntry_endMate (S := S) (T := T) (inl m, i)).trans ?_
      rw [hm]; rfl)
    simp at this
  have upperOuter : ∀ (m : U.Mark) i, EndMark.isEntry (inr m : EndMark T U) = false →
      π' (inr (sidePiece g.seamOf (inr m) i)) =
        inr (sidePiece g.seamOf (inr (markMate U (m, i)).1) (markMate U (m, i)).2) := by
    intro m i hm
    show f.middleSwap g (inr (g.turn false (sidePiece g.seamOf (inr m) i))) = _
    rw [g.turn_sidePiece _ hm]
    refine f.middleSwap_of_ne g fun j => ?_
    rcases j with c | ⟨s, b⟩ <;> simp [lowerEnd, upperEnd, sidePiece, endMate]
    intro h
    have := g.eq_of_seamOf_eq h (by
      refine (isEntry_endMate (S := T) (T := U) (inr m, i)).trans ?_
      rw [hm]; rfl)
    simp at this
  have sink : ∀ (t : T.Sink) i, π' (inl (sidePiece f.seamOf (inr (inr t)) i)) =
      inr (sidePiece g.seamOf (inl (inr t)) i) := by
    intro t i
    show f.middleSwap g (inl (f.turn false (sidePiece f.seamOf (inr (inr t)) i))) = _
    rw [f.turn_sidePiece false (m := inr (inr t)) rfl]
    refine (f.middleSwap_lowerEnd g (inr (T.interval.symm (t, i)))).trans ?_
    simp [upperEnd]
  have source : ∀ (s : T.Source) i, π' (inr (sidePiece g.seamOf (inl (inl s)) i)) =
      inl (sidePiece f.seamOf (inr (inl s)) i) := by
    intro s i
    show f.middleSwap g (inr (g.turn false (sidePiece g.seamOf (inl (inl s)) i))) = _
    rw [g.turn_sidePiece false (m := inl (inl s)) rfl]
    exact f.middleSwap_upperEnd g (inr (s, i))
  have circle : ∀ c, π' (inl (inr (inl c))) = inr (inl c) ∧ π' (inr (inl c)) = inl (inr (inl c)) :=
    fun c => ⟨f.middleSwap_lowerEnd g (inl c), f.middleSwap_upperEnd g (inl c)⟩
  constructor
  · rintro rfl
    rcases x with (c | c | ⟨z, i⟩) | (c | c | ⟨z, i⟩)
    · exact congrArg (Quot.mk _) (f.middleSwap_of_ne g fun j => by
        rcases j with d | d <;> simp [lowerEnd, upperEnd, sidePiece]).symm
    · rw [(circle c).1]
      exact Quot.sound (.inl ⟨c, rfl, rfl⟩)
    · by_cases h : ∃ m, f.seamOf m = z ∧ m.isEntry = false
      · obtain ⟨(m | (s | t)), rfl, hm⟩ := h
        · rw [show (inr (inr (f.seamOf (inl m), i)) : BoundaryPiece S T f.Seam) =
            sidePiece f.seamOf (inl m) i from rfl, lowerOuter m i hm]
          exact Quot.sound (.inr (.inr (.inl ⟨m, i, rfl, rfl⟩)))
        · simp [EndMark.isEntry] at hm
        · exact (Quot.sound (.inr (.inl ⟨inr t, i, rfl, rfl⟩))).trans
            (congrArg (Quot.mk _) (sink t i).symm)
      · refine congrArg (Quot.mk _) (Eq.symm ?_)
        show f.middleSwap g (inl (f.turn false (inr (inr (z, i))))) = _
        rw [turn, dif_neg h]
        refine f.middleSwap_of_ne g fun j => ?_
        rcases j with d | d <;> simp [lowerEnd, upperEnd, sidePiece]
        intro e
        obtain ⟨m, h1, h2⟩ := f.exists_mark (m := inr (inl d.1)) false
        exact absurd ⟨m, h1.trans e.symm, h2⟩ h
    · rw [(circle c).2]
      exact (Quot.sound (.inl ⟨c, rfl, rfl⟩)).symm
    · exact congrArg (Quot.mk _) (f.middleSwap_of_ne g fun j => by
        rcases j with d | d <;> simp [lowerEnd, upperEnd, sidePiece]).symm
    · by_cases h : ∃ m, g.seamOf m = z ∧ m.isEntry = false
      · obtain ⟨((s | t) | m), rfl, hm⟩ := h
        · exact (Quot.sound (.inr (.inl ⟨inl s, i, rfl, rfl⟩))).symm.trans
            (congrArg (Quot.mk _) (source s i).symm)
        · simp [EndMark.isEntry] at hm
        · rw [show (inr (inr (g.seamOf (inr m), i)) : BoundaryPiece T U g.Seam) =
            sidePiece g.seamOf (inr m) i from rfl, upperOuter m i hm]
          exact Quot.sound (.inr (.inr (.inr ⟨m, i, rfl, rfl⟩)))
      · refine congrArg (Quot.mk _) (Eq.symm ?_)
        show f.middleSwap g (inr (g.turn false (inr (inr (z, i))))) = _
        rw [turn, dif_neg h]
        refine f.middleSwap_of_ne g fun j => ?_
        rcases j with d | d <;> simp [lowerEnd, upperEnd, sidePiece]
        intro e
        obtain ⟨m, h1, h2⟩ := g.exists_mark (m := inl (inr (T.interval d).1)) false
        exact absurd ⟨m, h1.trans e.symm, h2⟩ h
  · rintro (⟨c, rfl, rfl⟩ | ⟨m, i, rfl, rfl⟩ | ⟨m, i, rfl, rfl⟩ | ⟨m, i, rfl, rfl⟩)
    · exact Quot.sound (circle c).1
    · rcases m with s | t
      exacts [(Quot.sound (r := fun x y => π' x = y) (source s i)).symm,
        Quot.sound (r := fun x y => π' x = y) (sink t i)]
    · cases hm : EndMark.isEntry (inl m : EndMark S T)
      · exact Quot.sound (lowerOuter m i hm)
      · refine (Quot.sound ?_).symm
        have := lowerOuter (markMate S (m, i)).1 (markMate S (m, i)).2
          ((isEntry_endMate (S := S) (T := T) (inl m, i)).trans (by rw [hm]; rfl))
        rwa [Prod.mk.eta, markMate_markMate] at this
    · cases hm : EndMark.isEntry (inr m : EndMark T U)
      · exact Quot.sound (upperOuter m i hm)
      · refine (Quot.sound ?_).symm
        have := upperOuter (markMate U (m, i)).1 (markMate U (m, i)).2
          ((isEntry_endMate (S := T) (T := U) (inr m, i)).trans (by rw [hm]; rfl))
        rwa [Prod.mk.eta, markMate_markMate] at this

/-- The curves of the glued data, with the middle circles, are the classes of the glued steps. -/
theorem natCard_glueStep (C : Quot (f.RegionJoined g)) :
    Nat.card {q : Quot (f.GlueStep g) //
        Quot.lift (f.pieceRegion g) (f.pieceRegion_glueStep g) q = C} =
      Nat.card (BoundaryCurveOf (f.glueSeamOf g) (f.glueRegionOf g) C) +
        Nat.card {c : T.Circle // f.pieceRegion g (f.lowerEnd g (inl c)) = C} := by
  let W := Quot (f.GlueStep g)
  let G := Quot (IntervalStep (f.glueSeamOf g) (S := S) (T := U))
  let reg : G ⊕ T.Circle → Quot (f.RegionJoined g) :=
    Sum.elim (Quot.lift (f.glueRegionOf g) (f.glueRegionOf_step g))
      fun c => f.pieceRegion g (f.lowerEnd g (inl c))
  let to₀ : BoundaryPiece S T f.Seam ⊕ BoundaryPiece T U g.Seam → G ⊕ T.Circle
    | inl (inl c) => inl (Quot.mk _ (inl c))
    | inl (inr (inl c)) => inr c
    | inl (inr (inr (z, i))) => inl (Quot.mk _ (inr (inr (Quot.mk _ (inl z), i))))
    | inr (inl c) => inr c
    | inr (inr (inl c)) => inl (Quot.mk _ (inr (inl c)))
    | inr (inr (inr (z, i))) => inl (Quot.mk _ (inr (inr (Quot.mk _ (inr z), i))))
  have hto : ∀ x y, f.GlueStep g x y → to₀ x = to₀ y := by
    rintro x y (⟨c, rfl, rfl⟩ | ⟨m, i, rfl, rfl⟩ | ⟨m, i, rfl, rfl⟩ | ⟨m, i, rfl, rfl⟩)
    · rfl
    · exact congrArg (fun z => inl (Quot.mk _ (inr (inr (z, i))))) (Quot.sound ⟨m, rfl, rfl⟩)
    · rcases intervalStep_endMate (f.glueSeamOf g) (inl m, i) with h | h
      exacts [congrArg inl (Quot.sound h), congrArg inl (Quot.sound h).symm]
    · rcases intervalStep_endMate (f.glueSeamOf g) (inr m, i) with h | h
      exacts [congrArg inl (Quot.sound h), congrArg inl (Quot.sound h).symm]
  let back₀ : BoundaryPiece S U (Quot (f.SeamJoined g)) → W
    | inl c => Quot.mk _ (inl (inl c))
    | inr (inl c) => Quot.mk _ (inr (inr (inl c)))
    | inr (inr (z, i)) => Quot.lift (fun a => Quot.mk _ (Sum.map (fun z => inr (inr (z, i)))
        (fun z => inr (inr (z, i))) a)) (by
          rintro _ _ ⟨m, rfl, rfl⟩
          exact Quot.sound (.inr (.inl ⟨m, i, rfl, rfl⟩))) z
  have hback : ∀ p q, IntervalStep (f.glueSeamOf g) p q → back₀ p = back₀ q := by
    rintro _ _ (⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩)
    · exact Quot.sound (.inr (.inr (.inl ⟨inl x.1, x.2, rfl, rfl⟩)))
    · exact Quot.sound (.inr (.inr (.inr ⟨inl x.1, x.2, rfl, rfl⟩)))
  let e : W ≃ G ⊕ T.Circle :=
    { toFun := Quot.lift to₀ hto
      invFun := Sum.elim (Quot.lift back₀ hback) fun c => Quot.mk _ (inl (inr (inl c)))
      left_inv := fun q => Quot.inductionOn q fun x => by
        rcases x with (c | c | ⟨z, i⟩) | (c | c | ⟨z, i⟩) <;> first
          | rfl
          | exact Quot.sound (.inl ⟨c, rfl, rfl⟩)
      right_inv := by
        rintro (q | c)
        · induction q using Quot.ind with
          | mk p =>
            rcases p with c | c | ⟨z, i⟩
            · rfl
            · rfl
            · induction z using Quot.ind with
              | mk z => rcases z with z | z <;> rfl
        · rfl }
  have he : ∀ q, Quot.lift (f.pieceRegion g) (f.pieceRegion_glueStep g) q = reg (e q) :=
    fun q => Quot.inductionOn q fun x => by
      rcases x with (c | c | ⟨z, i⟩) | (c | c | ⟨z, i⟩) <;> first
        | rfl
        | exact (Quot.sound (.inl ⟨c, rfl, rfl⟩)).symm
  rw [Nat.card_congr (e.subtypeEquiv (q := fun y => reg y = C) fun q => by rw [he q]),
    Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
  refine congrArg₂ (· + ·) ?_ rfl
  exact (natCard_quot_subtype (f.glueRegionOf g) (f.glueRegionOf_step g) C).symm

/-- A glued region is a connected surface of some genus. -/
theorem glue_exists_genus (C : Quot (f.RegionJoined g)) :
    ∃ n : ℕ, f.glueEuler g C =
      2 - 2 * (n : ℤ) - Nat.card (BoundaryCurveOf (f.glueSeamOf g) (f.glueRegionOf g) C) := by
  classical
  set ρ : BoundaryPiece S T f.Seam ⊕ BoundaryPiece T U g.Seam → f.Region ⊕ g.Region :=
    Sum.map f.regionOf g.regionOf
  set mk := Quot.mk (f.RegionJoined g)
  set π := f.pairPerm g
  set σ := f.middleSwap g
  have hρ : ∀ x, ρ (π x) = ρ x := by
    rintro (p | p)
    exacts [congrArg inl (f.regionOf_curvePerm p), congrArg inr (g.regionOf_curvePerm p)]
  have hσ : ∀ x, mk (ρ (σ x)) = mk (ρ x) := fun x => by
    rw [show σ x = (σ * π) (π.symm x) by simp]
    refine (congrArg (Quot.lift (f.pieceRegion g) (f.pieceRegion_glueStep g))
      ((f.quot_glueStep g (π.symm x) _).1 rfl)).symm.trans ?_
    show mk (ρ (π.symm x)) = _
    rw [← hρ (π.symm x), Equiv.apply_symm_apply]
  have hab : ∀ j, mk (ρ (f.lowerEnd g j)) = mk (ρ (f.upperEnd g j)) := fun j => by
    rw [← hσ (f.lowerEnd g j), f.middleSwap_lowerEnd g j]
  let π₀ : Equiv.Perm {x // mk (ρ x) = C} := π.subtypePerm fun x => by rw [hρ]
  let σ₀ : Equiv.Perm {x // mk (ρ x) = C} := σ.subtypePerm fun x => by rw [hσ]
  let a₀ : {j // mk (ρ (f.lowerEnd g j)) = C} → {x // mk (ρ x) = C} :=
    fun j => ⟨f.lowerEnd g j.1, j.2⟩
  let b₀ : {j // mk (ρ (f.lowerEnd g j)) = C} → {x // mk (ρ x) = C} :=
    fun j => ⟨f.upperEnd g j.1, (hab j.1).symm.trans j.2⟩
  let ρ₀ : {x // mk (ρ x) = C} → {p // mk p = C} := fun x => ⟨ρ x.1, x.2⟩
  obtain ⟨h, key⟩ := exists_natCard_orbits_eq π₀ σ₀ a₀ b₀ (by
      rintro (i | i) (j | j) e <;> have e' := congrArg Subtype.val e <;>
        simp only [Sum.elim_inl, Sum.elim_inr, a₀, b₀] at e'
      · exact congrArg inl (Subtype.ext (inl.inj (f.injective_elim_ends g
          (a₁ := inl i.1) (a₂ := inl j.1) e')))
      · exact absurd (f.injective_elim_ends g (a₁ := inl i.1) (a₂ := inr j.1) e') inl_ne_inr
      · exact absurd (f.injective_elim_ends g (a₁ := inr i.1) (a₂ := inl j.1) e') inr_ne_inl
      · exact congrArg inr (Subtype.ext (inr.inj (f.injective_elim_ends g
          (a₁ := inr i.1) (a₂ := inr j.1) e'))))
    (fun j => Subtype.ext (f.middleSwap_lowerEnd g j.1))
    (fun j => Subtype.ext (f.middleSwap_upperEnd g j.1))
    (fun x hx => Subtype.ext (f.middleSwap_of_ne g fun j =>
      ⟨fun e => (hx ⟨j, by rw [← e]; exact x.2⟩).1 (Subtype.ext e),
        fun e => (hx ⟨j, (hab j).trans (by rw [← e]; exact x.2)⟩).2 (Subtype.ext e)⟩))
    ρ₀ fun x => Subtype.ext (hρ x.1)
  -- the pieces of one glued region hang together
  have hone : Nat.card (Quot fun p q => ∃ j, p = ρ₀ (a₀ j) ∧ q = ρ₀ (b₀ j)) = 1 := by
    let L : f.Region ⊕ g.Region → f.Region ⊕ g.Region → Prop := fun p q =>
      ∃ j, p = ρ (f.lowerEnd g j) ∧ q = ρ (f.upperEnd g j)
    have hL : ∀ p q, L p q → mk p = mk q := fun p q ⟨j, hp, hq⟩ => by rw [hp, hq]; exact hab j
    have hR : ∀ p q, f.RegionJoined g p q → Quot.mk L p = Quot.mk L q := by
      rintro p q (⟨c, rfl, rfl⟩ | ⟨m | t, i, rfl, rfl⟩)
      · exact Quot.sound ⟨inl c, rfl, rfl⟩
      · refine Quot.sound ⟨inr (m, i), rfl, ?_⟩
        exact congrArg inr (g.regionOf_step _ _ (.inl ⟨(m, i), rfl, rfl⟩))
      · refine Quot.sound ⟨inr (T.interval.symm (t, i)), ?_, ?_⟩
        · exact congrArg inl (f.regionOf_step _ _ (.inr ⟨_, rfl, by simp⟩)).symm
        · simp [upperEnd, ρ]
    rw [← natCard_quot_congr (r := fun p q : {p // mk p = C} => L p.1 q.1)
      (fun p q ⟨j, hp, hq⟩ => Quot.sound ⟨⟨j, hp ▸ p.2⟩, Subtype.ext hp, Subtype.ext hq⟩)
      fun p q ⟨j, hp, hq⟩ => Quot.sound ⟨j.1, congrArg Subtype.val hp, congrArg Subtype.val hq⟩,
      natCard_quot_subtype mk hL C, Nat.card_eq_one_iff_exists]
    obtain ⟨p, rfl⟩ := Quot.exists_rep C
    refine ⟨⟨Quot.mk L p, rfl⟩, ?_⟩
    rintro ⟨⟨q⟩, hq⟩
    exact Subtype.ext (congrArg (Quot.lift (Quot.mk L) hR) hq)
  -- the curves before gluing
  have hbefore : Nat.card (Orbit π₀) =
      ∑ᶠ p : {p // mk p = C}, Nat.card (Sum.elim (fun r => f.BoundaryCurve r)
        (fun r => g.BoundaryCurve r) p.1) := by
    let toReg : Orbit π → f.Region ⊕ g.Region := Quot.lift ρ fun x y e => e ▸ (hρ x).symm
    have e₁ : Nat.card (Orbit π₀) = Nat.card {q : Orbit π // mk (toReg q) = C} := by
      rw [show Nat.card (Orbit π₀) =
          Nat.card (Quot fun x y : {x // mk (ρ x) = C} => π x.1 = y.1) from
        natCard_quot_congr (fun x y e => Quot.sound (congrArg Subtype.val e))
          fun x y e => Quot.sound (Subtype.ext e),
        natCard_quot_subtype (r := fun x y => π x = y) (fun x => mk (ρ x))
          (fun x y (e : π x = y) => by rw [← e, hρ]) C]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun q => by
        induction q using Quot.ind with
        | mk x => rfl)
    let e₂ : {q : Orbit π // mk (toReg q) = C} ≃
        Σ p : {p // mk p = C}, {q : Orbit π // toReg q = p.1} :=
      { toFun := fun q => ⟨⟨toReg q.1, q.2⟩, q.1, rfl⟩
        invFun := fun x => ⟨x.2.1, by rw [x.2.2]; exact x.1.2⟩
        left_inv := fun _ => rfl
        right_inv := by
          rintro ⟨⟨p, hp⟩, q, hq⟩
          obtain rfl : toReg q = p := hq
          rfl }
    have := Fintype.ofFinite {p // mk p = C}
    rw [e₁, Nat.card_congr e₂, Nat.card_sigma, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun p _ => ?_
    obtain ⟨(r | r), hp⟩ := p
    · show Nat.card {q : Orbit π // toReg q = inl r} = Nat.card (f.BoundaryCurve r)
      rw [natCard_boundaryCurve_eq, ← natCard_quot_subtype ρ _ (inl r)]
      refine Nat.card_congr ⟨Quot.lift (fun x => Quot.mk _ (show {p // f.regionOf p = r} from
          match x with
          | ⟨inl p, h⟩ => ⟨p, inl.inj h⟩
          | ⟨inr p, h⟩ => absurd h inr_ne_inl)) ?_,
        Quot.lift (fun p => Quot.mk _ ⟨inl p.1, congrArg inl p.2⟩) fun p q e =>
          Quot.sound (congrArg inl e), ?_, fun q => Quot.inductionOn q fun _ => rfl⟩
      · rintro ⟨p | p, hp⟩ ⟨q | q, hq⟩ e
        · exact Quot.sound (inl.inj e)
        all_goals exact absurd ‹_› inr_ne_inl
      · intro q
        induction q using Quot.ind with
        | mk x =>
          obtain ⟨p | p, hp⟩ := x
          exacts [rfl, absurd hp inr_ne_inl]
    · show Nat.card {q : Orbit π // toReg q = inr r} = Nat.card (g.BoundaryCurve r)
      rw [natCard_boundaryCurve_eq, ← natCard_quot_subtype ρ _ (inr r)]
      refine Nat.card_congr ⟨Quot.lift (fun x => Quot.mk _ (show {p // g.regionOf p = r} from
          match x with
          | ⟨inr p, h⟩ => ⟨p, inr.inj h⟩
          | ⟨inl p, h⟩ => absurd h inl_ne_inr)) ?_,
        Quot.lift (fun p => Quot.mk _ ⟨inr p.1, congrArg inr p.2⟩) fun p q e =>
          Quot.sound (congrArg inr e), ?_, fun q => Quot.inductionOn q fun _ => rfl⟩
      · rintro ⟨p | p, hp⟩ ⟨q | q, hq⟩ e
        rotate_right 1
        · exact Quot.sound (inr.inj e)
        all_goals exact absurd ‹_› inl_ne_inr
      · intro q
        induction q using Quot.ind with
        | mk x =>
          obtain ⟨p | p, hp⟩ := x
          exacts [absurd hp inl_ne_inr, rfl]
  -- the curves after gluing
  have hafter : Nat.card (Orbit (σ₀ * π₀)) =
      Nat.card (BoundaryCurveOf (f.glueSeamOf g) (f.glueRegionOf g) C) +
        Nat.card {c : T.Circle // f.pieceRegion g (f.lowerEnd g (inl c)) = C} := by
    rw [← f.natCard_glueStep g C, ← natCard_quot_subtype (f.pieceRegion g) _ C]
    refine Eq.trans ?_ ((natCard_quot_subtype (r := fun x y => (σ * π) x = y) (f.pieceRegion g)
      (fun x y e => congrArg (Quot.lift (f.pieceRegion g) (f.pieceRegion_glueStep g))
        ((f.quot_glueStep g x y).1 e)) C).trans (Eq.trans ?_
          (natCard_quot_subtype (f.pieceRegion g) (f.pieceRegion_glueStep g) C).symm))
    · exact natCard_quot_congr (fun x y e => Quot.sound (congrArg Subtype.val e))
        fun x y e => Quot.sound (Subtype.ext e)
    · refine Nat.card_congr (Equiv.subtypeEquiv
        ⟨Quot.lift (Quot.mk _) fun x y e => (f.quot_glueStep g x y).1 e,
          Quot.lift (Quot.mk _) fun x y e => (f.quot_glueStep g x y).2 e,
          fun q => Quot.inductionOn q fun _ => rfl,
          fun q => Quot.inductionOn q fun _ => rfl⟩ fun q => ?_)
      induction q using Quot.ind with
      | mk x => rfl
  -- the middle circles and intervals of the region
  have hmiddle : Nat.card {j // mk (ρ (f.lowerEnd g j)) = C} =
      Nat.card {c : T.Circle // f.pieceRegion g (f.lowerEnd g (inl c)) = C} +
        Nat.card {x : T.Source × Bool // f.middleRegion g x = C} := by
    rw [Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
    rfl
  have := Fintype.ofFinite {p // mk p = C}
  have hchi : f.glueEuler g C = ∑ p : {p // mk p = C}, Sum.elim f.euler g.euler p.1 -
      (Nat.card {x : T.Source × Bool // f.middleRegion g x = C} : ℤ) := by
    have := Fintype.ofFinite f.Region
    have := Fintype.ofFinite g.Region
    have := Fintype.ofFinite (T.Source × Bool)
    rw [glueEuler, fiberSum, fiberSum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    simp only [nsmul_eq_mul, mul_one]
    refine congrArg₂ (· - ·) ?_ rfl
    exact Finset.sum_subtype _ (fun p => by simp [mk]) _
  choose gf hgf using f.exists_genus
  choose gg hgg using g.exists_genus
  have hpieces : ∑ p : {p // mk p = C}, Sum.elim f.euler g.euler p.1 =
      2 * (Nat.card {p // mk p = C} : ℤ) -
        2 * ((∑ p : {p // mk p = C}, Sum.elim gf gg p.1 : ℕ) : ℤ) - (Nat.card (Orbit π₀) : ℤ) := by
    rw [hbefore, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, Fintype.card,
      Finset.card_eq_sum_ones]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    obtain ⟨(r | r), -⟩ := p <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · rw [hgf r, mul_one]
    · rw [hgg r, mul_one]
  refine ⟨(∑ p : {p // mk p = C}, Sum.elim gf gg p.1) + h, ?_⟩
  rw [hone, hafter, hmiddle] at key
  rw [hchi, hpieces]
  push_cast
  omega

end gluing

/-- The glued surface: seams joined at the middle marks, regions along the middle circles and
intervals, the Euler characteristic falling by one at each middle interval, dots added.  It is
again a disoriented surface.

See more: clark-morrison-walker-functoriality p.11 ; bar-natan-tangles-cobordisms p.51 ; bar-natan-tangles-cobordisms p.10
Convention: closed smoothings, as for links (no boundary points); one surface placed atop another; surfaces are abstract, as in DisAb and Bar-Natan 11.3, recorded up to homeomorphism by seams, regions, Euler characteristics and dots, not embedded, so nothing is rescaled; sums are taken in the category. -/
noncomputable def comp : DisorientedSurface S U where
  Seam := Quot (f.SeamJoined g)
  Region := Quot (f.RegionJoined g)
  seamOf := f.glueSeamOf g
  regionOf := f.glueRegionOf g
  regionOf_step := f.glueRegionOf_step g
  euler := f.glueEuler g
  dots C := fiberSum (Sum.elim f.dots g.dots) (Quot.mk _) C
  seam_ends := f.glue_seam_ends g
  exists_genus := f.glue_exists_genus g

section sums

variable {α β γ M : Type*} [AddCommMonoid M]

/-- Summing over fibres twice is summing over the fibres of the composite. -/
theorem fiberSum_fiberSum [Finite α] [Finite β] (e : α → M) (φ : α → β) (ψ : β → γ) (c : γ) :
    fiberSum (fiberSum e φ) ψ c = fiberSum e (ψ ∘ φ) c := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  simp only [fiberSum, finsum_eq_sum_of_fintype, Function.comp_apply]
  rw [Finset.sum_congr rfl fun b _ => show (if ψ b = c then ∑ a, if φ a = b then e a else 0
      else 0) = ∑ a, if φ a = b then (if ψ b = c then e a else 0) else 0 by
    split <;> simp, Finset.sum_comm]
  simp

/-- A fibre sum of zeros. -/
theorem fiberSum_zero (φ : α → β) (c : β) : fiberSum (fun _ => (0 : M)) φ c = 0 := by
  simp [fiberSum]

/-- A fibre sum over a disjoint union. -/
theorem fiberSum_elim [Finite α] [Finite β] (e : α → M) (e' : β → M) (φ : α ⊕ β → γ) (c : γ) :
    fiberSum (Sum.elim e e') φ c = fiberSum e (φ ∘ inl) c + fiberSum e' (φ ∘ inr) c := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  simp [fiberSum, finsum_eq_sum_of_fintype, Fintype.sum_sum_type]

/-- A fibre sum read along bijections of both types. -/
theorem fiberSum_equiv {α' β' : Type*} (a : α ≃ α') (b : β ≃ β') (e : α' → M) (φ : α' → β')
    (ψ : α → β) (h : ∀ x, φ (a x) = b (ψ x)) (c : β) :
    fiberSum (e ∘ a) ψ c = fiberSum e φ (b c) := by
  classical
  simp only [fiberSum]
  rw [← finsum_comp_equiv a (f := fun x => if φ x = b c then e x else 0)]
  refine finsum_congr fun x => ?_
  simp [h]

/-- A fibre sum of differences. -/
theorem fiberSum_sub {A : Type*} [AddCommGroup A] [Finite α] (e e' : α → A) (φ : α → β) (c : β) :
    fiberSum (fun x => e x - e' x) φ c = fiberSum e φ c - fiberSum e' φ c := by
  classical
  have := Fintype.ofFinite α
  simp only [fiberSum, finsum_eq_sum_of_fintype, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  split <;> simp

/-- A fibre sum along a bijection is the value at the preimage. -/
theorem fiberSum_equiv_self (e : α → M) (b : α ≃ β) (c : β) : fiberSum e b c = e (b.symm c) := by
  classical
  rw [fiberSum, finsum_eq_single _ (b.symm c) fun x hx => if_neg fun h => hx (by simp [← h])]
  simp

/-- A fibre sum along a bijection, at an image. -/
theorem fiberSum_equiv_self' (e : α → M) (b : α ≃ β) (a : α) : fiberSum e b (b a) = e a := by
  simp [fiberSum_equiv_self]

/-- A fibre sum read along a bijection of the fibres' indices. -/
theorem fiberSum_read {β' : Type*} (b : β ≃ β') (e : α → M) (φ : α → β') (ψ : α → β)
    (h : ∀ x, φ x = b (ψ x)) (c : β) : fiberSum e φ (b c) = fiberSum e ψ c :=
  (fiberSum_equiv (Equiv.refl α) b e φ ψ h c).symm

end sums

variable {f g}

/-- Gluing respects homeomorphism. -/
theorem IsHomeomorphic.comp {f' : DisorientedSurface S T} {g' : DisorientedSurface T U}
    (hf : f.IsHomeomorphic f') (hg : g.IsHomeomorphic g') :
    (f.comp g).IsHomeomorphic (f'.comp g') := by
  obtain ⟨a, A, ha, hA, hea, hda⟩ := hf
  obtain ⟨b, B, hb, hB, heb, hdb⟩ := hg
  have hsA : ∀ m i, A (f.regionOf (sidePiece f.seamOf m i)) =
      f'.regionOf (sidePiece f'.seamOf m i) := fun m i => by simp [hA, sidePiece, ha]
  have hsB : ∀ m i, B (g.regionOf (sidePiece g.seamOf m i)) =
      g'.regionOf (sidePiece g'.seamOf m i) := fun m i => by simp [hB, sidePiece, hb]
  let eZ : Quot (f.SeamJoined g) ≃ Quot (f'.SeamJoined g') :=
    Quot.congr (a.sumCongr b) fun x y => by
      constructor
      · rintro ⟨m, rfl, rfl⟩; exact ⟨m, by simp [ha], by simp [hb]⟩
      · rintro ⟨m, hx, hy⟩
        exact ⟨m, (a.sumCongr b).injective (hx.trans (by simp [ha])),
          (a.sumCongr b).injective (hy.trans (by simp [hb]))⟩
  let eR : Quot (f.RegionJoined g) ≃ Quot (f'.RegionJoined g') :=
    Quot.congr (A.sumCongr B) fun x y => by
      constructor
      · rintro (⟨c, rfl, rfl⟩ | ⟨m, i, rfl, rfl⟩)
        · exact .inl ⟨c, by simp [hA], by simp [hB]⟩
        · exact .inr ⟨m, i, by simp [hsA], by simp [hsB]⟩
      · rintro (⟨c, hx, hy⟩ | ⟨m, i, hx, hy⟩)
        · exact .inl ⟨c, (A.sumCongr B).injective (hx.trans (by simp [hA])),
            (A.sumCongr B).injective (hy.trans (by simp [hB]))⟩
        · exact .inr ⟨m, i, (A.sumCongr B).injective (hx.trans (by simp [hsA])),
            (A.sumCongr B).injective (hy.trans (by simp [hsB]))⟩
  refine ⟨eZ, eR, ?_, ?_, fun C => ?_, fun C => ?_⟩
  · rintro (m | m)
    · exact congrArg (fun z => Quot.mk _ (inl z)) (ha _)
    · exact congrArg (fun z => Quot.mk _ (inr z)) (hb _)
  · rintro (c | c | ⟨z, i⟩)
    · exact congrArg (fun z => Quot.mk _ (inl z)) (hA _)
    · exact congrArg (fun z => Quot.mk _ (inr z)) (hB _)
    · induction z using Quot.ind with
      | mk z =>
        rcases z with z | z
        · exact congrArg (fun z => Quot.mk _ (inl z)) (hA _)
        · exact congrArg (fun z => Quot.mk _ (inr z)) (hB _)
  · show fiberSum (Sum.elim f'.euler g'.euler) _ (eR C) - fiberSum _ _ (eR C) = _
    rw [← fiberSum_equiv (A.sumCongr B) eR (Sum.elim f'.euler g'.euler) (Quot.mk _) (Quot.mk _)
        (fun x => rfl) C,
      ← fiberSum_equiv (Equiv.refl (T.Source × Bool)) eR (fun _ => (1 : ℤ)) (f'.middleRegion g')
        (f.middleRegion g) (fun x => congrArg (fun z => Quot.mk _ (inl z)) (hsA _ _).symm) C]
    have : Sum.elim f'.euler g'.euler ∘ A.sumCongr B = Sum.elim f.euler g.euler := by
      funext x; rcases x with x | x <;> simp [hea, heb]
    rw [this]
    rfl
  · show fiberSum (Sum.elim f'.dots g'.dots) _ (eR C) = _
    rw [← fiberSum_equiv (A.sumCongr B) eR (Sum.elim f'.dots g'.dots) (Quot.mk _) (Quot.mk _)
        (fun x => rfl) C]
    have : Sum.elim f'.dots g'.dots ∘ A.sumCongr B = Sum.elim f.dots g.dots := by
      funext x; rcases x with x | x <;> simp [hda, hdb]
    rw [this]
    rfl

/-- The product below a surface changes nothing. -/
theorem isHomeomorphic_product_comp (f : DisorientedSurface S T) :
    ((product S).comp f).IsHomeomorphic f := by
  let seamTo : Quot ((product S).SeamJoined f) → f.Seam :=
    Quot.lift (Sum.elim (fun m => f.seamOf (inl m)) id) (by rintro _ _ ⟨m, rfl, rfl⟩; rfl)
  let base : (product S).Region → f.Region :=
    Sum.elim (fun c => f.regionOf (inl c))
      fun x => f.regionOf (sidePiece f.seamOf (inl (inl x.1)) x.2)
  have hsink : ∀ (t : S.Sink) (i : Bool), base (inr (S.interval.symm (t, i))) =
      f.regionOf (sidePiece f.seamOf (inl (inr t)) i) := fun t i =>
    f.regionOf_step _ _ (.inl ⟨_, rfl, by simp⟩)
  let regionTo : Quot ((product S).RegionJoined f) → f.Region :=
    Quot.lift (Sum.elim base id) (by
      rintro _ _ (⟨c, rfl, rfl⟩ | ⟨m, i, rfl, rfl⟩)
      · rfl
      · rcases m with m | m
        · rfl
        · exact hsink m i)
  have zl : ∀ z, Quot.mk ((product S).SeamJoined f) (inr (seamTo z)) = z := by
    intro z
    induction z using Quot.ind with
    | mk z =>
      rcases z with m | z
      · exact (Quot.sound ⟨m, rfl, rfl⟩).symm
      · rfl
  have rl : ∀ r, Quot.mk ((product S).RegionJoined f) (inr (regionTo r)) = r := by
    intro r
    induction r using Quot.ind with
    | mk r =>
      rcases r with (c | x) | r
      · exact (Quot.sound (.inl ⟨c, rfl, rfl⟩)).symm
      · exact (Quot.sound (.inr ⟨inl x.1, x.2, rfl, rfl⟩)).symm
      · rfl
  let eR : Quot ((product S).RegionJoined f) ≃ f.Region :=
    ⟨regionTo, fun r => Quot.mk _ (inr r), rl, fun _ => rfl⟩
  refine ⟨⟨seamTo, fun z => Quot.mk _ (inr z), zl, fun _ => rfl⟩, eR, ?_, ?_, fun C => ?_,
    fun C => ?_⟩
  · rintro (m | m) <;> rfl
  · rintro (c | c | ⟨z, i⟩)
    · rfl
    · rfl
    · induction z using Quot.ind with
      | mk z =>
        rcases z with (s | t) | z
        · rfl
        · exact hsink t i
        · rfl
  · classical
    have := Fintype.ofFinite S.Circle
    have := Fintype.ofFinite (S.Source × Bool)
    have hm : (product S).middleRegion f = fun x => Quot.mk _ (inl (inr x)) := rfl
    obtain ⟨r, rfl⟩ : ∃ r, Quot.mk ((product S).RegionJoined f) (inr r) = C := ⟨_, rl C⟩
    show f.euler r = fiberSum _ _ _ - _
    rw [fiberSum_elim, hm]
    erw [fiberSum_equiv_self' f.euler eR.symm r]
    suffices h : fiberSum (product S).euler (Quot.mk ((product S).RegionJoined f) ∘ inl)
        (Quot.mk _ (inr r)) = fiberSum (fun _ => (1 : ℤ))
          (fun x => Quot.mk ((product S).RegionJoined f) (inl (inr x)))
          (Quot.mk _ (inr r)) by
        erw [h]
        exact (add_sub_cancel_left _ _).symm
    show fiberSum (Sum.elim (fun _ => (0 : ℤ)) fun _ => 1) _ _ = _
    erw [fiberSum_elim, fiberSum_zero, zero_add]
    rfl
  · classical
    obtain ⟨r, rfl⟩ : ∃ r, Quot.mk ((product S).RegionJoined f) (inr r) = C := ⟨_, rl C⟩
    show f.dots r = fiberSum _ _ _
    rw [fiberSum_elim]
    erw [fiberSum_equiv_self' f.dots eR.symm r]
    erw [fiberSum_zero]
    simp

/-- The product above a surface changes nothing. -/
theorem isHomeomorphic_comp_product (f : DisorientedSurface S T) :
    (f.comp (product T)).IsHomeomorphic f := by
  let seamTo : Quot (f.SeamJoined (product T)) → f.Seam :=
    Quot.lift (Sum.elim id fun m => f.seamOf (inr m)) (by rintro _ _ ⟨m, rfl, rfl⟩; rfl)
  let base : (product T).Region → f.Region :=
    Sum.elim (fun c => f.regionOf (inr (inl c)))
      fun x => f.regionOf (sidePiece f.seamOf (inr (inl x.1)) x.2)
  have hsink : ∀ (t : T.Sink) (i : Bool), base (inr (T.interval.symm (t, i))) =
      f.regionOf (sidePiece f.seamOf (inr (inr t)) i) := fun t i =>
    f.regionOf_step _ _ (.inr ⟨_, rfl, by simp⟩)
  let regionTo : Quot (f.RegionJoined (product T)) → f.Region :=
    Quot.lift (Sum.elim id base) (by
      rintro _ _ (⟨c, rfl, rfl⟩ | ⟨m, i, rfl, rfl⟩)
      · rfl
      · rcases m with m | m
        · rfl
        · exact (hsink m i).symm)
  have zl : ∀ z, Quot.mk (f.SeamJoined (product T)) (inl (seamTo z)) = z := by
    intro z
    induction z using Quot.ind with
    | mk z =>
      rcases z with z | m
      · rfl
      · exact Quot.sound ⟨m, rfl, rfl⟩
  have rl : ∀ r, Quot.mk (f.RegionJoined (product T)) (inl (regionTo r)) = r := by
    intro r
    induction r using Quot.ind with
    | mk r =>
      rcases r with r | (c | x)
      · rfl
      · exact Quot.sound (.inl ⟨c, rfl, rfl⟩)
      · exact Quot.sound (.inr ⟨inl x.1, x.2, rfl, rfl⟩)
  let eR : Quot (f.RegionJoined (product T)) ≃ f.Region :=
    ⟨regionTo, fun r => Quot.mk _ (inl r), rl, fun _ => rfl⟩
  refine ⟨⟨seamTo, fun z => Quot.mk _ (inl z), zl, fun _ => rfl⟩, eR, ?_, ?_, fun C => ?_,
    fun C => ?_⟩
  · rintro (m | m) <;> rfl
  · rintro (c | c | ⟨z, i⟩)
    · rfl
    · rfl
    · induction z using Quot.ind with
      | mk z =>
        rcases z with z | (s | t)
        · rfl
        · rfl
        · exact hsink t i
  · classical
    have := Fintype.ofFinite T.Circle
    have := Fintype.ofFinite (T.Source × Bool)
    obtain ⟨r, rfl⟩ : ∃ r, Quot.mk (f.RegionJoined (product T)) (inl r) = C := ⟨_, rl C⟩
    have hm : f.middleRegion (product T) = fun x => Quot.mk _ (inr (inr x)) := funext fun x =>
      Quot.sound (.inr ⟨inl x.1, x.2, rfl, rfl⟩)
    show f.euler r = fiberSum _ _ _ - _
    rw [fiberSum_elim, hm]
    erw [fiberSum_equiv_self' f.euler eR.symm r]
    suffices h : fiberSum (product T).euler (Quot.mk (f.RegionJoined (product T)) ∘ inr)
        (Quot.mk _ (inl r)) = fiberSum (fun _ => (1 : ℤ))
          (fun x => Quot.mk (f.RegionJoined (product T)) (inr (inr x)))
          (Quot.mk _ (inl r)) by
        erw [h]
        exact (add_sub_cancel_right _ _).symm
    show fiberSum (Sum.elim (fun _ => (0 : ℤ)) fun _ => 1) _ _ = _
    erw [fiberSum_elim, fiberSum_zero, zero_add]
    rfl
  · classical
    obtain ⟨r, rfl⟩ : ∃ r, Quot.mk (f.RegionJoined (product T)) (inl r) = C := ⟨_, rl C⟩
    show f.dots r = fiberSum _ _ _
    rw [fiberSum_elim]
    erw [fiberSum_equiv_self' f.dots eR.symm r]
    erw [fiberSum_zero]
    simp

section assoc

variable (f : DisorientedSurface S T) (g : DisorientedSurface T U) (h : DisorientedSurface U V)

/-- Gluing is associative. -/
theorem isHomeomorphic_comp_assoc :
    ((f.comp g).comp h).IsHomeomorphic (f.comp (g.comp h)) := by
  let lowerPair : Quot (f.RegionJoined g) → Quot (f.RegionJoined (g.comp h)) :=
    Quot.lift (Sum.elim (fun r => Quot.mk _ (inl r)) fun r => Quot.mk _ (inr (Quot.mk _ (inl r))))
      (by
        rintro _ _ (⟨c, rfl, rfl⟩ | ⟨m, i, rfl, rfl⟩)
        · exact Quot.sound (.inl ⟨c, rfl, rfl⟩)
        · exact Quot.sound (.inr ⟨m, i, rfl, rfl⟩))
  let upperPair : Quot (g.RegionJoined h) → Quot ((f.comp g).RegionJoined h) :=
    Quot.lift (Sum.elim (fun r => Quot.mk _ (inl (Quot.mk _ (inr r)))) fun r => Quot.mk _ (inr r))
      (by
        rintro _ _ (⟨c, rfl, rfl⟩ | ⟨m, i, rfl, rfl⟩)
        · exact Quot.sound (.inl ⟨c, rfl, rfl⟩)
        · exact Quot.sound (.inr ⟨m, i, rfl, rfl⟩))
  let eR : Quot ((f.comp g).RegionJoined h) ≃ Quot (f.RegionJoined (g.comp h)) := {
    toFun := Quot.lift
      (Sum.elim lowerPair fun r => Quot.mk _ (inr (Quot.mk _ (inr r)))) (by
        rintro _ _ (⟨c, rfl, rfl⟩ | ⟨m, i, rfl, rfl⟩)
        · exact congrArg (fun r => Quot.mk _ (inr r)) (Quot.sound (.inl ⟨c, rfl, rfl⟩))
        · exact congrArg (fun r => Quot.mk _ (inr r)) (Quot.sound (.inr ⟨m, i, rfl, rfl⟩)))
    invFun := Quot.lift
      (Sum.elim (fun r => Quot.mk _ (inl (Quot.mk _ (inl r)))) upperPair) (by
        rintro _ _ (⟨c, rfl, rfl⟩ | ⟨m, i, rfl, rfl⟩)
        · exact congrArg (fun r => Quot.mk _ (inl r)) (Quot.sound (.inl ⟨c, rfl, rfl⟩))
        · exact congrArg (fun r => Quot.mk _ (inl r)) (Quot.sound (.inr ⟨m, i, rfl, rfl⟩)))
    left_inv r := by
      induction r using Quot.ind with
      | mk r =>
        rcases r with r | r
        · induction r using Quot.ind with
          | mk r => rcases r with r | r <;> rfl
        · rfl
    right_inv r := by
      induction r using Quot.ind with
      | mk r =>
        rcases r with r | r
        · rfl
        · induction r using Quot.ind with
          | mk r => rcases r with r | r <;> rfl
  }
  let eZ : Quot ((f.comp g).SeamJoined h) ≃ Quot (f.SeamJoined (g.comp h)) := {
    toFun := Quot.lift
      (Sum.elim
        (Quot.lift
          (Sum.elim (fun z => Quot.mk _ (inl z)) fun z => Quot.mk _ (inr (Quot.mk _ (inl z))))
          (by rintro _ _ ⟨m, rfl, rfl⟩; exact Quot.sound ⟨m, rfl, rfl⟩))
        fun z => Quot.mk _ (inr (Quot.mk _ (inr z)))) (by
        rintro _ _ ⟨m, rfl, rfl⟩
        exact congrArg (fun r => Quot.mk _ (inr r)) (Quot.sound ⟨m, rfl, rfl⟩))
    invFun := Quot.lift
      (Sum.elim (fun z => Quot.mk _ (inl (Quot.mk _ (inl z))))
        (Quot.lift
          (Sum.elim (fun z => Quot.mk _ (inl (Quot.mk _ (inr z)))) fun z => Quot.mk _ (inr z))
          (by rintro _ _ ⟨m, rfl, rfl⟩; exact Quot.sound ⟨m, rfl, rfl⟩))) (by
        rintro _ _ ⟨m, rfl, rfl⟩
        exact congrArg (fun r => Quot.mk _ (inl r)) (Quot.sound ⟨m, rfl, rfl⟩))
    left_inv r := by
      induction r using Quot.ind with
      | mk r =>
        rcases r with r | r
        · induction r using Quot.ind with
          | mk r => rcases r with r | r <;> rfl
        · rfl
    right_inv r := by
      induction r using Quot.ind with
      | mk r =>
        rcases r with r | r
        · rfl
        · induction r using Quot.ind with
          | mk r => rcases r with r | r <;> rfl
  }
  refine ⟨eZ, eR, ?_, ?_, fun C => ?_, fun C => ?_⟩
  · rintro (m | m) <;> rfl
  · rintro (c | c | ⟨z, i⟩)
    · rfl
    · rfl
    · induction z using Quot.ind with
      | mk z =>
        rcases z with z | z
        · induction z using Quot.ind with
          | mk z => rcases z with z | z <;> rfl
        · rfl
  · have hfg : (f.comp g).euler = fun D => fiberSum (Sum.elim f.euler g.euler) (Quot.mk _) D -
        fiberSum (fun _ => (1 : ℤ)) (f.middleRegion g) D := rfl
    have hgh : (g.comp h).euler = fun D => fiberSum (Sum.elim g.euler h.euler) (Quot.mk _) D -
        fiberSum (fun _ => (1 : ℤ)) (g.middleRegion h) D := rfl
    show fiberSum (Sum.elim f.euler (g.comp h).euler) _ _ - fiberSum _ _ _ =
      fiberSum (Sum.elim (f.comp g).euler h.euler) _ C - fiberSum _ _ C
    erw [fiberSum_elim, fiberSum_elim, hfg, hgh, fiberSum_sub, fiberSum_sub, fiberSum_fiberSum,
      fiberSum_fiberSum, fiberSum_fiberSum, fiberSum_fiberSum, fiberSum_elim, fiberSum_elim]
    erw [fiberSum_read (eR) f.euler _ (((Quot.mk _ ∘ inl) ∘ Quot.mk _) ∘ inl)
        fun _ => rfl,
      fiberSum_read (eR) g.euler _ (((Quot.mk _ ∘ inl) ∘ Quot.mk _) ∘ inr)
        fun _ => rfl,
      fiberSum_read (eR) h.euler _ (Quot.mk _ ∘ inr) fun _ => rfl,
      fiberSum_read (eR) (fun _ => (1 : ℤ)) (f.middleRegion (g.comp h))
        ((Quot.mk _ ∘ inl) ∘ f.middleRegion g) fun _ => rfl,
      fiberSum_read (eR) (fun _ => (1 : ℤ)) _ ((f.comp g).middleRegion h)
        fun _ => rfl]
    have key : ∀ a b c p q : ℤ, a + (b + c - q) - p = a + b - p + c - q := fun _ _ _ _ _ => by ring
    exact key _ _ _ _ _
  · have hfg : (f.comp g).dots = fun D => fiberSum (Sum.elim f.dots g.dots) (Quot.mk _) D := rfl
    have hgh : (g.comp h).dots = fun D => fiberSum (Sum.elim g.dots h.dots) (Quot.mk _) D := rfl
    show fiberSum (Sum.elim f.dots (g.comp h).dots) _ _ =
      fiberSum (Sum.elim (f.comp g).dots h.dots) _ C
    erw [fiberSum_elim, fiberSum_elim, hfg, hgh, fiberSum_fiberSum, fiberSum_fiberSum,
      fiberSum_elim, fiberSum_elim]
    erw [fiberSum_read (eR) f.dots _ (((Quot.mk _ ∘ inl) ∘ Quot.mk _) ∘ inl)
        fun _ => rfl,
      fiberSum_read (eR) g.dots _ (((Quot.mk _ ∘ inl) ∘ Quot.mk _) ∘ inr)
        fun _ => rfl,
      fiberSum_read (eR) h.dots _ (Quot.mk _ ∘ inr) fun _ => rfl]
    have key : ∀ a b c : ℕ, a + (b + c) = a + b + c := fun _ _ _ => by ring
    exact key _ _ _

end assoc

end DisorientedSurface

end ClarkMorrisonWalker
