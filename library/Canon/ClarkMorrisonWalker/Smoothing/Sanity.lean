/-
Tests for disoriented smoothings.
-/
import Canon.ClarkMorrisonWalker.Smoothing
import Canon.Lemmas.ClarkMorrisonWalker.Winding
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Bool
import Mathlib.Tactic

/-!
# Tests for disoriented smoothings

A circle with a source and a sink comes in two kinds: the fringes of the two marks point into one
interval or into different ones.  A circle cannot have a single mark.  The way along the manifold
leads back to each mark; a line with infinitely many marks is no smoothing.  The disorientation
number of Lemma 4.4, the marks facing along an orientation of the circle less the others, is defined
for the two orientations, opposite for them, and takes every even value; renamings keep it up to
sign.
-/

namespace ClarkMorrisonWalker.SmoothingTest

open DisorientedSmoothing

/-- A circle with a source and a sink; the two fringes point into the same interval unless
`crossed` holds. -/
@[reducible]
def twoMarks (crossed : Bool) : DisorientedSmoothing where
  Circle := PEmpty
  Source := Unit
  Sink := Unit
  interval := ⟨fun x => (x.1, xor x.2 crossed), fun x => (x.1, xor x.2 crossed),
    fun x => by cases crossed <;> simp, fun x => by cases crossed <;> simp⟩

/-- The interval at the fringe of the source ends at the fringe of the sink in one kind of circle
and at the other side in the other kind. -/
theorem interval_twoMarks (crossed : Bool) :
    (twoMarks crossed).interval ((), true) = ((), !crossed) := by
  cases crossed <;> rfl

/-- Two oriented circles without marks. -/
theorem natCard_circle_ofCircles :
    Nat.card (ofCircles Bool).Circle = 2 ∧ Nat.card (ofCircles Bool).Mark = 0 := by
  refine ⟨by simp [ofCircles], ?_⟩
  simp [ofCircles, Mark]

/-- The empty smoothing has neither circles nor marks. -/
theorem natCard_empty :
    Nat.card DisorientedSmoothing.empty.Circle = 0 ∧
      Nat.card DisorientedSmoothing.empty.Mark = 0 := by
  simp [DisorientedSmoothing.empty, ofCircles, Mark]

/-- Side by side each circle keeps its own intervals. -/
theorem interval_disjointUnion :
    ((twoMarks false).disjointUnion (twoMarks true)).interval (Sum.inl (), true) =
        (Sum.inl (), true) ∧
      ((twoMarks false).disjointUnion (twoMarks true)).interval (Sum.inr (), true) =
        (Sum.inr (), false) := ⟨rfl, rfl⟩

/-- Orientations flip in pairs: a single mark on a circle is impossible. -/
theorem not_single_mark :
    ¬ ∃ S : DisorientedSmoothing, Nat.card S.Source = 1 ∧ Nat.card S.Sink = 0 := by
  rintro ⟨S, h, h'⟩
  rw [S.natCard_source, h'] at h
  exact absurd h (by norm_num)

/-- Sources and sinks are equal in number. -/
theorem natCard_source_eq (S : DisorientedSmoothing) : Nat.card S.Source = Nat.card S.Sink :=
  S.natCard_source

/-- Side by side the circles without marks add up. -/
theorem natCard_circle_disjointUnion (S T : DisorientedSmoothing) :
    Nat.card (S.disjointUnion T).Circle = Nat.card S.Circle + Nat.card T.Circle :=
  Nat.card_sum

/-- The marks cut the manifold into intervals, two at each mark: at every source exactly two
intervals start, one on each side, and at every sink exactly two end. -/
theorem two_intervals_at_each_mark (S : DisorientedSmoothing) :
    (∀ m : S.Source, Nat.card {x : S.Source × Bool // x.1 = m} = 2) ∧
      ∀ n : S.Sink, Nat.card {x : S.Source × Bool // (S.interval x).1 = n} = 2 := by
  refine ⟨fun m => ?_, fun n => ?_⟩
  · rw [Nat.card_congr (show {x : S.Source × Bool // x.1 = m} ≃ Bool from
      ⟨fun x => x.1.2, fun b => ⟨(m, b), rfl⟩, fun ⟨⟨a, b⟩, h⟩ => by subst h; rfl, fun b => rfl⟩)]
    simp
  · rw [Nat.card_congr ((S.interval.subtypeEquiv fun _ => Iff.rfl).trans
      (show {y : S.Sink × Bool // y.1 = n} ≃ Bool from
        ⟨fun y => y.1.2, fun b => ⟨(n, b), rfl⟩, fun ⟨⟨a, b⟩, h⟩ => by subst h; rfl, fun b => rfl⟩))]
    simp

/-- The way along the manifold: from a side of a source along its interval to a sink, across the
sink, back along the next interval to a source, and across that. -/
def walk (S : DisorientedSmoothing) : Equiv.Perm (S.Source × Bool) :=
  (S.interval.trans ((Equiv.refl _).prodCongr Equiv.boolNot)).trans
    (S.interval.symm.trans ((Equiv.refl _).prodCongr Equiv.boolNot))

/-- The manifold is closed: the way along it from any mark leads back to this mark. -/
theorem exists_walk_pow_apply_eq (S : DisorientedSmoothing) (x : S.Source × Bool) :
    ∃ k, 0 < k ∧ (walk S ^ k) x = x :=
  ⟨orderOf (walk S), orderOf_pos _, by rw [pow_orderOf_eq_one]; rfl⟩

/-- The manifold is compact: a line with a mark at every integer, where each source is joined to the
two neighbouring sinks, is no smoothing. -/
theorem not_exists_line :
    ¬ ∃ (S : DisorientedSmoothing) (σ : S.Source ≃ ℤ) (τ : S.Sink ≃ ℤ),
      ∀ x, τ (S.interval x).1 = σ x.1 + if x.2 then 1 else 0 := by
  rintro ⟨S, σ, -⟩
  exact not_finite_iff_infinite.2 (Infinite.of_injective σ.symm σ.symm.injective) inferInstance

/-- The intervals as the notion of a manifold gives them: a fixed-point-free pairing of the sides
of all marks, two paired sides being the ends of one interval.  The pairings in which every
interval starts at a source and ends at a sink are those of a bijection between the sides of the
sources and the sides of the sinks, each of exactly one. -/
theorem existsUnique_interval {A B : Type} (far : (A ⊕ B) × Bool → (A ⊕ B) × Bool)
    (hfar : Function.Involutive far) (hflip : ∀ x, (far x).1.isLeft = !x.1.isLeft) :
    ∃! e : A × Bool ≃ B × Bool,
      ∀ a, far (Sum.inl a.1, a.2) = (Sum.inr (e a).1, (e a).2) := by
  have hl : ∀ a : A × Bool, ∃ b : B × Bool, far (Sum.inl a.1, a.2) = (Sum.inr b.1, b.2) := by
    intro a
    rcases h : far (Sum.inl a.1, a.2) with ⟨u | u, t⟩
    · simpa [h] using hflip (Sum.inl a.1, a.2)
    · exact ⟨(u, t), rfl⟩
  choose f hf using hl
  have hbij : Function.Bijective f := by
    refine ⟨fun a a' h => ?_, fun b => ?_⟩
    · have e : far (Sum.inl a.1, a.2) = far (Sum.inl a'.1, a'.2) := by rw [hf, hf, h]
      have e' := hfar.injective e
      simp only [Prod.mk.injEq, Sum.inl.injEq] at e'
      exact Prod.ext e'.1 e'.2
    · rcases h : far (Sum.inr b.1, b.2) with ⟨u | u, t⟩
      · refine ⟨(u, t), ?_⟩
        have e : far (Sum.inl u, t) = (Sum.inr b.1, b.2) := by rw [← h, hfar]
        have e' := (hf (u, t)).symm.trans e
        simp only [Prod.mk.injEq, Sum.inr.injEq] at e'
        exact Prod.ext e'.1 e'.2
      · simpa [h] using hflip (Sum.inr b.1, b.2)
  refine ⟨Equiv.ofBijective f hbij, hf, fun e he => Equiv.ext fun a => ?_⟩
  have := (he a).symm.trans (hf a)
  simp only [Prod.mk.injEq, Sum.inr.injEq] at this
  exact Prod.ext this.1 this.2

/-- The preferred normal directions are part of the structure: no renaming of marks turns the
circle with two fringes into one interval into the circle with fringes into two intervals. -/
theorem not_iso_twoMarks :
    ¬ ∃ (σ : (twoMarks false).Source ≃ (twoMarks true).Source)
        (τ : (twoMarks false).Sink ≃ (twoMarks true).Sink),
      ∀ x, (twoMarks true).interval (σ x.1, x.2) =
        (τ ((twoMarks false).interval x).1, ((twoMarks false).interval x).2) := by
  rintro ⟨σ, τ, h⟩
  simpa using congrArg Prod.snd (h ((), true))

/-- One circle with four marks: the intervals out of the fringe sides run straight on and those out
of the other sides to the other sink. -/
@[reducible]
def fourMarks : DisorientedSmoothing where
  Circle := PEmpty
  Source := Bool
  Sink := Bool
  interval := ⟨fun x => (bif x.2 then x.1 else !x.1, x.2), fun x => (bif x.2 then x.1 else !x.1, x.2),
    fun x => by rcases x with ⟨a, b⟩; cases a <;> cases b <;> rfl,
    fun x => by rcases x with ⟨a, b⟩; cases a <;> cases b <;> rfl⟩

/-- The intervals cut out the circles: one circle with four marks is not two circles with two
marks each, although both have two sources, two sinks and no circle without marks. -/
theorem not_iso_fourMarks :
    ¬ ∃ (σ : fourMarks.Source ≃ ((twoMarks false).disjointUnion (twoMarks false)).Source)
        (τ : fourMarks.Sink ≃ ((twoMarks false).disjointUnion (twoMarks false)).Sink),
      ∀ x, ((twoMarks false).disjointUnion (twoMarks false)).interval (σ x.1, x.2) =
        (τ (fourMarks.interval x).1, (fourMarks.interval x).2) := by
  rintro ⟨σ, τ, h⟩
  have h₁ := congrArg Prod.fst (h (true, true))
  have h₂ := congrArg Prod.fst (h (true, false))
  have hside : ∀ u : Unit ⊕ Unit, ((twoMarks false).disjointUnion (twoMarks false)).interval
      (u, true) = (u, true) ∧
      ((twoMarks false).disjointUnion (twoMarks false)).interval (u, false) = (u, false) := by
    rintro (u | u) <;> exact ⟨rfl, rfl⟩
  have e₁ : σ true = τ true := ((congrArg Prod.fst (hside (σ true)).1).symm.trans h₁ :)
  have e₂ : σ true = τ false := ((congrArg Prod.fst (hside (σ true)).2).symm.trans h₂ :)
  exact Bool.noConfusion (τ.injective (e₁.symm.trans e₂))

open DisorientationNumber

/-- The orientation of the circle with two marks that runs out of the source at its fringe. -/
def twoColour (crossed : Bool) : (twoMarks crossed).Mark × Bool → Bool := fun q =>
  Sum.elim (fun _ => q.2) (fun _ => xor q.2 crossed) q.1

/-- It is an orientation. -/
theorem isColouring_twoColour (crossed : Bool) : IsColouring (twoColour crossed) :=
  ⟨fun m => by rcases m with m | m <;> cases crossed <;> rfl,
    fun x => by rcases x with ⟨u, b⟩; cases b <;> cases crossed <;> rfl⟩

/-- The circle with two marks is one circle. -/
theorem isCircle_twoMarks (crossed : Bool) : IsCircle (twoMarks crossed) := by
  refine .inr ⟨⟨PEmpty.elim⟩, ⟨Sum.inl ()⟩, fun m m' => ?_⟩
  have key : ∀ m : (twoMarks crossed).Mark, Relation.EqvGen Adjacent m (Sum.inl ()) := by
    rintro (⟨⟩ | ⟨⟩)
    · exact .refl _
    · exact .symm _ _ (.rel _ _ ⟨((), true), rfl, rfl⟩)
  exact .trans _ _ _ (key m) (.symm _ _ (key m'))

/-- The fringes face opposite ways or one way: disorientation number zero, or two. -/
theorem facingCount_twoMarks :
    (facingCount (twoColour false) true : ℤ) - facingCount (twoColour false) false = 0 ∧
      (facingCount (twoColour true) true : ℤ) - facingCount (twoColour true) false = 2 := by
  rw [facingCount_eq, facingCount_eq]
  constructor <;> simp [windingDifference, twoColour]

/-- The circle of Figure 21 has number two with one orientation and minus two with the other, and
no further orientation. -/
theorem windingDifference_crossed (β : (twoMarks true).Mark × Bool → Bool) (hβ : IsColouring β) :
    windingDifference β = 1 ∨ windingDifference β = -1 := by
  rcases eq_or_eq_flip (isCircle_twoMarks true) (isColouring_twoColour true) hβ with rfl | rfl
  · left; simp [windingDifference, twoColour]
  · right; rw [windingDifference_flip]; simp [windingDifference, twoColour]

/-- A circle with `k + 1` sources and as many sinks, all fringes facing one way. -/
@[reducible]
def windingCircle (k : ℕ) : DisorientedSmoothing where
  Circle := PEmpty
  Source := ZMod (k + 1)
  Sink := ZMod (k + 1)
  interval := ⟨fun x => (bif x.2 then x.1 else x.1 + 1, !x.2),
    fun x => (bif x.2 then x.1 - 1 else x.1, !x.2),
    fun x => by rcases x with ⟨s, b⟩; cases b <;> simp,
    fun x => by rcases x with ⟨s, b⟩; cases b <;> simp⟩

/-- It is one circle, and its orientations have the numbers plus and minus `2 (k + 1)`. -/
theorem disorientationNumber_windingCircle (k : ℕ) :
    IsCircle (windingCircle k) ∧ ∃ β : (windingCircle k).Mark × Bool → Bool, IsColouring β ∧
      (facingCount β true : ℤ) - facingCount β false = 2 * (k + 1) := by
  constructor
  · refine .inr ⟨⟨PEmpty.elim⟩, ⟨Sum.inl 0⟩, ?_⟩
    have hsink : ∀ s : ZMod (k + 1),
        Relation.EqvGen (Adjacent (S := windingCircle k)) (Sum.inl s) (Sum.inr s) :=
      fun s => .rel _ _ ⟨(s, true), rfl, rfl⟩
    have hsucc : ∀ j : ℕ, Relation.EqvGen (Adjacent (S := windingCircle k))
        (Sum.inl (0 : ZMod (k + 1))) (Sum.inl (j : ZMod (k + 1))) := fun j => by
      induction j with
      | zero => rw [Nat.cast_zero]; exact .refl _
      | succ j ih =>
        refine .trans _ _ _ ih (.trans _ _ _
          (.rel _ _ ⟨((j : ZMod (k + 1)), false), rfl, rfl⟩) (.symm _ _ ?_))
        rw [Nat.cast_succ]
        exact hsink _
    have key : ∀ m : (windingCircle k).Mark,
        Relation.EqvGen Adjacent (Sum.inl (0 : ZMod (k + 1))) m := by
      have hall : ∀ s : ZMod (k + 1), Relation.EqvGen (Adjacent (S := windingCircle k))
          (Sum.inl (0 : ZMod (k + 1))) (Sum.inl s) := fun s => by
        simpa using hsucc s.val
      rintro (s | t)
      · exact hall s
      · exact .trans _ _ _ (hall t) (hsink t)
    exact fun m m' => .trans _ _ _ (.symm _ _ (key m)) (key m')
  · refine ⟨fun q => Sum.elim (fun _ => q.2) (fun _ => !q.2) q.1,
      ⟨fun m => by cases m <;> rfl, fun x => by simp⟩, ?_⟩
    rw [facingCount_eq]
    simp [windingDifference]

/-- Renamings of the marks keep the number of each orientation, so circles of different numbers up
to sign are different smoothings. -/
theorem windingDifference_rename {S T : DisorientedSmoothing} (σ : S.Source ≃ T.Source)
    (τ : S.Sink ≃ T.Sink)
    (h : ∀ x, T.interval (σ x.1, x.2) = (τ (S.interval x).1, (S.interval x).2))
    (β : T.Mark × Bool → Bool) (hβ : IsColouring β) :
    IsColouring (fun q : S.Mark × Bool => β (Sum.map σ τ q.1, q.2)) ∧
      windingDifference (fun q : S.Mark × Bool => β (Sum.map σ τ q.1, q.2)) =
        windingDifference β := by
  refine ⟨⟨fun m => hβ.1 _, fun x => ?_⟩, ?_⟩
  · have e := hβ.2 (σ x.1, x.2)
    rwa [h x] at e
  · simp only [windingDifference, Sum.map_inl, Sum.map_inr]
    rw [Nat.card_congr (σ.subtypeEquiv (p := fun s => β (Sum.inl (σ s), true) = true)
        (q := fun s => β (Sum.inl s, true) = true) fun _ => Iff.rfl),
      Nat.card_congr (τ.subtypeEquiv (p := fun t => β (Sum.inr (τ t), true) = true)
        (q := fun t => β (Sum.inr t, true) = true) fun _ => Iff.rfl)]

/-- The mirror image of `windingCircle k` in the disc: all fringes face the other way round. -/
@[reducible]
def mirrorWindingCircle (k : ℕ) : DisorientedSmoothing where
  Circle := PEmpty
  Source := ZMod (k + 1)
  Sink := ZMod (k + 1)
  interval := ⟨fun x => (bif x.2 then x.1 else x.1 - 1, !x.2),
    fun x => (bif x.2 then x.1 + 1 else x.1, !x.2),
    fun x => by rcases x with ⟨s, b⟩; cases b <;> simp,
    fun x => by rcases x with ⟨s, b⟩; cases b <;> simp⟩

/-- Without the disc the sign is lost: the mirror image is the same smoothing with its marks
renamed. -/
theorem exists_rename_mirrorWindingCircle (k : ℕ) :
    ∃ (σ : (windingCircle k).Source ≃ (mirrorWindingCircle k).Source)
      (τ : (windingCircle k).Sink ≃ (mirrorWindingCircle k).Sink),
      ∀ x, (mirrorWindingCircle k).interval (σ x.1, x.2) =
        (τ ((windingCircle k).interval x).1, ((windingCircle k).interval x).2) :=
  ⟨Equiv.neg _, Equiv.neg _,
    fun x => by rcases x with ⟨s, b⟩; cases b <;> simp [sub_eq_add_neg, add_comm]⟩

end ClarkMorrisonWalker.SmoothingTest
