/-
The disorientation number of a disoriented circle.
-/
import Canon.ClarkMorrisonWalker.Smoothing
import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring

/-!
# The disorientation number

An orientation of a disoriented circle colours each side of a mark by whether the interval there
runs along it: the colours are opposite at each mark and constant along each interval.  The fringe
of a source faces along the orientation if its side is positive, that of a sink if its side is
negative.  The disorientation number is the number of marks facing along the orientation less
the number of the others; it is twice the number of positive sources less that of positive sinks.
A circle has two orientations, whose numbers are opposite.

## Main definitions and results

* `ClarkMorrisonWalker.DisorientationNumber.IsCircle`, `IsColouring`, `windingDifference`.
* `ClarkMorrisonWalker.DisorientationNumber.facingCount`: the marks facing along and against.
* `ClarkMorrisonWalker.DisorientationNumber.facingCount_eq`: their difference is twice the
  winding difference.
* `ClarkMorrisonWalker.DisorientationNumber.eq_or_eq_flip`: a circle has two orientations.
-/

noncomputable section

namespace ClarkMorrisonWalker.DisorientationNumber

open Sum Relation

variable {S : DisorientedSmoothing}

/-- A source and a sink are neighbours if an interval joins them. -/
def Adjacent (m m' : S.Mark) : Prop :=
  ∃ x : S.Source × Bool, m = inl x.1 ∧ m' = inr (S.interval x).1

/-- A smoothing is one circle: either a circle without marks, or marks all joined by intervals. -/
def IsCircle (S : DisorientedSmoothing) : Prop :=
  IsEmpty S.Mark ∧ Nat.card S.Circle = 1 ∨
    IsEmpty S.Circle ∧ Nonempty S.Mark ∧ ∀ m m' : S.Mark, EqvGen Adjacent m m'

/-- Signs of the sides of the marks, opposite at each mark and constant along each interval. -/
def IsColouring (β : S.Mark × Bool → Bool) : Prop :=
  (∀ m, β (m, false) = !β (m, true)) ∧
    ∀ x, β (inl x.1, x.2) = β (inr (S.interval x).1, (S.interval x).2)

/-- The number of positive sources less the number of positive sinks. -/
def windingDifference (β : S.Mark × Bool → Bool) : ℤ :=
  Nat.card {s : S.Source // β (inl s, true) = true} -
    Nat.card {t : S.Sink // β (inr t, true) = true}

/-- Whether the fringe of a mark faces along the orientation given by the colours: that of a
source into a positive interval, which leaves it, that of a sink into a negative one, which
arrives at it. -/
def facesAlong (β : S.Mark × Bool → Bool) : S.Mark → Bool :=
  Sum.elim (fun s => β (inl s, true)) fun t => !β (inr t, true)

/-- The number of marks facing along the orientation, or against it. -/
def facingCount (β : S.Mark × Bool → Bool) (along : Bool) : ℕ :=
  Nat.card {m : S.Mark // facesAlong β m = along}

/-- The members with the value `true` and those with the value `false` together are all members.
-/
theorem natCard_subtype_not {α : Type} [Finite α] (f : α → Bool) :
    Nat.card {a // f a = true} + Nat.card {a // f a = false} = Nat.card α := by
  rw [← Nat.card_sum]
  refine Nat.card_congr ((Equiv.sumCongr (Equiv.refl _)
    (Equiv.subtypeEquivRight fun a => by simp)).trans (Equiv.sumCompl fun a => f a = true))

/-- **The marks facing along less those facing against are twice the winding difference.** -/
theorem facingCount_eq (β : S.Mark × Bool → Bool) :
    (facingCount β true : ℤ) - facingCount β false = 2 * windingDifference β := by
  have hs := natCard_subtype_not fun s : S.Source => β (inl s, true)
  have ht := natCard_subtype_not fun t : S.Sink => β (inr t, true)
  have h : ∀ b, facingCount β b = Nat.card {s : S.Source // β (inl s, true) = b} +
      Nat.card {t : S.Sink // (!β (inr t, true)) = b} := fun b => by
    rw [facingCount, ← Nat.card_sum]
    exact Nat.card_congr Equiv.subtypeSum
  rw [h, h, windingDifference]
  simp only [Bool.not_eq_true', Bool.not_eq_false']
  have := S.natCard_source
  omega

variable {β : S.Mark × Bool → Bool}

/-- Reversing the orientation negates the number. -/
theorem windingDifference_flip (β : S.Mark × Bool → Bool) :
    windingDifference (fun q => !β q) = -windingDifference β := by
  have hs := natCard_subtype_not fun s : S.Source => β (inl s, true)
  have ht := natCard_subtype_not fun t : S.Sink => β (inr t, true)
  have := S.natCard_source
  simp only [windingDifference, Bool.not_eq_true']
  omega

/-- **A circle has two orientations.** -/
theorem eq_or_eq_flip (hS : IsCircle S) {β' : S.Mark × Bool → Bool} (hβ : IsColouring β)
    (hβ' : IsColouring β') : β' = β ∨ β' = fun q => !β q := by
  have hflip : ∀ {γ : S.Mark × Bool → Bool}, IsColouring γ → ∀ m i,
      γ (m, i) = if i then γ (m, true) else !γ (m, true) :=
    fun hγ m i => by cases i <;> simp [hγ.1]
  obtain ⟨hempty, -⟩ | ⟨-, ⟨m₀⟩, hconn⟩ := hS
  · exact .inl (funext fun q => hempty.elim q.1)
  let d : S.Mark → Bool := fun m => xor (β (m, true)) (β' (m, true))
  have hd : ∀ m m', EqvGen Adjacent m m' → d m = d m' := fun m m' h => by
    induction h with
    | rel a b hab =>
      obtain ⟨⟨s, i⟩, rfl, rfl⟩ := hab
      have e := hβ.2 (s, i)
      have e' := hβ'.2 (s, i)
      rw [hflip hβ, hflip hβ] at e
      rw [hflip hβ', hflip hβ'] at e'
      simp only [d]
      revert e e'
      cases i <;> cases (S.interval (s, _)).2 <;> simp <;>
        cases β (inl s, true) <;> cases β' (inl s, true) <;> simp_all
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  cases h₀ : d m₀
  · refine .inl (funext fun ⟨m, i⟩ => ?_)
    have := (hd m m₀ (hconn _ _)).trans h₀
    rw [hflip hβ', hflip hβ]
    cases i <;> simp_all [d]
  · refine .inr (funext fun ⟨m, i⟩ => ?_)
    have := (hd m m₀ (hconn _ _)).trans h₀
    rw [hflip hβ']
    show _ = !β (m, i)
    rw [hflip hβ]
    cases i <;> simp [d] at this ⊢ <;>
      cases hb : β (m, true) <;> simp_all

/-- The numbers of two orientations of a circle agree up to sign. -/
theorem natAbs_windingDifference_eq (hS : IsCircle S) {β' : S.Mark × Bool → Bool}
    (hβ : IsColouring β) (hβ' : IsColouring β') :
    (windingDifference β').natAbs = (windingDifference β).natAbs := by
  rcases eq_or_eq_flip hS hβ hβ' with rfl | rfl
  · rfl
  · rw [windingDifference_flip, Int.natAbs_neg]

end ClarkMorrisonWalker.DisorientationNumber

end
