/-
Tests for sequences of circles and intervals.
-/
import Canon.Bordism.OpenClosed.Sequence

/-!
# Tests for sequences of circles and intervals

The letter `0` is the circle and `1` the interval; these are the only sequences of length one,
there are four of length two, and the order of the letters matters. Every finite list of letters is
exactly one object, in particular the empty one and the source `(1, 0, 1, 1, 1)` and target
`(0, 1, 1, 0, 0)` of the cobordism pictured in the introduction of the source.
-/

namespace OpenClosedWord.SequenceSanity

theorem circle_seq : circle.seq = [0] :=
  rfl

theorem interval_seq : interval.seq = [1] :=
  rfl

theorem circle_ne_interval : circle ≠ interval := fun h =>
  absurd (congrArg OpenClosedWord.seq h) (by decide)

theorem mk_pair_ne_swap : (⟨[0, 1]⟩ : OpenClosedWord) ≠ ⟨[1, 0]⟩ := fun h =>
  absurd (congrArg OpenClosedWord.seq h) (by decide)

theorem eq_circle_or_interval :
    ∀ w : OpenClosedWord, w.seq.length = 1 → w = circle ∨ w = interval := by
  rintro ⟨_ | ⟨a, _ | ⟨b, l⟩⟩⟩ h <;> simp at h
  match a with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl

theorem mk_singleton_eq (a : Fin 2) :
    (⟨[a]⟩ : OpenClosedWord) = circle ∨ (⟨[a]⟩ : OpenClosedWord) = interval :=
  eq_circle_or_interval _ rfl

theorem eq_mk_replicate_of_forall : ∀ w : OpenClosedWord, (∀ a ∈ w.seq, a = 0) →
    w = ⟨List.replicate w.seq.length 0⟩ := fun _ h =>
  OpenClosedWord.ext (List.eq_replicate_of_mem h)

theorem existsUnique_seq_eq (l : List (Fin 2)) : ∃! w : OpenClosedWord, w.seq = l :=
  ⟨⟨l⟩, rfl, fun _ h => OpenClosedWord.ext h⟩

theorem pictured_objects :
    (⟨[1, 0, 1, 1, 1]⟩ : OpenClosedWord) ≠ ⟨[0, 1, 1, 0, 0]⟩ ∧
      (⟨[1, 0, 1, 1, 1]⟩ : OpenClosedWord).seq.count 1 = 4 ∧
      (⟨[0, 1, 1, 0, 0]⟩ : OpenClosedWord).seq.count 1 = 2 :=
  ⟨fun h => absurd (congrArg OpenClosedWord.seq h) (by decide), rfl, rfl⟩

end OpenClosedWord.SequenceSanity
