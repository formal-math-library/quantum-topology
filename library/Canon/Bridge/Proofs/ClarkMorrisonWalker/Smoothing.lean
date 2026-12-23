/-
Disoriented smoothings, in the two parts of the library.
-/
import Canon.ClarkMorrisonWalker.Surface
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Surface

/-!
# Disoriented smoothings in both forms

A disoriented smoothing is recorded in `ClarkMorrisonWalker.DisorientedSmoothing` by its sources,
its sinks and a bijection of their sides, and in `Canon.ClarkMorrisonWalker.DisorientedSmoothing` by
its marks, which of them are sinks, and an involution of their sides.  This file reads a smoothing
of the first kind as one of the second kind.

## Main results

* `ClarkMorrisonWalker.DisorientedSmoothing.toOther`;
* `ClarkMorrisonWalker.EndMark.isEntry_eq`: the entries are the same;
* `ClarkMorrisonWalker.eqvGen_intervalStep_iff`: so are the boundary curves.
-/

namespace ClarkMorrisonWalker

open Sum

namespace DisorientedSmoothing

variable (S : DisorientedSmoothing)

/-- The circles as a finite type. -/
@[instance_reducible] noncomputable def circleFintype : Fintype S.Circle := Fintype.ofFinite _

/-- The sources as a finite type. -/
@[instance_reducible] noncomputable def sourceFintype : Fintype S.Source := Fintype.ofFinite _

/-- The sinks as a finite type. -/
@[instance_reducible] noncomputable def sinkFintype : Fintype S.Sink := Fintype.ofFinite _

attribute [local instance] circleFintype sourceFintype sinkFintype

/-- The side at the other end of the interval at a side of a mark. -/
def otherEnd : S.Mark × Bool → S.Mark × Bool
  | (inl s, b) => (inr (S.interval (s, b)).1, (S.interval (s, b)).2)
  | (inr t, b) => (inl (S.interval.symm (t, b)).1, (S.interval.symm (t, b)).2)

theorem otherEnd_otherEnd : Function.Involutive S.otherEnd := by
  rintro ⟨s | t, b⟩ <;> simp [otherEnd]

/-- The smoothing as one recorded by marks and an involution of their sides. -/
noncomputable abbrev toOther : Canon.ClarkMorrisonWalker.DisorientedSmoothing where
  Circle := S.Circle
  Mark := S.Mark
  circleFintype := inferInstance
  circleDecidableEq := Classical.decEq _
  markFintype := inferInstance
  markDecidableEq := Classical.decEq _
  isSink := Sum.isRight
  interval := S.otherEnd_otherEnd.toPerm
  interval_interval := S.otherEnd_otherEnd
  isSink_interval := by rintro ⟨s | t, b⟩ <;> simp [otherEnd]

end DisorientedSmoothing

variable {S T : DisorientedSmoothing} {Z : Type}

/-- A seam enters at the same marks in both forms. -/
theorem EndMark.isEntry_eq (m : EndMark S T) :
    Canon.ClarkMorrisonWalker.isEntry S.toOther T.toOther m = m.isEntry := by
  rcases m with (m | m) | (m | m) <;> rfl

/-- An interval step of the first form is one of the second. -/
theorem IntervalStep.toOther {seamOf : EndMark S T → Z} {p q : BoundaryPiece S T Z}
    (h : IntervalStep seamOf p q) :
    Canon.ClarkMorrisonWalker.IntervalStep (S := S.toOther) (T := T.toOther) seamOf p q := by
  rcases h with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
  · exact ⟨(inl (inl x.1), x.2), rfl, rfl⟩
  · exact ⟨(inr (inl x.1), x.2), rfl, rfl⟩

/-- An interval step of the second form is one of the first, in one of the two directions. -/
theorem intervalStep_or_of_other {seamOf : EndMark S T → Z} {p q : BoundaryPiece S T Z}
    (h : Canon.ClarkMorrisonWalker.IntervalStep (S := S.toOther) (T := T.toOther) seamOf p q) :
    IntervalStep seamOf p q ∨ IntervalStep seamOf q p := by
  obtain ⟨⟨(m | m) | (m | m), b⟩, rfl, rfl⟩ := h
  · exact .inl (.inl ⟨(m, b), rfl, rfl⟩)
  · refine .inr (.inl ⟨S.interval.symm (m, b), rfl, ?_⟩)
    rw [Equiv.apply_symm_apply]
    rfl
  · exact .inl (.inr ⟨(m, b), rfl, rfl⟩)
  · refine .inr (.inr ⟨T.interval.symm (m, b), rfl, ?_⟩)
    rw [Equiv.apply_symm_apply]
    rfl

/-- The boundary curves are the same in both forms. -/
theorem eqvGen_intervalStep_iff {seamOf : EndMark S T → Z} {p q : BoundaryPiece S T Z} :
    Relation.EqvGen (Canon.ClarkMorrisonWalker.IntervalStep (S := S.toOther) (T := T.toOther)
        seamOf) p q ↔ Relation.EqvGen (IntervalStep seamOf) p q := by
  constructor <;> intro h <;> induction h with
  | refl a => exact .refl a
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'
  | rel a b hab => ?_
  · rcases intervalStep_or_of_other hab with h | h
    exacts [.rel _ _ h, .symm _ _ (.rel _ _ h)]
  · exact .rel _ _ hab.toOther

end ClarkMorrisonWalker
