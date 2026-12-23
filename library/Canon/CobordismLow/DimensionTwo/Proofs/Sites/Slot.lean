import Canon.CobordismLow.Structured.Proofs.Cuts.Placed
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TimePullback
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The slot of a time among intervals

A member of a family of bordisms does not submerse onto the times at a critical point, so no time
of such a point lies in an interval of the grid.  Such a time has a slot: the monotone map to
`Fin 2` which sends the intervals below it to zero and those above it to one.  The slot commutes
with reindexing and is locally constant in families of times between the intervals, so the levels
of a class of bordisms with given critical points split over the slots.

## Main definitions

* `CobordismLow.Sites.IsBetween I x s`: the time lies in no interval.
* `CobordismLow.Sites.slot I x s`: its slot.

## Main results

* `CobordismLow.Sites.slot_reindex`, `slot_of_isPullback`: slots are natural.
* `CobordismLow.Sites.isLocallyConstant_slot`: slots are locally constant.
* `CobordismLow.Sites.isBetween_of_not_surjects`: times of critical points lie between intervals.
-/

open CategoryTheory Set Canon Canon.Bordism

namespace CobordismLow.Sites

variable {n m : ℕ} {k k' l l' : ℕ}

/-- A time lies in no interval of a family of intervals at a parameter. -/
def IsBetween (I : IntervalFamily k l) (x : ℝ) (s : Canon.TopologicalSimplex l) : Prop :=
  ∀ j, x ∉ Icc (I.lo j s) (I.hi j s)

/-- The slot of a time: the intervals to its right go to one, the others to zero. -/
noncomputable def slot (I : IntervalFamily k l) (x : ℝ) (s : Canon.TopologicalSimplex l) :
    Fin (k + 1) →o Fin 2 where
  toFun j := if x < I.lo j s then 1 else 0
  monotone' i j hij := by
    by_cases h : x < I.lo i s
    · simp [h, h.trans_le (I.monotone_lo s hij)]
    · simp [h]

variable {I : IntervalFamily k l} {x : ℝ} {s : Canon.TopologicalSimplex l}

/-- An interval goes to one when it starts after the time. -/
theorem slot_eq_one_iff (j : Fin (k + 1)) : slot I x s j = 1 ↔ x < I.lo j s := by
  change (if x < I.lo j s then (1 : Fin 2) else 0) = 1 ↔ _
  split_ifs with h <;> simp [h]

/-- An interval goes to zero when it does not start after the time. -/
theorem slot_eq_zero_iff (j : Fin (k + 1)) : slot I x s j = 0 ↔ I.lo j s ≤ x := by
  change (if x < I.lo j s then (1 : Fin 2) else 0) = 0 ↔ _
  split_ifs with h <;> simp [h, not_le, not_lt.1]

/-- Between the intervals an interval goes to zero when it ends before the time. -/
theorem IsBetween.slot_eq_zero_iff (h : IsBetween I x s) (j : Fin (k + 1)) :
    slot I x s j = 0 ↔ I.hi j s < x := by
  rw [Sites.slot_eq_zero_iff]
  exact ⟨fun hl ↦ not_le.1 fun hh ↦ h j ⟨hl, hh⟩, fun hh ↦ ((I.lo_lt_hi j s).trans hh).le⟩

/-- Between the intervals a time lies in the span exactly when the first interval is before it and
the last one after it. -/
theorem IsBetween.mem_Ioo_iff (h : IsBetween I x s) :
    x ∈ Ioo (I.lo 0 s) (I.hi (Fin.last k) s) ↔
      slot I x s 0 = 0 ∧ slot I x s (Fin.last k) = 1 := by
  rw [h.slot_eq_zero_iff, slot_eq_one_iff]
  refine ⟨fun hx ↦ ⟨not_le.1 fun hh ↦ h 0 ⟨hx.1.le, hh⟩, not_le.1 fun hh ↦ h _ ⟨hh, hx.2.le⟩⟩,
    fun hx ↦ ⟨(I.lo_lt_hi 0 s).trans hx.1, hx.2.trans (I.lo_lt_hi _ s)⟩⟩

/-- Slots are natural in pullbacks of families of intervals. -/
theorem slot_of_isPullback {I' : IntervalFamily k' l'}
    {u : Canon.TopologicalSimplex l' → Canon.TopologicalSimplex l}
    {θ : Fin (k' + 1) →o Fin (k + 1)} (hθ : Cuts.IsPullback I I' u θ) (x : ℝ)
    (s' : Canon.TopologicalSimplex l') : slot I' x s' = (slot I x (u s')).comp θ :=
  OrderHom.ext _ _ (funext fun j ↦ by
    change (if x < I'.lo j s' then (1 : Fin 2) else 0) = if x < I.lo (θ j) (u s') then 1 else 0
    rw [(hθ j s').1])

/-- Slots commute with reindexing. -/
theorem slot_reindex {a b : SimplexCategory} (I : IntervalFamily k b.len)
    (g : Fin (k' + 1) →o Fin (k + 1)) (f : a ⟶ b) (x : ℝ) (s : Canon.TopologicalSimplex a.len) :
    slot (I.reindex g f) x s = (slot I x (Canon.TopologicalSimplex.map f s)).comp g :=
  slot_of_isPullback (Cuts.isPullback_reindex I g f) x s

/-- In a family of times between the intervals the slot is locally constant. -/
theorem isLocallyConstant_slot {X : Type*} [TopologicalSpace X] {x : X → ℝ}
    {s : X → Canon.TopologicalSimplex l} (hx : Continuous x) (hs : Continuous s)
    (h : ∀ q, IsBetween I (x q) (s q)) : IsLocallyConstant fun q ↦ slot I (x q) (s q) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun q ↦ ?_
  have key : ∀ j, ∀ᶠ q' in nhds q, slot I (x q') (s q') j = slot I (x q) (s q) j := by
    intro j
    rcases Fin.exists_fin_two.1 ⟨_, (rfl : slot I (x q) (s q) j = _)⟩ with h₀ | h₁
    · rw [h₀]
      filter_upwards [(((I.continuous_hi j).comp hs).continuousAt).eventually_lt hx.continuousAt
        (((h q).slot_eq_zero_iff j).1 h₀)] with q' hq'
      exact ((h q').slot_eq_zero_iff j).2 hq'
    · rw [h₁]
      filter_upwards [(hx.continuousAt).eventually_lt ((I.continuous_lo j).comp hs).continuousAt
        ((slot_eq_one_iff j).1 h₁)] with q' hq'
      exact (slot_eq_one_iff j).2 hq'
  filter_upwards [Filter.eventually_all.2 key] with q' hq'
  exact OrderHom.ext _ _ (funext hq')

/-- At a point where a member does not submerse onto the times from a direction on, the times in
that direction and the directions before it lie between the intervals. -/
theorem isBetween_of_not_surjects {k : Fin n → ℕ} {a : SimplexCategory}
    {σ : BordismFamily n m k a.len} {p : Point n a.len} (hp : p ∈ σ.total) {i i₀ : Fin n}
    (hi : i ≤ i₀) (h : ¬ SurjectsOntoTimesFrom (verticalTangent σ.total p) i₀) :
    IsBetween (σ.intervals i) (p.1.2 i) p.2 := fun j hj ↦ h fun w ↦ by
  obtain ⟨e, he, hew⟩ := σ.isBordismFamily_total.submersive p hp i j hj w
  exact ⟨e, he, fun j hj ↦ hew j (hi.trans hj)⟩

end CobordismLow.Sites
