/-
Framed tangles of the cube of dimension three with more depths.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Cup
import Canon.Lemmas.FurtherTheorems.NormalTangle.Suspension

/-!
# Suspended framed tangles

## Main definitions

* `FieldTheoryResults.FramedCurves.suspends n M`: the framed tangle `M` of dimension three with `n` more
  depths.
-/

open Set HigherBord FurtherTheorems FurtherTheorems.FramedCurves

noncomputable section

namespace FieldTheoryResults.FramedCurves

variable {a b c d e f : List Bool}

/-- A framed tangle in the cube of dimension three with `n` more depths. -/
def suspends : (n : ℕ) → FramedCurves 1 a b → FramedCurves (n + 1) a b
  | 0, M => M
  | n + 1, M => (suspends n M).suspend

variable {L : FramedCurves 1 a b} {M : FramedCurves 1 c d} {N : FramedCurves 1 e f}

theorem isIsotopic_suspends {M N : FramedCurves 1 a b} (h : M.IsIsotopic N) :
    ∀ n, (suspends n M).IsIsotopic (suspends n N)
  | 0 => h
  | n + 1 => (isIsotopic_suspends h n).suspend

theorem isStack_suspends (h : L.IsStack M N) :
    ∀ n, (suspends n L).IsStack (suspends n M) (suspends n N)
  | 0 => h
  | n + 1 => (isStack_suspends h n).suspend

theorem isBeside_suspends (h : L.IsBeside M N) :
    ∀ n, (suspends n L).IsBeside (suspends n M) (suspends n N)
  | 0 => h
  | n + 1 => (isBeside_suspends h n).suspend

theorem isMirror_suspends (h : L.IsMirror M) : ∀ n, (suspends n L).IsMirror (suspends n M)
  | 0 => h
  | n + 1 => (isMirror_suspends h n).suspend

theorem isUpright_suspends (h : L.framing.IsUpright univ) :
    ∀ n, (suspends n L).framing.IsUpright univ
  | 0 => h
  | n + 1 => isUpright_suspend (isUpright_suspends h n)

theorem isCup_suspends (h : L.IsCup) : ∀ n, (suspends n L).IsCup
  | 0 => h
  | n + 1 => (isCup_suspends h n).suspend

theorem isCrossing_suspends (h : L.IsCrossing) : ∀ n, (suspends n L).IsCrossing
  | 0 => h
  | n + 1 => (isCrossing_suspends h n).suspend

theorem suspendFrame_cupFrame {k : ℕ} (s : Bool) (t : ℝ) :
    suspendFrame (cupFrame k s t) = cupFrame (k + 1) s t := by
  refine funext (Fin.cases (cupFrame_castSucc s t 0).symm fun j => ?_)
  change padded _ (cupFrame k s t j) = _
  induction j using Fin.lastCases with
  | last =>
    rw [cupFrame_last, map_smul, map_add, map_smul, map_smul, along, up, padded_single,
      padded_single]
    exact (cupFrame_last s t).symm
  | cast j =>
    rw [cupFrame_castSucc, padded_single]
    exact (cupFrame_castSucc s t j.succ).symm

/-- The suspended cup is the cup of the higher dimension. -/
theorem suspends_cup (s : Bool) : ∀ n, (suspends n (cup 1 s)).carrier = range (cupCurve (n + 1)) ∧
    ∀ t, (suspends n (cup 1 s)).frameAt (cupCurve (n + 1) t) = cupFrame (n + 1) s t
  | 0 => ⟨rfl, cup_frameAt s⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := suspends_cup s n
    have h3 : (suspends n (cup 1 s)).suspend.carrier = range (cupCurve (n + 2)) := by
      ext x
      rw [mem_suspend, h1, mem_range, mem_range, ← exists_and_left]
      refine exists_congr fun t => ?_
      rw [cupCurve, cupCurve, eq_comm (b := x), eq_place_iff, eq_comm (a := place _ _)]
    refine ⟨h3, fun t => ?_⟩
    have hx : cupCurve (n + 2) t ∈ (suspends n (cup 1 s)).suspend.carrier := h3 ▸ mem_range_self t
    show (suspends n (cup 1 s)).suspend.frameAt _ = _
    rw [frameAt_eq _ hx, suspend_frame, ← frameAt_eq, ← suspendFrame_cupFrame, ← h2]
    congr 2
    exact (rest_place _ _ : rest _ (place _ _) = _)

end FieldTheoryResults.FramedCurves
