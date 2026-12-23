import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.Coordinates
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Slot

/-!
# The gaps between intervals

A pair of neighbouring intervals in each direction leaves an open gap, a rectangle of times.
Different gaps are disjoint, their times lie in no interval, and each pair of times in no
interval and in the box lies in one of them.

## Main definitions

* `CobordismProgram.Maxima.gap`: the points over a gap.

## Main results

* `CobordismProgram.Maxima.pairwise_disjoint_gap`, `exists_mem_gap`.
-/

open Set Function Canon Canon.Bordism
open CobordismLow.Sites (IsBetween)
open CobordismGeneral.FramedFunctions (Coords)

noncomputable section

namespace CobordismProgram.Maxima

variable {N m l k₀ : ℕ} {k : Fin 2 → ℕ} {I : IntervalFamily k₀ l} {x : ℝ}
  {s : TopologicalSimplex l}

/-- A time between neighbouring intervals lies in no interval. -/
theorem isBetween_of_mem_Ioo {i : Fin k₀} (hx : x ∈ Ioo (I.hi i.castSucc s) (I.lo i.succ s)) :
    IsBetween I x s := fun j hj ↦ by
  rcases le_or_gt j i.castSucc with h | h
  · exact (hj.2.trans (I.monotone_hi s h)).not_gt hx.1
  · exact ((I.monotone_lo s (Fin.castSucc_lt_iff_succ_le.1 h)).trans hj.1).not_gt hx.2

/-- The gaps of neighbouring intervals are disjoint. -/
theorem eq_of_mem_Ioo {i i' : Fin k₀} (hx : x ∈ Ioo (I.hi i.castSucc s) (I.lo i.succ s))
    (hx' : x ∈ Ioo (I.hi i'.castSucc s) (I.lo i'.succ s)) : i = i' := by
  have key : ∀ {a c : Fin k₀}, x < I.lo a.succ s → I.hi c.castSucc s < x → ¬ a < c :=
    fun {a c} ha hc hac ↦ by
      have h := I.monotone_lo s (show a.succ ≤ c.castSucc from Fin.succ_le_castSucc_iff.2 hac)
      linarith [I.lo_lt_hi c.castSucc s]
  exact le_antisymm (not_lt.1 (key hx'.2 hx.1)) (not_lt.1 (key hx.2 hx'.1))

/-- A time in the box and in no interval lies between two neighbouring intervals. -/
theorem exists_mem_Ioo (h : IsBetween I x s) (hx : x ∈ Ioo (I.lo 0 s) (I.hi (Fin.last k₀) s)) :
    ∃ i : Fin k₀, x ∈ Ioo (I.hi i.castSucc s) (I.lo i.succ s) := by
  classical
  have hne : (Finset.univ.filter fun j ↦ x < I.lo j s).Nonempty :=
    ⟨Fin.last k₀, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      not_le.1 fun hle ↦ h _ ⟨hle, hx.2.le⟩⟩⟩
  set j := (Finset.univ.filter fun j ↦ x < I.lo j s).min' hne with hj
  have hxj : x < I.lo j s := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
  obtain ⟨i, hi⟩ := Fin.exists_succ_eq.2 (show j ≠ 0 from fun e ↦ by
    rw [e] at hxj
    exact lt_asymm hxj hx.1)
  refine ⟨i, ?_, hi ▸ hxj⟩
  have hle : I.lo i.castSucc s ≤ x := not_lt.1 fun hlt ↦ by
    have hmin := Finset.min'_le (Finset.univ.filter fun j ↦ x < I.lo j s) i.castSucc
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)
    rw [← hj, ← hi] at hmin
    exact absurd hmin (not_le.2 Fin.castSucc_lt_succ)
  exact not_le.1 fun hh ↦ h _ ⟨hle, hh⟩

/-- The points with times in the gap of a pair of intervals in each direction. -/
def gap (σ : BordismFamily 2 m k l) (N : ℕ) (c : Fin (k 0) × Fin (k 1)) :
    Set (Coords 2 N × TopologicalSimplex l) :=
  {q | q.1.2 0 ∈ Ioo ((σ.intervals 0).hi c.1.castSucc q.2) ((σ.intervals 0).lo c.1.succ q.2) ∧
    q.1.2 1 ∈ Ioo ((σ.intervals 1).hi c.2.castSucc q.2) ((σ.intervals 1).lo c.2.succ q.2)}

variable {σ : BordismFamily 2 m k l}

/-- A gap is open. -/
theorem isOpen_gap (c : Fin (k 0) × Fin (k 1)) : IsOpen (gap σ N c) :=
  (((isOpen_lt (((σ.intervals 0).continuous_hi _).comp continuous_snd) (by fun_prop)).inter
    (isOpen_lt (by fun_prop) (((σ.intervals 0).continuous_lo _).comp continuous_snd)))).inter
  ((isOpen_lt (((σ.intervals 1).continuous_hi _).comp continuous_snd) (by fun_prop)).inter
    (isOpen_lt (by fun_prop) (((σ.intervals 1).continuous_lo _).comp continuous_snd)))

/-- Different gaps are disjoint. -/
theorem pairwise_disjoint_gap : Pairwise (Disjoint on gap σ N) := fun _ _ hne ↦
  disjoint_left.2 fun _ hq hq' ↦
    hne (Prod.ext (eq_of_mem_Ioo hq.1 hq'.1) (eq_of_mem_Ioo hq.2 hq'.2))

/-- The times of a gap lie in no interval. -/
theorem isBetween_of_mem_gap {c : Fin (k 0) × Fin (k 1)} {q : Coords 2 N × TopologicalSimplex l}
    (hq : q ∈ gap σ N c) (i : Fin 2) : IsBetween (σ.intervals i) (q.1.2 i) q.2 := by
  fin_cases i
  exacts [isBetween_of_mem_Ioo hq.1, isBetween_of_mem_Ioo hq.2]

/-- Times of the box in no interval lie in a gap. -/
theorem exists_mem_gap {q : Coords 2 N × TopologicalSimplex l}
    (hbox : (q.1.2, q.2) ∈ σ.intervals.box)
    (h : ∀ i, IsBetween (σ.intervals i) (q.1.2 i) q.2) : ∃ c, q ∈ gap σ N c := by
  obtain ⟨i, hi⟩ := exists_mem_Ioo (h 0) (hbox 0)
  obtain ⟨j, hj⟩ := exists_mem_Ioo (h 1) (hbox 1)
  exact ⟨(i, j), hi, hj⟩

end CobordismProgram.Maxima
