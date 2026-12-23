/-
The polynomial bound for the unknot from a drawing, a first sheet, windows, batches and an end.
-/
import Canon.Diagram.MoveBound.Proofs.FirstState
import Canon.Diagram.MoveBound.Proofs.UnknotBound

/-!
# The unknot bound from the results on grids

With pictures of grid diagrams in place, what is left of the sequence of the theorem is a drawing
of the given diagram on a small grid, the cost of a stabilisation, a sheet on the first rim, the
absence of windows, batches and the end game.

## Main results

* `LowDimensionalTopology.exists_steps_isTrivial_of_grid`.
-/

open Diagram Diagram.PlaneDiagram

namespace LowDimensionalTopology

open Matching GridPicture

/-- The rim of a pictured state is that of a knot. -/
theorem GridState.isKnot {n : ℕ} (s : GridState IsPictured n) : s.rim.IsKnot := by
  obtain ⟨i, hper, -⟩ := s.pictured
  exact s.isRimOf.isKnot hper

/-- The pictures of states stay within the bound. -/
theorem GridState.crossingNumber_le {c n : ℕ} (hn : n ≤ 8 * c) (s : GridState IsPictured n) :
    s.picture.crossingNumber ≤ pictureBound (8 * c) :=
  (crossingNumber_le_pictureBound s.pictured).trans (pictureBound_mono hn)

/-- **The sequence from the results on grids.** -/
theorem exists_steps_isTrivial_of_grid {c : ℕ} {D : PlaneDiagram 1} (hc : D.crossingNumber = c)
    (hdraw : 1 ≤ c → ∃ (n : ℕ) (G : Grid.Diagram n) (D₀ : PlaneDiagram 1), D.PlaneIsotopic D₀ ∧
      IsPictured G D₀ ∧ n ≤ 4 * c ∧ (GridTilt.crossings G).card ≤ c ∧
      c ≤ (GridTilt.caps G).card)
    (hstab : ∀ {m : ℕ} {H : Grid.Diagram m} {H' : Grid.Diagram (m + 1)}, m < 8 * c →
      (∀ a b, H.next.SameCycle a b) → H.IsStabilization H' →
      Transfers (10 ^ 12 * c ^ 4) (pictureBound (8 * c)) H H')
    (hsheet : ∀ {N : ℕ} [NeZero N] {H : Grid.Diagram N} {R : Rim N} {D' : PlaneDiagram 1},
      3 ≤ N → N ≤ 8 * c → R.IsRimOf H → GridJoin.twist H R = 0 → IsPictured H D' →
      SimplifiesWithin (8 * c * (10 ^ 12 * c ^ 4)) (pictureBound (8 * c)) D D' →
      ∃ S : Sheet R, S.IsSpherical ∧ S.IsConnected ∧ S.weight ≤ 2 ^ (600 * N ^ 2))
    (hwindow : ∀ {n : ℕ} [NeZero n] (s : GridState IsPictured n), s.sheet.IsTight →
      ∀ x, ¬ IsWindow s.sheet.pointTurn s.sheet.polyTurn s.sheet.IsGood (windowRadius n) x)
    (hbatch : ∀ {n : ℕ} [NeZero n] (s : GridState IsPictured n), n ≤ 8 * c → s.sheet.IsTight →
      ∀ (m : ℕ) (a : ℕ → Fin n × ℤ), 2 ≤ m →
        (∀ i < m, a i ∈ s.sheet.pts ∧ s.sheet.valence (a i) < 4 ∧
          ∀ k, s.sheet.IsBigon k (.inl (a i)) ↔ s.sheet.IsBigon k (.inl (a 0))) →
        (∀ i, i + 1 < m → s.sheet.IsTwin (a i) (a (i + 1))) →
        ∃ s' : GridState IsPictured n,
          SimplifiesWithin (40 * n ^ 3) (pictureBound (8 * c)) s.picture s'.picture ∧
          s'.sheet.weight ≤ s.sheet.weight ∧ m ≤ s.sheet.weight - s'.sheet.weight)
    (hend : ∀ {n : ℕ} (s : GridState IsPictured n), n ≤ 8 * c →
      s.sheet.weight ≤ endThreshold n → ∃ D' : PlaneDiagram 1,
        SimplifiesWithin (40 * n ^ 3 * (3 * (endThreshold n + n))) (pictureBound (8 * c))
          s.picture D' ∧ D'.IsTrivial) :
    ∃ m ≤ (236 * c) ^ 11, ∃ E : Fin (m + 1) → PlaneDiagram 1, E 0 = D ∧
      (∀ j : Fin m, (E j.castSucc).ReidemeisterStep (E j.succ)) ∧ (E (Fin.last m)).IsTrivial ∧
      ∀ j, (E j).crossingNumber ≤ (7 * c) ^ 2 := by
  rcases Nat.eq_zero_or_pos c with rfl | hpos
  · exact exists_steps_isTrivial_of_pieces (Pictured := IsPictured) hc fun h => by omega
  have hB : pictureBound (8 * c) ≤ (7 * c) ^ 2 := pictureBound_le hpos le_rfl
  have hI : 8 * c * (10 ^ 12 * c ^ 4) ≤ 10 ^ 20 * c ^ 11 :=
    calc 8 * c * (10 ^ 12 * c ^ 4) = 8 * 10 ^ 12 * c ^ 5 := by ring
      _ ≤ 10 ^ 20 * c ^ 11 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hpos (by norm_num))
  obtain ⟨n, G, D₀, hiso, hpic, hn, hX, hcaps⟩ := hdraw hpos
  rcases exists_first_of_grid (C := 10 ^ 12 * c ^ 4) (W := fun N => 2 ^ (600 * N ^ 2)) hiso hpic hn
      hX hcaps hstab hsheet with ⟨D', hs, htriv⟩ | ⟨N, hN, hN', s₀, hs₀, hw₀⟩
  · refine (hs.mono ?_ hB).exists_steps_isTrivial htriv
    refine hI.trans ?_
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (by norm_num)
  · refine exists_steps_isTrivial_of_pieces (Pictured := IsPictured) hc fun _ =>
      ⟨N, pictureBound (8 * c), hN, hN', hB, ⟨s₀, hs₀.mono hI le_rfl, hw₀⟩, GridState.isKnot,
        fun s => s.crossingNumber_le hN', fun s => hwindow s, fun s => hbatch s hN',
        fun s => hend s hN'⟩

end LowDimensionalTopology
