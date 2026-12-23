/-
The cost of a stabilisation next to the X of the split row.
-/
import Canon.Diagram.MoveBound.Proofs.Transfers
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridMoves.KnotClause
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Loop
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.SplitData

/-!
# Transfers along a split next to an X

When the row `j` is split with the new column next to that of the `X` of the row, the picture gets
a jog or a small loop.  If the new column is on the side of the `O` there is a jog in the row.
Otherwise the vertical part at the `X` gets a jog, unless its row is then crossed by the part
itself, and then one first move removes the loop.  So one step suffices.

## Main results

* `LowDimensionalTopology.transfers_of_isSplitAt`
-/

open Diagram Grid Grid.Diagram Grid.RoundStair

namespace LowDimensionalTopology

open GridPicture GridMoves

variable {n B C : ℕ} {G : Grid.Diagram n} {j x : Fin n} {rO rX q : Fin (n + 1)}
  {D : Grid.Diagram (n + 1)} {E E' : PlaneDiagram 1}

/-- The centres met after a number of steps. -/
private theorem grid_eval {m : ℕ} (H : Grid.Diagram m) (i : Fin m) (t : ℕ) :
    gridColumns H i t = 1 / 2 + (((H.next ^ t) i : ℕ) : ℝ) ∧
      gridRows H i t = 1 / 2 + ((H.X ((H.next ^ t) i) : ℕ) : ℝ) := by
  simp [gridColumns, gridRows, cornerX, cornerY, zpow_natCast]

/-- Centres are compared as the numbers of their lines. -/
private theorem centre_lt_iff {u v : ℕ} : 1 / 2 + (u : ℝ) < 1 / 2 + (v : ℝ) ↔ u < v := by
  rw [add_lt_add_iff_left, Nat.cast_lt]

/-- No centre is strictly between neighbouring ones. -/
private theorem not_strictly_of_adjacent {u v : ℕ} (w : ℕ) (h : u + 1 = v ∨ v + 1 = u) :
    ¬ Strictly (1 / 2 + (w : ℝ)) (1 / 2 + (u : ℝ)) (1 / 2 + (v : ℝ)) := by
  simp only [Strictly, centre_lt_iff]
  omega

/-- A further centre is beyond one of two neighbouring ones. -/
private theorem strictly_or_of_adjacent {u v w : ℕ} (h : u + 1 = v ∨ v + 1 = u) (hu : w ≠ u)
    (hv : w ≠ v) :
    Strictly (1 / 2 + (v : ℝ)) (1 / 2 + (u : ℝ)) (1 / 2 + (w : ℝ)) ∨
      Strictly (1 / 2 + (u : ℝ)) (1 / 2 + (v : ℝ)) (1 / 2 + (w : ℝ)) := by
  simp only [Strictly, centre_lt_iff]
  omega

/-- The new rows are neighbours. -/
private theorem adjacent_rows
    (hr : (rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc)) :
    (rO : ℕ) + 1 = rX ∨ (rX : ℕ) + 1 = rO := by
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- The new column is next to that of the `X`. -/
private theorem adjacent_columns (hq : q = x.castSucc ∨ q = x.succ) :
    (q : ℕ) + 1 = q.succAbove x ∨ (q.succAbove x : ℕ) + 1 = q := by
  rcases hq with rfl | rfl <;> simp

/-- Steps before a period are different. -/
private theorem next_pow_ne (hper : Function.minimalPeriod G.next x = n) {t : ℕ} (h0 : 0 < t)
    (ht : t < n) : (G.next ^ t) x ≠ x := fun e => by
  have h : (G.next ^ (t : ℤ)) x = (G.next ^ (0 : ℤ)) x := by simpa using e
  have := Int.eq_zero_of_abs_lt_dvd ((zpow_eq_iff hper _ _).1 h)
    (abs_lt.2 ⟨by omega, by omega⟩)
  omega

/-- The column before that of the `X` is that of the `O`. -/
private theorem next_pow_pred (hx : G.X x = j) (hper : Function.minimalPeriod G.next x = n) :
    G.O ((G.next ^ (n - 1)) x) = j := by
  have hn : n - 1 + 1 = n := by have := x.is_lt; omega
  have h : (G.next ^ ((n : ℕ) : ℤ)) x = (G.next ^ (0 : ℤ)) x :=
    (zpow_eq_iff hper _ _).2 ⟨1, by ring⟩
  rw [zpow_natCast, zpow_zero, Equiv.Perm.one_apply] at h
  rw [← G.X_next, ← Equiv.Perm.mul_apply G.next, ← pow_succ', hn, h, hx]

/-- The new column between those of the `O` and of the `X` makes a jog in the row. -/
private theorem planeIsotopic_of_between
    (hr : (rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc)) (hx : G.X x = j)
    (hD : G.IsSplitAt j rO rX q D) (hper : Function.minimalPeriod G.next x = n)
    (hperD : Function.minimalPeriod D.next (q.succAbove x) = n + 1)
    (hside : Strictly (1 / 2 + ((q : ℕ) : ℝ))
      (1 / 2 + ((q.succAbove (G.O.symm j) : ℕ) : ℝ)) (1 / 2 + ((q.succAbove x : ℕ) : ℝ)))
    (hE : IsPicture n (gridColumns G x) (gridRows G x) gridLevel E)
    (hE' : IsPicture (n + 1) (gridColumns D (q.succAbove x)) (gridRows D (q.succAbove x))
      gridLevel E') : E.PlaneIsotopic E' := by
  obtain ⟨old, last⟩ := split_parts hD hx hper
  have hn2 : 2 ≤ n := by
    by_contra hn
    have := x.is_lt
    obtain rfl : n = 1 := by omega
    exact G.O_ne_X x (Subsingleton.elim _ _)
  have cA : ∀ t : ℕ, t < n → gridColumns D (q.succAbove x) t =
      1 / 2 + ((q.succAbove ((G.next ^ t) x) : ℕ) : ℝ) := fun t ht => by
    rw [(grid_eval _ _ t).1, old t ht]
  have cB : ∀ t : ℕ, t < n → gridRows D (q.succAbove x) t =
      1 / 2 + ((splitRow j rX (G.X ((G.next ^ t) x)) : ℕ) : ℝ) := fun t ht => by
    rw [(grid_eval _ _ t).2, old t ht, hD.2.1]
  have first : gridRows D (q.succAbove x) 0 = 1 / 2 + ((rX : ℕ) : ℝ) := by
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, cB 0 (by omega)]
    simp [hx, splitRow]
  have new : gridColumns D (q.succAbove x) n = 1 / 2 + ((q : ℕ) : ℝ) ∧
      gridRows D (q.succAbove x) n = 1 / 2 + ((rO : ℕ) : ℝ) := by
    rw [(grid_eval _ _ n).1, (grid_eval _ _ n).2, last, hD.2.2.2]
    exact ⟨rfl, rfl⟩
  have hJ : IsJog n ((n + 1 : ℕ) : ℝ) (gridColumns D (q.succAbove x))
      (gridRows D (q.succAbove x)) := by
    refine ⟨hn2, isCorners_grid hperD, ?_, fun r r0 r1 => ?_⟩
    · have ho : (G.next ^ (n - 1)) x = G.O.symm j := by
        rw [Equiv.eq_symm_apply]; exact next_pow_pred hx hper
      rw [new.1, show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, cA _ (by omega),
        show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, cA 0 (by omega), ho, pow_zero,
        Equiv.Perm.one_apply]
      exact hside
    · lift r to ℕ using (by omega) with t
      rw [cB t (by omega), new.2, first]
      exact not_strictly_of_adjacent _ (adjacent_rows hr)
  refine hJ.planeIsotopic (isCorners_grid hper) (fun r r' r0 r1 r0' r1' => ?_)
    (fun r r' r0 r1 r0' r1' => ?_) hE hE' (fun _ _ _ => rfl) ?_
  · lift r to ℕ using r0 with t
    lift r' to ℕ using r0' with t'
    rw [(grid_eval _ _ t).1, (grid_eval _ _ t').1, cA t (by omega), cA t' (by omega),
      centre_lt_iff, centre_lt_iff]
    exact (Fin.strictMono_succAbove q).lt_iff_lt.symm
  · lift r to ℕ using r0 with t
    lift r' to ℕ using r0' with t'
    rw [(grid_eval _ _ t).2, (grid_eval _ _ t').2, cB t (by omega), cB t' (by omega),
      centre_lt_iff, centre_lt_iff]
    exact (strictMono_splitRow (t := rX)
      (by rcases hr with ⟨-, e⟩ | ⟨-, e⟩ <;> simp [e])).lt_iff_lt.symm
  · rw [gridLevel_two_mul_add_one, show 2 * (n : ℤ) - 1 = 2 * (n - 1) + 1 by ring,
      gridLevel_two_mul_add_one]

/-- The new column beyond that of the `X` makes a jog in the column or a loop. -/
private theorem planeIsotopic_or_step_of_beyond
    (hr : (rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc)) (hx : G.X x = j)
    (hq : q = x.castSucc ∨ q = x.succ) (hD : G.IsSplitAt j rO rX q D)
    (hper : ∀ c, Function.minimalPeriod G.next c = n)
    (hperD : ∀ c, Function.minimalPeriod D.next c = n + 1)
    (hside : Strictly (1 / 2 + ((q.succAbove x : ℕ) : ℝ))
      (1 / 2 + ((q.succAbove (G.O.symm j) : ℕ) : ℝ)) (1 / 2 + ((q : ℕ) : ℝ)))
    (hE : IsPicture n (gridColumns G (G.next x)) (gridRows G (G.next x)) gridLevel E)
    (hE' : IsPicture (n + 1) (gridColumns D (q.succAbove (G.next x)))
      (gridRows D (q.succAbove (G.next x))) gridLevel E') :
    E.PlaneIsotopic E' ∨ E.ReidemeisterStep E' := by
  obtain ⟨old, new, last⟩ := split_parts_next hD hx (hper x)
  have hn2 : 2 ≤ n := by
    by_contra hn
    have := x.is_lt
    obtain rfl : n = 1 := by omega
    exact G.O_ne_X x (Subsingleton.elim _ _)
  set a' := gridColumns D (q.succAbove (G.next x)) with ha'
  set b' := gridRows D (q.succAbove (G.next x)) with hb'
  have hshift : ∀ t : ℕ, (G.next ^ t) (G.next x) = (G.next ^ (t + 1)) x := fun t => by
    rw [pow_succ, Equiv.Perm.mul_apply]
  have hxlast : (G.next ^ (n - 1)) (G.next x) = x := by
    rw [hshift, show n - 1 + 1 = n by omega]
    have h : (G.next ^ ((n : ℕ) : ℤ)) x = (G.next ^ (0 : ℤ)) x :=
      (zpow_eq_iff (hper x) _ _).2 ⟨1, by ring⟩
    simpa using h
  have atCol : a' ((n : ℤ) - 1) = 1 / 2 + ((q : ℕ) : ℝ) ∧
      a' n = 1 / 2 + ((q.succAbove x : ℕ) : ℝ) := by
    rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, ha', (grid_eval _ _ _).1,
      (grid_eval _ _ n).1, new, last]
    exact ⟨rfl, rfl⟩
  have atRow : b' ((n : ℤ) - 1) = 1 / 2 + ((rO : ℕ) : ℝ) ∧
      b' n = 1 / 2 + ((rX : ℕ) : ℝ) := by
    rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, hb', (grid_eval _ _ _).2,
      (grid_eval _ _ n).2, new, last, hD.2.2.2, hD.2.1, hx]
    simp [splitRow]
  have outside : ∀ t : ℕ, t + 1 < n → G.X ((G.next ^ t) (G.next x)) ≠ j := fun t ht e => by
    rw [hshift] at e
    exact next_pow_ne (hper x) t.succ_pos ht (G.X.injective (e.trans hx.symm))
  have cA : ∀ t : ℕ, t < n → a' (if (t : ℤ) + 1 = n then (n : ℤ) else t) =
      1 / 2 + ((q.succAbove ((G.next ^ t) (G.next x)) : ℕ) : ℝ) := fun t ht => by
    split_ifs with e
    · rw [atCol.2, show t = n - 1 by omega, hxlast]
    · rw [ha', (grid_eval _ _ t).1, old t (by omega)]
  have cB : ∀ t : ℕ, t < n → b' t =
      1 / 2 + ((splitRow j rO (G.X ((G.next ^ t) (G.next x))) : ℕ) : ℝ) := fun t ht => by
    rcases (by omega : t = n - 1 ∨ t + 1 < n) with rfl | g
    · rw [show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega, atRow.1, hxlast, hx]
      simp [splitRow]
    · rw [hb', (grid_eval _ _ t).2, old t g, hD.2.1]
      simp [splitRow, outside t g]
  have no_col : ∀ r : ℤ, 0 ≤ r → r + 1 < n → ¬ Strictly (a' r) (a' (n - 1)) (a' n) := by
    intro r r0 r1
    lift r to ℕ using r0 with t
    rw [atCol.1, atCol.2, ha', (grid_eval _ _ t).1]
    exact not_strictly_of_adjacent _ (adjacent_columns hq)
  have ha : ∀ r r' : ℤ, 0 ≤ r → r < n → 0 ≤ r' → r' < n →
      (gridColumns G (G.next x) r < gridColumns G (G.next x) r' ↔
        a' (if r + 1 = n then n else r) < a' (if r' + 1 = n then n else r')) := by
    intro r r' r0 r1 r0' r1'
    lift r to ℕ using r0 with t
    lift r' to ℕ using r0' with t'
    rw [(grid_eval _ _ t).1, (grid_eval _ _ t').1, cA t (by omega), cA t' (by omega),
      centre_lt_iff, centre_lt_iff]
    exact (Fin.strictMono_succAbove q).lt_iff_lt.symm
  have hb : ∀ r r' : ℤ, 0 ≤ r → r < n → 0 ≤ r' → r' < n →
      (gridRows G (G.next x) r < gridRows G (G.next x) r' ↔ b' r < b' r') := by
    intro r r' r0 r1 r0' r1'
    lift r to ℕ using r0 with t
    lift r' to ℕ using r0' with t'
    rw [(grid_eval _ _ t).2, (grid_eval _ _ t').2, cB t (by omega), cB t' (by omega),
      centre_lt_iff, centre_lt_iff]
    exact (strictMono_splitRow (t := rO)
      (by rcases hr with ⟨e, -⟩ | ⟨e, -⟩ <;> simp [e])).lt_iff_lt.symm
  have hlev₁ : gridLevel (2 * (n : ℤ)) = gridLevel (2 * n - 2) := by
    rw [gridLevel_two_mul, show 2 * (n : ℤ) - 2 = 2 * (n - 1) by ring, gridLevel_two_mul]
  have hlev₂ : gridLevel (2 * (n : ℤ) + 1) = gridLevel (2 * n - 1) := by
    rw [gridLevel_two_mul_add_one, show 2 * (n : ℤ) - 1 = 2 * (n - 1) + 1 by ring,
      gridLevel_two_mul_add_one]
  have hC : IsCorners (n + 1) ((n + 1 : ℕ) : ℝ) a' b' := isCorners_grid (hperD _)
  -- the row after the part of the split
  have hw : ∀ r : Fin (n + 1), b' 0 = 1 / 2 + ((r : ℕ) : ℝ) → (r : ℕ) ≠ rO ∧ (r : ℕ) ≠ rX := by
    intro r e
    have sep : ∀ s : ℤ, (s = (n : ℤ) - 1 ∨ s = n) → b' 0 ≠ b' s := fun s hs e' => by
      have := Int.eq_zero_of_abs_lt_dvd (hC.sep_snd 0 s (by rw [e', sub_self, abs_zero]; norm_num))
        (abs_lt.2 ⟨by omega, by omega⟩)
      omega
    exact ⟨fun g => sep _ (Or.inl rfl) (by rw [e, atRow.1, g]),
      fun g => sep _ (Or.inr rfl) (by rw [e, atRow.2, g])⟩
  have e0 := cB 0 (by omega)
  rw [Nat.cast_zero] at e0
  obtain ⟨w1, w2⟩ := hw _ e0
  rcases strictly_or_of_adjacent (adjacent_rows hr) w1 w2 with g | g
  · refine Or.inl (IsJogColumn.planeIsotopic ⟨hn2, hC, ?_, no_col⟩ (isCorners_grid (hper _)) ha hb
      hE hE' (fun _ _ _ => rfl) hlev₁ hlev₂)
    rwa [atRow.1, atRow.2, e0]
  · have hL : IsLoop n ((n + 1 : ℕ) : ℝ) a' b' := by
      refine ⟨hn2, hC, ?_, ?_, no_col, fun r r0 r1 => ?_⟩
      · rw [atCol.1, atCol.2, show (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) by omega, ha',
          (grid_eval _ _ (n - 2)).1, old (n - 2) (by omega), hshift,
          show n - 2 + 1 = n - 1 by omega,
          show (G.next ^ (n - 1)) x = G.O.symm j by
            rw [Equiv.eq_symm_apply]; exact next_pow_pred hx (hper x)]
        exact hside
      · rwa [atRow.1, atRow.2, e0]
      · lift r to ℕ using r0 with t
        rw [atRow.1, atRow.2, hb', (grid_eval _ _ t).2]
        exact not_strictly_of_adjacent _ (adjacent_rows hr)
    exact Or.inr (hL.reidemeisterStep (isCorners_grid (hper _)) ha hb hE hE'
      (fun r p => by simp [gridLevel_two_mul, gridLevel_two_mul_add_one]) (fun _ _ _ => rfl)
      hlev₁ hlev₂)

/-- **A split next to an X transfers within one step.** -/
theorem transfers_of_isSplitAt (hB : pictureBound (n + 1) ≤ B)
    (hr : (rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc)) (hx : G.X x = j)
    (hq : q = x.castSucc ∨ q = x.succ) (hD : G.IsSplitAt j rO rX q D) :
    Transfers 1 B G D := fun E₀ hE₀ => by
  obtain ⟨i, hi, -⟩ := id hE₀
  have hper : ∀ c, Function.minimalPeriod G.next c = n := minimalPeriod_eq_of_eq hi
  have hperD : ∀ c, Function.minimalPeriod D.next c = n + 1 :=
    minimalPeriod_of_isStabilization ⟨j, q, rO, rX, hr, hD.1, hD.2.1, hD.2.2.1, hD.2.2.2⟩ hi
  obtain ⟨E', hE'⟩ := exists_isPictured (hperD 0)
  refine ⟨E', hE', ?_⟩
  have bound : E₀.crossingNumber ≤ B ∧ E'.crossingNumber ≤ B :=
    ⟨((crossingNumber_le_pictureBound hE₀).trans (pictureBound_mono n.le_succ)).trans hB,
      (crossingNumber_le_pictureBound hE').trans hB⟩
  have finish : ∀ {F F' : PlaneDiagram 1}, E₀.PlaneIsotopic F → E'.PlaneIsotopic F' →
      F.PlaneIsotopic F' ∨ F.ReidemeisterStep F' → SimplifiesWithin 1 B E₀ E' := by
    intro F F' i₁ i₂ h
    rcases h with h | ⟨P, P', j₁, hmove, j₂⟩
    · exact (SimplifiesWithin.of_planeIsotopic ((i₁.trans h).trans i₂.symm) bound.1).mono
        (Nat.zero_le _) le_rfl
    · exact SimplifiesWithin.of_step ⟨P, P', i₁.trans j₁, hmove, j₂.trans i₂.symm⟩ bound.1 bound.2
  have ho : q.succAbove (G.O.symm j) ≠ q.succAbove x := fun e => G.O_ne_X x (by
    rw [← Fin.succAbove_right_injective e, Equiv.apply_symm_apply]
    rw [Fin.succAbove_right_injective e, hx])
  rcases strictly_or_of_adjacent (adjacent_columns hq)
      (Fin.val_ne_of_ne (Fin.succAbove_ne q (G.O.symm j))) (Fin.val_ne_of_ne ho) with g | g
  · obtain ⟨-, F, hF, i₁⟩ := hE₀.isPicture (G.next x)
    obtain ⟨-, F', hF', i₂⟩ := hE'.isPicture (q.succAbove (G.next x))
    exact finish i₁ i₂ (planeIsotopic_or_step_of_beyond hr hx hq hD hper hperD g.symm hF hF')
  · obtain ⟨-, F, hF, i₁⟩ := hE₀.isPicture x
    obtain ⟨-, F', hF', i₂⟩ := hE'.isPicture (q.succAbove x)
    exact finish i₁ i₂
      (Or.inl (planeIsotopic_of_between hr hx hD (hper x) (hperD _) g.symm hF hF'))

end LowDimensionalTopology
