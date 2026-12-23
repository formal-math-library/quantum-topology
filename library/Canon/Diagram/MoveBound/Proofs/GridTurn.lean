/-
Turning the columns of a pictured grid diagram by one.
-/
import Canon.Diagram.MoveBound.Proofs.GridExchange
import Canon.Diagram.MoveBound.Proofs.Transfers
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Sweep

/-!
# The moves of a column turn

The first column, put below all others, moves to the right past one column after another.  A
column with no common row costs `n + 1` steps; the two columns sharing a row with it are the
subject of a hypothesis.

* `LowDimensionalTopology.GridPicture.exists_sweep`: the pictures along the sweep.
* `LowDimensionalTopology.GridPicture.transfers_columnTurn`: the cost of the turn.
-/

open Real Set Grid Grid.RoundStair Diagram Diagram.PlaneDiagram

noncomputable section

namespace LowDimensionalTopology.GridPicture

variable {n C B : ℕ} {G G' : Grid.Diagram n} {i : Fin n}

/-- The cost `C` covers the passing of a column that shares a row with the moving one, here the
next or the previous column along the knot. -/
def FlipsWithin (C B : ℕ) (G : Grid.Diagram n) (i : Fin n) : Prop :=
  ∀ (k : ℕ) (q₁ : ℤ) (E E' : PlaneDiagram 1), k + 1 < n → ((G.next ^ q₁) i : ℕ) = k + 1 →
    ((n : ℤ) ∣ q₁ - 1 ∨ (n : ℤ) ∣ q₁ + 1) →
    IsPicture n (sweepColumns G i k) (gridRows G i) (sweepLevel n) E →
    IsPicture n (sweepColumns G i (k + 1)) (gridRows G i) (sweepLevel n) E' →
    E.crossingNumber ≤ B → E'.crossingNumber ≤ B → SimplifiesWithin C B E E'

/-- Every vertical level of the sweep differs from every horizontal one. -/
theorem sweepLevel_ne (n : ℕ) (q p : ℤ) : sweepLevel n (2 * q) ≠ sweepLevel n (2 * p + 1) := by
  rw [sweepLevel_two_mul, sweepLevel_two_mul_add_one]
  split_ifs <;> norm_num

/-- Every picture of the sweep is within the bound. -/
theorem crossingNumber_le_of_sweep (hper : Function.minimalPeriod G.next i = n) {k : ℕ}
    (hk : k < n) {lev : ℤ → ℝ} {E : PlaneDiagram 1}
    (hE : IsPicture n (sweepColumns G i k) (gridRows G i) lev E) (hB : pictureBound n ≤ B) :
    E.crossingNumber ≤ B := by
  have := hE.two_mul_crossingNumber_le fun q q' he =>
    (isCorners_sweep hper hk).sep_fst q q' (by simp [he])
  refine le_trans ?_ hB
  unfold pictureBound
  omega

/-- One step of the sweep past a column in other rows. -/
theorem simplifiesWithin_sweep_succ (hper : Function.minimalPeriod G.next i = n)
    (hi : (i : ℕ) = 0) {k : ℕ} (hk : k + 1 < n) {q₁ : ℤ}
    (hq₁ : ((G.next ^ q₁) i : ℕ) = k + 1) (h₁ : ¬ (n : ℤ) ∣ q₁ - 1) (h₂ : ¬ (n : ℤ) ∣ q₁ + 1)
    {E E' : PlaneDiagram 1}
    (hE : IsPicture n (sweepColumns G i k) (gridRows G i) (sweepLevel n) E)
    (hE' : IsPicture n (sweepColumns G i (k + 1)) (gridRows G i) (sweepLevel n) E')
    (hB : pictureBound n ≤ B) : SimplifiesWithin (n + 1) B E E' := by
  have h₀ : ¬ (n : ℤ) ∣ q₁ := fun e => by
    have h := (Grid.Diagram.zpow_apply_eq_iff G.next i q₁ 0).2 (by simpa [hper] using e)
    rw [h] at hq₁
    simp [hi] at hq₁
  have hadj : IsAdjacent n n (sweepColumns G i k) (gridRows G i) 0 q₁ :=
    { corners := isCorners_sweep hper (by omega)
      eq_fst := by
        simp only [sweepColumns, hq₁, zpow_zero, Equiv.Perm.one_apply, hi, sweepPlace]
        simp; ring
      not_succ := by simpa using h₁
      not_pred := by rw [zero_sub, dvd_neg]; exact h₂ }
  have hc' := isCorners_sweep (G := G) hper (k := k + 1) hk
  obtain ⟨F, hF, i₀⟩ := exists_raised hadj.corners i.pos h₀ hE
  obtain ⟨F', hF', i₁⟩ := exists_raised hc' i.pos h₀ hE'
  have top : raisedLevel n q₁ (2 * q₁) = 2 := by rw [raisedLevel_two_mul, if_pos (by simp)]
  have bot : raisedLevel n q₁ (2 * 0) = -2 := by
    rw [raisedLevel_two_mul, if_neg (by simpa [dvd_neg] using h₀), sweepLevel_two_mul,
      if_pos (dvd_zero _)]
  have hex := hadj.simplifiesWithin_exchange (raisedLevel_add n q₁) (raisedLevel_ne n q₁)
    (by rw [top, bot]; norm_num) ?_ hF
    (by rw [exchange_sweepColumns hper hi hq₁]; exact hF')
    (crossingNumber_le_of_sweep hper (by omega) hF hB) (crossingNumber_le_of_sweep hper hk hF' hB)
  · exact (SimplifiesWithin.of_planeIsotopic (m := 0) i₀
      (crossingNumber_le_of_sweep hper (by omega) hE hB)).trans
      (hex.trans (SimplifiesWithin.of_planeIsotopic (m := 0) i₁.symm
        (crossingNumber_le_of_sweep hper hk hF' hB))) |>.mono (by omega) le_rfl
  -- the ends of the two parts
  rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) -
  · refine Or.inl fun r hr => ?_
    rw [Finset.mem_Icc] at hr
    rw [top, raisedLevel, if_neg]
    · linarith [(sweepLevel_bounds n (2 * 0 + r)).1]
    intro h
    obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := Int.even_or_odd r
    · rw [show 2 * 0 + (s + s) - 2 * u = 2 * (s - u) by ring,
        mul_dvd_mul_iff_left (two_ne_zero' ℤ)] at h
      obtain rfl | rfl | rfl : s = -1 ∨ s = 0 ∨ s = 1 := by omega
      · exact h₂ (by simpa using (dvd_neg.2 h))
      · exact h₀ (by simpa using (dvd_neg.2 h))
      · exact h₁ (by simpa using (dvd_neg.2 h))
    · have := (dvd_mul_right 2 (n : ℤ)).trans h
      omega
  · refine Or.inr fun r hr => ?_
    rw [Finset.mem_Icc] at hr
    rw [bot, raisedLevel]
    split_ifs with h
    · norm_num
    refine lt_of_lt_of_le (by norm_num) ((sweepLevel_bounds n (2 * v + r)).2.1 fun g => ?_)
    obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := Int.even_or_odd r
    · rw [show 2 * v + (s + s) = 2 * (v + s) by ring,
        mul_dvd_mul_iff_left (two_ne_zero' ℤ)] at g
      obtain rfl | rfl | rfl : s = -1 ∨ s = 0 ∨ s = 1 := by omega
      · exact h₁ g
      · exact h₀ (by simpa using g)
      · exact h₂ g
    · have := (dvd_mul_right 2 (n : ℤ)).trans g
      omega

/-- **The sweep.**  The picture of the grid diagram simplifies to that of the moving column at the
place `k` within `k C` steps. -/
theorem exists_sweep (hper : Function.minimalPeriod G.next i = n) (hi : (i : ℕ) = 0)
    (hC : n + 1 ≤ C) (hflip : FlipsWithin C B G i) (hB : pictureBound n ≤ B) {D : PlaneDiagram 1}
    (hD : IsPicture n (gridColumns G i) (gridRows G i) gridLevel D) :
    ∀ k < n, ∃ E, IsPicture n (sweepColumns G i k) (gridRows G i) (sweepLevel n) E ∧
      SimplifiesWithin (k * C) B D E
  | 0, hk => by
    obtain ⟨E, hE⟩ := exists_isPicture (isLoose_of_isCorners (isCorners_sweep hper hk))
      (lev := sweepLevel n) ⟨sweepLevel_add n, fun q p _ => sweepLevel_ne n q p⟩ i.pos
    refine ⟨E, hE, ?_⟩
    rw [sweepColumns_zero] at hE
    have h := isCorners_grid hper
    refine (SimplifiesWithin.of_planeIsotopic (m := 0) (planeIsotopic_of_isDeformable hD hE
      (isDeformable_of_sameOrder h h (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl)
      fun q p hx _ => ?_) ?_).mono (Nat.zero_le _) le_rfl
    · rw [gridLevel_two_mul, gridLevel_two_mul_add_one, sweepLevel_two_mul,
        sweepLevel_two_mul_add_one]
      split_ifs with e <;> try norm_num
      all_goals
        have e' : (G.next ^ q) i = i := by
          simpa using (Grid.Diagram.zpow_apply_eq_iff G.next i q 0).2 (by simpa [hper] using e)
        rcases hx.1 with ⟨g, g'⟩ | ⟨g, g'⟩ <;>
          simp only [gridColumns, Grid.Diagram.cornerX, e', hi, Nat.cast_zero] at g g' <;>
          linarith [Nat.cast_nonneg (α := ℝ) ((G.next ^ p) i : ℕ),
            Nat.cast_nonneg (α := ℝ) ((G.next ^ (p + 1)) i : ℕ)]
    · rw [← sweepColumns_zero] at hD
      exact crossingNumber_le_of_sweep hper hk hD hB
  | k + 1, hk => by
    obtain ⟨E, hE, hs⟩ := exists_sweep hper hi hC hflip hB hD k (by omega)
    obtain ⟨E', hE'⟩ := exists_isPicture (isLoose_of_isCorners (isCorners_sweep hper hk))
      (lev := sweepLevel n) ⟨sweepLevel_add n, fun q p _ => sweepLevel_ne n q p⟩ i.pos
    obtain ⟨q₁, hq₁⟩ := exists_zpow_eq hper ⟨k + 1, hk⟩
    have hq : ((G.next ^ q₁) i : ℕ) = k + 1 := by rw [hq₁]
    refine ⟨E', hE', ?_⟩
    rw [Nat.succ_mul]
    refine hs.trans ?_
    by_cases ha : (n : ℤ) ∣ q₁ - 1 ∨ (n : ℤ) ∣ q₁ + 1
    · exact hflip k q₁ E E' hk hq ha hE hE' (crossingNumber_le_of_sweep hper (by omega) hE hB)
        (crossingNumber_le_of_sweep hper hk hE' hB)
    · rw [not_or] at ha
      exact (simplifiesWithin_sweep_succ hper hi hk hq ha.1 ha.2 hE hE' hB).mono hC le_rfl

/-- **A column turn.**  Moving the first column of a grid diagram of a knot to the far right costs
at most `(n - 1) C` steps. -/
theorem transfers_columnTurn {c : Fin n} (hc : (c : ℕ) = 1)
    (hO : G'.O = G.O * finCycle c) (hX : G'.X = G.X * finCycle c) (hC : n + 1 ≤ C)
    (hB : pictureBound n ≤ B)
    (hflip : ∀ i : Fin n, (i : ℕ) = 0 → Function.minimalPeriod G.next i = n →
      FlipsWithin C B G i) : Transfers ((n - 1) * C) B G G' := by
  intro D hD
  have hn : 2 ≤ n := by omega
  obtain ⟨hper, D₀, hD₀, hiso⟩ := hD.isPicture ⟨0, c.pos⟩
  set i : Fin n := ⟨0, c.pos⟩
  have hB₀ : D₀.crossingNumber ≤ B :=
    (crossingNumber_le_pictureBound ⟨i, hper, hD₀⟩).trans hB
  obtain ⟨E, hE, hs⟩ := exists_sweep hper rfl hC (hflip i rfl hper) hB hD₀ (n - 1) (by omega)
  have hnext : G'.next = (finCycle c)⁻¹ * G.next * finCycle c := by
    simp only [Grid.Diagram.next, hO, hX, mul_inv_rev, mul_assoc]
  have hpow : ∀ q : ℤ, (G'.next ^ q) ((finCycle c).symm i) =
      (finCycle c).symm ((G.next ^ q) i) := fun q => by
    have h := conj_zpow (i := q) (a := (finCycle c)⁻¹) (b := G.next)
    rw [inv_inv, ← hnext] at h
    simp only [h, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  have hper' : Function.minimalPeriod G'.next ((finCycle c).symm i) = n := by
    refine Nat.dvd_antisymm ?_ ?_ <;> rw [← Int.natCast_dvd_natCast]
    · simpa using (Grid.Diagram.zpow_apply_eq_iff G'.next ((finCycle c).symm i) n 0).1 (by
        rw [hpow, hpow, (Grid.Diagram.zpow_apply_eq_iff G.next i n 0).2 (by simp [hper])])
    · have h := (Grid.Diagram.zpow_apply_eq_iff G'.next ((finCycle c).symm i)
        (Function.minimalPeriod G'.next ((finCycle c).symm i)) 0).2 (by simp)
      rw [hpow, hpow, (finCycle c).symm.injective.eq_iff] at h
      simpa [hper] using (Grid.Diagram.zpow_apply_eq_iff G.next i _ 0).1 h
  have hval : ∀ v : Fin n, (((finCycle c).symm v : Fin n) : ℕ) = sweepPlace (n - 1) v := fun v => by
    obtain ⟨w, rfl⟩ := (finCycle c).surjective v
    rw [Equiv.symm_apply_apply, finCycle_apply, Fin.val_add, hc]
    have := w.isLt
    unfold sweepPlace
    rcases Nat.lt_or_ge (w.val + 1) n with g | g
    · rw [Nat.mod_eq_of_lt g]
      rw [if_neg (by omega), if_pos (by omega)]
      omega
    · rw [show w.val + 1 = n by omega, Nat.mod_self, if_pos rfl]
      omega
  have hcol : gridColumns G' ((finCycle c).symm i) = sweepColumns G i (n - 1) := by
    funext q
    simp only [gridColumns, sweepColumns, Grid.Diagram.cornerX, hpow, hval]
  have hrow : gridRows G' ((finCycle c).symm i) = gridRows G i := by
    funext q
    simp only [gridRows, Grid.Diagram.cornerY, hpow, hX, Equiv.Perm.mul_apply,
      Equiv.apply_symm_apply]
  have h' := isCorners_sweep (G := G) hper (k := n - 1) (by omega)
  obtain ⟨D', hD'⟩ := exists_isPicture (isLoose_of_isCorners h') (isLevels_gridLevel n _ _) c.pos
  refine ⟨D', ⟨_, hper', by rwa [hcol, hrow]⟩, ?_⟩
  have hend : E.PlaneIsotopic D' := planeIsotopic_of_isDeformable hE hD'
    (isDeformable_of_sameOrder h' h' (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl) fun q p hx _ => by
      rw [gridLevel_two_mul, gridLevel_two_mul_add_one, sweepLevel_two_mul,
        sweepLevel_two_mul_add_one]
      split_ifs with e <;> try norm_num
      all_goals
        have e' : (G.next ^ q) i = i := by
          simpa using (Grid.Diagram.zpow_apply_eq_iff G.next i q 0).2 (by simpa [hper] using e)
        have key : ∀ r, sweepColumns G i (n - 1) r ≤ sweepColumns G i (n - 1) q := fun r => by
          simp only [sweepColumns, e']
          have := sweepPlace_lt (show n - 1 < n by omega) ((G.next ^ r) i).isLt
          have hi0 : sweepPlace (n - 1) (i : ℕ) = n - 1 := if_pos rfl
          rw [hi0]
          gcongr
          omega
        rcases hx.1 with ⟨g, g'⟩ | ⟨g, g'⟩ <;> linarith [key p, key (p + 1)]
  simpa only [zero_add, add_zero] using
    ((SimplifiesWithin.of_planeIsotopic (m := 0) hiso
      ((crossingNumber_le_pictureBound hD).trans hB)).trans hs).trans
      (SimplifiesWithin.of_planeIsotopic (m := 0) hend
        (crossingNumber_le_of_sweep hper (by omega) hE hB))

end LowDimensionalTopology.GridPicture
