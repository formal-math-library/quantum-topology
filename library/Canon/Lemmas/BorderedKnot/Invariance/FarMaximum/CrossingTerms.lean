/-
The terms of a crossing and a maximum away from it.
-/
import Canon.Lemmas.BorderedKnot.CrossingRule
import Canon.Lemmas.BorderedKnot.Invariance.FarMaximum.CrossingStates
import Canon.Lemmas.BorderedKnot.Invariance.FarMaximum.ShortProducts

/-!
# The terms of a crossing and a maximum away from it

The rules of a crossing read only the differences of counts and weights at its two points, which
a maximum away from it keeps.  So a crossing below the maximum puts out the spread of what the
crossing above puts out.  Where two inputs meet at a state without a generator below, the spread
output vanishes.

## Main results

* `BorderedKnot.CapPast.oneTerms_push`, `BorderedKnot.CapPast.twoTerms_push`: spread terms.
* `BorderedKnot.CapPast.vanishes_detour`: terms through a state out of reach.
-/

namespace BorderedKnot

open SliceState SliceAlgebra CrossingLocal DAOperations

attribute [local instance] Classical.propDecidable

variable {m k i d : ℕ} {S : Finset ℕ} {up : Bool}

/-- The upward points below a crossing and a maximum away from it do not depend on their order. -/
theorem maximumPoints_image_swap (hdi : d ≠ i + 1) (S : Finset ℕ) (up : Bool) :
    (maximumPoints d up S).image (Equiv.swap (shiftUp d i) (shiftUp d i + 1)) =
      maximumPoints d up (S.image (Equiv.swap i (i + 1))) := by
  simp only [maximumPoints, Finset.image_insert, Finset.image_image]
  refine congrArg₂ insert ?_ (Finset.image_congr fun t _ => ?_)
  · cases up <;> simp only [Bool.false_eq_true, if_true, if_false, Equiv.swap_apply_def,
      shiftUp] <;> split_ifs <;> omega
  · simp only [Function.comp_apply, Equiv.swap_apply_def, shiftUp]
    split_ifs <;> omega

/-- Differences of counts at a crossing are kept below a maximum away from it. -/
theorem gaps_eq (hdi : d ≠ i + 1) {y y' w w' : Finset ℕ} (hy : MaxPair d y y')
    (hw : MaxPair d w w') :
    gapI (windowAt (shiftUp d i) y) (windowAt (shiftUp d i) w) =
        gapI (windowAt i y') (windowAt i w') ∧
      gapJ (windowAt (shiftUp d i) y) (windowAt (shiftUp d i) w) =
        gapJ (windowAt i y') (windowAt i w') := by
  simp only [gapI, gapJ, atMid_windowAt,
    show ∀ n x, (windowAt n x).above = countFrom x (n + 1) from fun _ _ => rfl]
  rw [← shiftUp_succ hdi]
  exact ⟨hy.countFrom_sub_shiftUp hw i, hy.countFrom_sub_shiftUp hw (i + 1)⟩

namespace CapPast

variable {Y Y' : CrossingState (m + 2) (k + 1) (shiftUp d i)} {u u' : MaxGen m k d}
  {X X' : CrossingState m k i} {z z' : MaxGen m k d}

/-- The states above the two crossings correspond. -/
theorem maxPair (h : CapPast Y u X z) : MaxPair d Y.upper.1 X.upper.1 := by
  rw [h.upper, ← h.above]
  exact maxPair_aboveMaximum u.1 u.2

/-- The states below the two crossings correspond. -/
theorem maxPair_lower (h : CapPast Y u X z) : MaxPair d z.1.1 X.lower.1 :=
  h.below ▸ maxPair_aboveMaximum z.1 z.2

/-- An output weight is spread. -/
theorem outWeight_spread (hdi : d ≠ i + 1) (h : CapPast Y u X z) (h' : CapPast Y' u' X' z')
    (W : ℕ → ℕ) :
    outWeight (shiftUp d i) Y Y' (spreadAt d W) = spreadAt d (outWeight i X X' W) := by
  funext t
  rcases eq_shiftUp_or d t with ht | ht | ⟨s, rfl⟩
  · rw [outWeight, if_neg (by rw [ht]; exact (shiftUp_ne d i).1.symm),
      if_neg (by rw [← shiftUp_succ hdi, ht]; exact (shiftUp_ne d (i + 1)).1.symm),
      spreadAt_end d W (Or.inl ht), spreadAt_end d _ (Or.inl ht)]
  · rw [outWeight, if_neg (by rw [ht]; exact (shiftUp_ne d i).2.symm),
      if_neg (by rw [← shiftUp_succ hdi, ht]; exact (shiftUp_ne d (i + 1)).2.symm),
      spreadAt_end d W (Or.inr ht), spreadAt_end d _ (Or.inr ht)]
  · rw [spreadAt_shiftUp, outWeight, outWeight, ← shiftUp_succ hdi]
    simp only [(shiftUp_injective d).eq_iff, spreadAt_shiftUp, h.corner, h'.corner]

/-- A term below is the spread of the term above. -/
theorem termOut_push (hdi : d ≠ i + 1) (h : CapPast Y u X z) (h' : CapPast Y' u' X' z')
    (e : countFrom u.1.1 d = countFrom u'.1.1 d)
    (hS : (maximumPoints d up S).image (Equiv.swap (shiftUp d i) (shiftUp d i + 1)) =
      maximumPoints d up (S.image (Equiv.swap i (i + 1))))
    (W : ℕ → ℕ) (E : Finset ℕ) :
    castAlgebra hS (termOut (maximumPoints d up S) (shiftUp d i) Y Y' (spreadAt d W)
        (E.image (shiftUp d))) =
      pushTo up z z' (termOut S i X X' W E) := by
  rw [termOut, termOut, pushTo_ofData, if_pos ⟨by rw [h.count hdi, h'.count hdi, e], h.below.symm,
    h'.below.symm⟩, castAlgebra_ofData, h.outWeight_spread hdi h', h.lower, h'.lower]
  congr 2
  rw [Finset.image_image, Finset.image_image]
  refine Finset.image_congr fun t _ => ?_
  simp only [Function.comp_apply, Equiv.swap_apply_def, shiftUp]
  split_ifs <;> omega

/-- Between different counts at the maximum nothing is spread. -/
theorem pushTo_eq_zero (hdi : d ≠ i + 1) (h : CapPast Y u X z) (h' : CapPast Y' u' X' z')
    (e : countFrom u.1.1 d ≠ countFrom u'.1.1 d)
    (a : SliceAlgebra m k (S.image (Equiv.swap i (i + 1)))) : pushTo up z z' a = 0 := by
  refine LinearMap.congr_fun (g := 0) (ext_basisElem fun b => ?_) a
  simp only [pushTo, extend_basisElem, LinearMap.zero_apply, pushed]
  rw [if_neg fun hh => e (by rw [← h.count hdi, ← h'.count hdi]; exact hh.1)]
  rfl

/-- The one-input rule reads the same below and above. -/
theorem hasOne_iff (hdi : d ≠ i + 1) (h : CapPast Y u X z) (h' : CapPast Y' u' X' z')
    (W : ℕ → ℕ) : HasOne Y Y' (spreadAt d W) ↔ HasOne X X' W := by
  obtain ⟨g₁, g₂⟩ := gaps_eq hdi h.maxPair h'.maxPair
  have f₁ := fitsWindow_upper Y'
  have f₂ := fitsWindow_upper X'
  rw [h'.corner] at f₁
  simp only [HasOne, OneInput, g₁, g₂, f₁, f₂, true_and, h.corner, h'.corner,
    ← shiftUp_succ hdi, spreadAt_shiftUp]

/-- The rule that removes a generator reads the same below and above. -/
theorem hasRemoving_iff (hdi : d ≠ i + 1) (h : CapPast Y u X z) (h' : CapPast Y' u' X' z')
    (b : Bool) (W : ℕ → ℕ) :
    HasRemoving b Y Y' (spreadAt d W) ↔ HasRemoving b X X' W := by
  obtain ⟨g₁, g₂⟩ := gaps_eq hdi h.maxPair h'.maxPair
  have f₁ := fitsWindow_upper Y'
  have f₂ := fitsWindow_upper X'
  rw [h'.corner] at f₁
  simp only [HasRemoving, Removing, g₁, g₂, f₁, f₂, true_and, h.corner, h'.corner,
    ← shiftUp_succ hdi, spreadAt_shiftUp]

/-- The two-input rule reads the same below and above. -/
theorem hasTwo_iff (hdi : d ≠ i + 1) (h : CapPast Y u X z) (h' : CapPast Y' u' X' z')
    {v : IdemState (m + 2) (k + 1)} {w : IdemState m k} (hv : MaxPair d v.1 w.1) (W W' : ℕ → ℕ) :
    HasTwo Y v Y' (spreadAt d W) (spreadAt d W') ↔ HasTwo X w X' W W' := by
  obtain ⟨g₁, g₂⟩ := gaps_eq hdi h.maxPair hv
  obtain ⟨g₃, g₄⟩ := gaps_eq hdi hv h'.maxPair
  have f₁ := fitsWindow_upper Y'
  have f₂ := fitsWindow_upper X'
  rw [h'.corner] at f₁
  simp only [HasTwo, TwoInput, g₁, g₂, g₃, g₄, f₁, f₂, true_and, h.corner, h'.corner,
    ← shiftUp_succ hdi, spreadAt_shiftUp]

/-- Terms with one input are spread. -/
theorem oneTerms_push (hdi : d ≠ i + 1) (h : CapPast Y u X z) (h' : CapPast Y' u' X' z')
    (e : countFrom u.1.1 d = countFrom u'.1.1 d)
    (hS : (maximumPoints d up S).image (Equiv.swap (shiftUp d i) (shiftUp d i + 1)) =
      maximumPoints d up (S.image (Equiv.swap i (i + 1))))
    (W : ℕ → ℕ) (J : Finset ℕ) :
    castAlgebra hS (oneTerms (maximumPoints d up S) Y Y' (spreadAt d W) (J.image (shiftUp d))) =
      pushTo up z z' (oneTerms S X X' W J) := by
  have hside : ∀ b, side (shiftUp d i) b = shiftUp d (side i b) := fun b => by
    cases b <;> simp [side, shiftUp_succ hdi]
  simp only [oneTerms, map_add, map_sum, hside, (shiftUp_injective d).mem_finset_image,
    h.hasOne_iff hdi h', h.hasRemoving_iff hdi h',
    apply_ite (castAlgebra hS), apply_ite (pushTo up z z'), map_zero,
    h.termOut_push hdi h' e hS]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun b _ => if_congr Iff.rfl ?_ rfl)
  have hw : SlicePure.raise (shiftUp d (side i b)) (spreadAt d W) =
      spreadAt d (SlicePure.raise (side i b) W) := by
    funext t
    simp only [SlicePure.raise, spreadAt, shiftUp]
    split_ifs <;> omega
  rw [hw, ← Finset.image_erase (shiftUp_injective d), h.termOut_push hdi h' e hS]

/-- Terms with two inputs are spread, through a state with a generator below. -/
theorem twoTerms_push (hdi : d ≠ i + 1) (h : CapPast Y u X z) (h' : CapPast Y' u' X' z')
    (e : countFrom u.1.1 d = countFrom u'.1.1 d)
    (hS : (maximumPoints d up S).image (Equiv.swap (shiftUp d i) (shiftUp d i + 1)) =
      maximumPoints d up (S.image (Equiv.swap i (i + 1))))
    {v : IdemState (m + 2) (k + 1)} {w : IdemState m k} (hv : MaxPair d v.1 w.1) (W W' : ℕ → ℕ)
    (J J' : Finset ℕ) :
    castAlgebra hS (twoTerms (maximumPoints d up S) Y v Y' (spreadAt d W) (spreadAt d W')
        (J.image (shiftUp d)) (J'.image (shiftUp d))) =
      pushTo up z z' (twoTerms S X w X' W W' J J') := by
  have hw : (fun t => spreadAt d W t + spreadAt d W' t) = spreadAt d fun t => W t + W' t := by
    funext t; unfold spreadAt; split_ifs <;> rfl
  simp only [twoTerms, h.hasTwo_iff hdi h' hv, Finset.disjoint_image (shiftUp_injective d),
    ← Finset.image_union, hw, apply_ite (castAlgebra hS), apply_ite (pushTo up z z'), map_zero,
    h.termOut_push hdi h' e hS]

/-- A term with two inputs through a state that no generator below lies over spreads to zero. -/
theorem vanishes_detour (hdi : d ≠ i + 1) (h : CapPast Y u X z) (h' : CapPast Y' u' X' z')
    (e : countFrom u.1.1 d = countFrom u'.1.1 d) {w : IdemState m k} {W W' : ℕ → ℕ}
    (hP : Possible m X.upper.1 w.1 W) (hP' : Possible m w.1 X'.upper.1 W')
    (hc : Close X.upper.1 w.1) (hc' : Close w.1 X'.upper.1) (h2 : HasTwo X w X' W W')
    (hn : ¬ (countFrom w.1 d + 1 ≤ countFrom u.1.1 d ∧
      countFrom u.1.1 d ≤ countFrom w.1 (d - 1) + 1)) :
    Vanishes (m + 2) z.1.1 z'.1.1 (spreadAt d (outWeight i X X' fun t => W t + W' t)) := by
  obtain ⟨hd, hdm⟩ := u.2.1
  have hX : X.corner = .south := h2.1
  have hlow : X.lower = X.upper := Subtype.ext (by
    show Corner.lowerState i X.upper.1 X.corner = _
    rw [hX]
    rfl)
  have hok := outOK_twoInput hP hP' h2
  have hec : countFrom z.1.1 d = countFrom z'.1.1 d := by rw [h.count hdi, h'.count hdi, e]
  have hoI := outWeight_left hok
  have hoJ := outWeight_right hok
  rw [hX] at hoI hoJ
  push_cast at hoI hoJ
  by_cases hb : Borderline (gapI (windowAt i X.upper.1) (windowAt i w.1))
      (gapJ (windowAt i X.upper.1) (windowAt i w.1)) (W i) (W (i + 1))
      (gapI (windowAt i w.1) (windowAt i X'.upper.1))
      (gapJ (windowAt i w.1) (windowAt i X'.upper.1)) (W' i) (W' (i + 1)) X'.corner
  · have hbal := balanced_borderline (hX ▸ fitsWindow_upper X) (fitsWindow_upper X')
      (hP'.balanced i) hb
    rw [← OutOK.window_lower X'] at hbal
    simp only [CrossingLocal.Balanced, gapI, gapJ, atMid_windowAt,
      show ∀ w, (windowAt i w).above = countFrom w (i + 1) from fun _ => rfl, ← hoI, ← hoJ] at hbal
    set O := outWeight i X X' fun t => W t + W' t with hO
    have hge : ∀ t, W t ≤ O t := fun t => by
      by_cases ht : t = i
      · subst ht; omega
      by_cases ht' : t = i + 1
      · subst ht'; omega
      simp [hO, outWeight, ht, ht']
    have hV : ∀ t, |countFrom w.1 t - countFrom X'.lower.1 t| ≤ ((O t - W t : ℕ) : ℤ) := fun t => by
      rw [Nat.cast_sub (hge t)]
      by_cases ht : t = i
      · subst ht; rw [abs_le]; omega
      by_cases ht' : t = i + 1
      · subst ht'; rw [abs_le]; omega
      rw [OutOK.countFrom_lower X' ht ht']
      simpa [hO, outWeight, ht, ht'] using hP'.min_le t
    have hsum : (fun t => W t + (O t - W t)) = O :=
      funext fun t => Nat.add_sub_cancel' (hge t)
    have hmin : ∀ t, |countFrom X.lower.1 t - countFrom w.1 t| ≤ W t := hlow.symm ▸ hP.min_le
    rw [← hsum]
    by_cases hcl : Close w.1 X'.lower.1
    · refine h.maxPair_lower.vanishes_detour hd hdm h'.maxPair_lower hec (hlow.symm ▸ hc) hcl
        X.lower.le w.le (X.lower.card.trans w.card.symm) hmin hV ?_
      rw [h.count hdi]
      exact hn
    · exact h.maxPair_lower.vanishes hd hdm h'.maxPair_lower hec (Vanishes.add_left w.le
        X'.lower.le (w.card.trans X'.lower.card.symm) hmin hV (Or.inl hcl))
  · have hv := h.maxPair.vanishes_detour hd hdm h'.maxPair (by rw [h.upper, h'.upper, e]) hc hc'
      X.upper.le w.le (X.upper.card.trans w.card.symm) hP.min_le hP'.min_le
      (by rw [h.upper]; exact hn)
    rw [← h.lower, ← h'.lower]
    refine vanishes_transfer Y.2.1.1 Y.2.1.2 (fun t ht ht' => ⟨OutOK.countFrom_lower Y ht ht',
      OutOK.countFrom_lower Y' ht ht', le_of_eq ?_⟩) (fun L R hk => ?_) hv
    · rcases eq_shiftUp_or d t with rfl | rfl | ⟨s, rfl⟩
      · simp [spreadAt_end]
      · simp [spreadAt_end]
      · have hs : s ≠ i ∧ s ≠ i + 1 := by
          constructor <;> rintro rfl
          · exact ht rfl
          · exact ht' (shiftUp_succ hdi)
        simp [spreadAt_shiftUp, outWeight, hs.1, hs.2]
    · rw [OutOK.window_lower, OutOK.window_lower, spreadAt_shiftUp, ← shiftUp_succ hdi,
        spreadAt_shiftUp, hoI, hoJ, h.corner, h'.corner, hX]
      rw [← shiftUp_succ hdi, spreadAt_shiftUp, spreadAt_shiftUp] at hk
      push_cast at hk
      obtain ⟨g₁, g₂⟩ := gaps_eq hdi h.maxPair h'.maxPair
      set x := windowAt (shiftUp d i) Y.upper.1
      set y := windowAt (shiftUp d i) Y'.upper.1
      have hfx : FitsWindow .south x := by
        have := fitsWindow_upper Y
        rwa [h.corner, hX] at this
      -- a window with the same differences stands for the middle state
      let v : Window := ⟨(windowAt i w.1).west, (windowAt i w.1).mid, (windowAt i w.1).east,
        (windowAt i w.1).above + (x.above - (windowAt i X.upper.1).above)⟩
      have hmid : x.mid = 0 ∧ (windowAt i X.upper.1).mid = 0 :=
        ⟨hfx, by
          have := fitsWindow_upper X
          rwa [hX] at this⟩
      have k₁ : gapI x v = gapI (windowAt i X.upper.1) (windowAt i w.1) := by
        simp only [gapI, Window.atMid, v]; omega
      have k₂ : gapJ x v = gapJ (windowAt i X.upper.1) (windowAt i w.1) := by
        simp only [gapJ, v]; omega
      have k₃ : gapI v y = gapI (windowAt i w.1) (windowAt i X'.upper.1) := by
        simp only [gapI] at *; omega
      have k₄ : gapJ v y = gapJ (windowAt i w.1) (windowAt i X'.upper.1) := by
        simp only [gapJ] at *; omega
      have b₁ := hP.balanced i
      have b₂ := hP'.balanced i
      simp only [CrossingLocal.Balanced, ← k₁, ← k₂] at b₁
      simp only [CrossingLocal.Balanced, ← k₃, ← k₄] at b₂
      refine dead_twoInput (z := v) (bits_windowAt _ _) (bits_windowAt _ _) hfx b₁ b₂ ?_ ?_ hk
      · obtain ⟨-, -, hT⟩ := h2
        refine ⟨rfl, h'.corner ▸ fitsWindow_upper Y', ?_⟩
        simpa only [k₁, k₂, k₃, k₄] using hT
      · simpa only [k₁, k₂, k₃, k₄] using hb

end CapPast

end BorderedKnot
