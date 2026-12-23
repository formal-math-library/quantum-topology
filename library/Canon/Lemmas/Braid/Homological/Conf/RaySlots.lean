import Canon.Lemmas.Braid.Homological.Conf.RayPieces
import Canon.Lemmas.Braid.Homological.Conf.SlotRelations

/-!
# Slots of rays below the standard punctures

Pairwise disjoint pieces, one for each moving point, with branches of the logarithms of the squared
differences, give slots on the configurations of the disc with the standard punctures.  For an
injective choice `J` of punctures the straight rays below the `p_{J k}`, with the coordinates
`Re z - p_{J k}` and the branches `lowerLog`, are `Braid.Config.raySlots J`; their class is the
intersection number with the lifted product of these rays.

## Main definitions and results

* `Braid.Config.slotsOfPieces`, `Braid.Config.raySlots`.
* `Braid.Config.lowerSep`: the branch `2 lowerLog (w - z)`.
-/

open Complex Set Metric Function

namespace Braid

open LKCover

namespace Config

variable {n m : ℕ}

/-- A branch of the logarithm of `(z - w) ^ 2` on the pairs of points of `A` and `B`. -/
def IsSepBranch (A B : Set ℂ) (T : ℂ → ℂ → ℂ) : Prop :=
  ContinuousOn (fun q : ℂ × ℂ => T q.1 q.2) (A ×ˢ B) ∧
    ∀ z ∈ A, ∀ w ∈ B, exp (T z w) = (z - w) ^ 2

/-- The branch `2 lowerLog (w - z)`. -/
noncomputable def lowerSep (z w : ℂ) : ℂ :=
  2 * lowerLog (w - z)

/-- It is a branch on two sets whose points have different real parts. -/
theorem isSepBranch_lowerSep {A B : Set ℂ} (h : ∀ z ∈ A, ∀ w ∈ B, w.re ≠ z.re) :
    IsSepBranch A B lowerSep := by
  refine ⟨fun q hq => ?_, fun z hz w hw => ?_⟩
  · refine (continuousAt_const.mul ?_).continuousWithinAt
    exact ContinuousAt.comp (g := lowerLog) (f := fun q : ℂ × ℂ => q.2 - q.1)
      (continuousAt_lowerLog fun hh => h _ hq.1 _ hq.2 (by
        rw [sub_re] at hh
        linarith [hh.1])) (by fun_prop)
  · rw [lowerSep, two_mul, exp_add, exp_lowerLog (sub_ne_zero.2 fun e => h z hz w hw (by rw [e]))]
    ring

/-- A branch on two sets restricts to smaller ones. -/
theorem IsSepBranch.mono {A B A' B' : Set ℂ} {T : ℂ → ℂ → ℂ} (h : IsSepBranch A B T) (hA : A' ⊆ A)
    (hB : B' ⊆ B) : IsSepBranch A' B' T :=
  ⟨h.1.mono (prod_mono hA hB), fun z hz w hw => h.2 z (hA hz) w (hB hw)⟩

/-- The slots of disjoint pieces with branches at the pairs. -/
noncomputable def slotsOfPieces (L : Fin m → Piece n)
    (hd : Pairwise (Function.onFun Disjoint fun k => (L k).region))
    (T : Fin m → Fin m → ℂ → ℂ → ℂ)
    (hT : ∀ k l, k < l → IsSepBranch (L k).region (L l).region (T k l)) :
    PlanarSlots (standardPunctures n) m where
  region k := (L k).region
  isOpen_region k := (L k).isOpen_region
  disjoint_region := hd
  height k := (L k).height
  continuousOn_height k := (L k).continuous_height.continuousOn
  isClosed_zero k := (L k).isClosed_zero
  prodLog _ := rayLog n
  continuousOn_prodLog k := continuousOn_rayLog.mono fun _ h => (L k).region_subset h.1
  exp_prodLog k _ hz _ := exp_rayLog ((L k).region_subset hz)
  sepLog := T
  continuousOn_sepLog k l h := (hT k l h).1
  exp_sepLog k l h := (hT k l h).2

/-- The slots of pieces restrict others when the pieces are smaller inside the disc and the
branches at the pairs agree. -/
theorem restricts_slotsOfPieces {L L' : Fin m → Piece n} {hd hd'}
    {T T' : Fin m → Fin m → ℂ → ℂ → ℂ} {hT hT'}
    (hs : ∀ k z, ‖z‖ ≤ 1 → z ∉ punctures (standardPunctures n) → z ∈ (L' k).region →
      z ∈ (L k).region)
    (hTT : ∀ k l, k < l → ∀ z ∈ (L' k).region, ∀ w ∈ (L' l).region, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 →
      T' k l z w = T k l z w) :
    PlanarSlots.Restricts (slotsOfPieces L' hd' T' hT') (slotsOfPieces L hd T hT) where
  slot_subset k z hz := hs k _ (mem_closedBall_zero_iff.1 z.1.2) z.2 hz
  prodLog_eq _ _ _ := rfl
  sepLog_eq k l h z hz w hw := hTT k l h _ hz _ hw (mem_closedBall_zero_iff.1 z.1.2)
    (mem_closedBall_zero_iff.1 w.1.2)

/-- The strips below different punctures are disjoint, and their points have different real
parts. -/
theorem re_ne_of_mem_stripPiece {a b : Fin n} (h : a ≠ b) {z w : ℂ}
    (hz : z ∈ (stripPiece a).region) (hw : w ∈ (stripPiece b).region) : w.re ≠ z.re := by
  intro e
  have h1 := hz.2
  have h2 := hw.2
  rw [e] at h2
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hab : 1 ≤ |((b : ℕ) : ℝ) - (a : ℕ)| := by
    have h3 : (1 : ℤ) ≤ |((b : ℕ) : ℤ) - (a : ℕ)| :=
      Int.one_le_abs (sub_ne_zero.2 fun e => h (Fin.ext (by exact_mod_cast e.symm)))
    exact_mod_cast h3
  have e2 : |standardCoord n b - standardCoord n a| * ((n : ℝ) + 1) =
      2 * |((b : ℕ) : ℝ) - (a : ℕ)| := by
    rw [standardCoord, standardCoord, ← sub_div, abs_div, abs_of_pos hn,
      div_mul_cancel₀ _ hn.ne', show 2 * ((b : ℕ) : ℝ) + 1 - n - (2 * ((a : ℕ) : ℝ) + 1 - n) =
      2 * (((b : ℕ) : ℝ) - (a : ℕ)) by ring, abs_mul, abs_two]
  have h4 := abs_sub_le (standardCoord n b) z.re (standardCoord n a)
  rw [abs_sub_comm (standardCoord n b) z.re] at h4
  nlinarith [mul_le_mul_of_nonneg_right h4 hn.le]

/-- Two strips below different punctures are disjoint. -/
theorem disjoint_stripPiece {a b : Fin n} (h : a ≠ b) :
    Disjoint (stripPiece a).region (stripPiece b).region :=
  Set.disjoint_left.2 fun _ ha hb => re_ne_of_mem_stripPiece h ha hb rfl

/-- **The straight rays below the punctures `J k`**, with the coordinates `Re z - p_{J k}` and the
branches `lowerLog`. -/
noncomputable def raySlots (J : Fin m → Fin n) (hJ : Injective J) :
    PlanarSlots (standardPunctures n) m :=
  slotsOfPieces (fun k => stripPiece (J k)) (fun _ _ h => disjoint_stripPiece (hJ.ne h))
    (fun _ _ => lowerSep) fun _ _ h => isSepBranch_lowerSep fun _ hz _ hw =>
      re_ne_of_mem_stripPiece (hJ.ne h.ne) hz hw

end Config

end Braid
