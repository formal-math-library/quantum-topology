import Canon.CobordismGeneral.Generation.Proofs.Legs.StraightModel

/-!
# Models of the births of a step

In `j + 2` dimensions a framing of `k` vectors times the last of them by the time before the last
and its predecessors by the times before that.  A profile of critical values along the time before
the last gives a model: the last time is the profile plus the form with all but the last vector
negative.  It is placed in intervals when zero avoids those of the times without a vector, over an
interval of a row the profile less the square of the row is below the window, and in the last two
directions the axis of the profile misses the intervals as in dimension two.

## Main definitions

* `CobordismGeneral.Generation.IsBirthModel`: the conditions on intervals and profile.

## Main results

* `CobordismGeneral.Generation.IsBirthModel.isProfileModel`: such data give profile models.
-/

open Set Matrix Canon Canon.Bordism CobordismLow

noncomputable section

namespace CobordismGeneral.Generation

variable {j kk m : ℕ} {P : Type} [TopologicalSpace P]

/-- The conditions on intervals and profile of a birth of upper index `kk`; nothing is asked
without a colour. -/
structure IsBirthModel (kk : ℕ) {k : Fin (j + 2) → ℕ} (D : MovingGrid P k) (μ : ℝ × P → ℝ)
    (o : Option (Fin m)) : Prop where
  /-- The profile is smooth along fibres. -/
  smooth : IsSmoothAlongFibres μ univ
  /-- Zero lies in no interval of a time without a vector. -/
  untimed : o.isSome → ∀ r : Fin (j + 2), (r : ℕ) + kk < j + 1 → ∀ i s,
    0 ∉ Icc (D.lo r i s) (D.hi r i s)
  /-- Over the intervals of a row the profile less the square of the row is below the window. -/
  row : o.isSome → ∀ r : Fin (j + 2), (r : ℕ) < j → j + 1 ≤ (r : ℕ) + kk → ∀ i s,
    ∀ t ∈ Icc (D.lo r i s) (D.hi r i s), ∀ X ∈ Ioo (D.lo (Fin.last j).castSucc 0 s)
      (D.hi (Fin.last j).castSucc (Fin.last _) s), μ (X, s) ≤ D.lo (Fin.last (j + 1)) 0 s + t ^ 2
  /-- The axis over the box misses the intervals of the time before the last. -/
  first : o.isSome → ∀ s X, X ∈ Ioo (D.lo (Fin.last j).castSucc 0 s)
      (D.hi (Fin.last j).castSucc (Fin.last _) s) →
    μ (X, s) ∈ Ioo (D.lo (Fin.last (j + 1)) 0 s) (D.hi (Fin.last (j + 1)) (Fin.last _) s) →
    ∀ i, X ∉ Icc (D.lo (Fin.last j).castSucc i s) (D.hi (Fin.last j).castSucc i s)
  /-- The critical values over the box miss the intervals of the last time. -/
  last : o.isSome → ∀ s X, X ∈ Ioo (D.lo (Fin.last j).castSucc 0 s)
      (D.hi (Fin.last j).castSucc (Fin.last _) s) →
    μ (X, s) ∈ Ioo (D.lo (Fin.last (j + 1)) 0 s) (D.hi (Fin.last (j + 1)) (Fin.last _) s) →
    deriv (fun x ↦ μ (x, s)) X = 0 →
    ∀ i, μ (X, s) ∉ Icc (D.lo (Fin.last (j + 1)) i s) (D.hi (Fin.last (j + 1)) i s)

variable {k : Fin (j + 2) → ℕ} {D : MovingGrid P k} {μ : ℝ × P → ℝ} {o : Option (Fin m)}
  (B : C(P, FramingSpace kk (j + 2)))

namespace IsBirthModel

variable (h : IsBirthModel kk D μ o)
include h

/-- **The data give profile models.** -/
theorem isProfileModel (h1 : 1 ≤ kk) (h2 : kk ≤ j + 2)
    {F : Coord (j + 2) × P → Fin (j + 2) → Coord (j + 2)} (hF : Continuous F)
    (hF' : ∀ q, LinearIndependent ℝ (F q)) :
    IsProfileModel D (timedRows B) (foldProfile j μ) (modelForm B (kk - 1)) F o where
  smooth := isSmoothAlongFibres_foldProfile h.smooth
  nondeg := modelForm_nondeg B h2 fun e ↦ by omega
  continuousOn_frame := hF.continuousOn
  frame_indep q _ := hF' q
  regular ho q hq r i hi w := by
    let z : Fin kk := ⟨kk - 1, by omega⟩
    have hz : timedRow (B q.2).1 q.1 (Fin.last j) = (B q.2).1 z ⬝ᵥ q.1 :=
      timedRow_apply_row (B q.2).1 q.1 (by simp [z]; omega)
    have hX : (B q.2).1 z ⬝ᵥ q.1 ∈ Ioo (D.lo (Fin.last j).castSucc 0 q.2)
        (D.hi (Fin.last j).castSucc (Fin.last _) q.2) := by
      have := hq (Fin.last j).castSucc
      rwa [profileTimes_castSucc, timedRows_apply, hz] at this
    have hT := hq (Fin.last (j + 1))
    -- on the axis the last time is the profile
    have haxis : frameProjection (B q.2).1 q.1 = q.1 →
        (∀ a : Fin kk, (a : ℕ) < kk - 1 → (B q.2).1 a ⬝ᵥ q.1 = 0) →
        profileTimes (timedRows B) (foldProfile j μ) (modelForm B (kk - 1)) q (Fin.last (j + 1)) =
          μ ((B q.2).1 z ⬝ᵥ q.1, q.2) := fun hw hl ↦ by
      rw [profileTimes_last_of_fixed B h1 hw, Finset.sum_eq_zero, sub_zero]
      intro a _
      split_ifs with ha
      · rw [hl a ha, zero_pow two_ne_zero]
      · rfl
    cases r using Fin.lastCases with
    | last =>
      rcases exists_moving_vector h.smooth B h1 q kk with ⟨v, -, hv⟩ | ⟨hw, hl⟩
      · exact exists_profileDeriv_eq_last hv w
      have hl' := fun (a : Fin kk) ha ↦ hl a a.2 ha
      rw [haxis hw hl'] at hi hT
      obtain ⟨v, -, hv⟩ := exists_framing_values (B q.2) (Pi.single z 1)
      refine exists_profileDeriv_eq_last (u := v) ?_ w
      rw [foldModel_deriv_last h.smooth B h1, hv, Pi.single_eq_same, one_mul, modelBilin_apply, hw,
        sub_self, zero_dotProduct, Finset.sum_eq_zero fun a _ ↦ by
          split_ifs with ha
          · rw [hl' a ha, zero_mul]
          · rfl,
        sub_zero, mul_zero, add_zero]
      exact fun hd ↦ h.last ho q.2 _ hX hT hd i hi
    | cast r =>
      rw [profileTimes_castSucc, timedRows_apply] at hi
      by_cases hr : (r : ℕ) + kk < j + 1
      · rw [timedRow_apply_untimed _ _ hr] at hi
        exact absurd hi (h.untimed ho r.castSucc hr i q.2)
      let l : Fin kk := ⟨r + kk - (j + 1), by omega⟩
      have hrl : (r : ℕ) + kk = j + 1 + l := by simp [l]; omega
      rw [timedRow_apply_row (B q.2).1 q.1 hrl] at hi
      rcases exists_moving_vector h.smooth B h1 q l with ⟨v, hv0, hv⟩ | ⟨hw, hl⟩
      · refine exists_profileDeriv_eq (fun w' ↦ ?_) (fun i' hi' ↦ ?_) hv w
        · obtain ⟨v', -, hv'⟩ := exists_framing_values (B q.2) fun l' : Fin kk ↦
            if hl' : kk ≤ j + 1 + l' then w' ⟨j + 1 + l' - kk, by omega⟩ else 0
          refine ⟨v', fun i' hi' ↦ ?_⟩
          have hi'' : (r : ℕ) ≤ i' := hi'
          rw [timedRows_apply, timedRow_apply_row (B q.2).1 v'
            (i := ⟨i' + kk - (j + 1), by omega⟩) (by simp; omega), hv', dif_pos (by simp; omega)]
          exact congrArg w' (Fin.ext (by simp; omega))
        · have hi'' : (r : ℕ) ≤ i' := hi'
          rw [timedRows_apply, timedRow_apply_row (B q.2).1 v
            (i := ⟨i' + kk - (j + 1), by omega⟩) (by simp; omega)]
          exact hv0 _ (by simp [l]; omega)
      rcases eq_or_lt_of_le (show (r : ℕ) ≤ j by omega) with hrj | hrj
      · obtain rfl : r = Fin.last j := Fin.ext hrj
        rw [show l = z from Fin.ext (by simp [l, z]; omega)] at hi
        rw [haxis hw fun a ha ↦ hl a (by simp [l]; omega) ha] at hT
        exact absurd hi (h.first ho q.2 _ hX hT i)
      · have hb := h.row ho r.castSucc hrj (by simp; omega) i q.2 _ hi _ hX
        have hlo := hT.1
        rw [profileTimes_last_of_fixed B h1 hw] at hlo
        have hsum := Finset.single_le_sum (f := fun a : Fin kk ↦
          if (a : ℕ) < kk - 1 then ((B q.2).1 a ⬝ᵥ q.1) ^ 2 else 0)
          (fun a _ ↦ by split_ifs <;> simp [sq_nonneg]) (Finset.mem_univ l)
        simp only [show (l : ℕ) < kk - 1 by simp [l]; omega, if_true] at hsum
        change _ < μ ((B q.2).1 z ⬝ᵥ q.1, q.2) - _ at hlo
        linarith

end IsBirthModel

end CobordismGeneral.Generation
