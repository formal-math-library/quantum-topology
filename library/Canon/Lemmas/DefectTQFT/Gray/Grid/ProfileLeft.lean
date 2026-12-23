import Canon.Lemmas.DefectTQFT.Gray.Grid.Profile

/-!
# Separating a converging profile from surfaces before it

Turning the line round exchanges the surfaces before and after a block, so the maps which separate
a step from surfaces after it give those which separate it from surfaces before it.

## Main results

* `DefectTQFT.IsSplit.reflect`: turning a splitting map round.
* `DefectTQFT.exists_profile_straightening_left`.
-/

open Set

namespace DefectTQFT

/-- Turning the line round reverses the indices of evenly spaced positions. -/
theorem one_sub_spot {N i : ℕ} (h : i < N) : 1 - spot N i = spot N (N - 1 - i : ℕ) := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have e : ((N - 1 - i : ℕ) : ℝ) = N - 1 - i := by
    rw [Nat.cast_sub (by lia), Nat.cast_sub (by lia), Nat.cast_one]
  simp only [spot, e]
  field_simp
  ring

/-- Turning the line round exchanges the two parts of a converging profile. -/
theorem one_sub_convergeSpot (p : ℝ) {K m R i : ℕ} (h : i < K + m + R) :
    1 - convergeSpot p K m (K + m + R) i =
      convergeSpot p R m (K + m + R) (K + m + R - 1 - i) := by
  have e : K + m + R - m + 1 = K + R + 1 := by lia
  have hc : convergeIndex K m i < K + R + 1 := by
    simp only [convergeIndex]; split_ifs <;> lia
  have hσ : K + R + 1 - 1 - convergeIndex K m i = convergeIndex R m (K + m + R - 1 - i) := by
    simp only [convergeIndex]; split_ifs <;> lia
  simp only [convergeSpot, e, ← one_sub_spot h, ← hσ, ← one_sub_spot hc, converge]
  ring

/-- A splitting map turned round splits in the other order. -/
theorem IsSplit.reflect {n₁ n₂ : ℕ} {lo hi c₁ w₁ c₂ w₂ : ℝ} {J : ℝ → ℝ}
    (h : IsSplit n₁ n₂ lo hi c₁ w₁ c₂ w₂ J) :
    IsSplit n₂ n₁ lo hi (lo + hi - c₂ - w₂) w₂ (lo + hi - c₁ - w₁) w₁
      fun x => lo + hi - J (1 - x) where
  piecewiseAffine := (IsPiecewiseAffine.const (lo + hi)).sub
    (h.piecewiseAffine.comp ((IsPiecewiseAffine.const (1 : ℝ)).sub IsPiecewiseAffine.id))
  strictMono _ _ hxy := sub_lt_sub_left (h.strictMono (sub_lt_sub_left hxy 1)) _
  of_le x hx := by
    rw [h.of_ge _ (by linarith)]
    ring
  of_ge x hx := by
    rw [h.of_le _ (by linarith)]
    ring
  first i hi := by
    rw [one_sub_spot (by lia : i < n₂ + n₁),
      show n₂ + n₁ - 1 - i = n₁ + (n₂ - 1 - i) by lia, Nat.add_comm n₂ n₁,
      h.second _ (by lia), ← one_sub_spot hi]
    ring
  second r hr := by
    rw [one_sub_spot (by lia : n₂ + r < n₂ + n₁), show n₂ + n₁ - 1 - (n₂ + r) = n₁ - 1 - r by lia,
      Nat.add_comm n₂ n₁, h.first _ (by lia), ← one_sub_spot hr]
    ring

/-- A step is separated from `n₁` further surfaces before it: there is a piecewise affine map,
increasing along every line, which follows the converging of the blocks, carries the point where
they meet to that point, and is `J` before the time `0` and `J'` after the time `1`. -/
theorem exists_profile_straightening_left {n₁ K R m m' : ℕ} {lo hi c₁ w₁ c₂ w₂ : ℝ}
    (hlo : lo ≤ c₂) (hmid : c₂ + w₂ ≤ c₁) (hhi : c₁ + w₁ ≤ hi) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    {J J' : ℝ → ℝ} (hJ : IsSplit n₁ (K + m + R) lo hi c₁ w₁ c₂ w₂ J)
    (hJ' : IsSplit n₁ (K + m' + R) lo hi c₁ w₁ c₂ w₂ J') :
    ∃ F : ℝ × ℝ → ℝ, IsPiecewiseAffine F ∧ (∀ t, StrictMono fun x => F (x, t)) ∧
      (∀ t, ∀ x ≤ 0, F (x, t) = x + lo) ∧ (∀ t x, 1 ≤ x → F (x, t) = x - 1 + hi) ∧
      (∀ t ≤ 0, ∀ x, F (x, t) = J x) ∧ (∀ t, 1 ≤ t → ∀ x, F (x, t) = J' x) ∧
      (∀ t ≤ 1 / 2, ∀ i < n₁ + (K + m + R),
        F (convergeSpot (meetShare t) (n₁ + K) m (n₁ + (K + m + R)) i, t) =
          bands c₁ w₁ c₂ w₂ n₁ (fun r => spot n₁ r)
            (convergeSpot (meetShare t) K m (K + m + R)) i) ∧
      (∀ t, 1 / 2 ≤ t → ∀ i < n₁ + (K + m' + R),
        F (convergeSpot (meetShare t) (n₁ + K) m' (n₁ + (K + m' + R)) i, t) =
          bands c₁ w₁ c₂ w₂ n₁ (fun r => spot n₁ r)
            (convergeSpot (meetShare t) K m' (K + m' + R)) i) ∧
      F (spot (n₁ + (K + 1 + R)) (n₁ + K : ℕ), 1 / 2) = c₂ + w₂ * spot (K + 1 + R) K := by
  have e : ∀ k, K + k + R = R + k + K := fun k => by lia
  obtain ⟨G, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ :=
    exists_profile_straightening (L := R) (R := K) (n₂ := n₁) (m := m) (m' := m')
      (lo := lo) (hi := hi) (by linarith : lo ≤ lo + hi - c₁ - w₁)
      (by linarith : lo + hi - c₁ - w₁ + w₁ ≤ lo + hi - c₂ - w₂)
      (by linarith : lo + hi - c₂ - w₂ + w₂ ≤ hi) hw₂ hw₁
      (J := fun x => lo + hi - J (1 - x)) (J' := fun x => lo + hi - J' (1 - x))
      (by rw [← e]; exact hJ.reflect) (by rw [← e]; exact hJ'.reflect)
  have key : ∀ k t, (∀ j < R + k + K + n₁,
      G (convergeSpot (meetShare t) R k (R + k + K + n₁) j, t) =
        bands (lo + hi - c₂ - w₂) w₂ (lo + hi - c₁ - w₁) w₁ (R + k + K)
          (convergeSpot (meetShare t) R k (R + k + K)) (fun r => spot n₁ r) j) →
      ∀ i < n₁ + (K + k + R),
      lo + hi - G (1 - convergeSpot (meetShare t) (n₁ + K) k (n₁ + (K + k + R)) i, t) =
        bands c₁ w₁ c₂ w₂ n₁ (fun r => spot n₁ r)
          (convergeSpot (meetShare t) K k (K + k + R)) i := fun k t hG i hi' => by
    rw [show n₁ + (K + k + R) = n₁ + K + k + R by lia,
      one_sub_convergeSpot _ (by lia : i < n₁ + K + k + R),
      show n₁ + K + k + R = R + k + K + n₁ by lia, hG _ (by lia)]
    by_cases h : i < n₁
    · rw [bands, bands, if_neg (by lia), if_pos h,
        show R + k + K + n₁ - 1 - i - (R + k + K) = n₁ - 1 - i by lia, ← one_sub_spot h]
      ring
    · rw [bands, bands, if_pos (by lia), if_neg h, e,
        show R + k + K + n₁ - 1 - i = R + k + K - 1 - (i - n₁) by lia]
      have h' := one_sub_convergeSpot (meetShare t) (K := K) (m := k) (R := R) (i := i - n₁)
        (by lia)
      rw [e] at h'
      rw [← h']
      ring
  refine ⟨fun z => lo + hi - G (1 - z.1, z.2), ?_, fun t x y hxy => ?_, fun t x hx => ?_,
    fun t x hx => ?_, fun t ht x => ?_, fun t ht x => ?_, fun t ht => key m t (g7 t ht),
    fun t ht => key m' t (g8 t ht), ?_⟩
  · exact (IsPiecewiseAffine.const (lo + hi)).sub (g1.comp
      (((IsPiecewiseAffine.const (1 : ℝ)).sub IsPiecewiseAffine.fst).prodMk IsPiecewiseAffine.snd))
  · exact sub_lt_sub_left (g2 t (sub_lt_sub_left hxy 1)) _
  · show lo + hi - G (1 - x, t) = _
    rw [g4 t _ (by linarith)]
    ring
  · show lo + hi - G (1 - x, t) = _
    rw [g3 t _ (by linarith)]
    ring
  · show lo + hi - G (1 - x, t) = _
    rw [g5 t ht]
    simp
  · show lo + hi - G (1 - x, t) = _
    rw [g6 t ht]
    simp
  · show lo + hi - G (1 - spot _ _, _) = _
    rw [one_sub_spot (by lia : n₁ + K < n₁ + (K + 1 + R)),
      show n₁ + (K + 1 + R) - 1 - (n₁ + K) = R by lia,
      show n₁ + (K + 1 + R) = R + 1 + K + n₁ by lia, g9, e,
      show spot (R + 1 + K) K = 1 - spot (R + 1 + K) R from by
        rw [one_sub_spot (by lia : R < R + 1 + K), show R + 1 + K - 1 - R = K by lia]]
    ring

end DefectTQFT
