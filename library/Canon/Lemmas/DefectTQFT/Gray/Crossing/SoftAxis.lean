/-
Coordinates that are translations outside the unit interval.
-/
import Canon.Lemmas.DefectTQFT.Gray.Blend

/-!
# Soft coordinates

An increasing coordinate that passes from below `0` to above `N` over the unit interval can be
made a translation outside the unit interval, without moving what is seen of it between `0` and
`N`.

## Main results

* `DefectTQFT.exists_softAxis`.
-/

noncomputable section

open Set

namespace DefectTQFT

/-- An increasing coordinate from below `0` to above `N` is made a translation outside the unit
interval, keeping its nearest value between `0` and `N`. -/
theorem exists_softAxis {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {τ : ℝ × W → ℝ} {N d : ℝ} (hN : 0 ≤ N) (hd : 0 < d) (hτ : IsPiecewiseAffine τ)
    (hm : ∀ w, StrictMono fun y => τ (y, w)) (h0 : ∀ w, τ (0, w) ≤ -d)
    (h1 : ∀ w, N + d ≤ τ (1, w)) :
    ∃ τ' : ℝ × W → ℝ, IsPiecewiseAffine τ' ∧ (∀ w, StrictMono fun y => τ' (y, w)) ∧
      (∀ w, ∀ y ≤ 0, τ' (y, w) = y - 1 / 2) ∧ (∀ w y, 1 ≤ y → τ' (y, w) = y + (N - 1 / 2)) ∧
      (∀ w y, max 0 (min N (τ' (y, w))) = max 0 (min N (τ (y, w)))) ∧
      ∀ w y, τ (y, w) ∈ Icc 0 N → τ' (y, w) = τ (y, w) := by
  -- far values are pushed away first
  set K : ℝ := max 1 (1 / (2 * d))
  have hK : 1 ≤ K := le_max_left _ _
  have hKd : 1 / 2 ≤ K * d := by
    calc (1 / 2 : ℝ) = 1 / (2 * d) * d := by field_simp
      _ ≤ K * d := mul_le_mul_of_nonneg_right (le_max_right _ _) hd.le
  set g : ℝ → ℝ := fun x => x + (K - 1) * min 0 x + (K - 1) * max 0 (x - N) with hg
  have mg : StrictMono g := fun x x' e => by
    have := mul_le_mul_of_nonneg_left (min_le_min (le_refl (0 : ℝ)) e.le) (sub_nonneg.2 hK)
    have := mul_le_mul_of_nonneg_left (max_le_max (le_refl (0 : ℝ)) (sub_le_sub_right e.le N))
      (sub_nonneg.2 hK)
    simp only [hg]
    linarith
  have glo : g (-d) ≤ -(1 / 2) := by
    simp only [hg, min_eq_right (show -d ≤ 0 by linarith),
      max_eq_left (show -d - N ≤ 0 by linarith)]
    nlinarith
  have ghi : N + 1 / 2 ≤ g (N + d) := by
    simp only [hg, min_eq_left (show 0 ≤ N + d by linarith), add_sub_cancel_left,
      max_eq_right hd.le]
    nlinarith
  have gid : ∀ x, max 0 (min N (g x)) = max 0 (min N x) := fun x => by
    rcases le_total x 0 with h | h
    · have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hK) h
      simp only [hg, min_eq_right h, max_eq_left (show x - N ≤ 0 by linarith)]
      rw [max_eq_left (min_le_of_right_le (by linarith)), max_eq_left (min_le_of_right_le h)]
    rcases le_total x N with h' | h'
    · simp [hg, min_eq_left h, max_eq_left (sub_nonpos.2 h')]
    · have := mul_nonneg (sub_nonneg.2 hK) (sub_nonneg.2 h')
      simp only [hg, min_eq_left h, max_eq_right (sub_nonneg.2 h'), mul_zero, add_zero]
      rw [min_eq_left h', min_eq_left (by linarith)]
  set L : ℝ → ℝ := fun u => u / 2 - 1 / 2
  set H : ℝ → ℝ := fun u => N + u / 2
  set φ : ℝ × W → ℝ := fun p => max (min (g (τ p)) (H p.1)) (L p.1) with hφ
  have mφ : ∀ w, StrictMono fun u => φ (u, w) := fun w u u' e =>
    max_lt_max (min_lt_min (mg (hm w e)) (by simp only [H]; linarith)) (by simp only [L]; linarith)
  have φ0 : ∀ w, φ (0, w) = -(1 / 2) := fun w => by
    have := (mg.monotone (h0 w)).trans glo
    simp only [hφ, L, H]
    rw [max_eq_right (min_le_of_left_le (by linarith))]
    norm_num
  have φ1 : ∀ w, φ (1, w) = N + 1 / 2 := fun w => by
    have := ghi.trans (mg.monotone (h1 w))
    simp only [hφ, L, H]
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  set c : ℝ → ℝ := fun y => max 0 (min 1 y) with hc
  refine ⟨fun p => φ (c p.1, p.2) + (p.1 - c p.1), ?_, fun w y y' e => ?_, fun w y hy => ?_,
    fun w y hy => ?_, fun w y => ?_, fun w y hy => ?_⟩
  · have pg : IsPiecewiseAffine g :=
      (IsPiecewiseAffine.id.add (((IsPiecewiseAffine.const 0).min
        IsPiecewiseAffine.id).const_mul _)).add
        (((IsPiecewiseAffine.const 0).max
          (IsPiecewiseAffine.id.sub (IsPiecewiseAffine.const N))).const_mul _)
    have p₁ : IsPiecewiseAffine fun p : ℝ × W => p.1 := IsPiecewiseAffine.fst
    have pL : IsPiecewiseAffine fun p : ℝ × W => L p.1 := by
      simp only [L, div_eq_mul_inv]
      exact (p₁.mul_const _).sub (IsPiecewiseAffine.const _)
    have pH : IsPiecewiseAffine fun p : ℝ × W => H p.1 := by
      simp only [H, div_eq_mul_inv]
      exact (IsPiecewiseAffine.const N).add (p₁.mul_const _)
    have pφ : IsPiecewiseAffine φ := ((pg.comp hτ).min pH).max pL
    have pc : IsPiecewiseAffine fun p : ℝ × W => c p.1 :=
      (IsPiecewiseAffine.const 0).max ((IsPiecewiseAffine.const 1).min IsPiecewiseAffine.fst)
    exact (pφ.comp (pc.prodMk IsPiecewiseAffine.snd)).add (IsPiecewiseAffine.fst.sub pc)
  · have h₁ : c y ≤ c y' := max_le_max le_rfl (min_le_min le_rfl e.le)
    have h₂ : y - c y ≤ y' - c y' := by simp only [hc]; grind
    rcases h₁.lt_or_eq with h | h
    · exact add_lt_add_of_lt_of_le (mφ w h) h₂
    · show φ (c y, w) + (y - c y) < φ (c y', w) + (y' - c y')
      rw [← h]; linarith
  · have : c y = 0 := max_eq_left (min_le_of_right_le hy)
    simp only [this, φ0]; ring
  · have : c y = 1 := by simp only [hc, min_eq_left hy, max_eq_right zero_le_one]
    simp only [this, φ1]; ring
  · have key : ∀ u ∈ Icc (0 : ℝ) 1, max 0 (min N (φ (u, w))) = max 0 (min N (τ (u, w))) :=
      fun u hu => by
        have hL : L u ≤ 0 := by simp only [L]; linarith [hu.2]
        have hH : N ≤ H u := by simp only [H]; linarith [hu.1]
        simp only [hφ, ← gid (τ (u, w))]
        clear_value g L H
        clear * - hL hH hN
        rw [max_min_distrib_left, max_min_distrib_left, max_eq_right hN]
        rcases le_total (g (τ (u, w))) 0 with h | h
        · rw [min_eq_left (h.trans (hN.trans hH)), max_eq_left (max_le h hL), max_eq_left h]
        rw [max_eq_left (hL.trans (le_min h (hN.trans hH))), max_eq_right (le_min h (hN.trans hH)),
          max_eq_right h, min_comm (g _) (H u), ← min_assoc, min_eq_left hH]
    rcases le_total y 0 with hy | hy
    · have hτy : τ (y, w) ≤ 0 := ((hm w).monotone hy).trans ((h0 w).trans (by linarith))
      simp only [show c y = 0 from max_eq_left (min_le_of_right_le hy), φ0]
      rw [max_eq_left (min_le_of_right_le (by linarith)), max_eq_left (min_le_of_right_le hτy)]
    rcases le_total 1 y with hy' | hy'
    · have hτy : N ≤ τ (y, w) :=
        (le_add_of_nonneg_right hd.le).trans ((h1 w).trans ((hm w).monotone hy'))
      simp only [show c y = 1 by simp only [hc, min_eq_left hy', max_eq_right zero_le_one], φ1]
      rw [min_eq_left (by linarith), min_eq_left hτy]
    · simp only [show c y = y by simp only [hc, min_eq_right hy', max_eq_right hy], sub_self,
        add_zero]
      exact key y ⟨hy, hy'⟩
  · have hy₀ : 0 ≤ y := le_of_not_gt fun h => by
      linarith [hy.1, (hm w h : τ (y, w) < τ (0, w)), h0 w]
    have hy₁ : y ≤ 1 := le_of_not_gt fun h => by
      linarith [hy.2, (hm w h : τ (1, w) < τ (y, w)), h1 w]
    have hg' : g (τ (y, w)) = τ (y, w) := by
      simp only [hg, min_eq_left hy.1, max_eq_left (sub_nonpos.2 hy.2), mul_zero, add_zero]
    simp only [show c y = y by simp only [hc, min_eq_right hy₁, max_eq_right hy₀], sub_self,
      add_zero, hφ, L, H, hg']
    rw [min_eq_left (by linarith [hy.2]), max_eq_left (by linarith [hy.1])]

end DefectTQFT

end
