/-
No long range order when annuli do not tell their two sides apart.
-/
import Canon.Lemmas.FerromagneticPoint.TorusLayers
import Canon.ToricCode.RandomBond.FerromagneticPoint

/-!
# Annuli and the magnetisation

If there are annuli of any size around a face in which the noisy bonds do not tell the relative sign
of the two sides well, then the random-bond Ising model on the Nishimori line is not
ferromagnetically ordered.

## Main results

* `ComparisonTheorems.RandomBond.not_isFerromagneticallyOrdered_of_not_tells`: the criterion.
-/

open Filter Topology

namespace ComparisonTheorems.RandomBond

/-- Disjoint annuli, any number of them, when there are annuli beyond every radius. -/
theorem exists_disjoint_annuli {P : ℕ → ℕ → Prop} (h : ∀ r₀, ∃ r R, r₀ ≤ r ∧ r < R ∧ P r R)
    (k : ℕ) :
    ∃ r R : Fin k → ℕ, (∀ i, r i < R i ∧ P (r i) (R i)) ∧
      ∀ i j, i ≠ j → R i ≤ r j ∨ R j ≤ r i := by
  induction k with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨r, R, h₁, h₂⟩ := ih
    obtain ⟨r', R', h₃, h₄, h₅⟩ := h (∑ i, R i)
    have h₆ : ∀ i, R i ≤ r' := fun i =>
      (Finset.single_le_sum (fun j _ => Nat.zero_le (R j)) (Finset.mem_univ i)).trans h₃
    refine ⟨Fin.cons r' r, Fin.cons R' R, Fin.forall_fin_succ.2 ⟨⟨h₄, h₅⟩, h₁⟩, fun i j hij => ?_⟩
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => exact .inr (h₆ j)
    | succ i =>
      induction j using Fin.cases with
      | zero => exact .inl (h₆ i)
      | succ j => exact h₂ i j fun h => hij (congrArg _ h)

/-- The mean squared magnetisation is not negative. -/
theorem meanSquaredMagnetisation_nonneg {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (L : ℕ) [NeZero L] :
    0 ≤ meanSquaredMagnetisation L (ToricCode.nishimoriCoupling p) p := by
  rw [meanSquaredMagnetisation_eq h0 h1]
  refine div_nonneg (Finset.sum_nonneg fun f _ => Finset.sum_nonneg fun g _ => ?_) (by positivity)
  rw [← pairMean_sign, pairMean]
  refine div_nonneg (Finset.sum_nonneg fun t _ => div_nonneg ?_ (Finset.sum_nonneg fun x _ =>
    noise_nonneg (fun _ => h0.le) (fun _ => h1.le) _)) (Nat.cast_nonneg _)
  simp only [mul_mul_mul_comm]
  rw [← Finset.sum_mul_sum]
  exact mul_self_nonneg _

/-- **No long range order.** If there are annuli beyond every radius in which the noisy bonds do not
tell the relative sign of the two sides with error `ε`, then the mean squared magnetisation tends to
zero. -/
theorem not_isFerromagneticallyOrdered_of_not_tells {p ε : ℝ} (h0 : 0 < p) (h1 : p < 1)
    (hε : 0 < ε) (h : ∀ r₀ : ℕ, ∃ r R, r₀ ≤ r ∧ r < R ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ¬Tells (ToricCode.edgeFaces L) (fun _ => p) {v | r ≤ radius v ∧ radius v ≤ R}
        {v | radius v = r} {v | radius v = R} ε) :
    ¬IsFerromagneticallyOrdered (ToricCode.nishimoriCoupling p) p := by
  wlog hε' : ε ≤ 1 / 2 generalizing ε
  · refine this (ε := 1 / 2) one_half_pos (fun r₀ => ?_) le_rfl
    obtain ⟨r, R, h₁, h₂, L₀, h₃⟩ := h r₀
    exact ⟨r, R, h₁, h₂, L₀, fun L _ hL h₄ =>
      h₃ L hL (h₄.mono subset_rfl subset_rfl subset_rfl (not_le.1 hε').le)⟩
  rw [IsFerromagneticallyOrdered, not_not]
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le ?_, fun δ hδ => ?_⟩
  · exact meanSquaredMagnetisation_nonneg h0 h1 (n + 2)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hδ) (by linarith : 1 - 2 * ε < 1)
  obtain ⟨r, R, h₁, h₂⟩ := exists_disjoint_annuli h k
  choose h₃ L₀ h₄ using h₁
  have h₅ : ∀ᶠ n : ℕ in atTop, (2 * (∑ i, R i : ℕ) : ℝ) ^ 2 ≤ δ / 2 * ((n + 2 : ℕ) : ℝ) ^ 2 :=
    (((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_add_atTop_nat 2))).const_mul_atTop (half_pos hδ)).eventually_ge_atTop _
  filter_upwards [h₅, eventually_ge_atTop (∑ i, L₀ i)] with n hn hn'
  by_contra! hδn
  obtain ⟨i, hi⟩ := exists_tells_annulus h0 h1 hδn hn h₃ h₂ (fun i =>
    Finset.single_le_sum (fun j _ => Nat.zero_le (R j)) (Finset.mem_univ i)) (by simpa using hk)
  exact h₄ i _ ((Finset.single_le_sum (fun j _ => Nat.zero_le (L₀ j)) (Finset.mem_univ i)).trans
    (hn'.trans (by omega))) hi

end ComparisonTheorems.RandomBond
