/-
The limit of the magnetisation in the ordered phase on the Nishimori line.
-/
import Canon.Lemmas.FerromagneticPoint.LargeTori
import Canon.Lemmas.FerromagneticPoint.LocalKnowledge
import Canon.Lemmas.FerromagneticPoint.ScreenedBox
import Canon.Lemmas.FerromagneticPoint.TwoScreenedBoxes

/-!
# The limit of the magnetisation

In the ordered phase of the random-bond Ising model on the Nishimori line the correlation of two
spins tends to a positive constant as their distance and the torus grow.  So does the mean squared
magnetisation per site.

## Main results

* `AdditionalLemmas.RandomBond.tendsto_meanSquaredMagnetisation`: the limit of the magnetisation is that
  of the correlation of two spins.
* `AdditionalLemmas.RandomBond.exists_tendsto_meanSquaredMagnetisation`: below the critical point the
  magnetisation tends to a positive constant.
* `AdditionalLemmas.RandomBond.isNishimoriOrdered_iff_exists_tendsto`: the model is ordered exactly when
  its magnetisation tends to a nonzero constant.

## See more

* E. Dennis, A. Kitaev, A. Landahl, J. Preskill, *Topological quantum memory*, p. 24
-/

open Filter Finset Topology
open ComparisonTheorems.RandomBond
open ToricCode (edgeFaces nishimoriCoupling nishimoriCriticalPoint)

namespace AdditionalLemmas.RandomBond

variable {p : ℝ}

/-- The correlation of two spins is a number between `0` and `1`. -/
theorem one_sub_signError_mem_Icc {L : ℕ} [NeZero L] (h0 : 0 < p) (h1 : p < 1)
    (u v : ZMod L × ZMod L) :
    1 - 2 * signError (edgeFaces L) (fun _ => p) u v ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · rw [← pairMean_sign]
    exact pairMean_mul_self_nonneg (noise_nonneg (fun _ => h0.le) fun _ => h1.le) _
  · have := signError_nonneg (edgeFaces L) (fun _ => h0.le) (fun _ => h1.le) u v
    linarith

/-- **Spins far from each other.** If their correlation tends to `μ` as their distance and the torus
grow, then so does the mean squared magnetisation per site. -/
theorem tendsto_meanSquaredMagnetisation (h0 : 0 < p) (h1 : p < 1) {μ : ℝ}
    (h : ∀ δ > 0, ∃ R L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ v : ZMod L × ZMod L, R ≤ radius v →
      |1 - 2 * signError (edgeFaces L) (fun _ => p) 0 v - μ| ≤ δ) :
    Tendsto (fun n : ℕ => meanSquaredMagnetisation (n + 2) (nishimoriCoupling p) p) atTop
      (𝓝 μ) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨R, L₀, h⟩ := h (ε / 2) (half_pos hε)
  have hlim : Tendsto (fun n : ℕ => (1 + |μ|) * (2 * R : ℝ) ^ 2 / ((n + 2 : ℕ) : ℝ) ^ 2) atTop
      (𝓝 0) := Tendsto.const_div_atTop ((tendsto_pow_atTop two_ne_zero).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))) _
  filter_upwards [hlim.eventually_lt_const (half_pos hε), eventually_ge_atTop L₀] with n hn hL
  obtain ⟨L, rfl⟩ : ∃ L, L = n + 2 := ⟨_, rfl⟩
  have hL0 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) ^ 2 := by positivity
  set C : ZMod (n + 2) × ZMod (n + 2) → ℝ := fun v =>
    1 - 2 * signError (edgeFaces (n + 2)) (fun _ => p) 0 v - μ with hC
  have hrow : ∀ f : ZMod (n + 2) × ZMod (n + 2),
      ∑ g, (1 - 2 * signError (edgeFaces (n + 2)) (fun _ => p) f g) =
        ∑ v, C v + ((n + 2 : ℕ) : ℝ) ^ 2 * μ := fun f => by
    have h2 : ∑ _v : ZMod (n + 2) × ZMod (n + 2), μ = ((n + 2 : ℕ) : ℝ) ^ 2 * μ := by
      rw [sum_const, card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul, Nat.cast_mul, pow_two]
    rw [← h2, ← sum_add_distrib, ← Equiv.sum_comp (Equiv.addRight f)]
    refine sum_congr rfl fun v _ => ?_
    have h3 := signError_add (p := p) 0 v f
    rw [zero_add] at h3
    rw [Equiv.coe_addRight, h3, hC, sub_add_cancel]
  have hsum : |∑ v, C v| ≤ ε / 2 * ((n + 2 : ℕ) : ℝ) ^ 2 + (1 + |μ|) * (2 * R) ^ 2 := by
    calc |∑ v, C v| ≤ ∑ v, (ε / 2 + if radius v < R then 1 + |μ| else 0) :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
      _ ≤ _ := ?_
    · split_ifs with hv
      · have h2 := one_sub_signError_mem_Icc h0 h1 0 v
        have h3 : |C v| ≤ 1 + |μ| := (abs_sub _ _).trans
          (add_le_add_left (abs_le.2 ⟨by linarith [h2.1], h2.2⟩) _)
        linarith
      · rw [add_zero]
        exact h (n + 2) (by omega) v (not_lt.1 hv)
    · rw [sum_add_distrib, sum_const, card_univ, Fintype.card_prod, ZMod.card, ← sum_filter,
        sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_comm, Nat.cast_mul, ← pow_two]
      refine add_le_add_right ?_ _
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_radius_lt R) (by positivity)
  rw [Real.dist_eq, meanSquaredMagnetisation_eq h0 h1, sum_congr rfl fun f _ => hrow f, sum_const,
    card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul, Nat.cast_mul, ← pow_two]
  have h4 : ((n + 2 : ℕ) : ℝ) ^ 2 * (∑ v, C v + ((n + 2 : ℕ) : ℝ) ^ 2 * μ) /
      (((n + 2 : ℕ) : ℝ) ^ 2) ^ 2 - μ = (∑ v, C v) / ((n + 2 : ℕ) : ℝ) ^ 2 := by
    field_simp
    ring
  rw [h4, abs_div, abs_of_pos hL0, div_lt_iff₀ hL0]
  rw [div_lt_iff₀ hL0] at hn
  linarith

/-- **Told boxes.** If the correlation of two spins far from each other lies near each member `m R`
of a decreasing sequence, up to what this sequence still decreases, then the mean squared
magnetisation per site has a limit. -/
theorem exists_tendsto_of_antitone (h0 : 0 < p) (h1 : p < 1) {m : ℕ → ℝ} (hm : Antitone m)
    (hm0 : ∀ R, 0 ≤ m R) (h : ∀ δ > 0, ∀ R, ∃ R' R₁ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ v : ZMod L × ZMod L, R₁ ≤ radius v →
        |1 - 2 * signError (edgeFaces L) (fun _ => p) 0 v - m R| ≤ 2 * (m R - m R') + δ) :
    ∃ μ, Tendsto (fun n : ℕ => meanSquaredMagnetisation (n + 2) (nishimoriCoupling p) p) atTop
      (𝓝 μ) := by
  have hb : BddBelow (Set.range m) := ⟨0, Set.forall_mem_range.2 hm0⟩
  refine ⟨⨅ R, m R, tendsto_meanSquaredMagnetisation h0 h1 fun δ hδ => ?_⟩
  obtain ⟨R, hR⟩ := ((tendsto_atTop_ciInf hm hb).eventually_lt_const
    (lt_add_of_pos_right (⨅ R, m R) (by positivity : 0 < δ / 4))).exists
  obtain ⟨R', R₁, L₀, h⟩ := h (δ / 4) (by positivity) R
  refine ⟨R₁, L₀, fun L _ hL v hv => ?_⟩
  have h2 := ciInf_le hb R
  have h3 := ciInf_le hb R'
  have h4 := abs_le.1 (h L hL v hv)
  exact abs_le.2 ⟨by linarith [h4.1], by linarith [h4.2]⟩

/-- Two larger boxes. -/
theorem twoBoxes_mono {L : ℕ} (v : ZMod L × ZMod L) {R R' : ℕ} (h : R ≤ R') :
    ({w | radius w ≤ R} ∪ {w | radius (w - v) ≤ R} : Set (ZMod L × ZMod L)) ⊆
      {w | radius w ≤ R'} ∪ {w | radius (w - v) ≤ R'} :=
  Set.union_subset_union (fun _ hw => le_trans hw h) fun _ hw => le_trans hw h

/-- **Screening.** In the ordered phase the difference between the truth and a sample is screened
round two boxes far from each other with a probability near `1`. -/
theorem exists_screened {b : ℕ} (hq : 0 < p ∧ p < 1) (hb : 1 ≤ b)
    (h : ∀ (L : ℕ) [NeZero L], 2 * b + 2 ≤ L → RectTells L p (2 * b) b (1 / 4000)) {δ : ℝ}
    (hδ : 0 < δ) (R : ℕ) :
    ∃ R' R₁ L₀ : ℕ, R < R' ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ v : ZMod L × ZMod L, R₁ ≤ radius v →
      pairProb (noise fun _ => p) (cut (edgeFaces L)) (fun x s => ¬IsScreened (edgeFaces L)
        ({w | radius w ≤ R} ∪ {w | radius (w - v) ≤ R})
        ({w | radius w ≤ R'} ∪ {w | radius (w - v) ≤ R'}) (x + s)) ≤ δ := by
  obtain ⟨R₁, h₁⟩ := exists_pairProb_not_isScreened_box_le hq hb h (show 0 < δ / 18 by positivity)
  obtain ⟨R₂, h₂⟩ := exists_pairProb_not_isScreened_le hq hb h (half_pos hδ)
  obtain ⟨S, hRS, h₁S, h₂S⟩ : ∃ S, R < S ∧ R₁ ≤ S ∧ R₂ ≤ S := ⟨R + R₁ + R₂ + 1, by omega⟩
  obtain ⟨L₂, h₂⟩ := h₂ S h₂S (2 * S)
  refine ⟨2 * S, 8 * (S + 2 * S + 2), 4 * S + 2 + L₂, by omega, fun L _ hL v hv => ?_⟩
  refine le_trans (pairMean_mono (noise_nonneg (fun _ => hq.1.le) fun _ => hq.2.le) fun x s => ?_)
    ((h₂ L (by omega) _ (h₁ S h₁S L (by omega)) v hv).trans_eq (by ring))
  have h₃ := fun h : IsScreened (edgeFaces L) ({w | radius w ≤ S} ∪ {w | radius (w - v) ≤ S})
    ({w | radius w ≤ 2 * S} ∪ {w | radius (w - v) ≤ 2 * S}) (x + s) =>
      h.mono (twoBoxes_mono v hRS.le) subset_rfl
  split_ifs with h₄ h₅
  exacts [le_rfl, absurd (h₃ (not_not.1 h₅)) h₄, zero_le_one, le_rfl]

/-- **The ordered phase.** Below the critical point the mean squared magnetisation per site tends to
a positive constant. -/
theorem exists_tendsto_meanSquaredMagnetisation (h0 : 0 < p) (hpc : p < nishimoriCriticalPoint) :
    ∃ μ > 0, Tendsto (fun n : ℕ => meanSquaredMagnetisation (n + 2) (nishimoriCoupling p) p) atTop
      (𝓝 μ) := by
  obtain ⟨q, hq, hpq, hord⟩ := exists_isDomainWallOrdered h0 hpc
  obtain ⟨b, hb, hrect⟩ := exists_forall_rectTells hq ⟨h0, hpq⟩ (.inl hord)
  have h1 : p < 1 := by linarith
  obtain ⟨μ, hμ⟩ := exists_tendsto_of_antitone h0 h1 (antitone_twoTold h0 h1)
      (twoTold_nonneg h0 h1) fun δ hδ R => by
    obtain ⟨R', R₁, L₀, hR, h⟩ := exists_screened ⟨h0, h1⟩ hb hrect (half_pos hδ) (R + 1)
    refine ⟨R', max R₁ (2 * R' + 4), L₀, fun L _ hL v hv => ?_⟩
    have h2 := h L hL v (le_of_max_le_left hv)
    have h3 := abs_one_sub_signError_sub_le (ends := edgeFaces L) (p := fun _ => p) (u := 0)
      (v := v) (U := {w | radius w ≤ R} ∪ {w | radius (w - v) ≤ R})
      (U₁ := {w | radius w ≤ R + 1} ∪ {w | radius (w - v) ≤ R + 1})
      (U' := {w | radius w ≤ R'} ∪ {w | radius (w - v) ≤ R'}) (fun _ => ⟨h0, h1⟩)
      (twoBoxes_mono v (by omega)) (fun e he => ?_) (.inl (by simp [radius]))
      (.inr (by simp [radius]))
    · rw [toldSign_eq_twoTold h0 h1 (by omega), toldSign_eq_twoTold h0 h1 (by omega)] at h3
      linarith
    · have h4 := radius_edgeFaces 0 e
      have h5 := radius_edgeFaces v e
      rw [sub_zero, sub_zero] at h4
      simp only [Set.mem_union, Set.mem_ofPred_eq] at he ⊢
      omega
  refine ⟨μ, ?_, hμ⟩
  obtain ⟨c, hc, h⟩ := exists_le_meanSquaredMagnetisation_of_lt h0 hpc
  exact hc.trans_le (ge_of_tendsto hμ h)

set_option linter.deprecated false in
/-- **Order and magnetisation.** Between `0` and `1 / 2` and away from the critical point, the
random-bond Ising model on the Nishimori line is ordered exactly when its mean squared magnetisation
per site tends to a nonzero constant. -/
theorem isNishimoriOrdered_iff_exists_tendsto (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hne : p ≠ nishimoriCriticalPoint) : ToricCode.IsNishimoriOrdered p ↔ ∃ μ > 0,
      Tendsto (fun n : ℕ => meanSquaredMagnetisation (n + 2) (nishimoriCoupling p) p) atTop
        (𝓝 μ) := by
  refine ⟨fun h => exists_tendsto_meanSquaredMagnetisation hp.1
    ((le_nishimoriCriticalPoint hp h).lt_of_ne hne), fun ⟨μ, hμ, h⟩ => ?_⟩
  exact (isDomainWallOrdered_iff_exists_le_meanSquaredMagnetisation hp hne).2
    ⟨μ / 2, half_pos hμ, h.eventually_const_le (half_lt_self hμ)⟩

end AdditionalLemmas.RandomBond
