/-
The two phases on the Nishimori line by their spin correlations.
-/
import Canon.Lemmas.FerromagneticPoint.CriticalPoints

/-!
# Spin correlations and domain walls

The random-bond Ising model on the Nishimori line is disordered when the correlations of its spins
decay with the distance.  Away from the critical point this is the case exactly when the domain
walls do not order the model.  In the ordered phase the correlation of two spins stays above a
positive constant, however far they are from each other.

## Main definitions

* `AdditionalLemmas.RandomBond.meanSpinCorrelation`: the mean correlation of two spins.
* `AdditionalLemmas.RandomBond.CorrelationsDecay`: the correlations decay with the distance.

## Main results

* `AdditionalLemmas.RandomBond.exists_le_meanSpinCorrelation`: long range order.
* `AdditionalLemmas.RandomBond.correlationsDecay_of_not_tells`: decay.
* `AdditionalLemmas.RandomBond.isDomainWallOrdered_iff_not_correlationsDecay`,
  `AdditionalLemmas.RandomBond.isNishimoriOrdered_iff_not_correlationsDecay`: the domain walls order the
  model exactly when the correlations do not decay.

## See more

* E. Dennis, A. Kitaev, A. Landahl, J. Preskill, *Topological quantum memory*, p. 24
-/

open Filter
open ComparisonTheorems.RandomBond
open ToricCode (edgeFaces nishimoriCoupling nishimoriCriticalPoint)

namespace AdditionalLemmas.RandomBond

/-- The **mean correlation** `⟨⟨σ i σ j⟩⟩` of the spins on two faces of the `L × L` torus: their
thermal correlation for the coupling `β`, averaged over independent bonds that are negative with
probability `p`. -/
noncomputable def meanSpinCorrelation (L : ℕ) [NeZero L] (β p : ℝ) (i j : ZMod L × ZMod L) : ℝ :=
  ∑ c : ZMod L × ZMod L × Fin 2 → ZMod 2, ToricCode.bernoulliWeight p c *
    thermalMean L β (ToricCode.bondSigns L c) fun σ => ((σ i * σ j : ℤˣ) : ℤ)

/-- The spin correlations **decay with the distance** for the coupling `β` and the probability `p`
of a negative bond: for every `ε > 0` there is a distance `R` such that, on every torus, the mean
correlation of any two spins at least `R` apart is less than `ε`. -/
def CorrelationsDecay (β p : ℝ) : Prop :=
  ∀ ε > 0, ∃ R : ℕ, ∀ (n : ℕ) (f g : ZMod (n + 2) × ZMod (n + 2)), R ≤ radius (g - f) →
    |meanSpinCorrelation (n + 2) β p f g| < ε

/-- The errors of relative signs do not change under a symmetry of the network. -/
theorem signError_symmetry {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {ends : E → V × V} {p : E → ℝ} (φ : V ≃ V) (ψ : E ≃ E)
    (hends : ∀ e, ends (ψ e) = Prod.map φ φ (ends e)) (hp : ∀ e, p (ψ e) = p e) (u v : V) :
    signError ends p (φ u) (φ v) = signError ends p u v := by
  have key : ∀ (c : E → ZMod 2) (x : V → ZMod 2),
      noise p (c + cut ends x) = noise p (c ∘ ψ + cut ends (x ∘ φ)) := fun c x =>
    (Fintype.prod_equiv ψ _ _ fun e => by
      rw [hp]
      exact congrArg (fun a : ZMod 2 => if a = 0 then 1 - p e else p e) (by
        simp only [Pi.add_apply, cut_apply, hends, Function.comp_apply, Prod.map_fst,
          Prod.map_snd])).symm
  refine congrArg (· / _) (Fintype.sum_equiv (ψ.symm.arrowCongr (Equiv.refl _)) _ _ fun c => ?_)
  refine congrArg₂ (· / ·) (Fintype.sum_equiv (φ.symm.arrowCongr (Equiv.refl _)) _ _ fun x =>
    Fintype.sum_equiv (φ.symm.arrowCongr (Equiv.refl _)) _ _ fun s => ?_)
    (Fintype.sum_equiv (φ.symm.arrowCongr (Equiv.refl _)) _ _ fun x => key c x)
  rw [key c x, key c s]
  rfl

section Torus

variable {L : ℕ} [NeZero L] {p : ℝ}

/-- The mean squared magnetisation per site is the mean of the correlations of all pairs. -/
theorem meanSquaredMagnetisation_eq_sum (β p : ℝ) : meanSquaredMagnetisation L β p =
    (∑ i, ∑ j, meanSpinCorrelation L β p i j) / ((L : ℝ) ^ 2) ^ 2 :=
  rfl

/-- On the Nishimori line the mean correlation of two spins is `1 - 2 * e`, where `e` is the error
of their relative sign. -/
theorem meanSpinCorrelation_eq (h0 : 0 < p) (h1 : p < 1) (i j : ZMod L × ZMod L) :
    meanSpinCorrelation L (nishimoriCoupling p) p i j =
      1 - 2 * signError (edgeFaces L) (fun _ => p) i j := by
  rw [← meanCorrelation_eq]
  refine Fintype.sum_equiv (toEdgeEquiv L).toEquiv _ _ fun c => ?_
  exact congrArg₂ (· * ·) (noise_eq_chainProb p c)
    (FurtherNotions.ToricCode.spinCorrelation_eq h0 h1 c i j)

/-- The torus can be translated. -/
theorem signError_add (u v z : ZMod L × ZMod L) :
    signError (edgeFaces L) (fun _ => p) (u + z) (v + z) =
      signError (edgeFaces L) (fun _ => p) u v := by
  refine signError_symmetry (Equiv.addRight z) ((Equiv.addRight z.1).prodCongr
    ((Equiv.addRight z.2).prodCongr (Equiv.refl _))) (fun ⟨x, y, i⟩ => ?_) (fun _ => rfl) u v
  fin_cases i
  · exact Prod.ext rfl (Prod.ext rfl (sub_add_eq_add_sub y 1 z.2).symm)
  · exact Prod.ext rfl (Prod.ext (sub_add_eq_add_sub x 1 z.1).symm rfl)

/-- The two coordinates of the torus can be exchanged. -/
theorem signError_swap (u v : ZMod L × ZMod L) :
    signError (edgeFaces L) (fun _ => p) u.swap v.swap =
      signError (edgeFaces L) (fun _ => p) u v :=
  signError_symmetry (Equiv.prodComm _ _) (swapBonds L) (fun ⟨x, y, i⟩ => by fin_cases i <;> rfl)
    (fun _ => rfl) u v

end Torus

variable {p q : ℝ}

/-- **Long range order.** If the bonds in one rectangle twice as long as high tell its left side
from its right side well enough, then the correlation of two spins stays above a positive constant
on all large tori, however far they are from each other. -/
theorem exists_le_meanSpinCorrelation (hq : 0 < q) (hq' : q < 1 / 2) {b : ℕ} (hb : 1 ≤ b)
    (h : ∀ (L : ℕ) [NeZero L], 2 * b + 2 ≤ L → RectTells L q (2 * b) b (1 / 4000)) :
    ∃ c > 0, ∀ r : ℤ × ℤ, r ≠ 0 → ∀ᶠ n : ℕ in atTop,
      c ≤ meanSpinCorrelation (n + 2) (nishimoriCoupling q) q 0 (r.1, r.2) := by
  obtain ⟨N, hN⟩ := exists_rectTells ⟨hq, by linarith⟩ hb h (show (0 : ℝ) < 1 / 176 by norm_num)
  obtain ⟨d, hd, hd'⟩ : ∃ d, 1 ≤ d ∧ N ≤ d := ⟨N + 1, by omega, by omega⟩
  obtain ⟨t, ht, htq, hqt⟩ : ∃ t > 0, t ≤ q ∧ q ≤ 1 / 2 - t :=
    ⟨min q (1 / 2 - q), lt_min hq (by linarith), min_le_left _ _,
      by linarith [min_le_right q (1 / 2 - q)]⟩
  -- spins in different columns
  have key : ∀ r : ℤ × ℤ, r.1 ≠ 0 → ∀ᶠ n : ℕ in atTop, (t ^ 6) ^ d * (t ^ 6) ^ d / 2 ≤
      1 - 2 * signError (edgeFaces (n + 2)) (fun _ => q) 0 (r.1, r.2) := fun r hr => by
    obtain ⟨k, hk⟩ : ∃ k, k = 2 * (r.1.natAbs + r.2.natAbs) := ⟨_, rfl⟩
    have hk' : k * 1 ≤ 4 ^ k * d := Nat.mul_le_mul (Nat.lt_pow_self (by norm_num)).le hd
    filter_upwards [eventually_ge_atTop (3 * (4 ^ k * d))] with n hn
    have h1 := le_one_sub_signError (L := n + 2) ht htq hqt hd (by norm_num) le_rfl
      (fun i hi a ha h1 h2 => hN i (hd'.trans hi) _ a ha h1 h2) rfl (by omega)
      (x := r.1.natAbs) (y := r.2.natAbs) (x' := (r.1.natAbs + r.1).toNat)
      (y' := (r.2.natAbs + r.2).toNat) (k := k) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    have hc : ∀ a : ℤ, (((a.natAbs + a).toNat : ℕ) : ZMod (n + 2)) = a + a.natAbs := fun a => by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_add, Int.cast_natCast]
      exact add_comm _ _
    rw [hc, hc] at h1
    rwa [← signError_add _ _ ((r.1.natAbs : ZMod (n + 2)), (r.2.natAbs : ZMod (n + 2))), zero_add]
  refine ⟨(t ^ 6) ^ d * (t ^ 6) ^ d / 2, by positivity, fun r hr => ?_⟩
  simp only [meanSpinCorrelation_eq hq (by linarith : q < 1)]
  rcases ne_or_eq r.1 0 with h1 | h1
  · exact key r h1
  · filter_upwards [key r.swap fun h2 => hr (Prod.ext h1 h2)] with n hn
    rwa [← signError_swap] at hn

/-- **Decay.** If there are annuli beyond every radius in which the noisy bonds do not tell the
relative sign of the two sides with error `ε`, then the spin correlations decay with the distance.
-/
theorem correlationsDecay_of_not_tells {ε : ℝ} (h0 : 0 < p) (h1 : p < 1) (hε : 0 < ε)
    (h : ∀ r₀ : ℕ, ∃ r R, r₀ ≤ r ∧ r < R ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ¬Tells (edgeFaces L) (fun _ => p) {v | r ≤ radius v ∧ radius v ≤ R} {v | radius v = r}
        {v | radius v = R} ε) :
    CorrelationsDecay (nishimoriCoupling p) p := fun δ hδ => by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ (by linarith : 1 - 2 * ε < 1)
  obtain ⟨r, R, h₁, h₂⟩ := exists_disjoint_annuli h k
  choose h₃ L₀ h₄ using h₁
  refine ⟨∑ i, (R i + L₀ i), fun n f g hfg => ?_⟩
  have h₅ : ∀ i, R i + L₀ i ≤ radius (g - f) := fun i =>
    (Finset.single_le_sum (fun j _ => Nat.zero_le (R j + L₀ j)) (Finset.mem_univ i)).trans hfg
  have h₆ : radius (g - f) ≤ n + 2 :=
    max_le ((ZMod.natAbs_valMinAbs_le _).trans (Nat.div_le_self _ _))
      ((ZMod.natAbs_valMinAbs_le _).trans (Nat.div_le_self _ _))
  rw [meanSpinCorrelation_eq h0 h1, ← signError_add _ _ (-f), add_neg_cancel, ← sub_eq_add_neg,
    abs_of_nonneg]
  · exact (one_sub_signError_le_pow (N := radius) (fun _ => ⟨h0, h1⟩)
      (fun e => by simpa using radius_edgeFaces 0 e) h₃ h₂ (fun i => by simp [radius])
      (fun i => (Nat.le_add_right _ _).trans (h₅ i))
      fun i => h₄ i _ ((Nat.le_add_left _ _).trans ((h₅ i).trans h₆))).trans_lt (by simpa using hk)
  · rw [← pairMean_sign]
    exact pairMean_mul_self_nonneg (noise_nonneg (fun _ => h0.le) fun _ => h1.le) _

/-- The domain walls order the model at most up to the critical point. -/
theorem le_nishimoriCriticalPoint (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (h : ToricCode.IsDomainWallOrdered p) : p ≤ nishimoriCriticalPoint :=
  le_csSup ⟨1 / 2, fun _ hq => hq.1.2.le⟩ ⟨hp, h⟩

/-- Below the critical point the domain walls order the model at some larger noise. -/
theorem exists_isDomainWallOrdered (hp : 0 < p) (hpc : p < nishimoriCriticalPoint) :
    ∃ q < 1 / 2, p < q ∧ ToricCode.IsDomainWallOrdered q := by
  obtain ⟨q, hq, hpq⟩ := exists_lt_of_lt_csSup (Set.nonempty_iff_ne_empty.2 fun h =>
    (hp.trans hpc).ne' ((congrArg sSup h).trans Real.sSup_empty)) hpc
  exact ⟨q, hq.1.2, hpq, hq.2⟩

/-- **The ordered phase.** Below the critical point of the domain walls the correlation of two spins
stays above a positive constant, however far they are from each other. -/
theorem exists_le_meanSpinCorrelation_of_lt (hp : 0 < p) (hpc : p < nishimoriCriticalPoint) :
    ∃ c > 0, ∀ r : ℤ × ℤ, r ≠ 0 → ∀ᶠ n : ℕ in atTop,
      c ≤ meanSpinCorrelation (n + 2) (nishimoriCoupling p) p 0 (r.1, r.2) := by
  obtain ⟨q, hq, hpq, h⟩ := exists_isDomainWallOrdered hp hpc
  obtain ⟨b, hb, h'⟩ := exists_forall_rectTells hq ⟨hp, hpq⟩ (.inl h)
  exact exists_le_meanSpinCorrelation hp (hpq.trans hq) hb h'

/-- **The disordered phase.** Beyond the critical point of the domain walls the spin correlations
decay with the distance. -/
theorem correlationsDecay_of_gt (hpc : nishimoriCriticalPoint < p) (hp : p < 1 / 2) :
    CorrelationsDecay (nishimoriCoupling p) p := by
  obtain ⟨q, hq, hqp⟩ := exists_between hpc
  have hq0 : 0 < q := (Real.sSup_nonneg fun _ h => h.1.1.le).trans_lt hq
  obtain ⟨ε, hε, h⟩ := exists_not_tells hq0 hqp hp (by
    by_contra! h
    obtain ⟨b, hb, h⟩ := h
    exact hq.not_ge (le_nishimoriCriticalPoint ⟨hq0, hqp.trans hp⟩
      (isNishimoriOrdered_of_rectTells hq0 (by linarith) hb h)))
  exact correlationsDecay_of_not_tells (hq0.trans hqp) (by linarith) hε h

/-- **Domain walls and spin correlations.** Between `0` and `1 / 2` and away from the critical
point, the domain walls order the random-bond Ising model on the Nishimori line exactly when it is
not disordered, in the sense that the correlations of its spins do not decay with the distance. -/
theorem isDomainWallOrdered_iff_not_correlationsDecay (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hne : p ≠ nishimoriCriticalPoint) :
    ToricCode.IsDomainWallOrdered p ↔ ¬CorrelationsDecay (nishimoriCoupling p) p := by
  refine ⟨fun h h' => ?_, fun h => ?_⟩
  · obtain ⟨c, hc, h''⟩ := exists_le_meanSpinCorrelation_of_lt hp.1
      ((le_nishimoriCriticalPoint hp h).lt_of_ne hne)
    obtain ⟨R, hR⟩ := h' c hc
    obtain ⟨n, hn, hn'⟩ := ((h'' (R + 1, 0) (by rw [Ne, Prod.mk_eq_zero]; omega)).and
      (eventually_ge_atTop (2 * (R + 1)))).exists
    refine (hn.trans (le_abs_self _)).not_gt (hR n 0 _ (le_max_of_le_left ?_))
    rw [sub_zero, (ZMod.valMinAbs_spec _ (R + 1 : ℤ)).2 ⟨rfl, by constructor <;> omega⟩]
    omega
  · obtain ⟨q, hq, hpq, h'⟩ := exists_isDomainWallOrdered hp.1
      (hne.lt_of_le (not_lt.1 fun h' => h (correlationsDecay_of_gt h' hp.2)))
    exact (order_of_order hq ⟨hp.1, hpq⟩ (.inl h')).1

set_option linter.deprecated false in
/-- **Order is order of the spins.** Between `0` and `1 / 2` and away from the critical point, the
random-bond Ising model on the Nishimori line is ordered, as its domain walls measure it, exactly
when it is not in the disordered phase, in which the correlation of two spins tends to zero with
their distance. -/
theorem isNishimoriOrdered_iff_not_correlationsDecay (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hne : p ≠ nishimoriCriticalPoint) :
    ToricCode.IsNishimoriOrdered p ↔ ¬CorrelationsDecay (nishimoriCoupling p) p :=
  isDomainWallOrdered_iff_not_correlationsDecay hp hne

end AdditionalLemmas.RandomBond
