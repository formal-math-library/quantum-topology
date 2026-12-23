/-
One order more for the velocity of a solution on the two sides of a time.
-/
import Canon.InstantonFloer.Closed.Proofs.Trajectory.CrossingRounds
import Canon.InstantonFloer.Closed.Proofs.Trajectory.CrossingSides

/-!
# One order more

When a gauge limit is approximated by smooth functions bounded in the order `n + 1`, its gluing
map is bounded in the order `n` with its defect of commutation.  So a velocity square integrable
in the order `n ≥ 2` up to the time gains one order where the map is the inclusion.

## Main results

* `FarTopology.InstantonClosed.IsGaugeLimit.exists_sum_sq_pow_le`: the gluing map in an order.
* `FarTopology.InstantonClosed.IsCrossingFlow.HasOrder`: square integrability in an order.
* `FarTopology.InstantonClosed.IsCrossingFlow.exists_order_succ`: one order more on a side.
-/

open Set Module MeasureTheory Filter InstantonFloer.Closed UniformSpace
open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- A bilinear map of operators on the diagonal, applied, at two arguments. -/
theorem norm_bilin_diag_apply_sub_le {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Q : E →L[ℝ] E →L[ℝ] V →L[ℝ] W) {q q' : E} {z : V} {S B : ℝ} (hq : ‖q‖ ≤ S) (hq' : ‖q'‖ ≤ 1)
    (hz : ‖z‖ ≤ B) : ‖Q q q z - Q q' q' z‖ ≤ ‖Q‖ * (S + 1) * B * ‖q - q'‖ := by
  rw [← _root_.sub_apply, show Q q q - Q q' q' = Q (q - q') q + Q q' (q - q') by
    rw [map_sub, map_sub, _root_.sub_apply]; abel]
  have hS : 0 ≤ S := (norm_nonneg q).trans hq
  refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ((norm_add_le _ _).trans
    (add_le_add ((Q.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_left hq (by positivity)))
      ((Q.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hq' (norm_nonneg Q)) (norm_nonneg _))))) hz
    (norm_nonneg _) (by positivity))).trans_eq ?_
  ring

/-- Bounds in an order of a map and of its defect of commutation. -/
def IsOrderBounded {ι : Type*} (b : HilbertBasis ι ℝ (Completion (PairFields e))) (lam : ι → ℝ)
    (n : ℕ) (G : PairFields e →L[ℝ] Completion (PairFields e)) : Prop :=
  ∃ C, ∀ (F : Finset ι) z,
    ∑ k ∈ F, (lam k ^ n * ⟪b k, G z⟫) ^ 2 ≤ C * powerSum (zeroHessian e) n z ^ 2 ∧
    ∑ k ∈ F, (lam k ^ n * crossingDefect b lam (zeroHessian e) G k z) ^ 2 ≤
      C * powerSum (zeroHessian e) n z ^ 2

variable {ι : Type*} {b : HilbertBasis ι ℝ (Completion (PairFields e))} {ek : ι → PairFields e}
  {lam : ι → ℝ} (hek : ∀ k, (ek k : Completion (PairFields e)) = b k)
  (heig : ∀ k, zeroHessian e (ek k) = lam k • ek k)

include hek heig in
/-- The inclusion is bounded in every order, without defect. -/
theorem isOrderBounded_toCompl (n : ℕ) :
    IsOrderBounded b lam n (Completion.toComplL : PairFields e →L[ℝ] _) := by
  have hsymm := isSymmetric_extendedHessianEnd (e := e) isConnection_trivial
  refine ⟨1, fun F z => ⟨?_, ?_⟩⟩
  · rw [one_mul]
    calc ∑ k ∈ F, (lam k ^ n * ⟪b k, Completion.toComplL z⟫) ^ 2
        = ∑ k ∈ F, ⟪b k, (((zeroHessian e) ^ n) z : Completion (PairFields e))⟫ ^ 2 :=
          Finset.sum_congr rfl fun k _ => by
            rw [inner_pow_coe hsymm hek heig]; simp
      _ ≤ _ := by
          refine (sum_sq_coeff_le (b := b) F _).trans ?_
          rw [Completion.norm_coe]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_pow_le_powerSum _ le_rfl z) 2
  · refine le_of_eq_of_le (Finset.sum_eq_zero fun k _ => ?_) (by positivity)
    have h := inner_pow_coe hsymm hek heig 1 k z
    simp only [pow_one] at h
    simp [crossingDefect, h]

namespace IsGaugeLimit

variable {g : ℕ → M → ℍ[ℝ]} {φ : M → ℍ[ℝ]} {η : Fin 3 → M → ℍ[ℝ]} (hg : IsGaugeLimit e g φ η)

include hg in
omit [T2Space M] in
/-- Approximants bounded in the supremum give the same gluing map. -/
theorem tendsto_mulEndField_of_approximants
    {G : PairFields e →L[ℝ] Completion (PairFields e)} (hG : hg.HasLimitMap G)
    {χ : ℕ → M → ℍ[ℝ]} (hχ : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (χ k)) {S : ℝ}
    (hS : ∀ k x, ‖χ k x‖ ≤ S)
    (hlim : Tendsto (fun k => meanNorm e.toFun (χ k - g k)) atTop (𝓝 0)) (z : PairFields e) :
    Tendsto (fun m => (mulEndField e.isFrame (conjEndField (χ m)) (contMDiff_conjEndField (hχ m)) z :
      Completion (PairFields e))) atTop (𝓝 (G z)) := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    z.contMDiff.continuous.continuousOn
  have hS' : ∀ k x, ‖χ k x‖ ≤ |S| := fun k x => (hS k x).trans (le_abs_self S)
  have h0 : Tendsto (fun m => (mulEndField e.isFrame (conjEndField (χ m))
      (contMDiff_conjEndField (hχ m)) z : Completion (PairFields e)) - hg.conjMap m z) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm (a := fun m =>
      ‖conjPairValue‖ * (|S| + 1) * |B| * meanNorm e.toFun (χ m - g m)) (fun m => ?_)
      (by simpa using hlim.const_mul _)
    rw [← Completion.coe_sub, Completion.norm_coe, FrameFields.norm_eq]
    refine meanNorm_le_mul e.isFrame ((hχ m).continuous.sub (hg.mem_gaugeGroup m).1.continuous)
      (by positivity) fun x => ?_
    exact norm_bilin_diag_apply_sub_le conjPairValue (hS' m x) ((hg.mem_gaugeGroup m).2 x).le
      ((hB x (mem_univ x)).trans (le_abs_self B))
  simpa using h0.add (hG z)

include hek heig hg in
/-- **The gluing map in an order from two on**, by approximants bounded in one order more. -/
theorem exists_sum_sq_pow_le [ConnectedSpace M] {n : ℕ} (hn : 2 ≤ n)
    {G : PairFields e →L[ℝ] Completion (PairFields e)} (hG : hg.HasLimitMap G)
    {χ : ℕ → M → ℍ[ℝ]} (hχ : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (χ k)) {C : ℝ}
    (hb : ∀ k, jetNorm e.toFun (n + 1) (χ k) ≤ C)
    (hlim : Tendsto (fun k => meanNorm e.toFun (χ k - g k)) atTop (𝓝 0)) :
    IsOrderBounded b lam n G := by
  set T := zeroHessian e
  have hsymm := isSymmetric_extendedHessianEnd (e := e) isConnection_trivial
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e) isConnection_trivial
  have hfin := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)
  obtain ⟨S, hS, hsup⟩ := exists_norm_le_jetNorm (V := ℍ[ℝ]) e.isFrame hfin
  obtain ⟨Q, hQ, hQb⟩ := exists_jetNorm_bilin_le e.isFrame hfin conjPairValue (n + 1) (by omega)
  obtain ⟨W, hW, hWb⟩ := exists_jetNorm_bilin_le e.isFrame hfin
    (ContinuousLinearMap.id ℝ (imaginaryValues →L[ℝ] imaginaryValues)) n hn
  obtain ⟨K, hK, hKb⟩ := exists_jetNorm_commutator_le e.isFrame (σ := imaginarySymbol) hY hfin hn
  obtain ⟨p₁, hp₁, hpow⟩ := exists_powerSum_le_jetNorm (e := e) isConnection_trivial n
  obtain ⟨p₂, hp₂, hjet⟩ := exists_jetNorm_le_powerSum (e := e) isConnection_trivial n
  set R : ℕ → End ℝ (PairFields e) := fun m =>
    mulEndField e.isFrame (conjEndField (χ m)) (contMDiff_conjEndField (hχ m))
  -- the approximants have the same limit
  have hR : ∀ z, Tendsto (fun m => (R m z : Completion (PairFields e))) atTop (𝓝 (G z)) :=
    hg.tendsto_mulEndField_of_approximants hG hχ (S := S * |C|)
      (fun k x => (hsup _ (hχ k) x).trans (mul_le_mul_of_nonneg_left
        (((jetNorm_mono (by omega) _).trans (hb k)).trans (le_abs_self C)) hS)) hlim
  -- bounds uniform in the approximant
  set J := Q * (|C| * |C|)
  have hJ : 0 ≤ J := by positivity
  have hRj : ∀ m, jetNorm e.toFun (n + 1) (conjEndField (χ m)) ≤ J := fun m =>
    (hQb _ (hχ m) _ (hχ m)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul ((hb m).trans (le_abs_self C)) ((hb m).trans (le_abs_self C))
        (jetNorm_nonneg _ _) (abs_nonneg C)) hQ)
  have h1 : ∀ m z, powerSum T n (R m z) ≤ p₁ * (W * (J * p₂)) * powerSum T n z := fun m z => by
    refine (hpow _).trans ?_
    rw [mul_assoc p₁, mul_assoc W, mul_assoc J]
    refine mul_le_mul_of_nonneg_left ?_ hp₁
    exact (hWb _ (contMDiff_conjEndField (hχ m)) _ z.contMDiff).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul ((jetNorm_mono n.le_succ _).trans (hRj m)) (hjet z) (jetNorm_nonneg _ _) hJ) hW)
  have h2 : ∀ m z, powerSum T n (T (R m z) - R m (T z)) ≤
      p₁ * (K * (J * p₂)) * powerSum T n z := fun m z => by
    refine (hpow _).trans ?_
    rw [mul_assoc p₁, mul_assoc K, mul_assoc J]
    refine mul_le_mul_of_nonneg_left ?_ hp₁
    refine le_of_eq_of_le (congrArg (jetNorm e.toFun n) (funext fun x => ?_))
      ((hKb _ (contMDiff_conjEndField (hχ m)) (fun i x p => imaginarySymbol_conjPairValue i _ p) _
        z.contMDiff).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul (hRj m) (hjet z) (jetNorm_nonneg _ _) hJ) hK))
    rw [FrameFields.coe_sub, Pi.sub_apply]
    simp only [R, T, mulEndField_apply, hD]
    rfl
  have hbound : ∀ (F : Finset ι) (u : ℕ → PairFields e) (c : ι → ℝ) (D : ℝ),
      (∀ k, Tendsto (fun m => ⟪b k, (((T ^ n) (u m)) : Completion (PairFields e))⟫) atTop
        (𝓝 (c k))) → (∀ m, powerSum T n (u m) ≤ D) → ∑ k ∈ F, c k ^ 2 ≤ D ^ 2 := by
    intro F u c D hc hD'
    refine le_of_tendsto (tendsto_finsetSum F fun k _ => (hc k).pow 2)
      (Eventually.of_forall fun m => (sum_sq_coeff_le (b := b) F _).trans ?_)
    rw [Completion.norm_coe]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_pow_le_powerSum _ le_rfl _).trans (hD' m)) 2
  refine ⟨(p₁ * (W * (J * p₂))) ^ 2 + (p₁ * (K * (J * p₂))) ^ 2, fun F z => ⟨?_, ?_⟩⟩
  · refine (hbound F (fun m => R m z) (fun k => lam k ^ n * ⟪b k, G z⟫) _ (fun k => ?_)
      fun m => h1 m z).trans ?_
    · simp only [T, inner_pow_coe hsymm hek heig]
      exact (tendsto_const_nhds.inner (hR z)).const_mul _
    · rw [mul_pow, add_mul]
      exact le_add_of_nonneg_right (by positivity)
  · refine (hbound F (fun m => T (R m z) - R m (T z))
      (fun k => lam k ^ n * crossingDefect b lam T G k z) _ (fun k => ?_) fun m => h2 m z).trans ?_
    · simp only [T, inner_pow_coe hsymm hek heig]
      refine Tendsto.const_mul _ ((((tendsto_const_nhds (x := b k)).inner (hR z)).const_mul
        (lam k)).sub ((tendsto_const_nhds (x := b k)).inner (hR (T z))) |>.congr fun m => ?_)
      have h := inner_pow_coe hsymm hek heig 1 k (R m z)
      simp only [pow_one] at h
      rw [Completion.coe_sub, inner_sub_right, h]
    · rw [mul_pow, add_mul]
      exact le_add_of_nonneg_left (by positivity)

end IsGaugeLimit

namespace IsCrossingFlow

variable {P : PerturbationFamily e} {π : P.Element} {A : ℝ → Form M} {a c t₀ : ℝ}
  (hc : IsCrossingFlow P π A a c t₀)

/-- The velocity is square integrable in the order `n` up to the time, inside the interval. -/
def HasOrder (_hc : IsCrossingFlow P π A a c t₀) (n : ℕ) : Prop :=
  ∀ a' b', a < a' → a' < t₀ → t₀ < b' → b' < c → ∃ C, ∀ s t, s ≤ t →
    Icc s t ⊆ Ioo a' b' \ {t₀} →
      ∫ x in s..t, powerSum (zeroHessian e) n (velocityField e A x) ^ 2 ≤ C

include hc

omit [T2Space M] in
/-- An order gives a bound of the connection in that order. -/
theorem exists_powerSum_difference_le {n : ℕ} (hn : hc.HasOrder n) {a' b' : ℝ} (ha : a < a')
    (hat : a' < t₀) (htb : t₀ < b') (hb : b' < c) :
    ∃ C, ∀ x ∈ Ioo a' b' \ {t₀}, powerSum (zeroHessian e) n (differenceField e 0 A x) ≤ C := by
  obtain ⟨C, hC⟩ := hn a' b' ha hat htb hb
  set T := zeroHessian e
  set rl := (a' + t₀) / 2
  set rr := (t₀ + b') / 2
  refine ⟨(powerSum T n (differenceField e 0 A rl) + powerSum T n (differenceField e 0 A rr)) +
    (n + 1) * ((b' - a') + C), fun x hx => ?_⟩
  obtain ⟨r, hr, hside, hle⟩ : ∃ r ∈ Ioo a' b', 0 < (r - t₀) * (x - t₀) ∧
      powerSum T n (differenceField e 0 A r) ≤
        powerSum T n (differenceField e 0 A rl) + powerSum T n (differenceField e 0 A rr) := by
    rcases lt_or_gt_of_ne (show x ≠ t₀ from hx.2) with h | h
    · exact ⟨rl, ⟨by simp only [rl]; linarith, by simp only [rl]; linarith⟩,
        mul_pos_of_neg_of_neg (by simp only [rl]; linarith) (sub_neg.2 h),
        le_add_of_nonneg_right (powerSum_nonneg _ _ _)⟩
    · exact ⟨rr, ⟨by simp only [rr]; linarith, by simp only [rr]; linarith⟩,
        mul_pos (by simp only [rr]; linarith) (sub_pos.2 h),
        le_add_of_nonneg_left (powerSum_nonneg _ _ _)⟩
  have hsub : uIcc r x ⊆ Ioo a' b' \ {t₀} := fun y hy => by
    have h1 := ordConnected_Ioo.uIcc_subset hr hx.1 hy
    have hr' : r ∈ Ioo a c := ⟨ha.trans hr.1, hr.2.trans hb⟩
    have hx' : x ∈ Ioo a c := ⟨ha.trans hx.1.1, hx.1.2.trans hb⟩
    exact ⟨h1, (hc.uIcc_subset hr' hx' hside hy).2⟩
  have hsub' : uIcc r x ⊆ Ioo a c \ {t₀} := hsub.trans fun y hy =>
    ⟨⟨ha.trans hy.1.1, hy.1.2.trans hb⟩, hy.2⟩
  have hj : ∀ j ∈ Finset.range (n + 1), ‖(T ^ j) (differenceField e 0 A x)‖ ≤
      ‖(T ^ j) (differenceField e 0 A r)‖ + ((b' - a') + C) := fun j hj => by
    refine (norm_le_norm_add_norm_sub' _ ((T ^ j) (differenceField e 0 A r))).trans
      (add_le_add le_rfl ((hc.norm_pow_sub_le_abs_integral j hsub').trans ?_))
    set u := min r x
    set w := max r x
    have huw : u ≤ w := min_le_max
    have hI : Icc u w ⊆ Ioo a' b' \ {t₀} := hsub
    have hI' : Icc u w ⊆ Ioo a c \ {t₀} := hsub'
    have hp := ((hc.continuousOn_pow j).mono hI').norm
    have hsum : ContinuousOn (fun y => powerSum T n (velocityField e A y)) (Icc u w) :=
      continuousOn_finsetSum _ fun i _ => ((hc.continuousOn_pow i).mono hI').norm
    have hq : IntervalIntegrable (fun y => powerSum T n (velocityField e A y) ^ 2) volume u w :=
      (hsum.pow 2).intervalIntegrable_of_Icc huw
    rw [intervalIntegral.abs_integral_eq_abs_integral_uIoc, uIoc, ← intervalIntegral.integral_of_le huw,
      abs_of_nonneg (intervalIntegral.integral_nonneg huw fun y _ => norm_nonneg _)]
    calc ∫ y in u..w, ‖(T ^ j) (velocityField e A y)‖
        ≤ ∫ y in u..w, (1 + powerSum T n (velocityField e A y) ^ 2) := by
          refine intervalIntegral.integral_mono_on huw (hp.intervalIntegrable_of_Icc huw)
            (intervalIntegrable_const.add hq) fun y _ => ?_
          have h := norm_pow_le_powerSum T (Nat.le_of_lt_succ (Finset.mem_range.1 hj))
            (velocityField e A y)
          nlinarith [sq_nonneg (powerSum T n (velocityField e A y) - 1)]
      _ = (w - u) + ∫ y in u..w, powerSum T n (velocityField e A y) ^ 2 := by
          rw [intervalIntegral.integral_add intervalIntegrable_const hq]
          simp
      _ ≤ _ := add_le_add (by
          linarith [(hI (left_mem_Icc.2 huw)).1.1, (hI (right_mem_Icc.2 huw)).1.2]) (hC u w huw hI)
  refine (Finset.sum_le_sum hj).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  exact add_le_add hle le_rfl

/-- The forcing in an order from two on. -/
theorem exists_powerSum_force_le [ConnectedSpace M] {n : ℕ} (h2 : 2 ≤ n) (hn : hc.HasOrder n)
    {a' b' : ℝ} (ha : a < a') (hat : a' < t₀) (htb : t₀ < b') (hb : b' < c) :
    ∃ C, ∀ x ∈ Ioo a' b' \ {t₀},
      powerSum (zeroHessian e) n (velocityField e (formVelocity A) x -
        zeroHessian e (velocityField e A x)) ≤
        C * powerSum (zeroHessian e) n (velocityField e A x) := by
  obtain ⟨D, hD⟩ := hc.exists_powerSum_difference_le hn ha hat htb hb
  obtain ⟨p₁, hp₁, hpow⟩ := exists_powerSum_le_jetNorm (e := e) isConnection_trivial n
  obtain ⟨p₂, hp₂, hjet⟩ := exists_jetNorm_le_powerSum (e := e) isConnection_trivial n
  obtain ⟨K, hK, hKb⟩ := exists_jetNorm_force_le (e := e) P π h2
  refine ⟨p₁ * (K * (1 + p₂ * D) ^ n * p₂), fun x hx => ?_⟩
  have hxU : x ∈ Ioo a c \ {t₀} := ⟨⟨ha.trans hx.1.1, hx.1.2.trans hb⟩, hx.2⟩
  obtain ⟨hv, hvf, hforce⟩ := hc.force_eq hxU
  have hDx : differenceField e 0 A x = formField e (A x) (hc.isConnection x hxU) := by
    simp only [differenceField]
    rw [dif_pos (by simpa using hc.isConnection x hxU)]
    simp only [sub_zero]
  rw [hforce, mul_assoc p₁, mul_assoc (K * _)]
  refine (hpow _).trans (mul_le_mul_of_nonneg_left ?_ hp₁)
  have ha0 := jetNorm_nonneg (e := e.toFun) n ⇑(formField e (A x) (hc.isConnection x hxU))
  have hle : jetNorm e.toFun n ⇑(formField e (A x) (hc.isConnection x hxU)) ≤ p₂ * D := by
    rw [← hDx]
    exact (hjet _).trans (mul_le_mul_of_nonneg_left (hD x hx) hp₂)
  refine (hKb _ hv).trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by linarith) (by linarith) n) hK) ?_ (jetNorm_nonneg _ _)
    (mul_nonneg hK (pow_nonneg (by linarith) n)))
  rw [← hvf]
  exact hjet _

include hek heig in
/-- **One order more** on the part of the interval where the map is the inclusion. -/
theorem exists_order_succ [ConnectedSpace M] [Countable ι] {n : ℕ} (h2 : 2 ≤ n)
    (hn : hc.HasOrder n) {G₁ G₂ : PairFields e →L[ℝ] Completion (PairFields e)}
    (hG₁ : IsOrderBounded b lam n G₁) (hG₂ : IsOrderBounded b lam n G₂)
    (hlim : ∀ k, ∃ l, Tendsto (fun t => ⟪b k, sideMap G₁ G₂ t₀ t (velocityField e A t)⟫)
      (𝓝[≠] t₀) (𝓝 l))
    {a' b' : ℝ} (ha : a < a') (hat : a' < t₀) (htb : t₀ < b') (hb : b' < c) :
    ∃ C, ∀ s t, s ≤ t → Icc s t ⊆ Ioo a' b' \ {t₀} →
      (∀ x ∈ Icc s t, ∀ z, sideMap G₁ G₂ t₀ x z = (z : Completion (PairFields e))) →
        ∫ x in s..t, powerSum (zeroHessian e) (n + 1) (velocityField e A x) ^ 2 ≤ C := by
  set T := zeroHessian e
  set p := velocityField e A
  set g := fun t => velocityField e (formVelocity A) t - T (p t)
  set a₀ := (a + a') / 2 with ha₀def
  set b₀ := (b' + c) / 2 with hb₀def
  have ha₀ : a < a₀ ∧ a₀ < a' := ⟨by linarith, by linarith⟩
  have hb₀ : b' < b₀ ∧ b₀ < c := ⟨by linarith, by linarith⟩
  obtain ⟨C, hC⟩ := hn a₀ b₀ ha₀.1 (by linarith) (by linarith) hb₀.2
  obtain ⟨Cg, hCg⟩ := hc.exists_powerSum_force_le h2 hn ha₀.1
    (show a₀ < t₀ by linarith) (show t₀ < b₀ by linarith) hb₀.2
  obtain ⟨C₁, hC₁⟩ := hG₁
  obtain ⟨C₂, hC₂⟩ := hG₂
  set B := |C₁| + |C₂|
  have hsum : ContinuousOn (fun y => powerSum T n (p y)) (Ioo a c \ {t₀}) :=
    continuousOn_finsetSum _ fun i _ => (hc.continuousOn_pow i).norm
  have hU : IntervalIntegrable (fun y => powerSum T n (p y) ^ 2) volume a₀ b₀ := by
    refine IntervalIntegrable.trans (b := t₀) ?_ ?_ <;>
      refine intervalIntegrable_of_bounded_inner (C := C) (by linarith) ((hsum.pow 2).mono ?_)
        (fun x _ => sq_nonneg _) fun s t hs hst ht => hC s t hst ?_
    all_goals
      intro x hx
      refine ⟨⟨?_, ?_⟩, fun h => ?_⟩
      · linarith [hx.1]
      · linarith [hx.2]
      · rw [mem_singleton_iff] at h
        subst h
        linarith [hx.1, hx.2]
  have hB : ∀ (t : ℝ) (F : Finset ι) (z : PairFields e),
      ∑ k ∈ F, (lam k ^ n * ⟪b k, sideMap G₁ G₂ t₀ t z⟫) ^ 2 ≤ B * powerSum T n z ^ 2 ∧
      ∑ k ∈ F, (lam k ^ n * crossingDefect b lam T (sideMap G₁ G₂ t₀ t) k z) ^ 2 ≤
        B * powerSum T n z ^ 2 := fun t F z => by
    simp only [sideMap]
    split_ifs
    · exact ⟨(hC₁ F z).1.trans (mul_le_mul_of_nonneg_right ((le_abs_self C₁).trans
        (le_add_of_nonneg_right (abs_nonneg C₂))) (sq_nonneg _)),
        (hC₁ F z).2.trans (mul_le_mul_of_nonneg_right ((le_abs_self C₁).trans
        (le_add_of_nonneg_right (abs_nonneg C₂))) (sq_nonneg _))⟩
    · exact ⟨(hC₂ F z).1.trans (mul_le_mul_of_nonneg_right ((le_abs_self C₂).trans
        (le_add_of_nonneg_left (abs_nonneg C₁))) (sq_nonneg _)),
        (hC₂ F z).2.trans (mul_le_mul_of_nonneg_right ((le_abs_self C₂).trans
        (le_add_of_nonneg_left (abs_nonneg C₁))) (sq_nonneg _))⟩
  obtain ⟨E, hE⟩ := (hc.isGluedSolution hlim).exists_pow_bound
    (isSymmetric_extendedHessianEnd isConnection_trivial) hek heig n
    (U := fun y => B * powerSum T n (p y) ^ 2)
    (V := fun y => 2 * B * (Cg ^ 2 + 1) * powerSum T n (p y) ^ 2)
    ha₀.1 ha₀.2 (show a' ≤ b' by linarith) hb₀.1 hb₀.2 (hU.const_mul B) (hU.const_mul _)
    (fun F t _ _ => (hB t F _).1) fun F t ht hne => by
      refine (Finset.sum_le_sum fun k _ => ?_).trans (le_of_eq_of_le
        (Finset.sum_add_distrib (f := fun k => 2 * (lam k ^ n *
            ⟪b k, sideMap G₁ G₂ t₀ t (g t)⟫) ^ 2)
          (g := fun k => 2 * (lam k ^ n * crossingDefect b lam T (sideMap G₁ G₂ t₀ t) k (p t)) ^ 2))
        ?_)
      · rw [crossingForce, mul_sub]
        nlinarith [sq_nonneg (lam k ^ n * ⟪b k, sideMap G₁ G₂ t₀ t (g t)⟫ +
          lam k ^ n * crossingDefect b lam T (sideMap G₁ G₂ t₀ t) k (p t))]
      · rw [← Finset.mul_sum, ← Finset.mul_sum]
        have hg2 : powerSum T n (g t) ^ 2 ≤ Cg ^ 2 * powerSum T n (p t) ^ 2 := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (powerSum_nonneg _ _ _) (hCg t ⟨ht, hne⟩) 2
        nlinarith [(hB t F (g t)).1, (hB t F (p t)).2, mul_le_mul_of_nonneg_left hg2
          (show 0 ≤ B by positivity)]
  refine ⟨2 * E + 2 * C, fun s t hst hI hid => ?_⟩
  have hs' := (hI (left_mem_Icc.2 hst)).1
  have ht' := (hI (right_mem_Icc.2 hst)).1
  have hI' : Icc s t ⊆ Ioo a c \ {t₀} := fun x hx =>
    ⟨⟨by linarith [(hI hx).1.1], by linarith [(hI hx).1.2]⟩, (hI hx).2⟩
  have hcp : ContinuousOn (fun x => ‖(T ^ (n + 1)) (p x)‖ ^ 2) (Icc s t) :=
    ((hc.continuousOn_pow _).mono hI').norm.pow 2
  have hcn : IntervalIntegrable (fun x => powerSum T n (p x) ^ 2) volume s t :=
    ((hsum.pow 2).mono hI').intervalIntegrable_of_Icc hst
  have h1 : ∫ x in s..t, ‖(T ^ (n + 1)) (p x)‖ ^ 2 ≤ E :=
    hE s t hs'.1.le hst ht'.2.le (fun x hx => (hI hx).2) hid hcp
  have h2' : ∫ x in s..t, powerSum T n (p x) ^ 2 ≤ C := hC s t hst fun x hx =>
    ⟨⟨by linarith [(hI hx).1.1], by linarith [(hI hx).1.2]⟩, (hI hx).2⟩
  have hsplit : ∀ x, powerSum T (n + 1) (p x) = powerSum T n (p x) + ‖(T ^ (n + 1)) (p x)‖ :=
    fun x => Finset.sum_range_succ _ _
  calc ∫ x in s..t, powerSum T (n + 1) (p x) ^ 2
      ≤ ∫ x in s..t, (2 * ‖(T ^ (n + 1)) (p x)‖ ^ 2 + 2 * powerSum T n (p x) ^ 2) := by
        have hc1 : ContinuousOn (fun x => powerSum T (n + 1) (p x) ^ 2) (Icc s t) :=
          ((continuousOn_finsetSum _ fun i _ => ((hc.continuousOn_pow i).mono hI').norm)).pow 2
        refine intervalIntegral.integral_mono_on hst (hc1.intervalIntegrable_of_Icc hst)
          (((hcp.intervalIntegrable_of_Icc hst).const_mul 2).add (hcn.const_mul 2)) fun x _ => ?_
        rw [hsplit]
        nlinarith [sq_nonneg (powerSum T n (p x) - ‖(T ^ (n + 1)) (p x)‖)]
    _ ≤ _ := by
        rw [intervalIntegral.integral_add ((hcp.intervalIntegrable_of_Icc hst).const_mul 2)
          (hcn.const_mul 2), intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
        linarith

end IsCrossingFlow

end FarTopology.InstantonClosed
