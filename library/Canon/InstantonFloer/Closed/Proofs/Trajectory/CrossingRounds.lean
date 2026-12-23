/-
The first two rounds for the velocity of a solution on the two sides of a time.
-/
import Canon.InstantonFloer.Closed.Proofs.Trajectory.CrossingFields
import Canon.InstantonFloer.Closed.Proofs.Trajectory.CrossingVelocity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.CrossingGlue
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.CrossingLimit

/-!
# The first rounds

A solution with bounded velocity off a time, glued across it by isometric maps, has a velocity
bounded in the first order and a second velocity square integrable in the first order on the
side where the map is the inclusion.  A bound of Grönwall then bounds the connection in the second
order and makes the velocity square integrable in the second order.

## Main results

* `FarTopology.InstantonClosed.IsCrossingFlow`: a solution with bounded velocity off a time.
* `FarTopology.InstantonClosed.IsCrossingFlow.exists_first_round`: the first order.
* `FarTopology.InstantonClosed.IsCrossingFlow.exists_second_round`: the second order.
-/

open Set Module MeasureTheory Filter InstantonFloer.Closed UniformSpace
open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The extended Hessian at the product connection. -/
abbrev zeroHessian (e : OrientedFrame o) : End ℝ (PairFields e) :=
  extendedHessianEnd isConnection_trivial

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {e : OrientedFrame o}

/-- An increment is bounded by the integral of the derivative, in a space that need not be
complete. -/
theorem norm_sub_le_abs_integral {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {F F' : ℝ → S} {r x : ℝ} (hF : ∀ y ∈ uIcc r x, HasDerivAt F (F' y) y)
    (hF' : ContinuousOn F' (uIcc r x)) : ‖F x - F r‖ ≤ |∫ y in r..x, ‖F' y‖| := by
  set L : S →L[ℝ] Completion S := Completion.toComplL
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => L (F y))
    (fun y hy => L.hasFDerivAt.comp_hasDerivAt y (hF y hy))
    (L.continuous.comp_continuousOn hF').intervalIntegrable
  have h' := intervalIntegral.norm_integral_le_abs_integral_norm (μ := volume) (a := r) (b := x)
    (f := fun y => L (F' y))
  rw [h, ← map_sub] at h'
  simpa [L] using h'

/-- A function bounded by a square integrable one and a multiple of its integral from a time is
square integrable. -/
theorem exists_integral_sq_le_of_le_abs_integral {f q : ℝ → ℝ} {c d r α L C : ℝ}
    (hr : r ∈ Ioo c d) (hF : ContinuousOn f (Ioo c d)) (hF0 : ∀ x ∈ Ioo c d, 0 ≤ f x)
    (hqc : ContinuousOn q (Ioo c d)) (hq0 : ∀ x ∈ Ioo c d, 0 ≤ q x) (hα : 0 ≤ α) (hL : 0 ≤ L)
    (key : ∀ x ∈ Ioo c d, f x ≤ α * (1 + q x) + L * |∫ y in r..x, f y|)
    (hq : ∀ s t, s ≤ t → Icc s t ⊆ Ioo c d → ∫ x in s..t, q x ^ 2 ≤ C) :
    ∃ C', ∀ s t, s ≤ t → Icc s t ⊆ Ioo c d → ∫ x in s..t, f x ^ 2 ≤ C' := by
  set G := Real.exp (L * (d - c)) * (α * (2 * (d - c) + C))
  have h0 : ∀ x ∈ Ioo c d, 0 ≤ α * (1 + q x) := fun x hx =>
    mul_nonneg hα (add_nonneg zero_le_one (hq0 x hx))
  have hint : ∀ {u w : ℝ}, u ≤ w → Icc u w ⊆ Ioo c d → w - u ≤ d - c →
      ∫ y in u..w, α * (1 + q y) ≤ α * (2 * (d - c) + C) := fun {u w} huw hI hlen' => by
    rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hα
    have hi : IntervalIntegrable (fun y => q y ^ 2) volume u w :=
      ((hqc.pow 2).mono hI).intervalIntegrable_of_Icc huw
    calc ∫ y in u..w, (1 + q y) ≤ ∫ y in u..w, (2 + q y ^ 2) := by
          refine intervalIntegral.integral_mono_on huw
            (((continuousOn_const.add hqc).mono hI).intervalIntegrable_of_Icc huw)
            (intervalIntegrable_const.add hi) fun y _ => ?_
          nlinarith [sq_nonneg (q y - 1)]
      _ = 2 * (w - u) + ∫ y in u..w, q y ^ 2 := by
          rw [intervalIntegral.integral_add intervalIntegrable_const hi]
          simp [mul_comm]
      _ ≤ _ := add_le_add (by linarith) (hq u w huw hI)
  have hbound : ∀ x ∈ Ioo c d, |∫ y in r..x, f y| ≤ G := fun x hx => by
    rcases le_total r x with h | h
    · have hI : Icc r x ⊆ Ioo c d := uIcc_of_le h ▸ ordConnected_Ioo.uIcc_subset hr hx
      rw [abs_of_nonneg (intervalIntegral.integral_nonneg h fun y hy => hF0 y (hI hy))]
      refine (intervalIntegral_le_of_le_add (p := fun y => α * (1 + q y)) h hL (hF.mono hI)
        (((continuousOn_const.mul (continuousOn_const.add hqc)).mono hI).intervalIntegrable_of_Icc h)
        (fun y hy => h0 y (hI (Ioo_subset_Icc_self hy))) fun y hy => ?_).trans ?_
      · refine (key y (hI (Ioo_subset_Icc_self hy))).trans_eq ?_
        rw [abs_of_nonneg (intervalIntegral.integral_nonneg hy.1.le fun z hz =>
          hF0 z (hI ⟨hz.1, hz.2.trans hy.2.le⟩))]
      · exact mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
          (by linarith [hx.2, hr.1]) hL)) (hint h hI (by linarith [hx.2, hr.1]))
          (intervalIntegral.integral_nonneg h fun y hy => h0 y (hI hy)) (Real.exp_pos _).le
    · have hI : Icc x r ⊆ Ioo c d := uIcc_of_ge h ▸ ordConnected_Ioo.uIcc_subset hr hx
      rw [intervalIntegral.integral_symm, abs_neg,
        abs_of_nonneg (intervalIntegral.integral_nonneg h fun y hy => hF0 y (hI hy))]
      refine (intervalIntegral_le_of_le_add_right (p := fun y => α * (1 + q y)) h hL (hF.mono hI)
        (((continuousOn_const.mul (continuousOn_const.add hqc)).mono hI).intervalIntegrable_of_Icc h)
        (fun y hy => h0 y (hI (Ioo_subset_Icc_self hy))) fun y hy => ?_).trans ?_
      · refine (key y (hI (Ioo_subset_Icc_self hy))).trans_eq ?_
        rw [intervalIntegral.integral_symm, abs_neg,
          abs_of_nonneg (intervalIntegral.integral_nonneg hy.2.le fun z hz =>
            hF0 z (hI ⟨hy.1.le.trans hz.1, hz.2⟩))]
      · exact mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
          (by linarith [hx.1, hr.2]) hL)) (hint h hI (by linarith [hx.1, hr.2]))
          (intervalIntegral.integral_nonneg h fun y hy => h0 y (hI hy)) (Real.exp_pos _).le
  set β := α + L * G
  refine ⟨2 * β ^ 2 * ((d - c) + C), fun s t hst hI => ?_⟩
  have hlen' : t - s ≤ d - c := by
    linarith [(hI (left_mem_Icc.2 hst)).1, (hI (right_mem_Icc.2 hst)).2]
  have hi : IntervalIntegrable (fun y => q y ^ 2) volume s t :=
    ((hqc.pow 2).mono hI).intervalIntegrable_of_Icc hst
  calc ∫ x in s..t, f x ^ 2 ≤ ∫ x in s..t, 2 * β ^ 2 * (1 + q x ^ 2) := by
        refine intervalIntegral.integral_mono_on hst
          (((hF.pow 2).mono hI).intervalIntegrable_of_Icc hst)
          ((intervalIntegrable_const.add hi).const_mul _) fun x hx => ?_
        have hG : 0 ≤ L * G := mul_nonneg hL ((abs_nonneg _).trans (hbound x (hI hx)))
        have hle : f x ≤ β * (1 + q x) := by
          refine (key x (hI hx)).trans ?_
          simp only [β]
          nlinarith [mul_le_mul_of_nonneg_left (hbound x (hI hx)) hL,
            mul_nonneg hG (hq0 x (hI hx))]
        refine (pow_le_pow_left₀ (hF0 x (hI hx)) hle 2).trans ?_
        rw [mul_pow]
        nlinarith [mul_le_mul_of_nonneg_left
          (show (1 + q x) ^ 2 ≤ 2 * (1 + q x ^ 2) by nlinarith [sq_nonneg (q x - 1)]) (sq_nonneg β)]
    _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [intervalIntegral.integral_add intervalIntegrable_const hi]
        simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
        exact add_le_add hlen' (hq s t hst hI)

/-- A solution with bounded velocity on a punctured interval. -/
structure IsCrossingFlow (P : PerturbationFamily e) (π : P.Element) (A : ℝ → Form M)
    (a b t₀ : ℝ) : Prop where
  /-- The time is after the beginning. -/
  lt_left : a < t₀
  /-- And before the end. -/
  lt_right : t₀ < b
  /-- The solution is smooth off the time. -/
  contMDiffOn : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
    (fun p : ℝ × M => A p.1 i p.2) ((Ioo a b \ {t₀}) ×ˢ univ)
  /-- Its values are connections. -/
  isConnection : ∀ t ∈ Ioo a b \ {t₀}, IsConnection (A t)
  /-- It solves the equation. -/
  flow : ∀ t ∈ Ioo a b \ {t₀}, formVelocity A t = vectorField P π (A t)
  /-- Its velocity is bounded. -/
  exists_bound : ∃ K, ∀ t ∈ Ioo a b \ {t₀}, ∀ i x, ‖vectorField P π (A t) i x‖ ≤ K

namespace IsCrossingFlow

variable {P : PerturbationFamily e} {π : P.Element} {A : ℝ → Form M} {a b t₀ : ℝ}
  (hc : IsCrossingFlow P π A a b t₀)

include hc

omit [CompactSpace M] in
/-- Two times on one side have the segment between them in the punctured interval. -/
theorem uIcc_subset {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b)
    (hst : 0 < (s - t₀) * (t - t₀)) : uIcc s t ⊆ Ioo a b \ {t₀} := fun x hx => by
  refine ⟨(ordConnected_Ioo.uIcc_subset hs ht) hx, fun h => ?_⟩
  rw [mem_singleton_iff] at h
  subst h
  rcases mem_uIcc.1 hx with h | h <;> nlinarith [h.1, h.2]

/-- The values and increments are bounded by the bound of the velocity. -/
theorem exists_bounds : ∃ K R : ℝ, 0 ≤ K ∧ 0 ≤ R ∧
    (∀ t ∈ Ioo a b \ {t₀}, ∀ i x, ‖formVelocity A t i x‖ ≤ K) ∧
    (∀ t ∈ Ioo a b \ {t₀}, ∀ i x, ‖A t i x‖ ≤ R) ∧
    ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, 0 < (s - t₀) * (t - t₀) →
      ∀ i x, ‖A t i x - A s i x‖ ≤ K * |t - s| := by
  obtain ⟨K, hK⟩ := hc.exists_bound
  have hv : ∀ t ∈ Ioo a b \ {t₀}, ∀ i x, ‖formVelocity A t i x‖ ≤ |K| := fun t ht i x => by
    rw [hc.flow t ht]
    exact (hK t ht i x).trans (le_abs_self K)
  have hinc : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, 0 < (s - t₀) * (t - t₀) →
      ∀ i x, ‖A t i x - A s i x‖ ≤ |K| * |t - s| := fun s hs t ht hst i x => by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => A r i x)
      (fun r hr => ((hasDerivAt_iterate_on (e := e) (isOpen_Ioo.sdiff isClosed_singleton) hc.contMDiffOn hc.isConnection 0
        (hc.uIcc_subset hs ht hst hr)).2 [] i x).1.hasDerivWithinAt)
      (fun r hr => hv r (hc.uIcc_subset hs ht hst hr) i x) (convex_uIcc s t) left_mem_uIcc
      right_mem_uIcc
  have hl : (a + t₀) / 2 ∈ Ioo a b \ {t₀} := ⟨⟨by linarith [hc.lt_left],
    by linarith [hc.lt_left, hc.lt_right]⟩, by simp; linarith [hc.lt_left]⟩
  have hr : (t₀ + b) / 2 ∈ Ioo a b \ {t₀} := ⟨⟨by linarith [hc.lt_left, hc.lt_right],
    by linarith [hc.lt_right]⟩, by simp; linarith [hc.lt_right]⟩
  choose Rl hRl using fun i => (isCompact_univ (X := M)).exists_bound_of_continuousOn
    ((hc.isConnection _ hl) i).1.continuous.continuousOn
  choose Rr hRr using fun i => (isCompact_univ (X := M)).exists_bound_of_continuousOn
    ((hc.isConnection _ hr) i).1.continuous.continuousOn
  refine ⟨|K|, ∑ i, (|Rl i| + |Rr i|) + |K| * (b - a), abs_nonneg K,
    add_nonneg (Finset.sum_nonneg fun i _ => by positivity)
      (mul_nonneg (abs_nonneg K) (by linarith [hc.lt_left, hc.lt_right])),
    hv, fun t ht i x => ?_, hinc⟩
  have hne : t ≠ t₀ := ht.2
  obtain ⟨m, hm, hmt, hmR⟩ : ∃ m ∈ Ioo a b, 0 < (m - t₀) * (t - t₀) ∧
      ‖A m i x‖ ≤ |Rl i| + |Rr i| := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨_, hl.1, mul_pos_of_neg_of_neg (by linarith [hc.lt_left]) (sub_neg.2 h),
        ((hRl i x (mem_univ x)).trans (le_abs_self _)).trans (le_add_of_nonneg_right (abs_nonneg _))⟩
    · exact ⟨_, hr.1, mul_pos (by linarith [hc.lt_right]) (sub_pos.2 h),
        ((hRr i x (mem_univ x)).trans (le_abs_self _)).trans (le_add_of_nonneg_left (abs_nonneg _))⟩
  have h1 : |t - m| ≤ b - a :=
    abs_le.2 ⟨by linarith [ht.1.1, hm.2], by linarith [ht.1.2, hm.1]⟩
  refine (norm_le_norm_add_norm_sub' (A t i x) (A m i x)).trans (add_le_add (hmR.trans
    (Finset.single_le_sum (f := fun i => |Rl i| + |Rr i|) (fun i _ => by positivity)
      (Finset.mem_univ i))) ?_)
  exact (hinc m hm t ht.1 hmt i x).trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg K))

variable [T2Space M]

omit [T2Space M] in
/-- The powers of the velocity are continuous. -/
theorem continuousOn_pow (j : ℕ) :
    ContinuousOn (fun t => ((zeroHessian e) ^ j) (velocityField e A t)) (Ioo a b \ {t₀}) :=
  fun _ ht => (hasDerivAt_pow_velocityField (isOpen_Ioo.sdiff isClosed_singleton) hc.contMDiffOn hc.isConnection
    isConnection_trivial j ht).continuousAt.continuousWithinAt

/-- The right hand side as the bracket with the connection and the derivative of the gradient. -/
theorem force_eq {t : ℝ} (ht : t ∈ Ioo a b \ {t₀}) :
    ∃ hv : IsConnection (formVelocity A t), velocityField e A t = formField e _ hv ∧
      velocityField e (formVelocity A) t - zeroHessian e (velocityField e A t) =
        Cylinder.bracketMap (formField e (A t) (hc.isConnection t ht)) (formField e _ hv) +
          gradientDerivEnd P π (hc.isConnection t ht) (formField e _ hv) := by
  obtain ⟨hv, hvf⟩ := velocityField_eq (e := e) (isOpen_Ioo.sdiff isClosed_singleton) hc.contMDiffOn hc.isConnection ht
  refine ⟨hv, hvf, ?_⟩
  rw [velocityForce_eq (isOpen_Ioo.sdiff isClosed_singleton) hc.contMDiffOn hc.isConnection hc.flow isConnection_trivial ht,
    hvf, differenceField, dif_pos (by simpa using hc.isConnection t ht)]
  simp only [sub_zero]

omit [T2Space M] in
/-- The glued velocity is a glued solution. -/
theorem isGluedSolution {ι : Type*} {bas : HilbertBasis ι ℝ (Completion (PairFields e))}
    {G₁ G₂ : PairFields e →L[ℝ] Completion (PairFields e)}
    (hlim : ∀ k, ∃ l, Tendsto (fun t => ⟪bas k, sideMap G₁ G₂ t₀ t (velocityField e A t)⟫)
      (𝓝[≠] t₀) (𝓝 l)) :
    IsGluedSolution bas (zeroHessian e) G₁ G₂ (velocityField e A)
      (fun t => velocityField e (formVelocity A) t - zeroHessian e (velocityField e A t))
      a b t₀ where
  continuousOn := by simpa using hc.continuousOn_pow 0
  continuousOn_apply := by simpa using hc.continuousOn_pow 1
  continuousOn_rhs := by
    refine ContinuousOn.sub ?_ (by simpa using hc.continuousOn_pow 1)
    simpa using continuousOn_pow_velocityField_deriv (e := e) (isOpen_Ioo.sdiff isClosed_singleton) hc.contMDiffOn
      hc.isConnection isConnection_trivial 0
  hasDerivAt := fun t ht hne => by
    rw [add_sub_cancel]
    simpa using hasDerivAt_pow_velocityField (isOpen_Ioo.sdiff isClosed_singleton) hc.contMDiffOn hc.isConnection
      isConnection_trivial 0 (⟨ht, hne⟩ : t ∈ Ioo a b \ {t₀})
  exists_limit := hlim

/-- **The first round**: isometric maps with bounded defects and glued coefficients of the velocity
and of the forcing continuous across the time bound the first order of the velocity and the
square integral of the first order of the second velocity where the map is the inclusion. -/
theorem exists_first_round {ι : Type*} [Countable ι]
    {bas : HilbertBasis ι ℝ (Completion (PairFields e))} {ek : ι → PairFields e} {lam : ι → ℝ}
    (hek : ∀ k, (ek k : Completion (PairFields e)) = bas k)
    (heig : ∀ k, zeroHessian e (ek k) = lam k • ek k)
    {G₁ G₂ K₁ K₂ : PairFields e →L[ℝ] Completion (PairFields e)}
    (hK₁ : ∀ k z, ⟪bas k, K₁ z⟫ = crossingDefect bas lam (zeroHessian e) G₁ k z)
    (hK₂ : ∀ k z, ⟪bas k, K₂ z⟫ = crossingDefect bas lam (zeroHessian e) G₂ k z)
    (hG₁ : ∀ z, ‖G₁ z‖ = ‖z‖) (hG₂ : ∀ z, ‖G₂ z‖ = ‖z‖)
    (hlim : ∀ k, ∃ l, Tendsto (fun t => ⟪bas k, sideMap G₁ G₂ t₀ t (velocityField e A t)⟫)
      (𝓝[≠] t₀) (𝓝 l))
    (hforce : ∀ k, ∃ l, Tendsto (crossingForce bas lam (zeroHessian e) G₁ G₂ (velocityField e A)
      (fun t => velocityField e (formVelocity A) t - zeroHessian e (velocityField e A t)) t₀ k)
      (𝓝[≠] t₀) (𝓝 l))
    {a' b' : ℝ} (ha : a < a') (hat : a' < t₀) (htb : t₀ < b') (hb : b' < b) {J : Set ℝ}
    (hJ : J ⊆ Ioo a' b' \ {t₀})
    (hid : ∀ x ∈ J, ∀ z, sideMap G₁ G₂ t₀ x z = (z : Completion (PairFields e))) :
    ∃ C, (∀ x ∈ J, ‖velocityField e A x‖ + ‖zeroHessian e (velocityField e A x)‖ ≤ C) ∧
      ∀ s t, s ≤ t → Icc s t ⊆ J →
        ∫ x in s..t, ‖zeroHessian e (velocityField e (formVelocity A) x)‖ ^ 2 ≤ C := by
  obtain ⟨K, R, hK, hR0, hv, hR, hinc⟩ := hc.exists_bounds
  obtain ⟨Cf, hCf, hf⟩ := exists_norm_formField_apply_le (e := e)
  set N := meanNorm e.toFun fun _ : M => (1 : ℝ)
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hp : ∀ t ∈ Ioo a b \ {t₀}, ‖velocityField e A t‖ ≤ Cf * K * N := fun t ht => by
    obtain ⟨hvc, hvf⟩ := velocityField_eq (e := e) (isOpen_Ioo.sdiff isClosed_singleton) hc.contMDiffOn hc.isConnection ht
    rw [hvf, FrameFields.norm_eq]
    exact meanNorm_le_mul e.isFrame continuous_const (by positivity) fun x => by
      rw [norm_one, mul_one]; exact hf _ hvc K (hv t ht) x
  obtain ⟨C₁, hC₁, hgb⟩ := exists_norm_velocityForce_le (isOpen_Ioo.sdiff isClosed_singleton) hc.contMDiffOn
    hc.isConnection P π hc.flow isConnection_trivial R
  obtain ⟨C₂, hC₂, hgl⟩ := exists_norm_velocityForce_sub_le (isOpen_Ioo.sdiff isClosed_singleton) hc.contMDiffOn
    hc.isConnection P π hc.flow isConnection_trivial R
  set B₀ := Cf * K * N
  have hB₀ : 0 ≤ B₀ := by positivity
  set g : ℝ → PairFields e := fun t =>
    velocityField e (formVelocity A) t - zeroHessian e (velocityField e A t)
  have hg : ∀ t ∈ Ioo a b \ {t₀}, ‖g t‖ ≤ C₁ * B₀ := fun t ht =>
    (hgb t ht fun i x => by simpa using hR t ht i x).trans
      (mul_le_mul_of_nonneg_left (hp t ht) hC₁)
  have hpB : ∀ t ∈ Ioo a b \ {t₀}, ‖velocityField e A t‖ ≤ B₀ + C₁ * B₀ := fun t ht =>
    (hp t ht).trans (le_add_of_nonneg_right (by positivity))
  have hgB : ∀ t ∈ Ioo a b \ {t₀}, ‖g t‖ ≤ B₀ + C₁ * B₀ := fun t ht =>
    (hg t ht).trans (le_add_of_nonneg_left hB₀)
  have hside : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, 0 < (s - t₀) * (t - t₀) →
      ‖g t - g s‖ ≤ C₂ * (1 + (K + 1) * B₀) *
        (|t - s| + ‖velocityField e A t - velocityField e A s‖) := fun s hs t ht hst => by
    rcases eq_or_ne s t with rfl | hne
    · simp
    have hs' := hc.uIcc_subset hs ht hst left_mem_uIcc
    have ht' := hc.uIcc_subset hs ht hst right_mem_uIcc
    have hd : 0 < |t - s| := abs_pos.2 (sub_ne_zero.2 hne.symm)
    refine (hgl s hs' t ht' ((K + 1) * |t - s|) (by positivity)
      (fun i x => by simpa using hR t ht' i x) fun i x => (hinc s hs t ht hst i x).trans
        (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))).trans ?_
    rw [mul_assoc C₂]
    refine mul_le_mul_of_nonneg_left ?_ hC₂
    have h0 : 0 ≤ (K + 1) * B₀ * ‖velocityField e A t - velocityField e A s‖ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (hp s hs') (show 0 ≤ (K + 1) * |t - s| by positivity)]
  obtain ⟨C, hCp, hCi⟩ := (hc.isGluedSolution hlim).exists_deriv_bound
    (isSymmetric_extendedHessianEnd isConnection_trivial) hek heig hK₁ hK₂ hG₁ hG₂
    (fun t ht hne => hpB t ⟨ht, hne⟩) (fun t ht hne => hgB t ⟨ht, hne⟩) hside hforce ha hat htb hb
  have hJU : J ⊆ Ioo a b \ {t₀} := fun x hx =>
    ⟨⟨ha.trans (hJ hx).1.1, (hJ hx).1.2.trans hb⟩, (hJ hx).2⟩
  refine ⟨|C| + (B₀ + C₁ * B₀), fun x hx => ?_, fun s t hst hI => ?_⟩
  · have h : ‖zeroHessian e (velocityField e A x) + g x‖ ≤ C :=
      hCp x (hJ hx).1 (hJ hx).2 (hid x hx)
    have h2 : ‖zeroHessian e (velocityField e A x)‖ ≤
        ‖zeroHessian e (velocityField e A x) + g x‖ + ‖g x‖ := by
      simpa using norm_sub_le (zeroHessian e (velocityField e A x) + g x) (g x)
    linarith [hp x (hJU hx), hg x (hJU hx), le_abs_self C]
  · have h := hCi s t (hJ (hI (left_mem_Icc.2 hst))).1.1 hst (hJ (hI (right_mem_Icc.2 hst))).1.2
      (fun x hx => (hJ (hI hx)).2) (fun x hx => hid x (hI hx))
    simp only [add_sub_cancel] at h
    refine (h ?_).trans (by linarith [le_abs_self C, mul_nonneg hC₁ hB₀])
    have hcont := continuousOn_pow_velocityField_deriv (e := e) (isOpen_Ioo.sdiff isClosed_singleton) hc.contMDiffOn
      hc.isConnection isConnection_trivial 1
    exact ((hcont.mono (hI.trans hJU)).norm.pow 2).congr fun x _ => by simp

omit [T2Space M] in
/-- The powers on the connection are bounded by the integrals of those on the velocity. -/
theorem norm_pow_sub_le_abs_integral (j : ℕ) {r x : ℝ} (hrx : uIcc r x ⊆ Ioo a b \ {t₀}) :
    ‖((zeroHessian e) ^ j) (differenceField e 0 A x) -
        ((zeroHessian e) ^ j) (differenceField e 0 A r)‖ ≤
      |∫ y in r..x, ‖((zeroHessian e) ^ j) (velocityField e A y)‖| :=
  norm_sub_le_abs_integral (fun _ hy => hasDerivAt_pow_differenceField (isOpen_Ioo.sdiff isClosed_singleton) hc.contMDiffOn
    hc.isConnection isConnection_trivial isConnection_trivial j (hrx hy))
    ((hc.continuousOn_pow j).mono hrx)

/-- **The second round**: on an interval off the time a bound in the first order makes the velocity
square integrable in the second order. -/
theorem exists_second_round {c d : ℝ} (hcd : c < d) (hJ : Ioo c d ⊆ Ioo a b \ {t₀}) {C : ℝ}
    (hp : ∀ x ∈ Ioo c d, ‖velocityField e A x‖ + ‖zeroHessian e (velocityField e A x)‖ ≤ C)
    (hq : ∀ s t, s ≤ t → Icc s t ⊆ Ioo c d →
      ∫ x in s..t, ‖zeroHessian e (velocityField e (formVelocity A) x)‖ ^ 2 ≤ C) :
    ∃ C', ∀ s t, s ≤ t → Icc s t ⊆ Ioo c d →
      ∫ x in s..t, powerSum (zeroHessian e) 2 (velocityField e A x) ^ 2 ≤ C' := by
  set T := zeroHessian e
  set p := velocityField e A
  set D := differenceField e 0 A
  set r := (c + d) / 2
  have hr : r ∈ Ioo c d := ⟨by simp only [r]; linarith, by simp only [r]; linarith⟩
  have hC : 0 ≤ C := le_trans (by positivity) (hp r hr)
  have hsub : ∀ x ∈ Ioo c d, uIcc r x ⊆ Ioo c d := fun x hx =>
    ordConnected_Ioo.uIcc_subset hr hx
  have hlen : ∀ x ∈ Ioo c d, |x - r| ≤ d - c := fun x hx =>
    abs_le.2 ⟨by linarith [hx.1, hr.2], by linarith [hx.2, hr.1]⟩
  -- the connection in the orders up to one
  have hD1 : ∀ j ≤ 1, ∀ x ∈ Ioo c d, ‖(T ^ j) (D x)‖ ≤ ‖(T ^ j) (D r)‖ + C * (d - c) := by
    intro j hj x hx
    have h1 : ∀ y ∈ uIcc r x, ‖(T ^ j) (p y)‖ ≤ C := fun y hy => by
      have := hp y (hsub x hx hy)
      interval_cases j
      · simpa using le_trans (le_add_of_nonneg_right (norm_nonneg _)) this
      · simpa using le_trans (le_add_of_nonneg_left (norm_nonneg _)) this
    refine (norm_le_norm_add_norm_sub' _ ((T ^ j) (D r))).trans (add_le_add le_rfl ?_)
    refine (hc.norm_pow_sub_le_abs_integral j ((hsub x hx).trans hJ)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hlen x hx) hC)
    rw [← Real.norm_eq_abs (∫ y in r..x, ‖(T ^ j) (p y)‖)]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => by
      simpa using h1 y (uIoc_subset_uIcc hy)
  obtain ⟨K, R, -, hR0, hv, hR, -⟩ := hc.exists_bounds
  obtain ⟨J1, hJ1, hjet1⟩ := exists_jetNorm_le_powerSum (e := e) isConnection_trivial 1
  obtain ⟨J2, hJ2, hjet2⟩ := exists_jetNorm_le_powerSum (e := e) isConnection_trivial 2
  obtain ⟨P1, hP1, hpow1⟩ := exists_powerSum_le_jetNorm (e := e) isConnection_trivial 1
  set A1 := ‖(T ^ 0) (D r)‖ + ‖(T ^ 1) (D r)‖ + 2 * (C * (d - c))
  set R' := max (max R K) (J1 * max C A1)
  obtain ⟨Cg, hCg, hg⟩ := exists_jetNorm_one_force_le P π R'
  set A2 := powerSum T 2 (D r)
  set F : ℝ → ℝ := fun x => powerSum T 2 (p x)
  have hF : ContinuousOn F (Ioo c d) :=
    continuousOn_finsetSum _ fun j _ => ((hc.continuousOn_pow j).mono hJ).norm
  have hF0 : ∀ x, 0 ≤ F x := fun x => powerSum_nonneg _ _ _
  set q : ℝ → ℝ := fun x => ‖T (velocityField e (formVelocity A) x)‖
  set W := P1 * Cg
  set α := 2 * C + 2 * W + W ^ 2 * J2 * (1 + J2 * A2) + 2
  set L := W ^ 2 * J2 * J2
  have hα : 0 ≤ α := by
    have := powerSum_nonneg T 2 (D r)
    have := mul_nonneg hP1 hCg
    positivity
  -- the bound at one time
  have key : ∀ x ∈ Ioo c d, F x ≤ α * (1 + q x) + L * |∫ y in r..x, F y| := fun x hx => by
    obtain ⟨hvc, hpf, hforce⟩ := hc.force_eq (hJ hx)
    have hDf : D x = formField e (A x) (hc.isConnection x (hJ hx)) := by
      simp only [D, differenceField]
      rw [dif_pos (by simpa using hc.isConnection x (hJ hx))]
      simp only [sub_zero]
    set I := |∫ y in r..x, F y|
    have hI : powerSum T 2 (D x) ≤ A2 + I := by
      have hsum : powerSum T 2 (D x) ≤ A2 + ∑ j ∈ Finset.range 3,
          |∫ y in r..x, ‖(T ^ j) (p y)‖| := by
        simp only [A2, powerSum]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ => (norm_le_norm_add_norm_sub' _ ((T ^ j) (D r))).trans
          (add_le_add le_rfl (hc.norm_pow_sub_le_abs_integral j ((hsub x hx).trans hJ)))
      refine hsum.trans (add_le_add le_rfl (le_of_eq ?_))
      have hi : ∀ j, IntervalIntegrable (fun y => ‖(T ^ j) (p y)‖) volume r x := fun j =>
        (((hc.continuousOn_pow j).mono hJ).norm.mono (hsub x hx)).intervalIntegrable
      simp only [I, F, powerSum]
      rw [intervalIntegral.integral_finsetSum fun j _ => hi j]
      rcases le_total r x with h | h
      · rw [abs_of_nonneg (Finset.sum_nonneg fun j _ =>
          intervalIntegral.integral_nonneg h fun y _ => norm_nonneg _)]
        exact Finset.sum_congr rfl fun j _ =>
          abs_of_nonneg (intervalIntegral.integral_nonneg h fun y _ => norm_nonneg _)
      · have hneg : ∀ j, ∫ y in r..x, ‖(T ^ j) (p y)‖ ≤ 0 := fun j => by
          rw [intervalIntegral.integral_symm]
          exact neg_nonpos.2 (intervalIntegral.integral_nonneg h fun y _ => norm_nonneg _)
        rw [abs_of_nonpos (Finset.sum_nonpos fun j _ => hneg j), ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => abs_of_nonpos (hneg j)
    have hgx : ‖T (velocityField e (formVelocity A) x - T (p x))‖ ≤
        W * (1 + √(J2 * (1 + J2 * (A2 + I)) * F x)) := by
      refine (le_of_eq_of_le (by rw [pow_one]) (norm_pow_le_powerSum T (le_refl 1) _)).trans
        ((hpow1 _).trans ?_)
      simp only [W, p, T]
      rw [hforce, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hP1
      refine (hg (hc.isConnection x (hJ hx)) hvc
        (fun i y => (hR x (hJ hx) i y).trans ((le_max_left _ _).trans (le_max_left _ _)))
        (fun i y => (hv x (hJ hx) i y).trans ((le_max_right _ _).trans (le_max_left _ _))) ?_ ?_).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.sqrt_le_sqrt ?_)) hCg)
      · rw [← hDf]
        refine ((hjet1 _).trans (mul_le_mul_of_nonneg_left ?_ hJ1)).trans (le_max_right _ _)
        refine le_trans ?_ (le_max_right _ _)
        rw [powerSum, Finset.sum_range_succ, Finset.sum_range_one]
        linarith [hD1 0 zero_le_one x hx, hD1 1 le_rfl x hx]
      · rw [← hpf]
        refine ((hjet1 _).trans (mul_le_mul_of_nonneg_left ?_ hJ1)).trans (le_max_right _ _)
        refine le_trans ?_ (le_max_left _ _)
        rw [powerSum, Finset.sum_range_succ, Finset.sum_range_one]
        simpa using hp x hx
      · rw [← hDf, ← hpf]
        refine (mul_le_mul (add_le_add le_rfl ((hjet2 _).trans
          (mul_le_mul_of_nonneg_left hI hJ2))) (hjet2 _) (jetNorm_nonneg _ _)
          (add_nonneg zero_le_one (mul_nonneg hJ2
            (add_nonneg (powerSum_nonneg T 2 (D r)) (abs_nonneg _))))).trans_eq ?_
        simp only [F, p, T]
        ring
    have hT2 : ‖T (T (p x))‖ ≤ q x + W * (1 + √(J2 * (1 + J2 * (A2 + I)) * F x)) := by
      have h := norm_sub_le (T (velocityField e (formVelocity A) x))
        (T (velocityField e (formVelocity A) x - T (p x)))
      rw [map_sub, sub_sub_cancel] at h
      simp only [q]
      rw [map_sub] at hgx
      linarith
    have hFx : F x ≤ C + q x + W * (1 + √(J2 * (1 + J2 * (A2 + I)) * F x)) := by
      have h2 : F x = ‖p x‖ + ‖T (p x)‖ + ‖T (T (p x))‖ := by
        simp only [F, powerSum, Finset.sum_range_succ, Finset.sum_range_zero, pow_succ, pow_zero,
          Module.End.mul_apply, Module.End.one_apply, one_mul, zero_add]
      linarith [hp x hx]
    have hW : 0 ≤ W := mul_nonneg hP1 hCg
    have hA2 : 0 ≤ A2 := powerSum_nonneg _ _ _
    have hI0 : 0 ≤ I := abs_nonneg _
    set Z := J2 * (1 + J2 * (A2 + I))
    have hZ : 0 ≤ Z := by positivity
    have hq0 : 0 ≤ q x := norm_nonneg _
    have ham : W * √(Z * F x) ≤ F x / 2 + W ^ 2 * Z / 2 := by
      rw [Real.sqrt_mul hZ]
      nlinarith [sq_nonneg (√(F x) - W * √Z), Real.sq_sqrt hZ, Real.sq_sqrt (hF0 x)]
    simp only [α, L, Z] at *
    nlinarith [mul_nonneg (show 0 ≤ 2 * C + 2 * W + W ^ 2 * J2 * (1 + J2 * A2) by positivity) hq0]
  refine exists_integral_sq_le_of_le_abs_integral hr hF (fun x _ => hF0 x)
    (q := q) ?_ (fun x _ => norm_nonneg _) hα (by positivity) key hq
  simpa [q] using ((continuousOn_pow_velocityField_deriv (e := e) (isOpen_Ioo.sdiff isClosed_singleton) hc.contMDiffOn
    hc.isConnection isConnection_trivial 1).mono hJ).norm

end IsCrossingFlow

end FarTopology.InstantonClosed
