/-
The bounds that the orders of the velocity of a moving solution give across a time.
-/
import Canon.InstantonFloer.Closed.Proofs.Trajectory.CrossingConjugation
import Canon.InstantonFloer.Closed.Proofs.Trajectory.CrossingDefect
import Canon.InstantonFloer.Closed.Proofs.Trajectory.MovingCrossingForce
import Canon.InstantonFloer.Closed.Proofs.Trajectory.MovingCrossingSlice
import Canon.InstantonFloer.Closed.Proofs.Trajectory.MovingCrossingSteps

/-!
# Rounds along moving frames

An order of the model of the velocity up to the time bounds the connection in that order, and the
first one also the second order of the connection by the first of the velocity.  So the forcing of
the model, carried through the gluing map of a gauge limit with approximants bounded in that
order, is dominated in that order as one more order needs.

* `FarTopology.InstantonClosed.IsMovingCrossing.isFieldPath`: the model as a path of fields.
* `FarTopology.InstantonClosed.IsMovingCrossing.exists_formJet_le`: the connection in an order.
* `FarTopology.InstantonClosed.IsMovingCrossing.isForceBounded_zero`, `isForceBounded_first`,
  `isForceBounded_pow`: the forcing.
-/

open Set Module MeasureTheory Filter InstantonFloer.Closed UniformSpace
open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e f : OrientedFrame o} {F : ℝ → OrientedFrame o}
  (hF : IsSmoothFramePath e F) {G G' : ℝ → Form M → Form M}
  {D : ℝ → Form M → Form M → Form M} {K : ℕ → ℝ} (hG : IsGaugeGradientPath e G G' D K)
  {B : ℝ → Form M} {a b t₀ : ℝ} (hc : IsMovingCrossing e F G B a b t₀)

/-- A subinterval on a side of the time is in the punctured interval. -/
theorem sdiff_subset_punctured {a' b' : ℝ} (ha : a < a') (hb : b' < b) :
    Ioo a' b' \ {t₀} ⊆ Ioo a b \ {t₀} := fun _ hx =>
  ⟨⟨ha.trans hx.1.1, hx.1.2.trans hb⟩, hx.2⟩

/-- The first order of the parts of the forcing in terms of the first order of the model. -/
theorem first_order_parts_le {C J p σ x y : ℝ} (hC : 0 ≤ C) (hJ : 0 ≤ J) (hp : 0 ≤ p) (hx : x ≤ J)
    (hy : y ≤ J * (1 + p)) (hσ : σ ^ 2 ≤ J ^ 2 * (1 + p)) :
    C * (1 + x + y + σ) ≤ C * (1 + 4 * J + J ^ 2) * (1 + p) ∧
      (C * (1 + σ)) ^ 2 ≤ 2 * C ^ 2 * (1 + J ^ 2) * (1 + p) := by
  constructor
  · rw [mul_assoc C]
    refine mul_le_mul_of_nonneg_left ?_ hC
    nlinarith [sq_nonneg (σ - J), sq_nonneg (σ - 1), mul_nonneg hJ hp, sq_nonneg J,
      mul_nonneg (sq_nonneg J) hp]
  · rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left hσ (sq_nonneg C), mul_nonneg (sq_nonneg C) hp,
      mul_nonneg (sq_nonneg C) (sq_nonneg (1 - σ))]

/-- The squares of two linear bounds sum to a multiple of one more square. -/
theorem two_mul_add_sq_le {A B c d p X Y : ℝ} (hA : 0 ≤ A) (hX : X ≤ A * (c * (1 + p)) ^ 2)
    (hY : Y ≤ (d * (1 + p)) ^ 2) (hB : 0 ≤ B) :
    2 * (X + Y) ≤ (B + 4 * (A * c ^ 2) + 4 * d ^ 2) * (1 + p ^ 2) := by
  have h : (1 + p) ^ 2 ≤ 2 * (1 + p ^ 2) := by nlinarith [sq_nonneg (1 - p)]
  rw [mul_pow] at hX hY
  nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hA (sq_nonneg c)),
    mul_le_mul_of_nonneg_left h (sq_nonneg d), mul_nonneg hB (add_nonneg zero_le_one (sq_nonneg p))]

namespace IsMovingCrossing

include hF hG hc

variable (f) in
/-- **The model is a path of fields.** -/
theorem isFieldPath : IsFieldPath (differenceField f 0 (crossingPath e f F B))
    (velocityField f (crossingPath e f F B)) a b t₀ := by
  obtain ⟨hP, hP'⟩ := crossingPath_smooth f hF hc
  have hS : IsOpen (Ioo a b \ {t₀}) := isOpen_Ioo.sdiff isClosed_singleton
  obtain ⟨C, -, hC⟩ := exists_force_bounded f hF hG hc
  refine ⟨fun j t ht => ?_, fun t ht => ?_, fun t ht => ?_, C, fun t ht => (hC t ht).1⟩
  · exact (hasDerivAt_pow_differenceField (e := f) hS hP hP' isConnection_trivial
      isConnection_trivial j ht).continuousAt.continuousWithinAt
  · simpa using (hasDerivAt_pow_velocityField (e := f) hS hP hP' isConnection_trivial 0
      ht).continuousAt.continuousWithinAt
  · simpa using hasDerivAt_pow_differenceField (e := f) hS hP hP' isConnection_trivial
      isConnection_trivial 0 ht

omit hG

/-- An order of the model bounds the integrals of that order of the velocity. -/
theorem exists_integral_formVelocity_le {n : ℕ}
    (hn : HasOrderAcross (differenceField f 0 (crossingPath e f F B)) a b t₀ n)
    {a' b' : ℝ} (ha : a < a') (hat : a' < t₀) (htb : t₀ < b') (hb : b' < b) :
    ∃ C, ∀ s t, s ≤ t → Icc s t ⊆ Ioo a' b' \ {t₀} →
      ∫ x in s..t, formJet e n (formVelocity B x) ^ 2 ≤ C := by
  obtain ⟨U, hU, hU'⟩ := exists_powerSum_difference_le f hF hc n
  obtain ⟨C, hC⟩ := hn a' b' ha hat htb hb
  refine ⟨U ^ 2 * C, fun s t hst hI => ?_⟩
  have hI' := hI.trans (sdiff_subset_punctured ha hb)
  have hS : IsOpen (Ioo a b \ {t₀}) := isOpen_Ioo.sdiff isClosed_singleton
  have hq : ContinuousOn (fun x => powerSum (zeroHessian f) n
      (differenceField f 0 (crossingPath e f F B) x)) (Icc s t) :=
    continuousOn_finsetSum _ fun j _ => ContinuousOn.norm fun x hx =>
      (hasDerivAt_pow_differenceField (e := f) hS (crossingPath_smooth f hF hc).1
        (crossingPath_smooth f hF hc).2 isConnection_trivial isConnection_trivial j
        (hI' hx)).continuousAt.continuousWithinAt
  have hv : ContinuousOn (fun x => formJet e n (formVelocity B x)) (Icc s t) :=
    (continuousOn_formJet hS hc.contMDiffOn hc.isConnection e n).2.mono hI'
  refine (intervalIntegral.integral_mono_on hst ((hv.pow 2).intervalIntegrable_of_Icc hst)
    (((hq.pow 2).intervalIntegrable_of_Icc hst).const_mul (U ^ 2)) fun x hx => ?_).trans ?_
  · show formJet e n (formVelocity B x) ^ 2 ≤ U ^ 2 *
      powerSum (zeroHessian f) n (differenceField f 0 (crossingPath e f F B) x) ^ 2
    rw [← mul_pow]
    exact pow_le_pow_left₀ (formJet_nonneg _ _) (hU' x (hI' hx)).2 2
  · rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hC s t hst hI) (sq_nonneg U)

/-- **An order bounds the connection in it.** -/
theorem exists_formJet_le {n : ℕ}
    (hn : HasOrderAcross (differenceField f 0 (crossingPath e f F B)) a b t₀ n)
    {a' b' : ℝ} (ha : a < a') (hat : a' < t₀) (htb : t₀ < b') (hb : b' < b) :
    ∃ C, ∀ t ∈ Ioo a' b' \ {t₀}, formJet e n (B t) ≤ C := by
  obtain ⟨C, hC⟩ := exists_integral_formVelocity_le hF hc hn ha hat htb hb
  have side : ∀ {c d : ℝ}, c < d → Ioo c d ⊆ Ioo a' b' \ {t₀} →
      ∃ J, ∀ x ∈ Ioo c d, formJet e n (B x) ≤ J := fun {c d} hcd hJ => by
    obtain ⟨Y, hY, hgrow⟩ := exists_formJet_growth (e := e) n (d - c)
    set r := (c + d) / 2
    have hr : r ∈ Ioo c d := ⟨by simp only [r]; linarith, by simp only [r]; linarith⟩
    refine ⟨√(Y * (formJet e n (B r) ^ 2 + C)), fun x hx => ?_⟩
    obtain ⟨B', h1, -, hlen, hsub, heq⟩ :=
      hc.exists_segment_model (hJ.trans (sdiff_subset_punctured ha hb)) hr hx
    have h := hgrow B' h1 r x hlen
    rw [(heq x right_mem_uIcc).1, (heq r left_mem_uIcc).1,
      intervalIntegral.integral_congr (g := fun y => formJet e n (formVelocity B y) ^ 2)
        fun y hy => by simp only [(heq y hy).2]] at h
    refine Real.le_sqrt_of_sq_le (h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hY))
    rcases le_total r x with hrx | hrx
    · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hrx fun y _ => sq_nonneg _)]
      exact hC r x hrx ((uIcc_of_le hrx ▸ hsub).trans hJ)
    · rw [intervalIntegral.integral_symm, abs_neg,
        abs_of_nonneg (intervalIntegral.integral_nonneg hrx fun y _ => sq_nonneg _)]
      exact hC x r hrx ((uIcc_of_ge hrx ▸ hsub).trans hJ)
  obtain ⟨J₁, hJ₁⟩ := side (c := a') (d := t₀) hat
    fun x hx => ⟨⟨hx.1, hx.2.trans htb⟩, hx.2.ne⟩
  obtain ⟨J₂, hJ₂⟩ := side (c := t₀) (d := b') htb
    fun x hx => ⟨⟨hat.trans hx.1, hx.2⟩, hx.1.ne'⟩
  refine ⟨max J₁ J₂, fun t ht => ?_⟩
  rcases lt_or_gt_of_ne (show t ≠ t₀ from ht.2) with h | h
  · exact (hJ₁ t ⟨ht.1.1, h⟩).trans (le_max_left _ _)
  · exact (hJ₂ t ⟨h, ht.1.2⟩).trans (le_max_right _ _)

variable {R : ℝ} (hR : 0 ≤ R) (hFR : ∀ t, F t = F (max (-R) (min R t)))

include hG hR hFR

/-- **The second order of the connection** by the first of the model. -/
theorem exists_formJet_two_le_powerSum
    (hn : HasOrderAcross (differenceField f 0 (crossingPath e f F B)) a b t₀ 1)
    {a' b' : ℝ} (ha : a < a') (hat : a' < t₀) (htb : t₀ < b') (hb : b' < b) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Ioo a' b' \ {t₀}, formJet e 1 (B t) ≤ C ∧
      formJet e 1 (formVelocity B t) ≤
        C * (1 + powerSum (zeroHessian f) 1 (differenceField f 0 (crossingPath e f F B) t)) ∧
      formJet e 2 (B t) ≤
        C * (1 + powerSum (zeroHessian f) 1 (differenceField f 0 (crossingPath e f F B) t)) := by
  obtain ⟨C₁, hC₁⟩ := exists_integral_formVelocity_le hF hc hn ha hat htb hb
  obtain ⟨U, hU, hU'⟩ := exists_powerSum_difference_le f hF hc 1
  have hl : Ioo a' t₀ ⊆ Ioo a' b' \ {t₀} := fun x hx => ⟨⟨hx.1, hx.2.trans htb⟩, hx.2.ne⟩
  have hr : Ioo t₀ b' ⊆ Ioo a' b' \ {t₀} := fun x hx => ⟨⟨hat.trans hx.1, hx.2⟩, hx.1.ne'⟩
  obtain ⟨S₁, hS₁⟩ := hc.exists_formJet_two_le hF hR hFR hG hat
    (hl.trans (sdiff_subset_punctured ha hb)) fun s t hst hI => hC₁ s t hst (hI.trans hl)
  obtain ⟨S₂, hS₂⟩ := hc.exists_formJet_two_le hF hR hFR hG htb
    (hr.trans (sdiff_subset_punctured ha hb)) fun s t hst hI => hC₁ s t hst (hI.trans hr)
  set S := |S₁| + |S₂|
  refine ⟨(S + 1) * (U + 2), by positivity, fun t ht => ?_⟩
  obtain ⟨S', hS', h1, h2⟩ : ∃ S', |S'| ≤ S ∧ formJet e 1 (B t) ≤ S' ∧
      formJet e 2 (B t) ≤ S' * (1 + formJet e 1 (formVelocity B t)) := by
    rcases lt_or_gt_of_ne (show t ≠ t₀ from ht.2) with h | h
    · exact ⟨S₁, le_add_of_nonneg_right (abs_nonneg _), hS₁ t ⟨ht.1.1, h⟩⟩
    · exact ⟨S₂, le_add_of_nonneg_left (abs_nonneg _), hS₂ t ⟨h, ht.1.2⟩⟩
  set p := powerSum (zeroHessian f) 1 (differenceField f 0 (crossingPath e f F B) t)
  have hp : 0 ≤ p := powerSum_nonneg _ _ _
  have hS0 : 0 ≤ S := by positivity
  have hv : formJet e 1 (formVelocity B t) ≤ (U + 1) * (1 + p) :=
    (hU' t (sdiff_subset_punctured ha hb ht)).2.trans
      (mul_le_mul (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_left zero_le_one) hp
        (by positivity))
  refine ⟨h1.trans (((le_abs_self _).trans hS').trans ?_), hv.trans ?_, ?_⟩
  · nlinarith [mul_nonneg hS0 hU]
  · exact mul_le_mul_of_nonneg_right
      ((show U + 1 ≤ U + 2 by linarith).trans (le_mul_of_one_le_left (by linarith) (by linarith)))
      (by linarith)
  · refine h2.trans ((mul_le_mul ((le_abs_self _).trans hS') (add_le_add le_rfl hv)
      (add_nonneg (zero_le_one' ℝ) (formJet_nonneg _ _)) hS0).trans ?_)
    have h0 : 0 ≤ S * p + (U + 2) * (1 + p) := by positivity
    linarith

omit hR hFR

variable {g : ℕ → M → ℍ[ℝ]} {φ : M → ℍ[ℝ]} {η : Fin 3 → M → ℍ[ℝ]} (hg : IsGaugeLimit f g φ η)
  {Gl : PairFields f →L[ℝ] Completion (PairFields f)} (hGl : hg.HasLimitMap Gl)
  {ι : Type*} {bas : HilbertBasis ι ℝ (Completion (PairFields f))} {ek : ι → PairFields f}
  {lam : ι → ℝ} (hek : ∀ k, (ek k : Completion (PairFields f)) = bas k)

include hg hGl hek

omit hG hc in
/-- The glued forcing is the image of the forcing and the defect of the Hessians. -/
theorem exists_movingForce_eq :
    ∃ (Kd : ℝ → PairFields f →L[ℝ] Completion (PairFields f)) (C : ℝ), 0 ≤ C ∧
      ∀ t ∈ Icc a b, (∀ z, ‖Kd t z‖ ≤ C * ‖z‖) ∧
        (∀ k z, ⟪bas k, Gl (Cylinder.frameHessian f (F t) z)⟫ =
          ⟪(Cylinder.frameHessian f (F t) (ek k) : Completion (PairFields f)), Gl z⟫ +
            ⟪bas k, Kd t z⟫) ∧
        ∀ k, movingForce bas ek F Gl (differenceField f 0 (crossingPath e f F B))
            (velocityField f (crossingPath e f F B)) k t =
          ⟪bas k, Gl (velocityField f (crossingPath e f F B) t -
            Cylinder.frameHessian f (F t) (differenceField f 0 (crossingPath e f F B) t))⟫ +
          ⟪bas k, Kd t (differenceField f 0 (crossingPath e f F B) t)⟫ := by
  obtain ⟨Kd, C, hC, hKd⟩ := hg.exists_frameDefect (hF.isSmoothFamily_transition f)
    (isCompact_Icc (a := a) (b := b)) hGl hek
  refine ⟨Kd, C, hC, fun t ht => ⟨(hKd t ht).2, (hKd t ht).1, fun k => ?_⟩⟩
  rw [movingForce, map_sub, inner_sub_right, (hKd t ht).1]
  ring

/-- **The forcing in square mean.** -/
theorem isForceBounded_zero (hiso : ∀ z, ‖Gl z‖ = ‖z‖) :
    IsForceBounded bas ek lam F Gl (differenceField f 0 (crossingPath e f F B))
      (velocityField f (crossingPath e f F B)) a b t₀ 0 := by
  refine isForceBounded_of_order fun a' b' ha _ _ hb => ?_
  obtain ⟨Kd, C, hC, hKd⟩ := exists_movingForce_eq hF hg hGl hek
  obtain ⟨Q, hQ, hQ'⟩ := exists_force_bounded f hF hG hc
  refine ⟨2 * (Q ^ 2 + (C * Q) ^ 2), fun t ht S => ?_⟩
  have htU := sdiff_subset_punctured ha hb ht
  obtain ⟨hK, -, heq⟩ := hKd t (Ioo_subset_Icc_self htU.1)
  simp only [pow_zero, one_mul]
  rw [Finset.sum_congr rfl fun k _ => by rw [heq k]]
  refine (Finset.sum_le_sum fun k _ => add_sq_le).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right (sq_nonneg _)))
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) zero_le_two <;>
    refine (sum_sq_coeff_le (b := bas) S _).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  · rw [hiso]
    exact (hQ' t htU).2.1
  · exact (hK _).trans (mul_le_mul_of_nonneg_left (hQ' t htU).1 hC)

variable (heig : ∀ k, zeroHessian f (ek k) = lam k • ek k)

include heig hR hFR

omit hF hG hc hR hFR hg hGl hek heig [T2Space M] in
/-- At one time the forcing in the first order is a dominated field and the image of the glued path
by a map of mixed growth, given the bounds of its parts. -/
theorem exists_first_decomposition {u q : PairFields f} {v : ι → ℝ}
    {Kd : PairFields f →L[ℝ] Completion (PairFields f)} {A : Form M} {ν CQ C₁ Cd C J V : ℝ}
    (hCQ : 0 ≤ CQ) (hC₁ : 0 ≤ C₁) (hCd : 0 ≤ Cd) (hC : 0 ≤ C) (hJ : 0 ≤ J) (hV : 0 ≤ V)
    (hv' : ∀ k, v k = ⟪bas k, Gl q⟫ + ⟪bas k, Kd u⟫) (hconj : ∀ (L : End ℝ (PairFields f))
      (A W : ℝ), 0 ≤ A → (∀ z, ‖L z‖ ≤ A * ‖z‖) →
      (∀ z, powerSum (zeroHessian f) 1 (L z) ≤
        W * √(powerSum (zeroHessian f) 1 z * powerSum (zeroHessian f) 2 z)) →
      ∃ Q : Completion (PairFields f) →L[ℝ] Completion (PairFields f),
        (∀ x, ‖Q x‖ ≤ CQ * A * ‖x‖) ∧ (∀ z, Q (Gl z) = Gl (L z)) ∧
        ∀ (S : Finset ι) (z : PairFields f), ∑ k ∈ S, (lam k * ⟪bas k, Q z⟫) ^ 2 ≤
          CQ * W ^ 2 * (powerSum (zeroHessian f) 1 z * powerSum (zeroHessian f) 2 z))
    (hG1 : ∀ (S : Finset ι) z, ∑ k ∈ S, (lam k * ⟪bas k, Gl z⟫) ^ 2 ≤
      C₁ * powerSum (zeroHessian f) 1 z ^ 2)
    (hdef : ∀ S : Finset ι, ∑ k ∈ S, (lam k * ⟪bas k, Kd u⟫) ^ 2 ≤
      (Cd * (V + powerSum (zeroHessian f) 1 u)) ^ 2)
    (hq : ∃ (L : End ℝ (PairFields f)) (z : PairFields f), q = z + L u ∧
      powerSum (zeroHessian f) 1 z ≤
        C * (1 + formJet e 1 A + ν + √(formJet e 1 A * formJet e 2 A)) ∧
      (∀ y, ‖L y‖ ≤ C * ‖y‖) ∧ ∀ y, powerSum (zeroHessian f) 1 (L y) ≤
        C * (1 + √(formJet e 1 A * formJet e 2 A)) *
          √(powerSum (zeroHessian f) 1 y * powerSum (zeroHessian f) 2 y))
    (h1 : formJet e 1 A ≤ J) (hv : ν ≤ J * (1 + powerSum (zeroHessian f) 1 u))
    (h2 : formJet e 2 A ≤ J * (1 + powerSum (zeroHessian f) 1 u)) :
    ∃ (y : Completion (PairFields f))
      (Q : Completion (PairFields f) →L[ℝ] Completion (PairFields f)),
      (∀ k, v k = ⟪bas k, y⟫ + ⟪bas k, Q (Gl u)⟫) ∧
      (∀ S : Finset ι, ∑ k ∈ S, (lam k * ⟪bas k, y⟫) ^ 2 ≤
        (CQ * C + CQ * (2 * C ^ 2 * (1 + J ^ 2)) + 4 * (C₁ * (C * (1 + 4 * J + J ^ 2)) ^ 2) +
          4 * (Cd * (V + 1)) ^ 2) * (1 + powerSum (zeroHessian f) 1 u ^ 2)) ∧
      (∀ x, ‖Q x‖ ≤ (CQ * C + CQ * (2 * C ^ 2 * (1 + J ^ 2)) +
        4 * (C₁ * (C * (1 + 4 * J + J ^ 2)) ^ 2) + 4 * (Cd * (V + 1)) ^ 2) * ‖x‖) ∧
      ∀ (S : Finset ι) (z : PairFields f), ∑ k ∈ S, (lam k * ⟪bas k, Q z⟫) ^ 2 ≤
        (CQ * C + CQ * (2 * C ^ 2 * (1 + J ^ 2)) + 4 * (C₁ * (C * (1 + 4 * J + J ^ 2)) ^ 2) +
          4 * (Cd * (V + 1)) ^ 2) * (1 + powerSum (zeroHessian f) 1 u) *
            (powerSum (zeroHessian f) 1 z * powerSum (zeroHessian f) 2 z) := by
  obtain ⟨L, z, hLz, hz, hL, hL1⟩ := hq
  set c₁ := C * (1 + 4 * J + J ^ 2)
  set c₂ := 2 * C ^ 2 * (1 + J ^ 2)
  obtain ⟨Q, hQA, hQG, hQ1⟩ := hconj L C _ hC hL hL1
  set p := powerSum (zeroHessian f) 1 u
  set σ := √(formJet e 1 A * formJet e 2 A)
  have hp : 0 ≤ p := powerSum_nonneg _ _ _
  have hσ2 : σ ^ 2 ≤ J ^ 2 * (1 + p) := by
    rw [Real.sq_sqrt (mul_nonneg (formJet_nonneg _ _) (formJet_nonneg _ _)), sq J, mul_assoc]
    exact mul_le_mul h1 h2 (formJet_nonneg _ _) hJ
  obtain ⟨hz', hW⟩ := first_order_parts_le hC hJ hp h1 hv hσ2
  refine ⟨Gl z + Kd u, Q, fun k => ?_, fun S' => ?_, fun x => (hQA x).trans ?_, fun S' y => ?_⟩
  · rw [hv', hLz, map_add, inner_add_right, inner_add_right, hQG]
    ring
  · refine (Finset.sum_le_sum (g := fun k => 2 * ((lam k * ⟪bas k, Gl z⟫) ^ 2 +
      (lam k * ⟪bas k, Kd u⟫) ^ 2)) fun k _ => ?_).trans ?_
    · rw [inner_add_right, mul_add]
      exact add_sq_le
    · rw [← Finset.mul_sum, Finset.sum_add_distrib]
      refine two_mul_add_sq_le hC₁ ((hG1 S' z).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (powerSum_nonneg _ _ _) (hz.trans hz') 2) hC₁))
        ((hdef S').trans
          (pow_le_pow_left₀ (by positivity) ?_ 2)) (by positivity)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hCd
      linarith [mul_nonneg hV hp]
  · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
    have h0 : 0 ≤ CQ * c₂ + 4 * (C₁ * c₁ ^ 2) + 4 * (Cd * (V + 1)) ^ 2 := by positivity
    linarith
  · refine (hQ1 S' y).trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hW hCQ).trans
      ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right ?_
        (add_nonneg zero_le_one hp)))) (mul_nonneg (powerSum_nonneg _ _ _) (powerSum_nonneg _ _ _)))
    have h0 : 0 ≤ CQ * C + 4 * (C₁ * c₁ ^ 2) + 4 * (Cd * (V + 1)) ^ 2 := by positivity
    linarith

/-- **The forcing in the first order**, by approximants of the gauge limit bounded in the second
order and of the form bounded in the first. -/
theorem isForceBounded_first [ConnectedSpace M] (hiso : ∀ z, ‖Gl z‖ = ‖z‖)
    (hn : HasOrderAcross (differenceField f 0 (crossingPath e f F B)) a b t₀ 1)
    {χ : ℕ → M → ℍ[ℝ]} (hχ : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (χ k)) {w : ℕ → Form M}
    (hw : ∀ k i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (w k i)) {S : ℝ}
    (hχS : ∀ k x, ‖χ k x‖ ≤ S) (hχ2 : ∀ k, jetNorm f.toFun 2 (χ k) ≤ S)
    (hwS : ∀ k i x, ‖w k i x‖ ≤ S) (hw1 : ∀ k, formJet f 1 (w k) ≤ S)
    (hχlim : Tendsto (fun k => meanNorm f.toFun (χ k - g k)) atTop (𝓝 0))
    (hwlim : ∀ i, Tendsto
      (fun k => meanNorm f.toFun (w k i - fun x => star (φ x) * η i x)) atTop (𝓝 0)) :
    IsForceBounded bas ek lam F Gl (differenceField f 0 (crossingPath e f F B))
      (velocityField f (crossingPath e f F B)) a b t₀ 1 := by
  refine isForceBounded_one hek heig hiso (isFieldPath f hF hG hc) fun a' b' ha hat htb hb => ?_
  obtain ⟨J, hJ, hJ'⟩ := exists_formJet_two_le_powerSum hF hG hc hR hFR hn ha hat htb hb
  obtain ⟨Kd, C₀, hC₀, hKd⟩ := exists_movingForce_eq hF hg hGl hek
  obtain ⟨CQ, hCQ, hconj⟩ := hg.exists_conjugatedMap hek heig hGl hχ hχS hχ2 hχlim
  obtain ⟨C₁, hC₁, hG1⟩ := hg.exists_sum_sq_one_le hek heig hGl
  obtain ⟨Cd, hCd, hdef⟩ := hg.exists_sum_sq_frameDefect_one_le (hF.isSmoothFamily_transition f)
    (isCompact_Icc (a := a) (b := b)) hGl hek heig hw hwS hw1 hwlim
  obtain ⟨V, hV, hV'⟩ := exists_force_bounded f hF hG hc
  obtain ⟨C, hC, hC'⟩ := exists_force_one_le f hF hG hc
  refine ⟨CQ * C + CQ * (2 * C ^ 2 * (1 + J ^ 2)) + 4 * (C₁ * (C * (1 + 4 * J + J ^ 2)) ^ 2) +
    4 * (Cd * (V + 1)) ^ 2, by positivity,
    fun t ht => ?_⟩
  have htU := sdiff_subset_punctured ha hb ht
  obtain ⟨hK, hKid, heq⟩ := hKd t (Ioo_subset_Icc_self htU.1)
  obtain ⟨h1, hv, h2⟩ := hJ' t ht
  exact exists_first_decomposition
    (v := fun k => movingForce bas ek F Gl (differenceField f 0 (crossingPath e f F B))
      (velocityField f (crossingPath e f F B)) k t)
    hCQ hC₁ hCd hC hJ hV heq hconj hG1
    (fun S' => hdef t (Ioo_subset_Icc_self htU.1) _ hKid _ V (hV' t htU).2.2 S')
    (hC' t htU) h1 hv h2

omit hR hFR

/-- **The forcing in the orders from two on**, by approximants of the gauge limit bounded in one
order more and of the form bounded in that order. -/
theorem isForceBounded_pow [ConnectedSpace M] {n : ℕ} (h2 : 2 ≤ n)
    (hn : HasOrderAcross (differenceField f 0 (crossingPath e f F B)) a b t₀ n)
    {χ : ℕ → M → ℍ[ℝ]} (hχ : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (χ k)) {w : ℕ → Form M}
    (hw : ∀ k i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (w k i)) {S : ℝ}
    (hχn : ∀ k, jetNorm f.toFun (n + 1) (χ k) ≤ S) (hwn : ∀ k, formJet f n (w k) ≤ S)
    (hχlim : Tendsto (fun k => meanNorm f.toFun (χ k - g k)) atTop (𝓝 0))
    (hwlim : ∀ i, Tendsto
      (fun k => meanNorm f.toFun (w k i - fun x => star (φ x) * η i x)) atTop (𝓝 0)) :
    IsForceBounded bas ek lam F Gl (differenceField f 0 (crossingPath e f F B))
      (velocityField f (crossingPath e f F B)) a b t₀ n := by
  refine isForceBounded_of_order fun a' b' ha hat htb hb => ?_
  obtain ⟨J, hJ⟩ := exists_formJet_le hF hc hn ha hat htb hb
  obtain ⟨Kd, C₀, -, hKd⟩ := exists_movingForce_eq hF hg hGl hek
  obtain ⟨C₁, hC₁⟩ := hg.exists_sum_sq_pow_le hek heig h2 hGl hχ hχn hχlim
  obtain ⟨Cd, hCd, hdef⟩ := hg.exists_sum_sq_pow_frameDefect_le (hF.isSmoothFamily_transition f)
    (isCompact_Icc (a := a) (b := b)) hGl hek heig h2 hχ
    (fun k => (jetNorm_mono n.le_succ _).trans (hχn k)) hχlim hw hwn hwlim
  obtain ⟨U, hU, hU'⟩ := exists_powerSum_difference_le f hF hc n
  obtain ⟨C, hC, hC'⟩ := exists_force_le f hF hG hc h2
  set c := C * (1 + |J|) ^ (n + 1) * (U + 1)
  refine ⟨4 * (|C₁| * c ^ 2) + 2 * Cd ^ 2, fun t ht S' => ?_⟩
  have htU := sdiff_subset_punctured ha hb ht
  obtain ⟨-, hKid, heq⟩ := hKd t (Ioo_subset_Icc_self htU.1)
  set u := differenceField f 0 (crossingPath e f F B) t
  set p := powerSum (zeroHessian f) n u
  have hp : 0 ≤ p := powerSum_nonneg _ _ _
  set q := velocityField f (crossingPath e f F B) t - Cylinder.frameHessian f (F t) u
  have hq : powerSum (zeroHessian f) n q ≤ c * (1 + p) := by
    refine (hC' t htU).trans ?_
    simp only [c]
    rw [mul_assoc _ (U + 1)]
    refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (add_nonneg zero_le_one (formJet_nonneg _ _))
      (add_le_add le_rfl ((hJ t ht).trans (le_abs_self J))) _) hC) ?_
      (add_nonneg zero_le_one (formJet_nonneg _ _)) (by positivity)
    nlinarith [(hU' t htU).2]
  simp only [heq]
  refine (Finset.sum_le_sum (g := fun k => 2 * ((lam k ^ n * ⟪bas k, Gl q⟫) ^ 2 +
    (lam k ^ n * ⟪bas k, Kd t u⟫) ^ 2)) fun k _ => ?_).trans ?_
  · rw [mul_add]
    exact add_sq_le
  · rw [← Finset.mul_sum, Finset.sum_add_distrib]
    refine (mul_le_mul_of_nonneg_left (add_le_add (((hC₁ S' q).1).trans
      (mul_le_mul (le_abs_self C₁) (pow_le_pow_left₀ (powerSum_nonneg _ _ _) hq 2) (sq_nonneg _)
        (abs_nonneg _))) (hdef t (Ioo_subset_Icc_self htU.1) _ hKid u S')) zero_le_two).trans ?_
    rw [mul_pow c, mul_pow Cd]
    nlinarith [mul_nonneg (mul_nonneg (abs_nonneg C₁) (sq_nonneg c)) (sq_nonneg (1 - p)),
      sq_nonneg Cd]

end IsMovingCrossing

end FarTopology.InstantonClosed
