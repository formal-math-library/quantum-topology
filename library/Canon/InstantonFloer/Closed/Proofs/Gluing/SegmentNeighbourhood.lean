/-
One reading tells apart the points of a segment of data near one of them.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.GradientReading
import Canon.InstantonFloer.Closed.Proofs.Gluing.IndexTwoTest
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentLine
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentNearDecay
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentUniqueBounds
import Canon.InstantonFloer.Closed.Proofs.Gluing.TwoGradientSliceData
import Canon.InstantonFloer.Closed.Proofs.Generic.GoodChoice
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedPhase

/-!
# One reading near a point of the moduli space of a segment

At a solution along moving frames with a vector `(τ, k)` that moves it out of its orbit a multiple
of the parameter plus the pairing with a path of forms orthogonal to the orbits, the transposed
gradient of a perturbation times a bump, is positive on the vector.  Along a segment of data
with fixed frames two sequences of points which tend to one, with uniformly decaying velocities,
and have equal readings are in the end equal, by uniqueness with the same readings, where the
adjoint rows of the reading are solved.  So the reading is injective near each point of the moduli
space.

## Main results

* `FarTopology.InstantonClosed.exists_readingPath`: the reading.
* `FarTopology.InstantonClosed.eventually_eq_of_segment_readings`: sequences with equal readings.
* `FarTopology.InstantonClosed.exists_injOn_reading_parametrisedModuli`: injectivity.
-/

open Set Filter Topology MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

/-- **A smooth segment of elements at rest outside a window** has a bounded change `η` at each
parameter, and differs near it by that change up to the second order. -/
theorem exists_bound_segmentElements {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : ℝ × ℝ → E} (hσ : ContDiff ℝ ∞ σ) {R : ℝ} {σ₀ : E}
    (hout : ∀ r t, R < |t| → σ (r, t) = σ₀) (r₀ : ℝ) :
    ∃ (η : ℝ → E) (N K : ℝ), 0 ≤ N ∧ 0 ≤ K ∧ Continuous η ∧ (∀ t, R < |t| → η t = 0) ∧
      (∀ t, HasDerivAt (fun r => σ (r, t)) (η t) r₀) ∧ (∀ t, ‖η t‖ ≤ N) ∧
      ∀ r r', |r - r₀| ≤ 1 → |r' - r₀| ≤ 1 → ∀ t, ‖σ (r, t)‖ ≤ N ∧
        ‖σ (r, t) - σ (r₀, t)‖ ≤ K * |r - r₀| ∧
        ‖σ (r', t) - σ (r, t) - (r' - r) • η t‖ ≤
          K * max |r - r₀| |r' - r₀| * |r' - r| := by
  set D : ℝ × ℝ → E := fun p => fderiv ℝ σ p (1, 0)
  have hD : ContDiff ℝ ∞ D :=
    ((contDiff_infty_iff_fderiv.1 hσ).2).clm_apply contDiff_const
  have hσd : ∀ r t, HasDerivAt (fun r => σ (r, t)) (D (r, t)) r := fun r t =>
    ((hσ.differentiable (n := ∞) (by simp)) (r, t)).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id r).prodMk (hasDerivAt_const r t))
  have hDd : ∀ r t, HasDerivAt (fun r => D (r, t)) (fderiv ℝ D (r, t) (1, 0)) r := fun r t => by
    have h : HasFDerivAt D (fderiv ℝ D (r, t)) (r, t) :=
      ((hD.differentiable (n := ∞) (by simp)) (r, t)).hasFDerivAt
    exact h.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r t))
  have hrest : ∀ r t, R < |t| → D (r, t) = 0 := fun r t ht =>
    (hσd r t).unique ((hasDerivAt_const r σ₀).congr_of_eventuallyEq
      (.of_forall fun s => hout s t ht))
  have hbox : IsCompact (Icc (r₀ - 1) (r₀ + 1) ×ˢ Icc (-|R|) |R|) :=
    isCompact_Icc.prod isCompact_Icc
  have hmem : ∀ t, R < |t| ∨ t ∈ Icc (-|R|) |R| := fun t =>
    (lt_or_ge R |t|).imp id fun h => abs_le.1 (h.trans (le_abs_self R))
  obtain ⟨N₁, hN₁⟩ := hbox.exists_bound_of_continuousOn hσ.continuous.continuousOn
  obtain ⟨N₂, hN₂⟩ := hbox.exists_bound_of_continuousOn hD.continuous.continuousOn
  obtain ⟨K, hK⟩ := hbox.exists_bound_of_continuousOn
    (((hD.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
      (f := fun p => fderiv ℝ D p (1, 0)))
  set N := |N₁| + |N₂| + ‖σ₀‖
  have hI : ∀ {s : ℝ}, |s - r₀| ≤ 1 → s ∈ Icc (r₀ - 1) (r₀ + 1) := fun {s} h =>
    ⟨by linarith [(abs_le.1 h).1], by linarith [(abs_le.1 h).2]⟩
  have hDN : ∀ {s}, |s - r₀| ≤ 1 → ∀ t, ‖D (s, t)‖ ≤ N := fun {s} hs t =>
    (hmem t).elim (fun h => by rw [hrest s t h, norm_zero]; positivity) fun h =>
      ((hN₂ _ ⟨hI hs, h⟩).trans (le_abs_self _)).trans
        ((le_add_of_nonneg_left (abs_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _)))
  have h₀ : |r₀ - r₀| ≤ 1 := by simp
  have hconv : Convex ℝ (Icc (r₀ - 1) (r₀ + 1)) := convex_Icc _ _
  have hDlip : ∀ {s}, |s - r₀| ≤ 1 → ∀ t, ‖D (s, t) - D (r₀, t)‖ ≤ |K| * |s - r₀| := fun {s} hs t =>
    (hmem t).elim (fun h => by rw [hrest s t h, hrest r₀ t h, sub_self, norm_zero]; positivity)
      fun h => by
        simpa using hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun u _ => (hDd u t).hasDerivWithinAt)
          (fun u hu => (hK _ (Set.mk_mem_prod hu h)).trans (le_abs_self K)) (hI h₀) (hI hs)
  refine ⟨fun t => D (r₀, t), N, max N |K|, by positivity, le_max_of_le_left (by positivity),
    hD.continuous.comp (by fun_prop), fun t ht => hrest r₀ t ht, fun t => hσd r₀ t,
    fun t => hDN h₀ t, fun r r' hr hr' t => ⟨?_, ?_, ?_⟩⟩
  · rcases hmem t with h | h
    · rw [hout r t h]
      exact le_add_of_nonneg_left (by positivity)
    · exact ((hN₁ _ ⟨hI hr, h⟩).trans (le_abs_self _)).trans
        ((le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _)))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left N |K|) (abs_nonneg _))
    simpa using hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (hσd u t).hasDerivWithinAt)
      (fun u hu => hDN (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩) t) (hI h₀) (hI hr)
  · have hmax : max |r - r₀| |r' - r₀| ≤ 1 := max_le hr hr'
    have h := (convex_uIcc r r').norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u => σ (u, t) - u • D (r₀, t)) (f' := fun u => D (u, t) - D (r₀, t))
      (C := max N |K| * max |r - r₀| |r' - r₀|) (fun u _ => ((hσd u t).sub
        (((hasDerivAt_id u).smul_const (D (r₀, t))).congr_deriv (one_smul ℝ _))).hasDerivWithinAt)
      (fun u hu => ?_) left_mem_uIcc right_mem_uIcc
    · rw [Real.norm_eq_abs] at h
      refine le_trans (le_of_eq (congrArg norm ?_)) h
      rw [sub_smul]
      abel
    · have hu' : |u - r₀| ≤ max |r - r₀| |r' - r₀| :=
        (convex_closedBall r₀ _).ordConnected.uIcc_subset (le_max_left _ |r' - r₀|)
          (le_max_right |r - r₀| _) hu
      exact (hDlip (hu'.trans hmax) t).trans (mul_le_mul (le_max_right _ _) hu' (abs_nonneg _)
        (le_max_of_le_right (abs_nonneg K)))

/-- The element of two of a smooth family is smooth, the second moved to the first frame. -/
theorem contDiff_sumElement_moved {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
    {P' : PerturbationFamily e'} {q : X → P.Element} {q' : X → P'.Element}
    (hq : ContDiff ℝ ∞ q) (hq' : ContDiff ℝ ∞ q') :
    ContDiff ℝ ∞ fun x => sumElement (q x) (movedElement e (q' x)) := by
  let L : P.Element × P'.Element →L[ℝ] (sumFamily P (movedFamily e P')).Element :=
    { toFun := fun p => sumElement p.1 (movedElement e p.2)
      map_add' := fun p q => Subtype.ext (funext fun i => by
        show Sum.elim (fun k => p.1.1 k + q.1.1 k) (fun k => p.2.1 k + q.2.1 k) (sumIndex i) =
          Sum.elim p.1.1 p.2.1 (sumIndex i) + Sum.elim q.1.1 q.2.1 (sumIndex i)
        cases sumIndex i <;> rfl)
      map_smul' := fun c p => sumElement_moved_smul c p.1 p.2
      cont := continuous_sumElement_moved continuous_fst continuous_snd }
  exact L.contDiff.comp (hq.prodMk hq')

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {F : ℝ → OrientedFrame o}
  (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)

include hF

/-- **A positive reading**: a multiple of the parameter plus the pairing with a path of forms of
compact support orthogonal to the orbits is positive on a vector which moves the solution out of
its orbit. -/
theorem exists_readingPath [ConnectedSpace M] {A : ℝ → Form M} (hA : IsSmoothPath A)
    (hc : ∀ t, IsConnection (A t)) (hirr : ∀ t, IsIrreducible (F t) (A t)) {τ : ℝ}
    {k : PairPath M} (hk : k ∈ sections e)
    (hne : τ ≠ 0 ∨ ∃ t, ¬∃ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ ∧
      (∀ x, (ψ x).re = 0) ∧ (k t).2 = covDeriv (F t) (A t) ψ) :
    ∃ (b L : ℝ) (h : ℝ → Form M), IsSmoothPath h ∧
      (∀ t, IsConnection (h t)) ∧ (∀ t, L < |t| → h t = 0) ∧
      (∀ t (ψ : M → ℍ[ℝ]), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
        l2Inner e (covDeriv (F t) (A t) ψ) (h t) = 0) ∧
      0 < b * τ + ∫ t, l2Inner e (k t).2 (h t) := by
  by_cases hτ : τ = 0
  swap
  · refine ⟨τ, 0, fun _ => 0, fun a => contMDiff_const,
      fun t a => ⟨contMDiff_const, fun _ => rfl⟩, fun t _ => rfl,
      fun t ψ _ => by simp [l2Inner], ?_⟩
    simp only [l2Inner, Pi.zero_apply, inner_zero_right, Finset.sum_const_zero, integral_zero,
      add_zero]
    exact mul_self_pos.2 hτ
  obtain ⟨t₀, ht₀⟩ := hne.resolve_left (not_not.2 hτ)
  obtain ⟨Q⟩ := InstantonFloer.Closed.nonempty_perturbationSpace (e := e)
  have hkc : ∀ t, IsConnection (k t).2 := fun t a =>
    ⟨contMDiff_slice (F := fun s y => (k s).2 a y) (hk.2.1 a) t, fun y => (hk.2.2.1 t y).2 a⟩
  obtain ⟨ρ, hρ⟩ := exists_gradientReading_pos (F t₀) Q (hc t₀) (hirr t₀) (hkc t₀) ht₀
  set g : ℝ → Form M := fun t => gradientReading Q.toPerturbationFamily (F t) ρ (A t)
  have hg : ∀ a, Continuous fun q : ℝ × M => g q.1 a q.2 := fun a => by
    simpa [g] using (isSmoothPath_smul_gradientReading Q.toPerturbationFamily ρ hF hA hc
      (contDiff_const (c := (1 : ℝ))) a).continuous
  obtain ⟨χ, l, r, hχ, hlr, hχs, hint⟩ := exists_bump_integral_ne_zero
    (F := fun t => l2Inner e (k t).2 (g t))
    (continuous_l2Inner_family (fun a => (hk.2.1 a).continuous) hg) (t := t₀) hρ.ne'
  set J := ∫ t, χ t * l2Inner e (k t).2 (g t)
  refine ⟨0, max |l| |r|, fun t => (J * χ t) • g t,
    isSmoothPath_smul_gradientReading Q.toPerturbationFamily ρ hF hA hc (contDiff_const.mul hχ),
    fun t => (isConnection_gradientReading Q.toPerturbationFamily (F t) ρ (hc t)).smul _,
    fun t ht => ?_, fun t ψ hψ => ?_, ?_⟩
  · beta_reduce
    rw [hχs t fun h => ht.not_ge (abs_le_max_abs_abs h.1 h.2), mul_zero, zero_smul]
  · have h := l2Inner_covDeriv_gradientReading Q.toPerturbationFamily (F t) ρ (hc t) hψ
    simp only [g, l2Inner, Pi.smul_apply, real_inner_smul_right, ← Finset.mul_sum,
      integral_const_mul] at h ⊢
    rw [h, mul_zero]
  · rw [zero_mul, zero_add]
    have h : ∀ t, l2Inner e (k t).2 ((J * χ t) • g t) = J * (χ t * l2Inner e (k t).2 (g t)) :=
      fun t => by
        simp only [l2Inner, Pi.smul_apply, real_inner_smul_right, ← Finset.mul_sum,
          integral_const_mul, mul_assoc]
    simp only [h, integral_const_mul]
    exact mul_self_pos.2 hint

variable {R : ℝ} (hFe : ∀ t, R ≤ |t| → F t = e)

include hFe

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- Frames at rest outside a window move with bounded velocity inside it alone. -/
theorem exists_abs_pathVelocity_le : ∃ C, 0 ≤ C ∧
    (∀ t, t ∉ Icc (-R) R → pathVelocity e F t = 0) ∧
      ∀ t x i j, |pathVelocity e F t x i j| ≤ C := by
  have hwin : ∀ t, t ∉ Icc (-R) R → pathVelocity e F t = 0 := fun t ht =>
    (pathVelocity_congr ((continuous_abs.tendsto t).eventually
      (eventually_gt_nhds (lt_of_not_ge fun h => ht (abs_le.1 h)))
        |>.mono fun s hs => hFe s hs.le)).trans (pathVelocity_const t)
  choose B hB using fun i j => ((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn
      (f := fun p : ℝ × M => pathVelocity e F p.1 p.2 i j) (by
        simp only [pathVelocity, Matrix.mul_apply, Matrix.of_apply,
          fun t : ℝ => congrFun (inv_transition e (F t))]
        exact (continuous_finsetSum _ fun k _ => (contMDiff_timeDeriv (hF i k)).continuous.mul
          (contMDiff_transition_path_inv hF k j).continuous).continuousOn)
  refine ⟨∑ i, ∑ j, |B i j|, by positivity, hwin, fun t x i j => ?_⟩
  by_cases ht : t ∈ Icc (-R) R
  · exact ((hB i j (t, x) ⟨ht, trivial⟩).trans (le_abs_self _)).trans
      ((Finset.single_le_sum (f := fun l => |B i l|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun l => ∑ k, |B l k|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
  · rw [hwin t ht]
    simpa using Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg (B i j)

variable {Q : PerturbationFamily e} {α β : Form M} {Z : ℝ → Form M} {b : ℝ} {h : ℝ → Form M}

/-- **Sequences with equal readings are equal in the end.**  Along a segment of elements two
sequences of solutions which tend uniformly to one solution, with uniformly decaying velocities,
and have the same readings are in the end equal with their parameters, where the adjoint rows of
the reading are solved along that solution. -/
theorem eventually_eq_of_segment_readings {σ : ℝ × ℝ → Q.Element} (hσ : Continuous σ)
    {η : ℝ → Q.Element} (hη : Continuous η) {r₀ N K₅ : ℝ} (hN : 0 ≤ N) (hK₅ : 0 ≤ K₅)
    (hR : 0 ≤ R) (hηw : ∀ t, R < |t| → η t = 0) (hηN : ∀ t, ‖η t‖ ≤ N)
    (hσd : ∀ r r', |r - r₀| ≤ 1 → |r' - r₀| ≤ 1 → ∀ t, ‖σ (r, t)‖ ≤ N ∧
      ‖σ (r, t) - σ (r₀, t)‖ ≤ K₅ * |r - r₀| ∧
      ‖σ (r', t) - σ (r, t) - (r' - r) • η t‖ ≤ K₅ * max |r - r₀| |r' - r₀| * |r' - r|)
    {K₀ : ℝ} (hD : IsSliceData e F (fun t => Q.gradient (σ (r₀, t))) K₀)
    (hZ : IsPathSolution e F (fun t => Q.gradient (σ (r₀, t))) α β Z)
    {κ : ℝ} (hκ : 0 < κ)
    (hκd : ∀ t (ψ : functionFields e), κ * ‖ψ‖ ≤ ‖frameGauge (F t) (hZ.1 t) ψ‖)
    (hhc : ∀ a, Continuous fun q : ℝ × M => h q.1 a q.2) (hh : ∀ t, IsConnection (h t))
    {L : ℝ} (hhs : ∀ t, L < |t| → h t = 0)
    (horth : ∀ t (ψ : M → ℍ[ℝ]), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
      l2Inner e (covDeriv (F t) (Z t) ψ) (h t) = 0)
    {c c₀ : ℝ} (hc : 0 ≤ c) (hc₀ : 0 ≤ c₀)
    (hadj : ∀ (ρ : ℝ → ℝ) (f : formFields e) (l r : ℝ), l ≤ r → ContDiff ℝ ∞ ρ →
      (∀ t, t ∉ Icc l r → ρ t = 0) →
      ∃ (u : PairPath M) (hu : IsBddPairPath e u) (q : Unit → ℝ),
        Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        Tendsto (fun t => ‖hu.timeDeriv.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        (∀ t ψ, ⟪formProj (hu.fieldPath t), frameGauge (F t) (hZ.1 t) ψ⟫ =
          -⟪scaleFunctions e (density hD t) (funProj (hu.timeDeriv.fieldPath t)), ψ⟫) ∧
        (∀ t x, ⟪formProj (hu.timeDeriv.fieldPath t) + scaleForms e (density hD t)
              (frameGauge (F t) (hZ.1 t) (funProj (hu.fieldPath t))) + ρ t • f -
                ∑ i, q i • toFormFields e (h t) (hh t),
            x⟫ + ⟪formProj (hu.fieldPath t),
              movingHessian hD.smooth hD.slope t (hZ.1 t) x⟫ = 0) ∧
        (∫ t in -R..R, ⟪formProj (hu.fieldPath t), segmentColumn (F := F) hZ.1 η t⟫) =
          ∑ i, q i * b ∧
        ∀ R', 0 ≤ R' → ∫ t in -R'..R', ‖formProj (hu.fieldPath t)‖ ≤
          c * ∫ t in l..r, ‖ρ t • f‖)
    (hker : ∃ (u : PairPath M) (hu : IsBddPairPath e u) (q : Unit → ℝ),
      Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
      Tendsto (fun t => ‖hu.timeDeriv.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
      (∀ t ψ, ⟪formProj (hu.fieldPath t), frameGauge (F t) (hZ.1 t) ψ⟫ =
        -⟪scaleFunctions e (density hD t) (funProj (hu.timeDeriv.fieldPath t)), ψ⟫) ∧
      (∀ t x, ⟪formProj (hu.timeDeriv.fieldPath t) + scaleForms e (density hD t)
            (frameGauge (F t) (hZ.1 t) (funProj (hu.fieldPath t))) -
              ∑ i, q i • toFormFields e (h t) (hh t),
          x⟫ + ⟪formProj (hu.fieldPath t),
            movingHessian hD.smooth hD.slope t (hZ.1 t) x⟫ = 0) ∧
      (∫ t in -R..R, ⟪formProj (hu.fieldPath t), segmentColumn (F := F) hZ.1 η t⟫) -
        ∑ i, q i * b = 1 ∧
      ∀ R', 0 ≤ R' → ∫ t in -R'..R', ‖formProj (hu.fieldPath t)‖ ≤ c₀)
    {r r' : ℕ → ℝ} {γ γ' : ℕ → Form M} {A A' : ℕ → ℝ → Form M}
    (hr : Tendsto r atTop (𝓝 r₀)) (hr' : Tendsto r' atTop (𝓝 r₀))
    (hA : ∀ n, IsPathSolution e F (fun t => Q.gradient (σ (r n, t))) α (γ n) (A n))
    (hA' : ∀ n, IsPathSolution e F (fun t => Q.gradient (σ (r' n, t))) α (γ' n) (A' n))
    {δ C : ℝ} (hδ : 0 < δ)
    (hdec : ∀ t a x, ‖formVelocity Z t a x‖ ≤ C * Real.exp (-δ * |t|) ∧
      ∀ n, ‖formVelocity (A n) t a x‖ ≤ C * Real.exp (-δ * |t|) ∧
        ‖formVelocity (A' n) t a x‖ ≤ C * Real.exp (-δ * |t|))
    (huni : ∀ a, TendstoUniformly (fun n (p : ℝ × M) => A n p.1 a p.2)
      (fun p => Z p.1 a p.2) atTop)
    (huni' : ∀ a, TendstoUniformly (fun n (p : ℝ × M) => A' n p.1 a p.2)
      (fun p => Z p.1 a p.2) atTop)
    (heq : ∀ n, b * r n + ∫ t, l2Inner e (A n t) (h t) =
      b * r' n + ∫ t, l2Inner e (A' n t) (h t)) :
    ∀ᶠ n in atTop, r n = r' n ∧ A n = A' n := by
  obtain ⟨Cv, hCv, hwin, hVb⟩ := exists_abs_pathVelocity_le hF hFe
  obtain ⟨a, C₀, ha, hC₀, hw⟩ := exists_density_mem_Icc hF hFe hD
  choose Sb hSb using fun i => ((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn
      (f := fun p : ℝ × M => Z p.1 i p.2) (hZ.2.1 i).continuous.continuousOn
  set S₀ := ∑ i, |Sb i| + 1
  have hZb : ∀ t ∈ Icc (-R) R, ∀ i x, ‖Z t i x‖ ≤ S₀ - 1 := fun t ht i x =>
    ((hSb i (t, x) ⟨ht, trivial⟩).trans (le_abs_self _)).trans <| by
      simpa [S₀] using Finset.single_le_sum (f := fun k => |Sb k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)
  obtain ⟨ν, n₀, K, hν, hν0, hn₀, hnK, hV, hmover⟩ :=
    exists_rate_of_decay (S₀ := S₀) hwin hCv hVb (by positivity) hδ C
  obtain ⟨ρ₀, hρ₀, huniq⟩ := exists_radius_eq_of_segment_readings (P := Q) hF hFe
    (a := a) (κ := κ) (c := c) (c₀ := c₀) (C := C₀) (K := K) hN hK₅ ha hκ hc hc₀ hC₀
  set ε := min ρ₀ 1
  have hε : 0 < ε := lt_min hρ₀ one_pos
  have hhf : Continuous fun t => toFormFields e (h t) (hh t) := continuous_induced_rng.2
    (continuous_fields ((continuous_const (y := (0 : ℍ[ℝ]))).congr fun p =>
      (congrFun (mem_formFields.1 (toFormFields e _ (hh p.1)).2) p.2).symm)
      fun i => (hhc i).congr fun p => by rw [Function.comp_apply, toPair_toFormFields])
  have horth' : ∀ t ψ, ⟪toFormFields e (h t) (hh t), frameGauge (F t) (hZ.1 t) ψ⟫ = 0 :=
    fun t ψ => by
      refine (inner_formField (hh t) _).trans ?_
      rw [Submodule.subtype_apply, toPair_frameGauge, l2Inner_comm]
      exact horth t _ (isSmoothPair_toPair ψ.1).1
  filter_upwards [eventually_all.2 fun i => Metric.tendstoUniformly_iff.1 (huni i) ε hε,
    eventually_all.2 fun i => Metric.tendstoUniformly_iff.1 (huni' i) ε hε,
    Metric.tendsto_nhds.1 hr ε hε, Metric.tendsto_nhds.1 hr' ε hε] with n h1 h2 h3 h4
  have hclose : ∀ t i x, ‖A n t i x - Z t i x‖ ≤ ε ∧ ‖A' n t i x - Z t i x‖ ≤ ε := fun t i x => by
    constructor <;> rw [← dist_eq_norm, dist_comm]
    exacts [(h1 i (t, x)).le, (h2 i (t, x)).le]
  rw [Real.dist_eq] at h3 h4
  have hs1 : ∀ {s}, |s - r₀| < ε → |s - r₀| ≤ 1 := fun hs => hs.le.trans (min_le_right _ _)
  have hb : ∀ {B : ℝ → Form M}, (∀ t i x, ‖B t i x - Z t i x‖ ≤ ε) →
      ∀ t ∈ Icc (-R) R, ∀ i x, ‖B t i x‖ ≤ S₀ := fun {B} hB t ht i x => by
    linarith [norm_le_norm_add_norm_sub' (B t i x) (Z t i x), hZb t ht i x,
      (hB t i x).trans (min_le_right ρ₀ 1)]
  -- the readings are the phases
  have hph : ∀ᶠ T in atTop, (∫ t in -T..T,
      ⟪diffField e ((hA n).1 t) ((hA' n).1 t), toFormFields e (h t) (hh t)⟫) +
        b * (r' n - r n) = 0 := by
    have hint : ∀ {B : ℝ → Form M}, IsSmoothPath B →
        Integrable fun t => l2Inner e (B t) (h t) := fun {B} hB =>
      (continuous_l2Inner_family (fun i => (hB i).continuous) hhc).integrable_of_hasCompactSupport
        (HasCompactSupport.intro (isCompact_Icc (a := -L) (b := L)) fun t ht => by
          rw [hhs t (lt_of_not_ge fun h => ht (abs_le.1 h))]
          simp [l2Inner])
    filter_upwards [eventually_ge_atTop |L|] with T hT
    have hdiff : ∀ t, ⟪diffField e ((hA n).1 t) ((hA' n).1 t), toFormFields e (h t) (hh t)⟫ =
        l2Inner e (A' n t) (h t) - l2Inner e (A n t) (h t) := fun t => by
      rw [real_inner_comm]
      refine (inner_formField (hh t) _).trans ?_
      rw [Submodule.subtype_apply, toPair_diffField, l2Inner_comm]
      have h := l2Inner_add_smul_left e (fun a => ((hA' n).1 t a).1.continuous)
        (fun a => ((hA n).1 t a).1.continuous) (fun a => (hh t a).1.continuous) 1 (-1)
      simpa [sub_eq_add_neg] using h
    rw [← integral_eq_intervalIntegral_of_forall (by linarith [abs_nonneg L]) fun t ht => by
      rw [hdiff, hhs t (lt_of_not_ge fun h => ht (abs_le.1
        (h.trans ((le_abs_self L).trans hT))))]
      simp [l2Inner]]
    simp only [hdiff]
    rw [integral_sub (hint (hA' n).2.1) (hint (hA n).2.1)]
    linarith [heq n]
  obtain ⟨hs, hB⟩ := huniq hD (hσ.comp (Continuous.prodMk_right (r n)))
    (hσ.comp (Continuous.prodMk_right (r' n))) hη
    (fun t => ⟨(hσd r₀ r₀ (by simp) (by simp) t).1, (hσd _ _ (hs1 h3) (hs1 h3) t).1,
      (hσd _ _ (hs1 h4) (hs1 h4) t).1, hηN t⟩)
    (show -R ≤ R by linarith)
    (fun t ht => ⟨hwin t ht, hηw t (lt_of_not_ge fun h => ht (abs_le.1 h))⟩) hw hZ (hA n) (hA' n)
    hκd (fun _ t => toFormFields e (h t) (hh t)) (fun _ => b) (fun _ => hhf) (fun _ => horth') hadj
    hker ν n₀ hν hν0 hn₀ hnK hV
    (fun t i x => hmover hZ (fun t i x => (hdec t i x).1)
      (fun t ht i x => (hZb t ht i x).trans (by linarith)) t i x)
    (fun t i x => ⟨hmover (hA n) (fun t i x => ((hdec t i x).2 n).1)
        (hb fun t i x => (hclose t i x).1) t i x,
      hmover (hA' n) (fun t i x => ((hdec t i x).2 n).2) (hb fun t i x => (hclose t i x).2) t i x⟩)
    (r := ε) (s := r' n - r n) hε (min_le_left _ _) hclose
    (fun t => ⟨(hσd _ _ (hs1 h3) (hs1 h3) t).2.1.trans (mul_le_mul_of_nonneg_left h3.le hK₅),
      (hσd _ _ (hs1 h3) (hs1 h4) t).2.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (max_le h3.le h4.le) hK₅) (abs_nonneg _))⟩)
    fun _ => hph
  exact ⟨(sub_eq_zero.1 hs).symm, hB.symm⟩

section Moduli

variable [ConnectedSpace M] {e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} {H : Homotopy P π P' π'}
  {K : Homotopy P' π' P π} {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ} {d : OrientationData P π}
  {a z : IrreducibleCriticalClass P π}

omit hF hFe [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The path of a point of the moduli space solves at its parameter. -/
theorem exists_isPathSolution_pathForm (x : parametrisedModuli H K T c (fun _ => F) d a z) :
    ∃ g ∈ gaugeGroup M, IsPathSolution e F (contractionGradient H K T c x.1.1) (d.rep a)
      (gaugeTransform e g (d.rep z)) (pathForm x.1.2) := by
  obtain ⟨-, B, g, hg, hB, -, hxB⟩ := x.2
  exact ⟨g, hg, (funext fun t => funext fun i => funext fun p => hxB t p i :
    pathForm x.1.2 = B).symm ▸ hB⟩

omit hFe in
/-- **One reading tells near points of a segment apart.**  At a point of the moduli space of a
contraction at fixed frames with a positive parameter tangent a multiple of the parameter plus the
pairing with a path of forms orthogonal to the orbits is positive on the tangent and injective
near the point, where converging points decay uniformly along subsequences and the adjoint rows of
positive readings are solved. -/
theorem exists_injOn_reading_parametrisedModuli (hT : 1 ≤ T) {ρ : ℝ × ℝ → P.Element}
    (hρ : ContDiff ℝ ∞ ρ) (hc : ∀ r t i, c r t i = (ρ (r, t)).1 i)
    (hρout : ∀ r t, T + 1 ≤ |t| → ρ (r, t) = 0) (hFe : ∀ t, T + 1 ≤ |t| → F t = e)
    (hnear : ∀ (x : parametrisedModuli H K T c (fun _ => F) d a z)
      (u : ℕ → parametrisedModuli H K T c (fun _ => F) d a z), Tendsto u atTop (𝓝 x) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ, ∀ n j w t i y,
          ‖e.iteratedDeriv w
            (formVelocity^[j + 1] (fun t i y => (u (φ n)).1.2 (t, y) i) t i) y‖ ≤
              C j w * Real.exp (-δ * |t|)) ∧
        ∀ j w i, TendstoUniformly
          (fun n (q : ℝ × M) => e.iteratedDeriv w
            (formVelocity^[j] (fun t i y => (u (φ n)).1.2 (t, y) i) q.1 i) q.2)
          (fun q => e.iteratedDeriv w
            (formVelocity^[j] (fun t i y => x.1.2 (t, y) i) q.1 i) q.2) atTop)
    (hrows : ∀ (y : parametrisedModuli H K T c (fun _ => F) d a z) (τ : ℝ) (k : PairPath M),
      IsPositiveParameterTangent H K T c (fun _ => F) d a z y.1 τ k →
      ∀ (Q : PerturbationFamily e) (σ : ℝ × ℝ → Q.Element), ContDiff ℝ ∞ σ →
      (∀ r t B, IsConnection B → contractionGradient H K T c r t B = Q.gradient (σ (r, t)) B) →
      ∀ η : ℝ → Q.Element, (∀ t, HasDerivAt (fun r => σ (r, t)) (η t) y.1.1) →
      ∀ {K₀ : ℝ} (hD : IsSliceData e F (fun t => Q.gradient (σ (y.1.1, t))) K₀) {β : Form M}
        (hZ : IsPathSolution e F (fun t => Q.gradient (σ (y.1.1, t))) (d.rep a) β (pathForm y.1.2))
        (b : ℝ) (h : ℝ → Form M), IsSmoothPath h →
      ∀ (hh : ∀ t, IsConnection (h t)), (∃ L, ∀ t, L < |t| → h t = 0) →
      (∀ t (ψ : M → ℍ[ℝ]), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
        l2Inner e (covDeriv (F t) (pathForm y.1.2 t) ψ) (h t) = 0) →
      0 < b * τ + ∫ t, l2Inner e (k t).2 (h t) →
      ∃ c₁ c₀, 0 ≤ c₁ ∧ 0 ≤ c₀ ∧
      (∀ (χ : ℝ → ℝ) (v : formFields e) (l r : ℝ), l ≤ r → ContDiff ℝ ∞ χ →
        (∀ t, t ∉ Icc l r → χ t = 0) →
        ∃ (u : PairPath M) (hu : IsBddPairPath e u) (q : Unit → ℝ),
          Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
          Tendsto (fun t => ‖hu.timeDeriv.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
          (∀ t ψ, ⟪formProj (hu.fieldPath t), frameGauge (F t) (hZ.1 t) ψ⟫ =
            -⟪scaleFunctions e (density hD t) (funProj (hu.timeDeriv.fieldPath t)), ψ⟫) ∧
          (∀ t x, ⟪formProj (hu.timeDeriv.fieldPath t) + scaleForms e (density hD t)
                (frameGauge (F t) (hZ.1 t) (funProj (hu.fieldPath t))) + χ t • v -
                  ∑ i, q i • toFormFields e (h t) (hh t),
              x⟫ + ⟪formProj (hu.fieldPath t),
                movingHessian hD.smooth hD.slope t (hZ.1 t) x⟫ = 0) ∧
          (∫ t in -(T + 1)..T + 1,
            ⟪formProj (hu.fieldPath t), segmentColumn (F := F) hZ.1 η t⟫) = ∑ i, q i * b ∧
          ∀ R', 0 ≤ R' → ∫ t in -R'..R', ‖formProj (hu.fieldPath t)‖ ≤
            c₁ * ∫ t in l..r, ‖χ t • v‖) ∧
      ∃ (u : PairPath M) (hu : IsBddPairPath e u) (q : Unit → ℝ),
        Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        Tendsto (fun t => ‖hu.timeDeriv.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        (∀ t ψ, ⟪formProj (hu.fieldPath t), frameGauge (F t) (hZ.1 t) ψ⟫ =
          -⟪scaleFunctions e (density hD t) (funProj (hu.timeDeriv.fieldPath t)), ψ⟫) ∧
        (∀ t x, ⟪formProj (hu.timeDeriv.fieldPath t) + scaleForms e (density hD t)
              (frameGauge (F t) (hZ.1 t) (funProj (hu.fieldPath t))) -
                ∑ i, q i • toFormFields e (h t) (hh t),
            x⟫ + ⟪formProj (hu.fieldPath t),
              movingHessian hD.smooth hD.slope t (hZ.1 t) x⟫ = 0) ∧
        (∫ t in -(T + 1)..T + 1,
          ⟪formProj (hu.fieldPath t), segmentColumn (F := F) hZ.1 η t⟫) - ∑ i, q i * b = 1 ∧
        ∀ R', 0 ≤ R' → ∫ t in -R'..R', ‖formProj (hu.fieldPath t)‖ ≤ c₀)
    (y : parametrisedModuli H K T c (fun _ => F) d a z) {τ : ℝ} {k : PairPath M}
    (hk : IsPositiveParameterTangent H K T c (fun _ => F) d a z y.1 τ k) :
    ∃ (b : ℝ) (h : ℝ → Form M), (∀ i, Continuous fun q : ℝ × M => h q.1 i q.2) ∧
      (∀ t, IsConnection (h t)) ∧ (∃ L, ∀ t, L < |t| → h t = 0) ∧
      (∀ t (ψ : M → ℍ[ℝ]), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
        l2Inner e (covDeriv (F t) (pathForm y.1.2 t) ψ) (h t) = 0) ∧
      0 < b * τ + ∫ t, l2Inner e (k t).2 (h t) ∧
      ∃ U ∈ 𝓝 y, InjOn (fun x : parametrisedModuli H K T c (fun _ => F) d a z =>
        b * x.1.1 + ∫ t, l2Inner e (pathForm x.1.2 t) (h t)) U := by
  classical
  obtain ⟨g₀, hg₀, hsol⟩ := exists_isPathSolution_pathForm y
  have hα := isConnection_rep d a
  have hz := isConnection_rep d z
  have hβ := isConnection_gaugeTransform e hg₀ hz
  have hR : (0 : ℝ) ≤ T + 1 := by linarith
  obtain ⟨_, _, _, -, -, -, -, -, -, hρb⟩ := exists_bound_segmentElements hρ (R := T + 1)
    (σ₀ := 0) (fun r t ht => hρout r t ht.le) y.1.1
  have hir := isIrreducible_of_contraction_start (F := fun _ => F) (r := y.1.1) hF hFe
    (ρ := fun t => ρ (y.1.1, t)) (fun t => funext (hc y.1.1 t))
    (fun t => (hρb y.1.1 y.1.1 (by simp) (by simp) t).1) hα hβ (isIrreducible_rep d a) hsol
  -- the reading
  obtain ⟨b, L, h, hhm, hh, hhs, horth, hpos⟩ :
      ∃ (b L : ℝ) (h : ℝ → Form M), IsSmoothPath h ∧
        (∀ t, IsConnection (h t)) ∧ (∀ t, L < |t| → h t = 0) ∧
        (∀ t (ψ : M → ℍ[ℝ]), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
          l2Inner e (covDeriv (F t) (pathForm y.1.2 t) ψ) (h t) = 0) ∧
        0 < b * τ + ∫ t, l2Inner e (k t).2 (h t) := by
    refine exists_readingPath hF hsol.2.1 hsol.1 hir hk.1 (or_iff_not_imp_left.2 fun hτ => ?_)
    obtain rfl : τ = 0 := not_not.1 hτ
    obtain ⟨hks, hz₀, g, hg, hA, Q', m, hfr, hpos', -⟩ := hk
    have hne : k ≠ 0 := fun h0 => by
      rw [h0, mul_zero, add_zero] at hpos'
      exact absurd (congrFun (hfr.2.Q_zero (Submodule.zero_mem _)) (1 : Fin 2)) hpos'.ne'
    rw [parametrisedLinearization_zero] at hz₀
    by_contra hall
    push Not at hall
    refine hne (eq_zero_of_forms_pureGauge hF
      (hasChainRule_contractionGradient H K (fun t => funext (hc y.1.1 t)) _)
      (fun _ hg t _ hB => contractionGradient_gaugeTransform H K T c hg _ t hB) hR
      (fun t ht => ?_) (fun t ht => ?_) hA
      (fun t₀ => eventually_mul_le_integral_covDeriv e hF hA.2.1 hA.1 (hir t₀)) hks hz₀ hall)
    · rw [hFe t (le_abs.2 (Or.inr (by linarith))), hFe _ (by rw [abs_neg]; exact le_abs_self _)]
    · rw [hFe t (ht.trans (le_abs_self t)), hFe _ (le_abs_self _)]
  have hhc : ∀ i, Continuous fun q : ℝ × M => h q.1 i q.2 := fun i => (hhm i).continuous
  refine ⟨b, h, hhc, hh, ⟨L, hhs⟩, horth, hpos, ?_⟩
  -- the segment as elements of one family
  obtain ⟨Φ, Φ', hΦ, hΦ', hGΦ, hΦout, -⟩ :=
    exists_twoGradient_contraction (H := H) (K := K) hT hρ hc hρout
  set σ : ℝ × ℝ → (sumFamily P (movedFamily e P')).Element :=
    fun q => sumElement (Φ q) (movedElement e (Φ' q))
  have hσ : ContDiff ℝ ∞ σ := contDiff_sumElement_moved hΦ hΦ'
  have hGσ : ∀ r t B, IsConnection B → contractionGradient H K T c r t B =
      (sumFamily P (movedFamily e P')).gradient (σ (r, t)) B := fun r t B hB => by
    rw [hGΦ r t B hB, gradient_sumElement_moved _ _ hB]
  obtain ⟨η, N, K₅, hN, hK₅, hηc, hηw, hηd, hηN, hσd⟩ :=
    exists_bound_segmentElements hσ (R := T + 1) (σ₀ := sumElement π (movedElement e 0))
      (fun r t ht => by simp only [σ, hΦout r t ht]) y.1.1
  obtain ⟨K₁, hK₁, hslice⟩ :=
    exists_isSliceData_gradientPath (P := sumFamily P (movedFamily e P')) hF hFe hN
  have hD := hslice (fun t => σ (y.1.1, t)) (hσ.continuous.comp (Continuous.prodMk_right y.1.1))
    fun t => (hσd y.1.1 y.1.1 (by simp) (by simp) t).1
  have hQ : ∀ {r : ℝ} {β' : Form M} {A : ℝ → Form M},
      IsPathSolution e F (contractionGradient H K T c r) (d.rep a) β' A →
        IsPathSolution e F (fun t => (sumFamily P (movedFamily e P')).gradient (σ (r, t)))
          (d.rep a) β' A := fun h => (isPathSolution_congr_gradient (hGσ _) _ _ _).1 h
  have hZ := hQ hsol
  obtain ⟨c₁, c₀, hc₁, hc₀, hadj, hker⟩ := hrows y τ k hk _ σ hσ hGσ η hηd hD hZ b h hhm hh
    ⟨L, hhs⟩ horth hpos
  obtain ⟨C, hC, hCb⟩ := exists_abs_frame_entries_le hF hFe
  have hrest : ∀ {l : Filter ℝ}, Tendsto (fun t => |t|) l atTop → ∀ᶠ t in l, F t = e :=
    fun hl => (hl.eventually (eventually_ge_atTop (T + 1))).mono fun t ht => hFe t ht
  obtain ⟨κ, hκ, r₁, hr₁, hκd⟩ := exists_mul_norm_le_frameGauge_path hF hC
    (fun t x i j => (hCb t x i j).2.1) (hrest tendsto_abs_atBot_atTop)
    (hrest tendsto_abs_atTop_atTop) ⟨hsol.1, hsol.2.1, hsol.2.2.2⟩ hα hβ hir
    (isIrreducible_rep d a) (isIrreducible_gaugeTransform (isIrreducible_rep d z) hg₀)
  have hκd' : ∀ t (ψ : functionFields e), κ * ‖ψ‖ ≤ ‖frameGauge (F t) (hZ.1 t) ψ‖ := fun t ψ =>
    hκd t _ (hZ.1 t) (fun i x => by simpa using hr₁.le) ψ
  -- sequences with equal readings
  by_contra! hno
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨B, hB⟩ := (𝓝 y).exists_antitone_basis
  simp only [InjOn, not_forall] at hno
  choose u hu u' hu' heq hne using fun n => hno _ (hB.mem n)
  obtain ⟨φ, hφ, -, -⟩ := hnear y u (hB.tendsto hu)
  obtain ⟨φ', hφ', ⟨δ', hδ', C', hC'⟩, huni'⟩ :=
    hnear y (u' ∘ φ) ((hB.tendsto hu').comp hφ.tendsto_atTop)
  obtain ⟨ψ, hψ, ⟨δ, hδ, C₂, hC₂⟩, huni⟩ :=
    hnear y (u ∘ (φ ∘ φ')) ((hB.tendsto hu).comp (hφ.comp hφ').tendsto_atTop)
  set m : ℕ → ℕ := fun n => φ (φ' (ψ n))
  have hm : StrictMono m := (hφ.comp hφ').comp hψ
  have hlim : ∀ {v : ℕ → parametrisedModuli H K T c (fun _ => F) d a z},
      Tendsto v atTop (𝓝 y) → Tendsto (fun n => (v (m n)).1.1) atTop (𝓝 y.1.1) := fun hv =>
    (((continuous_fst.comp continuous_subtype_val).tendsto y).comp hv).comp hm.tendsto_atTop
  choose γ hγ hA using fun n => exists_isPathSolution_pathForm (u (m n))
  choose γ' hγ' hA' using fun n => exists_isPathSolution_pathForm (u' (m n))
  set δ₀ := min δ δ'
  set C₀ := max |C₂ 0 []| |C' 0 []|
  have hexp : ∀ {D δ₁ : ℝ}, |D| ≤ C₀ → δ₀ ≤ δ₁ → ∀ t : ℝ,
      D * Real.exp (-δ₁ * |t|) ≤ C₀ * Real.exp (-δ₀ * |t|) := fun {D δ₁} hD hδ₁ t =>
    mul_le_mul ((le_abs_self D).trans hD) (Real.exp_le_exp.2 (by nlinarith [abs_nonneg t]))
      (Real.exp_pos _).le (le_max_of_le_left (abs_nonneg _))
  have hvel : ∀ n t i p, ‖formVelocity (pathForm (u (m n)).1.2) t i p‖ ≤
      C₀ * Real.exp (-δ₀ * |t|) := fun n t i p =>
    (show ‖formVelocity (pathForm (u (m n)).1.2) t i p‖ ≤ C₂ 0 [] * Real.exp (-δ * |t|) from
      hC₂ n 0 [] t i p).trans (hexp (le_max_left _ _) (min_le_left _ _) t)
  obtain ⟨n, hn⟩ := (eventually_eq_of_segment_readings hF hFe hσ.continuous hηc hN hK₅ hR hηw
    hηN hσd hD hZ hκ hκd' hhc hh hhs horth hc₁ hc₀ hadj hker (r := fun n => (u (m n)).1.1)
    (r' := fun n => (u' (m n)).1.1) (hlim (hB.tendsto hu)) (hlim (hB.tendsto hu'))
    (fun n => hQ (hA n)) (fun n => hQ (hA' n)) (lt_min hδ hδ')
    (fun t i p => ⟨le_of_tendsto (((huni 1 [] i).tendsto_at (t, p)).norm)
        (Eventually.of_forall fun n => hvel n t i p), fun n => ⟨hvel n t i p,
          (show ‖formVelocity (pathForm (u' (m n)).1.2) t i p‖ ≤
              C' 0 [] * Real.exp (-δ' * |t|) from hC' (ψ n) 0 [] t i p).trans
            (hexp (le_max_right _ _) (min_le_right _ _) t)⟩⟩)
    (fun i => huni 0 [] i)
    (fun i => Metric.tendstoUniformly_iff.2 fun ε hε =>
      hψ.tendsto_atTop.eventually (Metric.tendstoUniformly_iff.1 (huni' 0 [] i) ε hε))
    fun n => heq (m n)).exists
  refine hne (m n)
    (Subtype.ext (Prod.ext hn.1 (ContinuousMap.ext fun ⟨t, p⟩ => funext fun i => ?_)))
  exact congrFun (congrFun (congrFun hn.2 t) i) p

end Moduli

end FarTopology.InstantonClosed

end
