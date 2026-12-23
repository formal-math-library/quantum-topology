/-
Near a spliced pair there is one rigid solution of the composite data.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeSliceData
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedUniqueness
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedVelocity

/-!
# Uniqueness near spliced pairs

Along the composite frames of every length the density has the same bounds and the gauge action is
bounded below near the spliced paths of a pair.  Rigid solutions near these paths move at a rate of
bounded integral where their velocities decay away from the two interpolations.  So, where the
adjoint equation along them has solutions of bounded integral, two rigid solutions near the
spliced path of a pair are equal, with one radius for all large lengths.

* `FarTopology.InstantonClosed.exists_mul_norm_le_frameGauge_composite`: the gauge action.
* `FarTopology.InstantonClosed.exists_rate_composite`: the rate.
* `FarTopology.InstantonClosed.exists_radius_unique_composite`: the uniqueness.
-/

open Set Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')
  (K : Homotopy P' π' P π)

omit [MeasurableSpace M] [BorelSpace M] in
/-- The densities of the moving volume of a smooth path of frames which rests outside `[0, 1]`
have positive bounds. -/
theorem exists_inv_det_transition_mem_Icc {F : ℝ → OrientedFrame o}
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {f f' : OrientedFrame o}
    (hl : ∀ t ≤ 0, F t = f) (hr : ∀ t, 1 ≤ t → F t = f') :
    ∃ a C, 0 < a ∧ 0 ≤ C ∧ ∀ t x, ((e.transition (F t) x).det)⁻¹ ∈ Icc a C := by
  have hd := contMDiff_det_transition (e := e) hF
  have hpos := fun t x => det_transition_pos e (F t) x
  have hb : ∀ {g : OrientedFrame o → M → ℝ}, Continuous (fun p : ℝ × M => g (F p.1) p.2) →
      ∃ C, ∀ t x, |g (F t) x| ≤ C := fun {g} hc =>
    exists_bound_of_eventually_const hc
      (fun t ht s hs => by rw [hl t ht.le, hl s hs.le])
      (fun t ht s hs => by rw [hr t ht.le, hr s hs.le])
  obtain ⟨D, hD⟩ := hb (g := fun g x => (e.transition g x).det) hd.continuous
  obtain ⟨C, hC⟩ := hb (g := fun g x => ((e.transition g x).det)⁻¹)
    (hd.continuous.inv₀ fun p => (hpos p.1 p.2).ne')
  refine ⟨(|D| + 1)⁻¹, |C|, by positivity, abs_nonneg _, fun t x => ⟨?_, ?_⟩⟩
  · exact inv_anti₀ (hpos t x)
      (by linarith [(le_abs_self _).trans ((hD t x).trans (le_abs_self D))])
  · exact (le_abs_self _).trans ((hC t x).trans (le_abs_self C))

/-- **The densities of the composite frames of every length** have common positive bounds. -/
theorem exists_inv_det_transition_compositeFrame_mem_Icc :
    ∃ a C, 0 < a ∧ 0 ≤ C ∧ ∀ (T : ℝ) (F : ℝ → OrientedFrame o),
      (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
        ∀ t x, ((e.transition (F t) x).det)⁻¹ ∈ Icc a C := by
  obtain ⟨a₁, C₁, ha₁, hC₁, h₁⟩ :=
    exists_inv_det_transition_mem_Icc H.smooth_frame H.frame_left H.frame_right
  obtain ⟨a₂, C₂, ha₂, -, h₂⟩ :=
    exists_inv_det_transition_mem_Icc (isSmoothFamily_reversedFrame K) K.frame_left K.frame_right
  refine ⟨min a₁ a₂, max C₁ C₂, lt_min ha₁ ha₂, le_max_of_le_left hC₁,
    fun T F hl hr t x => ?_⟩
  rcases le_total t 0 with ht | ht
  · rw [hl t ht]
    exact ⟨(min_le_left _ _).trans (h₁ _ x).1, (h₁ _ x).2.trans (le_max_left _ _)⟩
  · rw [hr t ht]
    exact ⟨(min_le_right _ _).trans (h₂ _ x).1, (h₂ _ x).2.trans (le_max_right _ _)⟩

omit [MeasurableSpace M] [BorelSpace M] in
/-- A path of frames which rests outside `[0, 1]` has bounded transitions to the first frame. -/
theorem exists_abs_transition_symm_le {F : ℝ → OrientedFrame o}
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {f f' : OrientedFrame o}
    (hl : ∀ t ≤ 0, F t = f) (hr : ∀ t, 1 ≤ t → F t = f') :
    ∃ C, 0 ≤ C ∧ ∀ t x a k, |(F t).transition e x a k| ≤ C := by
  choose C hC using fun a k => exists_bound_of_eventually_const
    (f := fun t x => (F t).transition e x a k) (contMDiff_transition_path_inv hF a k).continuous
    (fun t ht s hs => by rw [hl t ht.le, hl s hs.le])
    (fun t ht s hs => by rw [hr t ht.le, hr s hs.le])
  refine ⟨∑ a, ∑ k, |C a k|, by positivity, fun t x a k => (hC a k t x).trans ?_⟩
  exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun j => |C a j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, |C i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)))

variable [T2Space M] (d : OrientationData P π) (d' : OrientationData P' π')
  {a z : IrreducibleCriticalClass P π} {b : IrreducibleCriticalClass P' π'}
  {L L' : ℝ → Form M} {h k : M → ℍ[ℝ]}

/-- **Near the spliced paths of a pair** the gauge action in the composite frames is bounded
below, uniformly in the length. -/
theorem exists_mul_norm_le_frameGauge_composite [ConnectedSpace M]
    (hL : (L, h) ∈ H.indexZeroSolutions d d' a b) (hL' : (L', k) ∈ K.indexZeroSolutions d' d b z) :
    ∃ κ > 0, ∃ r > 0, ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o,
      (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
      ∀ t (B : Form M) (hB : IsConnection B),
        (∀ i x, ‖B i x - compositePath K d' b h L L' T t i x‖ ≤ r) →
          ∀ ψ : functionFields e, κ * ‖ψ‖ ≤ ‖frameGauge (F t) hB ψ‖ := by
  have ha := isConnection_rep d a
  have hb := isConnection_rep d' b
  have hz := isConnection_rep d z
  have hη := isConnection_gaugeTransform e' hL.1 hb
  have hkh := mul_mem_gaugeGroup hL'.1 hL.1
  have hγ := isConnection_gaugeTransform e hkh hz
  have hai := isIrreducible_rep d a
  have hηi := isIrreducible_gaugeTransform (isIrreducible_rep d' b) hL.1
  have hγi := isIrreducible_gaugeTransform (isIrreducible_rep d z) hkh
  have hK := homotopy_isFlowLine_gaugeTransform K hL.1 hb
    (isConnection_gaugeTransform e hL'.1 hz) hL'.2.1
  rw [← gaugeTransform_mul e hL'.1 hL.1] at hK
  set Z : ℝ → Form M := fun t => gaugeTransform (K.frame t) h (L' t)
  have hZ : IsEndPath e (gaugeTransform e' h (d'.rep b))
      (gaugeTransform e (fun x => k x * h x) (d.rep z)) Z :=
    ⟨hK.1, hK.2.1, isExpSmall_frame e hK.2.1 hη hK.2.2.2.1,
      isExpSmall_frame e hK.2.1 hγ hK.2.2.2.2⟩
  obtain ⟨C₁, hC₁, hCb₁⟩ :=
    exists_abs_transition_symm_le H.smooth_frame H.frame_left H.frame_right
  obtain ⟨C₂, hC₂, hCb₂⟩ :=
    exists_abs_transition_symm_le (isSmoothFamily_reversedFrame K) K.frame_left K.frame_right
  obtain ⟨κ₁, hκ₁, r₁, hr₁, h₁⟩ := exists_mul_norm_le_frameGauge_path (F := H.frame)
    H.smooth_frame hC₁ hCb₁ ((eventually_le_atBot 0).mono H.frame_left)
    ((eventually_ge_atTop 1).mono H.frame_right)
    ⟨hL.2.1.1, hL.2.1.2.1, hL.2.1.2.2.2.1, hL.2.1.2.2.2.2⟩ ha hη
    (isIrreducible_solution_of_start H hL.2.1 ha hη hai) hai hηi
  obtain ⟨κ₂, hκ₂, r₂, hr₂, h₂⟩ := exists_mul_norm_le_frameGauge_path (e := e) (F := K.frame)
    (isSmoothFamily_reversedFrame K) hC₂ hCb₂ ((eventually_le_atBot 0).mono K.frame_left)
    ((eventually_ge_atTop 1).mono K.frame_right) hZ hη hγ
    (isIrreducible_solution_of_start K hK hη hγ hηi) hηi hγi
  obtain ⟨κ₃, hκ₃, r₃, hr₃, h₃⟩ := exists_mul_norm_le_frameGauge e e' hη hηi
  obtain ⟨T₀, hT₀⟩ := exists_norm_preglue_neck_sub_le (gaugeTransform e' h (d'.rep b))
    (fun _ hε => eventually_norm_sub_le_of_isExpSmall (e := e) (Ici_mem_atTop 0)
      tendsto_abs_atTop_atTop hL.2.1.2.2.2.2 hε)
    (fun _ hε => eventually_norm_sub_le_of_isExpSmall (e := e) (Iic_mem_atBot 0)
      tendsto_abs_atBot_atTop hZ.2.2.1 hε) (half_pos hr₃)
  refine ⟨min κ₁ (min κ₂ κ₃), by positivity, min r₁ (min r₂ (r₃ / 2)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop 2] with T hT hT2 F hl hr t B hB hd ψ
  rcases le_or_gt t (-1) with hs | hs
  · simp only [hl t (by linarith)]
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans
      (h₁ (t + T) B hB (fun i x => ?_) ψ)
    have h := (hd i x).trans (min_le_left _ _)
    rwa [compositePath, preglue_of_le _ _ _ _ hs] at h
  rcases le_or_gt 1 t with hs' | hs'
  · simp only [hr t (by linarith)]
    refine (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
      (norm_nonneg _)).trans (h₂ (t - T) B hB (fun i x => ?_) ψ)
    have h := (hd i x).trans ((min_le_right _ _).trans (min_le_left _ _))
    rwa [compositePath, preglue_of_ge _ _ _ _ hs'] at h
  have hF : F t = e' := by
    rcases le_total t 0 with ht | ht
    · rw [hl t ht, H.frame_right _ (by linarith)]
    · rw [hr t ht, K.frame_left _ (by linarith)]
  simp only [hF]
  refine (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
    (norm_nonneg _)).trans (h₃ B hB (fun i x => ?_) ψ)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (compositePath K d' b h L L' T t i x) _).trans ?_
  have h' : ‖compositePath K d' b h L L' T t i x - gaugeTransform e' h (d'.rep b) i x‖ ≤ r₃ / 2 :=
    hT₀ T hT t (abs_le.2 ⟨hs.le, hs'.le⟩) i x
  linarith [(hd i x).trans ((min_le_right _ _).trans (min_le_right _ _))]

omit [T2Space M] [CompactSpace M] in
/-- Between the two interpolations the composite frames rest at the middle one. -/
theorem compositeFrame_eq_middle {T : ℝ} {F : ℝ → OrientedFrame o}
    (hl : ∀ t ≤ 0, F t = H.frame (t + T)) (hr : ∀ t, 0 ≤ t → F t = K.frame (t - T)) {t : ℝ}
    (ht : |t| ≤ T - 1) : F t = e' := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  rcases le_total t 0 with h | h
  · rw [hl t h, H.frame_right _ (by linarith)]
  · rw [hr t h, K.frame_left _ (by linarith)]

omit [T2Space M] [CompactSpace M] in
/-- The velocity of the composite frames is that of the two interpolations, translated. -/
theorem pathVelocity_compositeFrame {T : ℝ} (hT : 2 ≤ T) {F : ℝ → OrientedFrame o}
    (hl : ∀ t ≤ 0, F t = H.frame (t + T)) (hr : ∀ t, 0 ≤ t → F t = K.frame (t - T)) (t : ℝ) :
    (t ≤ 0 → pathVelocity e F t = H.frameVelocity (t + T)) ∧
      (0 ≤ t → pathVelocity e F t = K.frameVelocity (t - T)) := by
  constructor <;> intro ht
  · refine pathVelocity_translate H ((eventually_lt_nhds (show t < 1 / 2 by linarith)).mono
      fun s hs => ?_)
    rcases le_total s 0 with h | h
    · exact hl s h
    · rw [compositeFrame_eq_middle H K hl hr (abs_le.2 ⟨by linarith, by linarith⟩),
        H.frame_right _ (by linarith)]
  · refine pathVelocity_translate_reversed K
      ((eventually_gt_nhds (show -1 / 2 < t by linarith)).mono fun s hs => ?_)
    rcases le_total s 0 with h | h
    · rw [compositeFrame_eq_middle H K hl hr (abs_le.2 ⟨by linarith, by linarith⟩),
        K.frame_left _ (by linarith)]
    · exact hr s h

omit [T2Space M] [CompactSpace M] in
/-- The composite frames move only in the window. -/
theorem pathVelocity_compositeFrame_eq_zero {T : ℝ} (hT : 2 ≤ T) {F : ℝ → OrientedFrame o}
    (hl : ∀ t ≤ 0, F t = H.frame (t + T)) (hr : ∀ t, 0 ≤ t → F t = K.frame (t - T)) {t : ℝ}
    (ht : t ∉ Icc (-T) (T + 1)) : pathVelocity e F t = 0 := by
  rcases le_total t 0 with h | h
  · rw [(pathVelocity_compositeFrame H K hT hl hr t).1 h]
    exact frameVelocity_eq_zero_of_notMem H fun hm =>
      ht ⟨by linarith [hm.1], by linarith⟩
  · rw [(pathVelocity_compositeFrame H K hT hl hr t).2 h]
    exact frameVelocity_eq_zero_of_notMem K fun hm =>
      ht ⟨by linarith, by linarith [hm.2]⟩

omit [T2Space M] in
/-- **The rate along solutions of the composite data.**  Solutions of bounded size whose velocity
decays away from the two interpolations move, with the frames, at a rate whose primitive takes
values in one interval for every length. -/
theorem exists_rate_composite {δ C R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) :
    ∃ K₀ : ℝ, ∀ T, 2 ≤ T → ∀ F : ℝ → OrientedFrame o, (∀ t ≤ 0, F t = H.frame (t + T)) →
      (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
      ∃ ν n : ℝ → ℝ, Continuous ν ∧ (∀ t, 0 ≤ ν t) ∧ (∀ t, HasDerivAt n (ν t) t) ∧
        (∀ t, n t ∈ Icc 0 K₀) ∧ (∀ t x i j, |pathVelocity e F t x i j| ≤ ν t) ∧
        ∀ (α β : Form M) (u : ℝ → Form M),
          IsPathSolution e F (concatGradient H K T) α β u →
          (∀ t i x, ‖u t i x‖ ≤ R) →
          (∀ t i x, ‖formVelocity u t i x‖ ≤
            C * (Real.exp (-δ * |t + T|) + Real.exp (-δ * |t - T|))) →
          ∀ t i x, ‖moverForm e F (concatGradient H K T) t (u t) i x‖ ≤ ν t := by
  obtain ⟨V₁, hV₁, hb₁⟩ := exists_abs_frameVelocity_le H δ
  obtain ⟨V₂, hV₂, hb₂⟩ := exists_abs_frameVelocity_le K δ
  set D := |C| + (V₁ + V₂) * (3 * R + 1)
  obtain ⟨K₀, hν⟩ := exists_primitive_bound_two_centres hδ (show 0 ≤ D by positivity)
  refine ⟨K₀, fun T hT F hl hr => ?_⟩
  obtain ⟨ν, n, h1, h2, h3, h4, h5⟩ := hν (-2 * T)
  have hle : ∀ t, D * (Real.exp (-δ * |t + T|) + Real.exp (-δ * |t - T|)) ≤ ν (t + T) := fun t =>
    le_of_eq_of_le (by ring_nf) (h5 (t + T))
  have hV : ∀ t x i j, |pathVelocity e F t x i j| ≤
      (V₁ + V₂) * (Real.exp (-δ * |t + T|) + Real.exp (-δ * |t - T|)) := fun t x i j => by
    rcases le_total t 0 with ht | ht
    · rw [(pathVelocity_compositeFrame H K hT hl hr t).1 ht]
      exact (hb₁ _ x i j).trans (mul_le_mul (le_add_of_nonneg_right hV₂)
        (le_add_of_nonneg_right (Real.exp_pos _).le) (Real.exp_pos _).le (by positivity))
    · rw [(pathVelocity_compositeFrame H K hT hl hr t).2 ht]
      exact (hb₂ _ x i j).trans (mul_le_mul (le_add_of_nonneg_left hV₁)
        (le_add_of_nonneg_left (Real.exp_pos _).le) (Real.exp_pos _).le (by positivity))
  refine ⟨fun t => ν (t + T), fun t => n (t + T), h1.comp (continuous_add_const T),
    fun t => h2 _, fun t => (h3 (t + T)).comp_add_const t T, fun t => h4 _,
    fun t x i j => (hV t x i j).trans (le_trans ?_ (hle t)), fun α β u hu hs hv t i x => ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simp only [D]
    nlinarith [abs_nonneg C, mul_nonneg (add_nonneg hV₁ hV₂) hR]
  set E := Real.exp (-δ * |t + T|) + Real.exp (-δ * |t - T|) with hE
  have hE0 : 0 ≤ E := by positivity
  have heq := congrFun (congrFun (formVelocity_eq hu t) i) x
  rw [Pi.add_apply, Pi.add_apply, ← sub_eq_iff_eq_add'] at heq
  rw [← heq]
  refine (norm_sub_le _ _).trans ((add_le_add (hv t i x) (norm_matForm_apply_le
    (mul_nonneg (add_nonneg hV₁ hV₂) hE0) (fun x a k => hV t x a k) (fun a x => hs t a x) i x)
      ).trans (le_trans ?_ (hle t)))
  simp only [D]
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) hE0,
    mul_nonneg (add_nonneg hV₁ hV₂) hE0]

variable [ConnectedSpace M]

/-- **Uniqueness near a spliced pair.**  Two rigid solutions of the composite data near the
spliced path of a pair are equal for large lengths, from the decay of the velocities away from the
interpolations and solutions of bounded integral of the adjoint equation along rigid solutions
near the path. -/
theorem exists_radius_unique_composite
    (hL : (L, h) ∈ H.indexZeroSolutions d d' a b) (hL' : (L', k) ∈ K.indexZeroSolutions d' d b z)
    (hdec : ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ, ∀ᶠ T in atTop,
      ∀ F : ℝ → OrientedFrame o, (∀ t ≤ 0, F t = H.frame (t + T)) →
        (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
        ∀ u ∈ rigidSolutions F (concatGradient H K T) d a z, ∀ j w t i x,
          ‖e.iteratedDeriv w (formVelocity^[j + 1] u t i) x‖ ≤
            C j w * (Real.exp (-δ * |t + T|) + Real.exp (-δ * |t - T|)))
    (hadj : ∃ c, 0 ≤ c ∧ ∃ r > 0, ∀ᶠ T in atTop,
      ∀ F : ℝ → OrientedFrame o, (∀ t ≤ 0, F t = H.frame (t + T)) →
        (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
        ∀ u ∈ rigidSolutions F (concatGradient H K T) d a z,
          (∀ t i x, ‖u t i x - compositePath K d' b h L L' T t i x‖ ≤ r) →
          ∀ (hu : ∀ t, IsConnection (u t)) (K₂ : ℝ)
            (hDu : IsSliceData e F (concatGradient H K T) K₂), HasTestAdjoint hDu hu 0 c) :
    ∃ ε > 0, ∀ᶠ T in atTop,
      ∀ F : ℝ → OrientedFrame o, (∀ t ≤ 0, F t = H.frame (t + T)) →
        (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
        ∀ u ∈ rigidSolutions F (concatGradient H K T) d a z,
        ∀ u' ∈ rigidSolutions F (concatGradient H K T) d a z,
          (∀ t i x, ‖u t i x - compositePath K d' b h L L' T t i x‖ ≤ ε) →
          (∀ t i x, ‖u' t i x - compositePath K d' b h L L' T t i x‖ ≤ ε) → u = u' := by
  obtain ⟨K₂, hK₂, hD⟩ := exists_isSliceData_composite H K
  obtain ⟨δ, hδ, C, hC⟩ := hdec
  obtain ⟨c, hc, r₀, hr₀, hA⟩ := hadj
  obtain ⟨κ, hκ, r₁, hr₁, hg⟩ := exists_mul_norm_le_frameGauge_composite H K d d' hL hL'
  obtain ⟨B, hB⟩ := exists_isEndPath_compositePath H K d d' hL hL'
  obtain ⟨w₀, w₁, hw₀, hw₁, hw⟩ := exists_inv_det_transition_compositeFrame_mem_Icc H K
  obtain ⟨K₀, hrate⟩ :=
    exists_rate_composite H K (C := C 0 []) (R := |B| + 1) hδ (by positivity)
  obtain ⟨r, hr, huniq⟩ := exists_uniform_radius_eq_of_phases_path (e := e) (K₂ := K₂) (K := K₀)
    hK₂ hw₀ hκ hc hw₁
  refine ⟨min (r / 2) (min r₀ (min r₁ 1)), by positivity, ?_⟩
  filter_upwards [hC, hA, hg, eventually_ge_atTop 2] with T hCT hAT hgT hT F hl hfr u hu u' hu' hn
    hn'
  obtain ⟨ν, n, hν, hν0, hnd, hnK, hV, hmov⟩ := hrate T hT F hl hfr
  have hDT := hD T (by linarith) F hl hfr
  have hvel : ∀ v ∈ rigidSolutions F (concatGradient H K T) d a z, ∀ t i x,
      ‖formVelocity v t i x‖ ≤
        C 0 [] * (Real.exp (-δ * |t + T|) + Real.exp (-δ * |t - T|)) := fun v hv t i x => by
    simpa [OrientedFrame.iteratedDeriv] using hCT F hl hfr v hv 0 [] t i x
  have hsz : ∀ v : ℝ → Form M, (∀ t i x, ‖v t i x - compositePath K d' b h L L' T t i x‖ ≤
      min (r / 2) (min r₀ (min r₁ 1))) → ∀ t i x, ‖v t i x‖ ≤ |B| + 1 := fun v hv t i x => by
    have h1 := (hv t i x).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
    linarith [norm_le_norm_add_norm_sub' (v t i x) (compositePath K d' b h L L' T t i x),
      ((hB T).2 t i x).trans (le_abs_self B)]
  obtain ⟨g, -, hsol, -⟩ := id hu
  obtain ⟨g', -, hsol', -⟩ := id hu'
  have hadj := hAT F hl hfr u hu (fun t i x => (hn t i x).trans
    ((min_le_right _ _).trans (min_le_left _ _))) hsol.1 K₂ hDT
  refine (huniq hDT (show -T ≤ T + 1 by linarith)
    (fun t ht => pathVelocity_compositeFrame_eq_zero H K hT hl hfr ht)
    (fun t x => hw T F hl hfr t x) hsol hsol' (fun t ψ => hgT F hl hfr t _ _ (fun i x =>
      (hn t i x).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) ψ)
    (ι := Fin 0) Fin.elim0 (fun i => i.elim0) (fun i => i.elim0) (fun ρ f l r' hlr hρ hρs => ?_)
    ν n hν hν0 hnd hnK hV
    (fun t i x => ⟨hmov _ _ u hsol (hsz u hn) (hvel u hu) t i x,
      hmov _ _ u' hsol' (hsz u' hn') (hvel u' hu') t i x⟩)
    (fun t i x => ?_) fun i => i.elim0).symm
  · obtain ⟨v, hv, m, h1, h2, h3, h4, h5⟩ := hadj ρ f l r' hlr hρ hρs
    exact ⟨v, hv, 0, h1, h2, h3, fun t x => by simpa using h4 t x, h5⟩
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (compositePath K d' b h L L' T t i x) _).trans ?_
    rw [norm_sub_rev _ (u t i x)]
    linarith [(hn t i x).trans (min_le_left _ _), (hn' t i x).trans (min_le_left _ _)]

end FarTopology.InstantonClosed

end
