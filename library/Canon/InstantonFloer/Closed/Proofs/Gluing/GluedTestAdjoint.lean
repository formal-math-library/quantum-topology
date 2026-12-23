/-
Adjoint solutions near long spliced paths with the field of a window as test path.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedAdjointBound
import Canon.InstantonFloer.Closed.Proofs.Gluing.NearGluedAdjoint
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedOrders
import Canon.InstantonFloer.Closed.Proofs.Generic.Nondegenerate
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PhaseVelocity

/-!
# The adjoint solutions near spliced paths

Let the equation along a solution of interpolating data be bordered by the pairing with the
velocity of the solution on a window where the frames rest.  The pairing of a path with that
velocity is its integral against the test path over the root of the density, so the line of
solutions pairs to one with the test path and the adjoint equation has the solutions which
uniqueness asks for.  Near a long spliced path the bordered bound holds with one constant once the
velocity is near that of the trajectory on the window.

## Main results

* `FarTopology.InstantonClosed.exists_hasTestAdjoint_of_windowBorder`: from the bordered bound.
* `FarTopology.InstantonClosed.exists_hasTestAdjoint_after`,
  `FarTopology.InstantonClosed.exists_hasTestAdjoint_before`: near spliced paths.
-/

open Set Module MeasureTheory Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π') {K₂ : ℝ} (hD : IsSliceData e H.frame H.baseGradient K₂)

/-- **The velocity of a solution as fields of the first frame.**  It is a bounded smooth path, and
where the frames rest it is the velocity moved to the first frame. -/
theorem exists_velocityFields {α β : Form M} {Z : ℝ → Form M} (hZ : H.IsFlowLine α β Z)
    (hα : IsConnection α) (hβ : IsConnection β) :
    ∃ q : ℝ → PairFields e, IsBddFieldPath (trivialScale e) q ∧ ∀ (f : OrientedFrame o) t,
      (∀ᶠ s in 𝓝 t, H.frame s = f) → ∀ hb : IsConnection (formVelocity Z t),
        q t = frameFields e f (formField f (formVelocity Z t) hb) := by
  have hu : IsBddFieldPath (trivialScale e)
      fun t => frameFields e (H.frame t) (formField (H.frame t) (Z t) (hZ.1 t)) :=
    isBddFieldPath_endPath H.smooth_frame H.frame_left H.frame_right
      (show IsEndPath e α β Z from ⟨hZ.1, hZ.2.1, hZ.2.2.2.1, hZ.2.2.2.2⟩) hα hβ
  obtain ⟨q, hq, -, hqt⟩ := hu.exists_deriv (trivialScale e) (exists_jetNorm_le_extendedHessian _)
  refine ⟨q, hq, fun f t hf hb => toPair_injective ?_⟩
  have hs : ∀ᶠ s in 𝓝 t,
      toPair (frameFields e (H.frame s) (formField (H.frame s) (Z s) (hZ.1 s))) =
        ((0 : M → ℍ[ℝ]), fun a x => rootDensity e f x • Z s a x) := hf.mono fun s hs => by
    rw [frameFields_formField, toPair_formField, hs]
  rw [← hqt t, frameFields_formField, toPair_formField]
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · exact ((hasDerivAt_const t (0 : ℍ[ℝ])).congr_of_eventuallyEq
      (hs.mono fun s h => congrFun (congrArg Prod.fst h) x)).deriv
  · exact (((hasDerivAt_formVelocity hZ.2.1 t a x).const_smul (rootDensity e f x)
      ).congr_of_eventuallyEq
        (hs.mono fun s h => congrFun (congrFun (congrArg Prod.snd h) a) x)).deriv

include hD in
/-- **The adjoint solutions from the bordered bound.**  The equation along a solution is bordered
by its velocity on a window about `τ`, where the frames rest. -/
theorem exists_hasTestAdjoint_of_windowBorder (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (f : OrientedFrame o) {c Kv : ℝ} (hc : 0 ≤ c) (hKv : 0 ≤ Kv) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) {R : ℝ} (hχs : ∀ s, R < |s| → χ s = 0) :
    ∃ c' ≥ 0, ∀ {α β : Form M} {Z : ℝ → Form M} (hZ : H.IsFlowLine α β Z) (hα : IsConnection α)
      (hβ : IsConnection β), Function.Injective (hessianEnd P π hα) →
      Function.Injective (hessianEnd P' π' hβ) → ∀ τ : ℝ,
      (∀ t, |t - τ| ≤ R → (∀ᶠ s in 𝓝 t, H.frame s = f) ∧
        formVelocity Z t = moverForm e H.frame H.baseGradient t (Z t) ∧
        ∀ a x, ‖formVelocity Z t a x‖ ≤ Kv) →
      (∀ (K : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))),
        (∀ t (v : PairFields e), K t (v : Completion (PairFields e)) =
          (homotopyTerm H t (hZ.1 t) v : Completion (PairFields e))) →
        ∀ w : ℝ → Completion (PairFields e), Continuous w → (∀ s, |s| ≤ R →
          ∀ hb : IsConnection (formVelocity Z (s + τ)),
            w s = ((frameFields e f (formField f (formVelocity Z (s + τ)) hb) : PairFields e) :
              Completion (PairFields e))) →
        (∀ g v : ℝ →ᵇ Completion (PairFields e),
          IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) K g v →
            ‖v‖ ≤ c * (‖g‖ + |∫ s, χ s * ⟪v (s + τ), w s⟫|)) ∧
        ∀ (g : ℝ →ᵇ Completion (PairFields e)) (y : ℝ), ∃ v : ℝ →ᵇ Completion (PairFields e),
          IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) K g v ∧
            ∫ s, χ s * ⟪v (s + τ), w s⟫ = y) →
      HasTestAdjoint hD hZ.1
        (fun t => χ (t - τ) • scaleForms e (density hD t) (moverField hD t (hZ.1 t))) c' := by
  obtain ⟨Cr, hCr1, hCr⟩ := exists_rootWeight_bound H
  obtain ⟨K₁, hK₁, hsup⟩ := exists_norm_formField_le_sup (e := f)
  have hχc : HasCompactSupport χ := HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R))
    fun s hs => hχs s (not_le.1 fun h => hs (abs_le.1 h))
  have hχi : Integrable χ volume := hχ.continuous.integrable_of_hasCompactSupport hχc
  have hCr0 : 0 ≤ Cr := zero_le_one.trans hCr1
  have hJ : 0 ≤ ∫ s, |χ s| := integral_nonneg fun s => abs_nonneg _
  obtain ⟨c', hc', hadj⟩ := exists_adjointPairs_of_bordered H hD hM hc
    (N := Cr * (K₁ * Kv) * ∫ s, |χ s|) (by positivity)
  refine ⟨c', hc', fun {α β Z} hZ hα hβ hαi hβi τ hwin hbd => ?_⟩
  obtain ⟨q, hq, hqf⟩ := exists_velocityFields H hZ hα hβ
  obtain ⟨K, -, -, -, hK, -⟩ := exists_homotopyPath H α β hZ hα hβ
  have hqc : Continuous fun t => (q t : Completion (PairFields e)) := by
    simpa only [SolvableOperator.embed_zero] using (hq 0 0).continuous
  let w := fun s => ((q (s + τ) : PairFields e) : Completion (PairFields e))
  have hwc : Continuous w := hqc.comp (continuous_add_const τ)
  have hb : ∀ {t}, |t - τ| ≤ R → IsConnection (formVelocity Z t) := fun {t} ht =>
    (hwin t ht).2.1 ▸ isConnection_moverForm hD t (hZ.1 t)
  obtain ⟨hlow, hex⟩ := hbd K hK.apply_coe w hwc fun s hs hb' => by
    show ((q (s + τ) : PairFields e) : Completion (PairFields e)) = _
    rw [hqf f (s + τ) (hwin (s + τ) (by rwa [add_sub_cancel_right])).1 hb']
  obtain ⟨Q, hQ, -⟩ := exists_windowPairing hχ.continuous hχs hwc
  -- on the window the test path is the root of the density times the velocity
  have hmul : ∀ t, ((χ (t - τ) • scaleForms e (density hD t) (moverField hD t (hZ.1 t)) :
      formFields e) : PairFields e) = scaleFields e (rootWeight H t) (χ (t - τ) • q t) := fun t => by
    rcases lt_or_ge R |t - τ| with h | h
    · simp [hχs _ h]
    obtain ⟨hf, hv, -⟩ := hwin t h
    rw [Submodule.coe_smul, map_smul, coe_scaleForms, hqf f t hf (hb h)]
    refine congrArg _ (toPair_injective ?_)
    rw [frameFields_formField, toPair_scaleFields, toPair_scaleFields, toPair_formField]
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
    · simp [moverField]
    · simp only [moverField, toPair_toFormFields]
      show density hD t x • moverForm e H.frame H.baseGradient t (Z t) a x =
        rootDensity e (H.frame t) x • rootDensity e f x • formVelocity Z t a x
      rw [smul_smul, density_eq_rootDensity_mul H hD, hv, hf.self_of_nhds]
  have hcut : ∀ j, IsBddSmooth j fun t => χ (t - τ) :=
    isBddSmooth_of_hasCompactSupport (hχ.comp (contDiff_id.sub contDiff_const))
      (hχc.comp_homeomorph (Homeomorph.subRight τ))
  have hh : IsBddFieldPath (trivialScale e) fun t =>
      ((χ (t - τ) • scaleForms e (density hD t) (moverField hD t (hZ.1 t)) :
        formFields e) : PairFields e) :=
    (congrArg (IsBddFieldPath (trivialScale e)) (funext hmul)).mpr
      (isBddFieldPath_rootWeight H fun n j => by
        simp only [map_smul]
        exact (hcut j).bilinear (hq n j) (ContinuousLinearMap.lsmul ℝ ℝ))
  refine hadj hZ hα hβ hαi hβi hK.apply_coe (Q.comp (shiftPath τ))
    (fun g v hv => (hlow g v hv).trans_eq (by
      simp only [ContinuousLinearMap.comp_apply, hQ, shiftPath_apply, w]))
    (fun g y => (hex g y).imp fun v hv => ⟨hv.1, by
      simp only [ContinuousLinearMap.comp_apply, hQ, shiftPath_apply, w]; exact hv.2⟩)
    _ hh (|τ| + |R| + 1) (fun t ht => ?_) (fun S hS => ?_) fun k _ hk1 => ?_
  · rw [hχs, zero_smul]
    linarith [abs_sub_abs_le_abs_sub t τ, le_abs_self R]
  · have hpt : ∀ t, ‖χ (t - τ) • scaleForms e (density hD t) (moverField hD t (hZ.1 t))‖ ≤
        Cr * (K₁ * Kv) * |χ (t - τ)| := fun t => by
      rw [Submodule.coe_norm, hmul t]
      refine (norm_scaleFields_le _ hCr0 (fun x => (hCr t x).1) _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, mul_comm (Cr * (K₁ * Kv)), mul_left_comm]
      rcases lt_or_ge R |t - τ| with h | h
      · simp [hχs _ h]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hCr0) (abs_nonneg _)
      rw [hqf f t (hwin t h).1 (hb h), LinearIsometryEquiv.norm_map]
      exact hsup (hb h) Kv hKv (hwin t h).2.2
    have hint : Integrable (fun t => Cr * (K₁ * Kv) * |χ (t - τ)|) volume :=
      ((hχi.abs.comp_sub_right τ).const_mul _)
    refine (intervalIntegral.integral_mono_on (by linarith)
      ((continuous_norm_of_isBddFieldPath hh).intervalIntegrable _ _)
      hint.intervalIntegrable fun t _ => hpt t).trans ?_
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_le_integral hint (ae_of_all _ fun t => by positivity)).trans_eq ?_
    rw [integral_const_mul, integral_sub_right_eq_self (fun t => |χ t|) τ]
  · have hkey : (∫ t, ⟪((scaleFields e (invRootWeight H t)
        (χ (t - τ) • scaleForms e (density hD t) (moverField hD t (hZ.1 t)) : formFields e).1 :
          PairFields e) : Completion (PairFields e)), k t⟫) = 1 := by
      rw [← hk1, ContinuousLinearMap.comp_apply, hQ]
      have e1 : ∀ t, ⟪((scaleFields e (invRootWeight H t)
          (χ (t - τ) • scaleForms e (density hD t) (moverField hD t (hZ.1 t)) : formFields e).1 :
            PairFields e) : Completion (PairFields e)), k t⟫ =
          χ (t - τ) * ⟪k t, (q t : Completion (PairFields e))⟫ := fun t => by
        rw [hmul t, show scaleFields e (invRootWeight H t)
            (scaleFields e (rootWeight H t) (χ (t - τ) • q t)) = χ (t - τ) • q t from
          FrameFields.ext' <| funext fun x => by
            simp only [scaleFields_apply]
            exact inv_smul_smul₀ (rootDensity_pos e (H.frame t) x).ne' _,
          Completion.coe_smul, real_inner_smul_left, real_inner_comm]
      simp only [e1, shiftPath_apply, w]
      rw [← integral_add_right_eq_self _ τ]
      simp only [add_sub_cancel_right]
    rw [hkey, sub_self, abs_zero]
    norm_num

variable {α η γ : Form M} {L A : ℝ → Form M}

omit [T2Space M] [ConnectedSpace M] in
/-- The velocity of a trajectory is bounded on a window. -/
theorem exists_bound_window_vectorField {f : OrientedFrame o} {Q : PerturbationFamily f}
    {θ : Q.Element} {A : ℝ → Form M} (hA : InstantonFloer.Closed.IsFlowLine Q θ η γ A) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ s, |s| ≤ R → ∀ a x, ‖vectorField Q θ (A s) a x‖ ≤ C := by
  choose S hS using fun a => ((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn
      (continuous_vectorField_path Q θ (isSmoothPath_of_isFlowLine hA) hA.1 a).continuousOn
  exact ⟨∑ a, |S a|, Finset.sum_nonneg fun a _ => abs_nonneg _, fun s hs a x =>
    (hS a (s, x) ⟨abs_le.1 hs, mem_univ x⟩).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun i _ => abs_nonneg (S i)) (Finset.mem_univ a)))⟩

omit [T2Space M] [ConnectedSpace M] in
/-- Forms near in the supremum have near fields in the first frame. -/
theorem exists_norm_frameFields_formField_sub_le (f : OrientedFrame o) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {b b' : Form M} (hb : IsConnection b) (hb' : IsConnection b') (ρ : ℝ),
      0 ≤ ρ → (∀ a x, ‖b a x - b' a x‖ ≤ ρ) →
      ‖((frameFields e f (formField f b hb) : PairFields e) : Completion (PairFields e)) -
        ((frameFields e f (formField f b' hb') : PairFields e) : Completion (PairFields e))‖ ≤
        K * ρ := by
  obtain ⟨K, hK, hsup⟩ := exists_norm_formField_le_sup (e := f)
  refine ⟨K, hK, fun {b b'} hb hb' ρ hρ h => ?_⟩
  rw [← Completion.coe_sub, Completion.norm_coe, ← map_sub, LinearIsometryEquiv.norm_map,
    show formField f b hb - formField f b' hb' = formField f (b - b') (hb.sub hb') from
      toPair_injective (by rw [map_sub, toPair_formField, toPair_formField, toPair_formField]; simp)]
  exact hsup _ ρ hρ h

include hD in
/-- **The adjoint solutions near spliced paths, after.**  A solution of interpolating data near a
solution followed by a trajectory of the late data, with its velocity near that of the trajectory
on the window. -/
theorem exists_hasTestAdjoint_after (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hL : H.IsFlowLine α η L) (hA : InstantonFloer.Closed.IsFlowLine P' π' η γ A)
    (hη : IsConnection η) (hγ : IsConnection γ) (hreg : IsRegular P' π' A)
    (hidx : HasIndexOne P' π' A) (hinjη : Function.Injective (hessianEnd P' π' hη))
    (hinjγ : Function.Injective (hessianEnd P' π' hγ))
    {B₀ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB₀ : ∀ t (v : PairFields e), B₀ t (v : Completion (PairFields e)) =
      (homotopyTerm H t (hL.1 t) v : Completion (PairFields e)))
    (h0 : ∀ g : ℝ →ᵇ Completion (PairFields e), ∃! v : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B₀ g v)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {R : ℝ} (hχs : ∀ s, R < |s| → χ s = 0)
    (hJ : ∫ s, χ s * l2Inner e' (vectorField P' π' (A s)) (vectorField P' π' (A s)) ≠ 0) :
    ∃ c ≥ 0, ∃ ε > 0, ∀ᶠ T in atTop, ∀ {α' β' : Form M} {Z : ℝ → Form M}
      (hZ : H.IsFlowLine α' β' Z) (hα' : IsConnection α') (hβ' : IsConnection β'),
      Function.Injective (hessianEnd P π hα') → Function.Injective (hessianEnd P' π' hβ') →
      (∀ t a x, ‖Z t a x - preglue η L A T (t - T) a x‖ ≤ ε) →
      (∀ s, |s| ≤ R → ∀ a x,
        ‖vectorField P' π' (Z (2 * T + s)) a x - vectorField P' π' (A s) a x‖ ≤ ε) →
      HasTestAdjoint hD hZ.1
        (fun t => χ (t - 2 * T) • scaleForms e (density hD t) (moverField hD t (hZ.1 t))) c := by
  obtain ⟨c, ε, T₀, hc, hε, hbd⟩ := exists_bound_windowBorder_after H hL hA hη hγ hreg hidx hinjη
    hinjγ hB₀ h0 hχ.continuous hχs hJ
  obtain ⟨C, hC, hCv⟩ := exists_bound_window_vectorField hA R
  obtain ⟨K₁, hK₁, hsub⟩ := exists_norm_frameFields_formField_sub_le (e := e) e'
  obtain ⟨c', hc', hadj⟩ := exists_hasTestAdjoint_of_windowBorder H hD hM e' hc
    (Kv := C + ε) (by positivity) hχ hχs
  have hε' : 0 < min ε (ε / (K₁ + 1)) := lt_min hε (by positivity)
  refine ⟨c', hc', min ε (ε / (K₁ + 1)), hε', ?_⟩
  filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop |R|, eventually_gt_atTop 1]
    with T hT₀ hTR hT1 α' β' Z hZ hα' hβ' hαi hβi hnear hvel
  have hwin : ∀ t, |t - 2 * T| ≤ R → 1 < t := fun t ht => by
    linarith [(abs_le.1 ht).1, le_abs_self R]
  have hV : ∀ t, 1 < t → formVelocity Z t = vectorField P' π' (Z t) := fun t ht => by
    funext a x
    refine (hZ.2.2.1 t a x).trans ?_
    rw [frameVelocity_eq_zero_of_notMem_Ioo H fun h => by linarith [h.2],
      ← moverForm_homotopy_of_one_le H ht.le (Z t)]
    simp [moverForm, matForm, Homotopy.gradient]
    rfl
  refine hadj hZ hα' hβ' hαi hβi (2 * T) (fun t ht => ?_) fun K hK w hw hwv => ?_
  · refine ⟨(eventually_gt_nhds (hwin t ht)).mono fun s hs => H.frame_right s hs.le,
      (hV t (hwin t ht)).trans (moverForm_homotopy_of_one_le H (hwin t ht).le _).symm,
      fun a x => ?_⟩
    have h := hvel (t - 2 * T) ht a x
    rw [add_sub_cancel] at h
    rw [hV t (hwin t ht)]
    linarith [norm_le_norm_add_norm_sub' (vectorField P' π' (Z t) a x)
      (vectorField P' π' (A (t - 2 * T)) a x), hCv _ ht a x, min_le_left ε (ε / (K₁ + 1))]
  · refine hbd T hT₀ Z hZ.1 (fun t a x => (hnear t a x).trans (min_le_left _ _)) K hK w hw
      fun s hs => ?_
    have ht : 1 < s + 2 * T := hwin _ (by rwa [add_sub_cancel_right])
    have hb := (hV _ ht).symm ▸ isConnection_vectorField P' π' (hZ.1 (s + 2 * T))
    rw [hwv s hs hb]
    refine (hsub hb _ _ hε'.le fun a x => ?_).trans ?_
    · rw [hV _ ht, add_comm s]
      exact hvel s hs a x
    · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hK₁).trans ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith

include hD in
/-- **The adjoint solutions near spliced paths, before.**  A solution of interpolating data near a
trajectory of the early data followed by a solution, with its velocity near that of the trajectory
on the window. -/
theorem exists_hasTestAdjoint_before (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hA : InstantonFloer.Closed.IsFlowLine P π α η A) (hL : H.IsFlowLine η γ L)
    (hα : IsConnection α) (hη : IsConnection η) (hreg : IsRegular P π A)
    (hidx : HasIndexOne P π A) (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjη : Function.Injective (hessianEnd P π hη))
    {B₀ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB₀ : ∀ t (v : PairFields e), B₀ t (v : Completion (PairFields e)) =
      (homotopyTerm H t (hL.1 t) v : Completion (PairFields e)))
    (h0 : ∀ g : ℝ →ᵇ Completion (PairFields e), ∃! v : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B₀ g v)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {R : ℝ} (hχs : ∀ s, R < |s| → χ s = 0)
    (hJ : ∫ s, χ s * l2Inner e (vectorField P π (A s)) (vectorField P π (A s)) ≠ 0) :
    ∃ c ≥ 0, ∃ ε > 0, ∀ᶠ T in atTop, ∀ {α' β' : Form M} {Z : ℝ → Form M}
      (hZ : H.IsFlowLine α' β' Z) (hα' : IsConnection α') (hβ' : IsConnection β'),
      Function.Injective (hessianEnd P π hα') → Function.Injective (hessianEnd P' π' hβ') →
      (∀ t a x, ‖Z t a x - preglue η A L T (t + T) a x‖ ≤ ε) →
      (∀ s, |s| ≤ R → ∀ a x,
        ‖vectorField P π (Z (-2 * T + s)) a x - vectorField P π (A s) a x‖ ≤ ε) →
      HasTestAdjoint hD hZ.1
        (fun t => χ (t - -2 * T) • scaleForms e (density hD t) (moverField hD t (hZ.1 t))) c := by
  obtain ⟨c, ε, T₀, hc, hε, hbd⟩ := exists_bound_windowBorder_before H hA hL hα hη hreg hidx hinjα
    hinjη hB₀ h0 hχ.continuous hχs hJ
  obtain ⟨C, hC, hCv⟩ := exists_bound_window_vectorField hA R
  obtain ⟨K₁, hK₁, hsub⟩ := exists_norm_frameFields_formField_sub_le (e := e) e
  obtain ⟨c', hc', hadj⟩ := exists_hasTestAdjoint_of_windowBorder H hD hM e hc
    (Kv := C + ε) (by positivity) hχ hχs
  have hε' : 0 < min ε (ε / (K₁ + 1)) := lt_min hε (by positivity)
  refine ⟨c', hc', min ε (ε / (K₁ + 1)), hε', ?_⟩
  filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop |R|, eventually_gt_atTop 1]
    with T hT₀ hTR hT1 α' β' Z hZ hα' hβ' hαi hβi hnear hvel
  have hwin : ∀ t, |t - -2 * T| ≤ R → t < 0 := fun t ht => by
    linarith [(abs_le.1 ht).2, le_abs_self R]
  have hV : ∀ t, t < 0 → formVelocity Z t = vectorField P π (Z t) := fun t ht => by
    funext a x
    refine (hZ.2.2.1 t a x).trans ?_
    rw [frameVelocity_eq_zero_of_notMem_Ioo H fun h => by linarith [h.1],
      ← moverForm_homotopy_of_nonpos H ht.le (Z t)]
    simp [moverForm, matForm, Homotopy.gradient]
    rfl
  refine hadj hZ hα' hβ' hαi hβi (-2 * T) (fun t ht => ?_) fun K hK w hw hwv => ?_
  · refine ⟨(eventually_lt_nhds (hwin t ht)).mono fun s hs => H.frame_left s hs.le,
      (hV t (hwin t ht)).trans (moverForm_homotopy_of_nonpos H (hwin t ht).le _).symm,
      fun a x => ?_⟩
    have h := hvel (t - -2 * T) ht a x
    rw [add_sub_cancel] at h
    rw [hV t (hwin t ht)]
    linarith [norm_le_norm_add_norm_sub' (vectorField P π (Z t) a x)
      (vectorField P π (A (t - -2 * T)) a x), hCv _ ht a x, min_le_left ε (ε / (K₁ + 1))]
  · simp only [neg_mul] at hwv ⊢
    refine hbd T hT₀ Z hZ.1 (fun t a x => (hnear t a x).trans (min_le_left _ _)) K hK w hw
      fun s hs => ?_
    have ht : s + -(2 * T) < 0 := hwin _ (by rwa [neg_mul, add_sub_cancel_right])
    have hb := (hV _ ht).symm ▸ isConnection_vectorField P π (hZ.1 (s + -(2 * T)))
    rw [hwv s hs hb]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (min_le_right ε (ε / (K₁ + 1))) hK₁).trans ?_)
    · have h := hsub hb (isConnection_vectorField P π (hA.1 s)) (min ε (ε / (K₁ + 1))) hε'.le
        fun a x => by
          rw [hV _ ht, add_comm s, ← neg_mul]
          exact hvel s hs a x
      simpa only [frameFields_self] using h
    · rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith

end FarTopology.InstantonClosed

end
