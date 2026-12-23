/-
The test path of the velocity on a window of a solution at rest.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.NearGluedAdjoint

/-!
# The velocity on a window

Along a solution of interpolating data the velocity, times the density and a cut-off in time which
vanishes off a window where the data rest, is a smooth test path of bounded integral.  Over the
root of the density it is the cut-off times the velocity read in the resting frame, so a path pairs
with it by the window pairing with that velocity.

## Main results

* `FarTopology.InstantonClosed.exists_velocityWindowPath`: the path, its integral and its pairings.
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
  {o : Manifold.Orientation (𝓡 3) M} {e e' f : OrientedFrame o}

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- A smooth path of forms, imaginary where it counts, times a cut-off in time is a bounded smooth
path of pairs. -/
theorem isBddPairPath_cutOff_smul (e : OrientedFrame o) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {R : ℝ}
    (hφs : ∀ t, R < |t| → φ t = 0) {D : ℝ → Form M} (hD : IsSmoothPath D)
    (hre : ∀ t, φ t ≠ 0 → ∀ i x, (D t i x).re = 0) :
    IsBddPairPath e fun t => φ t • ((0 : M → ℍ[ℝ]), D t) :=
  isBddPairPath_of_mem_sections (mem_sections_of_eq_zero
    ⟨isSmoothPairPath_smul (u := fun t => ((0 : M → ℍ[ℝ]), D t)) ⟨contMDiff_const, hD⟩ hφ,
      fun t x => ⟨by simp, fun i => by
        by_cases h : φ t = 0
        · simp [h]
        · simp [hre t h i x]⟩⟩
    fun t ht => by rw [hφs t ht, zero_smul])

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π') {K₂ : ℝ} (hD : IsSliceData e H.frame H.baseGradient K₂)
  {Q : PerturbationFamily f} {θ : Q.Element}

/-- **The velocity on a window where the data rest**, times the density and a cut-off: a smooth
path of forms of support in the window, of integral bounded by the bounds of the cut-off and of
the velocity, whose pairing over the root of the density is the window pairing with the
velocity. -/
theorem exists_velocityWindowPath {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {R : ℝ}
    (hχs : ∀ s, R < |s| → χ s = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {α γ : Form M} {Z : ℝ → Form M} (hflow : H.IsFlowLine α γ Z) (c : ℝ),
      (∀ t, |t - c| ≤ R → H.frame t = f ∧ pathVelocity e H.frame t = (fun _ => 0) ∧
        moverForm e H.frame H.baseGradient t (Z t) = vectorField Q θ (Z t)) →
      IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial)
        (fun t => ((χ (t - c) • scaleForms e (density hD t) (moverField hD t (hflow.1 t)) :
          formFields e) : PairFields e)) ∧
      (∀ t, |c| + |R| + 1 ≤ |t| →
        χ (t - c) • scaleForms e (density hD t) (moverField hD t (hflow.1 t)) = 0) ∧
      (∀ S : ℝ, (∀ s, |s| ≤ R → ‖formField f (vectorField Q θ (Z (c + s)))
          (isConnection_vectorField Q θ (hflow.1 (c + s)))‖ ≤ S) →
        ∀ T, 0 ≤ T → ∫ t in -T..T,
          ‖χ (t - c) • scaleForms e (density hD t) (moverField hD t (hflow.1 t))‖ ≤ C * |S|) ∧
      ∀ k : ℝ →ᵇ Completion (PairFields e),
        ∫ t, ⟪((scaleFields e (invRootWeight H t) (χ (t - c) •
          scaleForms e (density hD t) (moverField hD t (hflow.1 t)) : formFields e).1 :
            PairFields e) : Completion (PairFields e)), k t⟫ =
        ∫ s, χ s * ⟪k (c + s), ((frameFields e f (formField f (vectorField Q θ (Z (c + s)))
          (isConnection_vectorField Q θ (hflow.1 (c + s)))) : PairFields e) :
            Completion (PairFields e))⟫ := by
  obtain ⟨Cr, hCr1, hCr⟩ := exists_rootWeight_bound H
  have hCr0 : 0 ≤ Cr := zero_le_one.trans hCr1
  have hc : HasCompactSupport χ := HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R))
    fun s hs => hχs s (not_le.1 fun h => hs (abs_le.1 h))
  refine ⟨Cr * ∫ s, |χ s|, mul_nonneg hCr0 (integral_nonneg fun s => abs_nonneg _),
    fun {α γ Z} hflow c hrest => ?_⟩
  have hin : ∀ s, χ s ≠ 0 → |s| ≤ R := fun s hs => not_lt.1 fun h => hs (hχs s h)
  have hvel : ∀ t, |t - c| ≤ R → formVelocity Z t = vectorField Q θ (Z t) := fun t ht => by
    obtain ⟨-, hpv, hmv⟩ := hrest t ht
    rw [formVelocity_eq (hZ := hflow) (t := t), hpv, hmv]
    funext i x
    simp [matForm]
  let w : ℝ → formFields e := fun t =>
    χ (t - c) • scaleForms e (density hD t) (moverField hD t (hflow.1 t))
  let W : ℝ → PairFields f := fun t =>
    formField f (vectorField Q θ (Z t)) (isConnection_vectorField Q θ (hflow.1 t))
  have hsupp : ∀ t, |c| + |R| + 1 ≤ |t| → w t = 0 := fun t ht => by
    have h : R < |t - c| := by linarith [abs_sub_abs_le_abs_sub t c, le_abs_self R]
    simp [w, hχs _ h]
  have hroot : ∀ t x, χ (t - c) ≠ 0 → density hD t x =
      rootDensity e f x * rootDensity e f x := fun t x h => by
    rw [density_eq_rootDensity_mul H hD, (hrest t (hin _ h)).1]
  have hwW : ∀ t, (w t : PairFields e) =
      χ (t - c) • scaleFields e (rootWeight H t) (frameFields e f (W t)) := fun t => by
    simp only [w, Submodule.coe_smul, coe_scaleForms]
    by_cases h : χ (t - c) = 0
    · simp [h]
    · obtain ⟨hf, -, hmv⟩ := hrest t (hin _ h)
      refine congrArg _ (toPair_injective (Prod.ext (funext fun x => ?_)
        (funext fun i => funext fun x => ?_)))
      · simp [W, toPair_frameFields, toPair_scaleFields, moverField, toPair_toFormFields,
          toPair_formField]
      · simp [W, toPair_frameFields, toPair_scaleFields, moverField, toPair_toFormFields,
          toPair_formField, hmv, hroot _ _ h, smul_smul,
          show rootWeight H t x = rootDensity e f x from congrArg (rootDensity e · x) hf]
  have hP : IsBddPairPath e fun t => χ (t - c) • ((0 : M → ℍ[ℝ]),
      fun i x => (rootDensity e f x * rootDensity e f x) • formVelocity Z t i x) := by
    refine isBddPairPath_cutOff_smul e (R := |c| + |R|)
      (hχ.comp (contDiff_id.sub contDiff_const)) (fun t ht => ?_) (fun i => ?_) fun t ht i x => ?_
    · exact hχs (t - c) (by linarith [abs_sub_abs_le_abs_sub t c, le_abs_self R])
    · exact (((contMDiff_rootDensity e f).mul (contMDiff_rootDensity e f)).comp
        contMDiff_snd).smul (isSmoothPath_formVelocity hflow.2.1 i)
    · rw [hvel t (hin _ ht)]
      simp [(isConnection_vectorField Q θ (hflow.1 t) i).2 x]
  have hPw : ∀ t, hP.fieldPath t = (w t : PairFields e) := fun t => toPair_injective <| by
    rw [hP.toPair_fieldPath, hwW, map_smul]
    by_cases h : χ (t - c) = 0
    · simp [h]
    · obtain ⟨hf, -, -⟩ := hrest t (hin _ h)
      refine congrArg _ (Prod.ext (funext fun x => ?_) (funext fun i => funext fun x => ?_))
      · simp [W, toPair_frameFields, toPair_scaleFields, toPair_formField]
      · simp [W, toPair_frameFields, toPair_scaleFields, toPair_formField, hvel t (hin _ h),
          smul_smul, show rootWeight H t x = rootDensity e f x from
            congrArg (rootDensity e · x) hf]
  have hw : IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial)
      (fun t => (w t : PairFields e)) :=
    (congrArg (IsBddFieldPath _) (funext hPw)).mp
      (hP.isBddFieldPath_fieldPath isConnection_trivial)
  refine ⟨hw, hsupp, fun S hS T hT => ?_, fun k => ?_⟩
  · have hn := continuous_norm_of_isBddFieldPath hw
    have hi : Integrable (fun t => Cr * |χ (t - c)| * |S|) volume :=
      ((((hχ.continuous.integrable_of_hasCompactSupport hc).abs).comp_sub_right c).const_mul
        Cr).mul_const _
    have hle : ∀ t, ‖w t‖ ≤ Cr * |χ (t - c)| * |S| := fun t => by
      rw [Submodule.coe_norm, hwW, norm_smul, Real.norm_eq_abs, mul_comm Cr, mul_assoc]
      by_cases h : χ (t - c) = 0
      · simp [h]
      refine mul_le_mul_of_nonneg_left ((norm_scaleFields_le _ hCr0 (fun x => (hCr t x).1) _).trans
        (mul_le_mul_of_nonneg_left ?_ hCr0)) (abs_nonneg _)
      rw [LinearIsometryEquiv.norm_map]
      refine le_trans (le_of_eq ?_) ((hS (t - c) (hin _ h)).trans (le_abs_self S))
      simp [W, add_sub_cancel]
    refine (intervalIntegral.integral_mono_on (g := fun t => Cr * |χ (t - c)| * |S|) (by linarith)
      (hn.intervalIntegrable _ _) hi.intervalIntegrable fun t _ => hle t).trans ?_
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_le_integral hi (ae_of_all _ fun t =>
      mul_nonneg (mul_nonneg hCr0 (abs_nonneg _)) (abs_nonneg S))).trans_eq ?_
    rw [integral_mul_const, integral_const_mul, integral_sub_right_eq_self (fun s => |χ s|)]
  · rw [← integral_add_left_eq_self (fun t => ⟪((scaleFields e (invRootWeight H t) (w t).1 :
      PairFields e) : Completion (PairFields e)), k t⟫) c]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [hwW, map_smul, add_sub_cancel_left]
    rw [Completion.coe_smul, real_inner_smul_left,
      real_inner_comm (k (c + s)), show scaleFields e (invRootWeight H (c + s))
        (scaleFields e (rootWeight H (c + s)) (frameFields e f (W (c + s)))) =
          frameFields e f (W (c + s)) from toPair_injective (Prod.ext (funext fun x => ?_)
            (funext fun i => funext fun x => ?_))] <;>
    simp [toPair_scaleFields, smul_smul,
      show invRootWeight H (c + s) x * rootWeight H (c + s) x = 1 from
        inv_mul_cancel₀ (rootDensity_pos e (H.frame (c + s)) x).ne']

end FarTopology.InstantonClosed

end
