/-
The velocity of a solution on an open set of times as a path of fields.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.BracketTerm
import Canon.InstantonFloer.Closed.Proofs.Spectral.HessianContinuity
import Canon.InstantonFloer.Closed.Proofs.Trajectory.GradientJets
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.InteriorEstimate
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.SingularTime
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.SystemConjugation

/-!
# The velocity as a path of fields

On an open set of times the velocity of a solution and the difference of the solution from a
fixed connection are differentiable paths of fields, with every power of the extended Hessian of
that connection.  The velocity solves `p' = T p + g`, where `g` is the bracket with the difference
plus the derivative of the gradient.

## Main results

* `FarTopology.InstantonClosed.velocityField`, `differenceField`, `velocityForce`: the paths.
* `FarTopology.InstantonClosed.hasDerivAt_pow_velocityField`,
  `hasDerivAt_pow_differenceField`: their derivatives.
* `FarTopology.InstantonClosed.velocityForce_eq`: the right hand side.
* `FarTopology.InstantonClosed.exists_norm_velocityForce_le`,
  `exists_norm_velocityForce_sub_le`: its bounds in square mean.
-/

open Set Module MeasureTheory Filter InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

section Fields

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A path of fields whose values are differentiable in the time, with a second derivative
continuous in time and point together, is differentiable in square mean. -/
theorem hasDerivAt_field {u q : ℝ → FrameFields e.isFrame V} {r : ℝ → M → V}
    (hu : ∀ t x, HasDerivAt (fun s => u s x) (q t x) t)
    (hq : ∀ t x, HasDerivAt (fun s => q s x) (r t x) t)
    (hr : Continuous fun p : ℝ × M => r p.1 p.2) (t : ℝ) : HasDerivAt u (q t) t := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn hr.continuousOn
  set N := meanNorm e.toFun fun _ : M => (1 : ℝ)
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  refine .of_isLittleO ?_
  have hbig : ∀ s ∈ Icc (t - 1) (t + 1),
      ‖u s - u t - (s - t) • q t‖ ≤ |C| * N * ‖(s - t) * (s - t)‖ := by
    intro s hs
    have ht : t ∈ Icc (t - 1) (t + 1) := ⟨by linarith, by linarith⟩
    rw [FrameFields.norm_eq, norm_mul, Real.norm_eq_abs]
    refine (meanNorm_le_mul e.isFrame (g := fun _ : M => (1 : ℝ)) continuous_const
      (mul_nonneg (abs_nonneg C) (mul_nonneg (abs_nonneg (s - t)) (abs_nonneg (s - t))))
      fun x => ?_).trans_eq (by ring)
    rw [norm_one, mul_one]
    have hlip : ∀ z ∈ uIcc t s, ‖q z x - q t x‖ ≤ |C| * |s - t| := fun z hz => by
      refine (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun z => q z x)
        (fun z _ => (hq z x).hasDerivWithinAt) (C := |C|)
        (fun z hz' => (hC (z, x) ⟨hz', trivial⟩).trans (le_abs_self C)) (convex_Icc _ _) ht
        (uIcc_subset_Icc ht hs hz)).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg C))
      exact abs_sub_left_of_mem_uIcc hz
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z => u z x - z • q t x) (f' := fun z => q z x - q t x)
      (fun z _ => ((hu z x).sub (by simpa using (hasDerivAt_id z).smul_const (q t x))
        ).hasDerivWithinAt) hlip (convex_uIcc t s) left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, mul_assoc] at hm
    refine le_of_eq_of_le (congrArg (‖·‖) ?_) hm
    simp only [FrameFields.coe_sub, FrameFields.coe_smul, Pi.sub_apply, Pi.smul_apply]
    module
  refine (Asymptotics.IsBigO.of_bound _ (mem_of_superset
    (Icc_mem_nhds (sub_one_lt t) (lt_add_one t)) hbig)).trans_isLittleO ?_
  simpa using (Asymptotics.isLittleO_one_iff ℝ).2
      (by simpa using (continuous_id.sub continuous_const).tendsto t (f := fun s => s - t))
    |>.mul_isBigO (Asymptotics.isBigO_refl (fun s => s - t) (𝓝 t))

variable [FiniteDimensional ℝ V] {σ : Fin 3 → V →L[ℝ] V} {Y : M → V →L[ℝ] V}

omit [FiniteDimensional ℝ V] in
/-- **The powers of a system of Dirac type along a smooth family of fields.** -/
theorem hasDerivAt_pow_field (hY : ContMDiff (𝓡 3) 𝓘(ℝ, V →L[ℝ] V) ∞ Y)
    {T : End ℝ (FrameFields e.isFrame V)} (hT : ∀ u, ⇑(T u) = systemApply σ Y e.toFun ⇑u)
    {u : ℝ → FrameFields e.isFrame V} (hu : IsSmoothFamily fun t => ⇑(u t))
    {q : ℝ → FrameFields e.isFrame V} (hq : ∀ t, ⇑(q t) = timePartial (fun t => ⇑(u t)) t)
    (j : ℕ) (t : ℝ) : HasDerivAt (fun s => (T ^ j) (u s)) ((T ^ j) (q t)) t := by
  have key : IsSmoothFamily (fun s => ⇑((T ^ j) (u s))) ∧
      ∀ s, ⇑((T ^ j) (q s)) = timePartial (fun z => ⇑((T ^ j) (u z))) s := by
    induction j with
    | zero => exact ⟨hu, hq⟩
    | succ j ih =>
      have h1 : (fun s => ⇑((T ^ (j + 1)) (u s))) =
          fun s => systemApply σ Y e.toFun ⇑((T ^ j) (u s)) := funext fun s => by
        rw [pow_succ', Module.End.mul_apply, hT]
      refine ⟨h1 ▸ isSmoothFamily_systemApply e hY ih.1, fun s => ?_⟩
      rw [h1, pow_succ', Module.End.mul_apply, hT, ih.2]
      exact funext fun x => ((hasDerivAt_systemApply e ih.1 s x).deriv).symm
  refine hasDerivAt_field (u := fun s => (T ^ j) (u s)) (q := fun s => (T ^ j) (q s)) (r := fun s x => timePartial (timePartial fun z => ⇑((T ^ j) (u z))) s x)
    (fun s x => ?_) (fun s x => ?_) (contMDiff_timeDeriv (contMDiff_timeDeriv key.1)).continuous t
  · rw [key.2]
    exact hasDerivAt_timePartial key.1 s x
  · simp only [key.2]
    exact hasDerivAt_timePartial (contMDiff_timeDeriv key.1) s x

end Fields

variable (e)

open Classical in
/-- The velocity of a path of forms as a path of fields, zero where it is no smooth form. -/
def velocityField (A : ℝ → Form M) (t : ℝ) : PairFields e :=
  if h : IsConnection (formVelocity A t) then formField e _ h else 0

open Classical in
/-- The difference of a path of forms from a form as a path of fields, zero where it is no smooth
form. -/
def differenceField (B : Form M) (A : ℝ → Form M) (t : ℝ) : PairFields e :=
  if h : IsConnection (A t - B) then formField e _ h else 0

variable {e}

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- The fields of a smooth path of forms are a smooth family. -/
theorem isSmoothFamily_formField {b : ℝ → Form M} (hb : IsSmoothPath b)
    (hb' : ∀ t, IsConnection (b t)) : IsSmoothFamily fun t => ⇑(formField e (b t) (hb' t)) := by
  have h : ∀ (k : Fin 4) (a : Fin 3),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, imaginaryValues) ∞
        fun p : ℝ × M => componentInclusion k (b p.1 a p.2) := fun k a =>
    (componentInclusion k).contMDiff.comp (hb a)
  have heq : (fun p : ℝ × M => formField e (b p.1) (hb' p.1) p.2) =
      fun p => componentInclusion 1 (b p.1 0 p.2) + componentInclusion 2 (b p.1 1 p.2) +
        componentInclusion 3 (b p.1 2 p.2) := funext fun p => congrFun (coe_formField _ _) p.2
  show ContMDiff _ _ _ fun p : ℝ × M => formField e (b p.1) (hb' p.1) p.2
  rw [heq]
  exact ((h 1 0).add (h 2 1)).add (h 3 2)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- The derivative in time of the fields is the field of the velocity. -/
theorem timePartial_formField {b : ℝ → Form M} (hb : IsSmoothPath b)
    (hb' : ∀ t, IsConnection (b t)) (t : ℝ) :
    ⇑(formField e (formVelocity b t) (isConnection_formVelocity hb hb' t)) =
      timePartial (fun s => ⇑(formField e (b s) (hb' s))) t := funext fun x => by
  refine (HasDerivAt.deriv ?_).symm
  simp only [coe_formField, Pi.add_apply]
  exact (((componentInclusion 1).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_formVelocity hb t 0 x)).add
    ((componentInclusion 2).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_formVelocity hb t 1 x))).add
    ((componentInclusion 3).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_formVelocity hb t 2 x))

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- The velocity field depends on the velocity alone. -/
theorem velocityField_congr {A A' : ℝ → Form M} {t t' : ℝ}
    (h : formVelocity A t = formVelocity A' t') : velocityField e A t = velocityField e A' t' := by
  classical
  exact congrArg (fun b : Form M => if hb : IsConnection b then formField e b hb else 0) h

variable {S : Set ℝ} (hS : IsOpen S) {A : ℝ → Form M}
  (hA : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × M => A p.1 i p.2)
    (S ×ˢ univ))
  (hA' : ∀ s ∈ S, IsConnection (A s))

include hS hA hA'

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- The velocity field where the path is smooth. -/
theorem velocityField_eq {t : ℝ} (ht : t ∈ S) : ∃ h : IsConnection (formVelocity A t),
    velocityField e A t = formField e _ h := by
  obtain ⟨Ã, hÃ, hÃ', heq⟩ := exists_smooth_model hS ht hA hA'
  have h1 : formVelocity Ã t = formVelocity A t :=
    (eventually_formVelocity_iterate_eq heq 1).self_of_nhds
  have h : IsConnection (formVelocity A t) := h1 ▸ isConnection_formVelocity hÃ hÃ' t
  exact ⟨h, dif_pos h⟩

/-- **The derivative of the velocity field**, with all powers of a Hessian. -/
theorem hasDerivAt_pow_velocityField {B : Form M} (hB : IsConnection B) (j : ℕ) {t : ℝ}
    (ht : t ∈ S) : HasDerivAt (fun s => ((extendedHessianEnd (e := e) hB) ^ j) (velocityField e A s))
      (((extendedHessianEnd (e := e) hB) ^ j) (velocityField e (formVelocity A) t)) t := by
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e) hB
  obtain ⟨Ã, hÃ, hÃ', heq⟩ := exists_smooth_model hS ht hA hA'
  have hv := isSmoothPath_formVelocity hÃ
  have hv' := isConnection_formVelocity hÃ hÃ'
  have h := hasDerivAt_pow_field hY hD (isSmoothFamily_formField (e := e) hv hv')
    (q := fun s => formField e _ (isConnection_formVelocity hv hv' s))
    (timePartial_formField hv hv') j t
  have e1 : ∀ᶠ s in 𝓝 t, velocityField e A s = formField e _ (hv' s) := by
    filter_upwards [eventually_formVelocity_iterate_eq heq 1] with s hs
    have hs' : formVelocity Ã s = formVelocity A s := hs
    rw [velocityField, dif_pos (hs' ▸ hv' s)]
    simp only [← hs']
  have e2 : velocityField e (formVelocity A) t =
      formField e _ (isConnection_formVelocity hv hv' t) := by
    have hs : formVelocity (formVelocity Ã) t = formVelocity (formVelocity A) t :=
      (eventually_formVelocity_iterate_eq heq 2).self_of_nhds
    rw [velocityField, dif_pos (hs ▸ isConnection_formVelocity hv hv' t)]
    simp only [← hs]
  rw [e2]
  exact h.congr_of_eventuallyEq (e1.mono fun s hs => by simp only [hs])

/-- **The derivative of the difference field**, with all powers of a Hessian. -/
theorem hasDerivAt_pow_differenceField {B B' : Form M} (hB : IsConnection B)
    (hB' : IsConnection B') (j : ℕ) {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s => ((extendedHessianEnd (e := e) hB) ^ j) (differenceField e B' A s))
      (((extendedHessianEnd (e := e) hB) ^ j) (velocityField e A t)) t := by
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e) hB
  obtain ⟨Ã, hÃ, hÃ', heq⟩ := exists_smooth_model hS ht hA hA'
  set b : ℝ → Form M := fun s => Ã s - B'
  have hb : IsSmoothPath b := fun a => (hÃ a).sub ((hB' a).1.comp contMDiff_snd)
  have hb' : ∀ s, IsConnection (b s) := fun s => by
    simpa [b, sub_eq_add_neg] using (hÃ' s).add (hB'.smul (-1))
  have hbv : ∀ s, formVelocity b s = formVelocity Ã s := fun s => funext fun a => funext fun x =>
    ((hasDerivAt_formVelocity hÃ s a x).sub_const (B' a x)).deriv
  have h := hasDerivAt_pow_field hY hD (isSmoothFamily_formField (e := e) hb hb')
    (q := fun s => formField e _ (isConnection_formVelocity hb hb' s))
    (timePartial_formField hb hb') j t
  have e1 : ∀ᶠ s in 𝓝 t, differenceField e B' A s = formField e _ (hb' s) := by
    filter_upwards [heq] with s hs
    have hs' : b s = A s - B' := by simp only [b, hs]
    rw [differenceField, dif_pos (hs' ▸ hb' s)]
    simp only [← hs']
  have e2 : velocityField e A t = formField e _ (isConnection_formVelocity hb hb' t) := by
    have hs : formVelocity b t = formVelocity A t :=
      (hbv t).trans (eventually_formVelocity_iterate_eq heq 1).self_of_nhds
    rw [velocityField, dif_pos (hs ▸ isConnection_formVelocity hb hb' t)]
    simp only [← hs]
  rw [e2]
  exact h.congr_of_eventuallyEq (e1.mono fun s hs => by simp only [hs])

/-- The powers of the second velocity are continuous. -/
theorem continuousOn_pow_velocityField_deriv {B : Form M} (hB : IsConnection B) (j : ℕ) :
    ContinuousOn (fun t => ((extendedHessianEnd (e := e) hB) ^ j)
      (velocityField e (formVelocity A) t)) S := fun t ht => by
  obtain ⟨Ã, hÃ, hÃ', heq⟩ := exists_smooth_model hS ht hA hA'
  have hv := isSmoothPath_formVelocity hÃ
  have hv' := isConnection_formVelocity hÃ hÃ'
  have hm := hasDerivAt_pow_velocityField (e := e) isOpen_univ
    (A := formVelocity Ã) (fun i => (hv i).contMDiffOn) (fun s _ => hv' s) hB j (mem_univ t)
  refine (hm.continuousAt.congr ?_).continuousWithinAt
  filter_upwards [eventually_formVelocity_iterate_eq heq 2] with s hs
  exact congrArg _ (velocityField_congr hs)

variable [T2Space M] {P : PerturbationFamily e} {π : P.Element}
  (hflow : ∀ s ∈ S, formVelocity A s = vectorField P π (A s))

include hflow

/-- The velocity field solves the equation with the bracket and the derivative of the gradient
as right hand side. -/
theorem velocityForce_eq {B : Form M} (hB : IsConnection B) {t : ℝ} (ht : t ∈ S) :
    velocityField e (formVelocity A) t - extendedHessianEnd (e := e) hB (velocityField e A t) =
      Cylinder.bracketMap (differenceField e B A t) (velocityField e A t) +
        gradientDerivEnd P π (hA' t ht) (velocityField e A t) := by
  have hb : IsConnection (A t - B) := by
    simpa [sub_eq_add_neg] using (hA' t ht).add (hB.smul (-1))
  obtain ⟨hv, hvf⟩ := velocityField_eq (e := e) hS hA hA' ht
  obtain ⟨Ã, hÃ, hÃ', heq⟩ := exists_smooth_model hS ht hA hA'
  have h1 : formVelocity Ã t = formVelocity A t :=
    (eventually_formVelocity_iterate_eq heq 1).self_of_nhds
  have hv2 : formVelocity (formVelocity A) t = fun a x =>
      starCovCurl e (A t) (formVelocity A t) a x +
        P.gradientDeriv π (A t) (formVelocity A t) a x := by
    funext a x
    have h := hasDerivAt_vectorField_path (P := P) (π := π) hÃ hÃ' t a x
    rw [h1, heq.self_of_nhds] at h
    refine (h.congr_of_eventuallyEq ?_).deriv
    filter_upwards [hS.mem_nhds ht, heq] with s hs hs'
    rw [hflow s hs, hs']
  have hext : extendedHessianEnd (e := e) hB (velocityField e A t) +
      Cylinder.bracketMap (differenceField e B A t) (velocityField e A t) =
        extendedHessianEnd (e := e) (hA' t ht) (velocityField e A t) := by
    rw [differenceField, dif_pos hb, ← Cylinder.extendedHessianEnd_add hB hb]
    simp only [add_sub_cancel]
  have h2 : formVelocity (formVelocity Ã) t = formVelocity (formVelocity A) t :=
    (eventually_formVelocity_iterate_eq heq 2).self_of_nhds
  have hv2' : IsConnection (formVelocity (formVelocity A) t) :=
    h2 ▸ isConnection_formVelocity (isSmoothPath_formVelocity hÃ)
      (isConnection_formVelocity hÃ hÃ') t
  have hT : ∀ (b : Form M) (hb : IsConnection b), toPair (formField e b hb) = (0, b) :=
    fun b hb => toPair_ofPair _ _
  rw [sub_eq_iff_eq_add', ← add_assoc, hext]
  refine toPair_injective ?_
  rw [map_add, toPair_extendedHessianEnd, gradientDerivEnd_eq, velocityField, dif_pos hv2', hvf]
  simp only [hT]
  refine Prod.ext ?_ ?_
  · show (0 : M → ℍ[ℝ]) = covAdjoint e (A t) (formVelocity A t) + 0
    rw [hflow t ht, covAdjoint_vectorField P π (hA' t ht), add_zero]
  · funext a x
    show formVelocity (formVelocity A) t a x = (covDeriv e (A t) 0 a x +
      starCovCurl e (A t) (formVelocity A t) a x) +
        P.gradientDeriv π (A t) (formVelocity A t) a x
    rw [hv2]
    have hc : covDeriv e (A t) 0 a x = 0 := by
      simp [covDeriv, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const,
        Ring.lie_def]
      exact add_zero _
    rw [hc, zero_add]

variable (P π) in
/-- **The right hand side in square mean** by the velocity, given a bound of the difference. -/
theorem exists_norm_velocityForce_le {B : Form M} (hB : IsConnection B) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ S, (∀ a x, ‖A t a x - B a x‖ ≤ R) →
      ‖velocityField e (formVelocity A) t - extendedHessianEnd (e := e) hB (velocityField e A t)‖ ≤
        C * ‖velocityField e A t‖ := by
  obtain ⟨C, hC, hCb⟩ := exists_norm_gradientDerivEnd_le (e := e) P π
  refine ⟨12 * |R| + C, by positivity, fun t ht hR => ?_⟩
  have hb : IsConnection (A t - B) := by
    simpa [sub_eq_add_neg] using (hA' t ht).add (hB.smul (-1))
  rw [velocityForce_eq hS hA hA' hflow hB ht, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hCb _ _))
  have hd : Cylinder.bracketMap (differenceField e B A t) (velocityField e A t) =
      extendedHessianEnd (e := e) (hA' t ht) (velocityField e A t) -
        extendedHessianEnd hB (velocityField e A t) := by
    have h := Cylinder.extendedHessianEnd_add (e := e) hB hb (velocityField e A t)
    simp only [add_sub_cancel] at h
    rw [differenceField, dif_pos hb, h, add_sub_cancel_left]
  rw [hd]
  exact norm_le_mul_of_pointwise (by positivity) (norm_extendedHessianEnd_sub_le hB (hA' t ht)
    (fun a x => (hR a x).trans (le_abs_self R)) _)

variable (P π) in
/-- **The increments of the right hand side** by those of the path and of the velocity. -/
theorem exists_norm_velocityForce_sub_le {B : Form M} (hB : IsConnection B) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ S, ∀ t ∈ S, ∀ ρ : ℝ, 0 < ρ → (∀ a x, ‖A t a x - B a x‖ ≤ R) →
      (∀ a x, ‖A t a x - A s a x‖ ≤ ρ) →
      ‖(velocityField e (formVelocity A) t - extendedHessianEnd (e := e) hB (velocityField e A t)) -
          (velocityField e (formVelocity A) s -
            extendedHessianEnd (e := e) hB (velocityField e A s))‖ ≤
        C * (‖velocityField e A t - velocityField e A s‖ + ρ * ‖velocityField e A s‖) := by
  obtain ⟨C, hC, hCb⟩ := exists_norm_gradientDerivEnd_le (e := e) P π
  obtain ⟨D, hD, hDb⟩ := exists_norm_gradientDerivEnd_sub_le (e := e) P π
  refine ⟨12 * |R| + C + (12 + D), by positivity, fun s hs t ht ρ hρ hR hd => ?_⟩
  have hbr : ∀ r (hr : r ∈ S) (u : PairFields e),
      Cylinder.bracketMap (differenceField e B A r) u =
        extendedHessianEnd (e := e) (hA' r hr) u - extendedHessianEnd hB u := fun r hr u => by
    have hb : IsConnection (A r - B) := by
      simpa [sub_eq_add_neg] using (hA' r hr).add (hB.smul (-1))
    have h := Cylinder.extendedHessianEnd_add (e := e) hB hb u
    simp only [add_sub_cancel] at h
    rw [differenceField, dif_pos hb, h, add_sub_cancel_left]
  rw [velocityForce_eq hS hA hA' hflow hB ht, velocityForce_eq hS hA hA' hflow hB hs, hbr t ht,
    hbr s hs]
  set p := velocityField e A t
  set q := velocityField e A s
  have h1 : ‖extendedHessianEnd (e := e) (hA' t ht) (p - q) - extendedHessianEnd hB (p - q)‖ ≤
      12 * |R| * ‖p - q‖ :=
    norm_le_mul_of_pointwise (by positivity) (norm_extendedHessianEnd_sub_le hB (hA' t ht)
      (fun a x => (hR a x).trans (le_abs_self R)) _)
  have h2 : ‖extendedHessianEnd (e := e) (hA' t ht) q - extendedHessianEnd (hA' s hs) q‖ ≤
      12 * ρ * ‖q‖ :=
    norm_le_mul_of_pointwise (by positivity) (norm_extendedHessianEnd_sub_le (hA' s hs) (hA' t ht)
      hd q)
  have h3 := hCb (hA' t ht) (p - q)
  have h4 := hDb (hA' s hs) (hA' t ht) ρ hρ hd q
  have hsplit : (extendedHessianEnd (e := e) (hA' t ht) p - extendedHessianEnd hB p +
        gradientDerivEnd P π (hA' t ht) p) -
      (extendedHessianEnd (e := e) (hA' s hs) q - extendedHessianEnd hB q +
        gradientDerivEnd P π (hA' s hs) q) =
      ((extendedHessianEnd (e := e) (hA' t ht) (p - q) - extendedHessianEnd hB (p - q)) +
        (extendedHessianEnd (e := e) (hA' t ht) q - extendedHessianEnd (hA' s hs) q)) +
      (gradientDerivEnd P π (hA' t ht) (p - q) +
        (gradientDerivEnd P π (hA' t ht) q - gradientDerivEnd P π (hA' s hs) q)) := by
    simp only [map_sub]; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2))
    ((norm_add_le _ _).trans (add_le_add h3 h4))).trans ?_)
  nlinarith [mul_nonneg (add_nonneg (mul_nonneg (show (0:ℝ) ≤ 12 by norm_num) (abs_nonneg R)) hC)
    (mul_nonneg hρ.le (norm_nonneg q)), mul_nonneg (add_nonneg (show (0:ℝ) ≤ 12 by norm_num) hD)
    (norm_nonneg (p - q))]

end FarTopology.InstantonClosed
