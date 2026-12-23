/-
Functionals on bounded paths which kill the values of a damped moving equation.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyTermParts
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingSections
import Canon.InstantonFloer.Closed.Proofs.Grading.ShiftGap
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.PathGaugeRow

/-!
# The annihilator of a damped moving equation

Along a path of frames that rests early and late let the linearised operator of a solution, with
a damping in the gauge row, be a moving equation with gaps at both ends.  Bounded solutions of the
equation and of the reversed one are strong, so a functional which kills all right hand sides is
the pairing with a decaying section.  Its function part vanishes, so it is orthogonal to the
undamped operator on the decaying sections.

## Main results

* `FarTopology.InstantonClosed.Cylinder.isStrongPath_of_isWeakPath_frames`: strong solutions.
* `FarTopology.InstantonClosed.Cylinder.exists_section_of_annihilates`: the annihilator.
-/

open Set Module Filter Topology MeasureTheory UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

/-- An operator adjoint to another is as far from a symmetric one. -/
theorem norm_sub_eq_of_adjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {T S E : H →L[ℝ] H} (hE : ∀ p q, ⟪E p, q⟫ = ⟪p, E q⟫)
    (h : ∀ p q, ⟪T p, q⟫ = ⟪p, S q⟫) : ‖T - E‖ = ‖S - E‖ := by
  rw [show T - E = ContinuousLinearMap.adjoint (S - E) from
    (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun p q => by
      simp only [sub_apply, inner_sub_left, inner_sub_right, h, hE],
    LinearIsometryEquiv.norm_map]

/-- Exponential rates on both half lines give the limits. -/
theorem tendsto_of_exp_rates {X : Type*} [NormedAddCommGroup X] {D : ℝ → X} {Ep Em : X} {C κ : ℝ}
    (hκ : 0 < κ) (h1 : ∀ t, 0 ≤ t → ‖D t - Ep‖ ≤ C * Real.exp (-κ * t))
    (h2 : ∀ t, t ≤ 0 → ‖D t - Em‖ ≤ C * Real.exp (κ * t)) :
    Tendsto D atTop (𝓝 Ep) ∧ Tendsto D atBot (𝓝 Em) := by
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (.of_forall fun t => norm_nonneg _) ((eventually_ge_atTop 0).mono h1) ?_),
    tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (.of_forall fun t => norm_nonneg _) ((eventually_le_atBot 0).mono h2) ?_)⟩
  · simpa using ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hκ))).const_mul C)
  · simpa using ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atBot hκ)).const_mul C)

section Gap

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {F : ℝ → OrientedFrame o}

/-- Where `c` is not an eigenvalue of the Hessian of the frames the shifted one has no kernel. -/
theorem toCompletion_eq_zero_of_movingHessian {t c : ℝ}
    (hinj : Function.Injective
      (frameHessian e (F t) - c • LinearMap.id : End ℝ (PairFields e))) {φ : PairFields e}
    (hφ : movingHessian e F t φ + c • toCompletion φ = 0) : toCompletion φ = 0 := by
  have h : toCompletion ((frameHessian e (F t) - c • LinearMap.id : End ℝ (PairFields e)) φ) =
      (0 : Completion (PairFields e)) := by
    rw [LinearMap.sub_apply, map_sub, LinearMap.smul_apply, map_smul, LinearMap.id_apply,
      sub_eq_zero]
    exact neg_add_eq_zero.1 hφ
  have h0 := Completion.coe_injective (PairFields e) (h.trans Completion.coe_zero.symm)
  rw [hinj (h0.trans (map_zero _).symm), map_zero]

end Gap

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {F : ℝ → OrientedFrame o} (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j)
  {a : ℝ} (ha : 0 ≤ a) (hFl : ∀ t, t ≤ -a → F t = F (-a)) (hFr : ∀ t, a ≤ t → F t = F a)
  {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} {κ C μp μm : ℝ}
  (hκ : 0 < κ) (hp : IsEndGap toCompletion (movingHessian e F a) Bp μp)
  (hm : IsEndGap toCompletion (movingHessian e F (-a)) Bm μm)
  {K : ℝ → End ℝ (PairFields e)}
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  (hK : IsZeroOrderPath isConnection_trivial K B)
  (hKp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * Real.exp (-κ * t))
  (hKm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * Real.exp (κ * t))

include hF ha hFl hFr hκ hp hm hK hKp hKm

/-- **Bounded solutions are strong.**  With gaps at both ends a bounded solution of the
homogeneous moving equation is a decaying strong one. -/
theorem isStrongPath_of_isWeakPath_frames {x : ℝ →ᵇ Completion (PairFields e)}
    (hx : IsWeakPath toCompletion (movingHessian e F) B 0 x) :
    IsStrongPath toCompletion (movingHessian e F) B x := by
  obtain ⟨As, hAs, hAj, -⟩ :=
    exists_orderPaths (e := e) F hF (frame_eq_clamp_of_rest ha hFl hFr)
  have hzero : (fun _ : ℝ => ((0 : PairFields e) : Completion (PairFields e))) = 0 :=
    funext fun _ => Completion.coe_zero
  obtain ⟨r, hr, -, hxr⟩ := exists_decay_path (i := toCompletion (S := PairFields e))
    (A := movingHessian e F) (a := a)
    (fun t ht => by rw [movingHessian, movingHessian, hFr t ht])
    (fun t ht => by rw [movingHessian, movingHessian, hFl t ht]) B.continuous hKp hKm hκ hp hm hx
    x.continuous x.norm_coe_le_norm one_pos (Submodule.zero_mem _)
  obtain ⟨p, hpb, hpx⟩ := exists_weightedFieldPath_of_isWeakPath hFl hFr hAs hAj
    (exists_eigenScale_movingHessian F) hK (c := -r) (d := r) (q := fun _ => 0)
    (fun n j => by simpa only [smul_zero, map_zero] using
      isBddSmooth_const (0 : Completion (PairFields e)) j) hxr (by rw [hzero]; exact hx)
  obtain ⟨q, -, hqd, -⟩ := hpb.exists_deriv _ (exists_jetNorm_le_extendedHessian _)
  set φ := weightExponent (-r) r
  have hφ : ∀ t, HasDerivAt φ (deriv φ t) t := fun t =>
    ((contDiff_weightExponent (-r) r).differentiable (by simp) t).hasDerivAt
  have hd : ∀ t, HasDerivAt x
      ((Real.exp (-φ t) • (q t - deriv φ t • Real.exp (φ t) • p t) : PairFields e) :
        Completion (PairFields e)) t := fun t => by
    have h1 := hqd 0 t
    simp only [SpectralFlow.SolvableOperator.embed_zero] at h1
    refine (((hφ t).neg.exp.smul h1).congr_deriv ?_).congr_of_eventuallyEq
      (.of_forall fun s => ?_)
    · simp only [Completion.coe_smul, Completion.coe_sub, smul_sub, smul_smul, Pi.neg_apply]
      rw [sub_eq_add_neg, ← neg_smul]
      ring_nf
    · simp only [Completion.coe_smul, Pi.smul_apply', Pi.neg_apply, smul_smul, ← Real.exp_add,
        neg_add_cancel, Real.exp_zero, one_smul, hpx]
  refine ⟨⟨r, hr, ?_⟩, p, hpx, fun t => (hd t).congr_deriv (ext_inner_right ℝ fun z => ?_)⟩
  · obtain ⟨-, ⟨Dm, hDm⟩, Dp, hDp⟩ := mem_weightedBounded_weightExponent_iff.1 hxr
    refine ⟨max Dm Dp, fun t => ?_⟩
    rcases le_total t 0 with h | h
    · refine (hDm t h).trans (le_of_le_of_eq
        (mul_le_mul_of_nonneg_right (le_max_left Dm Dp) (Real.exp_pos _).le) ?_)
      rw [abs_of_nonpos h]
      ring_nf
    · refine (hDp t h).trans (le_of_le_of_eq
        (mul_le_mul_of_nonneg_right (le_max_right Dm Dp) (Real.exp_pos _).le) ?_)
      rw [abs_of_nonneg h]
  induction z using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih ψ =>
    have h := (hx ψ t).unique ((hd t).inner ℝ (hasDerivAt_const t (toCompletion ψ)))
    simp only [movingHessian, LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply,
      inner_zero_right, zero_add, inner_neg_right, Pi.zero_apply, inner_zero_left, ← hpx,
      hK.apply_coe, Completion.inner_coe] at h ⊢
    rw [← inner_frameHessian] at h
    simp only [inner_neg_left, inner_add_left, Completion.inner_coe]
    linarith

omit ha hFl hFr hκ hp hm hKp hKm hF

variable {G : ℝ → Form M → Form M} {α β : Form M} {A : ℝ → Form M}

include hF ha hFl hFr hκ hp hm hK hKp hKm in
/-- The functionals which kill the right hand sides are pairings with solutions of the reversed
equation with the adjoint term, which come from decaying sections. -/
theorem exists_reversed_section_of_annihilates (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    {K' : ℝ → End ℝ (PairFields e)}
    {B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hK' : IsZeroOrderPath isConnection_trivial K' B')
    (hadj : ∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫) (hBp : ∀ p q, ⟪Bp p, q⟫ = ⟪p, Bp q⟫)
    (hBm : ∀ p q, ⟪Bm p, q⟫ = ⟪p, Bm q⟫)
    {Λ : (ℝ →ᵇ Completion (PairFields e)) →ₗ[ℝ] ℝ}
    (hΛ : pathRightHandSides toCompletion (movingHessian e F) B ≤ LinearMap.ker Λ) :
    ∃ (v : ℝ →ᵇ Completion (PairFields e)) (w : smoothPaths M),
      IsWeakPath toCompletion (fun t => movingHessian e F (-t)) B' 0 v ∧
      (w : PairPath M) ∈ sections e ∧
      (∀ t, (smoothField e w t : Completion (PairFields e)) = v (-t)) ∧
      ∀ f, Λ f = ∫ t, ⟪f t, (smoothField e w t : Completion (PairFields e))⟫ := by
  have hrev : ∀ {E : Completion (PairFields e) →L[ℝ] Completion (PairFields e)},
      (∀ p q, ⟪E p, q⟫ = ⟪p, E q⟫) → ∀ t, ‖B' t - E‖ = ‖B (-t) - E‖ :=
    fun hE t => norm_sub_eq_of_adjoint hE (hadj t)
  have hKp' : ∀ t, 0 ≤ t → ‖B' t - Bm‖ ≤ C * Real.exp (-κ * t) := fun t ht => by
    refine (hrev hBm t).trans_le ((hKm (-t) (by linarith)).trans_eq ?_)
    rw [mul_neg, neg_mul]
  have hKm' : ∀ t, t ≤ 0 → ‖B' t - Bp‖ ≤ C * Real.exp (κ * t) := fun t ht => by
    refine (hrev hBp t).trans_le ((hKp (-t) (by linarith)).trans_eq ?_)
    rw [neg_mul_neg]
  set F' : ℝ → OrientedFrame o := fun t => F (-t)
  have hF' : ∀ i j, IsSmoothFamily fun t y => e.transition (F' t) y i j := fun i j =>
    ((hF i j).comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd) :)
  have hFl' : ∀ t, t ≤ -a → F' t = F' (-a) := fun t ht => by
    simp only [F', neg_neg, hFr (-t) (by linarith)]
  have hFr' : ∀ t, a ≤ t → F' t = F' a := fun t ht => hFl (-t) (by linarith)
  have hm' : IsEndGap toCompletion (movingHessian e F' (-a)) Bp μp :=
    (congrArg (fun T => IsEndGap toCompletion T Bp μp) (congrArg
      (fun G => -(toCompletion ∘ₗ frameHessian e G)) (congrArg F (neg_neg a)))).mpr hp
  obtain ⟨Gp, hGp⟩ := hp.exists_end 0 (by simpa using hp.pos)
  obtain ⟨Gm, hGm⟩ := hm.exists_end 0 (by simpa using hm.pos)
  simp only [zero_smul, add_zero] at hGp hGm
  obtain ⟨c, hc, hgap⟩ := exists_gap_frameHessian hM F hF (isCompact_Icc (a := -a) (b := a))
  obtain ⟨v, hv, hΛv⟩ := exists_solution_of_annihilates (A := movingHessian e F) (a := a) (c := c)
    (inner_movingHessian F) (eventually_norm_movingHessian_sub_le F hF)
    (exists_eigenBasis_movingHessian F) (tendsto_of_exp_rates hκ hKp hKm).1
    (tendsto_of_exp_rates hκ hKp hKm).2 (D' := B') (tendsto_of_exp_rates hκ hKp' hKm').1
    (tendsto_of_exp_rates hκ hKp' hKm').2 ha
    (fun t ht => congrArg (fun G => -(toCompletion ∘ₗ frameHessian e G)) (hFl t ht))
    (fun t ht => congrArg (fun G => -(toCompletion ∘ₗ frameHessian e G)) (hFr t ht))
    (fun t ht φ hφ =>
      toCompletion_eq_zero_of_movingHessian (hgap t ht c hc.ne' (abs_of_pos hc).le) hφ)
    hGp hGm hadj
    (fun w hw => isStrongPath_of_isWeakPath_frames hF ha hFl hFr hκ hp hm hK hKp hKm hw)
    (fun w hw => isStrongPath_of_isWeakPath_frames hF' ha hFl' hFr' hκ (show IsEndGap toCompletion
      (movingHessian e F' a) Bm μm from hm) hm' hK' hKp' hKm' hw)
    (Λ := Λ) hΛ
  obtain ⟨w, hw, hwv⟩ := exists_sections_eq_reversed_frames hF ha hFl hFr hK' hκ hKp' hKm' hm hp hv
  exact ⟨v, w, hv, hw, hwv, fun f => by simp only [hΛv, ← hwv]⟩

include hF ha hFl hFr hκ hp hm hK hKp hKm in
/-- **The annihilator of the damped equation**: a functional which kills the right hand sides is
the pairing with a decaying section without function part which, times the root of the density,
is orthogonal to the undamped operator on the decaying sections. -/
theorem exists_section_of_annihilates (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hGd : HasChainRule e F G)
    (hGc : ∀ g ∈ gaugeGroup M, ∀ t B, IsConnection B →
      G t (gaugeTransform e g B) = fun a x => star (g x) * G t B a x * g x)
    (hA : IsPathSolution e F G α β A) {d d' : ℝ → ℝ} (hd : ∀ t, HasDerivAt d (d' t) t)
    (hd'c : Continuous d') (hrate : ∀ t x, d' t ≤ d t * (pathVelocity e F t x).trace)
    (hdb : ∃ Q, ∀ t, |d t| ≤ Q)
    (hD : IsMovingOperator e F K fun u t => pathLinearization e F G A u t - (d t • (u t).1, 0))
    {K' : ℝ → End ℝ (PairFields e)}
    {B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hK' : IsZeroOrderPath isConnection_trivial K' B')
    (hadj : ∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫) (hBp : ∀ p q, ⟪Bp p, q⟫ = ⟪p, Bp q⟫)
    (hBm : ∀ p q, ⟪Bm p, q⟫ = ⟪p, Bm q⟫)
    {Λ : (ℝ →ᵇ Completion (PairFields e)) →ₗ[ℝ] ℝ}
    (hΛ : pathRightHandSides toCompletion (movingHessian e F) B ≤ LinearMap.ker Λ) :
    ∃ c : smoothPaths M, (c : PairPath M) ∈ sections e ∧
      (∀ t x, ((c : PairPath M) t).1 x = 0) ∧
      (∀ u ∈ sections e,
        ∫ t, ∫ z, pairInner (pathLinearization e F G A u t) (toPair (pathPairFields e F c t)) z
          ∂Manifold.frameVolume e.toFun = 0) ∧
      ∀ f, Λ f = ∫ t, ⟪f t, (smoothField e c t : Completion (PairFields e))⟫ := by
  obtain ⟨v, w, hv, hw, hwv, hΛw⟩ :=
    exists_reversed_section_of_annihilates hF ha hFl hFr hκ hp hm hK hKp hKm hM hK' hadj hBp hBm hΛ
  have hdamp := fun u (hu : u ∈ sections e) =>
    hD.integral_pairInner_eq_zero hF ha hFl hFr hK hadj hv hw hwv hu
  have h1 := path_fst_eq_zero_of_damped_orthogonal hF hGd hGc ha hFl hFr hA hd hd'c hrate hdb
    (toPair_pathPairFields_mem_sections hF hFl hFr hw) hdamp
  have hfst : ∀ t x, ((w : PairPath M) t).1 x = 0 := fun t x => by
    have h := h1 t x
    rw [show (toPair (pathPairFields e F w t)).1 x =
      rootDensity e (F t) x • ((w : PairPath M) t).1 x by
        rw [show pathPairFields e F w t = frameFields e (F t) (smoothField (F t) w t) from rfl,
          toPair_frameFields, toPair_smoothField]] at h
    exact (smul_eq_zero.1 h).resolve_left (rootDensity_pos e (F t) x).ne'
  refine ⟨w, hw, hfst, fun u hu => ?_, hΛw⟩
  refine (integral_congr_ae (ae_of_all _ fun t =>
    integral_congr_ae (ae_of_all _ fun z => ?_))).trans (hdamp u hu)
  simp [pairInner, h1 t z]

end FarTopology.InstantonClosed.Cylinder

end
