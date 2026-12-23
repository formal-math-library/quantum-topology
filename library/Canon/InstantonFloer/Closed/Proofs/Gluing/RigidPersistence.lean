/-
Rigid solutions persist along a family of frames.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingTermNear
import Canon.InstantonFloer.Closed.Proofs.Gluing.BasePathFamily
import Canon.InstantonFloer.Closed.Proofs.Gluing.CoefficientFieldMap
import Canon.InstantonFloer.Closed.Proofs.Gluing.EndWeightExponent
import Canon.InstantonFloer.Closed.Proofs.Gluing.FrameOrderInverse
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedCorrections
import Canon.InstantonFloer.Closed.Proofs.Gluing.RigidKernel
import Canon.InstantonFloer.Closed.Proofs.Gluing.SectionPoint
import Canon.InstantonFloer.Closed.Proofs.Gluing.SectionSolutionNear
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.CorrectedFamily

/-!
# Rigid solutions persist

Along a family of paths of frames at rest outside an interval let a solution at one parameter be
rigid for good data.  Read in the frames of a nearby parameter it solves the
equation up to a small error supported in the interval, and with a small growing weight the
linearised equation there is uniquely solvable in an order with one bound.  So a small correction
is a decaying section, and in temporal gauge it gives a solution nearby, which has no kernel.

* `FarTopology.InstantonClosed.exists_sections_near`: the small sections.
* `FarTopology.InstantonClosed.eventually_exists_rigidSolution_near`: the persistence.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- A weight that vanishes on an interval and grows linearly on both sides with a small slope. -/
theorem exists_windowWeight (S : ℝ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ δ : ℝ, 0 < δ →
    ∃ (φ d : ℝ → ℝ) (c : ℝ), (∀ t, HasDerivAt φ (d t) t) ∧ (∀ j, IsBddSmooth j d) ∧
      (∀ t, 0 ≤ φ t ∧ δ * |t| - c ≤ φ t ∧ |d t| ≤ D * δ) ∧ ∀ t, |t| < S → φ t = 0 := by
  obtain ⟨D, hD, hw⟩ := exists_weightExponent_end_bounds
  refine ⟨2 * D, by positivity, fun δ hδ => ?_⟩
  refine ⟨fun t => weightExponent (-δ) 0 (t + S) + weightExponent 0 δ (t - S),
    fun t => deriv (weightExponent (-δ) 0) (t + S) + deriv (weightExponent 0 δ) (t - S),
    δ * (|S| + 1), fun t => ((hw δ hδ.le (t + S)).1.1.comp_add_const t S).add
      ((hw δ hδ.le (t - S)).2.1.1.comp_sub_const t S),
    fun j => IsBddSmooth.add ?_ ((isBddSmooth_deriv_weightExponent 0 δ j).comp_sub_const S),
    fun t => ?_, fun t ht => ?_⟩
  · simpa only [sub_neg_eq_add] using (isBddSmooth_deriv_weightExponent (-δ) 0 j).comp_sub_const
      (-S)
  · obtain ⟨⟨-, h0, h1, h2, -⟩, -⟩ := hw δ hδ.le (t + S)
    obtain ⟨-, ⟨-, k0, k1, k2, -⟩, -⟩ := hw δ hδ.le (t - S)
    refine ⟨by linarith, ?_, (abs_add_le _ _).trans (by linarith)⟩
    rcases abs_choice t with h | h <;> rw [h] <;>
      nlinarith [le_abs_self S, neg_abs_le S]
  · obtain ⟨h0, h1⟩ := abs_lt.1 ht
    beta_reduce
    rw [((hw δ hδ.le (t + S)).1.2.2.2.2 (by linarith)).1,
      ((hw δ hδ.le (t - S)).2.1.2.2.2.2 (by linarith)).1, add_zero]

section Abstract

variable {X S : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **The lift of a weighted term.**  Where the derivatives of a field and the brackets at a path
are minus the lift of a term, less the slope of a weight they lift the term less that slope, with
the bound of the Lipschitz constant. -/
theorem exists_weightedLift (E : S →ₗ[ℝ] X) (hE : DenseRange E) (J : X →L[ℝ] X) (ι : S →ₗ[ℝ] X)
    (hJ : ∀ u, J (E u) = ι u) {Φ : ℝ → X → X} {Λ : ℝ → X →L[ℝ] X →L[ℝ] X}
    (hΦd : ∀ t, Differentiable ℝ (Φ t))
    (hDc : Continuous (Function.uncurry fun t => fderiv ℝ (Φ t))) (hΛc : Continuous Λ)
    {P : ℝ →ᵇ X} {r k : ℝ} (hk0 : 0 ≤ k) (hP : ‖P‖ + 1 ≤ r)
    (hlip : ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖Φ t x - Φ t y‖ ≤ k * ‖x - y‖ ∧ ‖Λ t x - Λ t y‖ ≤ k * ‖x - y‖)
    {K : ℝ → S → S} (hK : ∀ t u, fderiv ℝ (Φ t) (P t) (E u) + Λ t (P t) (E u) = -E (K t u))
    {B : ℝ →ᵇ (X →L[ℝ] X)} (hB : ∀ t u, B t (ι u) = ι (K t u))
    (W : ℝ →ᵇ (X →L[ℝ] X)) {d : ℝ → ℝ} (hW : ∀ t, W t = d t • ContinuousLinearMap.id ℝ X) :
    ∃ B' : ℝ →ᵇ (X →L[ℝ] X), ‖B'‖ ≤ k + k * r + ‖W‖ ∧ (∀ t y, J (B' t y) = (B - W) t (J y)) ∧
      ∀ t, B' t =
        fderiv ℝ (fun x => -Φ t x) (P t) + -Λ t (P t) - d t • ContinuousLinearMap.id ℝ X := by
  have hP1 : ∀ t, ‖P t‖ + 1 ≤ r := fun t =>
    le_trans (add_le_add (P.norm_coe_le_norm t) le_rfl) hP
  have hr : 0 ≤ r := le_trans (by positivity) hP
  have hb : ∀ t, ‖-(fderiv ℝ (Φ t) (P t) + Λ t (P t)) - W t‖ ≤ k + k * r + ‖W‖ := fun t => by
    refine (norm_sub_le _ _).trans (add_le_add ((norm_neg _).trans_le ((norm_add_le _ _).trans
      (add_le_add ?_ ?_))) (W.norm_coe_le_norm t))
    · refine ((hΦd t) (P t)).hasFDerivAt.le_of_lip' hk0 ?_
      filter_upwards [Metric.ball_mem_nhds (P t) one_pos] with x hx
      refine (hlip t x _ ?_ (by linarith [hP1 t])).1
      rw [Metric.mem_ball, dist_eq_norm] at hx
      linarith [norm_le_norm_add_norm_sub' x (P t), hP1 t]
    · have h := (hlip t (P t) 0 (by linarith [hP1 t]) (by simpa using hr)).2
      rw [map_zero, sub_zero, sub_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_left (by linarith [hP1 t]) hk0)
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _
    ((((hDc.comp (continuous_id.prodMk P.continuous))).add
      (hΛc.clm_apply P.continuous)).neg.sub W.continuous) _ hb,
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) hb,
    fun t y => ?_, fun t => ?_⟩
  · induction y using hE.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih u =>
      show J ((-(fderiv ℝ (Φ t) (P t) + Λ t (P t)) - W t) (E u)) = (B t - W t) (J (E u))
      simp [hJ, hB, hW]
      rw [add_comm, ← neg_add, ← map_add, hK, map_neg, neg_neg, hJ]
  · show -(fderiv ℝ (Φ t) (P t) + Λ t (P t)) - W t = _
    rw [show (fun x => -Φ t x) = -Φ t from rfl, fderiv_neg, neg_add, hW]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H}

/-- **One weighted correction** of an approximate solution of the equation of a field with further
brackets, from a solution operator of the linearised weighted equation. -/
theorem exists_weightedCorrection {Φ : ℝ → H → H} {Λ : ℝ → H →L[ℝ] H →L[ℝ] H}
    (hΦd : ∀ t, Differentiable ℝ (Φ t)) (hΦc : Continuous (Function.uncurry Φ))
    (hDc : Continuous (Function.uncurry fun t => fderiv ℝ (Φ t))) {c k r ρ : ℝ} (hc : 0 ≤ c)
    (hk : 0 ≤ k) (hρ : ρ ≤ 1) (hsmall : 2 * (c * (k * ρ)) ≤ 1)
    (hlip : ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖fderiv ℝ (Φ t) x - fderiv ℝ (Φ t) y‖ ≤ k * ‖x - y‖)
    {g : ℝ → H} {P a : ℝ →ᵇ H} (hP : ‖P‖ + 1 ≤ r)
    (hw : IsWeakPath i A 0 (fun t => g t + a t - -Φ t (P t)) P) {φ d : ℝ → ℝ}
    (hφ : ∀ t, HasDerivAt φ (d t) t) (hφ0 : ∀ t, 0 ≤ φ t) (ha : ∀ t, Real.exp (φ t) • a t = a t)
    {B : ℝ →ᵇ (H →L[ℝ] H)} (hB : ∀ t, B t =
      fderiv ℝ (fun x => -Φ t x) (P t) + -Λ t (P t) - d t • ContinuousLinearMap.id ℝ H)
    {S' : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)} (hS : ‖S'‖ ≤ c)
    (hiff : ∀ f v : ℝ →ᵇ H, IsWeakPath i A B f v ↔ v = S' f) (ha' : 2 * c * ‖a‖ ≤ ρ) :
    ∃ w v : ℝ →ᵇ H, (∀ t, v t = Real.exp (-φ t) • w t) ∧ ‖w‖ ≤ 2 * c * ‖a‖ ∧
      IsWeakPath i A 0 (fun t => g t - -Φ t (P t + v t) - -Λ t (P t) (v t))
        fun t => P t + v t := by
  obtain ⟨w, hw'⟩ := exists_correctedSolutions (Y := ℝ) (ι := Unit) (s := univ) (i := i) (A := A)
    (G := fun t x => -Φ t x) (fun t x => -Λ t x) (fun _ => g) (fun _ => P) (fun _ => a)
    (fun _ => φ) (fun _ => d) (fun _ => B) (fun _ => 0) hc hk hρ hsmall (fun _ _ => hw)
    (fun _ _ => hφ) (fun _ _ => hφ0) (fun _ _ => ha) (fun _ _ => hB) (fun t => (hΦd t).neg)
    hΦc.neg (by simp only [Function.uncurry_def, fderiv_fun_neg]; exact hDc.neg)
    (fun t x y hx hy => by
      rw [fderiv_fun_neg, fderiv_fun_neg, neg_sub_neg, norm_sub_rev]
      exact hlip t x y hx hy)
    (fun _ _ => hP)
    (fun _ _ f v hv => by
      rw [(hiff f v).1 hv]
      exact (S'.le_opNorm f).trans (mul_le_mul hS (le_add_of_nonneg_right (norm_nonneg _))
        (norm_nonneg _) hc))
    (fun _ _ f => ⟨S' f, (hiff f _).2 rfl, by simp⟩) (fun _ _ => ha')
  obtain ⟨hweak, -, hwb, -, -⟩ := hw' () (mem_univ _)
  refine ⟨w (), BoundedContinuousFunction.ofNormedAddCommGroup (fun t => Real.exp (-φ t) • w () t)
    ((Real.continuous_exp.comp (continuous_iff_continuousAt.2 fun t =>
      (hφ t).continuousAt).neg).smul (w ()).continuous) ‖w ()‖ fun t => ?_, fun t => rfl, hwb,
    hweak⟩
  rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (hφ0 t)))).trans ((w ()).norm_coe_le_norm t)

end Abstract

section Sections

variable {F : ℝ → OrientedFrame o} {P : PerturbationFamily e} {η : ℝ → P.Element}
  (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)

-- the fields of all orders on the completion unfold slowly
set_option maxHeartbeats 800000 in
/-- **A weighted correction is a small section**: in the third order a weighted path which solves
the equation near a path solving it outside an interval is that of a section with the weighted
bounds. -/
theorem exists_section_of_weightedCorrection {R : ℝ} (hFe : ∀ t, R ≤ |t| → F t = e)
    (hη : ∀ j, IsBddSmooth j η) {α β : Form M} {A : ℝ → Form M} (h : IsEndPath e α β A)
    (hα : IsConnection α) (hβ : IsConnection β)
    (heq : ∀ t, R + 1 ≤ |t| → ∀ a x,
      deriv (fun s => A s a x) t = pathField e F (fun r => P.gradient (η r)) t (A t) a x)
    {Φ : ℝ → Completion (PairFields e) → Completion (PairFields e)}
    {Λ : ℝ → Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hΦd : ∀ t, Differentiable ℝ (Φ t))
    (hΦ : ∀ t u, Φ t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed 3 u) =
      (solvableOperator_extendedHessianEnd isConnection_trivial).embed 3
        (movingTerm e F hF (fun r _ hb => P.isConnection_gradient (η r) hb) t u))
    (hΛ : ∀ t u v, Λ t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed 3 u)
        ((solvableOperator_extendedHessianEnd isConnection_trivial).embed 3 v) =
      (solvableOperator_extendedHessianEnd isConnection_trivial).embed 3
        (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
          (bracketMap u v - formPart (bracketMap u v))))
    {Cp : ℝ} (hCp : 0 ≤ Cp) (hpoint : ∀ (u : smoothPaths M) t x,
      ‖((u : PairPath M) t).1 x‖ ≤ Cp *
        ‖(solvableOperator_extendedHessianEnd isConnection_trivial).embed 3
          (pathPairFields e F u t)‖ ∧
      ∀ i, ‖e.deriv i ((u : PairPath M) t).1 x‖ ≤ Cp *
          ‖(solvableOperator_extendedHessianEnd isConnection_trivial).embed 3
            (pathPairFields e F u t)‖ ∧
        ‖((u : PairPath M) t).2 i x‖ ≤ Cp *
          ‖(solvableOperator_extendedHessianEnd isConnection_trivial).embed 3
            (pathPairFields e F u t)‖ ∧
        ∀ a, ‖e.deriv a (((u : PairPath M) t).2 i) x‖ ≤ Cp *
          ‖(solvableOperator_extendedHessianEnd isConnection_trivial).embed 3
            (pathPairFields e F u t)‖)
    {φ d : ℝ → ℝ} {δ c : ℝ} (hφ : ∀ t, HasDerivAt φ (d t) t) (hd : ∀ j, IsBddSmooth j d)
    (hδ : 0 < δ) (hφδ : ∀ t, δ * |t| - c ≤ φ t)
    {Pn v w : ℝ →ᵇ Completion (PairFields e)} {g : ℝ → Completion (PairFields e)}
    (hPn : ∀ t, Pn t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed 3
      (frameFields e (F t) (formField (F t) (A t) (h.1 t))))
    (hg : ∀ t, g t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed 3
      (formPart (frameHessian e (F t) (frameFields e (F t) (formField (F t) (A t) (h.1 t)))) -
        frameHessian e (F t) (frameFields e (F t) (formField (F t) (A t) (h.1 t)))))
    (hv : ∀ t, v t = Real.exp (-φ t) • w t)
    (hw : IsWeakPath toCompletion (movingOrderHessian e F 3) 0
      (fun t => g t - -Φ t (Pn t + v t) - -Λ t (Pn t) (v t)) fun t => Pn t + v t) :
    ∃ u ∈ sections e,
      (∀ t a x, deriv (fun r => A r a x) t -
          pathField e F (fun r => P.gradient (η r)) t (A t) a x +
        (pathLinearization e F (fun r => P.gradient (η r)) A u t).2 a x -
          (pathRemainder e F (fun r => P.gradient (η r)) t (A t) (u t)).2 a x = 0) ∧
      ∀ t x, ‖(u t).1 x‖ ≤ Cp * Real.exp |c| * ‖w‖ * Real.exp (-δ * |t|) ∧
        ∀ i, ‖e.deriv i (u t).1 x‖ ≤ Cp * Real.exp |c| * ‖w‖ * Real.exp (-δ * |t|) ∧
          ‖(u t).2 i x‖ ≤ Cp * Real.exp |c| * ‖w‖ := by
  set hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  have hl : ∀ t, t ≤ -R → F t = e := fun t ht => hFe t (le_abs.2 (Or.inr (by linarith)))
  have hr : ∀ t, R ≤ t → F t = e := fun t ht => hFe t (le_abs.2 (Or.inl ht))
  have hGc : ∀ t b, IsConnection b → IsConnection (P.gradient (η t) b) :=
    fun t _ hb => P.isConnection_gradient (η t) hb
  choose Ψ hΨc hΨb hΨv _ using fun j (hj : 2 ≤ j) => exists_coefficientMaps (e := e) hη hj
  obtain ⟨Φn, Λn, hn⟩ := exists_smooth_movingFieldMap F hF hGc (R := R)
    (fun t ht => (hl t ht).trans (hl (-R) le_rfl).symm)
    (fun t ht => (hr t ht).trans (hr R le_rfl).symm)
    (Ψ := fun j => if hj : 2 ≤ j then Function.uncurry (Ψ j hj) else 0)
    (fun j hj => by simp only [dif_pos hj]; exact hΨc j hj)
    (fun j hj l ρ' => by
      simp only [dif_pos hj]
      exact (hΨb j hj l ρ').imp fun C hC z hz => hC z.1 z.2 hz)
    (fun j hj t u => by simp only [dif_pos hj]; exact hΨv j hj t u)
  have h23 : 2 ≤ 3 := by norm_num
  have hΦeq : ∀ t x, Φn 3 (t, x) = Φ t x := fun t x => by
    induction x using (hT.denseRange_embed 3).induction_on with
    | hp =>
      exact isClosed_eq ((hn 3 h23).1.continuous.comp (continuous_const.prodMk continuous_id))
        (hΦd t).continuous
    | ih u => rw [(hn 3 h23).2.2.1, hΦ]
  have hΛeq : ∀ t x y, Λn 3 t x y = Λ t x y := fun t x y => by
    induction x using (hT.denseRange_embed 3).induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih u =>
      induction y using (hT.denseRange_embed 3).induction_on with
      | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
      | ih v => rw [(hn 3 h23).2.2.2.2.1, hΛ]
  have hexp : ∀ t, Real.exp (-φ t) ≤ Real.exp |c| * Real.exp (-δ * |t|) := fun t => by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [hφδ t, le_abs_self c])
  obtain ⟨u, hus, hup, hueq⟩ := exists_correctionSection hF hGc hl hr
    (fun j hj => (hn j hj).1) (fun j hj => (hn j hj).2.1) (fun j hj => (hn j hj).2.2.1)
    (fun j hj => (hn j hj).2.2.2.2.2.1) (fun j hj => (hn j hj).2.2.2.1)
    (fun j hj => (hn j hj).2.2.2.2.1) (fun j hj => (hn j hj).2.2.2.2.2.2) h hα hβ (r := R + 1)
    heq (le_refl 3) hφ hd hδ hφδ (u₀ := Pn + v) hPn hg (fun t => rfl)
    ⟨‖w‖, fun t => by
      rw [hv, norm_smul, Real.norm_eq_abs, Real.abs_exp, ← mul_assoc, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, one_mul]
      exact w.norm_coe_le_norm t⟩
    (by simpa only [hΦeq, hΛeq] using hw)
  refine ⟨u, hus, hueq, fun t x => ?_⟩
  obtain ⟨h1, h2⟩ := hpoint u t x
  have hsize : Cp * ‖hT.embed 3 (pathPairFields e F u t)‖ ≤
      Cp * Real.exp |c| * ‖w‖ * Real.exp (-δ * |t|) := by
    rw [hup t, hv, norm_smul, Real.norm_eq_abs, Real.abs_exp]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (hexp t) (w.norm_coe_le_norm t) (norm_nonneg _)
      (by positivity)) hCp).trans_eq (by ring)
  have hflat : Cp * Real.exp |c| * ‖w‖ * Real.exp (-δ * |t|) ≤ Cp * Real.exp |c| * ‖w‖ :=
    mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t]))
  exact ⟨h1.trans hsize, fun i =>
    ⟨(h2 i).1.trans hsize, ((h2 i).2.1.trans hsize).trans hflat⟩⟩

end Sections

variable (F : ℝ → ℝ → OrientedFrame o)
  (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b) {R : ℝ}
  (hFe : ∀ s t, R ≤ |t| → F s t = e)

include hF hFe

omit hF [MeasurableSpace M] [BorelSpace M] [T2Space M] [ConnectedSpace M] in
/-- A function continuous in parameter, time and point that rests with the frames is bounded near
a parameter, uniformly in the time and the point. -/
theorem exists_bound_near_of_rest {f : ℝ → ℝ → M → ℝ}
    (hf : Continuous fun p : (ℝ × ℝ) × M => f p.1.1 p.1.2 p.2)
    (hcongr : ∀ s t t', F s t = F s t' → f s t = f s t') (s₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝 s₀, ∀ t x, |f s t x| ≤ C := by
  obtain ⟨C, hC⟩ := (((isCompact_Icc (a := s₀ - 1) (b := s₀ + 1)).prod
    (isCompact_Icc (a := -|R|) (b := |R|))).prod
      (isCompact_univ (X := M))).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, Filter.mem_of_superset
    (Icc_mem_nhds (show s₀ - 1 < s₀ by linarith) (show s₀ < s₀ + 1 by linarith))
      fun s hs t x => ?_⟩
  have h : ∃ t' ∈ Icc (-|R|) |R|, F s t = F s t' := by
    by_cases ht : |t| ≤ |R|
    · exact ⟨t, abs_le.1 ht, rfl⟩
    · exact ⟨|R|, ⟨by linarith [abs_nonneg R], le_rfl⟩, by
        rw [hFe s t ((le_abs_self R).trans (not_le.1 ht).le),
          hFe s |R| ((le_abs_self R).trans (le_abs_self _))]⟩
  obtain ⟨t', ht', heq⟩ := h
  rw [hcongr s t t' heq]
  exact (hC ((s, t'), x) ⟨⟨hs, ht'⟩, mem_univ x⟩).trans (le_max_left _ _)

include hF in
omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [ConnectedSpace M] in
/-- Near a parameter the inverse roots of the densities and their derivatives along the first frame
have one bound. -/
theorem exists_densityBound_near (s₀ : ℝ) :
    ∃ K : ℝ, ∀ᶠ s in 𝓝 s₀, ∀ t x, |(rootDensity e (F s t) x)⁻¹| ≤ K ∧
      ∀ i, |Manifold.frameDeriv e.toFun i (fun y => (rootDensity e (F s t) y)⁻¹) x| ≤ K := by
  have hri := (contMDiff_rootDensity_family (fun z : ℝ × ℝ => F z.1 z.2) hF).inv₀
    fun p => (rootDensity_pos e _ p.2).ne'
  obtain ⟨Kr, hKr0, hKr⟩ := exists_bound_near_of_rest F hFe
    (f := fun s t x => (rootDensity e (F s t) x)⁻¹) hri.continuous
    (fun s t t' he => by simp only [he]) s₀
  have hKd := fun i : Fin 3 => exists_bound_near_of_rest F hFe
    (f := fun s t x => Manifold.frameDeriv e.toFun i (fun y => (rootDensity e (F s t) y)⁻¹) x)
    (SeibergWitten.contMDiff_frameDeriv_family e.isFrame i
      (F := fun q : ℝ × ℝ => fun y => (rootDensity e (F q.1 q.2) y)⁻¹) hri).continuous
    (fun s t t' he => by simp only [he]) s₀
  choose Kd hKd0 hKd using hKd
  refine ⟨Kr + ∑ i, Kd i, ?_⟩
  filter_upwards [hKr, eventually_all.2 hKd] with s hs hd t x
  exact ⟨(hs t x).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hKd0 i)),
    fun i => (hd i t x).trans ((Finset.single_le_sum (fun i _ => hKd0 i)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left hKr0))⟩

variable {P : PerturbationFamily e} {η : ℝ → P.Element} (hη : ∀ j, IsBddSmooth j η) {s₀ : ℝ}
  {α β : Form M} {A : ℝ → Form M} (h : IsEndPath e α β A)
  (hα : IsConnection α) (hβ : IsConnection β)
  (hsol : ∀ t a x, deriv (fun s => A s a x) t =
    pathField e (F s₀) (fun r => P.gradient (η r)) t (A t) a x)

include hη h hα hβ hsol

-- the fields and terms on the completion unfold slowly
set_option maxHeartbeats 1600000 in
/-- **The small sections.**  Near a parameter with a uniquely solvable linearised equation, for
terms continuous in the parameter, the equation has solutions near the path by sections with small
weighted bounds. -/
theorem exists_sections_near
    {B₀ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB₀ : IsZeroOrderPath isConnection_trivial (fun t => movingPathTerm P P (F s₀)
      (fun a b => isSmoothFamily_transition_family F hF s₀ a b) η (fun _ => 0) t (h.1 t)) B₀)
    (h₀ : ∀ g : ℝ →ᵇ Completion (PairFields e), ∃! v : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (Cylinder.movingHessian e (F s₀)) B₀ g v)
    (hR : 0 ≤ R) {π : P.Element} (hηπ : ∀ t, R < |t| → η t = π)
    (hterm : ∀ ε > 0, ∀ᶠ s in 𝓝 s₀, ∀ t (u : PairFields e),
      ‖movingPathTerm P P (F s) (fun a b => isSmoothFamily_transition_family F hF s a b) η
          (fun _ => 0) t (h.1 t) u -
        movingPathTerm P P (F s₀) (fun a b => isSmoothFamily_transition_family F hF s₀ a b) η
          (fun _ => 0) t (h.1 t) u‖ ≤ ε * ‖u‖) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε > 0, ∀ᶠ s in 𝓝 s₀, ∃ v ∈ sections e,
      (∀ t a x, deriv (fun r => A r a x) t -
          pathField e (F s) (fun r => P.gradient (η r)) t (A t) a x +
        (pathLinearization e (F s) (fun r => P.gradient (η r)) A v t).2 a x -
          (pathRemainder e (F s) (fun r => P.gradient (η r)) t (A t) (v t)).2 a x = 0) ∧
      ∀ t x, ‖(v t).1 x‖ ≤ ε * Real.exp (-δ * |t|) ∧
        ∀ i, ‖e.deriv i (v t).1 x‖ ≤ ε * Real.exp (-δ * |t|) ∧ ‖(v t).2 i x‖ ≤ ε := by
  have hFs : ∀ s a b, IsSmoothFamily fun t x => e.transition (F s t) x a b :=
    fun s a b => isSmoothFamily_transition_family F hF s a b
  have hl : ∀ s t, t ≤ -R → F s t = e := fun s t ht => hFe s t (le_abs.2 (Or.inr (by linarith)))
  have hr : ∀ s t, R ≤ t → F s t = e := fun s t ht => hFe s t (le_abs.2 (Or.inl ht))
  have hGc : ∀ t b, IsConnection b → IsConnection (P.gradient (η t) b) :=
    fun t _ hb => P.isConnection_gradient (η t) hb
  set hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  set Id := ContinuousLinearMap.id ℝ (Completion (PairFields e))
  obtain ⟨Φ, Λ, hΦd, hΦc, hDc, hΛc, hlip, hnear, hΦv, hΛv, hder⟩ :=
    exists_coefficientFamilyMaps P F hF hη (show 2 ≤ 3 by norm_num) (R := R)
      (fun s t ht => (hl s t ht).trans (hl s (-R) le_rfl).symm)
      (fun s t ht => (hr s t ht).trans (hr s R le_rfl).symm) s₀
  obtain ⟨Pn, a, hPn, hPt, hat, hsupp, hw⟩ := exists_basePathFamily F hF hFe
    (fun r => P.gradient (η r)) hGc h hα hβ hsol (show 2 ≤ 3 by norm_num) hΦc
    (fun r => (hlip r).imp fun k hk =>
      ⟨hk.1, hk.2.mono fun s hs t x y hx hy => (hs t x y hx hy).1⟩)
    (fun r ε hε => (hnear r ε hε).mono fun s hs t x hx => (hs t x hx).1) hΦv
  set r := ‖Pn s₀‖ + 2
  obtain ⟨k, hk0, hk⟩ := hlip r
  -- the terms of order zero
  have hB : ∀ s, ∃ B, IsZeroOrderPath isConnection_trivial (fun t => movingPathTerm P P (F s)
      (hFs s) η (fun _ => 0) t (h.1 t)) B := fun s => by
    obtain ⟨B, _, _, _, hB, -⟩ := exists_movingPath_of_ends P P (F s) (hFs s) η (fun _ => 0) hR
      (hFe s) hη (fun j => isBddSmooth_const _ j) (π := π) hηπ (fun _ _ => rfl) hα hβ h.1 h.2.1
      h.2.2.1 h.2.2.2
    exact ⟨B, hB⟩
  choose Bz hBz using hB
  have hBt : Tendsto Bz (𝓝 s₀) (𝓝 B₀) := Metric.tendsto_nhds.2 fun ε hε =>
    (hterm (ε / 2) (half_pos hε)).mono fun s hs => by
      rw [dist_eq_norm]
      refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).2 fun t =>
        norm_le_of_forall_coe (half_pos hε).le fun u => ?_) (half_lt_self hε)
      rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, sub_apply, (hBz s).apply_coe,
        hB₀.apply_coe, ← Completion.coe_sub, Completion.norm_coe]
      exact hs t u
  -- a small weight keeps the equation solvable
  obtain ⟨K, hK0, hK⟩ := exists_solutionOperators_frameFamily F hF (s₀ := s₀) (R := R)
    (fun s t ht => (hr s t ht).trans (hr s₀ R le_rfl).symm)
    (fun s t ht => (hl s t ht).trans (hl s₀ (-R) le_rfl).symm) (ι := Unit) (l := pure ())
    (r := fun _ => s₀) tendsto_const_nhds h₀ (B := fun _ => B₀) tendsto_const_nhds
  obtain ⟨G₀, hG₀K, hG₀⟩ := Filter.eventually_pure.1 hK
  obtain ⟨D, hD, hweight⟩ := exists_windowWeight (|R| + 1)
  set δ := 1 / (2 * (D * K + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨φ, d, cφ, hφ, hd, hφb, hφ0⟩ := hweight δ hδ
  let w₀ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)) :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun t => d t • Id)
      ((hd 0).continuous.smul continuous_const) (D * δ) fun t => by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)).trans
          ((mul_one _).trans_le (hφb t).2.2)
  have hw₀ : ‖(B₀ - w₀) - B₀‖ * ‖G₀‖ ≤ 1 / 2 := by
    rw [sub_sub_cancel_left, norm_neg]
    refine (mul_le_mul ((BoundedContinuousFunction.norm_le (by positivity)).2 fun t =>
      (hφb t).2.2.trans' (le_of_eq_of_le (show ‖w₀ t‖ = ‖d t • Id‖ from rfl) (by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le))) hG₀K
      (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_right_comm, mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  obtain ⟨G₁, -, hG₁⟩ := exists_solutionOperator_of_near hG₀ hw₀
  have h₁ : ∀ g : ℝ →ᵇ Completion (PairFields e), ∃! v : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (Cylinder.movingHessian e (F s₀)) (B₀ - w₀) g v := fun g =>
    ⟨G₁ g, (hG₁ g _).2 rfl, fun v hv => (hG₁ g v).1 hv⟩
  -- the lifts of the terms
  have hgood : ∀ᶠ s in 𝓝 s₀, ‖Pn s‖ + 1 ≤ r ∧ ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖Φ s t x - Φ s t y‖ ≤ k * ‖x - y‖ ∧
        ‖fderiv ℝ (Φ s t) x - fderiv ℝ (Φ s t) y‖ ≤ k * ‖x - y‖ ∧
        ‖Λ s t x - Λ s t y‖ ≤ k * ‖x - y‖ :=
    ((hPt.norm.eventually (eventually_le_nhds (lt_add_one ‖Pn s₀‖))).mono fun s hs =>
      show ‖Pn s‖ + 1 ≤ r by linarith).and hk
  have hlift : ∀ s, ∃ B' B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∀ t y, (hT.inclusion ^ 3) (B' t y) = B t ((hT.inclusion ^ 3) y)) ∧
      ((‖Pn s‖ + 1 ≤ r ∧ ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
          ‖Φ s t x - Φ s t y‖ ≤ k * ‖x - y‖ ∧
            ‖fderiv ℝ (Φ s t) x - fderiv ℝ (Φ s t) y‖ ≤ k * ‖x - y‖ ∧
            ‖Λ s t x - Λ s t y‖ ≤ k * ‖x - y‖) →
        B = Bz s - w₀ ∧ ‖B'‖ ≤ k + k * r + ‖w₀‖ ∧
          ∀ t, B' t = fderiv ℝ (fun x => -Φ s t x) (Pn s t) + -Λ s t (Pn s t) - d t • Id) := by
    intro s
    by_cases hs : ‖Pn s‖ + 1 ≤ r ∧ ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
        ‖Φ s t x - Φ s t y‖ ≤ k * ‖x - y‖ ∧
          ‖fderiv ℝ (Φ s t) x - fderiv ℝ (Φ s t) y‖ ≤ k * ‖x - y‖ ∧
          ‖Λ s t x - Λ s t y‖ ≤ k * ‖x - y‖
    swap
    · exact ⟨0, 0, fun t y => by simp, fun h => absurd h hs⟩
    obtain ⟨B', h1, h2, h3⟩ := exists_weightedLift (hT.embed 3) (hT.denseRange_embed 3)
      (hT.inclusion ^ 3) toCompletion (inclusion_pow_embed_self hT 3) (hΦd s) (hDc s) (hΛc s)
      (P := Pn s) hk0 hs.1 (fun t x y hx hy => ⟨(hs.2 t x y hx hy).1, (hs.2 t x y hx hy).2.2⟩)
      (K := fun t => ⇑(movingPathTerm P P (F s) (hFs s) η (fun _ => 0) t (h.1 t)))
      (fun t u => by rw [hPn, hder s t (h.1 t) u, map_neg])
      (fun t u => (hBz s).apply_coe t u) w₀ (d := d) (fun t => rfl)
    exact ⟨B', Bz s - w₀, h2, fun _ => ⟨rfl, h1, h3⟩⟩
  choose B' B hrel hB' using hlift
  have hBlim : Tendsto B (𝓝 s₀) (𝓝 (B₀ - w₀)) :=
    (hBt.sub_const w₀).congr' (hgood.mono fun s hs => (hB' s hs).1.symm)
  have hrel' : ∀ s t y, ((trivialScale e).inclusion ^ (2 + 1)) (B' s t y) =
      B s t (((trivialScale e).inclusion ^ (2 + 1)) y) := hrel
  have hp1 : ∀ s t, R ≤ t → F s t = F s₀ R :=
    fun s t ht => (hr s t ht).trans (hr s₀ R le_rfl).symm
  have hp2 : ∀ s t, t ≤ -R → F s t = F s₀ (-R) :=
    fun s t ht => (hl s t ht).trans (hl s₀ (-R) le_rfl).symm
  have hβ' : ∀ᶠ s in 𝓝 s₀, ‖B' s‖ ≤ k + k * r + ‖w₀‖ := hgood.mono fun s hs => (hB' s hs).2.1
  -- the arguments are given in full: finding them by unification unfolds the completion
  obtain ⟨C₁, hinv⟩ := @exists_orderInverse_frameFamily M _ _ _ _ _ _ _ o e F hF s₀ R hp1 hp2 ℝ
    (𝓝 s₀) (fun s => s) tendsto_id (B₀ - w₀) h₁ B B' hBlim 2 hrel' _ hβ'
  set c := max C₁ 0
  set ρ := min 1 (1 / (2 * (c * k + 1)))
  have hρ : 0 < ρ := lt_min one_pos (by positivity)
  have hρk : 2 * (c * (k * ρ)) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) (1 / (2 * (c * k + 1))))
      (mul_nonneg (le_max_right C₁ 0) hk0)
    rw [mul_one_div] at h1
    have h2 : c * k / (2 * (c * k + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      linarith
    linarith
  obtain ⟨Kr, hKr⟩ := exists_densityBound_near F hF hFe s₀
  obtain ⟨Cp, hCp, hpoint⟩ := exists_norm_le_embed_pathPairFields_of_bound e (le_refl 3) Kr
  refine ⟨δ, hδ, fun ε hε => ?_⟩
  set E₁ := Cp * Real.exp |cφ| * (2 * c)
  have hsmall : ∀ᶠ s in 𝓝 s₀, 2 * c * ‖a s‖ ≤ ρ ∧ E₁ * ‖a s‖ ≤ ε := by
    have h0 := hat.norm
    rw [norm_zero] at h0
    have h1 := h0.const_mul (2 * c)
    have h2 := h0.const_mul E₁
    rw [mul_zero] at h1 h2
    exact (h1.eventually (eventually_le_nhds hρ)).and (h2.eventually (eventually_le_nhds hε))
  filter_upwards [hgood, hinv, hsmall, hKr] with s hs ⟨S', hS, hiff⟩ ⟨ha1, ha2⟩ hsK
  obtain ⟨-, -, hB'v⟩ := hB' s hs
  obtain ⟨w, v, hv, hwb, hweak⟩ := exists_weightedCorrection (Λ := Λ s) (hΦd s) (hΦc s) (hDc s)
    (le_max_right C₁ 0) hk0 (min_le_left _ _) hρk (fun t x y hx hy => (hs.2 t x y hx hy).2.1)
    hs.1 (hw s) hφ (fun t => (hφb t).1)
    (fun t => by
      rcases le_or_gt |t| R with ht | ht
      · rw [hφ0 t (by linarith [le_abs_self R]), Real.exp_zero, one_smul]
      · rw [hsupp s t ht, smul_zero])
    hB'v (hS.trans (le_max_left C₁ 0)) hiff ha1
  obtain ⟨u, hu, heq, hub⟩ := exists_section_of_weightedCorrection (hFs s) (hFe s) hη h hα hβ
    (fun t ht a x => by
      rw [hsol t a x]
      refine congrFun (congrFun (pathField_congr ?_ rfl (A t)) a) x
      filter_upwards [continuous_abs.continuousAt.eventually_const_lt
        (show R < |t| by linarith)] with τ hτ
      rw [hFe s₀ τ hτ.le, hFe s τ hτ.le])
    (hΦd s) (hΦv s) (hΛv s) hCp (hpoint (F s) (hFs s) hsK) hφ hd hδ (fun t => (hφb t).2.1)
    (hPn s) (fun t => rfl) hv hweak
  have hC : Cp * Real.exp |cφ| * ‖w‖ ≤ ε :=
    ((mul_le_mul_of_nonneg_left hwb (by positivity)).trans_eq (by simp only [E₁]; ring)).trans ha2
  exact ⟨u, hu, heq, fun t x => ⟨(hub t x).1.trans (mul_le_mul_of_nonneg_right hC
      (Real.exp_pos _).le),
    fun i => ⟨((hub t x).2 i).1.trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le),
      ((hub t x).2 i).2.trans hC⟩⟩⟩

omit hη h hα hβ hsol

variable {π : P.Element} {f : Form M → ℝ} {ρ : ℝ → P.Element}

-- the rigid solutions and the sections unfold slowly
set_option maxHeartbeats 400000 in
/-- **Rigid solutions of good data persist** along a family of frames. -/
theorem eventually_exists_rigidSolution_near (hR : 0 ≤ R) {δ : ℝ} (hδ : IsShift P π δ)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsSmall P π)
    (hadd : ∀ A A' C (n : ℤ), IsPath A A' C →
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 n →
        (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
    (hρ : ContDiff ℝ ∞ ρ) (hρ0 : ∀ t, R ≤ |t| → ρ t = 0) (d : OrientationData P π)
    (hgood : IsGoodPath P π f (F s₀) fun t => P.gradient (π + ρ t))
    (a b : IrreducibleCriticalClass P π) :
    ∀ u₀ ∈ rigidSolutions (F s₀) (fun t => P.gradient (π + ρ t)) d a b, ∀ ε > 0,
      ∀ᶠ s in 𝓝 s₀, ∃ u ∈ rigidSolutions (F s) (fun t => P.gradient (π + ρ t)) d a b,
        ∀ t i x, ‖u t i x - u₀ t i x‖ ≤ ε := by
  rintro u₀ hu₀ ε hε
  obtain ⟨g₀, hg₀, hsol, hker⟩ := id hu₀
  set α := d.rep a
  set β := gaugeTransform e g₀ (d.rep b)
  have hα : IsConnection α := (mem_criticalSet_rep d a).1
  have hβ : IsConnection β :=
    (gaugeTransform_mem_criticalSet P π hg₀ (mem_criticalSet_rep d b)).1
  have hη := isBddSmooth_add_coefficient π hρ hρ0
  have hηπ : ∀ t, R < |t| → π + ρ t = π := fun t ht => by rw [hρ0 t ht.le, add_zero]
  have h : IsEndPath e α β u₀ := ⟨hsol.1, hsol.2.1, hsol.2.2.2.1, hsol.2.2.2.2⟩
  have hpath : IsBddPairPath e fun t => ((0 : M → ℍ[ℝ]), u₀ t) := by
    simpa using isBddPairPath_sub_of_ends h.1 h.2.1 h.2.2.1 h.2.2.2 hα hβ
      (isConnection_trivial (M := M))
  obtain ⟨L, hL⟩ := hpath.exists_bound 0 []
  obtain ⟨N, hN⟩ := (hη 0).exists_bound
  have hterm := fun η₁ (h1 : (0 : ℝ) < η₁) => eventually_norm_movingPathTerm_sub_le (e' := e) P P
    F hF (fun s t ht => (hFe s t (le_abs.2 (Or.inr (by linarith)))).trans
      (hFe s (-R) (by rw [abs_neg]; exact le_abs_self R)).symm)
    (fun s t ht => (hFe s t (le_abs.2 (Or.inl ht))).trans (hFe s R (le_abs_self R)).symm)
    (η' := fun _ => (0 : P.Element)) (N := N) (fun t => by simpa using hN t) hsol.1
    (fun t i x => (hL t x).2 i) s₀ h1
  obtain ⟨r₁, hr₁, hrig⟩ := exists_radius_eventually_kernel_eq_zero hR hδ hM hπ hadd hρ hρ0 hF hFe
    hgood hu₀
  obtain ⟨B₀, hB₀, h₀⟩ := exists_movingPath_existsUnique hR hδ hM hπ hadd hρ hρ0
    (fun a b => isSmoothFamily_transition_family F hF s₀ a b) (hFe s₀) hgood hu₀ hsol.1
  obtain ⟨δ', hδ', hsec⟩ := exists_sections_near F hF hFe hη h hα hβ hsol.2.2.1 hB₀ h₀ hR hηπ
    fun η₁ h1 => by
      obtain ⟨ρ₁, hρ₁, hs⟩ := hterm η₁ h1
      exact hs.mono fun s hs t w => hs t (hsol.1 t) (fun i x => by simpa using hρ₁.le) w
  have hΛ := fun p : Fin 3 × Fin 3 => exists_bound_near_of_rest F hFe
    (f := fun s t x => e.transition (F s t) x p.1 p.2) (hF p.1 p.2).continuous
    (fun s t t' he => by simp only [he]) s₀
  choose Λ₁ hΛ0 hΛ₁ using hΛ
  obtain ⟨C, hC, hsolve⟩ := exists_isPathSolution_near_of_section e hδ' L (∑ p, Λ₁ p)
  set ε₁ := min 1 (min ε r₁ / (C + 1))
  have hε₁ : 0 < ε₁ := lt_min one_pos (div_pos (lt_min hε hr₁) (by positivity))
  have hCε : C * ε₁ ≤ min ε r₁ := by
    refine (mul_le_mul (le_add_of_nonneg_right zero_le_one) (min_le_right _ _) hε₁.le
      (by positivity)).trans_eq ?_
    field_simp
  filter_upwards [hrig, hsec ε₁ hε₁, eventually_all.2 hΛ₁] with s hs ⟨v, hv, heq, hvb⟩ hsΛ
  obtain ⟨g, hg, u, hu, hub⟩ := hsolve (F s) (fun t => P.gradient (π + ρ t)) R
    (fun a b => isSmoothFamily_transition_family F hF s a b) (hFe s)
    (fun t a b x => (hsΛ (a, b) t x).trans
      (Finset.single_le_sum (fun p _ => hΛ0 p) (Finset.mem_univ (a, b))))
    (fun g hg t B hB => P.gradient_gaugeTransform (π + ρ t) hg hB) α β hα hβ u₀ h.1
    h.2.1 h.2.2.1 h.2.2.2 (fun t i x => (hL t x).2 i) v hv heq ε₁ (min_le_left _ _)
    (fun t x => (hvb t x).1) (fun t i x => ((hvb t x).2 i).1) (fun t i x => ((hvb t x).2 i).2)
  rw [← gaugeTransform_mul e hg₀ hg] at hu
  have hgg := mul_mem_gaugeGroup hg₀ hg
  refine ⟨u, ⟨_, hgg, hu, hs _ hgg u hu fun t i x => ?_⟩, fun t i x => ?_⟩
  exacts [(hub t i x).trans (hCε.trans (min_le_right _ _)),
    (hub t i x).trans (hCε.trans (min_le_left _ _))]

end FarTopology.InstantonClosed

end
