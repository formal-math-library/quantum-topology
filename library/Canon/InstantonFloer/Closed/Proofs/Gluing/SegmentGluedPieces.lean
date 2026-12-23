/-
The fields along a segment of two coefficients as data for gluing with a parameter.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedFieldsParameter
import Canon.InstantonFloer.Closed.Proofs.Gluing.HomotopyFieldData
import Canon.InstantonFloer.Closed.Proofs.Gluing.ParameterSections
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentExceptionalPiece
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentFieldMaps

/-!
# The pieces of gluing along a segment

Along fixed frames at rest outside an interval let gradients depend on a parameter and be those of
a perturbation there.  Maps with the values of the field are then at rest far out, do not depend
on the parameter there and have one Lipschitz constant on balls; a trajectory is a piece of them
with a line of kernel and a solution without kernel with the parameter one with a unique bordered
solution.

## Main results

* `FarTopology.InstantonClosed.eq_of_segment_values`: the maps far out.
* `FarTopology.InstantonClosed.exists_lipschitz_segmentMaps`: their regularity.
* `FarTopology.InstantonClosed.isWeakPath_segmentTrajectory`: the trajectory.
* `FarTopology.InstantonClosed.exists_segmentSolutionPiece`: the solution.
* `FarTopology.InstantonClosed.exists_segmentCorrection_decay`: the decay of the forms.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

section Calculus

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **One Lipschitz constant on balls** for maps of the time, the parameter and the position and
for a bounded path of bilinear maps. -/
theorem exists_lipschitz_segmentMaps {Φ : ℝ × (ℝ × X) → X} (hΦ : IsTimeMap Φ)
    {Λ : ℝ → X →L[ℝ] X →L[ℝ] X} (hΛ : IsBddSmooth 0 Λ) :
    (∀ t, Differentiable ℝ fun p => Φ (t, p)) ∧
      Continuous (Function.uncurry fun t => fderiv ℝ fun p => Φ (t, p)) ∧
      ∀ r, ∃ k, 0 ≤ k ∧ ∀ t (x y : ℝ × X), ‖x‖ ≤ r → ‖y‖ ≤ r →
        ‖Φ (t, x) - Φ (t, y)‖ ≤ k * ‖x - y‖ ∧
          ‖fderiv ℝ (fun p => Φ (t, p)) x - fderiv ℝ (fun p => Φ (t, p)) y‖ ≤ k * ‖x - y‖ ∧
          ‖Λ t x.2 - Λ t y.2‖ ≤ k * ‖x.2 - y.2‖ := by
  obtain ⟨hd, hD⟩ := differentiable_of_uncurry (Ψ := fun t p => Φ (t, p)) hΦ.contDiff
  refine ⟨hd, hD, fun r => ?_⟩
  obtain ⟨c, hcl⟩ := exists_lipschitz_of_bound_uncurry (Ψ := fun t p => Φ (t, p)) hΦ.contDiff
    (fun l R => (hΦ.bound l R).imp fun C hC t y hy => hC (t, y) hy) r
  obtain ⟨C, hC⟩ := hΛ.exists_bound
  refine ⟨max |c| C, (abs_nonneg c).trans (le_max_left _ _), fun t x y hx hy => ?_⟩
  obtain ⟨h1, h2⟩ := hcl t x y hx hy
  refine ⟨h1.trans (mul_le_mul_of_nonneg_right ((le_abs_self c).trans (le_max_left _ _))
      (norm_nonneg _)),
    h2.trans (mul_le_mul_of_nonneg_right ((le_abs_self c).trans (le_max_left _ _))
      (norm_nonneg _)), ?_⟩
  rw [← map_sub]
  exact ((Λ t).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((hC t).trans (le_max_right _ _)) (norm_nonneg _))

/-- The partial derivatives of a map of the parameter and the position. -/
theorem fderiv_slice_parts {Φ : ℝ × (ℝ × X) → X} (hΦ : Differentiable ℝ Φ) (t r : ℝ) (x : X) :
    (fderiv ℝ (fun p => Φ (t, p)) (r, x)).comp (ContinuousLinearMap.inr ℝ ℝ X) =
        fderiv ℝ (fun y => Φ (t, (r, y))) x ∧
      fderiv ℝ (fun p => Φ (t, p)) (r, x) (1, 0) = fderiv ℝ Φ (t, (r, x)) (0, (1, 0)) := by
  have h1 := (hΦ (t, (r, x))).hasFDerivAt.comp (r, x) (hasFDerivAt_prodMk_right t (r, x))
  have h2 := h1.comp x (hasFDerivAt_prodMk_right r x)
  simp only [Function.comp_def] at h1 h2
  rw [h1.fderiv, h2.fderiv]
  exact ⟨rfl, rfl⟩

end Calculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'}
  {F : ℝ → OrientedFrame o} (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
  {G : ℝ → ℝ → Form M → Form M} (hG : ∀ r t b, IsConnection b → IsConnection (G r t b)) {R : ℝ}
  (hFe : ∀ t, R ≤ |t| → F t = e) (hGπ : ∀ r t, R ≤ |t| → G r t = P.gradient π) {n : ℕ}
  {Φ : ℝ × (ℝ × Completion (PairFields e)) → Completion (PairFields e)}
  (hΦv : ∀ t r u, Φ (t, (r, (trivialScale e).embed n u)) =
    (trivialScale e).embed n (movingTerm e F hF (hG r) t u))

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
include hFe in
/-- Frames which rest outside an interval have no drift past it. -/
theorem driftTerm_eq_zero_of_rest {t : ℝ} (ht : R < |t|) : driftTerm e F t = 0 :=
  driftTerm_eq_zero F ((continuous_abs.continuousAt.eventually (lt_mem_nhds ht)).mono
    fun s hs => (hFe s hs.le).trans (hFe t ht.le).symm)

omit [T2Space M] [CompactSpace M] in
include hFe hGπ in
/-- Outside the interval the moving gradient is that of the perturbation. -/
theorem pathGradient_eq_of_rest (r : ℝ) {t : ℝ} (ht : R ≤ |t|) :
    pathGradient e F (G r) t = P.gradient π := by
  funext A a x
  simp [pathGradient, hFe t ht, transition_self_eq_one, matForm_one, hGπ r t ht]

include hFe hGπ hΦv in
/-- **Maps with the values of the field along a segment are at rest far out** and do not depend on
the parameter there. -/
theorem eq_of_segment_values (hΦc : Continuous Φ) {s t : ℝ} (hs : R < |s|) (ht : R < |t|)
    (r r' : ℝ) (x : Completion (PairFields e)) : Φ (s, (r, x)) = Φ (t, (r', x)) := by
  induction x using ((trivialScale e).denseRange_embed n).induction_on with
  | hp => exact isClosed_eq (hΦc.comp (by fun_prop)) (hΦc.comp (by fun_prop))
  | ih u =>
    rw [hΦv, hΦv, movingTerm_congr hF hF (hG r) (hG r')
      ((driftTerm_eq_zero_of_rest hFe hs).trans (driftTerm_eq_zero_of_rest hFe ht).symm)
      ((hFe s hs.le).trans (hFe t ht.le).symm)
      ((hGπ r s hs.le).trans (hGπ r' t ht.le).symm)]

include hFe hGπ hΦv in
/-- **A trajectory of the perturbation solves the equation of the field far out** in every
order. -/
theorem isWeakPath_segmentTrajectory {c : ℝ} (hc : R < |c|) {α β : Form M} {L : ℝ → Form M}
    (hL : IsFlowLine P π α β L) (r : ℝ) :
    IsWeakPath toCompletion (fun _ => movingOrderHessian e F n c) 0
      (fun t => (trivialScale e).embed n
          (formPart (extendedHessianEnd isConnection_trivial (formField e (L t) (hL.1 t))) -
            extendedHessianEnd isConnection_trivial (formField e (L t) (hL.1 t))) -
        -Φ (c, (r, (trivialScale e).embed n (formField e (L t) (hL.1 t)))))
      fun t => (trivialScale e).embed n (formField e (L t) (hL.1 t)) := by
  have hFc : F c = e := hFe c hc.le
  have h := isWeakPath_constantPiece (G := fun t => G r t) hF (fun t => hG r t) (driftTerm_eq_zero_of_rest hFe hc) hFc
    hL.1 hL.2.1 (fun t a x => by
      rw [hL.2.2.1 t a x, vectorField, pathGradient_eq_of_rest hFe hGπ r hc.le])
    n (Φ := fun y => Φ (c, (r, y))) (hΦv c r)
  simp only [frameHessian_self, frameFields_self] at h
  simpa only [movingOrderHessian, hFc, frameHessian_self] using h

variable [ConnectedSpace M]

-- the fields on the completions unfold slowly
set_option maxHeartbeats 800000 in
omit hΦv hGπ in
include hFe in
/-- **A solution without kernel with the parameter as a piece**: with the column of the parameter
its linearised equation is uniquely solvable in the order, by a bounded operator. -/
theorem exists_segmentSolutionPiece (hR : 0 ≤ R) {σ : ℝ × ℝ → P.Element} (hσ : ContDiff ℝ ∞ σ)
    (hσR : ∀ r t, R ≤ |t| → σ (r, t) = π) {σ' : ℝ × ℝ → P'.Element} (hσ' : ContDiff ℝ ∞ σ')
    (hσ'R : ∀ r t, R ≤ |t| → σ' (r, t) = 0)
    (hGσ : ∀ r t B, IsConnection B → G r t B = P.gradient (σ (r, t)) B +
      matForm (cofactorField e' e) (P'.gradient (σ' (r, t)) (matForm (e.transition e') B)))
    (hΦ : Differentiable ℝ Φ)
    {Λ : ℝ → Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hdΦ : ∀ t r {A : Form M} (hA : IsConnection A) (v : PairFields e),
      fderiv ℝ (fun x => Φ (t, (r, x)))
          ((trivialScale e).embed n (frameFields e (F t) (formField (F t) A hA)))
          ((trivialScale e).embed n v) +
        Λ t ((trivialScale e).embed n (frameFields e (F t) (formField (F t) A hA)))
          ((trivialScale e).embed n v) =
      (trivialScale e).embed n
        (-movingPathTerm P P' F hF (fun s => σ (r, s)) (fun s => σ' (r, s)) t hA v))
    (hcolΦ : ∀ t r {A : Form M} (hA : IsConnection A), ∃ hY : IsConnection (fun a x =>
        deriv (fun q => pathField e F (G q) t A a x) r),
      fderiv ℝ Φ (t, (r, (trivialScale e).embed n (frameFields e (F t) (formField (F t) A hA))))
          (0, (1, 0)) =
        (trivialScale e).embed n (frameFields e (F t) (formField (F t) _ hY)))
    {δ : ℝ} (hδ : IsShift P π δ) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) {α β : Form M}
    (hα : α ∈ criticalSet P π ∧ IsIrreducible e α) (hβ : β ∈ criticalSet P π ∧ IsIrreducible e β)
    {r₀ : ℝ} {B : ℝ → Form M} (hB : IsPathSolution e F (G r₀) α β B)
    (hreg : ∀ w ∈ sections e, ∃ τ : ℝ, ∃ u ∈ sections e, ∀ t,
      (parametrisedLinearization e (fun _ => F) G r₀ B τ u t).2 = (w t).2)
    (hker : ∀ τ, ∀ u ∈ sections e,
      parametrisedLinearization e (fun _ => F) G r₀ B τ u = 0 → τ = 0 ∧ u = 0)
    {p : ℝ → Completion (PairFields e)}
    (hp : ∀ t, p t = (trivialScale e).embed n (frameFields e (F t) (formField (F t) (B t) (hB.1 t))))
    (B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
    (col : ℝ →ᵇ Completion (PairFields e))
    (hB' : ∀ t, B' t = -((fderiv ℝ (fun q => Φ (t, q)) (r₀, p t)).comp
      (ContinuousLinearMap.inr ℝ ℝ (Completion (PairFields e))) + Λ t (p t)))
    (hcol : ∀ t, col t = fderiv ℝ (fun q => Φ (t, q)) (r₀, p t) (1, 0)) :
    ∃ R : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] ℝ × (ℝ →ᵇ Completion (PairFields e)),
      ∀ f (z : ℝ × (ℝ →ᵇ Completion (PairFields e))),
        IsWeakPath toCompletion (movingOrderHessian e F n) B' (fun t => f t + z.1 • col t) z.2 ↔
          z = R f := by
  have hbd : IsBddPairPath e fun t => (0, B t) := by
    simpa using isBddPairPath_sub_of_ends hB.1 hB.2.1 hB.2.2.2.1 hB.2.2.2.2 hα.1.1 hβ.1.1
      isConnection_trivial
  have hcs :=
    parameterColumn_twoSegment_mem_sections hF hσ hσR hσ' hσ'R hGσ hR hFe r₀ hB.1 hbd
  let cs : smoothPaths M := ⟨_, ⟨⟨hcs.1, hcs.2.1⟩, hcs.2.2.1⟩⟩
  have hcs' : (cs : PairPath M) = parameterColumn e (fun _ => F) G r₀ B := rfl
  have hparts := fun t => fderiv_slice_parts hΦ t r₀ (p t)
  have hBv : ∀ t (v : PairFields e), B' t ((trivialScale e).embed n v) = (trivialScale e).embed n
      (movingPathTerm P P' F hF (fun t => σ (r₀, t)) (fun t => σ' (r₀, t)) t (hB.1 t) v) := by
    intro t v
    rw [hB' t, (hparts t).1, hp, neg_apply, add_apply, hdΦ t r₀ (hB.1 t) v, map_neg, neg_neg]
  have hcv : ∀ t, (-col) t = (trivialScale e).embed n (pathPairFields e F cs t) := by
    intro t
    obtain ⟨hY, hc⟩ := hcolΦ t r₀ (hB.1 t)
    rw [BoundedContinuousFunction.coe_neg, Pi.neg_apply, hcol t, (hparts t).2, hp, hc,
      ← map_neg]
    refine congrArg ((trivialScale e).embed n) ?_
    show _ = frameFields e (F t) (smoothField (F t) cs t)
    rw [← map_neg]
    refine congrArg (frameFields e (F t)) (toPair_injective ?_)
    rw [map_neg, toPair_formField, toPair_smoothField, hcs']
    rfl
  obtain ⟨S, hS⟩ := exists_twoSegmentExceptionalPiece hF hσ hσR hσ' hσ'R hGσ hR hFe hδ hα hβ hM hB
    hreg hker hcs' hBv hcv
  refine ⟨S, fun f z => ?_⟩
  rw [← hS f z]
  refine iff_of_eq (congrArg (fun g => IsWeakPath _ _ _ g _) (funext fun t => ?_))
  simp

include hF hFe in
/-- **The decay of corrected forms**: with fields a weighted path of size `exp (-μ T)`, for weights
at least `δ |t| - C₀ - 2 δ T`, the forms and their derivatives decay uniformly in the length. -/
theorem exists_segmentCorrection_decay (hn : 3 ≤ n) {δ C₀ μ C : ℝ} (hμ : 2 * δ ≤ μ)
    {φ : ℝ → ℝ → ℝ} {T₁ : ℝ} (hT₁ : 0 ≤ T₁)
    (hφ : ∀ T, 0 ≤ T → ∀ t, δ * |t| - C₀ - 2 * δ * T ≤ φ T t)
    {u : ℝ → smoothPaths M} {w : ℝ → ℝ →ᵇ Completion (PairFields e)}
    (hu : ∀ T, T₁ ≤ T → ∀ t, (trivialScale e).embed n (pathPairFields e F (u T) t) =
      Real.exp (-φ T t) • w T t)
    (hw : ∀ T, T₁ ≤ T → ‖w T‖ ≤ C * Real.exp (-μ * T)) :
    ∃ D, ∀ T, T₁ ≤ T → ∀ t i x, ‖((u T : PairPath M) t).2 i x‖ ≤ D * Real.exp (-δ * |t|) ∧
      ∀ a, ‖e.deriv a (((u T : PairPath M) t).2 i) x‖ ≤ D * Real.exp (-δ * |t|) := by
  have hneg : R ≤ |-R| := (le_abs_self R).trans (abs_neg R).ge
  obtain ⟨C', hC', hb⟩ := exists_norm_le_embed_pathPairFields (F := F) hF (R₀ := R)
    (fun t ht => by rw [hFe t ((le_neg.2 ht).trans (neg_le_abs t)), hFe (-R) hneg])
    (fun t ht => by rw [hFe t (ht.trans (le_abs_self t)), hFe R (le_abs_self R)]) hn
  refine ⟨C' * (Real.exp C₀ * |C|), fun T hT t i x => ?_⟩
  have hle : C' * ‖(trivialScale e).embed n (pathPairFields e F (u T) t)‖ ≤
      C' * (Real.exp C₀ * |C|) * Real.exp (-δ * |t|) := by
    rw [hu T hT t, mul_assoc C', norm_smul, Real.norm_eq_abs, Real.abs_exp]
    refine mul_le_mul_of_nonneg_left ?_ hC'
    refine (mul_le_mul (Real.exp_le_exp.2 (neg_le_neg (hφ T (hT₁.trans hT) t)))
      (((w T).norm_coe_le_norm t).trans ((hw T hT).trans (mul_le_mul_of_nonneg_right
        (le_abs_self C) (Real.exp_pos _).le))) (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm, ← Real.exp_add, mul_comm (Real.exp C₀), mul_assoc |C|, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [hT₁.trans hT]))
      (abs_nonneg C)
  exact ⟨((hb (u T) t x).2 i).2.1.trans hle,
    fun a => (((hb (u T) t x).2 i).2.2 a).trans hle⟩

end FarTopology.InstantonClosed

end
