/-
Paths with ends as paths of fields bounded smooth in every order.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.SmoothKernel
import Canon.InstantonFloer.Closed.Proofs.Gluing.EndPathPiece
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingPiece

/-!
# Paths with ends in every order

A path with ends in moving frames which rest at both ends, as those of interpolating data, read as
fields of the first frame, is bounded smooth in every order of the scale, and so is the forcing of
the gauge fixing.  At every
time at which the path solves the equation of the frames and gradients its velocity in an order is
that of the moving equation there.  This holds for spliced paths outside their neck.

## Main results

* `FarTopology.InstantonClosed.exists_endPathOrders_frames`,
  `FarTopology.InstantonClosed.exists_endPathOrders`: the data in every order.
-/

open Set UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

/-- A path of fields with derivatives in an order has them point by point. -/
theorem hasDerivAt_apply_of_orders {p : ℝ → PairFields e} {q : PairFields e} {t : ℝ}
    (h : ∀ n, HasDerivAt
      (fun s => (solvableOperator_extendedHessianEnd isConnection_trivial).embed n (p s))
      ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n q) t) (x : M) :
    HasDerivAt (fun s => p s x) (q x) t := by
  set hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  obtain ⟨n, C, hL⟩ := exists_jetEval hT
    (fun m => exists_jetNorm_le_extendedHessian isConnection_trivial m) ([] : List (Fin 3))
  obtain ⟨L, -, hLp⟩ := hL x
  have he : ∀ u : PairFields e, L (hT.embed n u) = u x := fun u =>
    hLp u _ (inclusion_pow_embed_self hT n u)
  have hd := L.hasFDerivAt.comp_hasDerivAt t (h n)
  simp only [Function.comp_def, he] at hd
  exact hd

variable {F : ℝ → OrientedFrame o}
  (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {r₀ r₁ : ℝ}
  (hl : ∀ t, t ≤ r₀ → F t = e) (hr : ∀ t, r₁ ≤ t → F t = e')
  {α γ : Form M} {A : ℝ → Form M}

include hF hl hr

omit [ConnectedSpace M] in
/-- **A path with ends is bounded smooth in every order.** -/
theorem isBddFieldPath_endPath (h : IsEndPath e α γ A) (hα : IsConnection α)
    (hγ : IsConnection γ) :
    IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial)
      fun t => frameFields e (F t) (formField (F t) (A t) (h.1 t)) := by
  obtain ⟨h1, h2, h3, h4⟩ := IsEndPath.rootDensity_smul_ends hF hl hr h hα hγ
  have hu := isBddPairPath_sub_of_ends h1 h2 h3 h4 hα (isConnection_rootDensity_smul e' hγ)
    (isConnection_trivial (M := M))
  convert hu.isBddFieldPath_fieldPath isConnection_trivial using 1
  funext t
  refine toPair_injective ?_
  rw [IsBddPairPath.toPair_fieldPath, frameFields_formField, toPair_formField]
  simp

variable {G : ℝ → Form M → Form M} (hG : ∀ t b, IsConnection b → IsConnection (G t b))
  {As : ℕ → ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}

include hG in
/-- **A path with ends in every order**: its fields and forcing are bounded smooth and compatible,
and at a time where it solves the equation it solves the equation in each order. -/
theorem exists_endPathOrders_frames (h : IsEndPath e α γ A) (hα : IsConnection α)
    (hγ : IsConnection γ)
    (hAs : ∀ k t u, As k t ((solvableOperator_extendedHessianEnd (e := e)
        isConnection_trivial).embed (k + 1) u) =
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed k
        (-frameHessian e (F t) u))
    (hAsb : ∀ k j, IsBddSmooth j (As k)) :
    ∃ g P₀ : ℕ → ℝ → Completion (PairFields e),
      (∀ k t, P₀ k t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed k
        (frameFields e (F t) (formField (F t) (A t) (h.1 t)))) ∧
      (∀ k t, g k t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed k
        (formPart (frameHessian e (F t)
            (frameFields e (F t) (formField (F t) (A t) (h.1 t)))) -
          frameHessian e (F t)
            (frameFields e (F t) (formField (F t) (A t) (h.1 t))))) ∧
      (∀ k j, IsBddSmooth j (P₀ k)) ∧ (∀ k, 2 ≤ k → ∀ j, IsBddSmooth j (g k)) ∧
      (∀ k t, (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion
        (P₀ (k + 1) t) = P₀ k t) ∧
      (∀ k t, (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion
        (g (k + 1) t) = g k t) ∧
      ∀ k (Φ : ℝ × Completion (PairFields e) → Completion (PairFields e)),
        (∀ t u, Φ (t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed k u) =
          (solvableOperator_extendedHessianEnd isConnection_trivial).embed k
            (movingTerm e F hF hG t u)) →
        ∀ t, (∀ a x, deriv (fun s => A s a x) t = pathField e F G t (A t) a x) →
          HasDerivAt (P₀ k) (g k t - -Φ (t, P₀ k t) - As k t (P₀ (k + 1) t)) t := by
  set hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  set u := fun t => frameFields e (F t) (formField (F t) (A t) (h.1 t))
  have hu : IsBddFieldPath hT u := isBddFieldPath_endPath hF hl hr h hα hγ
  refine ⟨fun k t => hT.embed k (formPart (frameHessian e (F t) (u t)) -
      frameHessian e (F t) (u t)), fun k t => hT.embed k (u t), fun k t => rfl,
    fun k t => rfl, hu, fun k hk j => ?_, fun k t => hT.inclusion_embed k _,
    fun k t => hT.inclusion_embed k _, fun k Φ hΦ t hd => ?_⟩
  · have hX : IsBddSmooth j fun t => As k t (hT.embed (k + 1) (u t)) :=
      (hAsb k j).clmApply (hu (k + 1) j)
    have heq : (fun t => hT.embed k (formPart (frameHessian e (F t) (u t)) -
        frameHessian e (F t) (u t))) = fun t => As k t (hT.embed (k + 1) (u t)) -
          SolvableOperator.scaleMap ((isJetBounded_formPart (e := e)).isScaleBounded
            (isConnection_trivial (M := M)) hk) (As k t (hT.embed (k + 1) (u t))) :=
      funext fun t => by
        rw [hAs, SolvableOperator.scaleMap_embed, ← map_sub]
        congr 1
        rw [map_neg]
        abel
    beta_reduce
    rw [heq]
    exact hX.sub (hX.map _)
  · obtain ⟨q, -, hq, -⟩ := IsBddFieldPath.exists_deriv hT
      (fun m => exists_jetNorm_le_extendedHessian isConnection_trivial m) hu
    refine (hq k t).congr_deriv ?_
    rw [show q t = formPart (frameHessian e (F t) (u t)) +
        movingTerm e F hF hG t (u t) from FrameFields.ext' (funext fun x =>
      (hasDerivAt_apply_of_orders (fun n => hq n t) x).unique
        (hasDerivAt_movingPiece_at hF hG h.1 h.2.1 hd x))]
    simp only [hΦ, hAs, sub_neg_eq_add, ← map_add, ← map_sub]
    congr 1
    abel

omit hF hl hr

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

omit hG in
/-- A path with ends in every order, in the frames of interpolating data. -/
theorem exists_endPathOrders (H : Homotopy P π P' π') {G : ℝ → Form M → Form M}
    (hG : ∀ t b, IsConnection b → IsConnection (G t b)) (h : IsEndPath e α γ A)
    (hα : IsConnection α) (hγ : IsConnection γ)
    (hAs : ∀ k t u, As k t ((solvableOperator_extendedHessianEnd (e := e)
        isConnection_trivial).embed (k + 1) u) =
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed k
        (-frameHessian e (H.frame t) u))
    (hAsb : ∀ k j, IsBddSmooth j (As k)) :
    ∃ g P₀ : ℕ → ℝ → Completion (PairFields e),
      (∀ k t, P₀ k t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed k
        (frameFields e (H.frame t) (formField (H.frame t) (A t) (h.1 t)))) ∧
      (∀ k t, g k t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed k
        (formPart (frameHessian e (H.frame t)
            (frameFields e (H.frame t) (formField (H.frame t) (A t) (h.1 t)))) -
          frameHessian e (H.frame t)
            (frameFields e (H.frame t) (formField (H.frame t) (A t) (h.1 t))))) ∧
      (∀ k j, IsBddSmooth j (P₀ k)) ∧ (∀ k, 2 ≤ k → ∀ j, IsBddSmooth j (g k)) ∧
      (∀ k t, (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion
        (P₀ (k + 1) t) = P₀ k t) ∧
      (∀ k t, (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion
        (g (k + 1) t) = g k t) ∧
      ∀ k (Φ : ℝ × Completion (PairFields e) → Completion (PairFields e)),
        (∀ t u, Φ (t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed k u) =
          (solvableOperator_extendedHessianEnd isConnection_trivial).embed k
            (movingTerm e H.frame H.smooth_frame hG t u)) →
        ∀ t, (∀ a x, deriv (fun s => A s a x) t = pathField e H.frame G t (A t) a x) →
          HasDerivAt (P₀ k) (g k t - -Φ (t, P₀ k t) - As k t (P₀ (k + 1) t)) t :=
  exists_endPathOrders_frames H.smooth_frame H.frame_left H.frame_right hG h
    hα hγ hAs hAsb

end FarTopology.InstantonClosed

end
