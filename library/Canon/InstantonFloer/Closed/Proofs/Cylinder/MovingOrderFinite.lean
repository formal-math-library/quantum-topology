/-
Finite solutions and finite codimension of right hand sides of a moving equation in an order.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.OrderFredholm
import Canon.InstantonFloer.Closed.Proofs.Gluing.SolutionPieceInverse

/-!
# The Fredholm property of a moving equation in an order

Where bounded solutions gain an order, the solutions of the equation in the order are those in
order zero and the right hand sides are those whose images are right hand sides in order zero.  So
finite dimension of the solutions and finite codimension of the right hand sides pass to the
order.  Along frames constant outside a bounded interval this holds for the moving Hessian with
every lifted term.

## Main results

* `FarTopology.InstantonClosed.Cylinder.finiteDimensional_pathSolutions_order`,
  `finiteDimensional_quotient_pathRightHandSides_order`: the transfer.
* `FarTopology.InstantonClosed.Cylinder.finiteDimensional_movingOrderHessian`: for the moving
  Hessian.
-/

open Set Module UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

section Scale

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  (hT : SolvableOperator T) {n : ℕ} {D : ℝ → End ℝ S}
  {B B' : ℝ →ᵇ (Completion S →L[ℝ] Completion S)}
  (hB : ∀ t x, (hT.inclusion ^ n) (B' t x) = B t ((hT.inclusion ^ n) x))

include hB

/-- **The solutions in an order** are finite-dimensional if those in order zero are. -/
theorem finiteDimensional_pathSolutions_order
    [FiniteDimensional ℝ (pathSolutions toCompletion (fun t => toCompletion ∘ₗ D t) B)] :
    FiniteDimensional ℝ (pathSolutions toCompletion (fun t => orderOperator hT n (D t)) B') := by
  set RR := mulOp (BoundedContinuousFunction.const ℝ (hT.inclusion ^ n))
  refine Module.Finite.of_injective (RR.toLinearMap.restrict
    (p := pathSolutions toCompletion (fun t => orderOperator hT n (D t)) B')
    (q := pathSolutions toCompletion (fun t => toCompletion ∘ₗ D t) B) fun v hv => ?_)
    fun v w h => Subtype.ext (BoundedContinuousFunction.ext fun t =>
      hT.injective_inclusion_pow n (DFunLike.congr_fun (congrArg Subtype.val h) t))
  have h := (isWeakPath_orderOperator_iff hT hB).1 (mem_pathSolutions.1 hv)
  refine mem_pathSolutions.2 ?_
  simp only [Pi.zero_apply, map_zero] at h
  exact h

/-- **The right hand sides in an order** have finite codimension if those in order zero have and
bounded solutions gain the order. -/
theorem finiteDimensional_quotient_pathRightHandSides_order
    [FiniteDimensional ℝ ((ℝ →ᵇ Completion S) ⧸
      pathRightHandSides toCompletion (fun t => toCompletion ∘ₗ D t) B)]
    (hlift : ∀ f' v : ℝ →ᵇ Completion S, IsWeakPath toCompletion (fun t => toCompletion ∘ₗ D t) B
      (fun t => (hT.inclusion ^ n) (f' t)) v →
        ∃ v' : ℝ →ᵇ Completion S, ∀ t, (hT.inclusion ^ n) (v' t) = v t) :
    FiniteDimensional ℝ ((ℝ →ᵇ Completion S) ⧸
      pathRightHandSides toCompletion (fun t => orderOperator hT n (D t)) B') := by
  set RR := mulOp (BoundedContinuousFunction.const ℝ (hT.inclusion ^ n))
  have hle : pathRightHandSides toCompletion (fun t => orderOperator hT n (D t)) B' =
      (pathRightHandSides toCompletion (fun t => toCompletion ∘ₗ D t) B).comap RR.toLinearMap := by
    refine Submodule.ext fun f => ⟨fun hf => ?_, fun hf => ?_⟩
    · obtain ⟨v, hv⟩ := mem_pathRightHandSides.1 hf
      exact mem_pathRightHandSides.2 ⟨RR v, (isWeakPath_orderOperator_iff hT hB).1 hv⟩
    · obtain ⟨v, hv⟩ := mem_pathRightHandSides.1 hf
      obtain ⟨v', he⟩ := hlift f v hv
      refine mem_pathRightHandSides.2 ⟨v', (isWeakPath_orderOperator_iff hT hB).2 ?_⟩
      rw [show (fun t => (hT.inclusion ^ n) (v' t)) = v from funext he]
      exact hv
  rw [hle]
  exact finiteDimensional_quotient_comap RR.toLinearMap _

end Scale

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- **The moving Hessian in an order** has finitely many solutions and finite codimension of the
right hand sides if it has in order zero. -/
theorem finiteDimensional_movingOrderHessian (F : ℝ → OrientedFrame o)
    (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) {a : ℝ} (ha : 0 ≤ a)
    (hFc : ∀ t, F t = F (max (-a) (min a t))) {n : ℕ}
    {B B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : ∀ t x, ((solvableOperator_extendedHessianEnd (e := e)
          isConnection_trivial).inclusion ^ n) (B' t x) =
      B t (((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n) x))
    [FiniteDimensional ℝ (pathSolutions toCompletion (movingHessian e F) B)]
    [FiniteDimensional ℝ ((ℝ →ᵇ Completion (PairFields e)) ⧸
      pathRightHandSides toCompletion (movingHessian e F) B)] :
    FiniteDimensional ℝ (pathSolutions toCompletion (movingOrderHessian e F n) B') ∧
      FiniteDimensional ℝ ((ℝ →ᵇ Completion (PairFields e)) ⧸
        pathRightHandSides toCompletion (movingOrderHessian e F n) B') := by
  have h : movingHessian e F = fun t => toCompletion ∘ₗ (-(frameHessian e (F t))) :=
    funext fun t => by rw [movingHessian, LinearMap.comp_neg]
  have hlift : ∀ f' v : ℝ →ᵇ Completion (PairFields e), IsWeakPath toCompletion
      (movingHessian e F) B (fun t => ((solvableOperator_extendedHessianEnd (e := e)
        isConnection_trivial).inclusion ^ n) (f' t)) v →
        ∃ v' : ℝ →ᵇ Completion (PairFields e), ∀ t, ((solvableOperator_extendedHessianEnd (e := e)
          isConnection_trivial).inclusion ^ n) (v' t) = v t := fun f' v hv =>
    exists_lift_of_constant_ends F hF ha hFc hB hv
  rw [h] at hlift
  have : FiniteDimensional ℝ
      (pathSolutions toCompletion (fun t => toCompletion ∘ₗ (-(frameHessian e (F t)))) B) := h ▸ ‹_›
  have : FiniteDimensional ℝ ((ℝ →ᵇ Completion (PairFields e)) ⧸
      pathRightHandSides toCompletion (fun t => toCompletion ∘ₗ (-(frameHessian e (F t)))) B) :=
    h ▸ ‹_›
  exact ⟨finiteDimensional_pathSolutions_order _ hB,
    finiteDimensional_quotient_pathRightHandSides_order _ hB hlift⟩

end FarTopology.InstantonClosed.Cylinder

end
