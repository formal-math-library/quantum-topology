/-
A solution of index one of regular interpolating data as a piece with one line of solutions.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingGradient
import Canon.InstantonFloer.Closed.Proofs.Gluing.SolutionPieceInverse
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedOrders
import Canon.InstantonFloer.Closed.Proofs.Grading.HomotopyValue

/-!
# A solution of index one as a piece

Along a solution of index one of regular interpolating data between irreducible critical points
the linearised field and gauge fixing of an order is minus the term beside the moving Hessian, so
in the order the linearised equation is onto bounded paths and its solutions are the multiples of
the fields of a kernel section.

## Main results

* `FarTopology.InstantonClosed.IsLinearisedField`: maps with the values of the linearised field.
* `FarTopology.InstantonClosed.fderiv_add_eq_neg_homotopyTerm`: the linearised field.
* `FarTopology.InstantonClosed.exists_indexOnePiece`: the piece.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

/-- The linearised term along a bounded path of maps constant on two rays is a bounded path. -/
theorem exists_movingPieceTerm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Φ : ℝ → X → X} {Λ : ℝ → X →L[ℝ] X →L[ℝ] X}
    (hΦD : Continuous (Function.uncurry fun t => fderiv ℝ (Φ t))) (hΛ : Continuous Λ)
    (hb : ∀ r, ∃ k, 0 ≤ k ∧ ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖Φ t x - Φ t y‖ ≤ k * ‖x - y‖ ∧ ‖fderiv ℝ (Φ t) x - fderiv ℝ (Φ t) y‖ ≤ k * ‖x - y‖ ∧
        ‖Λ t x - Λ t y‖ ≤ k * ‖x - y‖)
    {a : ℝ} (hr : ∀ t, a ≤ t → Φ t = Φ a) (hl : ∀ t, t ≤ -a → Φ t = Φ (-a)) (p : ℝ →ᵇ X) :
    ∃ B : ℝ →ᵇ (X →L[ℝ] X), ∀ t, B t = -(fderiv ℝ (Φ t) (p t) + Λ t (p t)) := by
  have h0 : Continuous fun t => fderiv ℝ (Φ t) 0 :=
    hΦD.comp (continuous_id.prodMk continuous_const)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -|a|) (b := |a|)).exists_bound_of_continuousOn
    h0.continuousOn
  have hCt : ∀ t, ‖fderiv ℝ (Φ t) 0‖ ≤ C := fun t => by
    rcases le_or_gt t (-|a|) with h | h
    · rw [hl t (h.trans (neg_le_neg (le_abs_self a))),
        ← hl (-|a|) (neg_le_neg (le_abs_self a))]
      exact hC _ ⟨le_rfl, by linarith [abs_nonneg a]⟩
    rcases le_or_gt |a| t with h' | h'
    · rw [hr t ((le_abs_self a).trans h'), ← hr |a| (le_abs_self a)]
      exact hC _ ⟨by linarith [abs_nonneg a], le_rfl⟩
    · exact hC t ⟨h.le, h'.le⟩
  obtain ⟨k, hk, hlip⟩ := hb ‖p‖
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => -(fderiv ℝ (Φ t) (p t) + Λ t (p t)))
    ((hΦD.comp (continuous_id.prodMk p.continuous)).add (hΛ.clm_apply p.continuous)).neg
    (C + k * ‖p‖ + k * ‖p‖) fun t => ?_, fun t => rfl⟩
  obtain ⟨-, h1, h2⟩ := hlip t (p t) 0 (p.norm_coe_le_norm t) (by simp)
  simp only [sub_zero, map_zero] at h1 h2
  have hp := mul_le_mul_of_nonneg_left (p.norm_coe_le_norm t) hk
  rw [norm_neg]
  refine (norm_add_le _ _).trans (add_le_add ?_ (h2.trans hp))
  exact (norm_le_insert' _ (fderiv ℝ (Φ t) 0)).trans (add_le_add (hCt t) (h1.trans hp))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π')

omit [T2Space M] in
/-- The moving Hessian less the term of order zero is the operator of the data, moved to the first
frame. -/
theorem toPair_frameHessian_sub_homotopyTerm (t : ℝ) {A : Form M} (hA : IsConnection A)
    (w : PairFields (H.frame t)) :
    toPair (frameHessian e (H.frame t) (frameFields e (H.frame t) w) -
        homotopyTerm H t hA (frameFields e (H.frame t) w)) =
      ((fun x => deriv (fun s => rootDensity e (H.frame s) x) t • (toPair w).1 x +
          rootDensity e (H.frame t) x • (H.operatorAt t A (toPair w)).1 x),
        fun a x => deriv (fun s => rootDensity e (H.frame s) x) t • (toPair w).2 a x +
          rootDensity e (H.frame t) x • (H.operatorAt t A (toPair w)).2 a x) := by
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  all_goals simp only [(hasDerivAt_rootDensity H t x).deriv]
  · show ((frameHessian e (H.frame t) (frameFields e (H.frame t) w) -
      homotopyTerm H t hA (frameFields e (H.frame t) w)) x).1 0 = _
    rw [frameHessian_sub_homotopyTerm]
    have h : (operatorEnd H t hA w x).1 0 = (H.operatorAt t A (toPair w)).1 x :=
      congrFun (congrArg Prod.fst (toPair_operatorEnd H t hA w)) x
    simp only [Submodule.coe_sub, Submodule.coe_smul, PiLp.sub_apply, PiLp.smul_apply, h]
    show rootDensity e (H.frame t) x • (H.operatorAt t A (toPair w)).1 x -
      ((H.frameVelocity t x).trace / 2) • rootDensity e (H.frame t) x • (toPair w).1 x = _
    module
  · show ((frameHessian e (H.frame t) (frameFields e (H.frame t) w) -
      homotopyTerm H t hA (frameFields e (H.frame t) w)) x).1 a.succ = _
    rw [frameHessian_sub_homotopyTerm]
    have h : (operatorEnd H t hA w x).1 a.succ = (H.operatorAt t A (toPair w)).2 a x :=
      congrFun (congrFun (congrArg Prod.snd (toPair_operatorEnd H t hA w)) a) x
    simp only [Submodule.coe_sub, Submodule.coe_smul, PiLp.sub_apply, PiLp.smul_apply, h]
    show rootDensity e (H.frame t) x • (H.operatorAt t A (toPair w)).2 a x -
      ((H.frameVelocity t x).trace / 2) • rootDensity e (H.frame t) x • (toPair w).2 a x = _
    module

/-- The linearised operator of the data in an order, as maps with a derivative and brackets. -/
def IsLinearisedField (n : ℕ) (Φ : ℝ → Completion (PairFields e) → Completion (PairFields e))
    (Λ : ℝ → Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)) : Prop :=
  ∀ t (A : Form M) (hA : IsConnection A) (w : PairFields (H.frame t)),
    ∃ X : PairFields e,
      fderiv ℝ (Φ t) ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
            (frameFields e (H.frame t) (formField (H.frame t) A hA)))
          ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
            (frameFields e (H.frame t) w)) +
        Λ t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
            (frameFields e (H.frame t) (formField (H.frame t) A hA)))
          ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
            (frameFields e (H.frame t) w)) =
        (solvableOperator_extendedHessianEnd isConnection_trivial).embed n X ∧
      toPair (frameHessian e (H.frame t) (frameFields e (H.frame t) w) + X) =
        ((fun x => deriv (fun s => rootDensity e (H.frame s) x) t • (toPair w).1 x +
            rootDensity e (H.frame t) x • (H.operatorAt t A (toPair w)).1 x),
          fun a x => deriv (fun s => rootDensity e (H.frame s) x) t • (toPair w).2 a x +
            rootDensity e (H.frame t) x • (H.operatorAt t A (toPair w)).2 a x)

/-- **The linearised field** is minus the term beside the moving Hessian. -/
theorem fderiv_add_eq_neg_homotopyTerm {n : ℕ}
    {Φ : ℝ → Completion (PairFields e) → Completion (PairFields e)}
    {Λ : ℝ → Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hlin : IsLinearisedField H n Φ Λ) (t : ℝ) {A : Form M} (hA : IsConnection A)
    (v : PairFields e) :
    fderiv ℝ (Φ t) ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (frameFields e (H.frame t) (formField (H.frame t) A hA)))
        ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n v) +
      Λ t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (frameFields e (H.frame t) (formField (H.frame t) A hA)))
        ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n v) =
      (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (-homotopyTerm H t hA v) := by
  obtain ⟨w, rfl⟩ := (frameFields e (H.frame t)).surjective v
  obtain ⟨X, hX, hXp⟩ := hlin t A hA w
  rw [hX]
  refine congrArg _ ((add_right_inj (frameHessian e (H.frame t) (frameFields e (H.frame t) w))).1
    (toPair_injective ?_))
  rw [hXp, ← sub_eq_add_neg, toPair_frameHessian_sub_homotopyTerm]

variable [ConnectedSpace M] {α β : Form M} {A : ℝ → Form M}

/-- The fields of the solution in an order form a bounded path. -/
theorem exists_pieceFields (hflow : H.IsFlowLine α β A) (hα : IsConnection α)
    (hβ : IsConnection β) (n : ℕ) :
    ∃ p : ℝ →ᵇ Completion (PairFields e), ∀ t,
      p t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (frameFields e (H.frame t) (formField (H.frame t) (A t) (hflow.1 t))) := by
  obtain ⟨As, hAs, hAsb, -⟩ := exists_orderPaths (e := e) H.frame H.smooth_frame
    (frame_eq_clamp H)
  obtain ⟨g, P₀, hP, -, hPb, -⟩ := exists_endPathOrders H
    (fun s _ hb => isConnection_baseGradient H s hb)
    (⟨hflow.1, hflow.2.1, hflow.2.2.2.1, hflow.2.2.2.2⟩ : IsEndPath e α β A) hα hβ hAs hAsb
  obtain ⟨hc, C, hC⟩ := hPb n 0
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup (P₀ n) hc C hC, hP n⟩

omit [T2Space M] [ConnectedSpace M] in
/-- The moving Hessian as a composite with the completion. -/
theorem movingHessian_eq_comp_neg (F : ℝ → OrientedFrame o) :
    Cylinder.movingHessian e F = fun t => toCompletion ∘ₗ (-(frameHessian e (F t))) :=
  funext fun t => by rw [Cylinder.movingHessian, LinearMap.comp_neg]

omit [ConnectedSpace M] in
/-- A bounded solution in order zero with a lifted right hand side is one in the order, along
frames that rest outside an interval. -/
theorem exists_lift_order {F : ℝ → OrientedFrame o}
    (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) {a : ℝ} (ha : 0 ≤ a)
    (hFc : ∀ t, F t = F (max (-a) (min a t))) {n : ℕ}
    {B₀ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hincl : ∀ t x, ((solvableOperator_extendedHessianEnd (e := e)
      isConnection_trivial).inclusion ^ n) (B t x) =
        B₀ t (((solvableOperator_extendedHessianEnd (e := e)
          isConnection_trivial).inclusion ^ n) x))
    {f v : ℝ →ᵇ Completion (PairFields e)}
    (hv : IsWeakPath toCompletion (Cylinder.movingHessian e F) B₀ (fun t =>
      ((solvableOperator_extendedHessianEnd (e := e)
        isConnection_trivial).inclusion ^ n) (f t)) v) :
    ∃ v' : ℝ →ᵇ Completion (PairFields e), (∀ t,
      ((solvableOperator_extendedHessianEnd (e := e)
        isConnection_trivial).inclusion ^ n) (v' t) = v t) ∧
      IsWeakPath toCompletion (movingOrderHessian e F n) B f v' := by
  obtain ⟨v', hv'⟩ := exists_lift_of_constant_ends F hF ha hFc hincl hv
  refine ⟨v', hv', (isWeakPath_orderOperator_iff _ hincl).2 ?_⟩
  rw [movingHessian_eq_comp_neg] at hv
  rw [funext hv']
  exact hv

omit [ConnectedSpace M] in
/-- One line of bounded solutions in order zero is one line of solutions in the order. -/
theorem exists_smul_eq_of_line {n : ℕ}
    {B₀ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hincl : ∀ t x, ((solvableOperator_extendedHessianEnd (e := e)
      isConnection_trivial).inclusion ^ n) (B t x) =
        B₀ t (((solvableOperator_extendedHessianEnd (e := e)
          isConnection_trivial).inclusion ^ n) x))
    (hline : finrank ℝ (pathSolutions toCompletion (Cylinder.movingHessian e H.frame) B₀) = 1)
    {k₀ k : ℝ →ᵇ Completion (PairFields e)}
    (hk₀w : IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B₀ 0 k₀) (hne : k₀ ≠ 0)
    (hk : ∀ t, ((solvableOperator_extendedHessianEnd (e := e)
      isConnection_trivial).inclusion ^ n) (k t) = k₀ t)
    {v : ℝ →ᵇ Completion (PairFields e)}
    (hv : IsWeakPath toCompletion (movingOrderHessian e H.frame n) B 0 v) :
    ∃ c : ℝ, v = c • k := by
  have hv' : mulOp (BoundedContinuousFunction.const ℝ
      ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n)) v ∈
        pathSolutions toCompletion (Cylinder.movingHessian e H.frame) B₀ := by
    have h := (isWeakPath_orderOperator_iff _ hincl).1 hv
    simp only [Pi.zero_apply, map_zero] at h
    rw [← movingHessian_eq_comp_neg] at h
    exact h
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero'
    (⟨k₀, hk₀w⟩ : pathSolutions toCompletion (Cylinder.movingHessian e H.frame) B₀)
    fun h => hne (congrArg Subtype.val h)).1 hline ⟨_, hv'⟩
  refine ⟨c, BoundedContinuousFunction.ext fun t =>
    (solvableOperator_extendedHessianEnd (e := e)
      isConnection_trivial).injective_inclusion_pow n ?_⟩
  have ht := DFunLike.congr_fun (congrArg Subtype.val hc) t
  rw [BoundedContinuousFunction.coe_smul, map_smul, hk]
  exact ht.symm

/-- **A solution of index one in order zero**: the term is a path of order zero, the equation is
onto, and the fields of a kernel section span the bounded solutions. -/
theorem exists_indexOneOrderZero (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hα : α ∈ criticalSet P π ∧ IsIrreducible e α)
    (hβ : β ∈ criticalSet P' π' ∧ IsIrreducible e' β) {δ δ' : ℝ} (hδ : IsShift P π δ)
    (hδ' : IsShift P' π' δ') (hreg : H.IsRegular) (hflow : H.IsFlowLine α β A)
    (hone : IsIndexOneSolution H α β A) :
    ∃ (B₀ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (k₀ : ℝ →ᵇ Completion (PairFields e)) (u : smoothPaths M),
      IsZeroOrderPath isConnection_trivial (fun t => homotopyTerm H t (hflow.1 t)) B₀ ∧
      pathRightHandSides toCompletion (Cylinder.movingHessian e H.frame) B₀ = ⊤ ∧
      finrank ℝ (pathSolutions toCompletion (Cylinder.movingHessian e H.frame) B₀) = 1 ∧
      (u : PairPath M) ∈ sections e ∧ u ≠ 0 ∧ H.linearizedOperator A (u : PairPath M) = 0 ∧
      IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B₀ 0 k₀ ∧ k₀ ≠ 0 ∧
      ∀ t, k₀ t = (movingField H u t : Completion (PairFields e)) := by
  obtain ⟨B₀, hB₀, hm, hpl, hsec, hsec'⟩ := exists_homotopyPath_sections H hα hβ hflow hδ hδ'
  have htop := pathRightHandSides_eq_top_of_isRegular H hflow.1 hB₀.apply_coe hM hα hβ hflow hreg
    (fun _ hu => linearizedOperator_mem_smoothPaths H hflow.1 hB₀ hu) (endTerm_coe hα.1.1)
    (endTerm_coe hβ.1.1) hm hpl hsec hsec' hδ hδ'
  have hline := (isIndexOneSolution_iff_finrank H hflow.1 hB₀.apply_coe hsec hflow).1 hone
  obtain ⟨-, v₀, hv₀, hv0, hker, -⟩ := hone
  set u : smoothPaths M := ⟨v₀, ⟨⟨hv₀.1, hv₀.2.1⟩, hv₀.2.2.1⟩⟩
  obtain ⟨k₀, hk₀, hk₀w, -⟩ :=
    exists_isStrongPath_movingField H hflow.1 hB₀.apply_coe (u := u) hv₀ (congrFun hker)
  refine ⟨B₀, k₀, u, hB₀, htop, hline, hv₀, fun h => hv0 (congrArg Subtype.val h), hker, hk₀w,
    fun h => hv0 (funext fun t => ?_), hk₀⟩
  have h0 : movingField H u t = 0 := Completion.coe_injective _
    ((hk₀ t).symm.trans (by rw [h, BoundedContinuousFunction.coe_zero, Pi.zero_apply,
      Completion.coe_zero]))
  show (u : PairPath M) t = 0
  rw [← toPair_smoothField (e := H.frame t) u t,
    (frameFields e (H.frame t)).injective (h0.trans (map_zero _).symm), map_zero]

/-- **A solution of index one as a piece**: in the order its linearised equation is onto bounded
paths and its solutions are the multiples of the fields of a kernel section. -/
theorem exists_indexOnePiece (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hα : α ∈ criticalSet P π ∧ IsIrreducible e α)
    (hβ : β ∈ criticalSet P' π' ∧ IsIrreducible e' β) {δ δ' : ℝ} (hδ : IsShift P π δ)
    (hδ' : IsShift P' π' δ') (hreg : H.IsRegular) (hflow : H.IsFlowLine α β A)
    (hone : IsIndexOneSolution H α β A) {n : ℕ}
    {Φ : ℝ → Completion (PairFields e) → Completion (PairFields e)}
    {Λ : ℝ → Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hlin : IsLinearisedField H n Φ Λ) {p : ℝ →ᵇ Completion (PairFields e)}
    (hp : ∀ t, p t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
      (frameFields e (H.frame t) (formField (H.frame t) (A t) (hflow.1 t))))
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : ∀ t, B t = -(fderiv ℝ (Φ t) (p t) + Λ t (p t))) :
    (∀ f : ℝ →ᵇ Completion (PairFields e), ∃ v : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (movingOrderHessian e H.frame n) B f v) ∧
    ∃ (k : ℝ →ᵇ Completion (PairFields e)) (u : smoothPaths M),
      (u : PairPath M) ∈ sections e ∧ u ≠ 0 ∧ H.linearizedOperator A (u : PairPath M) = 0 ∧
      (∀ t, k t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (movingField H u t)) ∧
      IsWeakPath toCompletion (movingOrderHessian e H.frame n) B 0 k ∧
      ∀ v : ℝ →ᵇ Completion (PairFields e),
        IsWeakPath toCompletion (movingOrderHessian e H.frame n) B 0 v → ∃ c : ℝ, v = c • k := by
  obtain ⟨B₀, k₀, u, hB₀, htop, hline, hu, hu0, hker, hk₀w, hk0, hk₀⟩ :=
    exists_indexOneOrderZero H hM hα hβ hδ hδ' hreg hflow hone
  have hincl : ∀ t x, ((solvableOperator_extendedHessianEnd (e := e)
      isConnection_trivial).inclusion ^ n) (B t x) =
        B₀ t (((solvableOperator_extendedHessianEnd (e := e)
          isConnection_trivial).inclusion ^ n) x) :=
    inclusion_pow_apply_of_embed hB₀.apply_coe fun t v => by
      rw [hB, hp, neg_apply, add_apply, fderiv_add_eq_neg_homotopyTerm H hlin, map_neg, neg_neg]
  refine ⟨fun f => ?_, ?_⟩
  · set i := mulOp (BoundedContinuousFunction.const ℝ
      ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n))
    obtain ⟨z, hz, hzf⟩ :
        i f ∈ pathRightHandSides toCompletion (Cylinder.movingHessian e H.frame) B₀ :=
      htop ▸ Submodule.mem_top
    have hzw := mem_weakGraph.1 hz
    rw [show z.1 = i f from hzf] at hzw
    exact (exists_lift_order H.smooth_frame zero_le_one (frame_eq_clamp H) hincl (f := f)
      (v := z.2) hzw).imp fun _ h => h.2
  obtain ⟨k, hk, hkw⟩ := exists_lift_order H.smooth_frame zero_le_one
      (frame_eq_clamp H) hincl (f := 0) (v := k₀)
    (by simpa [← Pi.zero_def] using hk₀w)
  refine ⟨k, u, hu, hu0, hker, fun t => (solvableOperator_extendedHessianEnd (e := e)
    isConnection_trivial).injective_inclusion_pow n ?_, hkw,
    fun v hv => exists_smul_eq_of_line H hincl hline hk₀w hk0 hk hv⟩
  rw [hk, hk₀, inclusion_pow_embed_self]

end FarTopology.InstantonClosed

end
