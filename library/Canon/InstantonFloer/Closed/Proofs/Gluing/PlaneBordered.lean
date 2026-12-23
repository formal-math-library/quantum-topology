/-
A trajectory of index two of admissible data as a piece with a plane of solutions.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.ConstantData
import Canon.InstantonFloer.Closed.Proofs.Gluing.IndexOnePiece
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.FreeLine
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TrajectoryModuli

/-!
# A trajectory of index two as a piece

Along a trajectory of index two of an admissible perturbation the linearised equation of constant
data is onto bounded paths in each order, and its bounded solutions are the combinations of the
fields of the velocity and of a section of the kernel which is no multiple of it.

## Main results

* `FarTopology.InstantonClosed.exists_indexTwoPiece`: the piece.
-/

open Set Filter UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

/-- Two independent combinations of two vectors span what the vectors span. -/
theorem exists_eq_smul_add_smul_of_pair {V : Type*} [AddCommGroup V] [Module ℝ V] {v w a b u : V}
    (ha : ∃ r s : ℝ, a = r • v + s • w) (hb : ∃ r s : ℝ, b = r • v + s • w)
    (hu : ∃ r s : ℝ, u = r • v + s • w) (ha0 : a ≠ 0) (hba : ∀ r : ℝ, b ≠ r • a) :
    ∃ r s : ℝ, u = r • a + s • b := by
  obtain ⟨p₁, q₁, rfl⟩ := ha
  obtain ⟨p₂, q₂, rfl⟩ := hb
  obtain ⟨p, q, rfl⟩ := hu
  by_cases hD : p₁ * q₂ - q₁ * p₂ = 0
  · exfalso
    by_cases hp : p₁ = 0
    · have hq : q₁ ≠ 0 := fun hq => ha0 (by simp [hp, hq])
      have hp₂ : p₂ = 0 := by simpa [hp, hq] using hD
      exact hba (q₂ / q₁) (by simp [hp, hp₂, smul_smul, div_mul_cancel₀ _ hq])
    · refine hba (p₂ / p₁) ?_
      have hq₂ : p₂ / p₁ * q₁ = q₂ := by
        rw [div_mul_eq_mul_div, div_eq_iff hp]
        linarith
      rw [smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hp, hq₂]
  · refine ⟨(p * q₂ - q * p₂) / (p₁ * q₂ - q₁ * p₂), (q * p₁ - p * q₁) / (p₁ * q₂ - q₁ * p₂), ?_⟩
    match_scalars <;>
      simp only [mul_one, div_mul_eq_mul_div, ← add_div, eq_div_iff hD] <;> ring

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {α γ : Form M} {A : ℝ → Form M}
  {H : Homotopy P π P π}

omit [ConnectedSpace M] in
/-- An equation onto bounded paths in order zero is onto them in the order. -/
theorem exists_weakPath_order_of_eq_top {n : ℕ}
    {B₀ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hincl : ∀ t x, ((solvableOperator_extendedHessianEnd (e := e)
      isConnection_trivial).inclusion ^ n) (B t x) =
        B₀ t (((solvableOperator_extendedHessianEnd (e := e)
          isConnection_trivial).inclusion ^ n) x))
    (htop : pathRightHandSides toCompletion (Cylinder.movingHessian e H.frame) B₀ = ⊤)
    (f : ℝ →ᵇ Completion (PairFields e)) : ∃ v : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (movingOrderHessian e H.frame n) B f v := by
  obtain ⟨z, hz, hzf⟩ : mulOp (BoundedContinuousFunction.const ℝ
      ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n)) f ∈
        pathRightHandSides toCompletion (Cylinder.movingHessian e H.frame) B₀ :=
    htop ▸ Submodule.mem_top
  have hzw := mem_weakGraph.1 hz
  rw [show z.1 = _ from hzf] at hzw
  exact (exists_lift_order H.smooth_frame zero_le_one (frame_eq_clamp H) hincl (f := f)
    (v := z.2) hzw).imp fun _ h => h.2

omit [ConnectedSpace M] in
/-- Of constant data the field of a section of the kernel lifts to the order as a solution. -/
theorem exists_kernelField_order {n : ℕ} (hf : ∀ t, H.frame t = e) (hc : ∀ t, H.coeff t = 0)
    (hA : ∀ t, IsConnection (A t))
    {B₀ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB₀ : ∀ t (v : PairFields e), B₀ t (v : Completion (PairFields e)) =
      (homotopyTerm H t (hA t) v : Completion (PairFields e)))
    (hincl : ∀ t x, ((solvableOperator_extendedHessianEnd (e := e)
      isConnection_trivial).inclusion ^ n) (B t x) =
        B₀ t (((solvableOperator_extendedHessianEnd (e := e)
          isConnection_trivial).inclusion ^ n) x))
    {u : smoothPaths M} (hu : (u : PairPath M) ∈ sections e)
    (hu0 : linearizedOperator P π A (u : PairPath M) = 0) :
    ∃ x : ℝ →ᵇ Completion (PairFields e),
      (∀ t, x t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (movingField H u t)) ∧
      IsWeakPath toCompletion (movingOrderHessian e H.frame n) B 0 x := by
  obtain ⟨x₀, hx₀, hx₀w, -⟩ := exists_isStrongPath_movingField H hA hB₀ (u := u) hu fun t => by
    rw [linearizedOperator_constantData hf hc, hu0, Pi.zero_apply]
  obtain ⟨x, hx, hxw⟩ := exists_lift_order H.smooth_frame zero_le_one
    (frame_eq_clamp H) hincl (f := 0) (v := x₀) (by simpa [← Pi.zero_def] using hx₀w)
  exact ⟨x, fun t => (solvableOperator_extendedHessianEnd (e := e)
    isConnection_trivial).injective_inclusion_pow n ((hx t).trans ((hx₀ t).trans
      (inclusion_pow_embed_self _ n (movingField H u t)).symm)), hxw⟩

omit [ConnectedSpace M] in
/-- A bounded solution in the order is one in order zero. -/
theorem isWeakPath_inclusion_pow {n : ℕ}
    {B₀ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hincl : ∀ t x, ((solvableOperator_extendedHessianEnd (e := e)
      isConnection_trivial).inclusion ^ n) (B t x) =
        B₀ t (((solvableOperator_extendedHessianEnd (e := e)
          isConnection_trivial).inclusion ^ n) x))
    {v : ℝ →ᵇ Completion (PairFields e)}
    (hv : IsWeakPath toCompletion (movingOrderHessian e H.frame n) B 0 v) :
    IsWeakPath toCompletion (Cylinder.movingHessian e H.frame) B₀ 0
      (mulOp (BoundedContinuousFunction.const ℝ
      ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n)) v) := by
  have h := (isWeakPath_orderOperator_iff _ hincl).1 hv
  simp only [Pi.zero_apply, map_zero] at h
  rw [← movingHessian_eq_comp_neg] at h
  exact h

omit [ConnectedSpace M] in
/-- A solution in the order whose field in order zero is that of a combination of two sections is
the combination of their fields. -/
theorem eq_smul_add_smul_of_fields {n : ℕ} {v j k₁ : ℝ →ᵇ Completion (PairFields e)}
    {u uv uk : smoothPaths M} {a b : ℝ}
    (hj : ∀ t, j t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
      (movingField H uv t))
    (hk : ∀ t, k₁ t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
      (movingField H uk t))
    (hv : ∀ t, (movingField H u t : Completion (PairFields e)) =
      ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n) (v t))
    (hu : u = a • uv + b • uk) : v = a • j + b • k₁ := by
  refine BoundedContinuousFunction.ext fun t => (solvableOperator_extendedHessianEnd (e := e)
    isConnection_trivial).injective_inclusion_pow n ?_
  have h : movingField H u t = a • movingField H uv t + b • movingField H uk t := by
    refine (congrArg (frameFields e (H.frame t)) (toPair_injective ?_)).trans
      (by rw [map_add, map_smul, map_smul]; rfl)
      (b := frameFields e (H.frame t) (a • smoothField (H.frame t) uv t +
        b • smoothField (H.frame t) uk t))
    rw [map_add, map_smul, map_smul, toPair_smoothField, toPair_smoothField, toPair_smoothField,
      hu]
    rfl
  rw [← hv, h, Completion.coe_add, Completion.coe_smul, Completion.coe_smul,
    BoundedContinuousFunction.coe_add, Pi.add_apply, BoundedContinuousFunction.coe_smul,
    BoundedContinuousFunction.coe_smul, map_add, map_smul, map_smul, hj, hk,
    inclusion_pow_embed_self, inclusion_pow_embed_self]

/-- **A trajectory of index two as a piece**: in the order its linearised equation is onto bounded
paths and its solutions are the combinations of the fields of the velocity and of a second section
of the kernel. -/
theorem exists_indexTwoPiece (hf : ∀ t, H.frame t = e) (hc : ∀ t, H.coeff t = 0)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsAdmissible P π)
    (hα : α ∈ criticalSet P π ∧ IsIrreducible e α) (hγ : γ ∈ criticalSet P π ∧ IsIrreducible e γ)
    (hne : α ≠ γ) {δ : ℝ} (hδ : IsShift P π δ) (htwo : IsIndexTwoTrajectory P π α γ A)
    {k : PairPath M} (hk : k ∈ sections e) (hk0 : linearizedOperator P π A k = 0)
    (hkv : ∀ r : ℝ, k ≠ r • velocity A) {n : ℕ}
    {Φ : ℝ → Completion (PairFields e) → Completion (PairFields e)}
    {Λ : ℝ → Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hlin : IsLinearisedField H n Φ Λ) {p : ℝ →ᵇ Completion (PairFields e)}
    (hp : ∀ t, p t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
      (frameFields e (H.frame t) (formField (H.frame t) (A t) (htwo.1.1 t))))
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : ∀ t, B t = -(fderiv ℝ (Φ t) (p t) + Λ t (p t))) :
    (∀ f : ℝ →ᵇ Completion (PairFields e), ∃ v : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (movingOrderHessian e H.frame n) B f v) ∧
    ∃ (j₁ k₁ : ℝ →ᵇ Completion (PairFields e)) (uv uk : smoothPaths M),
      (uv : PairPath M) = velocity A ∧ (uk : PairPath M) = k ∧
      (∀ t, j₁ t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (movingField H uv t)) ∧
      (∀ t, k₁ t = (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (movingField H uk t)) ∧
      IsWeakPath toCompletion (movingOrderHessian e H.frame n) B 0 j₁ ∧
      IsWeakPath toCompletion (movingOrderHessian e H.frame n) B 0 k₁ ∧
      ∀ v : ℝ →ᵇ Completion (PairFields e),
        IsWeakPath toCompletion (movingOrderHessian e H.frame n) B 0 v →
          ∃ a b : ℝ, v = a • j₁ + b • k₁ := by
  obtain ⟨hA, v₁, v₂, -, -, -, -, -, hspan⟩ := id htwo
  have hflow : H.IsFlowLine α γ A := (isFlowLine_constantData_iff hf hc α γ A).2 hA
  obtain ⟨B₀, hB₀, hm, hpl, hsec, hsec'⟩ := exists_homotopyPath_sections H hα hγ hflow hδ hδ
  have htop := pathRightHandSides_eq_top_of_isRegular H hflow.1 hB₀.apply_coe hM hα hγ hflow
    (isRegular_constantData hπ hf hc)
    (fun _ hu => linearizedOperator_mem_smoothPaths H hflow.1 hB₀ hu) (endTerm_coe hα.1.1)
    (endTerm_coe hγ.1.1) hm hpl hsec hsec' hδ hδ
  have hincl : ∀ t x, ((solvableOperator_extendedHessianEnd (e := e)
      isConnection_trivial).inclusion ^ n) (B t x) =
        B₀ t (((solvableOperator_extendedHessianEnd (e := e)
          isConnection_trivial).inclusion ^ n) x) :=
    inclusion_pow_apply_of_embed hB₀.apply_coe fun t v => by
      rw [hB, hp, neg_apply, add_apply, fderiv_add_eq_neg_homotopyTerm H hlin, map_neg, neg_neg]
  refine ⟨exists_weakPath_order_of_eq_top hincl htop, ?_⟩
  have hfield := fun (u : smoothPaths M) =>
    exists_kernelField_order hf hc hflow.1 hB₀.apply_coe hincl (u := u)
  have hv := velocity_mem_sections hA
  obtain ⟨uv, huv₀⟩ : ∃ u : smoothPaths M, (u : PairPath M) = velocity A :=
    ⟨⟨velocity A, ⟨⟨hv.1, hv.2.1⟩, hv.2.2.1⟩⟩, rfl⟩
  obtain ⟨uk, huk₀⟩ : ∃ u : smoothPaths M, (u : PairPath M) = k :=
    ⟨⟨k, ⟨⟨hk.1, hk.2.1⟩, hk.2.2.1⟩⟩, rfl⟩
  obtain ⟨j₁, hj₁, hj₁w⟩ := hfield uv (huv₀ ▸ hv) (huv₀ ▸ linearizedOperator_velocity hA)
  obtain ⟨k₁, hk₁, hk₁w⟩ := hfield uk (huk₀ ▸ hk) (huk₀ ▸ hk0)
  refine ⟨j₁, k₁, uv, uk, huv₀, huk₀, hj₁, hk₁, hj₁w, hk₁w, fun v hvw => ?_⟩
  obtain ⟨u, hu, hu0, huv⟩ := hsec _ (isWeakPath_inclusion_pow hincl hvw)
  obtain ⟨a, b, hab⟩ := exists_eq_smul_add_smul_of_pair
    (hspan _ hv (linearizedOperator_velocity hA)) (hspan _ hk hk0)
    (hspan _ hu (funext fun t => by
      rw [← linearizedOperator_constantData hf hc]; exact hu0 t))
    (fun h0 => formVelocity_ne_zero_of_isFlowLine hA hne 0
      (show (velocity A 0).2 = 0 by rw [h0]; rfl)) hkv
  exact ⟨a, b, eq_smul_add_smul_of_fields hj₁ hk₁ huv
    (Subtype.ext (by simpa [huv₀, huk₀] using hab))⟩

end FarTopology.InstantonClosed

end
