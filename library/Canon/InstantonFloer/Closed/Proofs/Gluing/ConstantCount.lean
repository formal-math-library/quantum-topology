/-
The count of rigid solutions of the constant data is the unit matrix.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.ConstantEnd
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.RigidCount

/-!
# The constant data count the identity

At the end of a contraction without extra coefficients the rigid solutions are the constant ones,
each with the sign `1`, so their map of the complex is the identity.

* `FarTopology.InstantonClosed.rigidMap_contraction_one`: the identity.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border relSign)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π') (K : Homotopy P' π' P π) {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ}
  {F : ℝ → ℝ → OrientedFrame o}

/-- **The constant data count the identity.** -/
theorem rigidMap_contraction_one [ConnectedSpace M] [Finite (IrreducibleCriticalClass P π)]
    (hF : ∀ t, F 1 t = e) (hc : c 1 = 0) (d : OrientationData P π)
    (hsw : ∀ a, IsSwitchable e (fun _ => hessian P π (d.rep a)) (d.framing a)
      ((d.framing a).transport (gaugeConj (1 : M → ℍ[ℝ])) (gaugeConj (1 : M → ℍ[ℝ])⁻¹))) :
    rigidMap (F 1) (contractionGradient H K T c 1) d = LinearMap.id := by
  classical
  rw [rigidMap, id_eq_matrixMap]
  refine congrArg matrixMap (funext fun a => funext fun b => ?_)
  obtain ⟨B, hB, -⟩ := (d.representative a).2
  have hB' : B.1 = d.rep a := hB
  have hα : IsConnection (d.rep a) := hB' ▸ B.2.1.1
  have hflow : IsFlowLine P π (d.rep a) (d.rep a) fun _ => d.rep a :=
    isFlowLine_const P π (hB' ▸ B.2.1)
  have hmem : (fun _ => d.rep a) ∈ rigidSolutions (F 1) (contractionGradient H K T c 1) d a a := by
    refine ⟨1, one_mem_gaugeGroup, ?_, fun u hu h0 => ?_⟩
    · rw [gaugeTransform_one_apply]
      exact (isPathSolution_contraction_one H K hF hc _ _ _).2 hflow
    · rw [pathLinearization_contraction_one H K hF hc] at h0
      exact eq_zero_of_linearizedOperator_const hα hu h0
  split_ifs with hab
  swap
  · have h0 : rigidSolutions (F 1) (contractionGradient H K T c 1) d a b = ∅ :=
      eq_empty_of_forall_notMem fun A ⟨g, hg, h, hinj⟩ =>
        hab (rigid_contraction_one_subset H K hF hc d hg h hinj).1
    rw [h0]
    simp [signedSum]
  subst hab
  have hop : (fun t => pathOperatorAt e (F 1) (contractionGradient H K T c 1) t
      ((fun _ => d.rep a) t)) = fun _ => hessian P π (d.rep a) := funext fun t =>
    pathOperatorAt_contraction_one H K hF hc t _
  have hset : rigidSolutions (F 1) (contractionGradient H K T c 1) d a a = {fun _ => d.rep a} :=
    Subset.antisymm (fun A ⟨g, hg, h, hinj⟩ =>
      (rigid_contraction_one_subset H K hF hc d hg h hinj).2) (singleton_subset_iff.2 hmem)
  set b₀ : Border (PairPath M) (PairPath M) := ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩
  have hb : IsPathFraming e (fun _ => hessian P π (d.rep a)) b₀ := by
    refine ⟨⟨0, rfl⟩, isFraming_of_level_zero rfl rfl ?_⟩
    rw [pathOperator_hessian_zero, coe_orientationSubmodule]
    exact existsUnique_linearizedOperator_const hα
  obtain ⟨s, -, hs⟩ := (hsw a).exists_isPathSign hb
  obtain rfl := isPathSign_const_eq_one d a (hsw a) rfl rfl hb hs
  have hsign : ∀ A ∈ rigidSolutions (F 1) (contractionGradient H K T c 1) d a a,
      IsRigidSign (F 1) (contractionGradient H K T c 1) d a a A 1 ∧
        ∀ σ, IsRigidSign (F 1) (contractionGradient H K T c 1) d a a A σ → σ = 1 := fun A hA => by
    obtain rfl : A = fun _ => d.rep a := by simpa [hset] using hA
    refine ⟨⟨hmem, 1, one_mem_gaugeGroup, ?_, b₀, rfl, rfl, ?_, ?_⟩, fun σ hσ => ?_⟩
    · rw [gaugeTransform_one_apply]
      exact (isPathSolution_contraction_one H K hF hc _ _ _).2 hflow
    · rw [hop]
      exact hb
    · rw [hop]
      exact hs
    · obtain ⟨-, g, hg, hsol, bA, hm, hn, hbA, hσ'⟩ := hσ
      rw [hop] at hbA hσ'
      have hend : gaugeTransform e g (d.rep a) = gaugeTransform e (1 : M → ℍ[ℝ]) (d.rep a) := by
        rw [gaugeTransform_one_apply]
        exact eq_of_isExpSmall_sub (c := 0) hsol.2.2.2.2 hflow.2.2.2.2
      rw [transport_gaugeConj_eq (isIrreducible_rep d a) hg one_mem_gaugeGroup hend] at hσ'
      exact isPathSign_const_eq_one d a (hsw a) hm hn hbA hσ'
  rw [signedSum_eq_finsum (s := fun _ => 1) hsign, hset, finsum_mem_singleton]

end FarTopology.InstantonClosed

end
