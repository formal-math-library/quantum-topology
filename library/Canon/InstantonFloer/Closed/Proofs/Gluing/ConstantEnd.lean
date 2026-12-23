/-
The end of a contraction at the constant data: its half-line and its sign.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.ConstantOperator
import Canon.InstantonFloer.Closed.Proofs.Gluing.ConstantSign
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ParameterEnds
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ParametrisedSign
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.SolutionPathSign

/-!
# The constant end of a contraction

Near the end `1` of the parameter a contraction is the constant data, so the constant solution at
the representative of a class gives a half-line of the moduli space, along which the increasing
parameter has the sign `1`.

* `FarTopology.InstantonClosed.isPathSign_const_eq_one`: the constant path counts `1`.
* `FarTopology.InstantonClosed.exists_halfLine_constant_end`: the half-line and its sign.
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

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The trivial gauge transformation fixes every connection. -/
theorem gaugeTransform_one_apply (A : Form M) : gaugeTransform e (1 : M → ℍ[ℝ]) A = A := by
  funext i x
  simp [gaugeTransform, Pi.one_def, OrientedFrame.deriv, Manifold.frameDeriv_fun_const]

/-- **The constant path at a representative counts `1`.** -/
theorem isPathSign_const_eq_one [ConnectedSpace M] (d : OrientationData P π)
    (a : IrreducibleCriticalClass P π) {b : Border (PairPath M) (PairPath M)}
    (h : IsSwitchable e (fun _ => hessian P π (d.rep a)) (d.framing a)
      ((d.framing a).transport (gaugeConj (1 : M → ℍ[ℝ])) (gaugeConj (1 : M → ℍ[ℝ])⁻¹)))
    (hm : b.m = 0) (hn : b.n = 0) (hb : IsPathFraming e (fun _ => hessian P π (d.rep a)) b)
    {s : ℤ} (hs : IsPathSign e (fun _ => hessian P π (d.rep a)) b (d.framing a)
      ((d.framing a).transport (gaugeConj (1 : M → ℍ[ℝ])) (gaugeConj (1 : M → ℍ[ℝ])⁻¹)) s) :
    s = 1 := by
  obtain ⟨B, hB, -⟩ := (d.representative a).2
  have hB' : B.1 = d.rep a := hB
  have hα : IsConnection (d.rep a) := hB' ▸ B.2.1.1
  obtain ⟨C, hf, hc⟩ := exists_constantData P π
  have hid : (d.framing a).transport (gaugeConj (1 : M → ℍ[ℝ]))
      (gaugeConj (1 : M → ℍ[ℝ])⁻¹) = d.framing a := by
    rw [inv_one, show gaugeConj (1 : M → ℍ[ℝ]) = id by funext u t; simp [gaugeConj]]
    obtain ⟨m, n, φ, R, N⟩ := d.framing a
    rfl
  have hcomplex := existsUnique_complexOperator_const (P := P) (π := π) hα
  set c₀ : Border (PairPath M) (PairPath M) := Border.ofComplex (fun u t => pairI (u t)) 0 0
    Fin.elim0 (fun _ => Fin.elim0) 0
  have hc₀ : IsPathComplexFraming e (fun _ => hessian P π (d.rep a)) c₀ := by
    rw [IsPathComplexFraming, coe_orientationSubmodule]
    exact ⟨0, 0, _, _, _, rfl, fun _ _ i => i.elim0, isFraming_of_level_zero rfl rfl hcomplex⟩
  have hop : (fun t => C.operatorAt t ((fun _ => d.rep a) t)) =
      fun _ => hessian P π (d.rep a) := funext fun t => operatorAt_constantData hf hc t _
  have hmem : ((fun _ => d.rep a), (1 : M → ℍ[ℝ])) ∈ C.indexZeroSolutions d d a a :=
    ⟨one_mem_gaugeGroup, by
      rw [gaugeTransform_one_apply, isFlowLine_constantData_iff hf hc]
      exact isFlowLine_const P π (hB' ▸ B.2.1), fun u hu h0 =>
      eq_zero_of_linearizedOperator_const hα hu
        (by rw [← linearizedOperator_constantData hf hc]; exact h0)⟩
  refine (isSolutionSign_constantData_iff hf hc d a
    (existsUnique_linearizedOperator_const hα) hcomplex h.framed (fun c hcc => ?_) s).1
    (isSolutionSign_of_isPathSign hmem hm hn (by rw [hop]; exact hb) (by rw [hop]; exact hs))
  have hcc' : IsPathComplexFraming e (fun _ => hessian P π (d.rep a)) c := by
    rw [IsPathComplexFraming, coe_orientationSubmodule]
    exact hcc
  have key := h.relSign_late c c₀ hcc' hc₀
  rw [hid] at key
  filter_upwards [key] with T hT
  rwa [show gluedBorder c₀ (d.framing a) (-T, T) =
      (d.framing a).transport (shift T) (shift (-T)) from append_eq_of_level_zero rfl rfl _] at hT

variable (H : Homotopy P π P' π') (K : Homotopy P' π' P π) {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ}
  {F : ℝ → ℝ → OrientedFrame o}

omit [T2Space M] [CompactSpace M] in
/-- At the end of a contraction the path of operators along a path is that of the Hessians. -/
theorem pathOperatorAt_contraction_one (hF : ∀ t, F 1 t = e) (hc : c 1 = 0) (t : ℝ) (A : Form M) :
    pathOperatorAt e (F 1) (contractionGradient H K T c 1) t A = hessian P π A := by
  funext u
  simp only [pathOperatorAt, hessian]
  rw [pathGradient_contraction_one H K hF hc, funext hF, pathVelocity_const, matForm_zero]
  simp only [Matrix.trace_zero, zero_smul, add_zero]
  rfl

/-- **The constant end of a contraction**: a half-line in the moduli space at the parameters
tending to `1`, along each point of which the increasing parameter has the sign `1`. -/
theorem exists_halfLine_constant_end [ConnectedSpace M] (hF : ∀ r, 3 / 4 ≤ r → F r = F 1)
    (hF1 : ∀ t, F 1 t = e) (hc : ∀ r, 3 / 4 ≤ r → c r = 0) (d : OrientationData P π)
    (a : IrreducibleCriticalClass P π)
    (h : IsSwitchable e (fun _ => hessian P π (d.rep a)) (d.framing a)
      ((d.framing a).transport (gaugeConj (1 : M → ℍ[ℝ])) (gaugeConj (1 : M → ℍ[ℝ])⁻¹))) :
    ∃ f : ℝ → parametrisedModuli H K T c F d a a,
      (∀ τ, (f τ).1.1 = 1 - (max τ 5)⁻¹ ∧ ∀ t x i, (f τ).1.2 (t, x) i = d.rep a i x) ∧
      ContinuousOn f (Ici 5) ∧ InjOn f (Ici 5) ∧
      (∀ S, IsCompact S → ∀ᶠ τ in atTop, f τ ∉ S) ∧
      ∀ τ, IsParameterSign e
        (fun t => pathOperatorAt e (F (f τ).1.1) (contractionGradient H K T c (f τ).1.1) t
          (d.rep a))
        (parameterColumn e F (contractionGradient H K T c) (f τ).1.1 fun _ => d.rep a)
        (d.framing a) ((d.framing a).transport (gaugeConj (1 : M → ℍ[ℝ]))
          (gaugeConj (1 : M → ℍ[ℝ])⁻¹)) 1 0 1 := by
  obtain ⟨B, hB, -⟩ := (d.representative a).2
  have hB' : B.1 = d.rep a := hB
  have hα : IsConnection (d.rep a) := hB' ▸ B.2.1.1
  have hflow : IsFlowLine P π (d.rep a) (d.rep a) fun _ => d.rep a :=
    isFlowLine_const P π (hB' ▸ B.2.1)
  obtain ⟨f, hf, hfc, hfi, hleave⟩ := exists_halfLine_constant (H := H) (K := K) (T := T) hF hF1 hc
    d a hflow fun u hu h0 => eq_zero_of_linearizedOperator_const hα hu h0
  refine ⟨f, hf, hfc, hfi, hleave, fun τ => ?_⟩
  have hr : (f τ).1.1 ∈ Ioi (3 / 4 : ℝ) := by
    have h5 : (5 : ℝ) ≤ max τ 5 := le_max_right _ _
    have h2 : (max τ 5)⁻¹ ≤ 1 / 5 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) h5
    rw [(hf τ).1]
    show (3 : ℝ) / 4 < 1 - (max τ 5)⁻¹
    linarith
  have hG : ∀ r ∈ Ioi (3 / 4 : ℝ),
      contractionGradient H K T c r = contractionGradient H K T c 1 := fun r hr' =>
    contractionGradient_congr H K (contractionStep_eq_of_notMem.2 (le_of_lt hr'))
      ((hc r (le_of_lt hr')).trans (hc 1 (by norm_num)).symm)
  have hev : ∀ᶠ s in 𝓝 (f τ).1.1, F s = F (f τ).1.1 ∧
      contractionGradient H K T c s = contractionGradient H K T c (f τ).1.1 := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
    exact ⟨(hF s (le_of_lt hs)).trans (hF _ (le_of_lt hr)).symm, (hG s hs).trans (hG _ hr).symm⟩
  have hop : (fun t => pathOperatorAt e (F (f τ).1.1) (contractionGradient H K T c (f τ).1.1) t
      (d.rep a)) = fun _ => hessian P π (d.rep a) := funext fun t => by
    rw [hF _ (le_of_lt hr), hG _ hr, pathOperatorAt_contraction_one H K hF1 (hc 1 (by norm_num))]
  have hcol : parameterColumn e F (contractionGradient H K T c) (f τ).1.1 (fun _ => d.rep a) ∈
      orientationSubmodule e := by
    have h0 : parameterColumn e F (contractionGradient H K T c) (f τ).1.1 (fun _ => d.rep a) =
        0 := by
      funext t
      simp only [parameterColumn, deriv_pathField_eq_zero_of_eventually hev]
      exact neg_zero
    rw [h0]
    exact Submodule.zero_mem _
  rw [hop]
  set b₀ : Border (PairPath M) (PairPath M) :=
    ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩
  have hb : IsPathFraming e (fun _ => hessian P π (d.rep a)) b₀ := by
    refine ⟨⟨0, rfl⟩, isFraming_of_level_zero rfl rfl ?_⟩
    rw [pathOperator_hessian_zero, coe_orientationSubmodule]
    exact existsUnique_linearizedOperator_const hα
  obtain ⟨s, -, hs⟩ := h.exists_isPathSign hb
  obtain rfl := isPathSign_const_eq_one d a h rfl rfl hb hs
  have : Nonempty M := ConnectedSpace.toNonempty
  exact isParameterSign_of_rigid h hcol rfl rfl hb hs

end FarTopology.InstantonClosed

end
