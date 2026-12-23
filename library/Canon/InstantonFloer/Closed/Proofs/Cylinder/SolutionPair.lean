/-
Auxiliary borders of regular solutions of index zero exist.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.AuxiliaryPair
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FrameEnds
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyMoving
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingFraming
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.SolutionSign

/-!
# Solution pairs

Along a solution of interpolating data between non-degenerate irreducible critical points without
kernel, whose moving equation reaches every bounded right hand side, the linearised operator is
bijective on the sections of the orientations: it is framed by the empty border.  Its complex
linear companion has ends with gaps of weights beside zero, so it has a complex framing.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_complexEnd_movingHessian`: the complex end.
* `FarTopology.InstantonClosed.Cylinder.exists_isComplexFraming_homotopy`: the complex framing.
* `FarTopology.InstantonClosed.Cylinder.exists_isSolutionPair`: the pair.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open Real (exp)
open SingularInstanton (Border)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π') {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))

omit [T2Space M] in
/-- Where the frame is `f` the term of the complex operator is as near to the complex end as the
term of the linearised operator is to the Hessian at the end. -/
theorem norm_complexTerm_sub_le {f : OrientedFrame o} (Q : PerturbationFamily f) (ρ : Q.Element)
    {c : Form M} (hc : IsConnection c) {s : ℝ} (hs : H.frame s = f)
    {B₀ : Completion (PairFields f) →L[ℝ] Completion (PairFields f)}
    (hB₀ : ∀ u : PairFields f, B₀ u = ((extendedHessianEnd isConnection_trivial u -
      hessianEnd Q ρ hc u : PairFields f) : Completion (PairFields f)))
    {L B₁ B₂ : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hL : ∀ u : PairFields f, L (frameFields e f u : Completion (PairFields e)) =
      (frameFields e f (extendedHessianEnd isConnection_trivial u -
        complexPart (pairIEnd f) (hessianEnd Q ρ hc) u + pairIEnd f u) : Completion (PairFields e)))
    (hB₁ : ∀ v : PairFields e, B₁ v = (homotopyTerm H s (hA s) v : Completion (PairFields e)))
    (hB₂ : ∀ v : PairFields e, B₂ v = (complexTerm H hA s v : Completion (PairFields e))) :
    ‖B₂ - L‖ ≤ ‖B₁ - movedTerm e f isConnection_trivial B₀‖ := by
  set T : End ℝ (PairFields e) := homotopyTerm H s (hA s) -
    (frameFields e f).toLinearEquiv.conj
      (extendedHessianEnd isConnection_trivial - hessianEnd Q ρ hc) with hTdef
  have hTu : ∀ u, T (frameFields e f u) = homotopyTerm H s (hA s) (frameFields e f u) -
      frameFields e f (extendedHessianEnd isConnection_trivial u - hessianEnd Q ρ hc u) :=
    fun u => by
    simp only [hTdef, LinearMap.sub_apply, LinearEquiv.conj_apply_apply,
      LinearIsometryEquiv.coe_toLinearEquiv, ← LinearIsometryEquiv.toLinearEquiv_symm,
      LinearIsometryEquiv.symm_apply_apply]
  have hT : ∀ v, ‖T v‖ ≤ ‖B₁ - movedTerm e f isConnection_trivial B₀‖ * ‖v‖ := fun v => by
    obtain ⟨u, rfl⟩ := (frameFields e f).surjective v
    have h : (B₁ - movedTerm e f isConnection_trivial B₀)
        (frameFields e f u : Completion (PairFields e)) =
        (T (frameFields e f u) : Completion (PairFields e)) := by
      rw [hTu, Completion.coe_sub, _root_.sub_apply, hB₁, movedTerm_trivial_coe, hB₀,
        completionCongr_coe]
    rw [← Completion.norm_coe, ← Completion.norm_coe (frameFields e f u), ← h]
    exact ContinuousLinearMap.le_opNorm _ _
  refine norm_le_of_forall_coe (norm_nonneg _) fun v => ?_
  obtain ⟨u, rfl⟩ := (frameFields e f).surjective v
  have h : complexTerm H hA s (frameFields e f u) -
      frameFields e f (extendedHessianEnd isConnection_trivial u -
        complexPart (pairIEnd f) (hessianEnd Q ρ hc) u + pairIEnd f u) =
      complexPart (pairIEnd e) T (frameFields e f u) := by
    have h1 : complexPart (pairIEnd e) (frameHessian e f) (frameFields e f u) =
        frameFields e f (complexPart (pairIEnd f) (extendedHessianEnd isConnection_trivial) u) :=
      by
      rw [frameHessian, frameFields_complexPart, LinearIsometryEquiv.symm_apply_apply]
    have h2 : frameHessian e f (frameFields e f u) =
        frameFields e f (extendedHessianEnd isConnection_trivial u) := by
      rw [frameHessian_apply, LinearIsometryEquiv.symm_apply_apply]
    have h3 := hTu (pairIEnd f u)
    rw [frameFields_pairIEnd] at h3
    simp only [complexTerm, hs, LinearMap.add_apply, LinearMap.sub_apply, h1, h2]
    simp only [complexPart_apply, hTu, h3, map_add, map_sub, map_smul, frameFields_pairIEnd]
    module
  rw [_root_.sub_apply, hB₂, hL, ← Completion.coe_sub, Completion.norm_coe, h]
  exact norm_complexPart_le hT _

/-- **The complex end of interpolating data**: a gap beside zero, and the nearness of the term. -/
theorem exists_complexEnd_movingHessian {f : OrientedFrame o} (Q : PerturbationFamily f)
    (ρ : Q.Element) {c : Form M} (hc : IsConnection c) {t₀ : ℝ} (ht₀ : H.frame t₀ = f)
    {B₀ : Completion (PairFields f) →L[ℝ] Completion (PairFields f)}
    (hB₀ : ∀ u : PairFields f, B₀ u = ((extendedHessianEnd isConnection_trivial u -
      hessianEnd Q ρ hc u : PairFields f) : Completion (PairFields f))) :
    ∃ (L : Completion (PairFields e) →L[ℝ] Completion (PairFields e)) (γ : ℝ),
      IsEndGap toCompletion (movingHessian e H.frame t₀)
        (L - γ • ContinuousLinearMap.id ℝ (Completion (PairFields e))) γ ∧
      ∀ s, H.frame s = f →
        ∀ B₁ B₂ : Completion (PairFields e) →L[ℝ] Completion (PairFields e),
          (∀ v : PairFields e, B₁ v = (homotopyTerm H s (hA s) v : Completion (PairFields e))) →
          (∀ v : PairFields e, B₂ v = (complexTerm H hA s v : Completion (PairFields e))) →
          ‖B₂ - L‖ ≤ ‖B₁ - movedTerm e f isConnection_trivial B₀‖ := by
  obtain ⟨γ, hγ, hl⟩ := exists_gap_eigenvalues
    (solvableOperator_complexPart_hessianEnd Q ρ hc).toRegularOperator
  obtain ⟨Bc, -, -, hBc, hgap⟩ := exists_isEndGap_complexEnd Q ρ hc
    (isConnection_trivial (M := M))
  refine ⟨movedTerm e f isConnection_trivial
      (Bc - γ • ContinuousLinearMap.id ℝ (Completion (PairFields f))) +
    γ • ContinuousLinearMap.id ℝ (Completion (PairFields e)), γ, ?_,
    fun s hs B₁ B₂ hB₁ hB₂ => norm_complexTerm_sub_le H hA Q ρ hc hs hB₀ (fun u => ?_) hB₁ hB₂⟩
  · rw [add_sub_cancel_right]
    exact isEndGap_movingHessian e f isConnection_trivial ht₀ (hgap γ γ hγ fun ν u h h0 => by
      rw [show -ν - γ = -(ν + γ) by ring, abs_neg]
      exact (hl ν u h h0).2)
  · rw [_root_.add_apply, movedTerm_trivial_coe, _root_.sub_apply, hBc, smul_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, ← Completion.coe_smul,
      ← Completion.coe_sub, completionCongr_coe, ← Completion.coe_smul, ← Completion.coe_add,
      ← map_smul, ← map_add, sub_add_cancel]

omit [T2Space M] in
/-- The term of an end in the first frame is not moved. -/
theorem movedTerm_self {c : Form M} {hc : IsConnection c}
    {Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hBm : ∀ u : PairFields e, Bm u = ((extendedHessianEnd isConnection_trivial u -
      hessianEnd P π hc u : PairFields e) : Completion (PairFields e))) :
    movedTerm e e isConnection_trivial Bm = Bm :=
  ContinuousLinearMap.coeFn_injective
    (eq_of_forall_coe (movedTerm e e isConnection_trivial Bm).continuous Bm.continuous fun u => by
      conv_lhs => rw [← frameFields_self e u]
      rw [movedTerm_trivial_coe, hBm, completionCongr_coe, frameFields_self])

variable [ConnectedSpace M] {α β : Form M}

include hA in
/-- **The complex linear operator has a complex framing** along any path of connections whose
term tends exponentially to the terms of two ends. -/
theorem exists_isComplexFraming_homotopy (hα : IsConnection α) (hβ : IsConnection β)
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : IsZeroOrderPath isConnection_trivial (fun t => homotopyTerm H t (hA t)) B)
    {Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hBm : ∀ u : PairFields e, Bm u = ((extendedHessianEnd isConnection_trivial u -
      hessianEnd P π hα u : PairFields e) : Completion (PairFields e)))
    {Bp : Completion (PairFields e') →L[ℝ] Completion (PairFields e')}
    (hBp : ∀ u : PairFields e', Bp u = ((extendedHessianEnd isConnection_trivial u -
      hessianEnd P' π' hβ u : PairFields e') : Completion (PairFields e')))
    {κ C : ℝ} (hκ : 0 < κ) (hm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * exp (κ * t))
    (hp : ∀ t, 0 ≤ t → ‖B t - movedTerm e e' isConnection_trivial Bp‖ ≤ C * exp (-κ * t)) :
    ∃ c : Border (PairPath M) (PairPath M),
      c.IsComplexFraming (pathOperator (fun t => H.operatorAt t (A t)) fun _ => 1)
        (fun u t => pairI (u t)) (fun u t => pairI (u t)) (orientationSections e)
        (orientationSections e) (evalForms M) := by
  have hl : ∀ t, t ≤ -(1 : ℝ) → H.frame t = H.frame (-1) := fun t ht => by
    rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)]
  have hr : ∀ t, (1 : ℝ) ≤ t → H.frame t = H.frame 1 := fun t ht => by
    rw [H.frame_right t ht, H.frame_right 1 le_rfl]
  have hm1 : H.frame (-1) = e := H.frame_left (-1) (by norm_num)
  have hp1 : H.frame 1 = e' := H.frame_right 1 le_rfl
  have hU := orientationSubmodule_le_smoothPaths (e := e)
  have hmove := movedTerm_self hBm
  obtain ⟨B', hB'⟩ := exists_isZeroOrderPath_complexTerm H hA hB
  obtain ⟨Lp, γp, hgapp, hLp⟩ :=
    exists_complexEnd_movingHessian H hA P' π' hβ hp1 hBp
  obtain ⟨Lm, γm, hgapm, hLm⟩ :=
    exists_complexEnd_movingHessian H hA P π hα hm1 hBm
  set C' := |C| + (‖B'‖ + ‖Lp‖ + ‖Lm‖) * exp κ
  have hC : ∀ {s : ℝ}, C * exp s ≤ C' * exp s := fun {s} => mul_le_mul_of_nonneg_right
    ((le_abs_self C).trans (le_add_of_nonneg_right (by positivity))) (Real.exp_pos _).le
  obtain ⟨hmaps, hker', hcok⟩ :=
    (isMovingOperator_complexOperator H hA).exists_finite_orientation (C := C')
      H.smooth_frame hl hr hB' hκ (fun t ht => by
        rcases le_total 1 t with h | h
        · exact ((hLp t (H.frame_right t h) (B t) (B' t) (hB.apply_coe t)
            (hB'.apply_coe t)).trans (hp t ht)).trans hC
        · refine (norm_sub_le _ _).trans (((add_le_add (B'.norm_coe_le_norm t) le_rfl).trans
            (le_add_of_nonneg_right (norm_nonneg Lm))).trans ?_)
          rw [show C' * exp (-κ * t) = |C| * exp (-κ * t) +
            (‖B'‖ + ‖Lp‖ + ‖Lm‖) * (exp κ * exp (-κ * t)) by simp only [C']; ring]
          refine (le_mul_of_one_le_right (by positivity) ?_).trans
            (le_add_of_nonneg_left (by positivity))
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith))
      (fun t ht => ((hLm t (H.frame_left t ht) (B t) (B' t) (hB.apply_coe t)
        (hB'.apply_coe t)).trans (by rw [hmove]; exact hm t ht)).trans hC) hgapp hgapm
  have hlin : IsLinearMap ℝ fun u : orientationSubmodule e =>
      fun t => pairI ((u : PairPath M) t) :=
    ⟨fun u v => funext fun t => pairI_add _ _, fun r u => funext fun t => pairI_smul r _⟩
  have hJJ : ∀ u ∈ orientationSubmodule e, (fun t => pairI (pairI (u t))) = -u :=
    fun u hu => funext fun t => by
      have h := toPair_smoothField (e := e) (⟨u, hU hu⟩ : smoothPaths M) t
      simp only at h
      simp only [Pi.neg_apply]
      rw [← h, ← toPair_pairIEnd, ← toPair_pairIEnd, pairIEnd_pairIEnd, map_neg]
  obtain ⟨c, hc⟩ := exists_isComplexFraming
    (JT := fun u t => pairI (u t)) (J := fun u t => pairI (u t))
    (isLinearMap_complexOperator H hA hU) hmaps hker' hcok
    hlin (fun u hu => pairI_mem_orientationSubmodule isConnection_trivial hu) hJJ
    hlin (fun u hu => pairI_mem_orientationSubmodule isConnection_trivial hu) hJJ
    (fun u hu => complexOperator_pairI H hA (hU hu))
    (fun q hq => isLinearMap_evalForms _ hq) (fun u _ hq => eq_zero_of_evalForms hq)
    fun q hq => neg_evalForms_pairI hq
  rw [coe_orientationSubmodule] at hc
  exact ⟨c, hc⟩

/-- **Solution pairs exist.**  A solution without kernel between non-degenerate irreducible
critical points whose moving equation reaches every bounded right hand side has a pair of
auxiliary borders. -/
theorem exists_isSolutionPair (hα : α ∈ criticalSet P π) (hβ : β ∈ criticalSet P' π')
    (hirrα : IsIrreducible e α) (hirrβ : IsIrreducible e' β) (hndα : IsNondegenerate P π α)
    (hndβ : IsNondegenerate P' π' β) (hflow : H.IsFlowLine α β A)
    (hker : ∀ u ∈ sections e, H.linearizedOperator A u = 0 → u = 0)
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : IsZeroOrderPath isConnection_trivial (fun t => homotopyTerm H t (hflow.1 t)) B)
    {Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hBm : ∀ u : PairFields e, Bm u = ((extendedHessianEnd isConnection_trivial u -
      hessianEnd P π hα.1 u : PairFields e) : Completion (PairFields e)))
    {Bp : Completion (PairFields e') →L[ℝ] Completion (PairFields e')}
    (hBp : ∀ u : PairFields e', Bp u = ((extendedHessianEnd isConnection_trivial u -
      hessianEnd P' π' hβ.1 u : PairFields e') : Completion (PairFields e')))
    {κ C : ℝ} (hκ : 0 < κ) (hm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * exp (κ * t))
    (hp : ∀ t, 0 ≤ t → ‖B t - movedTerm e e' isConnection_trivial Bp‖ ≤ C * exp (-κ * t))
    (htop : pathRightHandSides toCompletion (movingHessian e H.frame) B = ⊤) :
    ∃ bA c, IsSolutionPair H bA c A := by
  have hl : ∀ t, t ≤ -(1 : ℝ) → H.frame t = H.frame (-1) := fun t ht => by
    rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)]
  have hr : ∀ t, (1 : ℝ) ≤ t → H.frame t = H.frame 1 := fun t ht => by
    rw [H.frame_right t ht, H.frame_right 1 le_rfl]
  have hm1 : H.frame (-1) = e := H.frame_left (-1) (by norm_num)
  have hp1 : H.frame 1 = e' := H.frame_right 1 le_rfl
  have hU := orientationSubmodule_le_smoothPaths (e := e)
  have hmove := movedTerm_self hBm
  -- the linearised operator
  obtain ⟨μp, -, hgp⟩ := exists_isEndGap_hessian isConnection_trivial hβ.1
    (injective_hessianEnd_of_isNondegenerate hβ.1 hirrβ hndβ) hBp
  obtain ⟨μm, -, hgm⟩ := exists_isEndGap_hessian isConnection_trivial hα.1
    (injective_hessianEnd_of_isNondegenerate hα.1 hirrα hndα) hBm
  have hgm' := isEndGap_movingHessian e e isConnection_trivial hm1 hgm
  rw [hmove] at hgm'
  have hlinA := isLinearMap_homotopyOperator H hflow.1 hU
  obtain ⟨hmapsA, huniq⟩ := (isMovingOperator_linearizedOperator H hflow.1).bijective_orientation
    H.smooth_frame hl hr hB hκ hp hm (isEndGap_movingHessian e e' isConnection_trivial hp1 hgp)
    hgm' htop hlinA hker
  let bA : Border (PairPath M) (PairPath M) := ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩
  have hbA : bA.IsFraming (H.linearizedOperator A) (orientationSections e) (orientationSections e)
      (evalForms M) := by
    refine ⟨fun j => Fin.elim0 j, fun i => Fin.elim0 i, fun u _ v _ => funext fun i => Fin.elim0 i,
      fun s u _ => funext fun i => Fin.elim0 i, fun f hf y => ?_⟩
    rw [← coe_orientationSubmodule] at hf ⊢
    obtain ⟨u, ⟨hu, hDu⟩, hu'⟩ := huniq f hf
    refine ⟨(u, Fin.elim0), ⟨hu, Prod.ext ?_ (funext fun i => Fin.elim0 i)⟩, fun x hx => ?_⟩
    · exact (add_zero _).trans hDu
    · exact Prod.ext (hu' x.1 ⟨hx.1, (add_zero _).symm.trans (congrArg Prod.fst hx.2)⟩)
        (funext fun j => Fin.elim0 j)
  -- the complex linear operator
  obtain ⟨c, hc⟩ := exists_isComplexFraming_homotopy H hflow.1 hα.1 hβ.1 hB hBm hBp hκ hm hp
  exact ⟨bA, c, rfl, rfl, hbA, hc⟩

end FarTopology.InstantonClosed.Cylinder

end
