/-
The kernel of a regular solution of interpolating data has the dimension of a difference of flows.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyReverse
import Canon.InstantonFloer.Closed.Proofs.Grading.IndexZero
import Canon.InstantonFloer.Closed.Proofs.Trajectory.CrossingSides
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingCokernel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ModuliSpace
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The dimension of the kernel along interpolating data

Let `B` extend the term of the linearised operator along a solution between irreducible critical
points, converge to those of the ends, and let every bounded solution of the moving equation and
of the reversed equation come from a decaying section.  For regular data the reversed equation has
no solution, so the equation is onto and its solutions, the fields of the kernel on sections,
have as dimension the index, which is the difference of the flows to the ends.

## Main results

* `FarTopology.InstantonClosed.finrank_pathSolutions_eq_flow_sub`: the dimension.
* `FarTopology.InstantonClosed.exists_images_pathSolutions`: kernel sections and bounded solutions.
* `FarTopology.InstantonClosed.isIndexOneSolution_iff_finrank`: index one on bounded paths.
* `FarTopology.InstantonClosed.finrank_pathSolutions_eq_zero`: index zero on bounded paths.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- A space that two injective maps identify with a set of vectors is a line if and only if the
set is one. -/
theorem finrank_eq_one_iff_of_images {X Y W : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] [AddCommGroup W] [Module ℝ W] {T : Set X} {f : X →ₗ[ℝ] W} {g : Y →ₗ[ℝ] W}
    (hf : Function.Injective f) (hg : Function.Injective g) (hto : ∀ u ∈ T, ∃ y, g y = f u)
    (hfrom : ∀ y, ∃ u ∈ T, f u = g y) :
    finrank ℝ Y = 1 ↔ ∃ v ∈ T, v ≠ 0 ∧ ∀ u ∈ T, ∃ r : ℝ, u = r • v := by
  constructor
  · intro h
    obtain ⟨y, hy, hspan⟩ := finrank_eq_one_iff'.1 h
    obtain ⟨v, hv, hvy⟩ := hfrom y
    refine ⟨v, hv, fun h0 => hy (hg (by simp [← hvy, h0])), fun u hu => ?_⟩
    obtain ⟨z, hz⟩ := hto u hu
    obtain ⟨r, hr⟩ := hspan z
    exact ⟨r, hf (by rw [← hz, ← hr, map_smul, map_smul, hvy])⟩
  · rintro ⟨v, hv, hv0, hspan⟩
    obtain ⟨y, hy⟩ := hto v hv
    refine finrank_eq_one y (fun h0 => hv0 (hf (by simp [← hy, h0]))) fun z => ?_
    obtain ⟨u, hu, huz⟩ := hfrom z
    obtain ⟨r, hr⟩ := hspan u hu
    exact ⟨r, hg (by rw [← huz, hr, map_smul, map_smul, hy])⟩

omit [T2Space M] in
/-- A symmetric operator of the fields extends to a self-adjoint one. -/
theorem adjoint_eq_self_of_coe {f : OrientedFrame o}
    {L : Completion (PairFields f) →L[ℝ] Completion (PairFields f)} {S : End ℝ (PairFields f)}
    (hL : ∀ v : PairFields f, L v = (S v : Completion (PairFields f))) (hS : S.IsSymmetric) :
    ContinuousLinearMap.adjoint L = L := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun p q => ?_).symm
  induction p, q using Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih v w => rw [hL, hL, Completion.inner_coe, Completion.inner_coe, hS v w]

/-- The moved term of a self-adjoint end is self-adjoint. -/
theorem adjoint_movedTerm_trivial (e f : OrientedFrame o)
    {L : Completion (PairFields f) →L[ℝ] Completion (PairFields f)}
    (hL : ContinuousLinearMap.adjoint L = L) :
    ContinuousLinearMap.adjoint (movedTerm e f isConnection_trivial L) =
      movedTerm e f isConnection_trivial L := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun p q => ?_).symm
  set U := completionCongr (frameFields e f)
  obtain ⟨p, rfl⟩ := U.surjective p
  obtain ⟨q, rfl⟩ := U.surjective q
  have h : ⟪L p, q⟫ = ⟪p, L q⟫ := by
    conv_lhs => rw [← hL, ContinuousLinearMap.adjoint_inner_left]
  rw [movedTerm_apply, movedTerm_apply, LinearIsometryEquiv.inner_map_map,
    LinearIsometryEquiv.inner_map_map, add_apply, add_apply, inner_add_left, inner_add_right,
    inner_connectionTerm f isConnection_trivial, h]

omit [T2Space M] in
/-- The adjoint of a path, reversed, tends to self-adjoint ends the other way round. -/
theorem exists_adjointPath_ends
    (B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
    {Bm Bp : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hm : Tendsto B atBot (𝓝 Bm)) (hp : Tendsto B atTop (𝓝 Bp))
    (hsm : ContinuousLinearMap.adjoint Bm = Bm) (hsp : ContinuousLinearMap.adjoint Bp = Bp) :
    ∃ B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫) ∧ Tendsto B' atTop (𝓝 Bm) ∧
        Tendsto B' atBot (𝓝 Bp) := by
  set adj := ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Completion (PairFields e))
    (F := Completion (PairFields e))
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun t => adj (B (-t)))
      (adj.continuous.comp (B.continuous.comp continuous_neg)) ‖B‖
      fun t => (adj.norm_map _).trans_le (B.norm_coe_le_norm _),
    fun t p q => ContinuousLinearMap.adjoint_inner_left (B (-t)) q p,
    hsm ▸ (adj.continuous.tendsto Bm).comp (hm.comp tendsto_neg_atTop_atBot),
    hsp ▸ (adj.continuous.tendsto _).comp (hp.comp tendsto_neg_atBot_atTop)⟩

variable (H : Homotopy P π P' π') {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  (hB : ∀ t (v : PairFields e), B t (v : Completion (PairFields e)) =
    (homotopyTerm H t (hA t) v : Completion (PairFields e)))

include hB

/-- The fields of a kernel section are a decaying strong solution. -/
theorem exists_isStrongPath_movingField {u : smoothPaths M} (hu : (u : PairPath M) ∈ sections e)
    (hDu : ∀ t, H.linearizedOperator A (u : PairPath M) t = 0) :
    ∃ x : ℝ →ᵇ Completion (PairFields e),
      (∀ t, x t = (movingField H u t : Completion (PairFields e))) ∧
        IsWeakPath toCompletion (movingHessian e H.frame) B 0 x ∧
          IsStrongPath toCompletion (movingHessian e H.frame) B x :=
  exists_isStrongPath_damped H hA (d := 0) contDiff_const
    (fun t v => by simp [hB, dampedTerm]) hu
    fun t => by simp [hDu, Prod.mk_zero_zero]

variable [ConnectedSpace M]

/-- **The equation of regular data is onto**, whatever its kernel. -/
theorem pathRightHandSides_eq_top_of_isRegular (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    {α β : Form M}
    (hα : α ∈ criticalSet P π ∧ IsIrreducible e α)
    (hβ : β ∈ criticalSet P' π' ∧ IsIrreducible e' β) (hflow : H.IsFlowLine α β A)
    (hreg : H.IsRegular) (hD : ∀ u ∈ sections e, H.linearizedOperator A u ∈ smoothPaths M)
    {Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hBm : ∀ u : PairFields e, Bm u = ((extendedHessianEnd isConnection_trivial u -
      hessianEnd P π hα.1.1 u : PairFields e) : Completion (PairFields e)))
    {Bp : Completion (PairFields e') →L[ℝ] Completion (PairFields e')}
    (hBp : ∀ u : PairFields e', Bp u = ((extendedHessianEnd isConnection_trivial u -
      hessianEnd P' π' hβ.1.1 u : PairFields e') : Completion (PairFields e')))
    (hm : Tendsto B atBot (𝓝 Bm))
    (hp : Tendsto B atTop (𝓝 (movedTerm e e' isConnection_trivial Bp)))
    (hsec : ∀ x : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (movingHessian e H.frame) B 0 x →
        ∃ u : smoothPaths M, (u : PairPath M) ∈ sections e ∧
          (∀ t, H.linearizedOperator A (u : PairPath M) t = 0) ∧
            ∀ t, (movingField H u t : Completion (PairFields e)) = x t)
    (hsec' : ∀ B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫) → ∀ x : ℝ →ᵇ Completion (PairFields e),
        IsWeakPath toCompletion (fun t => movingHessian e H.frame (-t)) B' 0 x →
          ∃ c : smoothPaths M, (c : PairPath M) ∈ sections e ∧
            ∀ t, (smoothField e c t : Completion (PairFields e)) = x (-t))
    {δ δ' : ℝ} (hδ : IsShift P π δ) (hδ' : IsShift P' π' δ') :
    pathRightHandSides toCompletion (movingHessian e H.frame) B = ⊤ := by
  have hαi : Function.Injective (hessianEnd P π hα.1.1) := by
    simpa using injective_hessianEnd_sub P π hα.1.1 hδ hα (c := 0) (left_mem_Icc.2 hδ.1.le)
  have hβi : Function.Injective (hessianEnd P' π' hβ.1.1) := by
    simpa using injective_hessianEnd_sub P' π' hβ.1.1 hδ' hβ (c := 0) (left_mem_Icc.2 hδ'.1.le)
  have hA0 : movingHessian e H.frame 0 =
      -(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd isConnection_trivial) := by
    rw [movingHessian, H.frame_left 0 le_rfl, frameHessian_self]
  obtain ⟨Gm, hGm⟩ := exists_isEndOperator_hessian isConnection_trivial hα.1.1 hαi hBm
  rw [← hA0] at hGm
  obtain ⟨G', hG'⟩ := exists_isEndOperator_hessian isConnection_trivial hβ.1.1 hβi hBp
  obtain ⟨Gp, hGp⟩ :=
    exists_isEndOperator_movingHessian e e' isConnection_trivial (H.frame_right 1 le_rfl) hG'
  obtain ⟨c, hc, hgap⟩ := exists_gap_frameHessian hM H.frame H.smooth_frame
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  have hclamp : movingHessian e H.frame =
      fun t => movingHessian e H.frame (max 0 (min 1 t)) := funext fun t => by
    rcases le_total t 0 with h | h
    · rw [max_eq_left ((min_le_right _ _).trans h), movingHessian, movingHessian,
        H.frame_left t h, H.frame_left 0 le_rfl]
    rcases le_total 1 t with h1 | h1
    · rw [min_eq_left h1, max_eq_right zero_le_one, movingHessian, movingHessian,
        H.frame_right t h1, H.frame_right 1 le_rfl]
    · rw [min_eq_right h1, max_eq_right h]
  obtain ⟨B', hadj, hB'p, hB'm⟩ := exists_adjointPath_ends B hm hp
    (adjoint_eq_self_of_coe (S := extendedHessianEnd isConnection_trivial - hessianEnd P π hα.1.1)
      hBm ((isSymmetric_extendedHessianEnd isConnection_trivial).sub
        (isSymmetric_hessianEnd P π hα.1.1)))
    (adjoint_movedTerm_trivial e e' (adjoint_eq_self_of_coe
      (S := extendedHessianEnd isConnection_trivial - hessianEnd P' π' hβ.1.1) hBp
      ((isSymmetric_extendedHessianEnd isConnection_trivial).sub
        (isSymmetric_hessianEnd P' π' hβ.1.1))))
  have hrev : ∀ x : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (fun t => movingHessian e H.frame (-t)) B' 0 x → x = 0 :=
    fun x hx => by
    obtain ⟨c, hc, hcx⟩ := hsec' B' hadj x hx
    exact eq_zero_of_reversed_section H hα.1 hβ.1 hflow hreg hD hB hadj hx hc hcx
  have hstrong : ∀ x : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (movingHessian e H.frame) B 0 x →
        IsStrongPath toCompletion (movingHessian e H.frame) B x := fun x hx => by
    obtain ⟨u, hu, hDu, hux⟩ := hsec x hx
    obtain ⟨y, hy, -, hys⟩ := exists_isStrongPath_movingField H hA hB hu hDu
    rwa [show y = x from BoundedContinuousFunction.ext fun t => (hy t).trans (hux t)] at hys
  rw [hclamp] at hstrong hrev ⊢
  refine pathRightHandSides_eq_top_of_reversed_kernel (A := movingHessian e H.frame)
    (inner_movingHessian H.frame) (eventually_norm_movingHessian_sub_le H.frame H.smooth_frame)
    (exists_eigenBasis_movingHessian H.frame) (θ := fun t => max 0 (min 1 t)) (lo := 0) (hi := 1)
    (a := 1) (c := c) (by fun_prop) (fun t ht => ?_) (fun t ht => ?_) (fun σ hσ φ hφ => ?_)
    hGp hGm hp hm (D' := B') hB'p hB'm hadj hstrong hrev
  · rw [min_eq_right (show t ≤ 1 by linarith), max_eq_left (show t ≤ 0 by linarith)]
  · rw [min_eq_left ht, max_eq_right zero_le_one]
  · simp only [sub_zero, one_mul, zero_add] at hφ
    have h0 : (frameHessian e (H.frame σ) - c • LinearMap.id : End ℝ (PairFields e)) φ = 0 := by
      refine Completion.coe_injective (PairFields e) ?_
      simp only [movingHessian, LinearMap.neg_apply, LinearMap.comp_apply,
        toCompletion_apply] at hφ
      rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Completion.coe_sub,
        Completion.coe_smul, Completion.coe_zero, sub_eq_zero]
      exact neg_add_eq_zero.1 hφ
    rw [hgap σ hσ c hc.ne' (abs_of_pos hc).le (h0.trans (map_zero _).symm), map_zero]

/-- **The dimension of the kernel** of regular data is the difference of the flows to the ends. -/
theorem finrank_pathSolutions_eq_flow_sub (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : IsSmall P π) (hπ' : IsSmall P' π') {α β : Form M}
    (hα : α ∈ criticalSet P π ∧ IsIrreducible e α)
    (hβ : β ∈ criticalSet P' π' ∧ IsIrreducible e' β) (hflow : H.IsFlowLine α β A)
    (hreg : H.IsRegular) (hD : ∀ u ∈ sections e, H.linearizedOperator A u ∈ smoothPaths M)
    {Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hBm : ∀ u : PairFields e, Bm u = ((extendedHessianEnd isConnection_trivial u -
      hessianEnd P π hα.1.1 u : PairFields e) : Completion (PairFields e)))
    {Bp : Completion (PairFields e') →L[ℝ] Completion (PairFields e')}
    (hBp : ∀ u : PairFields e', Bp u = ((extendedHessianEnd isConnection_trivial u -
      hessianEnd P' π' hβ.1.1 u : PairFields e') : Completion (PairFields e')))
    (hm : Tendsto B atBot (𝓝 Bm))
    (hp : Tendsto B atTop (𝓝 (movedTerm e e' isConnection_trivial Bp)))
    (hsec : ∀ x : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (movingHessian e H.frame) B 0 x →
        ∃ u : smoothPaths M, (u : PairPath M) ∈ sections e ∧
          (∀ t, H.linearizedOperator A (u : PairPath M) t = 0) ∧
            ∀ t, (movingField H u t : Completion (PairFields e)) = x t)
    (hsec' : ∀ B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫) → ∀ x : ℝ →ᵇ Completion (PairFields e),
        IsWeakPath toCompletion (fun t => movingHessian e H.frame (-t)) B' 0 x →
          ∃ c : smoothPaths M, (c : PairPath M) ∈ sections e ∧
            ∀ t, (smoothField e c t : Completion (PairFields e)) = x (-t))
    {γ γ' : ℝ → Form M} (hγ : IsPath 0 α γ) (hγ' : IsPath 0 β γ') {δ δ' : ℝ}
    (hδ : IsShift P π δ) (hδ' : IsShift P' π' δ') {n n' : ℤ}
    (hn : SpectralFlow.IsSpectralFlow (fun s => shiftedHessian P π δ (γ s)) 0 1 n)
    (hn' : SpectralFlow.IsSpectralFlow (fun s => shiftedHessian P' π' δ' (γ' s)) 0 1 n') :
    (finrank ℝ (pathSolutions toCompletion (movingHessian e H.frame) B) : ℤ) = n - n' := by
  rw [← pathIndex_eq_flow_sub H hM hπ hπ' hα hβ hBm hBp hm hp hγ hγ' hδ hδ' hn hn']
  rw [pathIndex, pathRightHandSides_eq_top_of_isRegular H hA hB hM hα hβ hflow hreg hD hBm hBp hm
    hp hsec hsec' hδ hδ', Module.finrank_zero_of_subsingleton (M := _ ⧸ _), Nat.cast_zero, sub_zero]

variable (hsec : ∀ x : ℝ →ᵇ Completion (PairFields e),
  IsWeakPath toCompletion (movingHessian e H.frame) B 0 x →
    ∃ u : smoothPaths M, (u : PairPath M) ∈ sections e ∧
      (∀ t, H.linearizedOperator A (u : PairPath M) t = 0) ∧
        ∀ t, (movingField H u t : Completion (PairFields e)) = x t)
include hsec

omit [ConnectedSpace M] in
/-- The kernel on sections and the bounded solutions are the same paths of fields: each maps
injectively to such paths, with one image. -/
theorem exists_images_pathSolutions :
    ∃ (f : smoothPaths M →ₗ[ℝ] ℝ → Completion (PairFields e))
      (g : pathSolutions toCompletion (movingHessian e H.frame) B →ₗ[ℝ]
        ℝ → Completion (PairFields e)), Function.Injective f ∧ Function.Injective g ∧
      (∀ u : smoothPaths M, (u : PairPath M) ∈ sections e →
        H.linearizedOperator A (u : PairPath M) = 0 → ∃ y, g y = f u) ∧
      ∀ y, ∃ u : smoothPaths M, ((u : PairPath M) ∈ sections e ∧
        H.linearizedOperator A (u : PairPath M) = 0) ∧ f u = g y := by
  let f : smoothPaths M →ₗ[ℝ] ℝ → Completion (PairFields e) :=
    { toFun := fun u t => (movingField H u t : Completion (PairFields e))
      map_add' := fun u v => funext fun t => by simp [movingField, Completion.coe_add]
      map_smul' := fun r u => funext fun t => by simp [movingField, Completion.coe_smul] }
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun u h =>
    Subtype.ext (funext fun t => by
      have h0 : movingField H u t = 0 :=
        Completion.coe_injective _ ((congrFun h t).trans Completion.coe_zero.symm)
      rw [← toPair_smoothField (e := H.frame t) u t,
        (frameFields e (H.frame t)).injective (h0.trans (map_zero _).symm), map_zero]
      rfl)
  let g : pathSolutions toCompletion (movingHessian e H.frame) B →ₗ[ℝ]
      ℝ → Completion (PairFields e) :=
    { toFun := fun x => ⇑(x : ℝ →ᵇ Completion (PairFields e))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨f, g, hf, fun x y h => Subtype.ext (DFunLike.coe_injective h), fun u hu hDu => ?_,
    fun y => ?_⟩
  · obtain ⟨x, hx, hxw, -⟩ := exists_isStrongPath_movingField H hA hB hu (congrFun hDu)
    exact ⟨⟨x, hxw⟩, funext hx⟩
  · obtain ⟨u, hu, hDu, huy⟩ := hsec y.1 y.2
    exact ⟨u, ⟨hu, funext hDu⟩, funext huy⟩

omit [ConnectedSpace M] in
/-- **Index one** is one dimension of bounded solutions. -/
theorem isIndexOneSolution_iff_finrank {α β : Form M} (hflow : H.IsFlowLine α β A) :
    IsIndexOneSolution H α β A ↔
      finrank ℝ (pathSolutions toCompletion (movingHessian e H.frame) B) = 1 := by
  obtain ⟨f, g, hf, hg, hto, hfrom⟩ := exists_images_pathSolutions H hA hB hsec
  rw [finrank_eq_one_iff_of_images (T := {u : smoothPaths M | (u : PairPath M) ∈ sections e ∧
    H.linearizedOperator A (u : PairPath M) = 0}) hf hg (fun u hu => hto u hu.1 hu.2) hfrom]
  constructor
  · rintro ⟨-, v, hv, hv0, hDv, huniq⟩
    exact ⟨⟨v, ⟨⟨hv.1, hv.2.1⟩, hv.2.2.1⟩⟩, ⟨hv, hDv⟩,
      fun h => hv0 (congrArg Subtype.val h),
      fun u hu => (huniq u hu.1 hu.2).imp fun r hr => Subtype.ext hr⟩
  · rintro ⟨v, ⟨hv, hDv⟩, hv0, huniq⟩
    exact ⟨hflow, v, hv, fun h => hv0 (Subtype.ext h), hDv, fun u hu hDu =>
      (huniq ⟨u, ⟨⟨hu.1, hu.2.1⟩, hu.2.2.1⟩⟩ ⟨hu, hDu⟩).imp fun r hr =>
        congrArg Subtype.val hr⟩

omit hB [ConnectedSpace M] [T2Space M] in
/-- **No kernel** is no bounded solution. -/
theorem finrank_pathSolutions_eq_zero
    (hker : ∀ u ∈ sections e, H.linearizedOperator A u = 0 → u = 0) :
    finrank ℝ (pathSolutions toCompletion (movingHessian e H.frame) B) = 0 := by
  have hbot : pathSolutions toCompletion (movingHessian e H.frame) B = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun x hx => BoundedContinuousFunction.ext fun t => by
      obtain ⟨u, hu, hDu, hux⟩ := hsec x hx
      rw [← hux, show u = 0 from Subtype.ext (hker _ hu (funext hDu))]
      simp [movingField]
  rw [hbot, finrank_bot]

end FarTopology.InstantonClosed

end
