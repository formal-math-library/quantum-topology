/-
The index of moving equations along frames that rest early and late at the first frame.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyTerm
import Canon.InstantonFloer.Closed.Proofs.Grading.HomotopyKernelIndex

/-!
# The index along a path of frames resting at both ends at one frame

Let the frames be `e` outside an interval of times and let the term tend to the terms of two
non-degenerate irreducible critical points of one perturbation.  The solutions of the moving
equation then have finite dimension, the index is the difference of the flows from the trivial
connection to the ends, and the equation is onto if the adjoint equation has no bounded solution.

## Main results

* `FarTopology.InstantonClosed.finiteDimensional_pathSolutions_of_rest`: finite dimension.
* `FarTopology.InstantonClosed.pathIndex_eq_flow_sub_of_rest`: the index.
* `FarTopology.InstantonClosed.pathRightHandSides_eq_top_of_rest`: onto.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

/-- A difference to a self-adjoint operator has the norm of that of the adjoint. -/
theorem norm_sub_eq_of_adjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {L L' T : H →L[ℝ] H} (hT : ContinuousLinearMap.adjoint T = T)
    (h : ∀ p q, ⟪L' p, q⟫ = ⟪p, L q⟫) : ‖L' - T‖ = ‖L - T‖ := by
  rw [(ContinuousLinearMap.eq_adjoint_iff L' L).2 h]
  nth_rw 1 [← hT]
  rw [← map_sub, LinearIsometryEquiv.norm_map]

/-- The index of an equation that is onto is the dimension of its solutions. -/
theorem pathIndex_eq_finrank_of_eq_top {S H : Type*} [AddCommGroup S] [Module ℝ S]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H}
    {B : ℝ →ᵇ (H →L[ℝ] H)} (h : pathRightHandSides i A B = ⊤) :
    pathIndex i A B = (finrank ℝ (pathSolutions i A B) : ℤ) := by
  rw [pathIndex, h, Module.finrank_zero_of_subsingleton (M := _ ⧸ _), Nat.cast_zero, sub_zero]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {F : ℝ → OrientedFrame o}
  (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) {a : ℝ} (ha : 0 ≤ a)
  (hFe : ∀ t, a ≤ |t| → F t = e) {δ : ℝ} (hδ : IsShift P π δ) {α β : Form M}
  (hα : α ∈ criticalSet P π ∧ IsIrreducible e α) (hβ : β ∈ criticalSet P π ∧ IsIrreducible e β)

omit [ConnectedSpace M] [T2Space M] in
/-- The moving Hessian where the frame is the first one. -/
theorem movingHessian_eq_of_eq {t : ℝ} (ht : F t = e) :
    movingHessian e F t =
      -(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd isConnection_trivial) := by
  rw [movingHessian, ht, frameHessian_self]

omit [ConnectedSpace M] in
/-- The term of an end is self-adjoint. -/
theorem adjoint_endTerm {c : Form M} (hc : IsConnection c) :
    ContinuousLinearMap.adjoint (endTerm P π hc) = endTerm P π hc :=
  adjoint_eq_self_of_coe (S := extendedHessianEnd isConnection_trivial - hessianEnd P π hc)
    (endTerm_coe hc) ((isSymmetric_extendedHessianEnd isConnection_trivial).sub
      (isSymmetric_hessianEnd P π hc))

include ha hFe in
omit [ConnectedSpace M] [T2Space M] in
/-- The moving Hessian is the one clamped to the interval. -/
theorem movingHessian_eq_clamp :
    movingHessian e F = fun t => movingHessian e F (max (-a) (min a t)) := funext fun t => by
  rcases le_total t (-a) with h | h
  · rw [max_eq_left ((min_le_right _ _).trans h), movingHessian, movingHessian,
      hFe t (by rw [abs_of_nonpos (by linarith)]; linarith),
      hFe (-a) (by rw [abs_neg, abs_of_nonneg ha])]
  rcases le_total a t with h1 | h1
  · rw [min_eq_left h1, max_eq_right (by linarith), movingHessian, movingHessian,
      hFe t (h1.trans (le_abs_self t)), hFe a (le_abs_self a)]
  · rw [min_eq_right h1, max_eq_right h]

omit [ConnectedSpace M] in
include hFe ha in
/-- The Green operators of an end at both times of rest. -/
theorem exists_isEndOperator_of_rest {c : Form M} (hc : IsConnection c)
    (hinj : Function.Injective (hessianEnd P π hc)) :
    (∃ G, IsEndOperator toCompletion (movingHessian e F (-a)) (endTerm P π hc) G) ∧
      ∃ G, IsEndOperator toCompletion (movingHessian e F a) (endTerm P π hc) G := by
  obtain ⟨G, hG⟩ := exists_isEndOperator_hessian isConnection_trivial hc hinj
    (endTerm_coe (P := P) (π := π) hc)
  exact ⟨⟨G, by rwa [movingHessian_eq_of_eq (hFe (-a) (by rw [abs_neg, abs_of_nonneg ha]))]⟩,
    ⟨G, by rwa [movingHessian_eq_of_eq (hFe a (le_abs_self a))]⟩⟩

variable {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  (hm : Tendsto B atBot (𝓝 (endTerm P π hα.1.1)))
  (hp : Tendsto B atTop (𝓝 (endTerm P π hβ.1.1)))

include hF ha hFe hδ hα hβ hm hp

omit [ConnectedSpace M] in
/-- **The bounded solutions have finite dimension.** -/
theorem finiteDimensional_pathSolutions_of_rest :
    FiniteDimensional ℝ (pathSolutions toCompletion (movingHessian e F) B) := by
  have hinj : ∀ {c : Form M} (hc : IsConnection c), c ∈ criticalSet P π ∧ IsIrreducible e c →
      Function.Injective (hessianEnd P π hc) := fun hc h => by
    simpa using injective_hessianEnd_sub P π hc hδ h (c := 0) (left_mem_Icc.2 hδ.1.le)
  obtain ⟨⟨Gm, hGm⟩, -⟩ := exists_isEndOperator_of_rest ha hFe hα.1.1 (hinj hα.1.1 hα)
  obtain ⟨-, ⟨Gp, hGp⟩⟩ := exists_isEndOperator_of_rest ha hFe hβ.1.1 (hinj hβ.1.1 hβ)
  obtain ⟨K, hK, hsol⟩ := exists_finiteDimensional_solutions_symmetric
    (inner_movingHessian (e := e) F) (eventually_norm_movingHessian_sub_le F hF) hGp hGm
    (a := a)
    (fun t ht => by rw [movingHessian, movingHessian, hFe t (ht.trans (le_abs_self t)),
      hFe a (le_abs_self a)])
    (fun t ht => by rw [movingHessian, movingHessian,
      hFe t (by rw [abs_of_nonpos (by linarith)]; linarith),
      hFe (-a) (by rw [abs_neg, abs_of_nonneg ha])])
    (exists_le_of_tendsto_atTop hp) (exists_le_of_tendsto_atBot hm)
    (exists_eigenBasis_movingHessian F)
  exact Submodule.finiteDimensional_of_le (show pathSolutions _ _ B ≤ K from fun v hv => hsol v hv)

omit [ConnectedSpace M] in
/-- **The cokernel has finite dimension.** -/
theorem finiteDimensional_pathCokernel_of_rest :
    FiniteDimensional ℝ ((ℝ →ᵇ Completion (PairFields e)) ⧸
      pathRightHandSides toCompletion (movingHessian e F) B) := by
  have hinj : ∀ {c : Form M} (hc : IsConnection c), c ∈ criticalSet P π ∧ IsIrreducible e c →
      Function.Injective (hessianEnd P π hc) := fun hc h => by
    simpa using injective_hessianEnd_sub P π hc hδ h (c := 0) (left_mem_Icc.2 hδ.1.le)
  obtain ⟨⟨Gm, hGm⟩, -⟩ := exists_isEndOperator_of_rest ha hFe hα.1.1 (hinj hα.1.1 hα)
  obtain ⟨-, ⟨Gp, hGp⟩⟩ := exists_isEndOperator_of_rest ha hFe hβ.1.1 (hinj hβ.1.1 hβ)
  have := (isFredholm_graphMap_comp (inner_movingHessian (e := e) F)
    (eventually_norm_movingHessian_sub_le F hF) (exists_eigenBasis_movingHessian F) hGp hGm hp hm
    (θ := fun t => max (-a) (min a t)) (a := a) (by fun_prop)
    (fun t ht => by rw [min_eq_right (by linarith), max_eq_left ht])
    (fun t ht => by rw [min_eq_left ht, max_eq_right (by linarith)])).finite_coker
  rw [movingHessian_eq_clamp (e := e) ha hFe]
  exact Module.Finite.equiv (Submodule.quotEquivOfEq _ _ range_graphMap)

/-- **The index is the difference of the flows** from the trivial connection to the ends. -/
theorem pathIndex_eq_flow_sub_of_rest (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : IsSmall P π) {γ γ' : ℝ → Form M} (hγ : IsPath 0 α γ) (hγ' : IsPath 0 β γ') {n n' : ℤ}
    (hn : SpectralFlow.IsSpectralFlow (fun s => shiftedHessian P π δ (γ s)) 0 1 n)
    (hn' : SpectralFlow.IsSpectralFlow (fun s => shiftedHessian P π δ (γ' s)) 0 1 n') :
    pathIndex toCompletion (movingHessian e F) B = n - n' := by
  have hinj : ∀ {c : Form M} (hc : IsConnection c), c ∈ criticalSet P π ∧ IsIrreducible e c →
      Function.Injective (hessianEnd P π hc) := fun hc h => by
    simpa using injective_hessianEnd_sub P π hc hδ h (c := 0) (left_mem_Icc.2 hδ.1.le)
  obtain ⟨⟨Gm, hGm⟩, -⟩ := exists_isEndOperator_of_rest ha hFe hα.1.1 (hinj hα.1.1 hα)
  obtain ⟨-, ⟨Gp, hGp⟩⟩ := exists_isEndOperator_of_rest ha hFe hβ.1.1 (hinj hβ.1.1 hβ)
  obtain ⟨c₀, hc₀, hgapF⟩ := exists_gap_frameHessian (e := e) hM F hF
    (isCompact_Icc (a := -a) (b := a))
  obtain ⟨c₁, hc₁, hl⟩ := exists_shift_gap P π hπ hδ
  set c := min c₀ c₁
  have hc : 0 < c := lt_min hc₀ hc₁
  obtain ⟨hcs, hgap⟩ := hl c ⟨hc, min_le_right _ _⟩
  set C : Completion (PairFields e) →L[ℝ] Completion (PairFields e) :=
    c • ContinuousLinearMap.id ℝ _
  have h1 := index_eq_flow P π e (F := F) (hFe (-a) (by rw [abs_neg, abs_of_nonneg ha])) hα hcs
    hgap (B := stepPath (endTerm P π hα.1.1) C)
    (fun v => by rw [frameFields_self, frameFields_self, endTerm_coe])
    (tendsto_stepPath _ _).1 (tendsto_stepPath _ _).2 hγ hδ hn
  have h2 := index_eq_neg_flow P π e (F := F) (hFe a (le_abs_self a)) hβ hcs hgap
    (B := stepPath C (endTerm P π hβ.1.1))
    (fun v => by rw [frameFields_self, frameFields_self, endTerm_coe])
    (tendsto_stepPath _ _).1 (tendsto_stepPath _ _).2 hγ' hδ hn'
  have h := pathIndex_eq_add (inner_movingHessian (e := e) F)
    (eventually_norm_movingHessian_sub_le F hF) (exists_eigenBasis_movingHessian F)
    (θ := fun t => max (-a) (min a t)) (lo := -a) (hi := a) (a := a) (c := c) (by fun_prop)
    (fun t ht => by rw [min_eq_right (by linarith), max_eq_left ht])
    (fun t ht => by rw [min_eq_left ht, max_eq_right (by linarith)])
    (fun σ hσ φ hφ => ?_) hGp hGm hp hm (B₁ := stepPath (endTerm P π hα.1.1) C)
    (B₂ := stepPath C (endTerm P π hβ.1.1)) (tendsto_stepPath _ _).1 (tendsto_stepPath _ _).2
    (tendsto_stepPath _ _).1 (tendsto_stepPath _ _).2
  · rw [← movingHessian_eq_clamp ha hFe] at h
    rw [h, h1, h2, sub_eq_add_neg]
  · have hmem : -a + (a - -a) * σ ∈ Icc (-a) a :=
      ⟨by nlinarith [hσ.1], by nlinarith [hσ.2]⟩
    have h0 : (frameHessian e (F (-a + (a - -a) * σ)) - c • LinearMap.id :
        End ℝ (PairFields e)) φ = 0 := by
      refine Completion.coe_injective (PairFields e) ?_
      simp only [movingHessian, LinearMap.neg_apply, LinearMap.comp_apply,
        toCompletion_apply] at hφ
      rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Completion.coe_sub,
        Completion.coe_smul, Completion.coe_zero, sub_eq_zero]
      exact neg_add_eq_zero.1 hφ
    rw [hgapF _ hmem c hc.ne' (by rw [abs_of_pos hc]; exact min_le_left _ _)
      (h0.trans (map_zero _).symm), map_zero]

/-- **The equation is onto** if the adjoint equation in reversed time has no bounded solution and
the bounded solutions are strong. -/
theorem pathRightHandSides_eq_top_of_rest (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    {B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hadj : ∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫)
    (hstrong : ∀ x : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (movingHessian e F) B 0 x →
        IsStrongPath toCompletion (movingHessian e F) B x)
    (hrev : ∀ x : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (fun t => movingHessian e F (-t)) B' 0 x → x = 0) :
    pathRightHandSides toCompletion (movingHessian e F) B = ⊤ := by
  have hinj : ∀ {c : Form M} (hc : IsConnection c), c ∈ criticalSet P π ∧ IsIrreducible e c →
      Function.Injective (hessianEnd P π hc) := fun hc h => by
    simpa using injective_hessianEnd_sub P π hc hδ h (c := 0) (left_mem_Icc.2 hδ.1.le)
  obtain ⟨⟨Gm, hGm⟩, -⟩ := exists_isEndOperator_of_rest ha hFe hα.1.1 (hinj hα.1.1 hα)
  obtain ⟨-, ⟨Gp, hGp⟩⟩ := exists_isEndOperator_of_rest ha hFe hβ.1.1 (hinj hβ.1.1 hβ)
  obtain ⟨c, hc, hgap⟩ := exists_gap_frameHessian (e := e) hM F hF
    (isCompact_Icc (a := -a) (b := a))
  obtain ⟨D', hD', hD'p, hD'm⟩ := exists_adjointPath_ends B hm hp (adjoint_endTerm hα.1.1)
    (adjoint_endTerm hβ.1.1)
  obtain rfl : B' = D' := BoundedContinuousFunction.ext fun t => ContinuousLinearMap.ext fun p =>
    ext_inner_right ℝ fun q => (hadj t p q).trans (hD' t p q).symm
  have hclamp := movingHessian_eq_clamp (e := e) ha hFe
  rw [hclamp] at hstrong hrev ⊢
  refine pathRightHandSides_eq_top_of_reversed_kernel (A := movingHessian e F)
    (inner_movingHessian F) (eventually_norm_movingHessian_sub_le F hF)
    (exists_eigenBasis_movingHessian F) (θ := fun t => max (-a) (min a t)) (lo := -a) (hi := a)
    (a := a) (c := c) (by fun_prop) (fun t ht => ?_) (fun t ht => ?_) (fun σ hσ φ hφ => ?_)
    hGp hGm hp hm (D' := B') hD'p hD'm hadj hstrong hrev
  · rw [min_eq_right (show t ≤ a by linarith), max_eq_left ht]
  · rw [min_eq_left ht, max_eq_right (show -a ≤ a by linarith)]
  · have hmem : -a + (a - -a) * σ ∈ Icc (-a) a :=
      ⟨by nlinarith [hσ.1], by nlinarith [hσ.2]⟩
    have h0 : (frameHessian e (F (-a + (a - -a) * σ)) - c • LinearMap.id :
        End ℝ (PairFields e)) φ = 0 := by
      refine Completion.coe_injective (PairFields e) ?_
      simp only [movingHessian, LinearMap.neg_apply, LinearMap.comp_apply,
        toCompletion_apply] at hφ
      rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Completion.coe_sub,
        Completion.coe_smul, Completion.coe_zero, sub_eq_zero]
      exact neg_add_eq_zero.1 hφ
    rw [hgap _ hmem c hc.ne' (abs_of_pos hc).le (h0.trans (map_zero _).symm), map_zero]

end FarTopology.InstantonClosed

end
