/-
The linearised equation of a rigid trajectory as a piece for gluing.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.FlowLinePiece
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FlowLineRegular
import Canon.InstantonFloer.Closed.Proofs.Cylinder.SectionsIndex
import Canon.Lemmas.TopologicalTheories.InstantonFloer.VelocityEquation

/-!
# The linearised equation of a trajectory of index one

Along a regular trajectory of index one between points with injective Hessians every bounded right
hand side has a bounded solution, and the bounded homogeneous solutions are the multiples of the
velocity, which is not zero.  In each order of the scale at a connection `β` from the second the
same holds for the term of order zero which the field `Φ` of the flow equation and the brackets
`Λ` of the moving gauge fixing give along the piece `A - β`.

## Main results

* `FarTopology.InstantonClosed.exists_flowLineKernel`: the equation in square mean.
* `FarTopology.InstantonClosed.exists_trajectoryPieceInverse`: the equation in every order.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

section Index

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {i L : S →ₗ[ℝ] H} {B : ℝ → H →L[ℝ] H}

/-- An equation of index one which is onto has one dimension of solutions. -/
theorem finrank_solutions_eq_one (htop : rightHandSides i L B = ⊤)
    (hidx : Cylinder.index i L B = 1) : finrank ℝ (solutions i L B) = 1 := by
  have : Subsingleton ((ℝ →ᵇ H) ⧸ rightHandSides i L B) :=
    Submodule.Quotient.subsingleton_iff.2 htop
  rw [Cylinder.index, finrank_zero_of_subsingleton (M := (ℝ →ᵇ H) ⧸ rightHandSides i L B),
    Nat.cast_zero, sub_zero] at hidx
  exact_mod_cast hidx

/-- Then the solutions are the multiples of each of them but zero. -/
theorem exists_smul_eq_of_index_one (htop : rightHandSides i L B = ⊤)
    (hidx : Cylinder.index i L B = 1) {k : ℝ →ᵇ H} (hk : k ∈ solutions i L B) (hne : k ≠ 0)
    {v : ℝ →ᵇ H} (hv : v ∈ solutions i L B) : ∃ c : ℝ, v = c • k := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨k, hk⟩ : solutions i L B)
    fun h0 => hne (congrArg Subtype.val h0)).1 (finrank_solutions_eq_one htop hidx) ⟨v, hv⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- An equation which is onto with a constant term at which it has an end operator has no index
one. -/
theorem index_ne_one_of_const (htop : rightHandSides i L B = ⊤) {B₀ : H →L[ℝ] H}
    {G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)} (hG : IsEndOperator i L B₀ G) (hB : ∀ t, B t = B₀) :
    Cylinder.index i L B ≠ 1 := fun hidx => by
  have h1 := finrank_solutions_eq_one htop hidx
  have hbot : solutions i L B = ⊥ := (Submodule.eq_bot_iff _).2 fun v hv => hG.eq_zero v (by
    rw [← funext hB]
    exact hv)
  rw [hbot, finrank_bot] at h1
  exact zero_ne_one h1

/-- **A piece in an order of the scale.**  If the equation is onto and the multiples of `k₀` are
its solutions, then for a lift of its term to an order the equation is onto and the multiples of a
lift of `k₀` are its solutions. -/
theorem exists_lift_onto_kernel {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T : End ℝ S} (hT : SolvableOperator T) {n : ℕ}
    {B B' : ℝ →ᵇ (Completion S →L[ℝ] Completion S)}
    (hB : ∀ t x, (hT.inclusion ^ n) (B' t x) = B t ((hT.inclusion ^ n) x))
    (htop : rightHandSides toCompletion (-(toCompletion ∘ₗ T)) B = ⊤) {k₀ : ℝ →ᵇ Completion S}
    (hk₀ : k₀ ∈ solutions toCompletion (-(toCompletion ∘ₗ T)) B) (hne : k₀ ≠ 0)
    (hspan : ∀ v ∈ solutions toCompletion (-(toCompletion ∘ₗ T)) B, ∃ c : ℝ, v = c • k₀)
    {d : ℝ → Completion S} (hd : ∀ t, (hT.inclusion ^ n) (d t) = k₀ t) :
    (∀ f : ℝ →ᵇ Completion S, ∃ v : ℝ →ᵇ Completion S,
      IsWeak toCompletion (-(toCompletion ∘ₗ T)) B' f v) ∧
    ∃ k : ℝ →ᵇ Completion S, k ≠ 0 ∧ (∀ t, k t = d t) ∧
      IsWeak toCompletion (-(toCompletion ∘ₗ T)) B' 0 k ∧
      ∀ v : ℝ →ᵇ Completion S, IsWeak toCompletion (-(toCompletion ∘ₗ T)) B' 0 v →
        ∃ c : ℝ, v = c • k := by
  have hinj := hT.injective_inclusion_pow n
  set i₀ := mulOp (BoundedContinuousFunction.const ℝ (hT.inclusion ^ n))
  refine ⟨fun f => ?_, ?_⟩
  · obtain ⟨v, hv⟩ : i₀ f ∈ rightHandSides toCompletion (-(toCompletion ∘ₗ T)) B :=
      htop ▸ Submodule.mem_top
    exact (exists_lift_of_solvable hT hB hv).imp fun _ hv' => hv'.2
  obtain ⟨k, hk, hkw⟩ := exists_lift_of_solvable hT hB (f' := 0) (v := k₀)
    (by simpa [solutions, Pi.zero_def] using hk₀)
  refine ⟨k, fun h0 => hne ?_, fun t => hinj ?_, hkw, fun v hv => ?_⟩
  · refine BoundedContinuousFunction.ext fun t => ?_
    rw [← hk, h0]
    simp
  · rw [hk, hd]
  · have h0 : i₀ v ∈ solutions toCompletion (-(toCompletion ∘ₗ T)) B := by
      have h' := (isWeak_inclusion_pow_iff hT hB).1 hv
      simp only [Pi.zero_apply, map_zero] at h'
      exact h'
    obtain ⟨c, hc⟩ := hspan _ h0
    refine ⟨c, BoundedContinuousFunction.ext fun t => hinj ?_⟩
    have ht := DFunLike.congr_fun hc t
    simp only [i₀, mulOp_apply, BoundedContinuousFunction.const_apply,
      BoundedContinuousFunction.coe_smul] at ht
    rw [BoundedContinuousFunction.coe_smul, map_smul, hk]
    exact ht

/-- The term of a piece in a normed space is a bounded path. -/
theorem exists_pieceTerm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {Φ : X → X}
    (hΦ : ContDiff ℝ ∞ Φ)
    (hΦb : ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k Φ x‖ ≤ C)
    (Λ : X →L[ℝ] X →L[ℝ] X) {p : ℝ → X} (hp : IsBddSmooth 0 p) :
    ∃ B₁ : ℝ →ᵇ (X →L[ℝ] X), ∀ s, B₁ s = -(fderiv ℝ Φ (p s) + Λ (p s)) := by
  obtain ⟨hpc, R, hR⟩ := hp
  obtain ⟨C, hC⟩ := hΦb 1 R
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup
    (fun s => -(fderiv ℝ Φ (p s) + Λ (p s)))
    (((hΦ.continuous_fderiv (by simp)).comp hpc).add (Λ.continuous.comp hpc)).neg
    (C + ‖Λ‖ * R) fun s => ?_, fun s => rfl⟩
  rw [norm_neg]
  refine (norm_add_le _ _).trans (add_le_add ?_ (Λ.le_opNorm_of_le (hR s)))
  rw [← norm_iteratedFDeriv_one]
  exact hC _ (hR s)

end Index

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {α β γ : Form M} {A : ℝ → Form M}

omit [T2Space M] [ConnectedSpace M] in
/-- The Hessians of equal connections are equal. -/
theorem hessianEnd_congr {c c' : Form M} (hc : IsConnection c)
    (hc' : IsConnection c') (h : c = c') : hessianEnd P π hc = hessianEnd P π hc' := by
  subst h
  rfl

omit [ConnectedSpace M] in
/-- The term of order zero along a path of connections is symmetric. -/
theorem inner_linearizedTerm (hβ : IsConnection β) (hA : ∀ t, IsConnection (A t))
    {B : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hB : ∀ t (u : PairFields e), B t u =
      ((extendedHessianEnd hβ u - hessianEnd P π (hA t) u : PairFields e) :
        Completion (PairFields e)))
    (t : ℝ) (x y : Completion (PairFields e)) : ⟪B t x, y⟫ = ⟪x, B t y⟫ :=
  inner_extension (P := extendedHessianEnd hβ - hessianEnd P π (hA t)) (hB t)
    ((isSymmetric_extendedHessianEnd hβ).sub
      ((isSymmetric_extendedHessianEnd (hA t)).add (isSymmetric_gradientDerivEnd P π (hA t)))) x y

omit [T2Space M] [ConnectedSpace M] in
/-- The term of order zero is as near to that of a connection as the Hessians. -/
theorem norm_linearizedTerm_sub_le (hβ : IsConnection β) (hA : ∀ t, IsConnection (A t))
    {B : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hB : ∀ t (u : PairFields e), B t u =
      ((extendedHessianEnd hβ u - hessianEnd P π (hA t) u : PairFields e) :
        Completion (PairFields e)))
    {c : Form M} (hc : IsConnection c)
    {Bc : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hBc : ∀ u : PairFields e, Bc u = ((extendedHessianEnd hβ u - hessianEnd P π hc u :
      PairFields e) : Completion (PairFields e))) (t : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hu : ∀ u : PairFields e, ‖hessianEnd P π (hA t) u - hessianEnd P π hc u‖ ≤ r * ‖u‖) :
    ‖B t - Bc‖ ≤ r :=
  norm_le_of_forall_coe hr fun u => by
    rw [sub_apply, hB, hBc, ← Completion.coe_sub, Completion.norm_coe, sub_sub_sub_cancel_left,
      norm_sub_rev]
    exact hu u

omit [T2Space M] [ConnectedSpace M] in
/-- A trajectory whose equation has index one and is onto moves. -/
theorem velocity_ne_zero_of_index_one (h : IsFlowLine P π α γ A) (hβ : IsConnection β)
    {B : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hB : ∀ t (u : PairFields e), B t u =
      ((extendedHessianEnd hβ u - hessianEnd P π (h.1 t) u : PairFields e) :
        Completion (PairFields e)))
    {Bp : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hlim : Tendsto B atTop (𝓝 Bp))
    {G : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
    (hG : IsEndOperator toCompletion (-(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd hβ))
      Bp G)
    (htop : rightHandSides toCompletion
      (-(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd hβ)) B = ⊤)
    (hidx : Cylinder.index toCompletion
      (-(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd hβ)) B = 1) :
    velocity A ≠ 0 := fun hv => by
  have hA : ∀ t, A t = A 0 := fun t => funext fun a => funext fun x =>
    is_const_of_deriv_eq_zero
      ((contDiff_time (isSmoothPath_of_isFlowLine h a) x).differentiable (by simp))
      (fun s => congrFun (congrFun (congrArg Prod.snd (congrFun hv s)) a) x) t 0
  have hBc : ∀ t, B t = B 0 := fun t => ContinuousLinearMap.coeFn_injective
    (eq_of_forall_coe (B t).continuous (B 0).continuous fun u => by
      rw [hB, hB, hessianEnd_congr (h.1 t) (h.1 0) (hA t)])
  obtain rfl : B 0 = Bp := tendsto_nhds_unique
    (Tendsto.congr (fun t => (hBc t).symm) tendsto_const_nhds) hlim
  exact index_ne_one_of_const htop hG hBc hidx

/-- The velocity of a trajectory as a bounded solution. -/
theorem exists_velocityPath (h : IsFlowLine P π α γ A) {hβ : IsConnection β}
    {K : ℝ → End ℝ (PairFields e)}
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hK : IsZeroOrderPath hβ K B)
    (hD : ∀ (u : smoothPaths M) t, linearizedOperator P π A u t = timeDeriv (u : PairPath M) t +
      toPair (K t (smoothField e u t) - extendedHessianEnd hβ (smoothField e u t))) :
    ∃ k ∈ solutions toCompletion (-(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd hβ)) B,
      (∀ t, k t = ((formField e (vectorField P π (A t))
        (isConnection_vectorField P π (h.1 t)) : PairFields e) : Completion (PairFields e))) ∧
      (k = 0 → velocity A = 0) := by
  let uv : sectionsSubmodule e :=
    ⟨velocity A, (Set.ext_iff.1 coe_sectionsSubmodule _).2 (velocity_mem_sections h)⟩
  have h0 := hK.isWeak_boundedFields hβ hD (u := uv) (f := 0) (linearizedOperator_velocity h)
  rw [map_zero] at h0
  refine ⟨_, h0, fun t => ?_, fun hk0 => congrArg Subtype.val
    (injective_boundedFields hβ (hk0.trans (map_zero _).symm))⟩
  show ((smoothField e _ t : PairFields e) : Completion (PairFields e)) = _
  refine congrArg _ (toPair_injective ?_)
  rw [toPair_smoothField, toPair_formField]
  exact Prod.ext rfl (formVelocity_of_isFlowLine h t)

/-- **The linearised equation of a regular trajectory of index one**: it is onto bounded paths and
its kernel is spanned by the velocity. -/
theorem exists_flowLineKernel (h : IsFlowLine P π α γ A) (hα : IsConnection α)
    (hγ : IsConnection γ) (hβ : IsConnection β) (hreg : IsRegular P π A)
    (hidx : HasIndexOne P π A) (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjγ : Function.Injective (hessianEnd P π hγ)) :
    ∃ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∀ t (u : PairFields e), B t u =
        ((extendedHessianEnd hβ u - hessianEnd P π (h.1 t) u : PairFields e) :
          Completion (PairFields e))) ∧
      rightHandSides toCompletion
        (-(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd hβ)) B = ⊤ ∧
      ∃ k ∈ solutions toCompletion (-(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd hβ)) B,
        (∀ t, k t = ((formField e (vectorField P π (A t))
          (isConnection_vectorField P π (h.1 t)) : PairFields e) : Completion (PairFields e))) ∧
        k ≠ 0 ∧
        ∀ v ∈ solutions toCompletion
            (-(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd hβ)) B,
          ∃ c : ℝ, v = c • k := by
  obtain ⟨hdiff, κ, hκ, C, hC, hp, hm⟩ := exists_hessianEnd_sub_le_of_isFlowLine hβ h hα hγ
  obtain ⟨B, hB, hD⟩ := exists_isZeroOrderPath_linearized P π h.1 hdiff
  have hcoe : ∀ t (u : PairFields e), B t u =
      ((extendedHessianEnd hβ u - hessianEnd P π (h.1 t) u : PairFields e) :
        Completion (PairFields e)) := hB.apply_coe
  have hBs := inner_linearizedTerm hβ h.1 hcoe
  have hpB := fun Bc hBc t ht =>
    norm_linearizedTerm_sub_le hβ h.1 hcoe hγ (Bc := Bc) hBc t (by positivity) (hp t ht)
  have hmB := fun Bc hBc t ht =>
    norm_linearizedTerm_sub_le hβ h.1 hcoe hα (Bc := Bc) hBc t (by positivity) (hm t ht)
  have htop := rightHandSides_eq_top_of_isRegular hβ h hα hγ hreg hinjα hinjγ hB hBs hD hκ hpB hmB
  obtain ⟨Bp, hBp, -⟩ := exists_endBasis_hessian P π hβ hγ hinjγ
  obtain ⟨Bm, hBm, -⟩ := exists_endBasis_hessian P π hβ hα hinjα
  obtain ⟨μp, -, hgp⟩ := exists_isEndGap_hessian hβ hγ hinjγ hBp
  obtain ⟨μm, -, hgm⟩ := exists_isEndGap_hessian hβ hα hinjα hBm
  have hindex := (hB.hasIndexOne_iff_index hβ hD rfl
    (isLinearMap_linearizedOperator h.1 sectionsSubmodule_le_smoothPaths) hκ (hpB Bp hBp)
    (hmB Bm hBm) hgp hgm).1 hidx
  obtain ⟨k, hker, hkv, hk0⟩ := exists_velocityPath h hB hD
  have hne : k ≠ 0 := fun hk => by
    obtain ⟨G, hG⟩ := hgp.exists_end 0 (by simpa using hgp.pos)
    rw [zero_smul, add_zero] at hG
    exact velocity_ne_zero_of_index_one h hβ hcoe (tendsto_atTop_of_norm_sub_le hκ (hpB Bp hBp))
      hG htop hindex (hk0 hk)
  exact ⟨B, hcoe, htop, k, hker, hkv, hne,
    fun v hv => exists_smul_eq_of_index_one htop hindex hker hne hv⟩

omit [ConnectedSpace M] in
/-- A trajectory less a connection is a bounded path in each order. -/
theorem isBddSmooth_piece (h : IsFlowLine P π α γ A) (hα : IsConnection α) (hγ : IsConnection γ)
    (hβ : IsConnection β) (n : ℕ) :
    IsBddSmooth 0 fun s => (solvableOperator_extendedHessianEnd hβ).embed n
      (formField e (A s - β) (IsFlowLine.isConnection_sub h hβ s)) := by
  have hu := isBddPairPath_sub_of_isFlowLine h hα hγ hβ
  have heq : (fun s => (solvableOperator_extendedHessianEnd hβ).embed n
      (formField e (A s - β) (IsFlowLine.isConnection_sub h hβ s))) =
      fun s => (solvableOperator_extendedHessianEnd hβ).embed n (hu.fieldPath s) :=
    funext fun s => congrArg ((solvableOperator_extendedHessianEnd hβ).embed n)
      (toPair_injective (by rw [IsBddPairPath.toPair_fieldPath, toPair_formField]))
  rw [heq]
  exact hu.isBddFieldPath_fieldPath hβ n 0

omit [ConnectedSpace M] in
/-- The term of the piece lifts the term of order zero along the trajectory. -/
theorem inclusion_pow_pieceTerm (h : IsFlowLine P π α γ A) (hβ : IsConnection β) {n : ℕ}
    {Φ : Completion (PairFields e) → Completion (PairFields e)}
    {Λ : Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hd : ∀ (b : Form M) (hb : IsConnection b) (v : PairFields e),
      fderiv ℝ Φ ((solvableOperator_extendedHessianEnd hβ).embed n (formField e b hb))
          ((solvableOperator_extendedHessianEnd hβ).embed n v) +
        Λ ((solvableOperator_extendedHessianEnd hβ).embed n (formField e b hb))
          ((solvableOperator_extendedHessianEnd hβ).embed n v) =
      (solvableOperator_extendedHessianEnd hβ).embed n
        (hessianEnd P π (hβ.add hb) v - extendedHessianEnd hβ v))
    {B B₁ : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hB : ∀ t (u : PairFields e), B t u =
      ((extendedHessianEnd hβ u - hessianEnd P π (h.1 t) u : PairFields e) :
        Completion (PairFields e)))
    (hB₁ : ∀ s, B₁ s = -(fderiv ℝ Φ ((solvableOperator_extendedHessianEnd hβ).embed n
          (formField e (A s - β) (IsFlowLine.isConnection_sub h hβ s))) +
        Λ ((solvableOperator_extendedHessianEnd hβ).embed n
          (formField e (A s - β) (IsFlowLine.isConnection_sub h hβ s)))))
    (t : ℝ) (x : Completion (PairFields e)) :
    ((solvableOperator_extendedHessianEnd hβ).inclusion ^ n) (B₁ t x) =
      B t (((solvableOperator_extendedHessianEnd hβ).inclusion ^ n) x) :=
  DFunLike.congr_fun (SolvableOperator.ext_embed
    (hT := solvableOperator_extendedHessianEnd hβ) (m := n)
    (f := ((solvableOperator_extendedHessianEnd hβ).inclusion ^ n).comp (B₁ t))
    (f' := (B t).comp ((solvableOperator_extendedHessianEnd hβ).inclusion ^ n))
    fun u => by
      simp only [hB₁, ContinuousLinearMap.comp_apply, neg_apply, add_apply]
      rw [hd, map_neg, inclusion_pow_embed_self, inclusion_pow_embed_self, hB,
        ← Completion.coe_neg, neg_sub]
      exact congrArg _ (congrArg₂ (· - ·) rfl
        (LinearMap.congr_fun (hessianEnd_congr (P := P) (π := π)
          (hβ.add (IsFlowLine.isConnection_sub h hβ t)) (h.1 t) (add_sub_cancel β (A t))) u))) x

/-- **A trajectory of index one as a piece for gluing**: in every order from the second its term
of order zero is a bounded path for which every bounded right hand side has a bounded solution,
and the homogeneous solutions are the multiples of its velocity, which is not zero. -/
theorem exists_trajectoryPieceInverse (h : IsFlowLine P π α γ A) (hα : IsConnection α)
    (hγ : IsConnection γ) (hβ : IsConnection β) (hreg : IsRegular P π A)
    (hidx : HasIndexOne P π A) (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjγ : Function.Injective (hessianEnd P π hγ)) {n : ℕ}
    {Φ : Completion (PairFields e) → Completion (PairFields e)}
    {Λ : Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hΦ : ContDiff ℝ ∞ Φ)
    (hΦb : ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k Φ x‖ ≤ C)
    (hd : ∀ (b : Form M) (hb : IsConnection b) (v : PairFields e),
      fderiv ℝ Φ ((solvableOperator_extendedHessianEnd hβ).embed n (formField e b hb))
          ((solvableOperator_extendedHessianEnd hβ).embed n v) +
        Λ ((solvableOperator_extendedHessianEnd hβ).embed n (formField e b hb))
          ((solvableOperator_extendedHessianEnd hβ).embed n v) =
      (solvableOperator_extendedHessianEnd hβ).embed n
        (hessianEnd P π (hβ.add hb) v - extendedHessianEnd hβ v)) :
    ∃ B₁ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∀ s, B₁ s = -(fderiv ℝ Φ ((solvableOperator_extendedHessianEnd hβ).embed n
            (formField e (A s - β) (IsFlowLine.isConnection_sub h hβ s))) +
          Λ ((solvableOperator_extendedHessianEnd hβ).embed n
            (formField e (A s - β) (IsFlowLine.isConnection_sub h hβ s))))) ∧
      (∀ f : ℝ →ᵇ Completion (PairFields e), ∃ v : ℝ →ᵇ Completion (PairFields e),
        IsWeak toCompletion (-(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd hβ)) B₁ f v) ∧
      ∃ k : ℝ →ᵇ Completion (PairFields e), k ≠ 0 ∧
        (∀ s, k s = (solvableOperator_extendedHessianEnd hβ).embed n
          (formField e (vectorField P π (A s)) (isConnection_vectorField P π (h.1 s)))) ∧
        IsWeak toCompletion (-(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd hβ)) B₁ 0 k ∧
        ∀ v : ℝ →ᵇ Completion (PairFields e),
          IsWeak toCompletion (-(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd hβ))
            B₁ 0 v →
            ∃ c : ℝ, v = c • k := by
  obtain ⟨B, hB, htop, k₀, hk₀, hk₀v, hne, hspan⟩ :=
    exists_flowLineKernel h hα hγ hβ hreg hidx hinjα hinjγ
  obtain ⟨B₁, hB₁⟩ := exists_pieceTerm hΦ hΦb Λ (isBddSmooth_piece h hα hγ hβ n)
  exact ⟨B₁, hB₁, exists_lift_onto_kernel (solvableOperator_extendedHessianEnd hβ)
    (inclusion_pow_pieceTerm h hβ hd hB hB₁) htop hk₀ hne hspan
    fun t => by rw [hk₀v, inclusion_pow_embed_self]⟩

end FarTopology.InstantonClosed

end
