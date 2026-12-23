/-
The value of a solution of two moving perturbations between irreducible critical points.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingPathReverse
import Canon.InstantonFloer.Closed.Proofs.Generic.ContractionPieces
import Canon.InstantonFloer.Closed.Proofs.Grading.HomotopyKernelValue
import Canon.InstantonFloer.Closed.Proofs.Grading.PathIndex
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GoodPath

/-!
# The value along moving frames and two moving perturbations

Let frames that are `e` outside an interval of times and gradients, of a perturbation of the first
frame plus the moved one of a second, that are those of `π` there have a solution between
irreducible critical points of `π`.  Its linearised operator is on the fields a moving equation
whose index is the value of the solution.  So without kernel the value is not positive; a solution
that is transversely cut out has a value that is not negative, and it is zero exactly without
kernel.

## Main results

* `FarTopology.InstantonClosed.hasChainRule_twoGradient`: the chain rule.
* `FarTopology.InstantonClosed.exists_twoGradientTerm_operator`: the equation, for any ends.
* `FarTopology.InstantonClosed.cast_pathIndex_eq_pathValue`: the index.
* `FarTopology.InstantonClosed.twoGradient_value_nonpos_of_kernel_eq_zero`: no kernel.
* `FarTopology.InstantonClosed.exists_finrank_twoGradientSolutions_eq_pathValue`: transversely
  cut out.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {η : ℝ → P.Element} {η' : ℝ → P'.Element}
  {G : ℝ → Form M → Form M}
  (hG : ∀ t B, IsConnection B → G t B = P.gradient (η t) B + matForm (cofactorField e' e)
    (P'.gradient (η' t) (matForm (e.transition e') B)))

include hG

omit [T2Space M] in
/-- The gradients of two paths of coefficients have a chain rule in every moving frame. -/
theorem hasChainRule_twoGradient (F : ℝ → OrientedFrame o) : HasChainRule e F G := by
  refine hasChainRule_of_hasDerivAt fun t => ⟨fun B b => P.gradientDeriv (η t) B b +
    matForm (cofactorField e' e) (P'.gradientDeriv (η' t) (matForm (e.transition e') B)
      (matForm (e.transition e') b)), fun C hC hCc s a x => ?_⟩
  have hC' : IsSmoothPath fun q => matForm (e.transition e') (C q) := isSmoothPath_matForm
    (fun i j => (contMDiff_transition e e' i j).comp contMDiff_snd) hC
  have h := fun l => hasDerivAt_gradient_path (P := P') (π := η' t) hC'
    (fun q => isConnection_matForm e e' (hCc q)) s l x
  simp only [Cylinder.formVelocity_matForm _ hC] at h
  refine ((hasDerivAt_gradient_path (P := P) (π := η t) hC hCc s a x).fun_add
    (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun l _ =>
      (h l).const_smul (cofactorField e' e x a l))).congr_of_eventuallyEq
        (.of_forall fun q => ?_)
  show G t (C q) a x = _
  rw [hG t _ (hCc q)]
  rfl

omit [T2Space M] in
/-- The gradients of two paths of coefficients are covariant. -/
theorem twoGradient_gaugeTransform {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) (t : ℝ) {B : Form M}
    (hB : IsConnection B) :
    G t (gaugeTransform e g B) = fun a x => star (g x) * G t B a x * g x := by
  rw [hG t _ (isConnection_gaugeTransform e hg hB), hG t B hB,
    P.gradient_gaugeTransform _ hg hB, ← gaugeTransform_matForm,
    P'.gradient_gaugeTransform _ hg (isConnection_matForm e e' hB), matForm_conj]
  funext a x
  simp [mul_add, add_mul]

omit hG

variable [ConnectedSpace M] {F : ℝ → OrientedFrame o}
  (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) {a : ℝ} (ha : 0 ≤ a)
  (hFe : ∀ t, a ≤ |t| → F t = e) (hη : ∀ j, IsBddSmooth j η) (hη' : ∀ j, IsBddSmooth j η')
  (hηπ : ∀ t, a < |t| → η t = π) (hη0 : ∀ t, a < |t| → η' t = 0) {δ : ℝ}
  (hδ : IsShift P π δ) {α β : Form M}
  (hα : α ∈ criticalSet P π ∧ IsIrreducible e α) (hβ : β ∈ criticalSet P π ∧ IsIrreducible e β)
  {A : ℝ → Form M} (hA : IsPathSolution e F G α β A)

include hG hF ha hFe hη hη' hηπ hη0 hA

/-- **The term along a solution**: its ends and rates and the equation. -/
theorem exists_twoGradientTerm_operator (hα : IsConnection α) (hβ : IsConnection β) :
    ∃ (K : ℝ → End ℝ (PairFields e))
      (B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))) (C κ : ℝ),
      0 < κ ∧ IsZeroOrderPath isConnection_trivial K B ∧
      (∀ t, t ≤ 0 → ‖B t - endTerm P π hα‖ ≤ C * Real.exp (κ * t)) ∧
      (∀ t, 0 ≤ t → ‖B t - endTerm P π hβ‖ ≤ C * Real.exp (-κ * t)) ∧
      Tendsto B atBot (𝓝 (endTerm P π hα)) ∧ Tendsto B atTop (𝓝 (endTerm P π hβ)) ∧
      IsMovingOperator e F K (pathLinearization e F G A) ∧
      ∃ (K' : ℝ → End ℝ (PairFields e))
        (B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))),
        IsZeroOrderPath isConnection_trivial K' B' ∧ ∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫ := by
  obtain ⟨B, C, κ, hκ, hB, hKm, hKp, hm, hp⟩ :=
    exists_movingPath P P' F hF η η' ha hFe hη hη' (π := π) hηπ hη0 hα hβ hA
  exact ⟨_, B, C, κ, hκ, hB, hKm, hKp, hm, hp,
    isMovingOperator_pathLinearization P P' F hF η η' hG hA.1,
    exists_movingPath_adjoint P P' F hF η η' hFe hA.1 hB⟩

include hδ hα hβ

/-- **The term with the sections of the solutions**: the bounded solutions are kernel sections,
the fields of kernel sections are strong solutions and, if the solution is transversely cut out,
the adjoint equation has no bounded solution. -/
theorem exists_twoGradientTerm_sections :
    ∃ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      Tendsto B atBot (𝓝 (endTerm P π hα.1.1)) ∧ Tendsto B atTop (𝓝 (endTerm P π hβ.1.1)) ∧
      (∀ x : ℝ →ᵇ Completion (PairFields e),
        IsWeakPath toCompletion (movingHessian e F) B 0 x →
          ∃ u : smoothPaths M, (u : PairPath M) ∈ sections e ∧
            pathLinearization e F G A u = 0 ∧
              ∀ t, (pathPairFields e F u t : Completion (PairFields e)) = x t) ∧
      (∀ u : smoothPaths M, (u : PairPath M) ∈ sections e →
        pathLinearization e F G A u = 0 →
          ∃ x : ℝ →ᵇ Completion (PairFields e),
            (∀ t, x t = (pathPairFields e F u t : Completion (PairFields e))) ∧
              IsWeakPath toCompletion (movingHessian e F) B 0 x ∧
                IsStrongPath toCompletion (movingHessian e F) B x) ∧
      (IsOntoSolution e F G A →
        ∃ B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
          (∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫) ∧
            ∀ x : ℝ →ᵇ Completion (PairFields e),
              IsWeakPath toCompletion (fun t => movingHessian e F (-t)) B' 0 x → x = 0) := by
  obtain ⟨K, B, C, κ, hκ, hB, hKm, hKp, hm, hp, hD, K', B', hK', hadj⟩ :=
    exists_twoGradientTerm_operator hG hF ha hFe hη hη' hηπ hη0 hA hα.1.1 hβ.1.1
  have hl : ∀ t, t ≤ -a → F t = F (-a) := fun t ht => by
    rw [hFe t (by rw [abs_of_nonpos (by linarith)]; linarith),
      hFe (-a) (by rw [abs_neg, abs_of_nonneg ha])]
  have hr : ∀ t, a ≤ t → F t = F a := fun t ht => by
    rw [hFe t (ht.trans (le_abs_self t)), hFe a (le_abs_self a)]
  have hgap : ∀ {c : Form M} (hc : IsConnection c), c ∈ criticalSet P π ∧ IsIrreducible e c →
      ∀ t, a ≤ |t| → ∃ μ, IsEndGap toCompletion (movingHessian e F t) (endTerm P π hc) μ :=
    fun hc h t ht => by
    obtain ⟨μ, -, hg⟩ := exists_isEndGap_hessian (P := P) (π := π) isConnection_trivial hc
      (by simpa using injective_hessianEnd_sub P π hc hδ h (c := 0) (left_mem_Icc.2 hδ.1.le))
      (endTerm_coe (P := P) (π := π) hc)
    exact ⟨μ, by rwa [movingHessian_eq_of_eq (hFe t ht)]⟩
  have hla : a ≤ |(-a)| := by rw [abs_neg, abs_of_nonneg ha]
  obtain ⟨μm, hgm⟩ := hgap hα.1.1 hα (-a) hla
  obtain ⟨μp, hgp⟩ := hgap hβ.1.1 hβ a (le_abs_self a)
  obtain ⟨As, hAs, hAj, -⟩ := exists_orderPaths (e := e) F hF (frame_eq_clamp_of_rest ha hl hr)
  refine ⟨B, hm, hp, fun x hx => ?_,
    fun u hu hDu => hD.exists_isStrongPath_of_sections hF ha hl hr hB hu hDu,
    fun honto => ⟨B', hadj, fun x hx => ?_⟩⟩
  · exact hD.exists_sections_eq hF hl hr hAs hAj (exists_eigenScale_movingHessian F) hB hκ hKp
      hKm hgp hgm (g := 0) ((Set.ext_iff.1 coe_sectionsSubmodule _).1 (Submodule.zero_mem _)) x
      (by simpa only [map_zero, Pi.zero_apply, Completion.coe_zero, ← Pi.zero_def] using hx)
  · obtain ⟨μ₁, hg₁⟩ := hgap hα.1.1 hα (-a) hla
    obtain ⟨μ₂, hg₂⟩ := hgap hβ.1.1 hβ a (le_abs_self a)
    obtain ⟨c, hc, hcx⟩ := exists_sections_eq_reversed_frames hF ha hl hr hK' hκ
      (fun t ht => by
        rw [norm_sub_eq_of_adjoint (adjoint_endTerm hα.1.1) (hadj t),
          show -κ * t = κ * -t by ring]
        exact hKm (-t) (by linarith))
      (fun t ht => by
        rw [norm_sub_eq_of_adjoint (adjoint_endTerm hβ.1.1) (hadj t),
          show κ * t = -κ * -t by ring]
        exact hKp (-t) (by linarith)) hg₁ hg₂ hx
    exact eq_zero_of_reversed_path_section F hF ha hl hr (hasChainRule_twoGradient hG F)
      (fun g hg t X hX => twoGradient_gaugeTransform hG hg t hX) hA hB hD honto hadj hx hc hcx

variable (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsSmall P π) {f : Form M → ℝ}
  (hadd : ∀ A A' C (n : ℤ), IsPath A A' C →
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 n →
      (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)

include hM hπ hadd

omit hG hη hη' hηπ hη0 hA in
/-- **The value is the index.** -/
theorem cast_pathIndex_eq_pathValue
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hm : Tendsto B atBot (𝓝 (endTerm P π hα.1.1)))
    (hp : Tendsto B atTop (𝓝 (endTerm P π hβ.1.1))) :
    (pathIndex toCompletion (movingHessian e F) B : ℝ) = pathValue P π f α β := by
  have hC := isPath_segment (M := M) isConnection_trivial hα.1.1
  have hC' := isPath_segment (M := M) isConnection_trivial hβ.1.1
  obtain ⟨n, hn⟩ := exists_isSpectralFlow_shiftedHessian P π δ hC
  obtain ⟨n', hn'⟩ := exists_isSpectralFlow_shiftedHessian P π δ hC'
  rw [pathIndex_eq_flow_sub_of_rest hF ha hFe hδ hα hβ hm hp hM hπ hC hC' hn hn',
    flow_sub_eq_potential hadd hadd rfl hC hC' hn hn', pathValue]

omit hG hη hη' hηπ hη0 hA in
/-- **Value zero without bounded solutions is onto.** -/
theorem pathRightHandSides_eq_top_of_pathValue_eq_zero
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hm : Tendsto B atBot (𝓝 (endTerm P π hα.1.1)))
    (hp : Tendsto B atTop (𝓝 (endTerm P π hβ.1.1)))
    (hbot : pathSolutions toCompletion (movingHessian e F) B = ⊥)
    (h0 : pathValue P π f α β = 0) :
    pathRightHandSides toCompletion (movingHessian e F) B = ⊤ := by
  have := finiteDimensional_pathCokernel_of_rest hF ha hFe hδ hα hβ hm hp
  have h := cast_pathIndex_eq_pathValue hF ha hFe hδ hα hβ hM hπ hadd hm hp
  rw [h0, Int.cast_eq_zero, pathIndex, hbot, finrank_bot, Nat.cast_zero, zero_sub, neg_eq_zero,
    Nat.cast_eq_zero] at h
  exact Submodule.Quotient.subsingleton_iff.1 (Module.finrank_zero_iff.1 h)

/-- **A solution without kernel has no positive value.** -/
theorem twoGradient_value_nonpos_of_kernel_eq_zero
    (hker : ∀ u ∈ sections e, pathLinearization e F G A u = 0 →
      u = 0) :
    pathValue P π f α β ≤ 0 := by
  obtain ⟨B, hm, hp, hsec, -, -⟩ :=
    exists_twoGradientTerm_sections hG hF ha hFe hη hη' hηπ hη0 hδ hα hβ hA
  have hbot : pathSolutions toCompletion (movingHessian e F) B = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun x hx => by
      obtain ⟨u, hu, hDu, hux⟩ := hsec x hx
      have hu0 : u = 0 := Subtype.ext (hker _ hu hDu)
      exact BoundedContinuousFunction.ext fun t => by simp [← hux, hu0, Completion.coe_zero]
  rw [← cast_pathIndex_eq_pathValue hF ha hFe hδ hα hβ hM hπ hadd hm hp, pathIndex,
    hbot, finrank_bot]
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ
    ((ℝ →ᵇ Completion (PairFields e)) ⧸ pathRightHandSides toCompletion (movingHessian e F) B))]

variable (honto : IsOntoSolution e F G A)

include honto

/-- **The dimension of the kernel is the value** where the solution is transversely cut out. -/
theorem exists_finrank_twoGradientSolutions_eq_pathValue :
    ∃ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (finrank ℝ (pathSolutions toCompletion (movingHessian e F) B) : ℝ) = pathValue P π f α β ∧
      ((∀ u ∈ sections e, pathLinearization e F G A u = 0 → u = 0) ↔
        finrank ℝ (pathSolutions toCompletion (movingHessian e F) B) = 0) := by
  obtain ⟨B, hm, hp, hsec, hker, hrev⟩ :=
    exists_twoGradientTerm_sections hG hF ha hFe hη hη' hηπ hη0 hδ hα hβ hA
  obtain ⟨B', hadj, hrev⟩ := hrev honto
  have hstrong : ∀ x : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (movingHessian e F) B 0 x →
        IsStrongPath toCompletion (movingHessian e F) B x := fun x hx => by
    obtain ⟨u, hu, hDu, hux⟩ := hsec x hx
    obtain ⟨y, hy, -, hys⟩ := hker u hu hDu
    rwa [show y = x from BoundedContinuousFunction.ext fun t => (hy t).trans (hux t)] at hys
  have htop := pathRightHandSides_eq_top_of_rest hF ha hFe hδ hα hβ hm hp hM hadj hstrong hrev
  have := finiteDimensional_pathSolutions_of_rest hF ha hFe hδ hα hβ hm hp
  refine ⟨B, ?_, fun h => ?_, fun h u hu hDu => ?_⟩
  · rw [← cast_pathIndex_eq_pathValue hF ha hFe hδ hα hβ hM hπ hadd hm hp,
      pathIndex_eq_finrank_of_eq_top htop, Int.cast_natCast]
  · rw [show pathSolutions toCompletion (movingHessian e F) B = ⊥ from
      (Submodule.eq_bot_iff _).2 fun x hx => ?_, finrank_bot]
    obtain ⟨u, hu, hDu, hux⟩ := hsec x hx
    have hu0 : u = 0 := Subtype.ext (h _ hu hDu)
    exact BoundedContinuousFunction.ext fun t => by simp [← hux, hu0, Completion.coe_zero]
  · set us : smoothPaths M := ⟨u, ⟨⟨hu.1, hu.2.1⟩, hu.2.2.1⟩⟩
    obtain ⟨x, hx, hxw, -⟩ := hker us hu hDu
    have h0 : x = 0 :=
      congrArg Subtype.val (finrank_zero_iff_forall_zero.1 h (⟨x, hxw⟩ : pathSolutions _ _ B))
    exact congrArg Subtype.val ((injective_pathPairFields (e := e) (F := F))
      (a₁ := us) (a₂ := 0) (funext fun t => Completion.coe_injective _
        ((hx t).symm.trans (by simp [h0, Completion.coe_zero]))))

end FarTopology.InstantonClosed

end
