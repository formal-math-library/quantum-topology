/-
Rigid solutions of good data have framings without unknowns.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingFraming
import Canon.InstantonFloer.Closed.Proofs.Gluing.ConstantSign
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingComplexOperator
import Canon.InstantonFloer.Closed.Proofs.Grading.PathValue
import Canon.InstantonFloer.Closed.Proofs.Naturality.RotatedClasses
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ParametrisedSign
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.RigidCongr

/-!
# Framings of rigid solutions

A moving equation with gaps at both ends, no decaying section in the kernel and a solution for
every bounded right hand side is bijective on the sections of the orientations, so the empty
border frames it.  Along frames at rest outside an interval a kernel free solution of two moving
perturbations whose value is not negative has value zero, so its equation is such a one.  So the
rigid solutions of good data have framings without unknowns.

* `FarTopology.InstantonClosed.exists_isPathFraming_of_rightHandSides_eq_top`: the framing.
* `FarTopology.InstantonClosed.exists_movingPath_solvable`: unique solvability.
* `FarTopology.InstantonClosed.exists_isPathFraming_of_mem_rigidSolutions`: rigid solutions.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SingularInstanton (Border)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {F : ℝ → OrientedFrame o}

/-- **A kernel free moving equation that is onto has a framing without unknowns and equations.** -/
theorem exists_isPathFraming_of_rightHandSides_eq_top
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {a : ℝ}
    (hl : ∀ t, t ≤ -a → F t = F (-a)) (hr : ∀ t, a ≤ t → F t = F a)
    {K : ℝ → End ℝ (PairFields e)} {L : ℝ → Pair M → Pair M}
    (hD : IsMovingOperator e F K (pathOperator L fun _ => 0))
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : IsZeroOrderPath isConnection_trivial K B)
    {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} {C κ μp μm : ℝ}
    (hκ : 0 < κ) (hp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * Real.exp (-κ * t))
    (hm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * Real.exp (κ * t))
    (hgp : IsEndGap toCompletion (movingHessian e F a) Bp μp)
    (hgm : IsEndGap toCompletion (movingHessian e F (-a)) Bm μm)
    (htop : pathRightHandSides toCompletion (movingHessian e F) B = ⊤)
    (hker : ∀ u ∈ sections e, pathOperator L (fun _ => 0) u = 0 → u = 0) :
    ∃ bA : Border (PairPath M) (PairPath M), bA.m = 0 ∧ bA.n = 0 ∧ IsPathFraming e L bA := by
  obtain ⟨-, huniq⟩ := hD.bijective_orientation hF hl hr hB hκ hp hm hgp hgm htop
    (hD.isLinearMap orientationSubmodule_le_smoothPaths) hker
  exact ⟨⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩, rfl, rfl, Even.zero,
    isFraming_of_level_zero rfl rfl fun f hf => huniq f hf⟩

variable {P : PerturbationFamily e} {π : P.Element}
  (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {a : ℝ} (ha : 0 ≤ a)
  (hFe : ∀ t, a ≤ |t| → F t = e) {δ : ℝ} (hδ : IsShift P π δ)
  (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsSmall P π) {f : Form M → ℝ}
  (hadd : ∀ A A' C (n : ℤ), IsPath A A' C →
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 n →
      (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)

include hF ha hFe hδ hM hπ hadd

section TwoGradients

variable {e' : OrientedFrame o} {P' : PerturbationFamily e'} {η : ℝ → P.Element}
  {η' : ℝ → P'.Element} {G : ℝ → Form M → Form M}
  (hG : ∀ t B, IsConnection B → G t B = P.gradient (η t) B + matForm (cofactorField e' e)
    (P'.gradient (η' t) (matForm (e.transition e') B)))
  (hη : ∀ j, IsBddSmooth j η) (hη' : ∀ j, IsBddSmooth j η') (hηπ : ∀ t, a < |t| → η t = π)
  (hη0 : ∀ t, a < |t| → η' t = 0) {α β : Form M}
  (hα : α ∈ criticalSet P π ∧ IsIrreducible e α) (hβ : β ∈ criticalSet P π ∧ IsIrreducible e β)
  {A : ℝ → Form M} (hA : IsPathSolution e F G α β A)
  (hker : ∀ u ∈ sections e, pathLinearization e F G A u = 0 → u = 0)
  (h0 : 0 ≤ pathValue P π f α β)

include hG hη hη' hηπ hη0 hα hβ hA hker h0

/-- **Along a kernel free solution whose value is not negative every bounded right hand side has
one bounded solution**: the term of the equation, its rates and the gaps at both ends. -/
theorem exists_movingPath_solvable :
    ∃ (B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))) (C κ μp μm : ℝ),
      0 < κ ∧
      IsZeroOrderPath isConnection_trivial
        (fun t => movingPathTerm P P' F hF η η' t (hA.1 t)) B ∧
      (∀ t, t ≤ 0 → ‖B t - endTerm P π hα.1.1‖ ≤ C * Real.exp (κ * t)) ∧
      (∀ t, 0 ≤ t → ‖B t - endTerm P π hβ.1.1‖ ≤ C * Real.exp (-κ * t)) ∧
      IsEndGap toCompletion (movingHessian e F a) (endTerm P π hβ.1.1) μp ∧
      IsEndGap toCompletion (movingHessian e F (-a)) (endTerm P π hα.1.1) μm ∧
      pathSolutions toCompletion (movingHessian e F) B = ⊥ ∧
      pathRightHandSides toCompletion (movingHessian e F) B = ⊤ := by
  obtain ⟨B, C, κ, hκ, hB, hm, hp, htm, htp⟩ :=
    exists_movingPath P P' F hF η η' ha hFe hη hη' (π := π) hηπ hη0 hα.1.1 hβ.1.1 hA
  have hla : a ≤ |(-a)| := by rw [abs_neg]; exact le_abs_self a
  have hgap : ∀ {c : Form M} (hc : IsConnection c), c ∈ criticalSet P π ∧ IsIrreducible e c →
      ∀ t, a ≤ |t| → ∃ μ, IsEndGap toCompletion (movingHessian e F t) (endTerm P π hc) μ :=
    fun hc h t ht => by
    obtain ⟨μ, -, hg⟩ := exists_isEndGap_hessian (P := P) (π := π) isConnection_trivial hc
      (by simpa using injective_hessianEnd_sub P π hc hδ h (c := 0) (left_mem_Icc.2 hδ.1.le))
      (endTerm_coe (P := P) (π := π) hc)
    exact ⟨μ, by rwa [movingHessian_eq_of_eq (hFe t ht)]⟩
  obtain ⟨μm, hgm⟩ := hgap hα.1.1 hα (-a) hla
  obtain ⟨μp, hgp⟩ := hgap hβ.1.1 hβ a (le_abs_self a)
  have hl : ∀ t, t ≤ -a → F t = F (-a) := fun t ht => by
    rw [hFe (-a) hla, hFe t (le_abs.2 (Or.inr (by linarith)))]
  have hr : ∀ t, a ≤ t → F t = F a := fun t ht => by
    rw [hFe a (le_abs_self a), hFe t (le_abs.2 (Or.inl ht))]
  obtain ⟨As, hAs, hAj⟩ := exists_movingOrders hF hl hr
  have hbot : pathSolutions toCompletion (movingHessian e F) B = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun x hx => by
      obtain ⟨u, hu, hDu, hux⟩ := (isMovingOperator_pathLinearization P P' F hF η η' hG
          hA.1).exists_sections_eq hF hl hr hAs hAj
        (exists_eigenScale_movingHessian F) hB hκ hp hm hgp hgm (g := 0)
        ((Set.ext_iff.1 coe_sectionsSubmodule _).1 (Submodule.zero_mem _)) x (by
          simpa only [map_zero, Pi.zero_apply, Completion.coe_zero, ← Pi.zero_def] using
            (show IsWeakPath toCompletion (movingHessian e F) B 0 x from hx))
      have hu0 : u = 0 := Subtype.ext (hker _ hu hDu)
      exact BoundedContinuousFunction.ext fun t => by simp [← hux, hu0, Completion.coe_zero]
  exact ⟨B, C, κ, μp, μm, hκ, hB, hm, hp, hgp, hgm, hbot,
    pathRightHandSides_eq_top_of_pathValue_eq_zero hF ha hFe hδ hα hβ hM hπ hadd htm htp hbot
      (le_antisymm (twoGradient_value_nonpos_of_kernel_eq_zero hG hF ha hFe hη hη' hηπ hη0 hδ hα hβ
        hA hM hπ hadd hker) h0)⟩

/-- **A kernel free solution of two moving perturbations whose value is not negative has a framing
without unknowns and equations**, between irreducible critical points. -/
theorem exists_isPathFraming_of_twoGradient_value_nonneg :
    ∃ bA : Border (PairPath M) (PairPath M), bA.m = 0 ∧ bA.n = 0 ∧
      IsPathFraming e (fun t => pathOperatorAt e F G t (A t)) bA := by
  obtain ⟨B, C, κ, μp, μm, hκ, hB, hm, hp, hgp, hgm, -, htop⟩ :=
    exists_movingPath_solvable hF ha hFe hδ hM hπ hadd hG hη hη' hηπ hη0 hα hβ hA hker h0
  have hla : a ≤ |(-a)| := by rw [abs_neg]; exact le_abs_self a
  have hl : ∀ t, t ≤ -a → F t = F (-a) := fun t ht => by
    rw [hFe (-a) hla, hFe t (le_abs.2 (Or.inr (by linarith)))]
  have hr : ∀ t, a ≤ t → F t = F a := fun t ht => by
    rw [hFe a (le_abs_self a), hFe t (le_abs.2 (Or.inl ht))]
  have hD := isMovingOperator_pathLinearization P P' F hF η η' hG hA.1
  rw [← pathOperator_pathOperatorAt_zero] at hD hker
  exact exists_isPathFraming_of_rightHandSides_eq_top hF hl hr hD hB hκ hp hm hgp hgm htop hker

end TwoGradients

/-- **Rigid solutions of good data have framings without unknowns and equations**, for gradients
that at connections are those of the coefficients. -/
theorem exists_isPathFraming_of_mem_rigidSolutions {ρ : ℝ → P.Element} (hρ : ContDiff ℝ ∞ ρ)
    (hρ0 : ∀ t, a ≤ |t| → ρ t = 0) {G : ℝ → Form M → Form M}
    (hG : ∀ t B, IsConnection B → G t B = P.gradient (π + ρ t) B)
    (hgood : IsGoodPath P π f F fun t => P.gradient (π + ρ t)) {d : OrientationData P π}
    {b c : IrreducibleCriticalClass P π} {A : ℝ → Form M} (hA : A ∈ rigidSolutions F G d b c) :
    ∃ bA : Border (PairPath M) (PairPath M), bA.m = 0 ∧ bA.n = 0 ∧
      IsPathFraming e (fun t => pathOperatorAt e F G t (A t)) bA := by
  rw [rigidSolutions_congr hG] at hA
  obtain ⟨g, hg, hsol, hker⟩ := hA
  have hc := gaugeTransform_mem_criticalSet P π hg (mem_criticalSet_rep d c)
  obtain ⟨bA, hm, hn, hb⟩ := exists_isPathFraming_of_twoGradient_value_nonneg hF ha hFe hδ hM
    hπ hadd (η := fun t => π + ρ t) (η' := fun _ => (0 : P.Element))
    (fun t X _ => gradient_eq_twoGradient (π + ρ t) X) (isBddSmooth_add_of_support π hρ hρ0)
    (fun j => isBddSmooth_const (0 : P.Element) j) (fun t ht => by simp [hρ0 t ht.le])
    (fun _ _ => rfl) ⟨mem_criticalSet_rep d b, isIrreducible_rep d b⟩
    ⟨hc, isIrreducible_gaugeTransform (isIrreducible_rep d c) hg⟩ hsol hker
    (hgood.nonneg _ (mem_criticalSet_rep d b) _ hc A hsol)
  exact ⟨bA, hm, hn, hb.congr fun t v hv =>
    (pathOperatorAt_congr_isConnection hG t (hsol.1 t) v hv).symm⟩

end FarTopology.InstantonClosed

end
