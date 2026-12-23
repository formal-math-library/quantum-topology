/-
The value of a solution of moving coefficients between irreducible critical points.
-/
import Canon.InstantonFloer.Closed.Proofs.Grading.TwoGradientValue

/-!
# The value along moving frames and coefficients

Let frames that are `e` outside an interval of times and coefficients that are those of `π` there
have a solution between irreducible critical points of `π`.  They are two gradient data whose
second gradient vanishes.  So without kernel the value is not positive; a solution that is
transversely cut out has a value that is not negative, and it is zero exactly without kernel.

## Main results

* `FarTopology.InstantonClosed.pathValue_nonpos_of_kernel_eq_zero`: no kernel.
* `FarTopology.InstantonClosed.pathValue_nonneg_of_isOntoSolution`: transversely cut out.
* `FarTopology.InstantonClosed.pathValue_eq_zero_iff_kernel_eq_zero`: value zero.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element}

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- A smooth path that is constant outside an interval is bounded smooth. -/
theorem isBddSmooth_add_of_support {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (c : X)
    {ρ : ℝ → X} (hρ : ContDiff ℝ ∞ ρ) {a : ℝ} (hρ0 : ∀ t, a ≤ |t| → ρ t = 0) (j : ℕ) :
    IsBddSmooth j fun t => c + ρ t := by
  have key : ∀ (j : ℕ) {f : ℝ → X}, ContDiff ℝ ∞ f → HasCompactSupport f → IsBddSmooth j f := by
    intro j
    induction j with
    | zero => exact fun hf hs => ⟨hf.continuous, hf.continuous.bounded_above_of_compact_support hs⟩
    | succ j ih =>
      exact fun hf hs => ⟨hf.continuous.bounded_above_of_compact_support hs, _,
        fun t => ((hf.differentiable (by simp)) t).hasDerivAt,
        ih (contDiff_infty_iff_deriv.1 hf).2 hs.deriv⟩
  exact (isBddSmooth_const c j).add (key j hρ
    (HasCompactSupport.intro (K := Icc (-a) a) isCompact_Icc fun t ht =>
      hρ0 t (le_of_lt (lt_of_not_ge fun h => ht (abs_le.1 h)))))

variable {F : ℝ → OrientedFrame o}
  (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) {a : ℝ} (ha : 0 ≤ a)
  (hFe : ∀ t, a ≤ |t| → F t = e) {ρ : ℝ → P.Element} (hρ : ContDiff ℝ ∞ ρ)
  (hρ0 : ∀ t, a ≤ |t| → ρ t = 0) {δ : ℝ} (hδ : IsShift P π δ) {α β : Form M}
  (hα : α ∈ criticalSet P π ∧ IsIrreducible e α) (hβ : β ∈ criticalSet P π ∧ IsIrreducible e β)
  {A : ℝ → Form M} (hA : IsPathSolution e F (fun t => P.gradient (π + ρ t)) α β A)

omit [CompactSpace M] [T2Space M] in
/-- One moving perturbation as two, the second being zero. -/
theorem gradient_eq_twoGradient (η : P.Element) (X : Form M) :
    P.gradient η X = P.gradient η X +
      matForm (cofactorField e e) (P.gradient (0 : P.Element) (matForm (e.transition e) X)) := by
  rw [show P.gradient (0 : P.Element) (matForm (e.transition e) X) = 0 from
    gradient_zero_element P _]
  funext i x
  simp [matForm]

variable [ConnectedSpace M]

include hF ha hFe hρ hρ0 hA

/-- **The term along a solution**: its ends and rates and the equation. -/
theorem exists_pathTerm_operator (hα : IsConnection α) (hβ : IsConnection β) :
    ∃ (K : ℝ → End ℝ (PairFields e))
      (B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))) (C κ : ℝ),
      0 < κ ∧ IsZeroOrderPath isConnection_trivial K B ∧
      (∀ t, t ≤ 0 → ‖B t - endTerm P π hα‖ ≤ C * Real.exp (κ * t)) ∧
      (∀ t, 0 ≤ t → ‖B t - endTerm P π hβ‖ ≤ C * Real.exp (-κ * t)) ∧
      Tendsto B atBot (𝓝 (endTerm P π hα)) ∧ Tendsto B atTop (𝓝 (endTerm P π hβ)) ∧
      IsMovingOperator e F K (pathLinearization e F (fun t => P.gradient (π + ρ t)) A) ∧
      ∃ (K' : ℝ → End ℝ (PairFields e))
        (B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))),
        IsZeroOrderPath isConnection_trivial K' B' ∧ ∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫ :=
  exists_twoGradientTerm_operator (η := fun t => π + ρ t) (η' := fun _ => (0 : P.Element))
    (fun t X _ => gradient_eq_twoGradient (π + ρ t) X) hF ha hFe
    (isBddSmooth_add_of_support π hρ hρ0) (fun j => isBddSmooth_const (0 : P.Element) j)
    (fun t ht => by simp [hρ0 t ht.le]) (fun _ _ => rfl) hA hα hβ

include hδ hα hβ

/-- **The term with the sections of the solutions**: the bounded solutions are kernel sections,
the fields of kernel sections are strong solutions and, if the solution is transversely cut out,
the adjoint equation has no bounded solution. -/
theorem exists_pathTerm_sections :
    ∃ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      Tendsto B atBot (𝓝 (endTerm P π hα.1.1)) ∧ Tendsto B atTop (𝓝 (endTerm P π hβ.1.1)) ∧
      (∀ x : ℝ →ᵇ Completion (PairFields e),
        IsWeakPath toCompletion (movingHessian e F) B 0 x →
          ∃ u : smoothPaths M, (u : PairPath M) ∈ sections e ∧
            pathLinearization e F (fun t => P.gradient (π + ρ t)) A u = 0 ∧
              ∀ t, (pathPairFields e F u t : Completion (PairFields e)) = x t) ∧
      (∀ u : smoothPaths M, (u : PairPath M) ∈ sections e →
        pathLinearization e F (fun t => P.gradient (π + ρ t)) A u = 0 →
          ∃ x : ℝ →ᵇ Completion (PairFields e),
            (∀ t, x t = (pathPairFields e F u t : Completion (PairFields e))) ∧
              IsWeakPath toCompletion (movingHessian e F) B 0 x ∧
                IsStrongPath toCompletion (movingHessian e F) B x) ∧
      (IsOntoSolution e F (fun t => P.gradient (π + ρ t)) A →
        ∃ B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
          (∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫) ∧
            ∀ x : ℝ →ᵇ Completion (PairFields e),
              IsWeakPath toCompletion (fun t => movingHessian e F (-t)) B' 0 x → x = 0) :=
  exists_twoGradientTerm_sections (η := fun t => π + ρ t) (η' := fun _ => (0 : P.Element))
    (fun t X _ => gradient_eq_twoGradient (π + ρ t) X) hF ha hFe
    (isBddSmooth_add_of_support π hρ hρ0) (fun j => isBddSmooth_const (0 : P.Element) j)
    (fun t ht => by simp [hρ0 t ht.le]) (fun _ _ => rfl) hδ hα hβ hA

variable (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsSmall P π) {f : Form M → ℝ}
  (hadd : ∀ A A' C (n : ℤ), IsPath A A' C →
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 n →
      (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)

include hM hπ hadd

/-- **A solution without kernel has no positive value.** -/
theorem pathValue_nonpos_of_kernel_eq_zero
    (hker : ∀ u ∈ sections e, pathLinearization e F (fun t => P.gradient (π + ρ t)) A u = 0 →
      u = 0) :
    pathValue P π f α β ≤ 0 :=
  twoGradient_value_nonpos_of_kernel_eq_zero (η := fun t => π + ρ t)
    (η' := fun _ => (0 : P.Element))
    (fun t X _ => gradient_eq_twoGradient (π + ρ t) X) hF ha hFe
    (isBddSmooth_add_of_support π hρ hρ0) (fun j => isBddSmooth_const (0 : P.Element) j)
    (fun t ht => by simp [hρ0 t ht.le]) (fun _ _ => rfl) hδ hα hβ hA hM hπ hadd hker

variable (honto : IsOntoSolution e F (fun t => P.gradient (π + ρ t)) A)

include honto

/-- **The dimension of the kernel is the value** where the solution is transversely cut out. -/
theorem exists_finrank_pathSolutions_eq_pathValue :
    ∃ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (finrank ℝ (pathSolutions toCompletion (movingHessian e F) B) : ℝ) = pathValue P π f α β ∧
      ((∀ u ∈ sections e, pathLinearization e F (fun t => P.gradient (π + ρ t)) A u = 0 → u = 0) ↔
        finrank ℝ (pathSolutions toCompletion (movingHessian e F) B) = 0) :=
  exists_finrank_twoGradientSolutions_eq_pathValue (η := fun t => π + ρ t)
    (η' := fun _ => (0 : P.Element))
    (fun t X _ => gradient_eq_twoGradient (π + ρ t) X) hF ha hFe
    (isBddSmooth_add_of_support π hρ hρ0) (fun j => isBddSmooth_const (0 : P.Element) j)
    (fun t ht => by simp [hρ0 t ht.le]) (fun _ _ => rfl) hδ hα hβ hA hM hπ hadd honto

/-- **The value of a solution that is transversely cut out is not negative.** -/
theorem pathValue_nonneg_of_isOntoSolution : 0 ≤ pathValue P π f α β := by
  obtain ⟨B, hB, -⟩ :=
    exists_finrank_pathSolutions_eq_pathValue hF ha hFe hρ hρ0 hδ hα hβ hA hM hπ hadd honto
  exact hB ▸ Nat.cast_nonneg _

/-- **Value zero is no kernel** where the solution is transversely cut out. -/
theorem pathValue_eq_zero_iff_kernel_eq_zero :
    pathValue P π f α β = 0 ↔
      ∀ u ∈ sections e, pathLinearization e F (fun t => P.gradient (π + ρ t)) A u = 0 → u = 0 := by
  obtain ⟨B, hB, hiff⟩ :=
    exists_finrank_pathSolutions_eq_pathValue hF ha hFe hρ hρ0 hδ hα hβ hA hM hπ hadd honto
  rw [hiff, ← hB, Nat.cast_eq_zero]

end FarTopology.InstantonClosed

end
