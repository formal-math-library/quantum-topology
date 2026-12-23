/-
Unipotent symplectic changes of states of abelian BF theory.
-/
import Canon.FieldTheory.BVBFV.AbelianBFState
import Canon.Lemmas.FieldTheory.BVBFV.State.Distributional
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.ExactChange
import Canon.Lemmas.FieldTheory.BVBFV.UnipotentChange

/-!
# Unipotent changes of states

A state that solves the modified quantum master equation and the same state after a unipotent
symplectic change of the residual fields differ by an exact state.

## Main results

* `BVBFV.exists_isRegular_comap_sub`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {V : ℤ → Type} [∀ g, AddCommGroup (V g)]
  [∀ g, Module ℝ (V g)] {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {N : ∀ g, V g →ₗ[ℝ] V g}
  {f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}

/-- The derivation by `N` keeps the kernels. -/
theorem HasKernels.derivation_residualField (hf : HasKernels f) :
    HasKernels (derivation (residualField (boundaryFields P) N) f) := by
  intro r m i
  induction r generalizing f with
  | nil =>
    convert (kernelFunctions i).zero_mem using 1
    funext β
    show derivation _ f (List.ofFn fun k => boundaryPoint V (β k)) = 0
    have key : ∀ (l : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point),
        (∀ x ∈ l, (residualField (boundaryFields P) N).apply x = []) → ∀ p,
          derivation (residualField (boundaryFields P) N) p l = (0 : ℂ) := by
      intro l
      induction l with
      | nil => exact fun _ _ => rfl
      | cons x l ih =>
        intro hl p
        rw [derivation_cons, hl x (List.mem_cons_self ..), List.map_nil, List.sum_nil,
          ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)), mul_zero, add_zero]
    refine key _ (fun x hx => ?_) f
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
    exact apply_residualField_right _ (i k) rfl
  | cons x r ih =>
    obtain ⟨i₀, v⟩ := x
    obtain ⟨g⟩ : ULift.{0} ℤ := i₀
    change V g at v
    convert (kernelFunctions i).add_mem (hf (⟨⟨g⟩, N g v⟩ :: r) m i)
      (ih (hf.insertion (⟨⟨g⟩, v⟩ : (GradedSpace.ofDegrees V).Point))) using 1
    funext β
    exact congrFun (insertion_derivation_residualField v f) _

/-- The Hamiltonian of a change has kernels. -/
theorem hasKernels_changeHamiltonian (hb : IsOddSymplectic b) :
    HasKernels (changeHamiltonian (R := ℂ) hb (boundaryFields P) N) := by
  have : ∀ g, FiniteDimensional ℝ (V g) := hb.1
  refine Finset.sum_induction _ HasKernels (fun _ _ => HasKernels.add) hasKernels_zero fun g _ => ?_
  rw [finsum_eq_sum_of_fintype]
  exact Finset.sum_induction _ HasKernels (fun _ _ => HasKernels.add) hasKernels_zero fun i _ =>
    ((hasKernels_pairingFunctional _).mul (hasKernels_pairingFunctional _)).smul _

/-- The series of a change of a regular functional is regular. -/
theorem isRegular_changeSeries (hb : IsOddSymplectic b) (hN : ∀ g v, N g (N g v) = 0)
    (hf : IsRegular f) : IsRegular (changeSeries hb N f) := by
  obtain ⟨hmem, hker⟩ := (isRegular_iff f).1 hf
  refine (isRegular_iff _).2 ⟨changeSeries_mem hb hN hmem, fun r m i => ?_⟩
  have hiter : ∀ k, HasKernels ((derivationHom (residualField (boundaryFields P) N))^[k]
      (mul (changeHamiltonian hb (boundaryFields P) N) f)) := fun k => by
    induction k with
    | zero => exact (hasKernels_changeHamiltonian hb).mul hker
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.derivation_residualField
  have hsum : HasKernels (∑ k ∈ Finset.range (r.length + m + 1),
      algebraMap ℝ ℂ ((k + 1).factorial : ℝ)⁻¹ •
        (derivationHom (residualField (boundaryFields P) N))^[k]
          (mul (changeHamiltonian hb (boundaryFields P) N) f)) :=
    Finset.sum_induction _ HasKernels (fun _ _ => HasKernels.add) hasKernels_zero
      fun k _ => (hiter k).smul _
  convert hsum r m i using 1
  funext β
  exact changeSeries_apply hb hN hmem _ (by simp [residualList])

/-- The series of a change commutes with real multiples. -/
theorem changeSeries_smul (hb : IsOddSymplectic b) (c : ℝ) :
    changeSeries hb N (c • f) = c • changeSeries hb N f := by
  have hc : ∀ p : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ,
      c • p = (c : ℂ) • p := fun p => funext fun l => Complex.real_smul
  funext l
  simp only [changeSeries, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hlin : ∀ (j : ℕ) (p : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ),
      (derivationHom (residualField (boundaryFields P) N))^[j] ((c : ℂ) • p) =
        (c : ℂ) • (derivationHom (residualField (boundaryFields P) N))^[j] p := fun j p => by
    induction j generalizing p with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply, map_smul, ih, Function.iterate_succ_apply]
  rw [hc f, mul_smul', hlin, Pi.smul_apply, smul_eq_mul]
  ring

/-- **A unipotent symplectic change of a state that solves the master equation is exact.** -/
theorem exists_isRegular_comap_sub {ħ : ℝ} (hħ : ħ ≠ 0) (hb : IsOddSymplectic b)
    (hN : ∀ g v, N g (N g v) = 0)
    (hU : ∀ g h v w, b g h (v + N g v) (w + N h w) = b g h v w)
    {Ψ : GradedBasis V → List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}
    (hΨ : IsHalfDensity Ψ) (hreg : ∀ e, IsRegular (Ψ e)) (hQ : SolvesMasterEquation b ħ Ψ) :
    ∃ χ : GradedBasis V → List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ,
      IsHalfDensity χ ∧ (∀ e, IsRegular (χ e)) ∧
        (∀ e m, HasDegree m (Ψ e) → HasDegree (m - 1) (χ e)) ∧
        ∀ e, comap (residualSubst (boundaryFields P) fun g => LinearMap.id + N g) (Ψ e) - Ψ e =
          quantumOperator b ħ (χ e) := by
  set c : ℂ := (ħ : ℂ) ^ 2
  have hc : c ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hħ)
  refine ⟨fun e => c⁻¹ • changeSeries hb N (Ψ e), fun e e' => ?_,
    fun e => (isRegular_changeSeries hb hN (hreg e)).smul _, ?_, fun e => ?_⟩
  · show c⁻¹ • changeSeries hb N (Ψ e') = _ • c⁻¹ • changeSeries hb N (Ψ e)
    rw [hΨ e e', changeSeries_smul, smul_comm]
  · intro e m hm l hl
    show c⁻¹ • changeSeries hb N (Ψ e) l = 0
    rw [hasDegree_changeSeries hb hm l hl, smul_zero]
  · have h := master_changeSeries (L := boundaryDerivative P) (c₁ := c)
      (c₂ := boundaryCoeff n ħ) hb hN hU
      (fun y z hz => boundaryDerivative_apply_mem hz) (fun g v => rfl) (hreg e).1
      ((quantumOperator_eq (hreg e).1).symm.trans (hQ e))
    rw [quantumOperator_smul hb, quantumOperator_eq (isRegular_changeSeries hb hN (hreg e)).1, h,
      inv_smul_smul₀ hc]

end BVBFV
