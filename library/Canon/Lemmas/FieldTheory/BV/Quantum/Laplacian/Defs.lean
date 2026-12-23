/-
The differential of observables at one scale.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Contraction.Flow
import Canon.Lemmas.FieldTheory.BV.Quantum.Laplacian.Derivation
import Canon.Lemmas.FieldTheory.BV.Quantum.SecondOrder.Cutoff

/-!
# The differential at one scale

For a kernel `K` of degree one and an interaction `A` the differential of a series `O` is
`Q O + {A, O}_K + ħ Δ_K O`.  On a series of degree `p` with compact supports it is
`Q O + (-1)^p (ħ ∂_K O + {A, O}'_K)`, where the second summand is the operator that drives the
linearised flow, taken at `K`.

## Main definitions and results

* `BVTheory.scaleDifferential`: the differential.
* `BVTheory.scaleDifferential_apply`: on test kernels it is the expression in the definition of
  the differential of quantum observables.
* `BVTheory.scaleDifferential_eq`, `BVTheory.scaleDifferential_mem`: on series with compact
  supports.
-/

open scoped Manifold ContDiff
open Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {p : ℤ} {K : Kernel E 2} {Q : FieldOp E} {A O : Series E}

/-- The differential `Q O + {A, O}_K + ħ Δ_K O` at one scale, zero on arrays that are not
smooth. -/
def scaleDifferential (Q : FieldOp E) (K : Kernel E 2) (A O : Series E) : Series E :=
  fun i m => onSmooth fun w => opDerivation Q (O i m) w + regularisedBracket K A O i m w +
    hbarShift (fun _ => bvLaplacian K) O i m w

/-- The value of the differential on a smooth array. -/
theorem scaleDifferential_apply (Q : FieldOp E) (K : Kernel E 2) (A O : Series E) (i m : ℕ)
    {w : Kernel E m} (hw : IsSmoothKernel w) :
    scaleDifferential Q K A O i m w = opDerivation Q (O i m) w +
      regularisedBracket K A O i m w + hbarShift (fun _ => bvLaplacian K) O i m w :=
  onSmooth_apply _ hw

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- **The differential on series with compact supports**: the derivation, and the operator of
the linearised flow at the kernel with the sign of the degree. -/
theorem scaleDifferential_eq (hK : IsSmoothKernel K)
    (hKp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport K ∩ {x | x j ∈ C}))
    (hKe : ∀ x α, E.wordDegree α ≠ 1 → K x α = 0) (hA : IsInteraction A)
    (hO : ∀ j l, O j l ∈ observableTerms E l Set.univ p) (i m : ℕ) :
    scaleDifferential Q K A O i m =
      opDerivationSmooth Q (O i m) + (-1 : ℝ) ^ p • flowOperator K A O i m := by
  funext w
  by_cases hw : IsSmoothKernel w
  swap
  · simp [scaleDifferential, flowOperator, onSmooth_of_not _ hw, opDerivationSmooth, hw]
  rw [scaleDifferential_apply _ _ _ _ _ _ hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    opDerivationSmooth_apply _ _ hw, flowOperator, onSmooth_apply _ hw, Pi.add_apply, mul_add,
    add_assoc, add_right_inj, add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · rcases i with _ | j
    · simp [hbarShift]
    obtain ⟨hF, hU, -, hd⟩ := hO j (2 + m)
    have hFc := hU.isCompact_distSupport
    obtain ⟨h, hsub⟩ := contract_spec (m := m) hF hFc hK
    have hcc : IsCompact (distSupport (onSmooth (contract (m := m) K (O j (2 + m))))) :=
      ((hFc.inter_right ((isClosed_tsupport K).preimage
        (continuous_pi fun a => continuous_apply (Fin.castAdd m a)))).image
        (continuous_pi fun a => continuous_apply (Fin.natAdd 2 a))).of_isClosed_subset
        (isClosed_distSupport _) hsub
    have e := (hd.contract hF hFc hK hKe).apply_parity h hcc hw
    rw [onSmooth_apply _ hw.parity, onSmooth_apply _ hw, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
      zpow_one] at e
    simp only [hbarShift, bvLaplacian, e]
    ring
  · simp only [regularisedBracket, seriesCross_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
    obtain ⟨⟨a, b⟩, hr⟩ := r
    obtain rfl : a + b = m := Finset.mem_antidiagonal.mp hr
    simp only [castKernel_rfl]
    obtain ⟨hG, hGU, hGs, hGd⟩ := hO q.2 (1 + b)
    have hGc := hGU.isCompact_distSupport
    obtain ⟨χ, hχ, hχc, hχs, hχF⟩ := exists_cutoff_crossContract hK hKp
      (hA.isDistribution q.1 (1 + a)) (hA.hasProperSupport q.1 _) (isCompact_iUnion_image hGc)
    obtain ⟨hF', hsub⟩ := (hA.isDistribution q.1 (1 + a)).cutoff_spec hχ hχc
    have hF'm : mulFunctional χ (A q.1 (1 + a)) ∈ observableTerms E (1 + a) Set.univ 0 :=
      ⟨hF', ⟨_, subset_univ _, isCompact_iUnion_image hχc,
        fun x hx => subset_pi_iUnion_image _ (hsub hx).2⟩,
        (hA.isSymmetric q.1 _).mulFunctional hχ hχs, (hA.isOfDegree q.1 _).mulFunctional hχ⟩
    have hmem := crossContract_mem_observableTerms hK hKe hF'm (hO q.2 (1 + b))
    have e := hmem.2.2.2.apply_parity hmem.1 hmem.2.1.isCompact_distSupport hw
    rw [onSmooth_apply _ hw.parity, onSmooth_apply _ hw, zero_add,
      hχF b (O q.2 (1 + b)) hG (subset_pi_iUnion_image _) _ hw.parity,
      hχF b (O q.2 (1 + b)) hG (subset_pi_iUnion_image _) _ hw,
      zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one] at e
    rw [e]
    ring

/-- **The differential keeps series with compact supports** and raises the degree by one. -/
theorem scaleDifferential_mem (hQ : IsFieldOperator 1 Q) (hK : IsSmoothKernel K)
    (hKp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport K ∩ {x | x j ∈ C}))
    (hKe : ∀ x α, E.wordDegree α ≠ 1 → K x α = 0) (hA : IsInteraction A)
    (hO : ∀ j l, O j l ∈ observableTerms E l Set.univ p) (i m : ℕ) :
    scaleDifferential Q K A O i m ∈ observableTerms E m Set.univ (p + 1) := by
  rw [scaleDifferential_eq hK hKp hKe hA hO]
  refine Submodule.add_mem _ (opDerivationSmooth_mem_observableTerms hQ (hO i m))
    (Submodule.smul_mem _ _ ?_)
  let D := fun q : ℕ × ℕ => ⋃ b, (fun x : Fin q.2 → M => x b) '' distSupport (O q.1 q.2)
  obtain ⟨A', hA', hA'm, hA'c⟩ := exists_compact_interaction hK hKp hA
    (D := ⋃ j ∈ Finset.range (i + 1), ⋃ l ∈ Finset.range (m + 3), D (j, l))
    ((Finset.range (i + 1)).isCompact_biUnion fun j _ => (Finset.range (m + 3)).isCompact_biUnion
      fun l _ => isCompact_iUnion_image (hO j l).2.1.isCompact_distSupport)
  -- the coefficients that the operator does not see are dropped
  set O' : Series E := fun j l => if j ≤ i ∧ l ≤ m + 2 then O j l else 0 with hO'
  have hO'm : ∀ j l, O' j l ∈ observableTerms E l Set.univ p := fun j l => by
    simp only [hO']
    split_ifs
    exacts [hO j l, Submodule.zero_mem _]
  have hsupp : ∀ j l, IsDistribution (O' j l) ∧ distSupport (O' j l) ⊆ Set.univ.pi fun _ =>
      ⋃ j ∈ Finset.range (i + 1), ⋃ l ∈ Finset.range (m + 3), D (j, l) := fun j l => by
    refine ⟨(hO'm j l).1, ?_⟩
    simp only [hO']
    split_ifs with h
    · exact (subset_pi_iUnion_image _).trans (Set.pi_mono fun _ _ =>
        (subset_biUnion_of_mem (u := fun l => D (j, l))
          (Finset.mem_range.2 (show l < m + 3 by omega))).trans
        (subset_biUnion_of_mem (u := fun j => ⋃ l ∈ Finset.range (m + 3), D (j, l))
          (Finset.mem_range.2 (show j < i + 1 by omega))))
    · rw [distSupport_zero]; exact empty_subset _
  have e : flowOperator K A O i m = flowOperator K A' O' i m := by
    refine onSmooth_congr fun w hw => ?_
    rw [Pi.add_apply, Pi.add_apply, hA'c O' hsupp i m w hw]
    refine congrArg₂ (· + ·) ?_ ?_
    · rcases i with _ | j
      · rfl
      · simp [hbarShift, hO', Nat.add_comm 2 m]
    · simp only [seriesCross_apply]
      refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun r _ => ?_
      have h₁ := Finset.mem_antidiagonal.mp hq
      have h₂ := Finset.mem_antidiagonal.mp r.2
      simp only [hO', if_pos (show q.2 ≤ i ∧ 1 + r.1.2 ≤ m + 2 by omega)]
  rw [e, flowOperator_eq_jets]
  have hshift : shiftSeq (observableContract K) O' i m ∈ observableTerms E m Set.univ (p + 1) := by
    rcases i with _ | j
    · exact Submodule.zero_mem _
    · exact ((isClassicalObservable_of_coeff (hO'm j)).observableContract hK hKe).coeff m
  refine Submodule.add_mem _ hshift ?_
  rw [Finset.sum_apply]
  refine Submodule.sum_mem _ fun q _ => ?_
  have h := ((isClassicalObservable_of_coeff fun l => (hA'm q.1 l).1).observableCross hK hKe
    (isClassicalObservable_of_coeff (hO'm q.2))).coeff m
  simpa using h

end BVTheory
