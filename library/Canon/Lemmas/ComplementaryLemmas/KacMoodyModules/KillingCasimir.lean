/-
The Casimir element of the Killing form.
-/
import Canon.Lemmas.ConformalBlock.Sugawara.DualBasis
import Canon.Lemmas.Lie.HighestWeightCharacter.Casimir

/-!
# The Casimir element of the Killing form

The Casimir element of a semisimple Lie algebra is central in the enveloping algebra, does not
depend on the dual bases in which one writes it, and is not a scalar.

## Main definitions

* `ComplementaryLemmas.KacMoodyModules.killingCasimir`: the Casimir element of the Killing form.

## Main results

* `ComplementaryLemmas.KacMoodyModules.killingCasimir_mem_center`: it is central.
* `ComplementaryLemmas.KacMoodyModules.killingCasimir_eq_sum`: its expression in other dual families.
* `ComplementaryLemmas.KacMoodyModules.killingCasimir_ne_algebraMap`: it is not a scalar.
-/

universe u v

open LieAlgebra

noncomputable section

namespace ComplementaryLemmas.KacMoodyModules

variable (k : Type u) [Field k] (g : Type v) [LieRing g] [LieAlgebra k g]
  [FiniteDimensional k g] [IsKilling k g]

/-- The Casimir element of the Killing form in the enveloping algebra of `g`. -/
def killingCasimir : UniversalEnvelopingAlgebra k g :=
  ∑ i, UniversalEnvelopingAlgebra.ι k (Module.finBasis k g i) * UniversalEnvelopingAlgebra.ι k
    ((killingForm k g).dualBasis (IsKilling.killingForm_nondegenerate k g) (Module.finBasis k g) i)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A basis and its dual basis expand every element. -/
theorem sum_killingForm_smul_dualBasis (y : g) :
    ∑ i, killingForm k g (Module.finBasis k g i) y • (killingForm k g).dualBasis
      (IsKilling.killingForm_nondegenerate k g) (Module.finBasis k g) i = y := by
  conv_rhs => rw [← ((killingForm k g).dualBasis (IsKilling.killingForm_nondegenerate k g)
    (Module.finBasis k g)).sum_repr y]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.BilinForm.dualBasis_repr_apply, LieModule.traceForm_comm]

variable {k g}

/-- The Casimir element in two dual families. -/
theorem killingCasimir_eq_sum {ι : Type*} [Fintype ι] {w w' : ι → g}
    (hw : ∀ y, ∑ j, killingForm k g y (w' j) • w j = y) :
    killingCasimir k g = ∑ j, UniversalEnvelopingAlgebra.ι k (w j) *
      UniversalEnvelopingAlgebra.ι k (w' j) := by
  have h1 (i) : UniversalEnvelopingAlgebra.ι k (Module.finBasis k g i) = ∑ j,
      killingForm k g (Module.finBasis k g i) (w' j) • UniversalEnvelopingAlgebra.ι k (w j) := by
    conv_lhs => rw [← hw (Module.finBasis k g i), map_sum]
    simp only [map_smul]
  have h2 (j) : UniversalEnvelopingAlgebra.ι k (w' j) =
      ∑ i, killingForm k g (Module.finBasis k g i) (w' j) • UniversalEnvelopingAlgebra.ι k
        ((killingForm k g).dualBasis (IsKilling.killingForm_nondegenerate k g)
          (Module.finBasis k g) i) := by
    conv_lhs => rw [← sum_killingForm_smul_dualBasis k g (w' j), map_sum]
    simp only [map_smul]
  simp only [killingCasimir, h1, h2, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  exact Finset.sum_comm

variable (k g) in
/-- The Casimir element is central. -/
theorem killingCasimir_mem_center :
    killingCasimir k g ∈ Subalgebra.center k (UniversalEnvelopingAlgebra k g) := by
  have hv' := sum_killingForm_smul_dualBasis k g
  refine Subalgebra.mem_center_iff.2 fun a ↦ (IsKilling.commute_casimir (fun y ↦ ?_) hv' a).eq.symm
  refine sub_eq_zero.1 ((IsKilling.killingForm_nondegenerate k g).2 _ fun z ↦ ?_)
  rw [map_sub, sub_eq_zero, map_sum]
  conv_rhs => rw [← hv' z, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm,
    LieModule.traceForm_comm k g g z, LieModule.traceForm_comm k g g y]

/-- The Casimir element of a semisimple Lie algebra that is not zero is not a scalar: it acts by `0`
on the trivial representation and by `1` on the adjoint one. -/
theorem killingCasimir_ne_algebraMap [CharZero k] [Nontrivial g] (c : k) :
    killingCasimir k g ≠ algebraMap k (UniversalEnvelopingAlgebra k g) c := by
  intro h
  have h0 := congrArg (UniversalEnvelopingAlgebra.lift k (0 : g →ₗ⁅k⁆ k)) h
  simp only [killingCasimir, map_sum, map_mul, UniversalEnvelopingAlgebra.lift_ι_apply,
    LieHom.zero_apply, mul_zero, Finset.sum_const_zero, AlgHom.commutes,
    Algebra.algebraMap_self_apply] at h0
  obtain ⟨y, hy⟩ := exists_ne (0 : g)
  have h1 := LinearMap.congr_fun
    (congrArg (UniversalEnvelopingAlgebra.lift k (LieAlgebra.ad k g)) h) y
  rw [← h0, map_zero, map_zero, LinearMap.zero_apply, killingCasimir, map_sum,
    LinearMap.sum_apply] at h1
  have h2 := LinearMap.BilinForm.sum_lie_lie_dualBasis_eq
    (IsKilling.killingForm_nondegenerate k g) (LieModule.traceForm_lieInvariant k g g)
    (Module.finBasis k g) (h := 2⁻¹) (by rw [mul_inv_cancel₀ two_ne_zero, one_smul]) y
  rw [mul_inv_cancel₀ two_ne_zero, one_smul] at h2
  refine hy (h2.symm.trans (Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h1))
  rw [map_mul, UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

end ComplementaryLemmas.KacMoodyModules
