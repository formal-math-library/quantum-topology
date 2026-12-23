/-
Additivity of the rank of finitely generated modules that need not be free.
-/
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Prod

/-!
# The rank of products and direct sums of finitely generated modules

Over a ring with the rank–nullity property, such as a division ring or a commutative domain, the
rank `Module.finrank` of finitely generated modules is additive for products and for direct
sums, whether the modules are free or not: a finitely generated abelian group may have torsion.

## Main results

* `Module.finrank_prod_of_finite`: the rank of a product of two modules.
* `Module.finrank_pi_of_finite`: the rank of a product over a finite type.
* `Module.finrank_directSum_of_subsingleton`: the rank of a direct sum all of whose summands
  outside a finite set of indices are zero.
-/

open scoped DirectSum

namespace Module

universe u v

variable {R : Type u} [Ring R] [HasRankNullity.{v} R] [StrongRankCondition R]

/-- The rank of a product of two finitely generated modules is the sum of their ranks, over a
ring with the rank–nullity property; the modules need not be free. -/
theorem finrank_prod_of_finite (M N : Type v) [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [Module.Finite R M] [Module.Finite R N] :
    finrank R (M × N) = finrank R M + finrank R N := by
  have h := Submodule.finrank_quotient_add_finrank (LinearMap.ker (LinearMap.fst R M N))
  have h1 : finrank R ((M × N) ⧸ LinearMap.ker (LinearMap.fst R M N)) = finrank R M :=
    ((LinearMap.fst R M N).quotKerEquivOfSurjective LinearMap.fst_surjective).finrank_eq
  have h2 : finrank R (LinearMap.ker (LinearMap.fst R M N)) = finrank R N := by
    rw [LinearMap.ker_fst]
    exact (LinearEquiv.ofInjective (LinearMap.inr R M N) LinearMap.inr_injective).symm.finrank_eq
  omega

/-- The rank of a product of finitely generated modules over a finite type of indices is the sum
of their ranks, over a ring with the rank–nullity property; the modules need not be free. -/
theorem finrank_pi_of_finite (ι : Type v) [Fintype ι] (M : ι → Type v)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, Module.Finite R (M i)] :
    finrank R (∀ i, M i) = ∑ i, finrank R (M i) := by
  revert M
  refine Fintype.induction_empty_option
    (P := fun ι _ => ∀ (M : ι → Type v) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
      [∀ i, Module.Finite R (M i)], finrank R (∀ i, M i) = ∑ i, finrank R (M i)) ?_ ?_ ?_ ι
  · intro α β _ e h M _ _ _
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    rw [← (LinearEquiv.piCongrLeft R M e).finrank_eq, h fun a => M (e a)]
    exact Fintype.sum_equiv e _ _ fun a => rfl
  · intro M _ _ _
    have : Nontrivial R := nontrivial_of_hasRankNullity R
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact Module.finrank_zero_of_subsingleton
  · intro α _ ih M _ _ _
    rw [(LinearEquiv.piOptionEquivProd R).finrank_eq, finrank_prod_of_finite, ih,
      Fintype.sum_option]

/-- The rank of a direct sum of finitely generated modules, all of which are zero outside a
finite set `F` of indices, is the sum of the ranks of the summands of index in `F`, over a ring
with the rank–nullity property; the modules need not be free. -/
theorem finrank_directSum_of_subsingleton {ι : Type v} (M : ι → Type v)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, Module.Finite R (M i)]
    (F : Finset ι) (hF : ∀ i, i ∉ F → Subsingleton (M i)) :
    finrank R (⨁ i, M i) = ∑ i ∈ F, finrank R (M i) := by
  classical
  let φ : (⨁ i, M i) →ₗ[R] ∀ i : F, M i.1 :=
    LinearMap.pi fun i : F => DirectSum.component R ι M i.1
  have hφ : Function.Bijective φ := by
    constructor
    · intro x y hxy
      refine DFinsupp.ext fun j => ?_
      by_cases hj : j ∈ F
      · exact congrFun hxy ⟨j, hj⟩
      · exact (hF j hj).elim _ _
    · intro y
      refine ⟨DFinsupp.mk F fun i => y ⟨i.1, Finset.mem_coe.1 i.2⟩, ?_⟩
      funext i
      exact DFinsupp.mk_of_mem i.2
  rw [(LinearEquiv.ofBijective φ hφ).finrank_eq, finrank_pi_of_finite F fun i : F => M i.1]
  exact Finset.sum_coe_sort F fun i => finrank R (M i)

end Module
