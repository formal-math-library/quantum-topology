/-
The algebra of ħ-differential operators on an affine group is unique.
-/
import Canon.Lemmas.ComplementaryLemmas.HbarOperators.Generators
import Mathlib.RingTheory.Derivation.Basic

/-!
# Uniqueness of combinations of functions and the graded enveloping algebra

Let a Lie algebra `L` act on a commutative algebra `H` by derivations.  Let the algebra `D` contain
`H` and the graded enveloping algebra `Uℏ` of `L` such that `ℏ` is central, the commutator of `x̃`
and a function is `ℏ` times the derivative of the function, and `H ⊗ Uℏ → D` is bijective.  Then `D`
is unique up to a unique isomorphism.

## Main results

* `ComplementaryLemmas.HbarOperators.combinationEquiv`: the isomorphism between two such algebras.
-/

noncomputable section

open Polynomial TensorProduct UniversalEnvelopingAlgebra UniversalEnvelopingAlgebra.reesAlgebra

namespace ComplementaryLemmas.HbarOperators

variable {k H L : Type*} [CommRing k] [CommRing H] [Algebra k H] [LieRing L] [LieAlgebra k L]

section Product

variable {D : Type*} [Ring D] [Algebra k D] (F : H →ₐ[k] D) (R : reesAlgebra k L →ₐ[k] D)

/-- The product of a function and an element of the graded enveloping algebra. -/
def productMap : H ⊗[k] reesAlgebra k L →ₗ[k] D :=
  TensorProduct.lift ((LinearMap.mul k D).compl₁₂ F.toLinearMap R.toLinearMap)

/-- The product of a pure tensor. -/
theorem productMap_tmul (f : H) (u : reesAlgebra k L) : productMap F R (f ⊗ₜ u) = F f * R u :=
  rfl

/-- A subalgebra that contains the functions and the generators of the graded enveloping algebra is
everything. -/
theorem mem_of_generators (hb : Function.Surjective (productMap F R)) (S : Subalgebra k D)
    (hF : ∀ f, F f ∈ S) (hR : R (hbar k L) ∈ S) (hg : ∀ x, R (gen k x) ∈ S) (d : D) : d ∈ S := by
  obtain ⟨t, rfl⟩ := hb d
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem S
  | add s t hs ht => rw [map_add]; exact add_mem hs ht
  | tmul f u => exact mul_mem (hF f) (map_rees_mem R S hR hg u)

end Product

section Equiv

variable {D D' : Type*} [Ring D] [Algebra k D] [Ring D'] [Algebra k D']
  {F : H →ₐ[k] D} {R : reesAlgebra k L →ₐ[k] D} {F' : H →ₐ[k] D'} {R' : reesAlgebra k L →ₐ[k] D'}
  {δ : L → H → H}
  (hc : ∀ d, Commute (R (hbar k L)) d) (hc' : ∀ d, Commute (R' (hbar k L)) d)
  (h : ∀ x f, R (gen k x) * F f - F f * R (gen k x) = R (hbar k L) * F (δ x f))
  (h' : ∀ x f, R' (gen k x) * F' f - F' f * R' (gen k x) = R' (hbar k L) * F' (δ x f))
  (hb : Function.Bijective (productMap F R)) (hb' : Function.Bijective (productMap F' R'))

/-- The linear isomorphism between two algebras of combinations. -/
def combinationLinearEquiv : D ≃ₗ[k] D' :=
  (LinearEquiv.ofBijective _ hb).symm.trans (LinearEquiv.ofBijective _ hb')

/-- The isomorphism keeps products of functions and elements of the graded enveloping algebra. -/
theorem combinationLinearEquiv_productMap (t : H ⊗[k] reesAlgebra k L) :
    combinationLinearEquiv hb hb' (productMap F R t) = productMap F' R' t :=
  congrArg _ ((LinearEquiv.ofBijective _ hb).symm_apply_apply t)

/-- The isomorphism keeps functions. -/
theorem combinationLinearEquiv_functions (f : H) :
    combinationLinearEquiv hb hb' (F f) = F' f := by
  have e := combinationLinearEquiv_productMap hb hb' (f ⊗ₜ 1)
  rwa [productMap_tmul, productMap_tmul, map_one, map_one, mul_one, mul_one] at e

/-- The isomorphism keeps the graded enveloping algebra. -/
theorem combinationLinearEquiv_residual (u : reesAlgebra k L) :
    combinationLinearEquiv hb hb' (R u) = R' u := by
  have e := combinationLinearEquiv_productMap hb hb' (1 ⊗ₜ u)
  rwa [productMap_tmul, productMap_tmul, map_one, map_one, one_mul, one_mul] at e

include hc hc' h h' in
/-- The isomorphism is multiplicative. -/
theorem combinationLinearEquiv_mul (a d : D) : combinationLinearEquiv hb hb' (a * d) =
    combinationLinearEquiv hb hb' a * combinationLinearEquiv hb hb' d := by
  let S : Subalgebra k D :=
    { carrier := {a | ∀ d, combinationLinearEquiv hb hb' (a * d) =
        combinationLinearEquiv hb hb' a * combinationLinearEquiv hb hb' d}
      mul_mem' := fun {a b} ha hb d => by rw [mul_assoc, ha, hb, ha, mul_assoc]
      add_mem' := fun {a b} ha hb d => by rw [add_mul, map_add, ha, hb, map_add, add_mul]
      algebraMap_mem' := fun c d => by
        rw [← Algebra.smul_def, map_smul, Algebra.algebraMap_eq_smul_one, map_smul, ← map_one F,
          combinationLinearEquiv_functions, map_one, smul_mul_assoc, one_mul] }
  have key : ∀ a : D, (∀ g v, combinationLinearEquiv hb hb' (a * (F g * R v)) =
      combinationLinearEquiv hb hb' a * (F' g * R' v)) → a ∈ S := fun a ha d => by
    obtain ⟨t, rfl⟩ := hb.2 d
    rw [combinationLinearEquiv_productMap]
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => rw [map_add, mul_add, map_add, hs, ht, map_add, mul_add]
    | tmul g v => exact ha g v
  refine mem_of_generators F R hb.2 S (fun f => key _ fun g v => ?_) (key _ fun g v => ?_)
    (fun x => key _ fun g v => ?_) a d
  · rw [← mul_assoc, ← map_mul, combinationLinearEquiv_functions, ← mul_assoc, ← map_mul]
    exact combinationLinearEquiv_productMap hb hb' ((f * g) ⊗ₜ v)
  · rw [← mul_assoc, hc (F g), mul_assoc, ← map_mul, combinationLinearEquiv_residual, ← mul_assoc,
      hc' (F' g), mul_assoc, ← map_mul]
    exact combinationLinearEquiv_productMap hb hb' (g ⊗ₜ (hbar k L * v))
  · have e : ∀ x g, R (gen k x) * F g = F g * R (gen k x) + F (δ x g) * R (hbar k L) :=
      fun x g => by rw [← hc (F (δ x g)), ← h, add_sub_cancel]
    have e' : ∀ x g, R' (gen k x) * F' g = F' g * R' (gen k x) + F' (δ x g) * R' (hbar k L) :=
      fun x g => by rw [← hc' (F' (δ x g)), ← h', add_sub_cancel]
    rw [← mul_assoc, e, add_mul, mul_assoc, mul_assoc, ← map_mul, ← map_mul,
      combinationLinearEquiv_residual, ← mul_assoc, e', add_mul, mul_assoc, mul_assoc, ← map_mul,
      ← map_mul, map_add]
    exact congrArg₂ (· + ·) (combinationLinearEquiv_productMap hb hb' (g ⊗ₜ (gen k x * v)))
      (combinationLinearEquiv_productMap hb hb' (δ x g ⊗ₜ (hbar k L * v)))

/-- **Uniqueness**: the isomorphism between two algebras of combinations. -/
def combinationEquiv : D ≃ₐ[k] D' :=
  AlgEquiv.ofLinearEquiv (combinationLinearEquiv hb hb')
    (by rw [← map_one F, combinationLinearEquiv_functions, map_one])
    (combinationLinearEquiv_mul hc hc' h h' hb hb')

end Equiv

end ComplementaryLemmas.HbarOperators
