/-
The algebra structure given by an associative bilinear multiplication with a unit.
-/
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Algebras from bilinear multiplications

A bilinear map `μ : Q →ₗ[R] Q →ₗ[R] Q` on a module over a commutative ring that is associative
and has a two-sided unit is the multiplication of an `R`-algebra structure on `Q`.  The module `Q`
keeps its own instances, so the algebra is given as a ring `A` with an algebra structure and a
linear equivalence of `Q` onto `A` which carries `μ` to the product of `A`.

## Main results

* `LinearMap.exists_algebra_of_assoc_of_unit`: the algebra of an associative bilinear
  multiplication with a two-sided unit.
-/

universe v

/-- A bilinear multiplication on a module that is associative and has a two-sided unit is the
multiplication of an algebra: there are an algebra `A` and a linear equivalence of the module
onto `A` which carries the bilinear map to the product of `A`. -/
theorem LinearMap.exists_algebra_of_assoc_of_unit {R : Type*} {Q : Type v} [CommRing R]
    [AddCommGroup Q] [Module R Q] (μ : Q →ₗ[R] Q →ₗ[R] Q)
    (hassoc : ∀ u v w, μ (μ u v) w = μ u (μ v w)) (hunit : ∃ e, ∀ v, μ e v = v ∧ μ v e = v) :
    ∃ (A : Type v) (_ : Ring A) (_ : Algebra R A) (e : Q ≃ₗ[R] A),
      ∀ u v, e (μ u v) = e u * e v := by
  obtain ⟨e, he⟩ := hunit
  let ring : Ring Q :=
    { (inferInstance : AddCommGroup Q) with
      mul := fun u v => μ u v
      one := e
      mul_assoc := hassoc
      one_mul := fun v => (he v).1
      mul_one := fun v => (he v).2
      left_distrib := fun u v w => map_add (μ u) v w
      right_distrib := fun u v w => LinearMap.map_add₂ μ u v w
      zero_mul := fun v => LinearMap.map_zero₂ μ v
      mul_zero := fun u => map_zero (μ u) }
  let algebra : @Algebra R Q _ ring.toSemiring :=
    @Algebra.ofModule R Q _ ring.toSemiring _ (fun r u v => LinearMap.map_smul₂ μ r u v)
      (fun r u v => map_smul (μ u) r v)
  exact ⟨Q, ring, algebra,
    { toFun := fun u => u, invFun := fun u => u, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl, left_inv := fun _ => rfl, right_inv := fun _ => rfl },
    fun _ _ => rfl⟩
