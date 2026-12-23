/-
Tests for the free non-associative algebra on a set.
-/
import Canon.Algebra.FreeNonAssocAlgebra
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.NormNum

/-!
# Tests for `FreeNonAssocAlgebra`

* The free magma is a basis, on which the multiplication is the multiplication of the magma;
  the multiplication is bilinear, and it is the only bilinear map with these values on the basis.
* The universal property: every map of `X` into an algebra extends to exactly one homomorphism.
* Over the integers, on one generator `x`: `(x * x) * x ≠ x * (x * x)`, and there is no identity
  element; on two generators `x`, `y`: `x * y ≠ y * x`.
* A value: the homomorphism to the integers with `x ↦ 2` sends `x * (x * x)` to `8`.
* On the empty set the free algebra is zero; the generators are distinct elements otherwise.
-/

namespace FreeNonAssocAlgebra

open FreeNonUnitalNonAssocAlgebra

/-! ### The basis and the multiplication -/

section Basis

variable (A X : Type*) [Semiring A]

/-- The elements of the free magma `M_X` form a basis of the free algebra `Al_X`. -/
noncomputable def magmaBasis : Module.Basis (FreeMagma X) A (FreeNonAssocAlgebra A X) :=
  MonoidAlgebra.basis (FreeMagma X) A

/-- The generator `x`, as an element of the free algebra, is the basis element of the element
`x` of the free magma. -/
theorem magmaBasis_of (x : X) : magmaBasis A X (FreeMagma.of x) = of A x :=
  rfl

/-- On basis elements the multiplication of the free algebra is that of the free magma. -/
theorem magmaBasis_mul (m n : FreeMagma X) :
    magmaBasis A X m * magmaBasis A X n = magmaBasis A X (m * n) := by
  simp [magmaBasis]

/-- Every element of the free algebra is a finite formal sum `Σ a_m m` over elements `m` of the
free magma. -/
theorem sum_repr_smul_magmaBasis (a : FreeNonAssocAlgebra A X) :
    (((magmaBasis A X).repr a).sum fun m c => c • magmaBasis A X m) = a :=
  (magmaBasis A X).linearCombination_repr a

end Basis

section Bilinear

variable (A X : Type*) [CommSemiring A]

/-- The multiplication of the free algebra is bilinear: scalars move out of both factors. -/
theorem smul_mul_smul_eq (c d : A) (a b : FreeNonAssocAlgebra A X) :
    (c • a) * (d • b) = (c * d) • (a * b) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]

/-- The multiplication of the free algebra is the only bilinear map that agrees with the
multiplication of the free magma on basis elements. -/
theorem eq_mul_of_apply_magmaBasis
    (μ : FreeNonAssocAlgebra A X →ₗ[A] FreeNonAssocAlgebra A X →ₗ[A] FreeNonAssocAlgebra A X)
    (h : ∀ m n : FreeMagma X, μ (magmaBasis A X m) (magmaBasis A X n) = magmaBasis A X (m * n))
    (a b : FreeNonAssocAlgebra A X) : μ a b = a * b := by
  have hμ : μ = LinearMap.mul A (FreeNonAssocAlgebra A X) :=
    (magmaBasis A X).ext fun m => (magmaBasis A X).ext fun n => by
      rw [h, LinearMap.mul_apply', magmaBasis_mul]
  rw [hμ, LinearMap.mul_apply']

end Bilinear

/-! ### The universal property -/

/-- The freeness property: for an algebra `B` over `A` and a map `f : X → B`, exactly one
homomorphism of `A`-algebras from the free algebra to `B` extends `f`. -/
theorem existsUnique_hom_extending (A X B : Type*) [Semiring A] [NonUnitalNonAssocSemiring B]
    [Module A B] [IsScalarTower A B B] [SMulCommClass A B B] (f : X → B) :
    ∃! F : FreeNonAssocAlgebra A X →ₙₐ[A] B, ∀ x, F (of A x) = f x := by
  refine ⟨lift A f, lift_of_apply A f, fun F hF => ?_⟩
  exact hom_ext A fun x => by rw [hF, lift_of_apply]

/-- A value: the homomorphism to the integers that sends the generator `x` to `2` sends
`x * (x * x)` to `8`. -/
theorem lift_two_apply :
    lift ℤ (fun _ : Unit => (2 : ℤ)) (of ℤ () * (of ℤ () * of ℤ ()) : FreeNonAssocAlgebra ℤ Unit) =
      8 := by
  rw [map_mul, map_mul, lift_of_apply]
  norm_num

/-! ### No associativity, no commutativity, no identity element -/

/-- The free algebra is not associative: on one generator `x` over the integers,
`(x * x) * x ≠ x * (x * x)`. -/
theorem exists_mul_assoc_ne :
    ∃ a b c : FreeNonAssocAlgebra ℤ Unit, a * b * c ≠ a * (b * c) := by
  refine ⟨of ℤ (), of ℤ (), of ℤ (), fun h => ?_⟩
  rw [← magmaBasis_of, magmaBasis_mul, magmaBasis_mul, magmaBasis_mul] at h
  exact absurd ((magmaBasis ℤ Unit).injective h) (by decide)

/-- The free algebra is not commutative: on two generators `x` and `y` over the integers,
`x * y ≠ y * x`. -/
theorem exists_mul_comm_ne :
    ∃ a b : FreeNonAssocAlgebra ℤ Bool, a * b ≠ b * a := by
  refine ⟨of ℤ true, of ℤ false, fun h => ?_⟩
  rw [← magmaBasis_of, ← magmaBasis_of, magmaBasis_mul, magmaBasis_mul] at h
  exact absurd ((magmaBasis ℤ Bool).injective h) (by decide)

/-- The free algebra on one generator over the integers has no identity element. -/
theorem not_exists_one :
    ¬ ∃ e : FreeNonAssocAlgebra ℤ Unit, ∀ a : FreeNonAssocAlgebra ℤ Unit, e * a = a ∧ a * e = a := by
  rintro ⟨e, he⟩
  have h := congrArg (fun a : FreeNonAssocAlgebra ℤ Unit => a.coeff (FreeMagma.of ()))
    (he (of ℤ ())).2
  have h0 : (of ℤ () * e : FreeNonAssocAlgebra ℤ Unit).coeff (FreeMagma.of ()) = 0 :=
    MonoidAlgebra.coeff_single_mul_of_forall_mul_ne 1 e fun d hd => by
      change FreeMagma.mul (FreeMagma.of ()) d = FreeMagma.of () at hd
      injection hd
  have h1 : (of ℤ () : FreeNonAssocAlgebra ℤ Unit).coeff (FreeMagma.of ()) = 1 := by
    simp [of]
  simp only [h0, h1] at h
  exact absurd h (by norm_num)

/-! ### The generators -/

/-- The free algebra on the empty set is zero. -/
theorem subsingleton_of_isEmpty (A X : Type*) [Semiring A] [IsEmpty X] :
    Subsingleton (FreeNonAssocAlgebra A X) := by
  have : IsEmpty (FreeMagma X) :=
    ⟨fun m => FreeMagma.recOnMul m (fun x => isEmptyElim x) fun _ _ h _ => h⟩
  exact (magmaBasis A X).repr.toEquiv.subsingleton

/-- Over a nonzero ring the set `X` lies inside the free algebra: distinct generators are
distinct elements. -/
theorem of_injective (A X : Type*) [Semiring A] [Nontrivial A] :
    Function.Injective (of A : X → FreeNonAssocAlgebra A X) := by
  intro x y h
  rw [← magmaBasis_of, ← magmaBasis_of] at h
  have h' := (magmaBasis A X).injective h
  injection h'

end FreeNonAssocAlgebra
