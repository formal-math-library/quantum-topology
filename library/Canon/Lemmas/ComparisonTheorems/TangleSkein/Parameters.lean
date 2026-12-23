/-
The universal parameters of the Homfly skein and a field that contains them.
-/
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The universal parameters of the Homfly skein

Three units `x`, `v`, `z` of a commutative ring are the values of the variables of the ring of
Laurent polynomials over the integers in three variables.  This ring is a domain, and in an
algebraically closed field over it `z = s - s⁻¹` for some `s`.

## Main definitions

* `ComparisonTheorems.TangleSkein.Parameters`: the ring of Laurent polynomials.

## Main results

* `ComparisonTheorems.TangleSkein.exists_parameters`: its universal property.
* `ComparisonTheorems.TangleSkein.exists_sub_inv_eq`: the equation `z = s - s⁻¹`.
-/

universe w

noncomputable section

namespace ComparisonTheorems.TangleSkein

/-- The Laurent polynomials over the integers in three variables. -/
abbrev Parameters : Type := AddMonoidAlgebra ℤ (ℤ × ℤ × ℤ)

/-- A monomial as a unit. -/
def laurentMonomial (a : ℤ × ℤ × ℤ) : Parametersˣ where
  val := .single a 1
  inv := .single (-a) 1
  val_inv := by simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
  inv_val := by simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]

/-- Three units of a commutative ring are the values of the three variables. -/
theorem exists_parameters {R : Type w} [CommRing R] (x v z : Rˣ) : ∃ φ : Parameters →+* R,
    Units.map φ.toMonoidHom (laurentMonomial (1, 0, 0)) = x ∧
      Units.map φ.toMonoidHom (laurentMonomial (0, 1, 0)) = v ∧
        Units.map φ.toMonoidHom (laurentMonomial (0, 0, 1)) = z := by
  let f : Multiplicative (ℤ × ℤ × ℤ) →* R :=
    { toFun := fun a => ((x ^ a.toAdd.1 * v ^ a.toAdd.2.1 * z ^ a.toAdd.2.2 : Rˣ) : R)
      map_one' := by simp
      map_mul' := fun a b => by
        rw [← Units.val_mul, toAdd_mul, Prod.fst_add, Prod.snd_add, Prod.fst_add, Prod.snd_add,
          zpow_add, zpow_add, zpow_add, mul_mul_mul_comm (x ^ _), mul_mul_mul_comm] }
  let φ : Parameters →ₐ[ℤ] R := AddMonoidAlgebra.lift ℤ R (ℤ × ℤ × ℤ) f
  have h (a : ℤ × ℤ × ℤ) : φ (.single a 1) = f (.ofAdd a) := by simp [φ]
  refine ⟨φ, Units.ext ?_, Units.ext ?_, Units.ext ?_⟩
  · exact (h _).trans (by simp [f])
  · exact (h _).trans (by simp [f])
  · exact (h _).trans (by simp [f])

/-- Over an algebraically closed field every `z` is `s - s⁻¹` for some `s`. -/
theorem exists_sub_inv_eq {K : Type w} [Field K] [IsAlgClosed K] (z : K) :
    ∃ s : Kˣ, z = (s : K) - (↑s⁻¹ : K) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root (.C 1 * .X ^ 2 + .C (-z) * .X + .C (-1))
    (by rw [Polynomial.degree_quadratic one_ne_zero]; decide)
  have h : s * (s - z) = 1 := by
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at hs
    linear_combination hs
  refine ⟨⟨s, s - z, h, (mul_comm _ _).trans h⟩, ?_⟩
  simp

end ComparisonTheorems.TangleSkein

end
