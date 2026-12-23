import Canon.Cluster.Feed
import Canon.RingTheory.Poisson.DeformationQuantization
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Tactic.LinearCombination

/-!
# The feed torus of the symplectic double

The feed torus `D_i` of a feed `i = (I, ε, d)` is the split algebraic torus with character
lattice `ℤ^I × ℤ^I`: over a commutative ring `R` its coordinate ring is the group algebra of
this lattice, with the monomial `∏ B_k ^ a k * ∏ X_k ^ x k` for the element `(a, x)` of the
lattice. Its Poisson structure is given on monomials by a rational skew-symmetric form on the
lattice.

## Main definitions

* `Cluster.Feed.form i`: the skew-symmetric form of the feed torus on `ℤ^I × ℤ^I`.
* `Cluster.Feed.torusPoisson i R`: the Poisson structure of the feed torus over `R`.
* `Cluster.FeedTorus.coordB R k`, `Cluster.FeedTorus.coordX R k`: the canonical coordinates.
-/

noncomputable section

namespace Cluster.Feed

variable {I : Type*} [Fintype I]

/-- The rational form of the feed torus on its character lattice `ℤ^I × ℤ^I`: on the exponents
`u = (a, x)` and `v = (b, y)` of the monomials `∏ B_k ^ a k * ∏ X_k ^ x k` and
`∏ B_k ^ b k * ∏ X_k ^ y k` its value is
`∑ k, (x k * b k - a k * y k) / d k + ∑ k l, ε k l / d l * (x k * y l)`. -/
def form (i : Feed I) (u v : (I → ℤ) × (I → ℤ)) : ℚ :=
  ∑ k, ((u.2 k : ℚ) * v.1 k - u.1 k * v.2 k) / i.d k +
    ∑ k, ∑ l, (i.ε k l : ℚ) / i.d l * (u.2 k * v.2 l)

/-- The form of the feed torus is additive in its first argument. -/
theorem form_add_left (i : Feed I) (u u' v : (I → ℤ) × (I → ℤ)) :
    i.form (u + u') v = i.form u v + i.form u' v := by
  simp only [form, Prod.fst_add, Prod.snd_add, Pi.add_apply, Int.cast_add, add_mul, mul_add,
    sub_div, add_div, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- The form of the feed torus is additive in its second argument. -/
theorem form_add_right (i : Feed I) (u v v' : (I → ℤ) × (I → ℤ)) :
    i.form u (v + v') = i.form u v + i.form u v' := by
  simp only [form, Prod.fst_add, Prod.snd_add, Pi.add_apply, Int.cast_add, mul_add, sub_div,
    add_div, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- The form of the feed torus is skew-symmetric. -/
theorem form_swap (i : Feed I) (u v : (I → ℤ) × (I → ℤ)) : i.form u v = -i.form v u := by
  simp only [form]
  rw [neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    linear_combination ((u.2 l : ℚ) * v.2 k) * i.skew k l

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The bracket of the feed torus, as a bilinear map: on the monomials with exponents `u` and
`v` its value is the monomial with exponent `u + v` and coefficient the value of the form. -/
def torusBracket (i : Feed I) :
    AddMonoidAlgebra R ((I → ℤ) × (I → ℤ)) →ₗ[R] AddMonoidAlgebra R ((I → ℤ) × (I → ℤ)) →ₗ[R]
      AddMonoidAlgebra R ((I → ℤ) × (I → ℤ)) :=
  (AddMonoidAlgebra.basis ((I → ℤ) × (I → ℤ)) R).constr R fun u =>
    (AddMonoidAlgebra.basis ((I → ℤ) × (I → ℤ)) R).constr R fun v =>
      AddMonoidAlgebra.single (u + v) (algebraMap ℚ R (i.form u v))

/-- The bracket of the feed torus on two terms. -/
theorem torusBracket_single_single (i : Feed I) (u v : (I → ℤ) × (I → ℤ)) (r s : R) :
    i.torusBracket R (AddMonoidAlgebra.single u r) (AddMonoidAlgebra.single v s) =
      AddMonoidAlgebra.single (u + v) (algebraMap ℚ R (i.form u v) * r * s) := by
  have hu : AddMonoidAlgebra.single u r =
      r • AddMonoidAlgebra.basis ((I → ℤ) × (I → ℤ)) R u := by
    rw [AddMonoidAlgebra.basis_apply, AddMonoidAlgebra.smul_single', mul_one]
  have hv : AddMonoidAlgebra.single v s =
      s • AddMonoidAlgebra.basis ((I → ℤ) × (I → ℤ)) R v := by
    rw [AddMonoidAlgebra.basis_apply, AddMonoidAlgebra.smul_single', mul_one]
  rw [hu, hv, torusBracket]
  simp only [map_smul, LinearMap.smul_apply, Module.Basis.constr_basis,
    AddMonoidAlgebra.smul_single']
  congr 1
  ring

/-- The bracket of the feed torus is skew-symmetric. -/
theorem torusBracket_swap (i : Feed I) (a b : AddMonoidAlgebra R ((I → ℤ) × (I → ℤ))) :
    i.torusBracket R a b = -i.torusBracket R b a := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, map_add, neg_add]
  | single u r =>
    induction b using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, hx, hy, map_add, LinearMap.add_apply, neg_add]
    | single v s =>
      rw [torusBracket_single_single, torusBracket_single_single, ← AddMonoidAlgebra.single_neg,
        add_comm v u, i.form_swap u v, map_neg]
      congr 1
      ring

/-- The bracket of the feed torus of an element with itself vanishes. -/
theorem torusBracket_self (i : Feed I) (a : AddMonoidAlgebra R ((I → ℤ) × (I → ℤ))) :
    i.torusBracket R a a = 0 := by
  have h2 : (2 : ℚ) • i.torusBracket R a a = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr (i.torusBracket_swap R a a)
  have h3 := congrArg (fun y => (2 : ℚ)⁻¹ • y) h2
  simpa [smul_smul] using h3

/-- The bracket of the feed torus satisfies the Jacobi identity. -/
theorem torusBracket_jacobi (i : Feed I) (a b c : AddMonoidAlgebra R ((I → ℤ) × (I → ℤ))) :
    i.torusBracket R a (i.torusBracket R b c) =
      i.torusBracket R (i.torusBracket R a b) c + i.torusBracket R b (i.torusBracket R a c) := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, hx, hy]
    abel
  | single u r =>
    induction b using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, LinearMap.add_apply, hx, hy]
      abel
    | single v s =>
      induction c using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy =>
        simp only [map_add, hx, hy]
        abel
      | single w t =>
        have key : i.form u (v + w) * i.form v w =
            i.form (u + v) w * i.form u v + i.form v (u + w) * i.form u w := by
          rw [form_add_right, form_add_left, form_add_right, i.form_swap v u]
          ring
        have key' := congrArg (algebraMap ℚ R) key
        simp only [map_add, map_mul] at key'
        simp only [torusBracket_single_single]
        rw [show v + (u + w) = u + v + w by abel, show u + (v + w) = u + v + w by abel,
          ← AddMonoidAlgebra.single_add]
        congr 1
        linear_combination (r * s * t) * key'

/-- The bracket of the feed torus is a derivation in its second argument. -/
theorem torusBracket_leibniz (i : Feed I) (a b c : AddMonoidAlgebra R ((I → ℤ) × (I → ℤ))) :
    i.torusBracket R a (b * c) = i.torusBracket R a b * c + b * i.torusBracket R a c := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, hx, hy, add_mul, mul_add]
    abel
  | single u r =>
    induction b using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, add_mul, hx, hy]
      abel
    | single v s =>
      induction c using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy =>
        simp only [map_add, mul_add, hx, hy]
        abel
      | single w t =>
        simp only [torusBracket_single_single, AddMonoidAlgebra.single_mul_single]
        rw [show v + (u + w) = u + v + w by abel, show u + (v + w) = u + v + w by abel,
          ← AddMonoidAlgebra.single_add, form_add_right, map_add]
        congr 1
        ring

/-- The Poisson structure of the feed torus `D_i` of the feed `i = (I, ε, d)` over a commutative
ring `R` containing the rational numbers. The feed torus is the split algebraic torus with
character lattice `ℤ^I × ℤ^I`; its coordinate ring over `R` is the group algebra of this
lattice, and its canonical coordinates `B_k` and `X_k` are the characters of the basis vectors
`(e_k, 0)` and `(0, e_k)`, so that the element `(a, x)` of the lattice gives the monomial
`∏ B_k ^ a k * ∏ X_k ^ x k`. The bracket of the monomials with exponents `u` and `v` is the
monomial with exponent `u + v` multiplied by the value `Cluster.Feed.form i u v` of the form of
the feed torus; this is the Poisson structure with
`{B_k, B_l} = 0`, `{X_k, B_l} = d_k⁻¹ δ_kl X_k B_l` and `{X_k, X_l} = ε_kl d_l⁻¹ X_k X_l`.

See more: fock-goncharov-quantum-dilogarithm p.14
See more: fock-goncharov-quantum-dilogarithm p.12
Convention: the torus is given by its coordinate ring, the group algebra of `ℤ^I × ℤ^I` over `R`; the ring `R` is an algebra over the rational numbers, since the brackets have the coefficients `d_k⁻¹`. -/
def torusPoisson (i : Feed I) : PoissonAlgebra R (AddMonoidAlgebra R ((I → ℤ) × (I → ℤ))) where
  bracket := i.torusBracket R
  bracket_self := i.torusBracket_self R
  jacobi := i.torusBracket_jacobi R
  leibniz := i.torusBracket_leibniz R

end Cluster.Feed

namespace Cluster.FeedTorus

variable (R : Type*) [CommRing R] {I : Type*} [DecidableEq I]

/-- The canonical coordinate `B_k` of the feed torus: the character of the basis vector
`(e_k, 0)` of the lattice `ℤ^I × ℤ^I`. -/
def coordB (k : I) : AddMonoidAlgebra R ((I → ℤ) × (I → ℤ)) :=
  AddMonoidAlgebra.single (Pi.single k 1, 0) 1

/-- The canonical coordinate `X_k` of the feed torus: the character of the basis vector
`(0, e_k)` of the lattice `ℤ^I × ℤ^I`. -/
def coordX (k : I) : AddMonoidAlgebra R ((I → ℤ) × (I → ℤ)) :=
  AddMonoidAlgebra.single (0, Pi.single k 1) 1

end Cluster.FeedTorus
