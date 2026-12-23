/-
Operators on Laurent polynomials: Demazure–Lusztig operators, the cyclic shift, the evaluation.
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Field.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Operators on Laurent polynomials in `N = n + 1` variables

The Laurent polynomials are the group algebra of `ℤ^N`; `X_(i+1)` is the monomial of the `i`-th
unit vector.

## Main definitions

* `DAHA.TypeA.Laurent K n`, `DAHA.TypeA.mon`: the Laurent polynomials and their monomials.
* `DAHA.TypeA.demazureLusztig v i`: the operator `T_(i+1)`.
* `DAHA.TypeA.shift q`: the operator `γ = s_(N-1) ⋯ s_1 ∂_1` of `GL_N`, the inverse of `π`.
* `DAHA.TypeA.evalRho v`: evaluation at `X_i = t^(-(N+1-2i)/2)`.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ}

/-- The exponents of monomials in `N = n + 1` variables: the lattice `ℤ^N`.

See more: gorsky-negut-refined-knot-invariants p.6
See more: standard textbooks -/
abbrev Exponent (n : ℕ) : Type := Fin (n + 1) → ℤ

/-- The Laurent polynomials over `K` in `N = n + 1` variables, as the group algebra of `ℤ^N`.

See more: gorsky-negut-refined-knot-invariants p.7
See more: cherednik-jones-polynomials-torus p.7
See more: standard textbooks
Convention: the GL_N form, variables X_1, …, X_N with their inverses; Cherednik's weight lattice of A_n is the quotient of ℤ^N by (1, …, 1), taken in the representation on the weight lattice. -/
abbrev Laurent (K : Type*) [Field K] (n : ℕ) : Type _ := AddMonoidAlgebra K (Exponent n)

/-- The monomial with exponent `a`. -/
def mon (a : Exponent n) : Laurent K n := AddMonoidAlgebra.single a 1

/-- The exponent of the variable `X_(j+1)`. -/
def eps (j : Fin (n + 1)) : Exponent n := Pi.single j 1

/-- The exponent of `X_(i+1) / X_(i+2)`. -/
def root (i : Fin n) : Exponent n := eps i.castSucc - eps i.succ

/-- The exchange of the exponents at `i` and `i + 1`. -/
def swapExponent (i : Fin n) : Exponent n ≃+ Exponent n where
  toFun a := a ∘ Equiv.swap i.castSucc i.succ
  invFun a := a ∘ Equiv.swap i.castSucc i.succ
  left_inv a := funext fun j => congrArg a (Equiv.swap_apply_self _ _ j)
  right_inv a := funext fun j => congrArg a (Equiv.swap_apply_self _ _ j)
  map_add' _ _ := rfl

/-- The exchange `s_i` of the variables `X_(i+1)` and `X_(i+2)`. -/
def simpleSwap (i : Fin n) : Laurent K n ≃ₐ[K] Laurent K n :=
  AddMonoidAlgebra.domCongr K K (swapExponent i)

/-- The quotient `(z^d - 1) / (z - 1)` for the monomial `z = X^α`. -/
def geomQuotient (α : Exponent n) : ℤ → Laurent K n
  | .ofNat d => ∑ k ∈ Finset.range d, mon ((k : ℤ) • α)
  | .negSucc d => -∑ k ∈ Finset.range (d + 1), mon ((-((k : ℤ) + 1)) • α)

/-- The divided difference `(s_i f - f) / (X_(i+1) / X_(i+2) - 1)`, given on monomials: a monomial
with exponent `a` goes to itself times `(z^d - 1) / (z - 1)`, where `d = a_(i+1) - a_i`. -/
def dividedDifference (i : Fin n) : Laurent K n →ₗ[K] Laurent K n :=
  (AddMonoidAlgebra.basis (Exponent n) K).constr K fun a =>
    mon a * geomQuotient (root i) (a i.succ - a i.castSucc)

/-- The Demazure–Lusztig operator `T = v s_i + (v - v⁻¹) (s_i - 1) / (X_(i+1) / X_(i+2) - 1)` with
`v = t^(1/2)`.

See more: gorsky-negut-refined-knot-invariants p.7
Convention: the normalisation with (T - t^(1/2)) (T + t^(-1/2)) = 0. -/
def demazureLusztig (v : Kˣ) (i : Fin n) : Laurent K n →ₗ[K] Laurent K n :=
  (v : K) • (simpleSwap i).toLinearMap + ((v : K) - (↑v⁻¹ : K)) • dividedDifference i

/-- The rotation of exponents that carries the unit vector `j` to the unit vector `j + 1`. -/
def rotate (n : ℕ) : Exponent n ≃+ Exponent n where
  toFun a := a ∘ (finRotate (n + 1)).symm
  invFun a := a ∘ finRotate (n + 1)
  left_inv a := funext fun j => congrArg a ((finRotate (n + 1)).symm_apply_apply j)
  right_inv a := funext fun j => congrArg a ((finRotate (n + 1)).apply_symm_apply j)
  map_add' _ _ := rfl

/-- The scalar `e^(a_1 + ⋯ + a_N) q^(-a_N)` by which `π` multiplies a monomial. -/
def shiftScalar (q e : Kˣ) (a : Exponent n) : Kˣ :=
  e ^ (∑ j, a j) * q ^ (-a (Fin.last n))

/-- The scalar of a sum of exponents is the product. -/
theorem shiftScalar_add (q e : Kˣ) (a b : Exponent n) :
    shiftScalar q e (a + b) = shiftScalar q e a * shiftScalar q e b := by
  simp only [shiftScalar, Pi.add_apply, Finset.sum_add_distrib, neg_add, zpow_add]
  exact mul_mul_mul_comm _ _ _ _

/-- The scalar of the zero exponent is `1`. -/
theorem shiftScalar_zero (q e : Kˣ) : shiftScalar q e (0 : Exponent n) = 1 := by
  simp [shiftScalar]

/-- The algebra map `π` on monomials. -/
def shiftHom (q e : Kˣ) : Laurent K n →ₐ[K] Laurent K n :=
  AddMonoidAlgebra.lift K (Laurent K n) (Exponent n)
    { toFun := fun a => AddMonoidAlgebra.single (rotate n a.toAdd) (shiftScalar q e a.toAdd : K)
      map_one' := by
        simp only [toAdd_one, map_zero, shiftScalar_zero, Units.val_one,
          AddMonoidAlgebra.one_def]
      map_mul' := fun a b => by
        simp only [toAdd_mul, map_add, shiftScalar_add, Units.val_mul,
          AddMonoidAlgebra.single_mul_single] }

/-- The inverse of `π` on monomials. -/
def shiftInvHom (q e : Kˣ) : Laurent K n →ₐ[K] Laurent K n :=
  AddMonoidAlgebra.lift K (Laurent K n) (Exponent n)
    { toFun := fun a => AddMonoidAlgebra.single ((rotate n).symm a.toAdd)
        (↑(shiftScalar q e ((rotate n).symm a.toAdd))⁻¹ : K)
      map_one' := by
        simp only [toAdd_one, map_zero, shiftScalar_zero, inv_one, Units.val_one,
          AddMonoidAlgebra.one_def]
      map_mul' := fun a b => by
        simp only [toAdd_mul, map_add, shiftScalar_add, mul_inv, Units.val_mul,
          AddMonoidAlgebra.single_mul_single] }

/-- The operator `γ = s_(N-1) ⋯ s_1 ∂_1` of `GL_N`, where `∂_1` replaces `X_1` by `q X_1`: the
algebra automorphism with `X_1 ↦ q X_N` and `X_i ↦ X_(i-1)` for `i > 1`.

See more: gorsky-negut-refined-knot-invariants p.7
See more: cherednik-jones-polynomials-torus p.7
Convention: γ on Laurent polynomials, the X_i being invertible; it is the inverse of the GL_N form of π = π_1 (π_r = π^r): on ℤ^N, (ε_i, ε_j) = δ_ij, q^((ω*, ε_i)) is 1 or q⁻¹; Cherednik's π_r on P, with q^(1/N), is the scaled form of π on `WeightLaurent` (`shift_scalars`). -/
def shift (q : Kˣ) : Laurent K n ≃ₐ[K] Laurent K n :=
  AlgEquiv.ofAlgHom (shiftInvHom q 1) (shiftHom q 1)
    (AddMonoidAlgebra.algHom_ext (fun a => by
      simp [shiftHom, shiftInvHom, AddMonoidAlgebra.smul_single, -Units.val_inv_eq_inv_val])
      (Subsingleton.elim _ _))
    (AddMonoidAlgebra.algHom_ext (fun a => by
      simp [shiftHom, shiftInvHom, AddMonoidAlgebra.smul_single, -Units.val_inv_eq_inv_val])
      (Subsingleton.elim _ _))

/-- The algebra map that multiplies a monomial by `e` to the power of its degree. -/
def degreeScaleHom (e : Kˣ) : Laurent K n →ₐ[K] Laurent K n :=
  AddMonoidAlgebra.lift K (Laurent K n) (Exponent n)
    { toFun := fun a => AddMonoidAlgebra.single a.toAdd ((e ^ (∑ j, a.toAdd j) : Kˣ) : K)
      map_one' := by simp [AddMonoidAlgebra.one_def]
      map_mul' := fun a b => by
        simp [AddMonoidAlgebra.single_mul_single, Finset.sum_add_distrib, zpow_add] }

/-- The automorphism `X_i ↦ e X_i`. -/
def degreeScale (e : Kˣ) : Laurent K n ≃ₐ[K] Laurent K n :=
  AlgEquiv.ofAlgHom (degreeScaleHom e) (degreeScaleHom e⁻¹)
    (AddMonoidAlgebra.algHom_ext (fun a => by
      simp [degreeScaleHom, AddMonoidAlgebra.smul_single, -Units.val_inv_eq_inv_val])
      (Subsingleton.elim _ _))
    (AddMonoidAlgebra.algHom_ext (fun a => by
      simp [degreeScaleHom, AddMonoidAlgebra.smul_single, -Units.val_inv_eq_inv_val])
      (Subsingleton.elim _ _))

/-- The operator `π` of the scaled form, the inverse of `γ` followed by `X_i ↦ e X_i`: it has
`X_i ↦ e X_(i+1)` for `i < N` and `X_N ↦ e q⁻¹ X_1`, and at `e = q^(1/N)` it induces Cherednik's
`π_1` on the weight lattice. -/
def scaledShift (q e : Kˣ) : Laurent K n ≃ₐ[K] Laurent K n :=
  (shift q).symm.trans (degreeScale e)

/-- The scaled shift on a monomial. -/
theorem scaledShift_single (q e : Kˣ) (a : Exponent n) (c : K) :
    scaledShift q e (AddMonoidAlgebra.single a c) = shiftHom q e (AddMonoidAlgebra.single a c) := by
  have hs : ∑ j, rotate n a j = ∑ j, a j :=
    Equiv.sum_comp _ a
  simp [scaledShift, shift, degreeScale, degreeScaleHom, shiftHom, shiftScalar, hs,
    AddMonoidAlgebra.smul_single]
  ring

/-- The inverse of the scaled shift on a monomial. -/
theorem scaledShift_symm_single (q e : Kˣ) (a : Exponent n) (c : K) :
    (scaledShift q e).symm (AddMonoidAlgebra.single a c) =
      shiftInvHom q e (AddMonoidAlgebra.single a c) := by
  rw [AlgEquiv.symm_apply_eq]
  have h : (shiftHom q e).comp (shiftInvHom q e) = AlgHom.id K (Laurent K n) :=
    AddMonoidAlgebra.algHom_ext (fun b => by
      simp [shiftHom, shiftInvHom, AddMonoidAlgebra.smul_single, -Units.val_inv_eq_inv_val])
      (Subsingleton.elim _ _)
  refine (DFunLike.congr_fun h _).symm.trans ?_
  rw [AlgHom.comp_apply]
  simp [shiftInvHom, AddMonoidAlgebra.smul_single, scaledShift_single]

/-- At `e = 1` the scaled shift is the `π` of `GL_N`, the inverse of `γ`. -/
theorem scaledShift_one (q : Kˣ) :
    (scaledShift q 1 : Laurent K n ≃ₐ[K] Laurent K n) = (shift q).symm :=
  AlgEquiv.coe_toAlgHom_injective (AddMonoidAlgebra.algHom_ext (fun a => by
    simp [scaledShift_single, shift]) (Subsingleton.elim _ _))

/-- The scalar `v^(∑ (2 j - n) a_j)`, the value of a monomial at `X_i = t^(-(N+1-2i)/2)`. -/
def rhoScalar (v : Kˣ) (a : Exponent n) : Kˣ :=
  v ^ (∑ j : Fin (n + 1), (2 * (j : ℤ) - n) * a j)

/-- Evaluation at `X_i = t^(-(N+1-2i)/2)`, the point `t^(-ρ)`.

See more: cherednik-jones-polynomials-torus p.8
Convention: the centred point q^(-ρ_k) of p.8, ρ half the sum of the positive roots, with v = t^(1/2): the (j+1)-st variable goes to v^(2j - n). It is t^(-n/2) times Gorsky–Neguț's (t^n, …, 1) in reverse order. -/
def evalRho (v : Kˣ) : Laurent K n →ₐ[K] K :=
  AddMonoidAlgebra.lift K K (Exponent n)
    { toFun := fun a => (rhoScalar v a.toAdd : K)
      map_one' := by simp [rhoScalar]
      map_mul' := fun a b => by
        simp [rhoScalar, mul_add, Finset.sum_add_distrib, zpow_add] }

end DAHA.TypeA
