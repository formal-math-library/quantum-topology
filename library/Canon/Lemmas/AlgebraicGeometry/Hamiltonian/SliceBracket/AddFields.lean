/-
A Hamiltonian algebra with the fields of two invariants added to its bracket.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Algebra
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Action
import Mathlib.Tactic.LinearCombination

/-!
# Adding Hamiltonian fields to a bracket

If `p` and `q` commute, then `{a, b} + {p, a} {q, b} - {q, a} {p, b}` is again a Poisson bracket.
If they are invariants that commute with the comoments of a Hamiltonian algebra, then the action and
the comoment map stay Hamiltonian.

## Main definitions

* `PoissonAlgebra.addFields`: the bracket.
* `HamiltonianAlgebra.addFields`: the Hamiltonian algebra.
-/

noncomputable section

namespace PoissonAlgebra

variable {A : Type} [CommRing A] [Algebra ℂ A] (P : PoissonAlgebra ℂ A) {p q : A}

/-- A Poisson bracket plus the product of the Hamiltonian fields of two commuting functions. -/
def addFields (h : P.bracket p q = 0) : PoissonAlgebra ℂ A where
  bracket := P.bracket + ((LinearMap.mul ℂ A).compl₁₂ (P.bracket p) (P.bracket q) -
    (LinearMap.mul ℂ A).compl₁₂ (P.bracket q) (P.bracket p))
  bracket_self a := by simp [P.bracket_self, mul_comm]
  leibniz a b c := by
    simp [P.leibniz]
    ring
  jacobi a b c := by
    have hc : ∀ x, P.bracket p (P.bracket q x) = P.bracket q (P.bracket p x) := fun x ↦ by
      rw [P.jacobi p q x, h, map_zero, LinearMap.zero_apply, zero_add]
    have hm := P.bracket_skew_and_leibniz.2
    have hs := P.bracket_skew_and_leibniz.1
    have hD := P.jacobi p
    have hE := P.jacobi q
    have hDl := P.leibniz p
    have hEl := P.leibniz q
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.compl₁₂_apply,
      LinearMap.mul_apply', map_add, map_sub]
    generalize P.bracket p = D at *
    generalize P.bracket q = E at *
    simp only [hD, hE, hDl, hEl, hc, hm, P.leibniz]
    linear_combination P.jacobi a b c - E c * hs (D a) b + D c * hs (E a) b

/-- The sum at two elements. -/
theorem addFields_bracket (h : P.bracket p q = 0) (a b : A) : (P.addFields h).bracket a b =
    P.bracket a b + (P.bracket p a * P.bracket q b - P.bracket q a * P.bracket p b) :=
  rfl

end PoissonAlgebra

namespace HamiltonianAlgebra

variable {G : ComplexAlgebraicGroup} (Z : HamiltonianAlgebra fun _ : Unit ↦ G) {p q : Z.carrier}

/-- A Hamiltonian algebra with the product of the fields of two invariants added to its bracket. -/
def addFields (h : Z.poisson.bracket p q = 0) (hp : ∀ g, (Z.action ()).act g p = p)
    (hq : ∀ g, (Z.action ()).act g q = q)
    (hp' : ∀ ξ, Z.poisson.bracket p ((Z.action ()).comoment ξ) = 0)
    (hq' : ∀ ξ, Z.poisson.bracket q ((Z.action ()).comoment ξ) = 0) :
    HamiltonianAlgebra fun _ : Unit ↦ G where
  carrier := Z.carrier
  poisson := Z.poisson.addFields h
  action _ :=
    { coaction := (Z.action ()).coaction
      coact_one := (Z.action ()).coact_one
      coact_mul := (Z.action ()).coact_mul
      act_bracket g a b := by
        simp only [← HamiltonianAction.act_apply, PoissonAlgebra.addFields_bracket, map_add,
          map_sub, map_mul, (Z.action ()).act_bracket_apply, hp g, hq g]
      comoment := (Z.action ()).comoment
      comoment_lie ξ η := by
        simp [PoissonAlgebra.addFields_bracket, hp', hq', (Z.action ()).comoment_lie]
      comoment_adjoint := (Z.action ()).comoment_adjoint
      bracket_comoment ξ a := by
        simp [PoissonAlgebra.addFields_bracket, hp', hq', (Z.action ()).bracket_comoment] }
  act_comm i j hij := (hij rfl).elim
  act_comoment i j hij := (hij rfl).elim

end HamiltonianAlgebra

end
