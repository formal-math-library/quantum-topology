/-
Kashiwara's operators on the modules of a quantum group.
-/
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Canon.QuantumGroup.QNumber
import Canon.QuantumGroup.WeightModule
import Canon.Lemmas.QuantumGroup.IntegrableRootForm

/-!
# Kashiwara's operators on the modules of a quantum group

Let `V` be a module over the quantum group `U_q(𝔤) = QuantumGroup.Uq k q R` of a Cartan datum,
with generators `E_i`, `F_i` and `K_μ`; write `K_i = K (R.root i)` and `q_i = q ^ d i`.  The module
`V` is integrable when it is the sum of its weight spaces at the integral weights and every `E_i`
and `F_i` is locally nilpotent on it.  For each `i`, every vector of an integrable module is in
exactly one way a finite sum `∑ m, F_i^(m) u_m` in which `u_m` is a sum of vectors killed by `E_i`
on which `K_i` acts as `q_i ^ l` with `l ≥ m`; here `F_i^(m) = F_i ^ m / [m]_(q_i)!`.  Kashiwara's
operators move the terms of this sum one step along their strings.

## Main definitions

* `QuantumGroup.Uq.kashiwaraF q R V i`: the operator `f̃_i` of the module `V`.
* `QuantumGroup.Uq.kashiwaraE q R V i`: the operator `ẽ_i` of the module `V`.
* `QuantumGroup.IntegrableModule.RootForm.kashiwaraF C n i`,
  `QuantumGroup.IntegrableModule.RootForm.kashiwaraE C n i`: these operators on the integrable highest
  weight module `V(λ)`.
-/

namespace QuantumGroup

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] (q : kˣ) (R : LatticeDatum C Λ)
variable (V : Type*) [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V]

namespace Uq

/-- The action of an element `u` of `U_q(𝔤)` on a module `V`, as a linear endomorphism of the
vector space `V`. -/
noncomputable def toEnd (u : Uq k q R) : Module.End k V :=
  DistribSMul.toLinearMap k V u

/-- The divided power `F_i^(m) = F_i ^ m / [m]_(q_i)!` of the generator `F_i` acting on a module,
for an integer exponent `m`, where `q_i = q ^ d i`; it is zero when `m` is negative, and also
when the quantum factorial `[m]_(q_i)!` is zero. -/
noncomputable def dividedF (i : I) (m : ℤ) : Module.End k V :=
  if 0 ≤ m then
    (qFactorial (q ^ C.d i) m.toNat)⁻¹ • toEnd q R V (Uq.F k q R i) ^ m.toNat
  else 0

/-- The heads of the `i`-strings of a module of length at least `m`: the span of the vectors `u`
with `E_i u = 0` on which `K_i = K (R.root i)` acts as `q_i ^ l` for some `l ≥ m`. -/
noncomputable def stringHead (i : I) (m : ℕ) : Submodule k V :=
  ⨆ l : ℕ, ⨆ (_ : m ≤ l), LinearMap.ker (toEnd q R V (Uq.E k q R i)) ⊓
    Module.End.eigenspace (toEnd q R V (Uq.K k q R (R.root i))) (((q ^ C.d i : kˣ) : k) ^ l)

/-- The linear map `(u_m) ↦ ∑ m, F_i^(m+d) u_m` from the direct sum of the spaces of heads of
`i`-strings of length at least `m` to the module.  For `d = 0` and an integrable module it is
bijective: this is the string decomposition. -/
noncomputable def stringSum (i : I) (d : ℤ) :
    (DirectSum ℕ fun m => stringHead q R V i m) →ₗ[k] V :=
  DirectSum.toModule k ℕ V fun m => dividedF q R V i (m + d) ∘ₗ (stringHead q R V i m).subtype

/-- The shift by `d` along the `i`-strings of a module: the operator sending `∑ m, F_i^(m) u_m`,
with `u_m` a head of strings of length at least `m`, to `∑ m, F_i^(m+d) u_m`.  It is zero if the
string decomposition is not bijective. -/
noncomputable def stringShift (i : I) (d : ℤ) : Module.End k V := by
  classical
  exact
    if h : Function.Bijective (stringSum q R V i 0) then
      stringSum q R V i d ∘ₗ (LinearEquiv.ofBijective (stringSum q R V i 0) h).symm.toLinearMap
    else 0

/-- Kashiwara's operator `f̃_i` on an integrable module `V` of the quantum group.  Write a vector
`x` as the finite sum `x = ∑ m, F_i^(m) u_m`, where `u_m` is a sum of vectors `u` with `E_i u = 0`
and `K_i u = q_i ^ l • u` for some `l ≥ m`, `F_i^(m) = F_i ^ m / [m]_(q_i)!` and `q_i = q ^ d i`;
then `f̃_i x = ∑ m, F_i^(m+1) u_m`.

See more: kashiwara-saito-geometric-crystal p.4
Convention: defined on every module; the value is `0` if the decomposition does not exist or is not unique (never for an integrable module, `q` not a root of unity) or if a quantum factorial of `q_i` vanishes, `F_i^(m)` being `0` then; `K_i u = q_i ^ l • u` says that `u` has a weight `ν` with `⟨h_i, ν⟩ = l`. -/
noncomputable def kashiwaraF (i : I) : Module.End k V :=
  stringShift q R V i 1

/-- Kashiwara's operator `ẽ_i` on an integrable module `V` of the quantum group.  Write a vector
`x` as the finite sum `x = ∑ m, F_i^(m) u_m`, where `u_m` is a sum of vectors `u` with `E_i u = 0`
and `K_i u = q_i ^ l • u` for some `l ≥ m`, `F_i^(m) = F_i ^ m / [m]_(q_i)!` and `q_i = q ^ d i`;
then `ẽ_i x = ∑ m, F_i^(m-1) u_m`, the term with `m = 0` being left out.

See more: kashiwara-saito-geometric-crystal p.4
Convention: defined on every module; the value is `0` if the decomposition does not exist or is not unique (never for an integrable module, `q` not a root of unity) or if a quantum factorial of `q_i` vanishes, `F_i^(m)` being `0` then; `K_i u = q_i ^ l • u` says that `u` has a weight `ν` with `⟨h_i, ν⟩ = l`. -/
noncomputable def kashiwaraE (i : I) : Module.End k V :=
  stringShift q R V i (-1)

end Uq

namespace IntegrableModule.RootForm

variable (C : CartanDatum I) (n : I → ℕ)

/-- Kashiwara's operator `f̃_i` of the integrable highest weight module `V(λ)`: the operator
`f̃_i` of `V(λ)` as a module over the quantum group of the root lattice datum. -/
noncomputable abbrev kashiwaraF (i : I) : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n) :=
  Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
    (IntegrableModule.RootForm C n) i

/-- Kashiwara's operator `ẽ_i` of the integrable highest weight module `V(λ)`: the operator
`ẽ_i` of `V(λ)` as a module over the quantum group of the root lattice datum. -/
noncomputable abbrev kashiwaraE (i : I) : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n) :=
  Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
    (IntegrableModule.RootForm C n) i

end IntegrableModule.RootForm

end QuantumGroup
