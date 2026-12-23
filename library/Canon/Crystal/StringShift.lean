/-
String decompositions and the shift operators built from them.
-/
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Canon.QuantumGroup.QNumber

/-!
# Shift operators along strings

Kashiwara's operators `ẽ`, `f̃` are defined from a decomposition of every vector `u` of a space
`V` as a finite sum `u = ∑ n, f^(n) u_n`, where `f^(n) = f ^ n / [n]_v!` is a divided power of an
operator `f` and `u_n` runs through a prescribed subspace `H n`: then `f̃ u = ∑ n, f^(n+1) u_n` and
`ẽ u = ∑ n, f^(n-1) u_n`.  This file holds that construction, for any family of subspaces `H`.

These are auxiliary constructions; the Kashiwara operators of the negative part of a quantum
group and of an integrable module are defined from them elsewhere.

## Main definitions

* `Crystal.dividedPowerInt v f m`: the divided power `f ^ m / [m]_v!` for an integer `m`, zero
  for negative `m`.
* `Crystal.stringSum v H f d`: the map `(u_n) ↦ ∑ n, f^(n+d) u_n` on the direct sum of the `H n`.
* `Crystal.stringShift v H f d`: the operator `∑ n, f^(n) u_n ↦ ∑ n, f^(n+d) u_n`.
* `Crystal.stringHead v e t n`: the heads of the strings of length at least `n` of a module with
  operators `e`, `t`.
-/

namespace Crystal

open scoped DirectSum

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- The divided power `f ^ m / [m]_v!` of a linear operator `f`, for an integer exponent `m`;
it is zero when `m` is negative. -/
noncomputable def dividedPowerInt (v : kˣ) (f : Module.End k V) (m : ℤ) : Module.End k V :=
  if 0 ≤ m then (QuantumGroup.qFactorial v m.toNat)⁻¹ • f ^ m.toNat else 0

/-- The linear map `(u_n) ↦ ∑ n, f^(n+d) u_n` from the direct sum of the subspaces `H n` to `V`,
where `f^(m)` is the divided power `Crystal.dividedPowerInt v f m`. -/
noncomputable def stringSum (v : kˣ) (H : ℕ → Submodule k V) (f : Module.End k V) (d : ℤ) :
    (⨁ n, H n) →ₗ[k] V :=
  DirectSum.toModule k ℕ V fun n => dividedPowerInt v f (n + d) ∘ₗ (H n).subtype

/-- The shift by `d` along strings.  If every vector of `V` can be written in exactly one way as
a finite sum `∑ n, f^(n) u_n` with `u_n` in `H n`, this is the linear operator sending it to
`∑ n, f^(n+d) u_n`; otherwise it is zero. -/
noncomputable def stringShift (v : kˣ) (H : ℕ → Submodule k V) (f : Module.End k V) (d : ℤ) :
    Module.End k V := by
  classical
  exact
    if h : Function.Bijective (stringSum v H f 0) then
      stringSum v H f d ∘ₗ (LinearEquiv.ofBijective (stringSum v H f 0) h).symm.toLinearMap
    else 0

/-- The heads of the strings of length at least `n`: the span of the vectors killed by `e` that
are eigenvectors of `t` with an eigenvalue `v ^ m`, `m ≥ n`. -/
def stringHead (v : kˣ) (e t : Module.End k V) (n : ℕ) : Submodule k V :=
  ⨆ m : ℕ, ⨆ (_ : n ≤ m), LinearMap.ker e ⊓ Module.End.eigenspace t ((v : k) ^ m)

end Crystal
