/-
Unimodular finite-dimensional quasi-Hopf algebras.
-/
import Canon.Hopf.QuasiHopfAlgebra
import Canon.RingTheory.HopfAlgebra.Integral.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Unimodular quasi-Hopf algebras

Let `H` be a finite-dimensional quasi-Hopf algebra over a field `k`, with counit `ε`. A left
integral in `H` is an element `Λ` with `x * Λ = ε x • Λ` for all `x`, a right integral one with
`Λ * x = ε x • Λ` for all `x`. The algebra `H` is unimodular when the two kinds of integrals are
the same elements.

## Main definitions

* `Hopf.QuasiHopfAlgebra.IsUnimodular Q`: the left and the right integrals in the
  finite-dimensional quasi-Hopf algebra `Q` coincide.
-/

namespace Hopf

universe u v

/-- A finite-dimensional quasi-Hopf algebra `H` over a field `k`, with counit `ε`, is
*unimodular* when the left integrals in `H` and the right integrals in `H` coincide: the
subspace of the `Λ` with `x * Λ = ε x • Λ` for every `x` is equal to the subspace of the `Λ`
with `Λ * x = ε x • Λ` for every `x`.

See more: egno-tensor-categories p.145
See more: egno-tensor-categories p.145
Convention: unimodularity is stated as the coincidence of the left and the right integrals, the form in which the source spells out that the category of finite-dimensional representations is unimodular; the distinguished invertible object of that category is not used. -/
def QuasiHopfAlgebra.IsUnimodular {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H]
    [FiniteDimensional k H] (Q : QuasiHopfAlgebra k H) : Prop :=
  Q.counit.leftIntegrals = Q.counit.rightIntegrals

end Hopf
