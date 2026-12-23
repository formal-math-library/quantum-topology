import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The Pfaffian of two submodules of a quadratic module

For a quadratic module `V` and submodules `L₊`, `L₋` the Pfaffian `Pf(V; L₊, L₋)` is the dual of the
quotient `Cl(V) / (L₋ · Cl(V) + Cl(V) · L₊)` of the Clifford algebra. The definition makes sense
over every commutative ring, so also for families.
-/

namespace ComplementaryLemmas

open CliffordAlgebra

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (Q : QuadraticForm R V)
  (Lp Lm : Submodule R V)

/-- The submodule `L₋ · Cl(V) + Cl(V) · L₊` of the Clifford algebra of a quadratic module `V`, for
two submodules `L₊`, `L₋` of `V`.
See more: beilinson-drinfeld-hitchin, 4.2.4, equation (167).
Catalogue: rt-def-pfaffian-line-bundle-2. -/
def cliffordPfaffianRelations : Submodule R (CliffordAlgebra Q) :=
  Lm.map (ι Q) * ⊤ ⊔ ⊤ * Lp.map (ι Q)

/-- The Pfaffian `Pf(V; L₊, L₋)`, the dual of `Cl(V) / (L₋ · Cl(V) + Cl(V) · L₊)`: the functionals
on the Clifford algebra that vanish on `L₋ · Cl(V)` and on `Cl(V) · L₊`.
See more: beilinson-drinfeld-hitchin, 4.2.4, equation (167).
Catalogue: rt-def-pfaffian-line-bundle-2. -/
def cliffordPfaffian : Submodule R (Module.Dual R (CliffordAlgebra Q)) :=
  (cliffordPfaffianRelations Q Lp Lm).dualAnnihilator

end ComplementaryLemmas
