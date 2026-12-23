/-
A bilinear form on the coordinate lattice of a Cartan datum.
-/
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.Finsupp.SMul
import Canon.QuantumGroup.CartanDatum

/-!
# A bilinear form on the coordinate lattice of a Cartan datum

For a Cartan datum `C` on `I`, the group `ℤ ^ I × ℤ ^ (I)` carries the rational bilinear form
`((x, y), (x', y')) ↦ ∑ i, d i * y i * x' i`.  Its value on a pair whose first member has second
component the `i`-th basis vector is `d i` times the `i`-th coordinate of the second member
(`QuantumGroup.CartanDatum.coordForm_single`).  For a finite index set it is the form of the
weight lattice on `ℤ ^ I × ℤ ^ (I)` whose simple coroots are the coordinates of the first
component and whose simple roots are the columns of the Cartan matrix, each with its basis vector
of the second component.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- The bilinear form `((x, y), (x', y')) ↦ ∑ i, d i * y i * x' i` on `ℤ ^ I × ℤ ^ (I)`, with
rational values. -/
noncomputable def coordForm :
    ((I → ℤ) × (I →₀ ℤ)) →+ ((I → ℤ) × (I →₀ ℤ)) →+ ℚ :=
  (Finsupp.liftAddHom fun i : I => zmultiplesHom (((I → ℤ) × (I →₀ ℤ)) →+ ℚ)
    ((C.d i : ℤ) • ((Int.castAddHom ℚ).comp ((Pi.evalAddMonoidHom (fun _ : I => ℤ) i).comp
      (AddMonoidHom.fst (I → ℤ) (I →₀ ℤ)))))).comp (AddMonoidHom.snd (I → ℤ) (I →₀ ℤ))

/-- The value of the form on a pair whose first member has second component the `i`-th basis
vector: `d i` times the `i`-th coordinate of the second member. -/
theorem coordForm_single (i : I) (x : I → ℤ) (lam : (I → ℤ) × (I →₀ ℤ)) :
    C.coordForm (x, Finsupp.single i 1) lam = (C.d i : ℚ) * (lam.1 i : ℚ) := by
  simp [coordForm]

end CartanDatum

end QuantumGroup
