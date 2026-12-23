import Canon.CategoryTheory.Monoidal.Ribbon.Balanced
import Canon.RingTheory.HopfAlgebra.Quasitriangular.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.CategoryTheory.Shift.Basic
import Mathlib.LinearAlgebra.RootSystem.Base

universe u v w

open CategoryTheory

namespace RootPairing.Base

variable {ι X Y : Type*} [Fintype ι] [AddCommGroup X] [AddCommGroup Y]
  {P : RootPairing ι ℤ X Y} (b : P.Base)

open scoped Classical in
/-- The bidegree `(2ρ∨(λ), ⟨λ,λ⟩ + 2⟨λ,ρ⟩) ∈ ℤ × ℚ` of Webster's ribbon functor for the weight `λ`:
`2ρ∨` is the sum of the positive coroots and `2ρ` the sum of the positive roots for the base `b`,
and `⟨-,-⟩` is the form `B`.
See more: webster-knot-invariants-higher-rep, Definition 7.12.
Catalogue: qt-def-ribbon-functor. -/
noncomputable def ribbonShift (B : X →ₗ[ℤ] X →ₗ[ℤ] ℚ) (l : X) : ℤ × ℚ :=
  (P.toLinearMap l (∑ i ∈ Finset.univ.filter b.IsPos, P.coroot i),
    B l l + B l (∑ i ∈ Finset.univ.filter b.IsPos, P.root i))

/-- Webster's *ribbon functor* `R M = M[2ρ∨(λ)](⟨λ,λ⟩ + 2⟨λ,ρ⟩)` on a bigraded category `C`: the
shift by `ribbonShift`, homological in the first component and in the grading in the second.
See more: webster-knot-invariants-higher-rep, Definition 7.12.
Catalogue: qt-def-ribbon-functor. -/
noncomputable def ribbonFunctor (C : Type u) [Category.{v} C] [HasShift C (ℤ × ℚ)]
    (B : X →ₗ[ℤ] X →ₗ[ℤ] ℚ) (l : X) : C ⥤ C :=
  shiftFunctor C (b.ribbonShift B l)

/-- The Grothendieck-group class of Webster's ribbon functor: for its bidegree
`(a, b) = ribbonShift B λ`, the element `(-1)^a q^b = (-1)^{2ρ∨(λ)} q^{⟨λ,λ⟩+2⟨λ,ρ⟩}` of
`ℤ[q^ℚ] = AddMonoidAlgebra ℤ ℚ`, using `[M[a](b)] = (-1)^a q^b [M]`. This is a scalar, not the ST
ribbon element: it is the scalar by which that element (once `U_q(g)` and its completion exist)
will act on the simple module `V_λ`.
See more: webster-knot-invariants-higher-rep, Definition 7.12 and p. 75, prose (after the
ribbon-compatibility computation).
Catalogue: qt-def-ribbon-functor. -/
noncomputable def stRibbonScalar (B : X →ₗ[ℤ] X →ₗ[ℤ] ℚ) (l : X) : AddMonoidAlgebra ℤ ℚ :=
  AddMonoidAlgebra.single (b.ribbonShift B l).2 ((b.ribbonShift B l).1.negOnePow : ℤ)

end RootPairing.Base
