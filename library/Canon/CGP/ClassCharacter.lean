/-
The homomorphism `φ_ω` of the first homology group attached to a cohomology class with
coefficients in `ℂ/2ℤ`.
-/
import Canon.AlgebraicTopology.SingularCohomology.Kronecker
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The homomorphism `φ_ω` of a class in `H¹(X; ℂ/2ℤ)`

A class `ω` of `H¹(X; ℂ/2ℤ)` pairs with the first homology group: `⟨ω, h⟩` is an element of
`ℂ/2ℤ` for every `h` in `H₁(X)`.  Blanchet, Costantino, Geer and Patureau-Mirand attach to `ω` the
homomorphism `φ_ω : H₁(X) → ℂ^*`, `φ_ω(h) = e^{iπ⟨ω, h⟩} = i^{2⟨ω, h⟩}`, and twist the
Reidemeister torsion of a closed 3-manifold by it.

## Main definitions

* `CGP.classCharacter.expPi`: the homomorphism `x ↦ e^{iπx}` from `ℂ/2ℤ` to `ℂ^*`.
* `CGP.classCharacter ω`: the homomorphism `φ_ω : H₁(X) → ℂ^*`.
-/

universe u

open AlgebraicTopology

noncomputable section

namespace CGP

/-- The homomorphism `x ↦ e^{iπx}` from the additive group `ℂ/2ℤ`, written multiplicatively, to
the group `ℂ^*` of non-zero complex numbers: the class of a complex number `x` goes to
`e^{iπx}`, which does not change when an even integer is added to `x`. -/
def classCharacter.expPi : Multiplicative (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) →* ℂˣ :=
  MonoidHom.toHomUnits <| AddMonoidHom.toMultiplicativeLeft <|
    QuotientAddGroup.lift (AddSubgroup.zmultiples (2 : ℂ))
      { toFun := fun x : ℂ => Additive.ofMul (Complex.exp (Real.pi * Complex.I * x))
        map_zero' := by
          rw [mul_zero, Complex.exp_zero]
          rfl
        map_add' := fun x y => by
          rw [mul_add, Complex.exp_add]
          rfl } <| by
      rw [AddSubgroup.zmultiples_le]
      change Additive.ofMul (Complex.exp (Real.pi * Complex.I * 2)) = 0
      rw [show (Real.pi : ℂ) * Complex.I * 2 = 2 * Real.pi * Complex.I by ring,
        Complex.exp_two_pi_mul_I]
      rfl

variable {X : Type u} [TopologicalSpace X]

/-- The homomorphism `φ_ω : H₁(X) → ℂ^*` associated with a class `ω` of `H¹(X; ℂ/2ℤ)`: the
element `h` of the first homology group goes to

`φ_ω(h) = e^{iπ⟨ω, h⟩} = i^{2⟨ω, h⟩}`,

where `⟨ω, h⟩`, an element of `ℂ/2ℤ`, is the value of `ω` on `h`, the Kronecker pairing, and
`e^{iπx}` is taken on any complex number `x` of the class; it does not depend on `x`, as
`e^{2iπk} = 1` for every integer `k`.

The group `H₁(X)` is Mathlib's integral singular homology group, an additive group, written
multiplicatively here: `φ_ω(h + h') = φ_ω(h) φ_ω(h')`.

See more: bcgp-non-semisimple-tqft p.52
See more: bcgp-non-semisimple-tqft p.52
Convention: any topological space `X` is allowed, the source's being a closed 3-manifold; `⟨ω, h⟩` is `singularCohomologyB.kronecker`; the additive group `H₁(X)` is turned into a multiplicative one by `Multiplicative`. -/
def classCharacter (ω : singularCohomologyB ℤ X (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) :
    Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) →* ℂˣ :=
  classCharacter.expPi.comp (AddMonoidHom.toMultiplicative
    (singularCohomologyB.kronecker ℤ X (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      ω).toAddMonoidHom)

end CGP
