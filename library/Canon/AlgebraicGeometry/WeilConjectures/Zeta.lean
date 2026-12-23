import Canon.AlgebraicGeometry.Variety.FiniteField.Frobenius
import Canon.AlgebraicGeometry.EtaleCohomology.LAdic
import Canon.AlgebraicGeometry.WeilConjectures.Weight
import Canon.LinearAlgebra.BilinearForm.Discriminant
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.PowerSeries.Inverse

universe u v

open CategoryTheory Limits Polynomial PowerSeries

noncomputable section

namespace Module.End

variable {K : Type*} [Field K] {H : ℕ → Type v} [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
  [∀ i, FiniteDimensional K (H i)]

/-- The Lefschetz zeta function `∏ᵢ det(1 - φᵢ T)^{(-1)^{i+1}} ∈ K⟦T⟧` of a graded family of
endomorphisms `φᵢ` of finite-dimensional spaces `Hᵢ`, `i ∈ ℕ`: the factors of odd degree in the
numerator, those of even degree in the denominator (a `finprod`, `1` if infinitely many factors
differ from `1`). For the Frobenius on `Hⁱ(X̄, ℚ_ℓ)` of a surface it is
`P₁ P₃ / (P₀ P₂ P₄)`.
See more: Tate, On the conjectures of Birch and Swinnerton-Dyer and a geometric analog, §4, prose.
Catalogue: nt-def-weil-zeta-function-of-a-variety-over-a-finite-field-cohomolo. -/
def lefschetzZeta (φ : ∀ i, Module.End K (H i)) : K⟦X⟧ :=
  ∏ᶠ i, if Even i then ((φ i).charpolyRev : K⟦X⟧)⁻¹ else ((φ i).charpolyRev : K⟦X⟧)

end Module.End

namespace AlgebraicGeometry.Scheme

/-- The endomorphism `ℚ_ℓ ⊗ lim_n αₙ` of `Hⁱ(Y, ℚ_ℓ) = ℚ_ℓ ⊗_{ℤ_ℓ} lim_n Hⁱ(Y_ét, ℤ/ℓⁿ)` induced
by an endomorphism `α` of the inverse system `n ↦ Hⁱ(Y_ét, ℤ/ℓⁿ)` of `ℤ_ℓ`-modules. For `α` the
pullback `F^*` by the Frobenius of `Y = X̄` it is the action `φᵢ,ℓ` of the source.
See more: Tate, On the conjectures of Birch and Swinnerton-Dyer and a geometric analog, §4, prose.
Catalogue: nt-def-weil-zeta-function-of-a-variety-over-a-finite-field-cohomolo. -/
def etaleCohomologyEllAdicRatMap (Y : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ)
    (α : Y.etaleCohomologyZModPowModule ℓ i ⟶ Y.etaleCohomologyZModPowModule ℓ i) :
    Module.End ℚ_[ℓ] (Y.etaleCohomologyEllAdicRat ℓ i) :=
  (limMap α).hom.baseChange ℚ_[ℓ]

variable {X : Scheme.{u}} {k : Type u} [Field k]

/-- The polynomial `Pᵢ(X, T) = det(1 - φᵢ T | Hⁱ(X̄, ℚ_ℓ))` of a `k`-scheme `f : X ⟶ Spec k`,
`X̄ = X ×_k k̄`, where `φᵢ` is induced by the endomorphism `α i` of `n ↦ Hⁱ(X̄_ét, ℤ/ℓⁿ)`; for `k`
finite and `α` the pullback by the Frobenius of `X̄` it is the source's `Pᵢ(X, T)`. It has
constant term `1` and degree at most the Betti number `bᵢ(X̄)`.
See more: Tate, On the conjectures of Birch and Swinnerton-Dyer and a geometric analog, §4, prose.
Catalogue: nt-def-weil-zeta-function-of-a-variety-over-a-finite-field-cohomolo. -/
def frobeniusCharpolyRev (f : X ⟶ Spec (.of k)) (ℓ : ℕ) [Fact ℓ.Prime]
    (α : ∀ i, (geometricBaseChange f).etaleCohomologyZModPowModule ℓ i ⟶
      (geometricBaseChange f).etaleCohomologyZModPowModule ℓ i) (i : ℕ)
    [FiniteDimensional ℚ_[ℓ] ((geometricBaseChange f).etaleCohomologyEllAdicRat ℓ i)] :
    ℚ_[ℓ][X] :=
  ((geometricBaseChange f).etaleCohomologyEllAdicRatMap ℓ i (α i)).charpolyRev

/-- The zeta function `ζ(X, T) = ∏ᵢ Pᵢ(X, T)^{(-1)^{i+1}} ∈ ℚ_ℓ⟦T⟧` of a `k`-scheme
`f : X ⟶ Spec k` (for a surface `P₁ P₃ / (P₀ P₂ P₄)`), where
`Pᵢ(X, T) = det(1 - φᵢ T | Hⁱ(X̄, ℚ_ℓ))` (`frobeniusCharpolyRev`) and `φᵢ` is induced by the
endomorphism `α i` of `n ↦ Hⁱ(X̄_ét, ℤ/ℓⁿ)`: the Lefschetz zeta function of `φ`. For `k` finite
and `α` the pullback by the Frobenius of `X̄`, it is the Weil zeta function of `X`.
See more: Tate, On the conjectures of Birch and Swinnerton-Dyer and a geometric analog, §4, prose.
Catalogue: nt-def-weil-zeta-function-of-a-variety-over-a-finite-field-cohomolo. -/
def weilZetaFunction (f : X ⟶ Spec (.of k)) (ℓ : ℕ) [Fact ℓ.Prime]
    (α : ∀ i, (geometricBaseChange f).etaleCohomologyZModPowModule ℓ i ⟶
      (geometricBaseChange f).etaleCohomologyZModPowModule ℓ i)
    [∀ i, FiniteDimensional ℚ_[ℓ] ((geometricBaseChange f).etaleCohomologyEllAdicRat ℓ i)] :
    ℚ_[ℓ]⟦X⟧ :=
  Module.End.lefschetzZeta fun i =>
    (geometricBaseChange f).etaleCohomologyEllAdicRatMap ℓ i (α i)

end AlgebraicGeometry.Scheme
