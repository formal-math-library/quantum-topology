/-
Furusho's theorem over a field of characteristic zero, with the value of the constant: statements.
-/
import Canon.Associator.Hexagon
import Canon.FurtherTheorems.PentagonHexagon
import Mathlib.Algebra.Algebra.Rat
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Furusho's theorem over a field of characteristic zero: statements

Let `φ` be a group-like series in two noncommuting letters over a field `k` of characteristic zero
that satisfies the pentagon equation.

* `FurtherTheorems.PentagonHexagon.satisfiesHexagons_iff_sq_eq`: the constants `μ` with which `φ`
  satisfies the hexagon equations are the square roots of `24 c₂(φ)`.
* `FurtherTheorems.PentagonHexagon.exists_satisfiesHexagons_unique_up_to_sign`: in the algebraic
  closure of `k` there is such a constant, and it is unique up to sign.
-/

namespace FurtherTheorems.PentagonHexagon

open Associator

/-- **The value of the hexagon constant** (Furusho).  Let `k` be a field of characteristic zero and
`φ` a series in two noncommuting letters over `k` that is group-like and satisfies the pentagon
equation.  For an element `μ` of the algebraic closure of `k` the pair `(μ, φ)` satisfies both
hexagon equations if and only if `μ ^ 2 = 24 c₂(φ)`, where `c₂(φ)` is the coefficient of `XY` in
`φ`; that is, the constants of `φ` are `± (24 c₂(φ)) ^ (1 / 2)`.

Catalogue: qt-thm-w-part-furusho-pentagon-hexagon-1 -/
theorem satisfiesHexagons_iff_sq_eq {k : Type*} [Field k] [CharZero k] (φ : KV.Ass k (Fin 2))
    (hφ : IsGroupLike φ) (h5 : SatisfiesPentagon φ) (μ : AlgebraicClosure k) :
    SatisfiesHexagons μ (extendScalars (AlgebraicClosure k) φ) ↔
      μ ^ 2 = 24 * algebraMap k (AlgebraicClosure k) (c₂ φ) :=
  sorry

/-- **Furusho's theorem.**  Let `k` be a field of characteristic zero and `φ` a series in two
noncommuting letters over `k` that is group-like and satisfies the pentagon equation over `k`.
Then there is an element `μ` of the algebraic closure of `k`, unique up to sign, such that the
pair `(μ, φ)` satisfies both hexagon equations over the algebraic closure.

Catalogue: qt-thm-w-part-furusho-pentagon-hexagon-2 -/
theorem exists_satisfiesHexagons_unique_up_to_sign {k : Type*} [Field k] [CharZero k]
    (φ : KV.Ass k (Fin 2)) (hφ : IsGroupLike φ) (h5 : SatisfiesPentagon φ) :
    ∃ μ : AlgebraicClosure k, SatisfiesHexagons μ (extendScalars (AlgebraicClosure k) φ) ∧
      ∀ ν : AlgebraicClosure k, SatisfiesHexagons ν (extendScalars (AlgebraicClosure k) φ) →
        ν = μ ∨ ν = -μ :=
  sorry

end FurtherTheorems.PentagonHexagon
