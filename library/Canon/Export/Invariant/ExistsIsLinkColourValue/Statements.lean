import Canon.QuantumInvariant.LinkValue
import Canon.RootSystem.Alcove
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Existence of the coloured quantum invariants of framed links at a number
-/

noncomputable section

open QuantumGroup
open scoped Manifold

namespace Export

/-- For a Cartan datum of finite type, a framed link in the 3-sphere with a dominant weight on each
component and a nonzero complex number `ζ`, the coloured quantum invariant has a value at `ζ`:
a value over the rational functions in `v ^ (1 / D)` has no pole at `ζ`, and the substitution gives
a complex number.

Catalogue: qt-thm-w-export-exists-islinkcolourvalue
Convention: a colour is a dominant weight, for the irreducible highest weight module over `ℂ(v ^ (1 / D))`; `ζ` is put for `v ^ (1 / D)`, `D` the determinant of the Cartan matrix; links in 3-space are read in the 3-sphere. -/
theorem exists_linkColourValue_at {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (hC : C.IsFiniteType) (ζ : ℂ) (hζ : ζ ≠ 0) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (wt : Fin m → I → ℤ) (hwt : ∀ c, C.IsDominant (wt c)) :
    ∃ (x : RatFunc ℂ) (z : ℂ),
      QuantumInvariant.IsLinkValue C (Units.mk0 RatFunc.X RatFunc.X_ne_zero) L wt x ∧
        x.denom.eval ζ ≠ 0 ∧ z = RatFunc.eval (RingHom.id ℂ) ζ x := by
  sorry

end Export
