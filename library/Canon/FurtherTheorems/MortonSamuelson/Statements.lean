/-
The isomorphism of Morton and Samuelson respects the gradings by `ℤ²`: statement.
-/
import Canon.Homfly.MortonSamuelson
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The gradings by `ℤ²` of the two algebras of Morton and Samuelson

The skein algebra of the thickened torus is graded by the homology classes of links, the elliptic
Hall algebra at `q = t = s⁻²` by the indices of its generators.  The field `K` is `ℚ(s, v)`, given
as a field of fractions of `ℚ[X₀, X₁]` with `s = X₀` and `v = X₁`.
-/

noncomputable section

namespace FurtherTheorems.MortonSamuelson

open Homfly EllipticHall

/-- **The isomorphism of Morton and Samuelson is graded by `ℤ²`.**  Over `ℚ(s, v)`:

* the skein algebra of the thickened torus is a graded algebra, its part of degree `n` being
  spanned by the links whose components have homology classes with sum `n`;
* the elliptic Hall algebra at `q = t = s⁻²` is a graded algebra with `u_x` of degree `x`;
* there is an algebra isomorphism from the first to the second which sends `P_x` to
  `w_x = (s^(-d(x)) - s^(d(x))) u_x` for every `x ≠ 0`, each such `x` having its element `P_x`;
* every isomorphism with these values carries the part of degree `n` of the first algebra onto
  the part of degree `n` of the second, for every `n`.

Catalogue: qt-thm-w-part-morton-samuelson-elliptic-hall-1 -/
theorem exists_algEquiv_and_map_gradedPiece {K : Type} [Field K]
    [Algebra (MvPolynomial (Fin 2) ℚ) K] [IsFractionRing (MvPolynomial (Fin 2) ℚ) K]
    (s v : Kˣ) (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0))
    (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1)) :
    Nonempty (GradedAlgebra (TorusAlgebra.gradedPiece v s)) ∧
      Nonempty (GradedAlgebra (DiagonalAlgebra.gradedPiece s)) ∧
      (∃ Φ : TorusAlgebra v s ≃ₐ[K] DiagonalAlgebra s, ∀ (x : ℤ × ℤ) (hx : x ≠ 0),
        (∃ P, TorusAlgebra.IsSlopePowerSum v s x P) ∧
          ∀ P, TorusAlgebra.IsSlopePowerSum v s x P → Φ P = DiagonalAlgebra.w s ⟨x, hx⟩) ∧
      ∀ Φ : TorusAlgebra v s ≃ₐ[K] DiagonalAlgebra s,
        (∀ (x : ℤ × ℤ) (hx : x ≠ 0) (P : TorusAlgebra v s),
          TorusAlgebra.IsSlopePowerSum v s x P → Φ P = DiagonalAlgebra.w s ⟨x, hx⟩) →
        ∀ n : ℤ × ℤ, (TorusAlgebra.gradedPiece v s n).map Φ.toLinearMap =
          DiagonalAlgebra.gradedPiece s n :=
  sorry

end FurtherTheorems.MortonSamuelson

end
