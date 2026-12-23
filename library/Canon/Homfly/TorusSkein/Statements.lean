/-
The torus skein algebra is a specialised elliptic Hall algebra.
-/
import Canon.EllipticHall.Basic
import Canon.Homfly.MortonSamuelson
import Canon.Homfly.TorusSkein
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The theorem of Morton and Samuelson on the skein algebra of the torus

The field `K` is `ℚ(s, v)`, given as a field of fractions of `ℚ[X₀, X₁]` with `s = X₀`, `v = X₁`.
-/

noncomputable section

namespace Homfly.TorusAlgebra

open Matrix

/-- The skein algebra of the thickened torus over `ℚ(s, v)` is isomorphic to the elliptic Hall
algebra at `q = t = s⁻²` by `P_x ↦ w_x = (s^(-d(x)) - s^(d(x))) u_x`, each `x ≠ 0` having its
element `P_x`, and the elements `P_x`
satisfy `[P_x, P_y] = (s^(det[x y]) - s^(-det[x y])) P_(x+y)`, the right side being `0` for
`x + y = 0`.

Catalogue: qt-thm-w-mortonsamuelson-the-torus-skein-algebra-is-a-spe
First proved or stated (we believe): Morton, Samuelson (2014), The HOMFLYPT skein algebra of the torus and the elliptic Hall algebra. -/
theorem exists_algEquiv_diagonalAlgebra {K : Type} [Field K]
    [Algebra (MvPolynomial (Fin 2) ℚ) K] [IsFractionRing (MvPolynomial (Fin 2) ℚ) K]
    (s v : Kˣ) (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0))
    (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1)) :
    (∃ Φ : TorusAlgebra v s ≃ₐ[K] EllipticHall.DiagonalAlgebra s,
      ∀ (x : ℤ × ℤ) (hx : x ≠ 0), (∃ P, IsSlopePowerSum v s x P) ∧
        ∀ P, IsSlopePowerSum v s x P → Φ P = EllipticHall.DiagonalAlgebra.w s ⟨x, hx⟩) ∧
    ∀ (x y : ℤ × ℤ) (P Q : TorusAlgebra v s), IsSlopePowerSum v s x P →
      IsSlopePowerSum v s y Q →
        (x + y = 0 → P * Q = Q * P) ∧
        ∀ S : TorusAlgebra v s, IsSlopePowerSum v s (x + y) S →
          P * Q - Q * P =
            (((s ^ (x.1 * y.2 - x.2 * y.1) : Kˣ) : K) -
              ((s ^ (-(x.1 * y.2 - x.2 * y.1)) : Kˣ) : K)) • S :=
  sorry

/-- There is an algebra isomorphism from the elliptic Hall algebra at `q = t = s⁻²` onto the
skein algebra of the thickened torus over `ℚ(s, v)` which sends every `u_x` to a non-zero
multiple of the element `P_x`, each `x ≠ 0` having one, commutes with the actions of `SL₂(ℤ)`, and
is graded by `ℤ²`: it carries the elements of degree `n` onto the combinations of links of homology
class `n`.

Catalogue: qt-thm-w-mortonsamuelson-the-skein-elliptic-hall-isomorph
First proved or stated (we believe): Morton, Samuelson (2014), The HOMFLYPT skein algebra of the torus and the elliptic Hall algebra. -/
theorem exists_algEquiv_slAction {K : Type} [Field K]
    [Algebra (MvPolynomial (Fin 2) ℚ) K] [IsFractionRing (MvPolynomial (Fin 2) ℚ) K]
    (s v : Kˣ) (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0))
    (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1)) :
    ∃ Φ : EllipticHall.DiagonalAlgebra s ≃ₐ[K] TorusAlgebra v s,
      (∀ (x : ℤ × ℤ) (hx : x ≠ 0), ∃ (c : K) (P : TorusAlgebra v s), c ≠ 0 ∧
        IsSlopePowerSum v s x P ∧ Φ (EllipticHall.DiagonalAlgebra.u s ⟨x, hx⟩) = c • P) ∧
      (∀ (γ : SpecialLinearGroup (Fin 2) ℤ) (e : EllipticHall.DiagonalAlgebra s),
        Φ (EllipticHall.DiagonalAlgebra.slAction s γ e) = mappingClassMap _ _ _ γ (Φ e)) ∧
      ∀ n : ℤ × ℤ, (EllipticHall.DiagonalAlgebra.gradedPiece s n).map Φ.toLinearMap =
        gradedPiece v s n :=
  sorry

end Homfly.TorusAlgebra
