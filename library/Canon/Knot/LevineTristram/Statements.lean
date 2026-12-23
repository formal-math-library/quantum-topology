/-
The Levine–Tristram signatures of knots: statements.
-/
import Canon.Knot.Concordance
import Canon.Knot.LevineTristram
import Canon.Knot.SeifertAlexander
import Canon.Knot.Slice
import Canon.Knot.SphereSeifertMatrix
import Canon.LinearAlgebra.Matrix.HermitianSignature
import Mathlib.Analysis.Complex.Circle

/-!
# Levine–Tristram signatures: concordance invariance and the four-ball genus

For a Seifert matrix `V` of a knot `K` and a unit complex number `ω ≠ 1` at which the Alexander
polynomial `det (V - t Vᵀ)` does not vanish, the signature of `(1 - ω) V + (1 - conj ω) Vᵀ` only
depends on `K`; it is the same for concordant knots and bounds the four-ball genus from below.

The value of a Laurent polynomial at `ω` is its image under the ring homomorphism that sends `t`
to `ω`.
-/

open scoped Manifold LaurentPolynomial
open Metric

namespace Knot

/-- **Concordance invariance of the Levine–Tristram signatures** (Livingston, §3.1).

The first part says that the Alexander polynomials `det (V - t Vᵀ)` of two Seifert matrices of a
knot differ by a factor `± t ^ k`, so that whether it vanishes at `ω` does not depend on the
matrix.  Let `ω` be a unit complex number different from `1`.  If the Alexander polynomial of
some Seifert matrix of `K` does not vanish at `ω`, then the form
`(1 - ω) V + (1 - conj ω) Vᵀ` of every Seifert matrix `V` of `K` is nonsingular and all of them
have one signature, `σ_ω (K)`.  If `K` and `J` are concordant and neither Alexander polynomial
vanishes at `ω`, then `σ_ω (K) = σ_ω (J)`.

Catalogue: qt-thm-w-concordance-invariance-of-levinetristram-signatu
Convention: knots are smooth parametrized knots of the unit sphere of `ℝ⁴`, oriented by the parameter; Seifert matrices by `IsSphereSeifertMatrix`, `lk (aᵢ, aⱼ⁺)`, of any size (for a knot `2g`); concordance by `Concordant`, both knots running with the circle factor of the annulus.
First proved or stated (we believe): Murasugi (1965), On a certain numerical invariant of link types (ω = −1); Tristram (1969), Some cobordism invariants for links (certain prime-order roots of unity); Levine (1969), Knot cobordism groups in codimension two (general ω). -/
theorem levineTristram_concordance_invariance :
    (∀ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (r s : ℕ)
        (V : Matrix (Fin r) (Fin r) ℤ) (W : Matrix (Fin s) (Fin s) ℤ),
        IsSphereSeifertMatrix K V → IsSphereSeifertMatrix K W →
        ∃ (e : ℤˣ) (k : ℤ), Matrix.seifertAlexander W =
          LaurentPolynomial.C (e : ℤ) * LaurentPolynomial.T k * Matrix.seifertAlexander V) ∧
    ∀ ω : Circle, ω ≠ 1 →
      (∀ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        (∃ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ), IsSphereSeifertMatrix K V ∧
          LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Circle.toUnits ω)
            (Matrix.seifertAlexander V) ≠ 0) →
        (∀ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ), IsSphereSeifertMatrix K V →
          (Matrix.levineTristramForm (ω : ℂ) V).det ≠ 0) ∧
        ∀ (r s : ℕ) (V : Matrix (Fin r) (Fin r) ℤ) (W : Matrix (Fin s) (Fin s) ℤ),
          IsSphereSeifertMatrix K V → IsSphereSeifertMatrix K W →
          (Matrix.levineTristramForm (ω : ℂ) V).hermitianSignature =
            (Matrix.levineTristramForm (ω : ℂ) W).hermitianSignature) ∧
      ∀ (K J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (r s : ℕ)
        (V : Matrix (Fin r) (Fin r) ℤ) (W : Matrix (Fin s) (Fin s) ℤ),
        Concordant K J → IsSphereSeifertMatrix K V → IsSphereSeifertMatrix J W →
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Circle.toUnits ω)
          (Matrix.seifertAlexander V) ≠ 0 →
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Circle.toUnits ω)
          (Matrix.seifertAlexander W) ≠ 0 →
        (Matrix.levineTristramForm (ω : ℂ) V).hermitianSignature =
          (Matrix.levineTristramForm (ω : ℂ) W).hermitianSignature :=
  sorry

/-- **The Levine–Tristram signatures bound the smooth four-ball genus** (Livingston, §9.5).  Let
`K` be a knot in the 3-sphere, `V` a Seifert matrix of `K` and `ω` a unit complex number
different from `1` at which `det (V - t Vᵀ)` does not vanish.  Then the absolute value of the
signature of `(1 - ω) V + (1 - conj ω) Vᵀ` is at most twice the smooth four-ball genus `g₄ (K)`,
the least genus of a compact connected orientable surface smoothly and properly embedded in the
4-ball with boundary `K`.

Catalogue: qt-thm-w-levinetristram-signatures-bound-the-smooth-4-bal
Convention: knots are smooth parametrized knots of the unit sphere of `ℝ⁴`; `g₄` is `sliceGenus`, the least genus over properly embedded orientable surfaces, as a connected surface with one boundary circle induces both orientations of the knot.
First proved or stated (we believe): Murasugi (1965), On a certain numerical invariant of link types (ω = −1); Tristram (1969), Some cobordism invariants for links (certain roots of unity of prime order); Taylor (1979), On the genera of knots (general ω, essentially). -/
theorem abs_levineTristram_signature_le_two_mul_sliceGenus
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) {r : ℕ}
    (V : Matrix (Fin r) (Fin r) ℤ) (hV : IsSphereSeifertMatrix K V) (ω : Circle) (hω : ω ≠ 1)
    (hΔ : LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Circle.toUnits ω)
      (Matrix.seifertAlexander V) ≠ 0) :
    |(Matrix.levineTristramForm (ω : ℂ) V).hermitianSignature| ≤ 2 * (sliceGenus K : ℤ) :=
  sorry

end Knot
