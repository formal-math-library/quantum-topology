/-
The A-polynomial divides the augmentation polynomial: statement.
-/
import Canon.APolynomial
import Canon.Braid.Closure
import Canon.Knot.AssociatedSphereLink
import Canon.KnotContact.AugmentationCurve

/-!
# The A-polynomial and the augmentation polynomial

* `KnotContact.aPolynomial_dvd_augmentationPolynomial`: `(1 - μ²) A(λ, μ)` divides `Aug(λ, -μ²)`.
-/

noncomputable section

namespace KnotContact

open MvPolynomial
open scoped Manifold

/-- **The A-polynomial divides the augmentation polynomial.** An oriented knot `K` in `ℝ³` is the
closure of a braid, and it has an A-polynomial `A`, which keeps the factor `λ - 1`. Every braid
word that closes to `K` has an augmentation polynomial `Aug` in two variables, and
`(1 - μ²) A(λ, μ)` divides `Aug(λ, -μ²)` in `ℚ[λ, μ]`.

Catalogue: qt-thm-w-the-a-polynomial-divides-the-augmentation-polyno
Convention: the group of `K` in `ℝ³` is that of the knot in the 3-sphere that inverse stereographic projection gives; variable `0` is `λ`, variable `1` is `μ`.
First proved or stated (we believe): Ng (2004), Framed knot contact homology. -/
theorem aPolynomial_dvd_augmentationPolynomial
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    (∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
      Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K) ∧
    (∃ A, Knot.IsAPolynomial K.associatedSphereLink A) ∧
    ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
      Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K →
      (∃ Aug, IsTwoVariableAugmentationPolynomial n w Aug) ∧
      ∀ A Aug, Knot.IsAPolynomial K.associatedSphereLink A →
        IsTwoVariableAugmentationPolynomial n w Aug →
        (1 - X 1 ^ 2) * map (Int.castRingHom ℚ) A ∣
          aeval ![X 0, -(X 1 : MvPolynomial (Fin 2) ℚ) ^ 2] Aug := sorry

end KnotContact
