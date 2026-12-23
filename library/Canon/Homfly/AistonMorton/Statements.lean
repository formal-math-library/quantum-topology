/-
Closures of the elements of Aiston and Morton are Schur functions.
-/
import Canon.Homfly.AistonMorton
import Canon.Homfly.AnnulusClosureMap
import Canon.Homfly.AnnulusSkein
import Canon.SymmetricFunction.Schur

/-!
# The Schur functions in the skein of the annulus

* `Homfly.Annulus.closure_aistonMortonElement_eq_schur`: the closed idempotent of a Young diagram
  is the image of its Schur function.
-/

noncomputable section

namespace Homfly.Annulus

open MvPolynomial SymmetricFunction

/-- Over `F = ℚ(v, s)`, with `x = 1` and `z = s - s⁻¹`, every element `e_λ` satisfies
`e_λ² = α_λ e_λ` with `α_λ ≠ 0`. With `Q_λ` the closure of `e_λ / α_λ`, `Q_∅` is the empty
diagram, there is an algebra map
`Φ` from symmetric functions to the skein of the annulus, first factor inside, with
`Φ h_k = Q_(k)`, and every such map sends the Schur function `s_λ`, and for every `N ≥ ℓ(λ)` the
`N × N` determinant of the `h_(λ_i - i + j)`, to `Q_λ`.

Catalogue: qt-thm-w-closures-of-aistonmorton-idempotents-are-schur-f
First proved or stated (we believe): Aiston (1996), Skein theoretic idempotents of Hecke algebras and quantum group invariants (PhD thesis); skein-theoretic proof by Lukac (2005), Idempotents of the Hecke algebra become Schur functions in the skein of the annulus. -/
theorem closure_aistonMortonElement_eq_schur (F : Type*) [Field F]
    [Algebra (MvPolynomial (Fin 2) ℚ) F] [IsFractionRing (MvPolynomial (Fin 2) ℚ) F] (x v s : Fˣ)
    (hx : x = 1)
    (hv : (v : F) = algebraMap (MvPolynomial (Fin 2) ℚ) F (X 0))
    (hs : (s : F) = algebraMap (MvPolynomial (Fin 2) ℚ) F (X 1)) :
    (∀ μ : YoungDiagram, aistonMortonElement x s μ ≠ 0 ∧
      ∃ α : F, α ≠ 0 ∧ aistonMortonElement x s μ * aistonMortonElement x s μ =
        α • aistonMortonElement x s μ) ∧
    ∀ α : YoungDiagram → F, (∀ μ, α μ ≠ 0 ∧
        aistonMortonElement x s μ * aistonMortonElement x s μ =
          α μ • aistonMortonElement x s μ) →
      closure x v ((s : F) - ((s⁻¹ : Fˣ) : F)) (⊥ : YoungDiagram).cells.card
          ((α ⊥)⁻¹ • aistonMortonElement x s ⊥) =
        ClosedSkein.mk x v _ (ClosedLink.empty region) ∧
      (∃ Φ : MvPolynomial ℕ F →ₗ[F] ClosedSkein region x v ((s : F) - ((s⁻¹ : Fˣ) : F)),
        Φ 1 = ClosedSkein.mk x v _ (ClosedLink.empty region) ∧
        (∀ p q, Φ (p * q) = mul x v _ (Φ q) (Φ p)) ∧
        ∀ (μ : YoungDiagram) (m : ℕ), μ.colLen 0 = 1 → μ.rowLen 0 = m + 1 →
          Φ (X m) = closure x v ((s : F) - ((s⁻¹ : Fˣ) : F)) μ.cells.card ((α μ)⁻¹ • aistonMortonElement x s μ)) ∧
      ∀ Φ : MvPolynomial ℕ F →ₗ[F] ClosedSkein region x v ((s : F) - ((s⁻¹ : Fˣ) : F)),
        Φ 1 = ClosedSkein.mk x v _ (ClosedLink.empty region) →
        (∀ p q, Φ (p * q) = mul x v _ (Φ q) (Φ p)) →
        (∀ (μ : YoungDiagram) (m : ℕ), μ.colLen 0 = 1 → μ.rowLen 0 = m + 1 →
          Φ (X m) = closure x v ((s : F) - ((s⁻¹ : Fˣ) : F)) μ.cells.card ((α μ)⁻¹ • aistonMortonElement x s μ)) →
        ∀ μ : YoungDiagram,
          Φ (schur F μ) = closure x v ((s : F) - ((s⁻¹ : Fˣ) : F)) μ.cells.card ((α μ)⁻¹ • aistonMortonElement x s μ) ∧
          ∀ N : ℕ, μ.colLen 0 ≤ N →
            Φ (Matrix.det (Matrix.of fun i j : Fin N =>
                complete F ((μ.rowLen i : ℤ) - (i : ℕ) + (j : ℕ)))) =
              closure x v ((s : F) - ((s⁻¹ : Fˣ) : F)) μ.cells.card ((α μ)⁻¹ • aistonMortonElement x s μ) := sorry

end Homfly.Annulus
