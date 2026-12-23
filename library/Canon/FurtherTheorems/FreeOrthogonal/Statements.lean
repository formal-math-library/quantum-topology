import Canon.FurtherTheorems.FreeOrthogonal
import Canon.QuantumGroup.FreeOrthogonal
import Canon.StandardForms.CompactQuantumGroup

/-!
# The quantum groups monoidally equivalent to a free orthogonal one

Bichon, De Rijdt and Vaes: every compact quantum group that is monoidally equivalent to `A_o(F)` is
itself some `A_o(F₁)`.
-/

open Matrix CompactMatrixQuantumGroup StandardForms.CompactQuantumGroup

universe u

namespace FurtherTheorems.CompactQuantumGroup

/-- Let `F` be an invertible matrix with `F F̄ = c`, `c` real.  A compact quantum group `(A, Δ)` is
monoidally equivalent to `A_o(F)` exactly when it is isomorphic to `A_o(F₁)` for some invertible
`F₁`, of any size, with `F₁ F̄₁ = c₁`, `c₁` real, and `c / Tr(F* F) = c₁ / Tr(F₁* F₁)`.

Catalogue: qt-thm-w-part-free-orthogonal-quantum-groups-1
See more: bdv-ergodic-coactions-with p.21 -/
theorem isMonoidallyEquivalent_freeOrthogonal_iff {n : ℕ} (hn : 0 < n) (F : GL (Fin n) ℂ) (c : ℝ)
    (hF : IsAdmissibleParameter F c) {A : Type u} [CStarAlgebra A]
    (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A) (hΔ : IsCompactQuantumGroup Δ) :
    IsMonoidallyEquivalent Δ (freeOrthogonal F).comul ↔
      ∃ (n₁ : ℕ) (F₁ : GL (Fin n₁) ℂ) (c₁ : ℝ), IsAdmissibleParameter F₁ c₁ ∧
        (c : ℂ) / ((F : Matrix (Fin n) (Fin n) ℂ).conjTranspose *
            (F : Matrix (Fin n) (Fin n) ℂ)).trace =
          (c₁ : ℂ) / ((F₁ : Matrix (Fin n₁) (Fin n₁) ℂ).conjTranspose *
            (F₁ : Matrix (Fin n₁) (Fin n₁) ℂ)).trace ∧
        IsIsomorphic Δ (freeOrthogonal F₁).comul :=
  sorry

end FurtherTheorems.CompactQuantumGroup
