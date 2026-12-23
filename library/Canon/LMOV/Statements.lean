/-
The theorems of Liu and Peng on the conjecture of Labastida, Mariño, Ooguri and Vafa: statements.
-/
import Canon.Homfly.Coloured
import Canon.LMOV.Basic

/-!
# The theorem of Liu and Peng

For every link the coloured invariants, the functions `f` of their free energy and the functions
`P` exist and are unique, each `P_B` has a finite genus expansion in `z = q^(1/2) - q^(-1/2)` with
rational coefficients, and these coefficients, the BPS numbers, are integers.
-/

noncomputable section

namespace LMOV

open Homfly
open scoped Manifold

/-- **LMOV integrality for links (Liu–Peng).** A link has exactly one family `W` of coloured
invariants, `W` exactly one family `f` given by its free energy, and `f` exactly one family `P`
of BPS functions; and for every tuple `B` of partitions, not all empty, `z² P_B` is a polynomial
in `z²` and `t^(±1/2)` with integer coefficients.

Catalogue: qt-thm-w-lmov-integrality-for-links-liupeng-bps-generatin

Convention: `a` is `t^(1/2)` and `q` of `ℚ(a, q)` is the source's `q^(1/2)`; links have at least one component and lie in `ℝ³`.
First proved or stated (we believe): Liu, Peng (2007), Proof of the Labastida-Marino-Ooguri-Vafa Conjecture. -/
theorem integrality {k : ℕ} (hk : 0 < k)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    ∃ W f P : (Fin k → YoungDiagram) → AQField,
      IsColouredHomfly L W ∧ IsFreeEnergyFamily W f ∧ IsBPSFamily f P ∧
      (∀ W' f' P', IsColouredHomfly L W' → IsFreeEnergyFamily W' f' → IsBPSFamily f' P' →
        W' = W ∧ f' = f ∧ P' = P) ∧
      ∀ B : Fin k → YoungDiagram, B ≠ (fun _ => ⊥) →
        ∃ N : ℕ × ℤ →₀ ℤ, IsBPSNumbers (P B) (N.mapRange Int.cast Int.cast_zero) := by
  sorry

/-- **Integrality of the Ooguri–Vafa BPS numbers of links (Liu–Peng).** For every link and every
tuple `B` of partitions, not all empty, the rational numbers `N_(B; g, Q)` of the expansion
`P_B = ∑ N_(B; g, Q) z^(2g-2) t^Q` are defined, and every one of them is an integer.

Catalogue: qt-thm-w-integrality-of-oogurivafa-bps-numbers-of-links-l

Convention: `N (g, j)` is `N_(B; g, j/2)`; links have at least one component and lie in `ℝ³`.
First proved or stated (we believe): Liu, Peng (2007), Proof of the Labastida-Marino-Ooguri-Vafa Conjecture. -/
theorem bpsNumbers_integral {k : ℕ} (hk : 0 < k)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    ∃ W f P : (Fin k → YoungDiagram) → AQField,
      IsColouredHomfly L W ∧ IsFreeEnergyFamily W f ∧ IsBPSFamily f P ∧
      (∀ W' f' P', IsColouredHomfly L W' → IsFreeEnergyFamily W' f' → IsBPSFamily f' P' →
        W' = W ∧ f' = f ∧ P' = P) ∧
      ∀ B : Fin k → YoungDiagram, B ≠ (fun _ => ⊥) →
        ∃ N : ℕ × ℤ →₀ ℚ, IsBPSNumbers (P B) N ∧ (∀ N', IsBPSNumbers (P B) N' → N' = N) ∧
          ∀ (g : ℕ) (j : ℤ), ∃ n : ℤ, N (g, j) = n := by
  sorry

/-- **The genus expansion of the BPS functions is finite (Liu–Peng).** For every link and every
tuple `B` of partitions, not all empty, `P_B` is `∑ N_(B; g, Q) z^(2g-2) t^Q` for exactly one
family of rational numbers `N_(B; g, Q)` with finitely many nonzero members; in particular, for
each `Q` they vanish for large `g`.

Catalogue: qt-thm-w-lmov-conjecture-for-links-the-genus-expansion-of

Convention: `N (g, j)` is `N_(B; g, j/2)`; links have at least one component and lie in `ℝ³`.
First proved or stated (we believe): Liu, Peng (2007), Proof of the Labastida-Marino-Ooguri-Vafa Conjecture. -/
theorem genusExpansion_finite {k : ℕ} (hk : 0 < k)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    ∃ W f P : (Fin k → YoungDiagram) → AQField,
      IsColouredHomfly L W ∧ IsFreeEnergyFamily W f ∧ IsBPSFamily f P ∧
      (∀ W' f' P', IsColouredHomfly L W' → IsFreeEnergyFamily W' f' → IsBPSFamily f' P' →
        W' = W ∧ f' = f ∧ P' = P) ∧
      ∀ B : Fin k → YoungDiagram, B ≠ (fun _ => ⊥) →
        ∃ N : ℕ × ℤ →₀ ℚ, IsBPSNumbers (P B) N ∧ (∀ N', IsBPSNumbers (P B) N' → N' = N) ∧
          ∀ j : ℤ, ∀ᶠ g : ℕ in Filter.atTop, N (g, j) = 0 := by
  sorry

end LMOV
