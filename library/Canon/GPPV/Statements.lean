import Canon.GPPV.BlowUp
import Canon.GPPV.QFunction
import Canon.GPPV.SurgerySum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The q-series of negative definite plumbings: statements

Integrality and convergence of the series `Ẑ_b` of Gukov, Pei, Putrov and Vafa, and their invariance
under blow-ups.

Throughout, the series of the label `b`, whose lattice vector `ℓ` in the class of `b` comes with
the coefficient of `z^{-ℓ}`, is `Plumbing.Graph.zhatCoeff` at `-b`, which pairs the vector `-ℓ`
with the coefficient of `z^{-ℓ}`; the exponent is even in `ℓ`.
-/

open Filter
open scoped Topology

namespace Plumbing.Graph

/-- **Integrality and convergence of `Ẑ_b`** (Gukov–Pei–Putrov–Vafa).  For a negative definite
plumbing tree only finitely many vectors of a class of labels give one power of `q`, the series
depends only on the class, and there is an integer `c ≥ 0` such that every label `b` has a
rational `Δ` and integers `a_n` with `Ẑ_b = 2^{-c} q^Δ ∑ a_n q^n`, where `∑ a_n q^n` converges
for every complex `q` of norm less than one.

Catalogue: qt-thm-w-integrality-and-convergence-of-the-gppv-series-z
Convention: the formal series is given by its coefficient at each rational power of `q`; a series convergent on the whole open disc converges absolutely there, so convergence is summability.
First proved or stated (we believe): Gukov, Pei, Putrov, Vafa (2017), BPS spectra and 3-manifold invariants. -/
theorem exists_twoPow_mul_zhatCoeff_eq_powerSeries {s : ℕ} (Γ : Graph s)
    (htree : Γ.graph.IsTree) (hneg : Γ.IsNegativeDefinite) :
    (∀ b, Γ.IsSpinCLabel b → ∀ x : ℚ, {l : Fin s → ℤ | Γ.SameSpinCLabel b l ∧
      -dotProduct (fun v => (l v : ℚ))
        ((Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹.mulVec fun v => (l v : ℚ)) / 4 = x}.Finite) ∧
    (∀ b b', Γ.IsSpinCLabel b → Γ.SameSpinCLabel b b' →
      ∀ e : ℚ, Γ.zhatCoeff (-b) e = Γ.zhatCoeff (-b') e) ∧
    ∃ c : ℕ, ∀ b, Γ.IsSpinCLabel b → ∃ (Δ : ℚ) (a : ℕ → ℤ),
      (∀ n : ℕ, Γ.zhatCoeff (-b) (Δ + n) = (a n : ℚ) / 2 ^ c) ∧
      (∀ e : ℚ, (∀ n : ℕ, e ≠ Δ + n) → Γ.zhatCoeff (-b) e = 0) ∧
      ∀ q : ℂ, ‖q‖ < 1 → Summable fun n => (a n : ℂ) * q ^ n :=
  sorry

/-- **Invariance of `Ẑ_b` under negative definite blow-ups.**  A blow-up `Γ'` of a negative
definite plumbing tree `Γ` is again one; every label `b` of `Γ` has a label `b'` of `Γ'` of the
same spinᶜ structure, unique up to the equivalence of labels, and `Ẑ_{b'}(Γ') = Ẑ_b(Γ)`.
Consequently the series is unchanged along every finite chain of blow-ups and blow-downs through
negative definite trees.

Catalogue: qt-thm-w-invariance-of-the-plumbing-q-series-z-b-under-ne
Convention: spinᶜ structures of the boundary are the classes of characteristic vectors; being an invariant of the manifold with its spinᶜ structure is read as invariance along these chains.
First proved or stated (we believe): Gukov, Pei, Putrov, Vafa (2017), BPS spectra and 3-manifold invariants [original statement]; Gukov, Manolescu (2019), A two-variable series for knot complements [first written proof]. -/
theorem zhatCoeff_eq_of_isBlowUp :
    (∀ (s : ℕ) (Γ : Graph s) (Γ' : Graph (s + 1)), Γ.graph.IsTree → Γ.IsNegativeDefinite →
      Γ.IsBlowUp Γ' →
      Γ'.graph.IsTree ∧ Γ'.IsNegativeDefinite ∧
      ∀ b, Γ.IsSpinCLabel b →
        (∃ b', Γ.IsBlowUpLabel Γ' b b') ∧
        ∀ b', Γ.IsBlowUpLabel Γ' b b' →
          (∀ b'', Γ.IsBlowUpLabel Γ' b b'' → Γ'.SameSpinCLabel b' b'') ∧
          ∀ e : ℚ, Γ'.zhatCoeff (-b') e = Γ.zhatCoeff (-b) e) ∧
    ∀ (s t : ℕ) (Γ : Graph s) (Γ' : Graph t) (b : Fin s → ℤ) (b' : Fin t → ℤ),
      BlowUpEquivalent Γ b Γ' b' → ∀ e : ℚ, Γ'.zhatCoeff (-b') e = Γ.zhatCoeff (-b) e :=
  sorry

end Plumbing.Graph
