/-
Statement: universal projectors are unique up to homotopy.
-/
import Canon.Khovanov.JonesWenzlProjector.Projector
import Canon.Khovanov.JonesWenzlProjector.TurnbackRange

/-!
# Uniqueness of categorified projectors

The complexes are over Bar-Natan's category of crossingless `(n, n)`-tangles with integer
coefficients; their differentials lower the degree.
-/

open CategoryTheory

namespace BarNatan

/-- **Uniqueness of the categorified Jones–Wenzl projector** (Cooper–Krushkal).  Let `n ≥ 1`.  The
complexes are chain complexes over the formal direct sums of shifted crossingless `(n, n)`-tangles
and dotted cobordisms of degree `0` with integer coefficients.

* Any two universal projectors are chain homotopy equivalent.  More is claimed than in the source:
  turnbacks of any shift are allowed, also beside the identity in degree `0`.  No universal
  projector is assumed to be idempotent.
* So each universal projector is homotopy equivalent to the projector `Pₙ`.
* `Pₙ` is homotopy equivalent to an idempotent universal projector of the form `1_n → ⋯`, whose
  turnbacks lie in negative degrees and have positive quantum shifts.

Catalogue: qt-thm-w-uniqueness-up-to-homotopy-of-the-categorified-jo
First proved or stated (we believe): Cooper, Krushkal (2012), Categorification of the Jones–Wenzl projectors. -/
theorem universalProjector_unique (n : ℕ) (hn : 1 ≤ n) :
    (∀ C C' : ChainComplex (Mat_ (ShiftedDotted ℤ (n + n))) ℤ,
      IsUniversalProjector Set.univ C → IsUniversalProjector Set.univ C' →
        Nonempty (HomotopyEquiv C C')) ∧
    (∀ C : ChainComplex (Mat_ (ShiftedDotted ℤ (n + n))) ℤ, IsUniversalProjector Set.univ C →
      Nonempty (HomotopyEquiv C (categorifiedProjector ℤ (Or.inr rfl) n))) ∧
    ∃ (P : ChainComplex (Mat_ (ShiftedDotted ℤ (n + n))) ℤ) (hP : boundedAbove P),
      IsUniversalProjector {x | x.1 < 0 ∧ 0 < x.2} P ∧
      Nonempty (HomotopyEquiv (stackComplex (Or.inr rfl) P P hP hP) P) ∧
      Nonempty (HomotopyEquiv (categorifiedProjector ℤ (Or.inr rfl) n) P) :=
  sorry

end BarNatan
