/-
Statement: existence of a categorified Jones–Wenzl projector with the class of the Jones–Wenzl
projector.
-/
import Canon.Khovanov.JonesWenzlProjector.Decategorification
import Canon.Khovanov.JonesWenzlProjector.UniversalProjector

/-!
# Existence of a categorified Jones–Wenzl projector

The complexes are over Bar-Natan's category of crossingless `(n, n)`-tangles with rational
coefficients; their differentials lower the degree.
-/

open CategoryTheory

namespace BarNatan

/-- **Existence of a categorified Jones–Wenzl projector** (Rozansky).  Let `n ≥ 1`.  There is a
chain complex `P` over the formal direct sums of shifted crossingless `(n, n)`-tangles and dotted
cobordisms of degree `0` with rational coefficients, modulo the local relations, which is bounded
above and of finite type and such that `P ⊗ P` is homotopy equivalent to `P`, caps above and cups
below `P` give contractible complexes, and so does a turnback `e_i` stacked above or below, and
the class of `P` in the Temperley–Lieb
algebra over the Laurent series in `q` is the Laurent expansion of the Jones–Wenzl projector, the
only Jones–Wenzl idempotent over the rational functions in `q` with loop value `q + q⁻¹`.  The
turnbacks are numbered from `0`.

Catalogue: qt-thm-w-existence-of-a-categorified-joneswenzl-projector
First proved or stated (we believe): Rozansky (2014), An infinite torus braid yields a categorified Jones–Wenzl projector (first complete proof for all n); Cooper, Krushkal (2012), Categorification of the Jones–Wenzl projectors (different construction). -/
theorem exists_categorified_jonesWenzl (n : ℕ) (hn : 1 ≤ n) :
    ∃ (P : ChainComplex (Mat_ (ShiftedDotted ℚ (n + n))) ℤ) (hP : boundedAbove P)
      (hfin : IsFiniteType P),
      Nonempty (HomotopyEquiv (stackComplex (Or.inr rfl) P P hP hP) P) ∧
      IsContractibleUnderTurnbacks (Or.inr rfl) P hP ∧
      (∀ (i : ℕ) (h : i + 1 < n),
        IsContractibleComplex
            (stackComplex (Or.inr rfl) (turnbackComplex ℚ _ i h) P
              (boundedAbove_turnbackComplex _ i h) hP) ∧
          IsContractibleComplex
            (stackComplex (Or.inr rfl) P (turnbackComplex ℚ _ i h) hP
              (boundedAbove_turnbackComplex _ i h))) ∧
      ∃ p : TemperleyLiebB.TL (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) n,
        TemperleyLiebB.IsJonesWenzlIdempotent p ∧
        (∀ p' : TemperleyLiebB.TL (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) n,
          TemperleyLiebB.IsJonesWenzlIdempotent p' → p' = p) ∧
        eulerClass P hfin = laurentExpand p :=
  sorry

end BarNatan
