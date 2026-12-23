/-
Universal projectors whose turnbacks lie in a given range.
-/
import Canon.Khovanov.JonesWenzlProjector.UniversalProjector

/-!
# Universal projectors with turnbacks in a given range

A universal projector on `n` strands contains the identity tangle once, without shift and in degree
`0`, and is contractible under turnbacks.  All its other summands have turnbacks, and definitions in
use differ only in the homological degrees and quantum shifts that these may have.  Here the pairs
of degree and shift that are allowed are a parameter.  The dotted cobordisms satisfy Bar-Natan's
relations, in which two dots on a component give `0`; this is the case `α = 0` of Cooper and
Krushkal.

## Main definitions

* `BarNatan.IsUniversalProjector`: a complex is a universal projector with turnbacks in a range.
-/

open CategoryTheory

namespace BarNatan

variable {R : Type} [CommRing R] {n : ℕ}

/-- A chain complex `C` of formal direct sums of shifted crossingless `(n, n)`-tangles is a
**universal projector** on `n` strands, with turnbacks in the range `T`, when

* `C` is zero in positive degrees, so that it has the form `C₀ → C₋₁ → C₋₂ → ⋯`;
* one summand of the whole complex is the identity tangle with shift `0`, in degree `0`, and every
  other summand has a turnback, in a degree `k` and with a shift `j` such that `(k, j)` is in `T`;
* caps put on top of `C` and cups put below make it contractible.

For turnbacks in negative degrees without negative shifts these are the projectors of Cooper and
Krushkal (`BarNatan.isUniversalProjector_iff_isCategorifiedProjector`), and for every `T` each is
homotopy equivalent to one of them (`BarNatan.IsUniversalProjector.exists_isCategorifiedProjector`).

Convention: degrees are negated. The source's definition, with `P₀ ≅ 1` and `deg_q ≥ 0`, is the case `T = {(k, j) | k < 0 ∧ 0 ≤ j}`. If `T` is everything, turnbacks of any shift are allowed, also beside the identity in degree `0`. For any `T` each is homotopy equivalent to one of the source's.

See more: cooper-krushkal-categorification-jones-wenzl-projectors p.11 -/
structure IsUniversalProjector (T : Set (ℤ × ℤ))
    (C : ChainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ) : Prop where
  /-- The complex is zero in positive degrees. -/
  isZero_of_pos : ∀ p : ℤ, 0 < p → Limits.IsZero (C.X p)
  /-- The unshifted identity tangle is a summand in degree `0`, and every other summand of the
  complex has a turnback and an allowed pair of degree and shift. -/
  exists_identity : ∃ x : Σ p, (C.X p).ι,
    x.1 = 0 ∧ ((C.X x.1).X x.2).shift = 0 ∧ IsIdentityTangle ((C.X x.1).X x.2) ∧
      ∀ y : Σ p, (C.X p).ι, y ≠ x →
        IsTurnbackTangle ((C.X y.1).X y.2) ∧ (y.1, ((C.X y.1).X y.2).shift) ∈ T
  /-- Caps on top and cups below make the complex contractible. -/
  isContractibleUnderTurnbacks : IsContractibleUnderTurnbacks (Or.inr rfl) C ⟨0, isZero_of_pos⟩

/-- A universal projector is bounded above. -/
theorem IsUniversalProjector.boundedAbove {T : Set (ℤ × ℤ)}
    {C : ChainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ} (hC : IsUniversalProjector T C) :
    boundedAbove C :=
  ⟨0, hC.isZero_of_pos⟩

end BarNatan
