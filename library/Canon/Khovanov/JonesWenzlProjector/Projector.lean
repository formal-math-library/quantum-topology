/-
The categorified Jones–Wenzl projector on a number of strands.
-/
import Canon.Khovanov.JonesWenzlProjector.UniversalProjector
import Canon.Lemmas.BarNatan.JonesWenzl.BarComplex

/-!
# The categorified Jones–Wenzl projector

Over every commutative ring, on every number of strands and for differentials of either direction
a categorified projector exists, and any two are homotopy equivalent.  Constructions that put the
projector into a diagram use the one fixed here.

## Main definitions

* `BarNatan.categorifiedProjector`: a categorified projector on `n` strands.

## Main results

* `BarNatan.exists_isCategorifiedProjector`: a categorified projector exists.
* `BarNatan.isCategorifiedProjector_categorifiedProjector`: the one fixed here is one.
-/

open CategoryTheory

namespace BarNatan

variable (R : Type) [CommRing R] {c : ComplexShape ℤ} (hc : StepsByOne c) (n : ℕ)

/-- On every number of strands there is a categorified projector, with differentials that rise and
with differentials that fall. -/
theorem exists_isCategorifiedProjector :
    ∃ P : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c, IsCategorifiedProjector hc P := by
  rcases hc with rfl | rfl
  · obtain ⟨P, hP, -⟩ := exists_isCategorifiedProjector_cochain R n
    exact ⟨P, hP⟩
  · obtain ⟨P, hP, -⟩ := exists_isCategorifiedProjector_chain R n
    exact ⟨P, hP⟩

/-- **The categorified Jones–Wenzl projector** `Pₙ` on `n` strands: one of the categorified
projectors on `n` strands with differentials of the direction of `c`.  They form one class up to
homotopy equivalence.

Convention: the axioms fix `Pₙ` up to homotopy equivalence, and one complex with them is chosen. Falling differentials give Cooper–Krushkal's projector with degrees negated, rising ones its mirror image, Rozansky's; `n = 0` is allowed. Two dots on one component give zero, as in Bar-Natan's category, so the source's parameter `α` is `0`; the coefficients may be any commutative ring.

See more: cooper-krushkal-categorification-jones-wenzl-projectors p.11
See more: cooper-krushkal-categorification-jones-wenzl-projectors p.12 -/
noncomputable def categorifiedProjector : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c :=
  (exists_isCategorifiedProjector R hc n).choose

/-- The projector satisfies the axioms. -/
theorem isCategorifiedProjector_categorifiedProjector :
    IsCategorifiedProjector hc (categorifiedProjector R hc n) :=
  (exists_isCategorifiedProjector R hc n).choose_spec

/-- The projector is bounded above. -/
theorem boundedAbove_categorifiedProjector : boundedAbove (categorifiedProjector R hc n) :=
  (isCategorifiedProjector_categorifiedProjector R hc n).boundedAbove

end BarNatan
