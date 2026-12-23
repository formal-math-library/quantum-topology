/-
Complexes of finite type over shifted crossingless tangles and their classes in the
Temperley–Lieb algebra over Laurent series.
-/
import Canon.Khovanov.JonesWenzlProjector.Stacking
import Canon.TemperleyLieb.JonesWenzl
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Ring.NegOnePow

/-!
# Decategorification of complexes of crossingless tangles

A complex whose terms are formal sums of shifted crossingless `(n, n)`-tangles has a class in the
Temperley–Lieb algebra with coefficients in the Laurent series in `q`, provided it has only
finitely many summands below every bound on the low degree.  A tangle `D` with `c` circles and
shift `k` has class `q ^ k * (q + q⁻¹) ^ c` times the diagram `D°` without its circles.

## Main definitions

* `BarNatan.IsFiniteType`: a complex, bounded above, has finitely many summands of low degree
  below each bound.
* `BarNatan.loopSeries`: the value `q + q⁻¹` of a circle.
* `BarNatan.eulerClass`: the class of a complex of finite type.
* `BarNatan.laurentExpand`: the Temperley–Lieb algebra over rational functions mapped into the
  one over Laurent series.
-/

open CategoryTheory
open scoped LaurentSeries

namespace BarNatan

variable {R : Type} [CommRing R]

/-- The low degree `k - c(D)` of `D{k}`: the shift less the number of circles, which is the least
power of `q` in the class of `D{k}`. -/
def ShiftedDotted.lowDegree {k : ℕ} (X : ShiftedDotted R k) : ℤ :=
  X.shift - X.smoothing.loopCount

variable {c : ComplexShape ℤ} {k : ℕ}

/-- A complex, indexed by the integers, of formal direct sums of shifted smoothings has **finite
type** when it is bounded above and, for every bound `N`, only finitely many of its summands,
counted over all degrees with multiplicity, have low degree below `N`, the low degree of `D{k}`
being `k` less the number of circles of `D`.  Bounded complexes have finite type; for a complex
bounded above without circles the second condition says that the least shift in the degree `-i`
tends to infinity with `i`, which is what makes the sum of the class converge.

See more: rozansky-infinite-torus-braid p.6
Convention: the source's objects have no circles; with circles the shift is lowered by their number, the least power of `q` in the class. -/
def IsFiniteType (P : HomologicalComplex (Mat_ (ShiftedDotted R k)) c) : Prop :=
  boundedAbove P ∧ ∀ N : ℤ, {x : Σ p, (P.X p).ι | ((P.X x.1).X x.2).lowDegree < N}.Finite

/-- The **value of a circle**, the Laurent series `q + q⁻¹`, the loop value of the
Temperley–Lieb algebras in which complexes have their classes.

See more: cooper-krushkal-categorification-jones-wenzl-projectors p.5 -/
noncomputable def loopSeries : ℚ⸨X⸩ := HahnSeries.single 1 1 + HahnSeries.single (-1) 1

/-- The series `q ^ k * (q + q⁻¹) ^ c` of a shifted smoothing with shift `k` and `c` circles. -/
noncomputable def ShiftedDotted.series (X : ShiftedDotted R k) : ℚ⸨X⸩ :=
  HahnSeries.single X.shift 1 * loopSeries ^ X.smoothing.loopCount

/-- Multiplying by a power of a circle lowers the least power of `q` by at most one each time. -/
theorem coeff_mul_loopSeries_pow (l : ℕ) (s m : ℤ) (h : m < s - l) :
    (HahnSeries.single s (1 : ℚ) * loopSeries ^ l).coeff m = 0 := by
  induction l generalizing m with
  | zero =>
    rw [pow_zero, mul_one, HahnSeries.coeff_single_of_ne]
    simp only [Nat.cast_zero] at h
    omega
  | succ l ih =>
    push_cast at h
    rw [pow_succ, ← mul_assoc, loopSeries, mul_add, HahnSeries.coeff_add]
    conv_lhs =>
      congr
      · rw [show m = m - 1 + 1 by ring, HahnSeries.coeff_mul_single_add]
      · rw [show m = m + 1 + -1 by ring, HahnSeries.coeff_mul_single_add]
    have h1 := ih (m - 1) (by omega)
    have h2 := ih (m + 1) (by omega)
    rw [loopSeries] at h1 h2
    rw [h1, h2]
    simp

/-- The class of a shifted smoothing has no power of `q` below its low degree. -/
theorem ShiftedDotted.coeff_series_eq_zero (X : ShiftedDotted R k) {m : ℤ}
    (h : m < X.lowDegree) : X.series.coeff m = 0 :=
  coeff_mul_loopSeries_pow _ _ _ h

variable {n : ℕ}

/-- The coefficient of `q ^ m` at the diagram `E` in the class of a complex: the alternating sum,
over its summands with diagram `E` once the circles are removed, of the coefficients of `q ^ m`
in their series. -/
noncomputable def eulerCoeff (P : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c)
    (E : TemperleyLiebB.Diagram n n) (m : ℤ) : ℚ :=
  ∑ᶠ x : Σ p, (P.X p).ι, if ((P.X x.1).X x.2).smoothing.toDiagram = E
    then ((x.1.negOnePow : ℤ) : ℚ) * ((P.X x.1).X x.2).series.coeff m else 0

/-- In a complex of finite type the powers of `q` that occur are bounded below. -/
theorem bddBelow_support_eulerCoeff {P : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c}
    (hP : IsFiniteType P) (E : TemperleyLiebB.Diagram n n) :
    BddBelow (Function.support (eulerCoeff P E)) := by
  obtain ⟨B, hB⟩ := ((hP.2 0).image
    fun x : Σ p, (P.X p).ι => ((P.X x.1).X x.2).lowDegree).bddBelow
  refine ⟨min B 0, fun m hm => ?_⟩
  by_contra hcon
  rw [not_le, lt_min_iff] at hcon
  refine hm (finsum_eq_zero_of_forall_eq_zero fun x => ?_)
  have hx : m < ((P.X x.1).X x.2).lowDegree := by
    by_cases h : ((P.X x.1).X x.2).lowDegree < 0
    · exact hcon.1.trans_le (hB ⟨x, h, rfl⟩)
    · omega
  rw [ShiftedDotted.coeff_series_eq_zero _ hx, mul_zero, ite_self]

/-- The **class `[P]`** of a complex `P` of finite type of formal direct sums of shifted
crossingless `(n, n)`-tangles, in the Temperley–Lieb algebra over the Laurent series in `q` with
loop value `q + q⁻¹`: the sum over the degrees `i` of `(-1) ^ i` times the classes of the summands
in degree `i`, the class of `D{k}` being `q ^ k * (q + q⁻¹) ^ c` times the diagram `D°`, where `c`
is the number of circles of `D` and `D°` is `D` without them.  The sum converges coefficientwise:
at each power of `q` only the summands of low degree at most that power count, which are finite
in number.

See more: rozansky-infinite-torus-braid p.6
Convention: the source's parity grading is dropped, so a summand in degree `i` counts with the sign `(-1) ^ i` and a circle with `q + q⁻¹`, as for Cooper–Krushkal; the sum at each power of `q` is Mathlib's `finsum`, with finitely many non-zero terms by finite type; the coefficients are rational. -/
noncomputable def eulerClass (P : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c)
    (hP : IsFiniteType P) : TemperleyLiebB.TL ℚ⸨X⸩ loopSeries n :=
  ∑ E : TemperleyLiebB.Diagram n n,
    HahnSeries.ofSuppBddBelow (eulerCoeff P E) (bddBelow_support_eulerCoeff hP E) •
      TemperleyLiebB.TL.basis ℚ⸨X⸩ loopSeries n E

/-- An element of the Temperley–Lieb algebra over the rational functions in `q` with loop value
`q + q⁻¹`, regarded in the algebra over the Laurent series: every coefficient in the diagram basis
is replaced by its expansion as a Laurent series in `q`.

See more: rozansky-infinite-torus-braid p.4
See more: cooper-krushkal-categorification-jones-wenzl-projectors p.6 -/
noncomputable def laurentExpand
    (x : TemperleyLiebB.TL (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) n) :
    TemperleyLiebB.TL ℚ⸨X⸩ loopSeries n :=
  ∑ E : TemperleyLiebB.Diagram n n,
    (((TemperleyLiebB.TL.basis (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) n).repr x E : RatFunc ℚ) :
        ℚ⸨X⸩) •
      TemperleyLiebB.TL.basis ℚ⸨X⸩ loopSeries n E

end BarNatan
