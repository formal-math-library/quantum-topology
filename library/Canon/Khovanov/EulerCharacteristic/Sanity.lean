/-
Tests of the graded Euler characteristic and of the Khovanov polynomial.
-/
import Canon.Khovanov.EulerCharacteristic
import Canon.Algebra.GradedEulerChar
import Canon.Diagram.Witnesses.Standard
import Canon.Khovanov.Homology.Sanity
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Khovanov.HomologyEuler
import Canon.Lemmas.LinkPoly.JonesLink
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum.Basic

/-!
# Tests of the graded Euler characteristic and of the Khovanov polynomial

* What the two polynomials are: only finitely many homology groups are nonzero, so both sums are
  finite; the coefficient of `q ^ j` in the graded Euler characteristic is the Euler characteristic
  of Mathlib of the groups of degree `j`; the coefficient of `t ^ i * q ^ j` in the Khovanov
  polynomial is the dimension of `H^{i,j}`, and it is zero outside the heights of the cube; the
  graded Euler characteristic is the general one of a bigraded family of modules.
* How they are related and computed: the Khovanov polynomial at `t = -1` is the graded Euler
  characteristic; both are the polynomials of the homology of the bracket times the monomial of
  the shifts by the numbers of positive and negative crossings; for a planar diagram the graded
  Euler characteristic is the alternating sum of the graded dimensions of the chain groups, it is
  the unnormalized Jones polynomial, and it does not depend on the field.
* Values of the graded Euler characteristic: the empty diagram, the circle, two circles, the two
  diagrams of the unknot with one crossing, the Hopf link with both orientations and the two
  trefoils.
* Values of the Khovanov polynomial: the empty diagram and the circle; the two diagrams of the
  unknot with one crossing, which have the polynomial `q + q⁻¹` of the circle; the Hopf link,
  `1 + q ^ 2 + t ^ 2 * q ^ 4 + t ^ 2 * q ^ 6`, and the same link with the other orientation; the
  coefficient `1` of `t ^ 3 * q ^ 9` for the right-handed trefoil.  They are computed from the
  list of the heights and degrees of the enhanced states and from the ranks of the differential.
* The trefoil in full: on Bar-Natan's diagram of the right-handed trefoil the Khovanov polynomial
  is `q + q ^ 3 + t ^ 2 * q ^ 5 + t ^ 3 * q ^ 9` over every field in which `2 ≠ 0`, and over the
  field with two elements it has the two further terms `t ^ 2 * q ^ 7` and `t ^ 3 * q ^ 7`.
* What they tell apart: the trefoils from each other and from the unknot; the Khovanov polynomial
  of the trefoil is not carried by the height `0`.
* The link: the graded Euler characteristic is the same for all diagrams of isotopic oriented
  links.
-/

namespace KhovanovB

namespace EulerCharacteristicSanity

open Diagram LaurentPolynomial Module

variable (F : Type*) [Field F]

/-! ### Finite sums and coefficients -/

/-- Only finitely many Khovanov homology groups of a diagram have a nonzero dimension, so the two
sums are finite sums and no default value is taken. -/
theorem finite_support_finrank (D : PD) (o : D.Orientation) :
    (Function.support fun p : ℤ × ℤ => finrank F (homology F D o p.1 p.2)).Finite :=
  finite_support_finrank_homology F o

/-- The coefficient of `q ^ j` in the graded Euler characteristic is the alternating sum, over
the heights `i`, of the dimensions of the groups `H^{i,j}`. -/
theorem coeff_gradedEulerChar (D : PD) (o : D.Orientation) (j : ℤ) :
    (gradedEulerChar F D o).coeff j =
      ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (finrank F (homology F D o i j) : ℤ) := by
  refine PoincareSeries.coeff_finsum_smul_T
    (fun p => (p.1.negOnePow : ℤ) * (finrank F (homology F D o p.1 p.2) : ℤ)) ?_ j
  refine (finite_support_finrank F D o).subset fun p hp => ?_
  rw [Function.mem_support] at hp ⊢
  intro h0
  exact hp (by rw [h0, Nat.cast_zero, mul_zero])

/-- Link with Mathlib: the coefficient of `q ^ j` in the graded Euler characteristic is the Euler
characteristic `GradedObject.eulerChar` of the groups of degree `j`, graded by the height. -/
theorem coeff_gradedEulerChar_eq_eulerChar (D : PD) (o : D.Orientation) (j : ℤ) :
    (gradedEulerChar F D o).coeff j =
      GradedObject.eulerChar (ComplexShape.up ℤ)
        fun i : ℤ => ModuleCat.of F (homology F D o i j) :=
  coeff_gradedEulerChar F D o j

/-- Link with the general notion: the graded Euler characteristic of Khovanov homology is
`Module.gradedEulerChar` of the family of the Khovanov homology groups. -/
theorem gradedEulerChar_eq_module (D : PD) (o : D.Orientation) :
    gradedEulerChar F D o = Module.gradedEulerChar F fun i j => homology F D o i j := by
  unfold gradedEulerChar Module.gradedEulerChar
  refine finsum_congr fun p => ?_
  rw [LaurentPolynomial.T, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- The coefficient of `t ^ i * q ^ j` in the Khovanov polynomial is the dimension of
`H^{i,j}`. -/
theorem coeff_khovanovPolynomial (D : PD) (o : D.Orientation) (i j : ℤ) :
    ((khovanovPolynomial F D o).coeff i).coeff j = (finrank F (homology F D o i j) : ℤ) :=
  PoincareSeries.coeff_coeff_finsum (fun p => finrank F (homology F D o p.1 p.2))
    (finite_support_finrank F D o) i j

/-- The powers of `t` in the Khovanov polynomial of an oriented diagram with `n₊` positive and
`n₋` negative crossings lie between `-n₋` and `n₊`, the heights of the cube of smoothings. -/
theorem coeff_khovanovPolynomial_of_height (D : PD) (o : D.Orientation) (i : ℤ)
    (h : i < -((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) ∨
      ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) < i) :
    (khovanovPolynomial F D o).coeff i = 0 := by
  refine LaurentPolynomial.ext fun j => ?_
  rw [coeff_khovanovPolynomial, finrank_homology_eq_zero_of_height F o i j h]
  rfl

/-- The Khovanov polynomial is the finite sum of the terms `dim H^{i,j} * t ^ i * q ^ j` over any
finite set of bidegrees outside of which the homology groups are zero. -/
theorem khovanovPolynomial_eq_sum (D : PD) (o : D.Orientation) (s : Finset (ℤ × ℤ))
    (hs : ∀ p ∉ s, finrank F (homology F D o p.1 p.2) = 0) :
    khovanovPolynomial F D o = ∑ p ∈ s, finrank F (homology F D o p.1 p.2) •
      (C (T p.2 : ℤ[T;T⁻¹]) * T p.1 : (ℤ[T;T⁻¹])[T;T⁻¹]) := by
  refine finsum_eq_sum_of_support_subset _ fun p hp => ?_
  by_contra hps
  have hps' : p ∉ s := hps
  exact hp (by simp only [hs p hps', zero_smul])

/-! ### Relations -/

/-- Putting `-1` for `t` in the Khovanov polynomial gives the graded Euler characteristic, for
every diagram. -/
theorem eval₂_neg_one_khovanovPolynomial (D : PD) (o : D.Orientation) :
    eval₂ (RingHom.id ℤ[T;T⁻¹]) (-1) (khovanovPolynomial F D o) = gradedEulerChar F D o :=
  eval₂_neg_one_finsum_finrank_homology F o

/-- **The shifts.**  The Khovanov polynomial of an oriented diagram with `p` positive and `m`
negative crossings is `t ^ (-m) * q ^ (p - 2 * m)` times the Poincaré polynomial of the homology
of the bracket, which does not involve the orientation: the shift `[-n₋]` of the height and the
shift `{n₊ - 2 n₋}` of the degree multiply the graded dimensions by these powers. -/
theorem khovanovPolynomial_eq_shift (D : PD) (o : D.Orientation) (p m : ℕ)
    (hp : (Finset.univ.filter fun c => D.sign o c = 1).card = p)
    (hm : (Finset.univ.filter fun c => D.sign o c = -1).card = m) :
    khovanovPolynomial F D o = C (T ((p : ℤ) - 2 * m)) * T (-(m : ℤ)) *
      ∑ᶠ q : ℤ × ℤ, finrank F (bracketHomology F D q.1 q.2) •
        (C (T q.2 : ℤ[T;T⁻¹]) * T q.1 : (ℤ[T;T⁻¹])[T;T⁻¹]) := by
  subst hp hm
  have h := PoincareSeries.finsum_shift (fun q : ℤ × ℤ => finrank F (bracketHomology F D q.1 q.2))
    (finite_support_finrank_bracketHomology F D)
    ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)
    (-((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) +
      2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ))
  rw [neg_add, neg_neg, ← sub_eq_add_neg] at h
  rw [← h]
  exact finsum_congr fun q => congrArg (· • _) (finrank_homology F o q.1 q.2)

/-- The graded Euler characteristic of an oriented diagram with `p` positive and `m` negative
crossings is `(-1) ^ m * q ^ (p - 2 * m)` times the alternating sum of the graded dimensions of
the homology of the bracket. -/
theorem gradedEulerChar_eq_shift (D : PD) (o : D.Orientation) (p m : ℕ)
    (hp : (Finset.univ.filter fun c => D.sign o c = 1).card = p)
    (hm : (Finset.univ.filter fun c => D.sign o c = -1).card = m) :
    gradedEulerChar F D o = (-1) ^ m * T ((p : ℤ) - 2 * m) *
      ∑ᶠ q : ℤ × ℤ, ((q.1.negOnePow : ℤ) * (finrank F (bracketHomology F D q.1 q.2) : ℤ)) •
        (T q.2 : ℤ[T;T⁻¹]) := by
  subst hp hm
  have h := PoincareSeries.finsum_negOnePow_shift
    (fun q : ℤ × ℤ => finrank F (bracketHomology F D q.1 q.2))
    (finite_support_finrank_bracketHomology F D)
    ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)
    (-((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) +
      2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ))
  rw [neg_add, neg_neg, ← sub_eq_add_neg, Int.coe_negOnePow_natCast, zsmul_eq_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one] at h
  rw [← h]
  exact finsum_congr fun q => by
    show ((q.1.negOnePow : ℤ) * (finrank F (homology F D o q.1 q.2) : ℤ)) • (T q.2 : ℤ[T;T⁻¹]) = _
    rw [finrank_homology F o q.1 q.2]

/-- The other description of the source: for a planar diagram the graded Euler characteristic is
the alternating sum of the graded dimensions of the chain groups, that is the sum over the
enhanced states `x` of `(-1) ^ (height x - n₋) * q ^ (degree x + n₊ - 2 * n₋)`. -/
theorem gradedEulerChar_eq_sum_enhancedStates (D : PD) (hD : D.IsPlanar) (o : D.Orientation) :
    gradedEulerChar F D o = ∑ x : EnhancedState D,
      (((x.height - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)).negOnePow : ℤˣ) : ℤ) •
        (T (x.qDegree + ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) -
          2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)) : ℤ[T;T⁻¹]) := by
  unfold gradedEulerChar
  rw [finsum_negOnePow_finrank_homology F hD o, ← PlanarCube.sum_enhancedStates D _ _]
  refine (Fintype.sum_equiv (EnhancedState.equivSigma D) _ _ fun x => ?_).symm
  rw [height_equivSigma, qDegree_equivSigma]
  congr 2
  ring

/-- Every diagram is planar, so the graded Euler characteristic of an oriented diagram is the
alternating sum of the graded dimensions of its chain groups. -/
theorem gradedEulerChar_eq_sum_enhancedStates_diagram (D : PD) (o : D.Orientation) :
    gradedEulerChar F D o = ∑ x : EnhancedState D,
      (((x.height - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)).negOnePow : ℤˣ) : ℤ) •
        (T (x.qDegree + ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) -
          2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)) : ℤ[T;T⁻¹]) :=
  EulerCharacteristicSanity.gradedEulerChar_eq_sum_enhancedStates F D D.isPlanar o

/-- **Theorem 1 of the source in its own words.**  The graded Euler characteristic of the
Khovanov homology of a planar oriented diagram is its unnormalized Jones polynomial. -/
theorem gradedEulerChar_eq_unnormalizedJones (D : PD) (hD : D.IsPlanar) (o : D.Orientation) :
    gradedEulerChar F D o = LinkPoly.unnormalizedJones D o :=
  finsum_negOnePow_finrank_homology_eq_unnormalizedJones F hD o

/-- **Theorem 1 of the source for every diagram.**  Every diagram is planar, so the graded Euler
characteristic of the Khovanov homology of an oriented diagram is its unnormalized Jones
polynomial. -/
theorem gradedEulerChar_eq_unnormalizedJones_diagram (D : PD) (o : D.Orientation) :
    gradedEulerChar F D o = LinkPoly.unnormalizedJones D o :=
  EulerCharacteristicSanity.gradedEulerChar_eq_unnormalizedJones F D D.isPlanar o

/-- The graded Euler characteristic of a planar diagram does not depend on the field. -/
theorem gradedEulerChar_eq_of_fields (F' : Type*) [Field F'] (D : PD) (hD : D.IsPlanar)
    (o : D.Orientation) : gradedEulerChar F D o = gradedEulerChar F' D o :=
  (gradedEulerChar_eq_unnormalizedJones F D hD o).trans
    (gradedEulerChar_eq_unnormalizedJones F' D hD o).symm

/-- Every diagram is planar, so the graded Euler characteristic of an oriented diagram does not
depend on the field. -/
theorem gradedEulerChar_eq_of_fields_diagram (F' : Type*) [Field F'] (D : PD)
    (o : D.Orientation) : gradedEulerChar F D o = gradedEulerChar F' D o :=
  EulerCharacteristicSanity.gradedEulerChar_eq_of_fields F F' D D.isPlanar o

/-! ### Diagrams without crossings -/

/-- The circle: the graded Euler characteristic is `q + q⁻¹`. -/
theorem gradedEulerChar_unknot (o : Example.unknot.Orientation) :
    gradedEulerChar F Example.unknot o = T 1 + T (-1) := by
  refine (finsum_homology_of_crossingless_loop F rfl rfl o
    (fun p n => ((p.1.negOnePow : ℤ) * (n : ℤ)) • (T p.2 : ℤ[T;T⁻¹])) (fun p => by simp)).trans ?_
  simp

/-- The circle: the Khovanov polynomial is `q + q⁻¹`, without `t`. -/
theorem khovanovPolynomial_unknot (o : Example.unknot.Orientation) :
    khovanovPolynomial F Example.unknot o = C (T 1 + T (-1)) := by
  refine (finsum_homology_of_crossingless_loop F rfl rfl o
    (fun p n => n • (C (T p.2 : ℤ[T;T⁻¹]) * T p.1 : (ℤ[T;T⁻¹])[T;T⁻¹]))
    (fun p => by simp)).trans ?_
  simp

/-- The empty diagram: the graded Euler characteristic is `1`. -/
theorem gradedEulerChar_empty (o : Example.empty.Orientation) :
    gradedEulerChar F Example.empty o = 1 := by
  refine (finsum_homology_of_numComponents_eq_zero F
    (Example.empty.numComponents_eq_zero_iff.2 ⟨rfl, rfl⟩) o
    (fun p n => ((p.1.negOnePow : ℤ) * (n : ℤ)) • (T p.2 : ℤ[T;T⁻¹])) (fun p => by simp)).trans ?_
  simp

/-- The empty diagram: the Khovanov polynomial is `1`. -/
theorem khovanovPolynomial_empty (o : Example.empty.Orientation) :
    khovanovPolynomial F Example.empty o = 1 := by
  refine (finsum_homology_of_numComponents_eq_zero F
    (Example.empty.numComponents_eq_zero_iff.2 ⟨rfl, rfl⟩) o
    (fun p n => n • (C (T p.2 : ℤ[T;T⁻¹]) * T p.1 : (ℤ[T;T⁻¹])[T;T⁻¹]))
    (fun p => by simp)).trans ?_
  simp

/-! ### Diagrams with crossings -/

/-- The pairs (number of crossings smoothed by `1`, number of circles) of all states of a
diagram. -/
def profile (D : PD) : Multiset (ℕ × ℕ) :=
  Finset.univ.val.map fun s : D.State =>
    ((Finset.univ.filter fun c => s c = true).card, D.numCircles s)

/-- The graded Euler characteristic of a planar diagram with `p` positive and `m` negative
crossings from the list of its states: a state with `r` crossings smoothed by `1` and `k` circles
contributes `(-q) ^ r * (q + q⁻¹) ^ k`, and the sum is multiplied by
`(-1) ^ m * q ^ (p - 2 * m)`. -/
theorem gradedEulerChar_eq_profile (D : PD) (hD : D.IsPlanar) (o : D.Orientation) (p m : ℕ)
    (hp : (Finset.univ.filter fun c => D.sign o c = 1).card = p)
    (hm : (Finset.univ.filter fun c => D.sign o c = -1).card = m) :
    gradedEulerChar F D o = (-1) ^ m * T ((p : ℤ) - 2 * m) *
      ((profile D).map fun r : ℕ × ℕ =>
        (-T 1 : ℤ[T;T⁻¹]) ^ r.1 * (T 1 + T (-1)) ^ r.2).sum := by
  have hq : (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T 1 := IsUnit.unit_spec _
  have hq' : ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
    rw [Units.inv_eq_of_mul_eq_one_right]
    rw [IsUnit.unit_spec, ← T_add]
    simp
  rw [gradedEulerChar_eq_unnormalizedJones F D hD o]
  unfold LinkPoly.unnormalizedJones LinkPoly.unnormalizedJonesAt LinkPoly.qBracketAt
  rw [hp, hm, hq, hq', profile, Multiset.map_map, T_pow, T_pow, mul_assoc ((-1) ^ m), ← T_add]
  congr 3
  push_cast
  ring

/-- Every diagram is planar, so the graded Euler characteristic of every oriented diagram with `p`
positive and `m` negative crossings is computed from the list of its states as in
`gradedEulerChar_eq_profile`. -/
theorem gradedEulerChar_eq_profile_diagram (D : PD) (o : D.Orientation) (p m : ℕ)
    (hp : (Finset.univ.filter fun c => D.sign o c = 1).card = p)
    (hm : (Finset.univ.filter fun c => D.sign o c = -1).card = m) :
    gradedEulerChar F D o = (-1) ^ m * T ((p : ℤ) - 2 * m) *
      ((profile D).map fun r : ℕ × ℕ =>
        (-T 1 : ℤ[T;T⁻¹]) ^ r.1 * (T 1 + T (-1)) ^ r.2).sum :=
  EulerCharacteristicSanity.gradedEulerChar_eq_profile F D D.isPlanar o p m hp hm

/-- Two circles: one state, with two circles. -/
theorem profile_unlink_two : profile (Example.unlink 2) = {(0, 2)} := by decide

/-- The unknot with one positive crossing: the `0`-smoothing has two circles. -/
theorem profile_kink : profile Example.kink = {(0, 2), (1, 1)} := by decide

/-- The unknot with one negative crossing: the `1`-smoothing has two circles. -/
theorem profile_kinkNeg : profile Example.kinkNeg = {(0, 1), (1, 2)} := by decide

/-- The four states of the Hopf link diagram. -/
theorem profile_hopf : profile Example.hopf = {(0, 2), (1, 1), (1, 1), (2, 2)} := by decide

/-- The eight states of the diagram of the left-handed trefoil. -/
theorem profile_trefoilLeft : profile Example.trefoilLeft =
    {(0, 3), (1, 2), (1, 2), (1, 2), (2, 1), (2, 1), (2, 1), (3, 2)} := by decide

/-- The eight states of the diagram of the right-handed trefoil. -/
theorem profile_trefoilRight : profile Example.trefoilRight =
    {(0, 2), (1, 1), (1, 1), (1, 1), (2, 2), (2, 2), (2, 2), (3, 3)} := by decide

/-- Two circles: `(q + q⁻¹) ^ 2`, the square of the value of one circle. -/
theorem gradedEulerChar_unlink_two (o : (Example.unlink 2).Orientation) :
    gradedEulerChar F (Example.unlink 2) o = (T 1 + T (-1)) ^ 2 := by
  have : IsEmpty (Example.unlink 2).Crossing := inferInstanceAs (IsEmpty (Fin 0))
  rw [gradedEulerChar_eq_profile F _ (by decide) o 0 0
    (Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty _))
    (Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty _)), profile_unlink_two]
  simp

/-- The diagram of the unknot with one positive crossing has the graded Euler characteristic
`q + q⁻¹` of the circle. -/
theorem gradedEulerChar_kink :
    gradedEulerChar F Example.kink Example.kinkOrientation = T 1 + T (-1) := by
  rw [gradedEulerChar_eq_profile F _ (by decide) _ 1 0 (by decide) (by decide), profile_kink]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
    Multiset.sum_singleton]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-- The diagram of the unknot with one negative crossing has the graded Euler characteristic
`q + q⁻¹` of the circle. -/
theorem gradedEulerChar_kinkNeg :
    gradedEulerChar F Example.kinkNeg Example.kinkNegOrientation = T 1 + T (-1) := by
  rw [gradedEulerChar_eq_profile F _ (by decide) _ 0 1 (by decide) (by decide), profile_kinkNeg]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
    Multiset.sum_singleton]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-- The Hopf link with two positive crossings: `1 + q ^ 2 + q ^ 4 + q ^ 6`. -/
theorem gradedEulerChar_hopf :
    gradedEulerChar F Example.hopf Example.hopfOrientation = 1 + T 2 + T 4 + T 6 := by
  rw [gradedEulerChar_eq_profile F _ (by decide) _ 2 0 (by decide) (by decide), profile_hopf]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
    Multiset.sum_singleton]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-- The Hopf link with two negative crossings: `1 + q ^ (-2) + q ^ (-4) + q ^ (-6)`. -/
theorem gradedEulerChar_hopfNeg :
    gradedEulerChar F Example.hopf Example.hopfOrientationNeg =
      1 + T (-2) + T (-4) + T (-6) := by
  rw [gradedEulerChar_eq_profile F _ (by decide) _ 0 2 (by decide) (by decide), profile_hopf]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
    Multiset.sum_singleton]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-- The right-handed trefoil, with three positive crossings: `q + q ^ 3 + q ^ 5 - q ^ 9`, the
value computed in the source. -/
theorem gradedEulerChar_trefoilRight :
    gradedEulerChar F Example.trefoilRight Example.trefoilRightOrientation =
      T 1 + T 3 + T 5 - T 9 := by
  rw [gradedEulerChar_eq_profile F _ (by decide) _ 3 0 (by decide) (by decide),
    profile_trefoilRight]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
    Multiset.sum_singleton]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-- The left-handed trefoil, with three negative crossings:
`q ^ (-1) + q ^ (-3) + q ^ (-5) - q ^ (-9)`. -/
theorem gradedEulerChar_trefoilLeft :
    gradedEulerChar F Example.trefoilLeft Example.trefoilLeftOrientation =
      T (-1) + T (-3) + T (-5) - T (-9) := by
  rw [gradedEulerChar_eq_profile F _ (by decide) _ 0 3 (by decide) (by decide),
    profile_trefoilLeft]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
    Multiset.sum_singleton]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-! ### Khovanov polynomials of diagrams with crossings -/

/-- The heights and degrees of the six enhanced states of the diagram of the unknot with one
positive crossing: two circles at the height `0`, one circle at the height `1`. -/
theorem bidegrees_kink :
    (Finset.univ.val.map fun x : EnhancedState Example.kink => (x.height, x.qDegree)) =
      {(0, -2), (0, 0), (0, 0), (0, 2), (1, 0), (1, 2)} := by
  decide +kernel

/-- The diagram of the unknot with one positive crossing has the Khovanov polynomial `q + q⁻¹` of
the circle, as the invariance under the first Reidemeister move requires: the merging of the two
circles has rank one in the degrees `1` and `3`, which leaves `H^{0,-1}` and `H^{0,1}`. -/
theorem khovanovPolynomial_kink :
    khovanovPolynomial F Example.kink Example.kinkOrientation = C (T 1 + T (-1)) := by
  have key := finrank_homology_eq_count_sub_finrank_map F (D := Example.kink) (by decide)
    Example.kinkOrientation 1 0 (by decide) (by decide) _ bidegrees_kink
  have r00 := one_le_finrank_map_differential F (D := Example.kink) 0 0 (by decide +kernel)
  have r02 := one_le_finrank_map_differential F (D := Example.kink) 0 2 (by decide +kernel)
  have a1 := key (-1) (-1) (-1) (-2) (-2) rfl rfl rfl
  have a2 := key 0 (-1) 0 (-1) (-2) rfl rfl rfl
  have a3 := key 1 (-1) 1 0 (-2) rfl rfl rfl
  have b1 := key (-1) 1 (-1) (-2) 0 rfl rfl rfl
  have b2 := key 0 1 0 (-1) 0 rfl rfl rfl
  have b3 := key 1 1 1 0 0 rfl rfl rfl
  have c2 := key 0 3 0 (-1) 2 rfl rfl rfl
  have c3 := key 1 3 1 0 2 rfl rfl rfl
  norm_num [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
    at a1 a2 a3 b1 b2 b3 c2 c3
  have h1 : finrank F (homology F Example.kink Example.kinkOrientation 0 (-1)) = 1 := by omega
  have h2 : finrank F (homology F Example.kink Example.kinkOrientation 0 1) = 1 := by omega
  have h3 : finrank F (homology F Example.kink Example.kinkOrientation 1 1) = 0 := by omega
  have h4 : finrank F (homology F Example.kink Example.kinkOrientation 0 3) = 0 := by omega
  have h5 : finrank F (homology F Example.kink Example.kinkOrientation 1 3) = 0 := by omega
  rw [khovanovPolynomial_eq_sum F Example.kink Example.kinkOrientation
    {(0, -1), (0, 1), (1, 1), (0, 3), (1, 3)} ?hs]
  case hs =>
    rintro ⟨i, j⟩ hp
    have hk := key i j i (i - 1) (j - 1) (by norm_num) rfl (by norm_num)
    have hc : Multiset.count (i, j - 1)
        ({(0, -2), (0, 0), (0, 0), (0, 2), (1, 0), (1, 2)} : Multiset (ℤ × ℤ)) = 0 := by
      rw [Multiset.count_eq_zero]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hp
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, Prod.mk.injEq,
        not_or]
      omega
    rw [hc] at hk
    show finrank F (homology F Example.kink Example.kinkOrientation i j) = 0
    omega
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, h1, h2, h3, h4, h5]
  simp only [one_smul, zero_smul, add_zero, T_zero, mul_one, map_add]
  rw [add_comm]

/-- The heights and degrees of the six enhanced states of the diagram of the unknot with one
negative crossing: one circle at the height `0`, two circles at the height `1`. -/
theorem bidegrees_kinkNeg :
    (Finset.univ.val.map fun x : EnhancedState Example.kinkNeg => (x.height, x.qDegree)) =
      {(0, -1), (0, 1), (1, -1), (1, 1), (1, 1), (1, 3)} := by
  decide +kernel

/-- The diagram of the unknot with one negative crossing also has the Khovanov polynomial
`q + q⁻¹` of the circle: here the splitting of the circle has rank one in the degrees `-3` and
`-1`, and the shifts by the negative crossing put what is left at the height `0`. -/
theorem khovanovPolynomial_kinkNeg :
    khovanovPolynomial F Example.kinkNeg Example.kinkNegOrientation = C (T 1 + T (-1)) := by
  have key := finrank_homology_eq_count_sub_finrank_map F (D := Example.kinkNeg) (by decide)
    Example.kinkNegOrientation 0 1 (by decide) (by decide) _ bidegrees_kinkNeg
  have r0 := one_le_finrank_map_differential F (D := Example.kinkNeg) 0 (-1) (by decide +kernel)
  have r1 := one_le_finrank_map_differential F (D := Example.kinkNeg) 0 1 (by decide +kernel)
  have a1 := key (-1) (-3) 0 (-1) (-1) rfl rfl rfl
  have a2 := key 0 (-3) 1 0 (-1) rfl rfl rfl
  have b1 := key (-1) (-1) 0 (-1) 1 rfl rfl rfl
  have b2 := key 0 (-1) 1 0 1 rfl rfl rfl
  have b3 := key 1 (-1) 2 1 1 rfl rfl rfl
  have c1 := key (-1) 1 0 (-1) 3 rfl rfl rfl
  have c2 := key 0 1 1 0 3 rfl rfl rfl
  have c3 := key 1 1 2 1 3 rfl rfl rfl
  norm_num [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
    at a1 a2 b1 b2 b3 c1 c2 c3
  have h1 : finrank F (homology F Example.kinkNeg Example.kinkNegOrientation (-1) (-3)) = 0 := by
    omega
  have h2 : finrank F (homology F Example.kinkNeg Example.kinkNegOrientation 0 (-3)) = 0 := by
    omega
  have h3 : finrank F (homology F Example.kinkNeg Example.kinkNegOrientation (-1) (-1)) = 0 := by
    omega
  have h4 : finrank F (homology F Example.kinkNeg Example.kinkNegOrientation 0 (-1)) = 1 := by
    omega
  have h5 : finrank F (homology F Example.kinkNeg Example.kinkNegOrientation 0 1) = 1 := by
    omega
  rw [khovanovPolynomial_eq_sum F Example.kinkNeg Example.kinkNegOrientation
    {(-1, -3), (0, -3), (-1, -1), (0, -1), (0, 1)} ?hs]
  case hs =>
    rintro ⟨i, j⟩ hp
    have hk := key i j (i + 1) i (j + 2) (by norm_num) (by norm_num) (by norm_num)
    have hc : Multiset.count (i + 1, j + 2)
        ({(0, -1), (0, 1), (1, -1), (1, 1), (1, 1), (1, 3)} : Multiset (ℤ × ℤ)) = 0 := by
      rw [Multiset.count_eq_zero]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hp
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, Prod.mk.injEq,
        not_or]
      omega
    rw [hc] at hk
    show finrank F (homology F Example.kinkNeg Example.kinkNegOrientation i j) = 0
    omega
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, h1, h2, h3, h4, h5]
  simp only [one_smul, zero_smul, zero_add, T_zero, mul_one, map_add]
  rw [add_comm]

/-- The heights and degrees of the twelve enhanced states of the diagram of the Hopf link: two
circles at the heights `0` and `2`, one circle in each of the two states of height `1`. -/
theorem bidegrees_hopf :
    (Finset.univ.val.map fun x : EnhancedState Example.hopf => (x.height, x.qDegree)) =
      {(0, -2), (0, 0), (0, 0), (0, 2), (1, 0), (1, 0), (1, 2), (1, 2),
        (2, 0), (2, 2), (2, 2), (2, 4)} := by
  decide +kernel

/-- **The Khovanov polynomial of the Hopf link** with two positive crossings is
`1 + q ^ 2 + t ^ 2 * q ^ 4 + t ^ 2 * q ^ 6`, over every field.  In each of the degrees `2` and `4`
the two differentials have rank one, so of the five generators of that degree one survives, at
the height `0` in the degree `2` and at the height `2` in the degree `4`. -/
theorem khovanovPolynomial_hopf :
    khovanovPolynomial F Example.hopf Example.hopfOrientation =
      C (1 + T 2) + C (T 4 + T 6) * T 2 := by
  have key := finrank_homology_eq_count_sub_finrank_map F (D := Example.hopf) (by decide)
    Example.hopfOrientation 2 0 (by decide) (by decide) _ bidegrees_hopf
  have r00 := one_le_finrank_map_differential F (D := Example.hopf) 0 0 (by decide +kernel)
  have r10 := one_le_finrank_map_differential F (D := Example.hopf) 1 0 (by decide +kernel)
  have r02 := one_le_finrank_map_differential F (D := Example.hopf) 0 2 (by decide +kernel)
  have r12 := one_le_finrank_map_differential F (D := Example.hopf) 1 2 (by decide +kernel)
  have a1 := key (-1) 0 (-1) (-2) (-2) rfl rfl rfl
  have a2 := key 0 0 0 (-1) (-2) rfl rfl rfl
  have a3 := key 1 0 1 0 (-2) rfl rfl rfl
  have b1 := key (-1) 2 (-1) (-2) 0 rfl rfl rfl
  have b2 := key 0 2 0 (-1) 0 rfl rfl rfl
  have b3 := key 1 2 1 0 0 rfl rfl rfl
  have b4 := key 2 2 2 1 0 rfl rfl rfl
  have c2 := key 0 4 0 (-1) 2 rfl rfl rfl
  have c3 := key 1 4 1 0 2 rfl rfl rfl
  have c4 := key 2 4 2 1 2 rfl rfl rfl
  have c5 := key 3 4 3 2 2 rfl rfl rfl
  have d1 := key 1 6 1 0 4 rfl rfl rfl
  have d2 := key 2 6 2 1 4 rfl rfl rfl
  have d3 := key 3 6 3 2 4 rfl rfl rfl
  norm_num [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
    at a1 a2 a3 b1 b2 b3 b4 c2 c3 c4 c5 d1 d2 d3
  have h00 : finrank F (homology F Example.hopf Example.hopfOrientation 0 0) = 1 := by omega
  have h02 : finrank F (homology F Example.hopf Example.hopfOrientation 0 2) = 1 := by omega
  have h12 : finrank F (homology F Example.hopf Example.hopfOrientation 1 2) = 0 := by omega
  have h22 : finrank F (homology F Example.hopf Example.hopfOrientation 2 2) = 0 := by omega
  have h04 : finrank F (homology F Example.hopf Example.hopfOrientation 0 4) = 0 := by omega
  have h14 : finrank F (homology F Example.hopf Example.hopfOrientation 1 4) = 0 := by omega
  have h24 : finrank F (homology F Example.hopf Example.hopfOrientation 2 4) = 1 := by omega
  have h26 : finrank F (homology F Example.hopf Example.hopfOrientation 2 6) = 1 := by omega
  rw [khovanovPolynomial_eq_sum F Example.hopf Example.hopfOrientation
    {(0, 0), (0, 2), (1, 2), (2, 2), (0, 4), (1, 4), (2, 4), (2, 6)} ?hs]
  case hs =>
    rintro ⟨i, j⟩ hp
    have hk := key i j i (i - 1) (j - 2) (by norm_num) rfl (by norm_num)
    have hc : Multiset.count (i, j - 2) ({(0, -2), (0, 0), (0, 0), (0, 2), (1, 0), (1, 0), (1, 2),
        (1, 2), (2, 0), (2, 2), (2, 2), (2, 4)} : Multiset (ℤ × ℤ)) = 0 := by
      rw [Multiset.count_eq_zero]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hp
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, Prod.mk.injEq,
        not_or]
      omega
    rw [hc] at hk
    show finrank F (homology F Example.hopf Example.hopfOrientation i j) = 0
    omega
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, h00, h02, h12, h22, h04, h14, h24, h26]
  simp only [one_smul, zero_smul, zero_add, T_zero, mul_one, map_add, map_one]
  ring

/-- **The Khovanov polynomial of the Hopf link with the other orientation**, where both crossings
are negative: `1 + q ^ (-2) + t ^ (-2) * q ^ (-4) + t ^ (-2) * q ^ (-6)`, the polynomial for the
positive orientation times `t ^ (-2) * q ^ (-6)`, because the bracket is the same. -/
theorem khovanovPolynomial_hopfNeg :
    khovanovPolynomial F Example.hopf Example.hopfOrientationNeg =
      C (1 + T (-2)) + C (T (-4) + T (-6)) * T (-2) := by
  have h1 := khovanovPolynomial_eq_shift F Example.hopf Example.hopfOrientation 2 0 (by decide)
    (by decide)
  have h2 := khovanovPolynomial_eq_shift F Example.hopf Example.hopfOrientationNeg 0 2
    (by decide) (by decide)
  rw [khovanovPolynomial_hopf] at h1
  have mon : ∀ a b c d : ℤ, (C (T b) * T a : (ℤ[T;T⁻¹])[T;T⁻¹]) * (C (T d) * T c) =
      C (T (b + d)) * T (a + c) := fun a b c d => by
    rw [mul_mul_mul_comm, ← map_mul, ← T_add, ← T_add]
  norm_num at h1 h2
  generalize (∑ᶠ q : ℤ × ℤ, (finrank F (bracketHomology F Example.hopf q.1 q.2) :
    (ℤ[T;T⁻¹])[T;T⁻¹]) * (C (T q.2) * T q.1)) = B at h1 h2
  have hB : B = C (T (-2)) * T 0 * (C (T 2) * B) := by
    rw [T_zero, mul_one, ← mul_assoc, ← map_mul, ← T_add]
    norm_num
  have e : (1 + C (T 2) + (C (T 4) + C (T 6)) * T 2 : (ℤ[T;T⁻¹])[T;T⁻¹]) =
      C (T 0) * T 0 + C (T 2) * T 0 + C (T 4) * T 2 + C (T 6) * T 2 := by
    simp only [T_zero, map_one, mul_one, add_mul, add_assoc]
  rw [h2, hB, ← h1, e, ← mul_assoc, mon, mul_add, mul_add, mul_add, mon, mon, mon, mon]
  norm_num [add_mul]
  ring

/-- The right-handed trefoil has one enhanced state of height `3` and degree `9` and none of
height `2` or `4` and that degree, so `H^{3,9}` has dimension `1`: the coefficient of
`t ^ 3 * q ^ 9` in its Khovanov polynomial is `1`, at an odd power of `t`, where the graded Euler
characteristic has the coefficient `-1` of `q ^ 9`. -/
theorem coeff_khovanovPolynomial_trefoilRight :
    ((khovanovPolynomial F Example.trefoilRight Example.trefoilRightOrientation).coeff 3).coeff 9
        = 1 ∧
      (gradedEulerChar F Example.trefoilRight Example.trefoilRightOrientation).coeff 9 = -1 := by
  refine ⟨?_, ?_⟩
  · rw [coeff_khovanovPolynomial,
      finrank_homology_of_forall_ne F (by decide) _ 3 9 (by decide +kernel) (by decide +kernel),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel
  · rw [gradedEulerChar_trefoilRight]
    simp

/-- **The Khovanov polynomial of the right-handed trefoil**, computed on Bar-Natan's diagram
`X[1,5,2,4] X[5,3,6,2] X[3,1,4,6]` with its three positive crossings, over a field in which
`2 ≠ 0`, such as the rational numbers: `q + q ^ 3 + t ^ 2 * q ^ 5 + t ^ 3 * q ^ 9`. -/
theorem khovanovPolynomial_trefoil (K : Type) [Field K] (h2 : (2 : K) ≠ 0) :
    khovanovPolynomial K BasicSanity.trefoil HomologySanity.trefoilOrientation =
      C (T 1 + T 3) + C (T 5) * T 2 + C (T 9) * T 3 := by
  obtain ⟨⟨e01⟩, ⟨e03⟩, ⟨e25⟩, ⟨e39⟩⟩ := HomologySanity.homology_trefoil K
  have h01 := e01.finrank_eq
  have h03 := e03.finrank_eq
  have h25 := e25.finrank_eq
  have h39 := e39.finrank_eq
  rw [finrank_self] at h01 h03 h25 h39
  have hzero : ∀ p : ℤ × ℤ, p ∉ ({(0, 1), (0, 3), (2, 5), (3, 9)} : Finset (ℤ × ℤ)) →
      finrank K (homology K BasicSanity.trefoil HomologySanity.trefoilOrientation p.1 p.2) = 0 := by
    rintro ⟨i, j⟩ hp
    by_cases h37 : (i, j) = (3, 7)
    · obtain ⟨e37⟩ := HomologySanity.homology_trefoil_three_seven K
      have htop : Ideal.span {((2 : ℤ) : K)} = ⊤ :=
        Ideal.span_singleton_eq_top.2 (by simpa using h2.isUnit)
      have : Subsingleton (K ⧸ Ideal.span {((2 : ℤ) : K)}) := Ideal.Quotient.subsingleton_iff.2 htop
      rw [Prod.mk.injEq] at h37
      obtain ⟨rfl, rfl⟩ := h37
      rw [e37.finrank_eq]
      exact finrank_zero_of_subsingleton
    · have := HomologySanity.homology_trefoil_eq_zero K
        (fun x hx => (mul_eq_zero.1 hx).resolve_left h2) i j (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          tauto)
      exact finrank_zero_of_subsingleton
  rw [khovanovPolynomial_eq_sum K BasicSanity.trefoil HomologySanity.trefoilOrientation
    {(0, 1), (0, 3), (2, 5), (3, 9)} hzero,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, h01, h03, h25, h39]
  simp only [one_smul, T_zero, mul_one, map_add, add_assoc]

/-- **The Khovanov polynomial depends on the field.**  Over the field with two elements the
polynomial of the same diagram of the right-handed trefoil is
`q + q ^ 3 + t ^ 2 * (q ^ 5 + q ^ 7) + t ^ 3 * (q ^ 7 + q ^ 9)`: the summand `ℤ/2` of the integral
homology in the bidegree `(3, 7)` gives one dimension more at each of `(2, 7)` and `(3, 7)`. -/
theorem khovanovPolynomial_trefoil_zmod_two :
    khovanovPolynomial (ZMod 2) BasicSanity.trefoil HomologySanity.trefoilOrientation =
      C (T 1 + T 3) + C (T 5 + T 7) * T 2 + C (T 7 + T 9) * T 3 := by
  obtain ⟨⟨e01⟩, ⟨e03⟩, ⟨e25⟩, ⟨e39⟩⟩ := HomologySanity.homology_trefoil (ZMod 2)
  obtain ⟨⟨e27⟩, ⟨e37⟩⟩ := HomologySanity.homology_trefoil_zmod_two
  have h01 := e01.finrank_eq
  have h03 := e03.finrank_eq
  have h25 := e25.finrank_eq
  have h39 := e39.finrank_eq
  have h27 := e27.finrank_eq
  have h37 := e37.finrank_eq
  rw [finrank_self] at h01 h03 h25 h39 h27 h37
  have hzero : ∀ p : ℤ × ℤ,
      p ∉ ({(0, 1), (0, 3), (2, 5), (2, 7), (3, 7), (3, 9)} : Finset (ℤ × ℤ)) →
      finrank (ZMod 2)
        (homology (ZMod 2) BasicSanity.trefoil HomologySanity.trefoilOrientation p.1 p.2) = 0 := by
    rintro ⟨i, j⟩ hp
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and] at hp
    obtain ⟨h01', h03', h25', h27', h37', h39'⟩ := hp
    have : Subsingleton
        (homology (ZMod 2) BasicSanity.trefoil HomologySanity.trefoilOrientation i j) := by
      refine ((HomologySanity.homologyEquiv (ZMod 2) BasicSanity.trefoil
        HomologySanity.trefoilOrientation i j i (j - 3)
        (by rw [HomologySanity.card_neg_trefoil]; simp)
        (by rw [HomologySanity.card_neg_trefoil, HomologySanity.card_pos_trefoil]; simp)
        ).toEquiv.subsingleton_congr).2 ?_
      by_cases hx : ∃ x : EnhancedState BasicSanity.trefoil, x.height = i ∧ x.qDegree = j - 3
      · obtain ⟨x, hx1, hx2⟩ := hx
        have hmem := HomologySanity.degree_mem BasicSanity.degrees_trefoil x
        rw [hx1, hx2] at hmem
        clear hx1 hx2 x
        simp only [Multiset.mem_add, Multiset.mem_replicate, Prod.mk.injEq, or_assoc] at hmem
        rcases hmem with ⟨-, rfl, hj⟩ | ⟨-, rfl, hj⟩ | ⟨-, rfl, hj⟩ | ⟨-, rfl, hj⟩ | ⟨-, rfl, hj⟩ |
          ⟨-, rfl, hj⟩ | ⟨-, rfl, hj⟩ | ⟨-, rfl, hj⟩ | ⟨-, rfl, hj⟩ | ⟨-, rfl, hj⟩ |
          ⟨-, rfl, hj⟩ | ⟨-, rfl, hj⟩
        · exact absurd (sub_eq_iff_eq_add.1 hj) (h01' rfl)
        · exact absurd (sub_eq_iff_eq_add.1 hj) (h03' rfl)
        · rw [hj]
          exact HomologySanity.bracketHomology_trefoil_0_2 (ZMod 2)
        · rw [hj]
          exact HomologySanity.bracketHomology_trefoil_1_0 (ZMod 2)
        · rw [hj]
          exact HomologySanity.bracketHomology_trefoil_1_2 (ZMod 2)
        · rw [hj]
          exact HomologySanity.bracketHomology_trefoil_2_0 (ZMod 2)
        · exact absurd (sub_eq_iff_eq_add.1 hj) (h25' rfl)
        · exact absurd (sub_eq_iff_eq_add.1 hj) (h27' rfl)
        · rw [hj]
          exact HomologySanity.bracketHomology_trefoil_3_0 (ZMod 2)
        · rw [hj]
          exact HomologySanity.bracketHomology_trefoil_3_2 (ZMod 2)
        · exact absurd (sub_eq_iff_eq_add.1 hj) (h37' rfl)
        · exact absurd (sub_eq_iff_eq_add.1 hj) (h39' rfl)
      · exact HomologySanity.subsingleton_bracketHomology (ZMod 2) BasicSanity.trefoil i (j - 3)
          fun x hx' => hx ⟨x, hx'⟩
    exact finrank_zero_of_subsingleton
  rw [khovanovPolynomial_eq_sum (ZMod 2) BasicSanity.trefoil HomologySanity.trefoilOrientation
    {(0, 1), (0, 3), (2, 5), (2, 7), (3, 7), (3, 9)} hzero,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, h01, h03, h25, h27, h37, h39]
  simp only [one_smul, T_zero, mul_one, map_add, add_mul, add_assoc]

/-! ### What the polynomials tell apart -/

/-- The graded Euler characteristic tells the right-handed trefoil from the unknot. -/
theorem gradedEulerChar_trefoilRight_ne_unknot (o : Example.unknot.Orientation) :
    gradedEulerChar F Example.trefoilRight Example.trefoilRightOrientation ≠
      gradedEulerChar F Example.unknot o := by
  rw [gradedEulerChar_trefoilRight, gradedEulerChar_unknot]
  intro h
  have h9 := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff 9) h
  simp at h9

/-- The graded Euler characteristic tells the two trefoils apart. -/
theorem gradedEulerChar_trefoilLeft_ne_trefoilRight :
    gradedEulerChar F Example.trefoilLeft Example.trefoilLeftOrientation ≠
      gradedEulerChar F Example.trefoilRight Example.trefoilRightOrientation := by
  rw [gradedEulerChar_trefoilRight, gradedEulerChar_trefoilLeft]
  intro h
  have h9 := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff 9) h
  simp at h9

/-- The Khovanov polynomial of the right-handed trefoil is not carried by the height `0`: it is
not its graded Euler characteristic without `t`, because that has a negative coefficient.  The
Khovanov polynomial of the circle is. -/
theorem khovanovPolynomial_trefoilRight_ne_C :
    khovanovPolynomial F Example.trefoilRight Example.trefoilRightOrientation ≠
      C (gradedEulerChar F Example.trefoilRight Example.trefoilRightOrientation) := by
  rw [gradedEulerChar_trefoilRight]
  intro h
  have h9 := congrArg (fun f : (ℤ[T;T⁻¹])[T;T⁻¹] => (f.coeff 0).coeff 9) h
  simp only [coeff_khovanovPolynomial] at h9
  have hnonneg : (0 : ℤ) ≤ (finrank F (homology F Example.trefoilRight
    Example.trefoilRightOrientation 0 9) : ℤ) := Nat.cast_nonneg _
  rw [h9] at hnonneg
  simp at hnonneg

/-! ### Independence of the diagram -/

/-- **The graded Euler characteristic is an invariant of oriented links.**  Let `(D, o)` and
`(D', o')` be diagrams of two isotopic oriented links in `ℝ³`, the same link for instance.  Then
the graded Euler characteristics of their Khovanov homology are equal, also over two different
fields: the sum depends on the link alone, not on the diagram that is used to compute it. -/
theorem gradedEulerChar_eq_of_isDiagramOf (F' : Type*) [Field F'] {n : ℕ}
    {L L' : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
      (EuclideanSpace ℝ (Fin 3)) n}
    (hi : L.IsotopicB L') {D D' : PD} {o : D.Orientation} {o' : D'.Orientation}
    (hD : D.IsDiagramOf o L) (hD' : D'.IsDiagramOf o' L') :
    gradedEulerChar F D o = gradedEulerChar F' D' o' := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exact (finsum_negOnePow_finrank_homology_eq_one F hD.isPlanar o
      (hD.numComponents_eq.trans hn)).trans
        (finsum_negOnePow_finrank_homology_eq_one F' hD'.isPlanar o'
          (hD'.numComponents_eq.trans hn)).symm
  · have h := finsum_negOnePow_finrank_homology_eq_jones F hD.isPlanar o
      (hD.numComponents_eq.symm ▸ hn)
    rw [LinkPoly.jones_eq_of_isDiagramOf_of_isotopic hi hD hD'] at h
    exact h.trans (finsum_negOnePow_finrank_homology_eq_jones F' hD'.isPlanar o'
      (hD'.numComponents_eq.symm ▸ hn)).symm

end EulerCharacteristicSanity

end KhovanovB
