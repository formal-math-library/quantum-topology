/-
Tests for connected sums, products and rationality of series of chord diagrams.
-/
import Canon.ChordDiagram.Completion
import Canon.Lemmas.ChordDiagram.Functional
import Canon.Lemmas.ChordDiagram.ReducedDegreeFour
import Mathlib.Data.Complex.Basic

/-!
# Tests for connected sums and products of series of chord diagrams

* The term of degree `n` of a connected sum collects the connected sums of the terms of degrees
  `p` and `q` with `p + q = n`; the terms of degrees zero, one and two are written out, and for
  series with a single term the connected sum of homogeneous elements comes back.
* The square of the series whose single term is the diagram of two crossing chords: its term of
  degree four is written out and is not zero.
* Values on two circles: joining the diagram of two crossing chords to the first or to the
  second circle gives different series.
* The series of the diagram without chords is a unit, the connected sum with a product is the
  iterated connected sum, sums along two circles commute, and for one circle the connected sum
  is the product of the completed algebra.
* The connected sum of series of unframed diagrams is the term-by-term image of the connected
  sum of series of framed diagrams.
* Products and inverses: the terms of a product; a series that starts with the diagram without
  chords is invertible, a series without term of degree zero is not, and the first two terms of
  the inverse are computed.
* For one circle the completed algebra is the graded completion of the algebra of chord
  diagrams, by an isomorphism of algebras that keeps the terms.
* Rational series: every series over the rational numbers, the unit, sums and rational multiples
  of rational series are rational, while the unit times the imaginary unit is not.  A series is
  rational exactly when its coefficients in a basis consisting of chord diagrams are rational,
  whichever basis is taken, and exactly when it comes from a series with rational coefficients;
  an irrational multiple of the diagram of two crossing chords in degree two is excluded.
* Rational series of framed diagrams: the same examples and the same non-example, and the two
  notions of rationality correspond under the projection to unframed diagrams.
* Connected sums and products of rational series are rational.
-/

namespace ChordDiagram

namespace CompletionSanity

variable {k : ℕ} {R : Type*} [CommRing R]

/-! ### The terms of a connected sum -/

/-- The term of degree `n` of a connected sum of series of unframed diagrams collects the
connected sums of the terms of degrees `p` and `q` with `p + q = n`. -/
theorem connectedSum_term (i : Fin k) (a : Completed R 1) (x : Completed R k) (n : ℕ) :
    Completed.term (Completed.connectedSum i a x) n
      = ∑ p ∈ Finset.antidiagonal n,
          ReducedSpace.connectedSum i (Completed.term a p.1) (Completed.term x p.2) :=
  rfl

/-- The term of degree `n` of a connected sum of series of framed diagrams collects the
connected sums of the terms of degrees `p` and `q` with `p + q = n`. -/
theorem space_connectedSum_term (i : Fin k) (a : Space.Completed R 1) (x : Space.Completed R k)
    (n : ℕ) :
    Space.Completed.term (Space.Completed.connectedSum i a x) n
      = ∑ p ∈ Finset.antidiagonal n,
          Space.connectedSum i (Space.Completed.term a p.1) (Space.Completed.term x p.2) :=
  rfl

/-- The terms of degrees zero, one and two of a connected sum of series of unframed diagrams,
written out. -/
theorem connectedSum_term_low (i : Fin k) (a : Completed R 1) (x : Completed R k) :
    Completed.term (Completed.connectedSum i a x) 0
        = ReducedSpace.connectedSum i (Completed.term a 0) (Completed.term x 0) ∧
      Completed.term (Completed.connectedSum i a x) 1
        = ReducedSpace.connectedSum i (Completed.term a 0) (Completed.term x 1)
          + ReducedSpace.connectedSum i (Completed.term a 1) (Completed.term x 0) ∧
      Completed.term (Completed.connectedSum i a x) 2
        = ReducedSpace.connectedSum i (Completed.term a 0) (Completed.term x 2)
          + ReducedSpace.connectedSum i (Completed.term a 1) (Completed.term x 1)
          + ReducedSpace.connectedSum i (Completed.term a 2) (Completed.term x 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [connectedSum_term, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  · rw [connectedSum_term, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one]
  · rw [connectedSum_term, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]

/-- The terms of degrees zero, one and two of a connected sum of series of framed diagrams,
written out. -/
theorem space_connectedSum_term_low (i : Fin k) (a : Space.Completed R 1)
    (x : Space.Completed R k) :
    Space.Completed.term (Space.Completed.connectedSum i a x) 0
        = Space.connectedSum i (Space.Completed.term a 0) (Space.Completed.term x 0) ∧
      Space.Completed.term (Space.Completed.connectedSum i a x) 1
        = Space.connectedSum i (Space.Completed.term a 0) (Space.Completed.term x 1)
          + Space.connectedSum i (Space.Completed.term a 1) (Space.Completed.term x 0) ∧
      Space.Completed.term (Space.Completed.connectedSum i a x) 2
        = Space.connectedSum i (Space.Completed.term a 0) (Space.Completed.term x 2)
          + Space.connectedSum i (Space.Completed.term a 1) (Space.Completed.term x 1)
          + Space.connectedSum i (Space.Completed.term a 2) (Space.Completed.term x 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [space_connectedSum_term, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  · rw [space_connectedSum_term, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one]
  · rw [space_connectedSum_term, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]

/-- For series with a single term, in degrees `p` and `q`, the connected sum is the series whose
single term is the connected sum of these two terms, in degree `p + q`: on homogeneous elements
the connected sum of chord diagrams comes back. -/
theorem connectedSum_term_of_single (i : Fin k) (a : Completed R 1) (x : Completed R k)
    (p q : ℕ) (ha : ∀ d, d ≠ p → Completed.term a d = 0)
    (hx : ∀ d, d ≠ q → Completed.term x d = 0) (n : ℕ) :
    Completed.term (Completed.connectedSum i a x) n
      = if n = p + q then
          ReducedSpace.connectedSum i (Completed.term a p) (Completed.term x q)
        else 0 := by
  rw [connectedSum_term]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single (p, q)]
    · intro b hb hne
      by_cases h1 : b.1 = p
      · have h2 : b.2 ≠ q := by
          intro h2
          exact hne (Prod.ext h1 h2)
        rw [hx b.2 h2, map_zero]
      · rw [ha b.1 h1, map_zero, LinearMap.zero_apply]
    · intro hpq
      exact absurd (Finset.mem_antidiagonal.mpr (rfl : (p, q).1 + (p, q).2 = p + q)) hpq
  · refine Finset.sum_eq_zero fun b hb => ?_
    by_cases h1 : b.1 = p
    · have h2 : b.2 ≠ q := by
        intro h2
        rw [Finset.mem_antidiagonal, h1, h2] at hb
        exact h hb.symm
      rw [hx b.2 h2, map_zero]
    · rw [ha b.1 h1, map_zero, LinearMap.zero_apply]

/-- For series of framed diagrams with a single term, in degrees `p` and `q`, the connected sum
is the series whose single term is the connected sum of these two terms, in degree `p + q`. -/
theorem space_connectedSum_term_of_single (i : Fin k) (a : Space.Completed R 1)
    (x : Space.Completed R k) (p q : ℕ) (ha : ∀ d, d ≠ p → Space.Completed.term a d = 0)
    (hx : ∀ d, d ≠ q → Space.Completed.term x d = 0) (n : ℕ) :
    Space.Completed.term (Space.Completed.connectedSum i a x) n
      = if n = p + q then
          Space.connectedSum i (Space.Completed.term a p) (Space.Completed.term x q)
        else 0 := by
  rw [space_connectedSum_term]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single (p, q)]
    · intro b hb hne
      by_cases h1 : b.1 = p
      · have h2 : b.2 ≠ q := by
          intro h2
          exact hne (Prod.ext h1 h2)
        rw [hx b.2 h2, map_zero]
      · rw [ha b.1 h1, map_zero, LinearMap.zero_apply]
    · intro hpq
      exact absurd (Finset.mem_antidiagonal.mpr (rfl : (p, q).1 + (p, q).2 = p + q)) hpq
  · refine Finset.sum_eq_zero fun b hb => ?_
    by_cases h1 : b.1 = p
    · have h2 : b.2 ≠ q := by
        intro h2
        rw [Finset.mem_antidiagonal, h1, h2] at hb
        exact h hb.symm
      rw [hx b.2 h2, map_zero]
    · rw [ha b.1 h1, map_zero, LinearMap.zero_apply]

/-- Every homogeneous element of degree `p` is the single term of a series of unframed diagrams,
so the tests about series with a single term are not empty. -/
theorem exists_single (p : ℕ) (y : ReducedSpace R k) (hy : y ∈ ReducedSpace.degree R k p) :
    ∃ x : Completed R k, Completed.term x p = y ∧ ∀ d, d ≠ p → Completed.term x d = 0 := by
  refine ⟨fun d => ⟨if d = p then y else 0, ?_⟩, ?_, fun d hd => ?_⟩
  · split_ifs with h
    · rw [h]
      exact hy
    · exact Submodule.zero_mem _
  · exact if_pos (c := p = p) (t := y) (e := (0 : ReducedSpace R k)) rfl
  · exact if_neg (c := d = p) (t := y) (e := (0 : ReducedSpace R k)) hd

/-- Every homogeneous element of degree `p` is the single term of a series of framed diagrams. -/
theorem space_exists_single (p : ℕ) (y : Space R k) (hy : y ∈ Space.degree R k p) :
    ∃ x : Space.Completed R k,
      Space.Completed.term x p = y ∧ ∀ d, d ≠ p → Space.Completed.term x d = 0 := by
  refine ⟨fun d => ⟨if d = p then y else 0, ?_⟩, ?_, fun d hd => ?_⟩
  · split_ifs with h
    · rw [h]
      exact hy
    · exact Submodule.zero_mem _
  · exact if_pos (c := p = p) (t := y) (e := (0 : Space R k)) rfl
  · exact if_neg (c := d = p) (t := y) (e := (0 : Space R k)) hd

/-! ### Values on two circles -/

/-- Joining the series whose single term is the diagram of two crossing chords to the first
circle of the series whose single term is the diagram without chords on two circles: the term of
degree two is the diagram with the two crossing chords on the first circle. -/
theorem connectedSum_cross_first_circle (a : Completed R 1) (x : Completed R 2)
    (ha : Completed.term a 2 = ReducedSpace.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide)))
    (ha' : ∀ d, d ≠ 2 → Completed.term a d = 0)
    (hx : Completed.term x 0 = ReducedSpace.of R (OnCircles.mk ![[], []] (by decide)))
    (hx' : ∀ d, d ≠ 0 → Completed.term x d = 0) :
    Completed.term (Completed.connectedSum 0 a x) 2
      = ReducedSpace.of R (OnCircles.mk ![[0, 1, 0, 1], []] (by decide)) := by
  rw [connectedSum_term_of_single 0 a x 2 0 ha' hx' 2, if_pos rfl, ha, hx,
    ReducedSpace.connectedSum_of_mk, ReducedSpace.ofWords_of_isCode R (by decide)]
  congr 1
  decide

/-- Joining the same series to the second circle: the term of degree two is the diagram with the
two crossing chords on the second circle. -/
theorem connectedSum_cross_second_circle (a : Completed R 1) (x : Completed R 2)
    (ha : Completed.term a 2 = ReducedSpace.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide)))
    (ha' : ∀ d, d ≠ 2 → Completed.term a d = 0)
    (hx : Completed.term x 0 = ReducedSpace.of R (OnCircles.mk ![[], []] (by decide)))
    (hx' : ∀ d, d ≠ 0 → Completed.term x d = 0) :
    Completed.term (Completed.connectedSum 1 a x) 2
      = ReducedSpace.of R (OnCircles.mk ![[], [0, 1, 0, 1]] (by decide)) := by
  rw [connectedSum_term_of_single 1 a x 2 0 ha' hx' 2, if_pos rfl, ha, hx,
    ReducedSpace.connectedSum_of_mk, ReducedSpace.ofWords_of_isCode R (by decide)]
  congr 1
  decide

/-- The connected sums along the first and along the second circle are different series. -/
theorem connectedSum_first_circle_ne_second_circle [Nontrivial R] (a : Completed R 1)
    (x : Completed R 2)
    (ha : Completed.term a 2 = ReducedSpace.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide)))
    (ha' : ∀ d, d ≠ 2 → Completed.term a d = 0)
    (hx : Completed.term x 0 = ReducedSpace.of R (OnCircles.mk ![[], []] (by decide)))
    (hx' : ∀ d, d ≠ 0 → Completed.term x d = 0) :
    Completed.connectedSum 0 a x ≠ Completed.connectedSum 1 a x := by
  intro h
  have h1 := connectedSum_cross_first_circle a x ha ha' hx hx'
  rw [h, connectedSum_cross_second_circle a x ha ha' hx hx'] at h1
  obtain ⟨ε, hε⟩ := ReducedSpace.exists_linearMap_cross R (0 : Fin 2)
  have h2 := hε ![[0, 1, 0, 1], []] (by decide)
  rw [← h1, hε ![[], [0, 1, 0, 1]] (by decide), if_neg (by decide), if_pos (by decide)] at h2
  exact zero_ne_one h2

/-- The square of the series whose single term is the diagram of two crossing chords: its term of
degree four is the diagram of two pairs of crossing chords side by side, taken once, and this term
is not zero. -/
theorem mul_self_cross_term [Nontrivial R] (a : Completed R 1)
    (ha : Completed.term a 2 = ReducedSpace.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide)))
    (ha' : ∀ d, d ≠ 2 → Completed.term a d = 0) :
    Completed.term (Completed.connectedSum 0 a a) 4
        = ReducedSpace.of R (OnCircles.mk ![[0, 1, 0, 1, 2, 3, 2, 3]] (by decide)) ∧
      Completed.term (Completed.connectedSum 0 a a) 4 ≠ 0 := by
  have h : Completed.term (Completed.connectedSum 0 a a) 4
      = ReducedSpace.of R (OnCircles.mk ![[0, 1, 0, 1, 2, 3, 2, 3]] (by decide)) := by
    have h1 : Completed.term (Completed.connectedSum 0 a a) 4
        = ReducedSpace.connectedSum 0 (Completed.term a 2) (Completed.term a 2) := by
      show ∑ p ∈ Finset.antidiagonal 4,
          ReducedSpace.connectedSum 0 (Completed.term a p.1) (Completed.term a p.2) = _
      refine Finset.sum_eq_single (2, 2) (fun p hp hne => ?_) fun h => absurd (by decide) h
      by_cases h1 : p.1 = 2
      · rw [ha' p.2 fun h2 => hne (Prod.ext h1 h2), map_zero]
      · rw [ha' p.1 h1, map_zero, LinearMap.zero_apply]
    rw [h1, ha, ReducedSpace.connectedSum_of_mk, ReducedSpace.ofWords_of_isCode R (by decide)]
    congr 1
    decide
  refine ⟨h, fun h0 => ?_⟩
  rw [h0, OnCircles.mk_eq_fourDiagram (i := 11) _ (by decide),
    ReducedSpace.of_fourDiagram_eleven] at h
  have h2 := congrArg (ReducedSpace.weightFour R (Pi.single 1 1)) h
  have e0 := ReducedSpace.weightFour_of_reducedFourBasisIndex R (Pi.single 1 1) 0
  have e1 := ReducedSpace.weightFour_of_reducedFourBasisIndex R (Pi.single 1 1) 1
  rw [show reducedFourBasisIndex 0 = 12 from rfl] at e0
  rw [show reducedFourBasisIndex 1 = 13 from rfl] at e1
  rw [map_zero, map_sub, map_zsmul, e0, e1] at h2
  simp at h2

/-- Joining the series whose single term is the one-chord diagram to the first circle of the
series of framed diagrams whose single term is the diagram without chords on two circles: the
term of degree one is the diagram with the chord on the first circle. -/
theorem space_connectedSum_chord_first_circle (a : Space.Completed R 1)
    (x : Space.Completed R 2)
    (ha : Space.Completed.term a 1 = Space.of R (OnCircles.mk ![[0, 0]] (by decide)))
    (ha' : ∀ d, d ≠ 1 → Space.Completed.term a d = 0)
    (hx : Space.Completed.term x 0 = Space.of R (OnCircles.mk ![[], []] (by decide)))
    (hx' : ∀ d, d ≠ 0 → Space.Completed.term x d = 0) :
    Space.Completed.term (Space.Completed.connectedSum 0 a x) 1
      = Space.of R (OnCircles.mk ![[0, 0], []] (by decide)) := by
  rw [space_connectedSum_term_of_single 0 a x 1 0 ha' hx' 1, if_pos rfl, ha, hx,
    Space.connectedSum_of_mk, Space.ofWords_of_isCode R (by decide)]
  congr 1
  decide

/-- Joining the same series to the second circle: the term of degree one is the diagram with the
chord on the second circle, and this is another element of the space of chord diagrams. -/
theorem space_connectedSum_chord_second_circle [Nontrivial R] (a : Space.Completed R 1)
    (x : Space.Completed R 2)
    (ha : Space.Completed.term a 1 = Space.of R (OnCircles.mk ![[0, 0]] (by decide)))
    (ha' : ∀ d, d ≠ 1 → Space.Completed.term a d = 0)
    (hx : Space.Completed.term x 0 = Space.of R (OnCircles.mk ![[], []] (by decide)))
    (hx' : ∀ d, d ≠ 0 → Space.Completed.term x d = 0) :
    Space.Completed.term (Space.Completed.connectedSum 1 a x) 1
        = Space.of R (OnCircles.mk ![[], [0, 0]] (by decide)) ∧
      Space.of R (OnCircles.mk ![[], [0, 0]] (by decide))
        ≠ Space.of R (OnCircles.mk ![[0, 0], []] (by decide)) := by
  refine ⟨?_, ?_⟩
  · rw [space_connectedSum_term_of_single 1 a x 1 0 ha' hx' 1, if_pos rfl, ha, hx,
      Space.connectedSum_of_mk, Space.ofWords_of_isCode R (by decide)]
    congr 1
    decide
  · obtain ⟨ε, hε⟩ := Space.exists_linearMap_of_feet R (k := 2)
      fun p => if p 0 = 2 then (1 : R) else 0
    intro h
    have h1 := hε ![[0, 0], []] (by decide)
    rw [← h, hε ![[], [0, 0]] (by decide), if_neg (by decide), if_pos (by decide)] at h1
    exact zero_ne_one h1

/-! ### The unit and the laws -/

/-- The unit of the completed algebra of unframed diagrams is the series whose single term is the
diagram without chords, in degree zero. -/
theorem one_term (n : ℕ) :
    Completed.term (1 : Completed R 1) n
      = if n = 0 then ReducedSpace.of R (OnCircles.mk (fun _ => []) isCode_empty) else 0 :=
  GradedBilin.cauchyOne_apply (ReducedSpace.degree R 1) n

/-- The unit of the completed algebra of framed diagrams is the series whose single term is the
diagram without chords, in degree zero. -/
theorem space_one_term (n : ℕ) :
    Space.Completed.term (1 : Space.Completed R 1) n
      = if n = 0 then Space.of R (OnCircles.mk (fun _ => []) isCode_empty) else 0 :=
  GradedBilin.cauchyOne_apply (Space.degree R 1) n

/-- The product of the completed algebra of unframed diagrams is the connected sum of series on
one circle. -/
theorem mul_eq_connectedSum (a b : Completed R 1) : a * b = Completed.connectedSum 0 a b :=
  rfl

/-- The product of the completed algebra of framed diagrams is the connected sum of series on
one circle. -/
theorem space_mul_eq_connectedSum (a b : Space.Completed R 1) :
    a * b = Space.Completed.connectedSum 0 a b :=
  rfl

/-- The connected sum with the unit series changes nothing. -/
theorem connectedSum_one (i : Fin k) (x : Completed R k) :
    Completed.connectedSum i 1 x = x := by
  funext n
  apply Subtype.ext
  exact (GradedBilin.extend_single_zero (ReducedSpace.degree R 1) (ReducedSpace.degree R k)
    (ReducedSpace.degree R k) (ReducedSpace.connectedSum i)
    (fun _ _ _ ha _ hx => ReducedSpace.connectedSum_mem_degree i ha hx)
    ⟨1, SetLike.GradedOne.one_mem⟩ x n).trans (ReducedSpace.connectedSum_of_empty i _)

/-- The connected sum of series of framed diagrams with the unit series changes nothing. -/
theorem space_connectedSum_one (i : Fin k) (x : Space.Completed R k) :
    Space.Completed.connectedSum i 1 x = x := by
  funext n
  apply Subtype.ext
  exact (GradedBilin.extend_single_zero (Space.degree R 1) (Space.degree R k)
    (Space.degree R k) (Space.connectedSum i)
    (fun _ _ _ ha _ hx => Space.connectedSum_mem_degree i ha hx)
    ⟨1, SetLike.GradedOne.one_mem⟩ x n).trans (Space.connectedSum_of_empty i _)

/-- Joining a product of two series is joining them one after the other: the series on `k`
circles form a module over the completed algebra, along each circle. -/
theorem connectedSum_mul (i : Fin k) (a b : Completed R 1) (x : Completed R k) :
    Completed.connectedSum i (a * b) x
      = Completed.connectedSum i a (Completed.connectedSum i b x) :=
  (GradedBilin.extend_extend_assoc (ReducedSpace.degree R 1) (ReducedSpace.degree R 1)
    (ReducedSpace.degree R 1) (ReducedSpace.degree R k) (ReducedSpace.degree R k)
    (ReducedSpace.degree R k) (ReducedSpace.connectedSum i)
    (fun _ _ _ ha _ hx => ReducedSpace.connectedSum_mem_degree i ha hx)
    (ReducedSpace.connectedSum i)
    (fun _ _ _ ha _ hx => ReducedSpace.connectedSum_mem_degree i ha hx)
    (LinearMap.mul R (ReducedSpace R 1)) (GradedBilin.mul_mem_add (ReducedSpace.degree R 1))
    (ReducedSpace.connectedSum i)
    (fun _ _ _ ha _ hx => ReducedSpace.connectedSum_mem_degree i ha hx)
    (fun c a x => (ReducedSpace.connectedSum_assoc i c a x).symm) a b x).symm

/-- Joining a product of two series of framed diagrams is joining them one after the other. -/
theorem space_connectedSum_mul (i : Fin k) (a b : Space.Completed R 1)
    (x : Space.Completed R k) :
    Space.Completed.connectedSum i (a * b) x
      = Space.Completed.connectedSum i a (Space.Completed.connectedSum i b x) :=
  (GradedBilin.extend_extend_assoc (Space.degree R 1) (Space.degree R 1)
    (Space.degree R 1) (Space.degree R k) (Space.degree R k)
    (Space.degree R k) (Space.connectedSum i)
    (fun _ _ _ ha _ hx => Space.connectedSum_mem_degree i ha hx)
    (Space.connectedSum i)
    (fun _ _ _ ha _ hx => Space.connectedSum_mem_degree i ha hx)
    (LinearMap.mul R (Space R 1)) (GradedBilin.mul_mem_add (Space.degree R 1))
    (Space.connectedSum i)
    (fun _ _ _ ha _ hx => Space.connectedSum_mem_degree i ha hx)
    (fun c a x => (Space.connectedSum_assoc i c a x).symm) a b x).symm

/-- Connected sums of series along any two circles commute. -/
theorem connectedSum_connectedSum_comm (i j : Fin k) (a b : Completed R 1)
    (x : Completed R k) :
    Completed.connectedSum i a (Completed.connectedSum j b x)
      = Completed.connectedSum j b (Completed.connectedSum i a x) :=
  GradedBilin.extend_extend_comm (ReducedSpace.degree R 1) (ReducedSpace.degree R 1)
    (ReducedSpace.degree R k) (ReducedSpace.degree R k) (ReducedSpace.degree R k)
    (ReducedSpace.degree R k) (ReducedSpace.connectedSum j)
    (fun _ _ _ ha _ hx => ReducedSpace.connectedSum_mem_degree j ha hx)
    (ReducedSpace.connectedSum i)
    (fun _ _ _ ha _ hx => ReducedSpace.connectedSum_mem_degree i ha hx)
    (ReducedSpace.connectedSum i)
    (fun _ _ _ ha _ hx => ReducedSpace.connectedSum_mem_degree i ha hx)
    (ReducedSpace.connectedSum j)
    (fun _ _ _ ha _ hx => ReducedSpace.connectedSum_mem_degree j ha hx)
    (fun c a x => ReducedSpace.connectedSum_connectedSum_comm i j c a x) a b x

/-- Connected sums of series of framed diagrams along any two circles commute. -/
theorem space_connectedSum_connectedSum_comm (i j : Fin k) (a b : Space.Completed R 1)
    (x : Space.Completed R k) :
    Space.Completed.connectedSum i a (Space.Completed.connectedSum j b x)
      = Space.Completed.connectedSum j b (Space.Completed.connectedSum i a x) :=
  GradedBilin.extend_extend_comm (Space.degree R 1) (Space.degree R 1)
    (Space.degree R k) (Space.degree R k) (Space.degree R k)
    (Space.degree R k) (Space.connectedSum j)
    (fun _ _ _ ha _ hx => Space.connectedSum_mem_degree j ha hx)
    (Space.connectedSum i)
    (fun _ _ _ ha _ hx => Space.connectedSum_mem_degree i ha hx)
    (Space.connectedSum i)
    (fun _ _ _ ha _ hx => Space.connectedSum_mem_degree i ha hx)
    (Space.connectedSum j)
    (fun _ _ _ ha _ hx => Space.connectedSum_mem_degree j ha hx)
    (fun c a x => Space.connectedSum_connectedSum_comm i j c a x) a b x

/-! ### Framed and unframed series -/

/-- The connected sum of series of unframed diagrams is the term-by-term image of the connected
sum of series of framed diagrams: if `a'` and `x'` are the images of `a` and `x`, then the
connected sum of `a'` and `x'` is the image of the connected sum of `a` and `x`. -/
theorem toReduced_connectedSum_term (i : Fin k) (a : Space.Completed R 1)
    (x : Space.Completed R k) (a' : Completed R 1) (x' : Completed R k)
    (ha : ∀ d, Completed.term a' d = Space.toReduced R 1 (Space.Completed.term a d))
    (hx : ∀ d, Completed.term x' d = Space.toReduced R k (Space.Completed.term x d)) (n : ℕ) :
    Completed.term (Completed.connectedSum i a' x') n
      = Space.toReduced R k
          (Space.Completed.term (Space.Completed.connectedSum i a x) n) := by
  rw [connectedSum_term, space_connectedSum_term, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ha, hx, Space.toReduced_connectedSum]

/-! ### Products and inverses -/

/-- The term of degree `n` of a product of series of unframed diagrams on a circle. -/
theorem mul_term (a b : Completed R 1) (n : ℕ) :
    Completed.term (a * b) n
      = ∑ p ∈ Finset.antidiagonal n, Completed.term a p.1 * Completed.term b p.2 :=
  rfl

/-- The term of degree `n` of a product of series of framed diagrams on a circle. -/
theorem space_mul_term (a b : Space.Completed R 1) (n : ℕ) :
    Space.Completed.term (a * b) n
      = ∑ p ∈ Finset.antidiagonal n, Space.Completed.term a p.1 * Space.Completed.term b p.2 :=
  rfl

/-- A series of unframed diagrams on a circle whose term of degree zero is the diagram without
chords is invertible. -/
theorem isUnit_of_term_zero (x : Completed R 1)
    (h : Completed.term x 0 = ReducedSpace.of R (OnCircles.mk (fun _ => []) isCode_empty)) :
    IsUnit x := by
  obtain ⟨y, hy⟩ := GradedBilin.exists_cauchyMul_eq_one (ReducedSpace.degree R 1) x h
  exact IsUnit.of_mul_eq_one y hy

/-- A series of framed diagrams on a circle whose term of degree zero is the diagram without
chords is invertible. -/
theorem space_isUnit_of_term_zero (x : Space.Completed R 1)
    (h : Space.Completed.term x 0 = Space.of R (OnCircles.mk (fun _ => []) isCode_empty)) :
    IsUnit x := by
  obtain ⟨y, hy⟩ := GradedBilin.exists_cauchyMul_eq_one (Space.degree R 1) x h
  exact IsUnit.of_mul_eq_one y hy

/-- A series of framed diagrams on a circle whose term of degree zero vanishes is not
invertible. -/
theorem space_not_isUnit_of_term_zero [Nontrivial R] (x : Space.Completed R 1)
    (h : Space.Completed.term x 0 = 0) : ¬ IsUnit x := by
  intro hu
  obtain ⟨y, hy⟩ := hu.exists_right_inv
  have h1 : Space.Completed.term (x * y) 0
      = Space.Completed.term x 0 * Space.Completed.term y 0 := by
    rw [space_mul_term, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  rw [hy, h, zero_mul, space_one_term, if_pos rfl] at h1
  obtain ⟨ε, hε⟩ := Space.exists_linearMap_of_feet R (k := 1) fun _ => (1 : R)
  have h2 := hε (fun _ => []) isCode_empty
  rw [h1, map_zero] at h2
  exact zero_ne_one h2

/-- The first two terms of the inverse of a series of framed diagrams on a circle that starts
with the diagram without chords: the inverse starts with the diagram without chords, and its term
of degree one is the opposite of that of the series. -/
theorem space_inverse_term_low (x : Space.Completed R 1)
    (h : Space.Completed.term x 0 = Space.of R (OnCircles.mk (fun _ => []) isCode_empty)) :
    Space.Completed.term (Ring.inverse x) 0
        = Space.of R (OnCircles.mk (fun _ => []) isCode_empty) ∧
      Space.Completed.term (Ring.inverse x) 1 = - Space.Completed.term x 1 := by
  have hy := Ring.inverse_mul_cancel x (space_isUnit_of_term_zero x h)
  have h0 : Space.Completed.term (Ring.inverse x * x) 0
      = Space.Completed.term (Ring.inverse x) 0 * Space.Completed.term x 0 := by
    rw [space_mul_term, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  have h1 : Space.Completed.term (Ring.inverse x * x) 1
      = Space.Completed.term (Ring.inverse x) 0 * Space.Completed.term x 1
        + Space.Completed.term (Ring.inverse x) 1 * Space.Completed.term x 0 := by
    rw [space_mul_term, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one]
  rw [hy, space_one_term, if_pos rfl, h, ← Space.one_eq_of, mul_one] at h0
  rw [hy, space_one_term, if_neg one_ne_zero, h, ← Space.one_eq_of, mul_one, ← h0,
    Space.one_eq_of, ← Space.one_eq_of, one_mul] at h1
  exact ⟨h0.symm, eq_neg_of_add_eq_zero_right h1.symm⟩

/-! ### The graded completion of the algebra of chord diagrams -/

/-- The completed algebra of unframed chord diagrams on a circle is the graded completion of the
algebra of unframed chord diagrams: an isomorphism of algebras carries a series to the element
with the same terms. -/
theorem exists_algEquiv_gradedCompletion (R : Type*) [CommRing R] :
    ∃ e : Completed R 1 ≃ₐ[R] GradedCompletion (ReducedSpace.degree R 1),
      ∀ (x : Completed R 1) (d : ℕ),
        GradedCompletion.component (ReducedSpace.degree R 1) d (e x) = Completed.term x d :=
  ⟨AlgEquiv.ofLinearEquiv
    ((GradedCompletion.equivPi (ReducedSpace.degree R 1)).symm :
      Completed R 1 ≃ₗ[R] GradedCompletion (ReducedSpace.degree R 1))
    (GradedBilin.mk_cauchyOne (ReducedSpace.degree R 1))
    (GradedBilin.mk_cauchyMul (ReducedSpace.degree R 1)),
    fun x d => GradedCompletion.component_mk x d⟩

/-- The completed algebra of framed chord diagrams on a circle is the graded completion of the
algebra of chord diagrams: an isomorphism of algebras carries a series to the element with the
same terms. -/
theorem space_exists_algEquiv_gradedCompletion (R : Type*) [CommRing R] :
    ∃ e : Space.Completed R 1 ≃ₐ[R] GradedCompletion (Space.degree R 1),
      ∀ (x : Space.Completed R 1) (d : ℕ),
        GradedCompletion.component (Space.degree R 1) d (e x) = Space.Completed.term x d :=
  ⟨AlgEquiv.ofLinearEquiv
    ((GradedCompletion.equivPi (Space.degree R 1)).symm :
      Space.Completed R 1 ≃ₗ[R] GradedCompletion (Space.degree R 1))
    (GradedBilin.mk_cauchyOne (Space.degree R 1))
    (GradedBilin.mk_cauchyMul (Space.degree R 1)),
    fun x d => GradedCompletion.component_mk x d⟩

/-! ### Rational series -/

/-- Over the rational numbers every series of unframed diagrams is rational: each term lies in
the span of the classes of the diagrams of its degree. -/
theorem isRational_of_rat (x : Completed ℚ k) : x.IsRational := by
  intro d
  have h : Completed.term x d ∈ ReducedSpace.degree ℚ k d := (x d).2
  unfold ReducedSpace.degree at h
  rw [Finsupp.mem_span_image_iff_linearCombination] at h
  obtain ⟨c, hc, hcx⟩ := h
  refine ⟨c, fun D hD => (Finsupp.mem_supported _ _).mp hc (Finset.mem_coe.mpr hD), ?_⟩
  refine Eq.trans hcx.symm ?_
  rw [Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun D _ => ?_
  rw [eq_ratCast, Rat.cast_id]

/-- The unit series is rational, over every ring of coefficients that contains the rational
numbers. -/
theorem isRational_one [Algebra ℚ R] : (1 : Completed R 1).IsRational := by
  intro d
  by_cases hd : d = 0
  · subst hd
    refine ⟨Finsupp.single (OnCircles.mk (fun _ => []) isCode_empty) 1, fun D hD => ?_, ?_⟩
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hD)]
      exact OnCircles.order_mk_empty
    · rw [Finsupp.sum_single_index (by rw [map_zero, zero_smul]), map_one, one_smul]
      exact (one_term 0).trans (if_pos rfl)
  · refine ⟨0, fun D hD => ?_, ?_⟩
    · rw [Finsupp.support_zero] at hD
      exact absurd hD (Finset.notMem_empty D)
    · rw [Finsupp.sum_zero_index]
      exact (one_term d).trans (if_neg hd)

/-- The sum of two rational series is rational. -/
theorem isRational_add [Algebra ℚ R] {x y : Completed R k} (hx : x.IsRational)
    (hy : y.IsRational) : (x + y).IsRational := by
  intro d
  obtain ⟨c, hc, hcx⟩ := hx d
  obtain ⟨e, he, hey⟩ := hy d
  refine ⟨c + e, fun D hD => ?_, ?_⟩
  · rcases Finset.mem_union.mp (Finsupp.support_add hD) with h | h
    · exact hc D h
    · exact he D h
  · have h : ((x + y) d : ReducedSpace R k)
        = (x d : ReducedSpace R k) + (y d : ReducedSpace R k) := rfl
    rw [h, hcx, hey, Finsupp.sum_add_index' (fun D => by rw [map_zero, zero_smul])
      (fun D q r => by rw [map_add, add_smul])]

/-- A rational multiple of a rational series is rational. -/
theorem isRational_smul [Algebra ℚ R] (q : ℚ) {x : Completed R k} (hx : x.IsRational) :
    (algebraMap ℚ R q • x).IsRational := by
  intro d
  obtain ⟨c, hc, hcx⟩ := hx d
  refine ⟨q • c, fun D hD => hc D (Finsupp.support_smul hD), ?_⟩
  have h : ((algebraMap ℚ R q • x) d : ReducedSpace R k)
      = algebraMap ℚ R q • (x d : ReducedSpace R k) := rfl
  rw [h, hcx, Finsupp.smul_sum, Finsupp.sum_smul_index' (fun D => by rw [map_zero, zero_smul])]
  refine Finsupp.sum_congr fun D _ => ?_
  rw [smul_eq_mul, map_mul, mul_smul]

/-- The unit series times the imaginary unit is not rational: rationality is a condition on the
coefficients, not on the diagrams. -/
theorem not_isRational_I_smul_one : ¬ (Complex.I • (1 : Completed ℂ 1)).IsRational := by
  intro h
  obtain ⟨c, -, hc⟩ := h 0
  obtain ⟨ε, hε⟩ := ReducedSpace.exists_linearMap_of_feet ℂ (k := 1) fun _ => (1 : ℂ)
  have key : ∀ D : OnCircles 1, (ε (ReducedSpace.of ℂ D)).im = 0 := by
    intro D
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    rw [hε]
    split_ifs
    · exact Complex.one_im
    · exact Complex.zero_im
  have h1 : ((Complex.I • (1 : Completed ℂ 1)) 0 : ReducedSpace ℂ 1)
      = Complex.I • ReducedSpace.of ℂ (OnCircles.mk (fun _ => []) isCode_empty) := by
    show Complex.I • Completed.term (1 : Completed ℂ 1) 0 = _
    rw [one_term, if_pos rfl]
  have h3 : (ε (c.sum fun D q => algebraMap ℚ ℂ q • ReducedSpace.of ℂ D)).im = 0 := by
    rw [Finsupp.sum, map_sum, Complex.im_sum]
    refine Finset.sum_eq_zero fun D _ => ?_
    rw [map_smul, smul_eq_mul, Complex.mul_im, key D, eq_ratCast, Complex.ratCast_im,
      mul_zero, zero_mul, add_zero]
  rw [← hc, h1, map_smul, smul_eq_mul, hε, if_pos fun c => List.nodup_nil, mul_one,
    Complex.I_im] at h3
  exact one_ne_zero h3

/-- The coefficients of a rational series in a basis consisting of chord diagrams are rational
numbers, whichever basis is taken: if the term of degree `d` is written as a combination of
classes of diagrams that are linearly independent, the coefficients are rational. -/
theorem coeff_mem_range_of_isRational [Algebra ℚ R] {x : Completed R k} (hx : x.IsRational)
    (d : ℕ) {ι : Type*} (b : ι → OnCircles k)
    (hb : LinearIndependent R fun i => ReducedSpace.of R (b i)) (c : ι →₀ R)
    (hc : Completed.term x d = c.sum fun i r => r • ReducedSpace.of R (b i)) (i : ι) :
    c i ∈ Set.range (algebraMap ℚ R) := by
  obtain ⟨q, -, hq⟩ := hx d
  exact ReducedSpace.coeff_mem_range_of_linearIndependent R b hb q c (hq.symm.trans hc) i

/-- A series is rational exactly when its coefficients in a basis consisting of chord diagrams
are rational numbers: here the term of every degree `d` is written in classes of diagrams
`b d i` with `d` chords that are linearly independent. -/
theorem isRational_iff_coeff [Algebra ℚ R] (x : Completed R k) {ι : ℕ → Type*}
    (b : ∀ d, ι d → OnCircles k) (hord : ∀ d i, (b d i).order = d)
    (hb : ∀ d, LinearIndependent R fun i => ReducedSpace.of R (b d i)) (c : ∀ d, ι d →₀ R)
    (hc : ∀ d, Completed.term x d = (c d).sum fun i r => r • ReducedSpace.of R (b d i)) :
    x.IsRational ↔ ∀ d i, c d i ∈ Set.range (algebraMap ℚ R) := by
  classical
  constructor
  · intro hx d i
    exact coeff_mem_range_of_isRational hx d (b d) (hb d) (c d) (hc d) i
  · intro h d
    choose r hr using h d
    refine ⟨∑ i ∈ (c d).support, Finsupp.single (b d i) (r i), fun D hD => ?_, ?_⟩
    · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hD)
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hi)]
      exact hord d i
    · rw [← Finsupp.sum_finsetSum_index (h := fun D q => algebraMap ℚ R q • ReducedSpace.of R D)
        (fun D => by rw [map_zero, zero_smul]) (fun D p q => by rw [map_add, add_smul])]
      refine (hc d).trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [Finsupp.sum_single_index (by rw [map_zero, zero_smul]), hr]

/-- A series is rational exactly when it comes, term by term, from a series of unframed diagrams
with rational coefficients, under the change of coefficients that sends the class of a diagram
to the class of the same diagram. -/
theorem isRational_iff_exists_rat [Algebra ℚ R] :
    ∃ φ : ReducedSpace ℚ k →+ ReducedSpace R k,
      (∀ D, φ (ReducedSpace.of ℚ D) = ReducedSpace.of R D) ∧
      ∀ x : Completed R k, x.IsRational
        ↔ ∃ y : Completed ℚ k, ∀ d, Completed.term x d = φ (Completed.term y d) := by
  obtain ⟨φ, hφ, hφs⟩ := ReducedSpace.exists_addMonoidHom_of_rat R k
  refine ⟨φ, hφ, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · choose q hq hqx using hx
    have hmem : ∀ d, ((q d).sum fun D r => r • ReducedSpace.of ℚ D)
        ∈ ReducedSpace.degree ℚ k d := by
      intro d
      refine Submodule.sum_mem _ fun D hD => Submodule.smul_mem _ _ ?_
      rw [← hq d D hD]
      exact ReducedSpace.of_mem_degree ℚ D
    refine ⟨fun d => ⟨_, hmem d⟩, fun d => ?_⟩
    refine (hqx d).trans ?_
    show _ = φ ((q d).sum fun D r => r • ReducedSpace.of ℚ D)
    rw [map_finsuppSum]
    exact Finsupp.sum_congr fun D _ => by rw [hφs, hφ]
  · rintro ⟨y, hy⟩ d
    obtain ⟨c, hc, hcy⟩ := isRational_of_rat y d
    refine ⟨c, hc, (hy d).trans ?_⟩
    rw [show Completed.term y d = c.sum fun D q => algebraMap ℚ ℚ q • ReducedSpace.of ℚ D
      from hcy, map_finsuppSum]
    exact Finsupp.sum_congr fun D _ => by rw [hφs, hφ, eq_ratCast (algebraMap ℚ ℚ), Rat.cast_id]

/-- In degree two: if the term of degree two of a rational series is a multiple of the diagram
of two crossing chords, the multiple is a rational one. -/
theorem coeff_cross_of_isRational [Algebra ℚ R] {x : Completed R 1} (hx : x.IsRational) (c : R)
    (hc : Completed.term x 2
      = c • ReducedSpace.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) :
    c ∈ Set.range (algebraMap ℚ R) := by
  have hb : LinearIndependent R fun _ : Unit =>
      ReducedSpace.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) := by
    obtain ⟨ε, hε⟩ := ReducedSpace.exists_linearMap_cross R (0 : Fin 1)
    refine Fintype.linearIndependent_iff.mpr fun g hg i => ?_
    have h1 := congrArg ε hg
    rw [Finset.univ_unique, Finset.sum_singleton, map_smul, map_zero,
      hε ![[0, 1, 0, 1]] (by decide), if_pos (by decide), smul_eq_mul, mul_one] at h1
    rw [Subsingleton.elim i default]
    exact h1
  have h := coeff_mem_range_of_isRational hx 2 (fun _ : Unit => OnCircles.mk ![[0, 1, 0, 1]]
    (by decide)) hb (Finsupp.single () c)
    (by
      rw [Finsupp.sum_single_index (h := fun _ r => r • ReducedSpace.of R _) (zero_smul R _)]
      exact hc) ()
  rwa [Finsupp.single_eq_same] at h

/-- A series whose term of degree two is the diagram of two crossing chords times the imaginary
unit is not rational, whatever its other terms are. -/
theorem not_isRational_of_term_two_eq_I_smul_cross (x : Completed ℂ 1)
    (hc : Completed.term x 2
      = Complex.I • ReducedSpace.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) :
    ¬ x.IsRational := by
  intro hx
  obtain ⟨q, hq⟩ := coeff_cross_of_isRational hx Complex.I hc
  have h := congrArg Complex.im hq
  rw [eq_ratCast, Complex.ratCast_im, Complex.I_im] at h
  exact zero_ne_one h

/-! ### Rational series of framed diagrams -/

/-- Over the rational numbers every series of framed diagrams is rational. -/
theorem space_isRational_of_rat (x : Space.Completed ℚ k) : x.IsRational := by
  intro d
  have h : Space.Completed.term x d ∈ Space.degree ℚ k d := (x d).2
  unfold Space.degree at h
  rw [Finsupp.mem_span_image_iff_linearCombination] at h
  obtain ⟨c, hc, hcx⟩ := h
  refine ⟨c, fun D hD => (Finsupp.mem_supported _ _).mp hc (Finset.mem_coe.mpr hD), ?_⟩
  refine Eq.trans hcx.symm ?_
  rw [Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun D _ => ?_
  rw [eq_ratCast, Rat.cast_id]

/-- The unit series of framed diagrams is rational. -/
theorem space_isRational_one [Algebra ℚ R] : (1 : Space.Completed R 1).IsRational := by
  intro d
  by_cases hd : d = 0
  · subst hd
    refine ⟨Finsupp.single (OnCircles.mk (fun _ => []) isCode_empty) 1, fun D hD => ?_, ?_⟩
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hD)]
      exact OnCircles.order_mk_empty
    · rw [Finsupp.sum_single_index (by rw [map_zero, zero_smul]), map_one, one_smul]
      exact (space_one_term 0).trans (if_pos rfl)
  · refine ⟨0, fun D hD => ?_, ?_⟩
    · rw [Finsupp.support_zero] at hD
      exact absurd hD (Finset.notMem_empty D)
    · rw [Finsupp.sum_zero_index]
      exact (space_one_term d).trans (if_neg hd)

/-- The sum of two rational series of framed diagrams is rational. -/
theorem space_isRational_add [Algebra ℚ R] {x y : Space.Completed R k} (hx : x.IsRational)
    (hy : y.IsRational) : (x + y).IsRational := by
  intro d
  obtain ⟨c, hc, hcx⟩ := hx d
  obtain ⟨e, he, hey⟩ := hy d
  refine ⟨c + e, fun D hD => ?_, ?_⟩
  · rcases Finset.mem_union.mp (Finsupp.support_add hD) with h | h
    · exact hc D h
    · exact he D h
  · have h : ((x + y) d : Space R k) = (x d : Space R k) + (y d : Space R k) := rfl
    rw [h, hcx, hey, Finsupp.sum_add_index' (fun D => by rw [map_zero, zero_smul])
      (fun D q r => by rw [map_add, add_smul])]

/-- A rational multiple of a rational series of framed diagrams is rational. -/
theorem space_isRational_smul [Algebra ℚ R] (q : ℚ) {x : Space.Completed R k}
    (hx : x.IsRational) : (algebraMap ℚ R q • x).IsRational := by
  intro d
  obtain ⟨c, hc, hcx⟩ := hx d
  refine ⟨q • c, fun D hD => hc D (Finsupp.support_smul hD), ?_⟩
  have h : ((algebraMap ℚ R q • x) d : Space R k) = algebraMap ℚ R q • (x d : Space R k) := rfl
  rw [h, hcx, Finsupp.smul_sum, Finsupp.sum_smul_index' (fun D => by rw [map_zero, zero_smul])]
  refine Finsupp.sum_congr fun D _ => ?_
  rw [smul_eq_mul, map_mul, mul_smul]

/-- The unit series of framed diagrams times the imaginary unit is not rational. -/
theorem space_not_isRational_I_smul_one :
    ¬ (Complex.I • (1 : Space.Completed ℂ 1)).IsRational := by
  intro h
  obtain ⟨c, -, hc⟩ := h 0
  obtain ⟨ε, hε⟩ := Space.exists_linearMap_of_feet ℂ (k := 1) fun _ => (1 : ℂ)
  have key : ∀ D : OnCircles 1, (ε (Space.of ℂ D)).im = 0 := by
    intro D
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    rw [hε]
    exact Complex.one_im
  have h1 : ((Complex.I • (1 : Space.Completed ℂ 1)) 0 : Space ℂ 1)
      = Complex.I • Space.of ℂ (OnCircles.mk (fun _ => []) isCode_empty) := by
    show Complex.I • Space.Completed.term (1 : Space.Completed ℂ 1) 0 = _
    rw [space_one_term, if_pos rfl]
  have h3 : (ε (c.sum fun D q => algebraMap ℚ ℂ q • Space.of ℂ D)).im = 0 := by
    rw [Finsupp.sum, map_sum, Complex.im_sum]
    refine Finset.sum_eq_zero fun D _ => ?_
    rw [map_smul, smul_eq_mul, Complex.mul_im, key D, eq_ratCast, Complex.ratCast_im,
      mul_zero, zero_mul, add_zero]
  rw [← hc, h1, map_smul, smul_eq_mul, hε, mul_one, Complex.I_im] at h3
  exact one_ne_zero h3

/-- The two notions of rationality agree under the projection: the series of unframed diagrams
obtained term by term from a rational series of framed diagrams is rational. -/
theorem isRational_of_space_isRational [Algebra ℚ R] {x : Space.Completed R k}
    (hx : x.IsRational) {y : Completed R k}
    (hy : ∀ d, Completed.term y d = Space.toReduced R k (Space.Completed.term x d)) :
    y.IsRational := by
  intro d
  obtain ⟨c, hc, hcx⟩ := hx d
  refine ⟨c, hc, (hy d).trans ?_⟩
  rw [show Space.Completed.term x d = c.sum fun D q => algebraMap ℚ R q • Space.of R D from hcx,
    map_finsuppSum]
  exact Finsupp.sum_congr fun D _ => by rw [map_smul, Space.toReduced_of]

/-- Conversely every rational series of unframed diagrams is obtained term by term from a
rational series of framed diagrams. -/
theorem exists_space_isRational_of_isRational [Algebra ℚ R] {y : Completed R k}
    (hy : y.IsRational) :
    ∃ x : Space.Completed R k, x.IsRational ∧
      ∀ d, Completed.term y d = Space.toReduced R k (Space.Completed.term x d) := by
  choose c hc hcy using hy
  have hmem : ∀ d, ((c d).sum fun D q => algebraMap ℚ R q • Space.of R D)
      ∈ Space.degree R k d := by
    intro d
    refine Submodule.sum_mem _ fun D hD => Submodule.smul_mem _ _ ?_
    rw [← hc d D hD]
    exact Space.of_mem_degree R D
  refine ⟨fun d => ⟨_, hmem d⟩, fun d => ⟨c d, hc d, rfl⟩, fun d => (hcy d).trans ?_⟩
  show _ = Space.toReduced R k ((c d).sum fun D q => algebraMap ℚ R q • Space.of R D)
  rw [map_finsuppSum]
  exact Finsupp.sum_congr fun D _ => by rw [map_smul, Space.toReduced_of]

/-- The coefficients of a rational series of framed diagrams in classes of diagrams that are
linearly independent, for instance in a basis consisting of chord diagrams, are rational. -/
theorem space_coeff_mem_range_of_isRational [Algebra ℚ R] {x : Space.Completed R k}
    (hx : x.IsRational) (d : ℕ) {ι : Type*} (b : ι → OnCircles k)
    (hb : LinearIndependent R fun i => Space.of R (b i)) (c : ι →₀ R)
    (hc : Space.Completed.term x d = c.sum fun i r => r • Space.of R (b i)) (i : ι) :
    c i ∈ Set.range (algebraMap ℚ R) := by
  obtain ⟨q, -, hq⟩ := hx d
  exact Space.coeff_mem_range_of_linearIndependent R b hb q c (hq.symm.trans hc) i

/-- A series of framed diagrams is rational exactly when it comes, term by term, from a series
of framed diagrams with rational coefficients, under the change of coefficients that sends the
class of a diagram to the class of the same diagram. -/
theorem space_isRational_iff_exists_rat [Algebra ℚ R] :
    ∃ φ : Space ℚ k →+ Space R k,
      (∀ D, φ (Space.of ℚ D) = Space.of R D) ∧
      ∀ x : Space.Completed R k, x.IsRational
        ↔ ∃ y : Space.Completed ℚ k,
            ∀ d, Space.Completed.term x d = φ (Space.Completed.term y d) := by
  obtain ⟨φ, hφ, hφs⟩ := Space.exists_addMonoidHom_of_rat R k
  refine ⟨φ, hφ, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · choose q hq hqx using hx
    have hmem : ∀ d, ((q d).sum fun D r => r • Space.of ℚ D) ∈ Space.degree ℚ k d := by
      intro d
      refine Submodule.sum_mem _ fun D hD => Submodule.smul_mem _ _ ?_
      rw [← hq d D hD]
      exact Space.of_mem_degree ℚ D
    refine ⟨fun d => ⟨_, hmem d⟩, fun d => ?_⟩
    refine (hqx d).trans ?_
    show _ = φ ((q d).sum fun D r => r • Space.of ℚ D)
    rw [map_finsuppSum]
    exact Finsupp.sum_congr fun D _ => by rw [hφs, hφ]
  · rintro ⟨y, hy⟩ d
    obtain ⟨c, hc, hcy⟩ := space_isRational_of_rat y d
    refine ⟨c, hc, (hy d).trans ?_⟩
    rw [show Space.Completed.term y d = c.sum fun D q => algebraMap ℚ ℚ q • Space.of ℚ D
      from hcy, map_finsuppSum]
    exact Finsupp.sum_congr fun D _ => by rw [hφs, hφ, eq_ratCast (algebraMap ℚ ℚ), Rat.cast_id]

/-! ### Rational series are closed under connected sums and products -/

/-- A finite sum of rational combinations of classes of unframed diagrams with `n` chords is
such a combination. -/
theorem exists_rat_sum [Algebra ℚ R] {ι : Type*} (s : Finset ι) (v : ι → ReducedSpace R k)
    (n : ℕ)
    (h : ∀ j ∈ s, ∃ f : OnCircles k →₀ ℚ, (∀ E ∈ f.support, E.order = n) ∧
      v j = f.sum fun E r => algebraMap ℚ R r • ReducedSpace.of R E) :
    ∃ f : OnCircles k →₀ ℚ, (∀ E ∈ f.support, E.order = n) ∧
      ∑ j ∈ s, v j = f.sum fun E r => algebraMap ℚ R r • ReducedSpace.of R E := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, fun E hE => absurd hE (by rw [Finsupp.support_zero]; exact Finset.notMem_empty E),
      by rw [Finset.sum_empty, Finsupp.sum_zero_index]⟩
  | insert j s hj ih =>
    obtain ⟨f₁, hf₁, hv₁⟩ := h j (Finset.mem_insert_self j s)
    obtain ⟨f₂, hf₂, hv₂⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨f₁ + f₂, fun E hE => ?_, ?_⟩
    · rcases Finset.mem_union.mp (Finsupp.support_add hE) with h' | h'
      · exact hf₁ E h'
      · exact hf₂ E h'
    · rw [Finset.sum_insert hj, hv₁, hv₂,
        Finsupp.sum_add_index' (fun D => by rw [map_zero, zero_smul])
          (fun D q r => by rw [map_add, add_smul])]

/-- The connected sum of two rational series of unframed diagrams is rational. -/
theorem isRational_connectedSum [Algebra ℚ R] (i : Fin k) {a : Completed R 1}
    {x : Completed R k} (ha : a.IsRational) (hx : x.IsRational) :
    (Completed.connectedSum i a x).IsRational := by
  classical
  have key : ∀ (A : OnCircles 1) (D : OnCircles k), ∃ E : OnCircles k,
      E.order = A.order + D.order ∧
      ReducedSpace.connectedSum i (ReducedSpace.of R A) (ReducedSpace.of R D)
        = ReducedSpace.of R E := by
    intro A D
    obtain ⟨u, hu, rfl⟩ := A.exists_mk
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    refine ⟨OnCircles.mk (sumWords i u w) (IsCode.sumWords i hu hw),
      OnCircles.order_mk_spliceWords i hu hw _, ?_⟩
    rw [ReducedSpace.connectedSum_of_mk, ReducedSpace.ofWords_of_isCode]
  choose E hE₁ hE₂ using key
  intro n
  refine exists_rat_sum (Finset.antidiagonal n)
    (fun p => ReducedSpace.connectedSum i (Completed.term a p.1) (Completed.term x p.2)) n ?_
  intro p hp
  obtain ⟨c, hc, hca⟩ := ha p.1
  obtain ⟨e, he, hex⟩ := hx p.2
  have hsum : ReducedSpace.connectedSum i (Completed.term a p.1) (Completed.term x p.2)
      = ∑ z ∈ c.support ×ˢ e.support,
          algebraMap ℚ R (c z.1 * e z.2) • ReducedSpace.of R (E z.1 z.2) := by
    rw [show Completed.term a p.1 = c.sum fun A r => algebraMap ℚ R r • ReducedSpace.of R A
      from hca, show Completed.term x p.2
        = e.sum fun D r => algebraMap ℚ R r • ReducedSpace.of R D from hex,
      Finset.sum_product_right, Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [map_smul, map_sum, LinearMap.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [map_smul, LinearMap.smul_apply, hE₂, smul_smul, map_mul, mul_comm]
  rw [hsum]
  refine exists_rat_sum (c.support ×ˢ e.support) _ n fun z hz => ?_
  obtain ⟨hz₁, hz₂⟩ := Finset.mem_product.mp hz
  refine ⟨Finsupp.single (E z.1 z.2) (c z.1 * e z.2), fun F hF => ?_, ?_⟩
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hF), hE₁, hc z.1 hz₁,
      he z.2 hz₂]
    exact Finset.mem_antidiagonal.mp hp
  · rw [Finsupp.sum_single_index (by rw [map_zero, zero_smul])]

/-- The product of two rational series of unframed diagrams on one circle is rational. -/
theorem isRational_mul [Algebra ℚ R] {a b : Completed R 1} (ha : a.IsRational)
    (hb : b.IsRational) : (a * b).IsRational :=
  isRational_connectedSum 0 ha hb

/-- A finite sum of rational combinations of classes of framed diagrams with `n` chords is
such a combination. -/
theorem space_exists_rat_sum [Algebra ℚ R] {ι : Type*} (s : Finset ι) (v : ι → Space R k)
    (n : ℕ)
    (h : ∀ j ∈ s, ∃ f : OnCircles k →₀ ℚ, (∀ E ∈ f.support, E.order = n) ∧
      v j = f.sum fun E r => algebraMap ℚ R r • Space.of R E) :
    ∃ f : OnCircles k →₀ ℚ, (∀ E ∈ f.support, E.order = n) ∧
      ∑ j ∈ s, v j = f.sum fun E r => algebraMap ℚ R r • Space.of R E := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, fun E hE => absurd hE (by rw [Finsupp.support_zero]; exact Finset.notMem_empty E),
      by rw [Finset.sum_empty, Finsupp.sum_zero_index]⟩
  | insert j s hj ih =>
    obtain ⟨f₁, hf₁, hv₁⟩ := h j (Finset.mem_insert_self j s)
    obtain ⟨f₂, hf₂, hv₂⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨f₁ + f₂, fun E hE => ?_, ?_⟩
    · rcases Finset.mem_union.mp (Finsupp.support_add hE) with h' | h'
      · exact hf₁ E h'
      · exact hf₂ E h'
    · rw [Finset.sum_insert hj, hv₁, hv₂,
        Finsupp.sum_add_index' (fun D => by rw [map_zero, zero_smul])
          (fun D q r => by rw [map_add, add_smul])]

/-- The connected sum of two rational series of framed diagrams is rational. -/
theorem space_isRational_connectedSum [Algebra ℚ R] (i : Fin k) {a : Space.Completed R 1}
    {x : Space.Completed R k} (ha : a.IsRational) (hx : x.IsRational) :
    (Space.Completed.connectedSum i a x).IsRational := by
  classical
  have key : ∀ (A : OnCircles 1) (D : OnCircles k), ∃ E : OnCircles k,
      E.order = A.order + D.order ∧
      Space.connectedSum i (Space.of R A) (Space.of R D)
        = Space.of R E := by
    intro A D
    obtain ⟨u, hu, rfl⟩ := A.exists_mk
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    refine ⟨OnCircles.mk (sumWords i u w) (IsCode.sumWords i hu hw),
      OnCircles.order_mk_spliceWords i hu hw _, ?_⟩
    rw [Space.connectedSum_of_mk, Space.ofWords_of_isCode]
  choose E hE₁ hE₂ using key
  intro n
  refine space_exists_rat_sum (Finset.antidiagonal n)
    (fun p => Space.connectedSum i (Space.Completed.term a p.1) (Space.Completed.term x p.2)) n ?_
  intro p hp
  obtain ⟨c, hc, hca⟩ := ha p.1
  obtain ⟨e, he, hex⟩ := hx p.2
  have hsum : Space.connectedSum i (Space.Completed.term a p.1) (Space.Completed.term x p.2)
      = ∑ z ∈ c.support ×ˢ e.support,
          algebraMap ℚ R (c z.1 * e z.2) • Space.of R (E z.1 z.2) := by
    rw [show Space.Completed.term a p.1 = c.sum fun A r => algebraMap ℚ R r • Space.of R A
      from hca, show Space.Completed.term x p.2
        = e.sum fun D r => algebraMap ℚ R r • Space.of R D from hex,
      Finset.sum_product_right, Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [map_smul, map_sum, LinearMap.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [map_smul, LinearMap.smul_apply, hE₂, smul_smul, map_mul, mul_comm]
  rw [hsum]
  refine space_exists_rat_sum (c.support ×ˢ e.support) _ n fun z hz => ?_
  obtain ⟨hz₁, hz₂⟩ := Finset.mem_product.mp hz
  refine ⟨Finsupp.single (E z.1 z.2) (c z.1 * e z.2), fun F hF => ?_, ?_⟩
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hF), hE₁, hc z.1 hz₁,
      he z.2 hz₂]
    exact Finset.mem_antidiagonal.mp hp
  · rw [Finsupp.sum_single_index (by rw [map_zero, zero_smul])]

/-- The product of two rational series of framed diagrams on one circle is rational. -/
theorem space_isRational_mul [Algebra ℚ R] {a b : Space.Completed R 1} (ha : a.IsRational)
    (hb : b.IsRational) : (a * b).IsRational :=
  space_isRational_connectedSum 0 ha hb

end CompletionSanity

end ChordDiagram
