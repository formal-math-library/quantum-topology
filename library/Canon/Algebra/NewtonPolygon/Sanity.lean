/-
Tests for Newton polygons of polynomials in two variables and their sides.
-/
import Canon.Algebra.NewtonPolygon
import Canon.Algebra.NewtonPolygon.Laurent
import Canon.Algebra.Slope
import Canon.Lemmas.NewtonPolygon.ExposedFace
import Canon.Lemmas.NewtonPolygon.FigureEight
import Mathlib.Analysis.Convex.Topology

/-!
# Tests for `MvPolynomial.newtonPolygon` and `MvPolynomial.IsNewtonSide`

Values of the polygon (empty for `0`, a point for a monomial, with `X 0` on the horizontal and
`X 1` on the vertical axis; a segment for `X 0 - 1` and for `X 0 * X 1 ^ 6 + 1`; the unit square
for `(1 + X 0) * (1 + X 1)`; a rhombus for the figure-eight polynomial without its abelian
factor and for the polynomial `A_Hyp` of the figure-eight knot), general properties (convex, compact, contained in the first quadrant, unchanged by a
non-zero constant factor or a change of sign), a characterisation of the sides by inequalities
between integers, and the complete lists of sides of the A-polynomials of the unknot, the trefoil
and the figure-eight knot (with and without the abelian factor), of its polynomial `A_Hyp`, of
the unit square, and of a polynomial with collinear exponent pairs.  The slopes of the Newton
polygon of the same polynomial read as a Laurent polynomial (`Skein.newtonPolygon`) are the
directions of the sides.
-/

namespace MvPolynomial

open PlaneConvex

open scoped OnePoint

variable {R : Type*} [CommSemiring R]

/-- Value. The zero polynomial has the empty polygon. -/
theorem newtonPolygon_zero : newtonPolygon (0 : MvPolynomial (Fin 2) R) = ∅ := by
  simp [newtonPolygon]

/-- Property. The polygon is empty only for the zero polynomial. -/
theorem newtonPolygon_eq_empty_iff (p : MvPolynomial (Fin 2) R) : newtonPolygon p = ∅ ↔ p = 0 := by
  unfold newtonPolygon
  rw [convexHull_eq_empty, Set.image_eq_empty, Finset.coe_eq_empty, support_eq_empty]

/-- Property. Every exponent vector of the support gives a point of the polygon. -/
theorem mem_newtonPolygon_of_mem_support (p : MvPolynomial (Fin 2) R) {e : Fin 2 →₀ ℕ}
    (he : e ∈ p.support) : ((e 0 : ℝ), (e 1 : ℝ)) ∈ newtonPolygon p :=
  subset_convexHull ℝ _ ⟨e, he, rfl⟩

/-- Property. The polygon is convex. -/
theorem convex_newtonPolygon (p : MvPolynomial (Fin 2) R) : Convex ℝ (newtonPolygon p) :=
  convex_convexHull ℝ _

/-- Property. The polygon is compact. -/
theorem isCompact_newtonPolygon (p : MvPolynomial (Fin 2) R) : IsCompact (newtonPolygon p) :=
  (p.support.finite_toSet.image _).isCompact_convexHull ℝ

/-- Property. The polygon lies in the first quadrant. -/
theorem nonneg_of_mem_newtonPolygon (p : MvPolynomial (Fin 2) R) {q : ℝ × ℝ}
    (hq : q ∈ newtonPolygon p) : 0 ≤ q.1 ∧ 0 ≤ q.2 := by
  have hconv : Convex ℝ {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} := by
    intro a ha b hb s t hs ht _
    exact ⟨add_nonneg (mul_nonneg hs ha.1) (mul_nonneg ht hb.1),
      add_nonneg (mul_nonneg hs ha.2) (mul_nonneg ht hb.2)⟩
  refine convexHull_min ?_ hconv hq
  rintro _ ⟨e, _, rfl⟩
  exact ⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩

/-- Property. Multiplying by a non-zero constant does not change the polygon. -/
theorem newtonPolygon_C_mul {S : Type*} [CommRing S] [IsDomain S] {c : S} (hc : c ≠ 0)
    (p : MvPolynomial (Fin 2) S) : newtonPolygon (C c * p) = newtonPolygon p := by
  unfold newtonPolygon
  rw [C_mul', support_smul_eq hc]

/-- Property. A polynomial and its opposite have the same polygon. -/
theorem newtonPolygon_neg {S : Type*} [CommRing S] (p : MvPolynomial (Fin 2) S) :
    newtonPolygon (-p) = newtonPolygon p := by
  unfold newtonPolygon
  rw [support_neg]

/-- Value. The polygon of the monomial `X 0 ^ i * X 1 ^ j` is the point `(i, j)`: the exponent of
`X 0` is the first coordinate and the exponent of `X 1` the second. -/
theorem newtonPolygon_X_pow_mul_X_pow (i j : ℕ) :
    newtonPolygon (X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) ℤ) = {((i : ℝ), (j : ℝ))} := by
  unfold newtonPolygon
  rw [X0_pow_mul_X1_pow, support_monomial, if_neg one_ne_zero]
  simp

/-- Value. The polygon of `X 0` is the point `(1, 0)`. -/
theorem newtonPolygon_X_zero : newtonPolygon (X 0 : MvPolynomial (Fin 2) ℤ) = {(1, 0)} := by
  have h := newtonPolygon_X_pow_mul_X_pow 1 0
  simpa using h

/-- Value. The polygon of `X 1` is the point `(0, 1)`. -/
theorem newtonPolygon_X_one : newtonPolygon (X 1 : MvPolynomial (Fin 2) ℤ) = {(0, 1)} := by
  have h := newtonPolygon_X_pow_mul_X_pow 0 1
  simpa using h

/-- Value. The polygon of the constant `1` is the origin. -/
theorem newtonPolygon_one : newtonPolygon (1 : MvPolynomial (Fin 2) ℤ) = {(0, 0)} := by
  have h := newtonPolygon_X_pow_mul_X_pow 0 0
  simpa using h

/-- Value. The polygon of `X 0 - 1`, the A-polynomial of the unknot, is the horizontal segment
from `(0, 0)` to `(1, 0)`. -/
theorem newtonPolygon_X_sub_one :
    newtonPolygon (X 0 - 1 : MvPolynomial (Fin 2) ℤ) = segment ℝ ((0 : ℝ), (0 : ℝ)) (1, 0) := by
  rw [newtonPolygon, image_support_eq, expPairs_X_sub_one, ← convexHull_pair]
  congr 1
  simp [toReal, Set.image_insert_eq]

/-- Value. The polygon of `X 0 * X 1 ^ 6 + 1`, the non-abelian factor of the A-polynomial of the
trefoil, is the segment from `(0, 0)` to `(1, 6)`. -/
theorem newtonPolygon_trefoil_factor :
    newtonPolygon (X 0 * X 1 ^ 6 + 1 : MvPolynomial (Fin 2) ℤ) =
      segment ℝ ((0 : ℝ), (0 : ℝ)) (1, 6) := by
  rw [newtonPolygon, image_support_eq, expPairs_trefoil_factor, ← convexHull_pair]
  congr 1
  simp [toReal, Set.image_insert_eq]

/-- Value. The polygon of `(1 + X 0) * (1 + X 1)` is the filled unit square. -/
theorem newtonPolygon_square :
    newtonPolygon ((1 + X 0) * (1 + X 1) : MvPolynomial (Fin 2) ℤ) =
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1} := by
  rw [newtonPolygon, image_support_eq, expPairs_square]
  have himage : toReal '' (({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) =
      {((0 : ℝ), (0 : ℝ)), (1, 0), (0, 1), (1, 1)} := by
    simp [toReal, Set.image_insert_eq]
  rw [himage]
  apply Set.Subset.antisymm
  · have hconv : Convex ℝ {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1} := by
      intro a ha b hb s t hs ht hst
      obtain ⟨a1, a2, a3, a4⟩ := ha
      obtain ⟨b1, b2, b3, b4⟩ := hb
      simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      refine ⟨by positivity, by nlinarith, by positivity, by nlinarith⟩
    refine convexHull_min ?_ hconv
    rintro q (rfl | rfl | rfl | rfl) <;> norm_num
  · rintro ⟨x, y⟩ ⟨hx0, hx1, hy0, hy1⟩
    have hbot : ((x, 0) : ℝ × ℝ) ∈ convexHull ℝ {((0 : ℝ), (0 : ℝ)), (1, 0), (0, 1), (1, 1)} := by
      have hseg : ((x, 0) : ℝ × ℝ) ∈ segment ℝ ((0 : ℝ), (0 : ℝ)) (1, 0) :=
        mem_segment_iff.2 ⟨x, hx0, hx1, by simp, by simp⟩
      exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) hseg
    have htop : ((x, 1) : ℝ × ℝ) ∈ convexHull ℝ {((0 : ℝ), (0 : ℝ)), (1, 0), (0, 1), (1, 1)} := by
      have hseg : ((x, 1) : ℝ × ℝ) ∈ segment ℝ ((0 : ℝ), (1 : ℝ)) (1, 1) :=
        mem_segment_iff.2 ⟨x, hx0, hx1, by simp, by simp⟩
      exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) hseg
    have hseg : ((x, y) : ℝ × ℝ) ∈ segment ℝ ((x, 0) : ℝ × ℝ) (x, 1) :=
      mem_segment_iff.2 ⟨y, hy0, hy1, by simp, by simp⟩
    exact (convex_convexHull ℝ _).segment_subset hbot htop hseg

/-- Value. The polygon of `ℓ - ℓm² - m⁴ - 2ℓm⁴ - ℓ²m⁴ - ℓm⁶ + ℓm⁸`, the A-polynomial of the
figure-eight knot without its abelian factor, with `ℓ = X 0` and `m = X 1`, is the filled rhombus
with corners `(1, 0)`, `(0, 4)`, `(1, 8)` and `(2, 4)`. -/
theorem newtonPolygon_figureEight_factor :
    newtonPolygon (X 0 - X 0 * X 1 ^ 2 - X 1 ^ 4 - 2 * X 0 * X 1 ^ 4 - X 0 ^ 2 * X 1 ^ 4
        - X 0 * X 1 ^ 6 + X 0 * X 1 ^ 8 : MvPolynomial (Fin 2) ℤ) =
      {q : ℝ × ℝ | 4 * |q.1 - 1| + |q.2 - 4| ≤ 4} := by
  rw [newtonPolygon, image_support_eq, expPairs_figureEight_factor, ← convexHull_rhombus]
  congr 1
  simp [toReal, Set.image_insert_eq]

/-- Criterion. The segment joining two lattice points `u` and `v` is a side of the polygon of `p`
exactly when `u ≠ v`, both are exponent pairs of `p`, all exponent pairs lie on one side of the
line through `u` and `v` (the cross products of `v - u` with the vectors from `u` to the exponent
pairs have a constant sign), and the exponent pairs on that line lie between `u` and `v`. -/
theorem isNewtonSide_iff_forall_support (p : MvPolynomial (Fin 2) R) (u v : ℤ × ℤ) :
    IsNewtonSide p u v ↔
      u ≠ v ∧ (∃ e ∈ p.support, ((e 0 : ℤ), (e 1 : ℤ)) = u) ∧
        (∃ e ∈ p.support, ((e 0 : ℤ), (e 1 : ℤ)) = v) ∧
        ((∀ e ∈ p.support, 0 ≤ (v.1 - u.1) * (e 1 - u.2) - (v.2 - u.2) * (e 0 - u.1)) ∨
          ∀ e ∈ p.support, (v.1 - u.1) * (e 1 - u.2) - (v.2 - u.2) * (e 0 - u.1) ≤ 0) ∧
        ∀ e ∈ p.support, (v.1 - u.1) * (e 1 - u.2) - (v.2 - u.2) * (e 0 - u.1) = 0 →
          0 ≤ (e 0 - u.1) * (v.1 - u.1) + (e 1 - u.2) * (v.2 - u.2) ∧
            (e 0 - u.1) * (v.1 - u.1) + (e 1 - u.2) * (v.2 - u.2) ≤
              (v.1 - u.1) * (v.1 - u.1) + (v.2 - u.2) * (v.2 - u.2) :=
  ne_and_isExposed_iff_forall_support p u v

/-- Property. A side may be read from either end. -/
theorem isNewtonSide_comm (p : MvPolynomial (Fin 2) R) (u v : ℤ × ℤ) :
    IsNewtonSide p u v ↔ IsNewtonSide p v u := by
  unfold IsNewtonSide
  rw [segment_symm, ne_comm]

/-- Property. A polynomial and its opposite have the same sides. -/
theorem isNewtonSide_neg {S : Type*} [CommRing S] (p : MvPolynomial (Fin 2) S) (u v : ℤ × ℤ) :
    IsNewtonSide (-p) u v ↔ IsNewtonSide p u v := by
  unfold IsNewtonSide
  rw [newtonPolygon_neg]

/-- Property. The end points of a side are exponent pairs of the polynomial: a side joins two
vertices of the polygon. -/
theorem IsNewtonSide.exists_mem_support {p : MvPolynomial (Fin 2) R} {u v : ℤ × ℤ}
    (h : IsNewtonSide p u v) : ∃ e ∈ p.support, u = ((e 0 : ℤ), (e 1 : ℤ)) := by
  obtain ⟨e, he, rfl⟩ := ((isNewtonSide_iff_forall_support p u v).1 h).2.1
  exact ⟨e, he, rfl⟩

/-- Property. A side is contained in the polygon. -/
theorem IsNewtonSide.segment_subset {p : MvPolynomial (Fin 2) R} {u v : ℤ × ℤ}
    (h : IsNewtonSide p u v) :
    segment ℝ (((u.1 : ℝ), (u.2 : ℝ)) : ℝ × ℝ) ((v.1 : ℝ), (v.2 : ℝ)) ⊆ newtonPolygon p :=
  h.2.subset

/-- Non-example. The zero polynomial has no side. -/
theorem not_isNewtonSide_zero (u v : ℤ × ℤ) : ¬ IsNewtonSide (0 : MvPolynomial (Fin 2) R) u v := by
  intro h
  obtain ⟨e, he, _⟩ := h.exists_mem_support
  simp at he

/-- Non-example. A monomial has no side: its polygon is a point. -/
theorem not_isNewtonSide_monomial (i j : ℕ) (u v : ℤ × ℤ) :
    ¬ IsNewtonSide (X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) ℤ) u v := by
  intro h
  obtain ⟨e, he, hu⟩ := h.exists_mem_support
  obtain ⟨e', he', hv⟩ := ((isNewtonSide_comm _ u v).1 h).exists_mem_support
  rw [X0_pow_mul_X1_pow, support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at he he'
  exact h.1 (by rw [hu, hv, he, he'])

/-- Example. The polygon of `X 0 - 1`, the A-polynomial of the unknot, has exactly one side, the
segment from `(0, 0)` to `(1, 0)`. -/
theorem isNewtonSide_X_sub_one_iff (u v : ℤ × ℤ) :
    IsNewtonSide (X 0 - 1 : MvPolynomial (Fin 2) ℤ) u v ↔
      (u = (0, 0) ∧ v = (1, 0)) ∨ (u = (1, 0) ∧ v = (0, 0)) := by
  rw [IsNewtonSide, newtonPolygon, ne_and_isExposed_iff_mem_edges, expPairs_X_sub_one, edges_X_sub_one]
  simp

/-- Example. The polygon of `(X 0 - 1) * (X 0 * X 1 ^ 6 + 1)`, the A-polynomial of the trefoil, is
a parallelogram with four sides. -/
theorem isNewtonSide_trefoil_iff (u v : ℤ × ℤ) :
    IsNewtonSide ((X 0 - 1) * (X 0 * X 1 ^ 6 + 1) : MvPolynomial (Fin 2) ℤ) u v ↔
      (u, v) ∈ ({((0, 0), (1, 0)), ((1, 0), (0, 0)), ((1, 0), (2, 6)), ((2, 6), (1, 0)),
        ((2, 6), (1, 6)), ((1, 6), (2, 6)), ((1, 6), (0, 0)), ((0, 0), (1, 6))} :
        Finset ((ℤ × ℤ) × (ℤ × ℤ))) := by
  rw [IsNewtonSide, newtonPolygon, ne_and_isExposed_iff_mem_edges, expPairs_trefoil, edges_trefoil]

/-- Example. The polygon of the A-polynomial of the figure-eight knot, with the abelian factor, is
a hexagon. -/
theorem isNewtonSide_figureEight_iff (u v : ℤ × ℤ) :
    IsNewtonSide ((X 0 - 1) *
      (X 0 * (X 1 ^ 8 - X 1 ^ 6 - 2 * X 1 ^ 4 - X 1 ^ 2 + 1) - X 0 ^ 2 * X 1 ^ 4 - X 1 ^ 4) :
      MvPolynomial (Fin 2) ℤ) u v ↔
      (u, v) ∈ ({((0, 4), (1, 0)), ((1, 0), (0, 4)), ((1, 0), (2, 0)), ((2, 0), (1, 0)),
        ((2, 0), (3, 4)), ((3, 4), (2, 0)), ((3, 4), (2, 8)), ((2, 8), (3, 4)),
        ((2, 8), (1, 8)), ((1, 8), (2, 8)), ((1, 8), (0, 4)), ((0, 4), (1, 8))} :
        Finset ((ℤ × ℤ) × (ℤ × ℤ))) := by
  rw [IsNewtonSide, newtonPolygon, ne_and_isExposed_iff_mem_edges, expPairs_figureEight, edges_figureEight]

/-- Example. The polygon of `(1 + X 0) * (1 + X 1)` is the unit square; its sides are the four
edges of the square. -/
theorem isNewtonSide_square_iff (u v : ℤ × ℤ) :
    IsNewtonSide ((1 + X 0) * (1 + X 1) : MvPolynomial (Fin 2) ℤ) u v ↔
      (u, v) ∈ ({((0, 0), (1, 0)), ((1, 0), (0, 0)), ((1, 0), (1, 1)), ((1, 1), (1, 0)),
        ((1, 1), (0, 1)), ((0, 1), (1, 1)), ((0, 1), (0, 0)), ((0, 0), (0, 1))} :
        Finset ((ℤ × ℤ) × (ℤ × ℤ))) := by
  rw [IsNewtonSide, newtonPolygon, ne_and_isExposed_iff_mem_edges, expPairs_square, edges_square]

/-- Non-example. A diagonal of the unit square is not a side. -/
theorem not_isNewtonSide_square_diagonal :
    ¬ IsNewtonSide ((1 + X 0) * (1 + X 1) : MvPolynomial (Fin 2) ℤ) (0, 0) (1, 1) := by
  rw [isNewtonSide_square_iff]
  decide

/-- Example and non-example. For `1 + X 0 + X 0 ^ 2` the polygon is the segment from `(0, 0)` to
`(2, 0)`, which is its only side; the shorter segment from `(0, 0)` to the exponent pair `(1, 0)`
is not a side. -/
theorem isNewtonSide_collinear_iff (u v : ℤ × ℤ) :
    IsNewtonSide (1 + X 0 + X 0 ^ 2 : MvPolynomial (Fin 2) ℤ) u v ↔
      (u = (0, 0) ∧ v = (2, 0)) ∨ (u = (2, 0) ∧ v = (0, 0)) := by
  rw [IsNewtonSide, newtonPolygon, ne_and_isExposed_iff_mem_edges, expPairs_collinear, edges_collinear]
  simp

/-- Value. The only slope of a side of the polygon of `X 0 - 1`, the A-polynomial of the unknot,
is `0`. -/
theorem slope_isNewtonSide_X_sub_one (s : OnePoint ℚ) :
    (∃ u v, IsNewtonSide (X 0 - 1 : MvPolynomial (Fin 2) ℤ) u v ∧ Slope.ofSegment u v = s) ↔
      s = ((0 : ℚ) : OnePoint ℚ) := by
  constructor
  · rintro ⟨u, v, h, rfl⟩
    rw [isNewtonSide_X_sub_one_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [Slope.ofSegment, Slope.ofPair]
  · rintro rfl
    exact ⟨(0, 0), (1, 0), (isNewtonSide_X_sub_one_iff _ _).2 (Or.inl ⟨rfl, rfl⟩),
      by norm_num [Slope.ofSegment, Slope.ofPair]⟩

/-- Value. The slopes of the sides of the polygon of `(X 0 - 1) * (X 0 * X 1 ^ 6 + 1)`, the
A-polynomial of the trefoil, are `0` and `6`, the boundary slopes of the trefoil. -/
theorem slope_isNewtonSide_trefoil (s : OnePoint ℚ) :
    (∃ u v, IsNewtonSide ((X 0 - 1) * (X 0 * X 1 ^ 6 + 1) : MvPolynomial (Fin 2) ℤ) u v ∧
        Slope.ofSegment u v = s) ↔
      s = ((0 : ℚ) : OnePoint ℚ) ∨ s = ((6 : ℚ) : OnePoint ℚ) := by
  constructor
  · rintro ⟨u, v, h, rfl⟩
    rw [isNewtonSide_trefoil_iff] at h
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [Slope.ofSegment, Slope.ofPair]
  · rintro (rfl | rfl)
    · exact ⟨(0, 0), (1, 0), (isNewtonSide_trefoil_iff _ _).2 (by decide),
        by norm_num [Slope.ofSegment, Slope.ofPair]⟩
    · exact ⟨(1, 0), (2, 6), (isNewtonSide_trefoil_iff _ _).2 (by decide),
        by norm_num [Slope.ofSegment, Slope.ofPair]⟩

/-- Value. The slopes of the sides of the polygon of the A-polynomial of the figure-eight knot are
`0`, `4` and `-4`, the boundary slopes of the figure-eight knot. -/
theorem slope_isNewtonSide_figureEight (s : OnePoint ℚ) :
    (∃ u v, IsNewtonSide ((X 0 - 1) *
        (X 0 * (X 1 ^ 8 - X 1 ^ 6 - 2 * X 1 ^ 4 - X 1 ^ 2 + 1) - X 0 ^ 2 * X 1 ^ 4 - X 1 ^ 4) :
        MvPolynomial (Fin 2) ℤ) u v ∧ Slope.ofSegment u v = s) ↔
      s = ((0 : ℚ) : OnePoint ℚ) ∨ s = ((4 : ℚ) : OnePoint ℚ) ∨ s = ((-4 : ℚ) : OnePoint ℚ) := by
  constructor
  · rintro ⟨u, v, h, rfl⟩
    rw [isNewtonSide_figureEight_iff] at h
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num [Slope.ofSegment, Slope.ofPair]
  · rintro (rfl | rfl | rfl)
    · exact ⟨(1, 0), (2, 0), (isNewtonSide_figureEight_iff _ _).2 (by decide),
        by norm_num [Slope.ofSegment, Slope.ofPair]⟩
    · exact ⟨(2, 0), (3, 4), (isNewtonSide_figureEight_iff _ _).2 (by decide),
        by norm_num [Slope.ofSegment, Slope.ofPair]⟩
    · exact ⟨(0, 4), (1, 0), (isNewtonSide_figureEight_iff _ _).2 (by decide),
        by norm_num [Slope.ofSegment, Slope.ofPair]⟩

/-- Value. The slopes of the sides of the unit square are `0` and `∞`. -/
theorem slope_isNewtonSide_square (s : OnePoint ℚ) :
    (∃ u v, IsNewtonSide ((1 + X 0) * (1 + X 1) : MvPolynomial (Fin 2) ℤ) u v ∧
        Slope.ofSegment u v = s) ↔
      s = ((0 : ℚ) : OnePoint ℚ) ∨ s = ∞ := by
  constructor
  · rintro ⟨u, v, h, rfl⟩
    rw [isNewtonSide_square_iff] at h
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [Slope.ofSegment, Slope.ofPair]
  · rintro (rfl | rfl)
    · exact ⟨(0, 0), (1, 0), (isNewtonSide_square_iff _ _).2 (by decide),
        by norm_num [Slope.ofSegment, Slope.ofPair]⟩
    · exact ⟨(0, 0), (0, 1), (isNewtonSide_square_iff _ _).2 (by decide),
        by norm_num [Slope.ofSegment, Slope.ofPair]⟩

/-- Example. The sides of the polygon of `ℓ - ℓm² - m⁴ - 2ℓm⁴ - ℓ²m⁴ - ℓm⁶ + ℓm⁸` are the four
edges of the rhombus with corners `(1, 0)`, `(0, 4)`, `(1, 8)` and `(2, 4)`. -/
theorem isNewtonSide_figureEight_factor_iff (u v : ℤ × ℤ) :
    IsNewtonSide (X 0 - X 0 * X 1 ^ 2 - X 1 ^ 4 - 2 * X 0 * X 1 ^ 4 - X 0 ^ 2 * X 1 ^ 4
        - X 0 * X 1 ^ 6 + X 0 * X 1 ^ 8 : MvPolynomial (Fin 2) ℤ) u v ↔
      (u, v) ∈ ({((1, 0), (0, 4)), ((0, 4), (1, 0)), ((0, 4), (1, 8)), ((1, 8), (0, 4)),
        ((1, 8), (2, 4)), ((2, 4), (1, 8)), ((2, 4), (1, 0)), ((1, 0), (2, 4))} :
        Finset ((ℤ × ℤ) × (ℤ × ℤ))) := by
  rw [IsNewtonSide, newtonPolygon, ne_and_isExposed_iff_mem_edges, expPairs_figureEight_factor,
    edges_figureEight_factor]

/-- Value. The slopes of the sides of the polygon of `ℓ - ℓm² - m⁴ - 2ℓm⁴ - ℓ²m⁴ - ℓm⁶ + ℓm⁸`
are `4` and `-4`: without the abelian factor the slope `0` does not occur. -/
theorem slope_isNewtonSide_figureEight_factor (s : OnePoint ℚ) :
    (∃ u v, IsNewtonSide (X 0 - X 0 * X 1 ^ 2 - X 1 ^ 4 - 2 * X 0 * X 1 ^ 4 - X 0 ^ 2 * X 1 ^ 4
        - X 0 * X 1 ^ 6 + X 0 * X 1 ^ 8 : MvPolynomial (Fin 2) ℤ) u v ∧
        Slope.ofSegment u v = s) ↔
      s = ((4 : ℚ) : OnePoint ℚ) ∨ s = ((-4 : ℚ) : OnePoint ℚ) := by
  constructor
  · rintro ⟨u, v, h, rfl⟩
    rw [isNewtonSide_figureEight_factor_iff] at h
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [Slope.ofSegment, Slope.ofPair]
  · rintro (rfl | rfl)
    · exact ⟨(0, 4), (1, 8), (isNewtonSide_figureEight_factor_iff _ _).2 (by decide),
        by norm_num [Slope.ofSegment, Slope.ofPair]⟩
    · exact ⟨(1, 0), (0, 4), (isNewtonSide_figureEight_factor_iff _ _).2 (by decide),
        by norm_num [Slope.ofSegment, Slope.ofPair]⟩

/-- Value. The polygon of `ℓ - 2ℓm - 3ℓm² + 2ℓm³ - m⁴ + 6ℓm⁴ - ℓ²m⁴ + 2ℓm⁵ - 3ℓm⁶ - 2ℓm⁷ + ℓm⁸`,
the polynomial `A_Hyp` of the figure-eight knot for the standard longitude (Purcell, Example
15.40), with `ℓ = X 0` and `m = X 1`, is the same filled rhombus with corners `(1, 0)`, `(0, 4)`,
`(1, 8)` and `(2, 4)` as for the A-polynomial without its abelian factor: the further exponent
pairs `(1, k)` lie on the vertical diagonal. -/
theorem newtonPolygon_figureEight_hyp :
    newtonPolygon (X 0 - 2 * X 0 * X 1 - 3 * X 0 * X 1 ^ 2 + 2 * X 0 * X 1 ^ 3 - X 1 ^ 4
        + 6 * X 0 * X 1 ^ 4 - X 0 ^ 2 * X 1 ^ 4 + 2 * X 0 * X 1 ^ 5 - 3 * X 0 * X 1 ^ 6
        - 2 * X 0 * X 1 ^ 7 + X 0 * X 1 ^ 8 : MvPolynomial (Fin 2) ℤ) =
      {q : ℝ × ℝ | 4 * |q.1 - 1| + |q.2 - 4| ≤ 4} := by
  rw [newtonPolygon, image_support_eq, expPairs_figureEight_hyp, ← convexHull_rhombus_column]
  congr 1
  simp [toReal, Set.image_insert_eq]

/-- Example. The sides of the polygon of
`ℓ - 2ℓm - 3ℓm² + 2ℓm³ - m⁴ + 6ℓm⁴ - ℓ²m⁴ + 2ℓm⁵ - 3ℓm⁶ - 2ℓm⁷ + ℓm⁸` are the four edges of the
rhombus with corners `(1, 0)`, `(0, 4)`, `(1, 8)` and `(2, 4)`; no segment between the exponent
pairs `(1, k)` of the diagonal is a side. -/
theorem isNewtonSide_figureEight_hyp_iff (u v : ℤ × ℤ) :
    IsNewtonSide (X 0 - 2 * X 0 * X 1 - 3 * X 0 * X 1 ^ 2 + 2 * X 0 * X 1 ^ 3 - X 1 ^ 4
        + 6 * X 0 * X 1 ^ 4 - X 0 ^ 2 * X 1 ^ 4 + 2 * X 0 * X 1 ^ 5 - 3 * X 0 * X 1 ^ 6
        - 2 * X 0 * X 1 ^ 7 + X 0 * X 1 ^ 8 : MvPolynomial (Fin 2) ℤ) u v ↔
      (u, v) ∈ ({((1, 0), (0, 4)), ((0, 4), (1, 0)), ((0, 4), (1, 8)), ((1, 8), (0, 4)),
        ((1, 8), (2, 4)), ((2, 4), (1, 8)), ((2, 4), (1, 0)), ((1, 0), (2, 4))} :
        Finset ((ℤ × ℤ) × (ℤ × ℤ))) := by
  rw [IsNewtonSide, newtonPolygon, ne_and_isExposed_iff_mem_edges, expPairs_figureEight_hyp,
    edges_figureEight_hyp]

/-- Laurent form. A polynomial is a Laurent polynomial without negative exponents, and the slopes
of the Newton polygon of that Laurent polynomial are exactly the directions of the sides. -/
theorem isPolygonSlope_laurent_iff (p : MvPolynomial (Fin 2) R) (a b : ℤ) :
    Skein.IsPolygonSlope (Skein.newtonPolygon (Finsupp.mapDomain
        (fun e => ((e 0 : ℤ), (e 1 : ℤ))) (AddMonoidAlgebra.coeff p))) a b ↔
      (a, b) ≠ 0 ∧ ∃ u v, p.IsNewtonSide u v ∧ (v.1 - u.1) * b = (v.2 - u.2) * a := by
  rw [skeinNewtonPolygon_mapDomain_coeff]
  constructor
  · intro h
    refine ⟨fun h0 => ?_, exists_isNewtonSide_of_isPolygonSlope h⟩
    obtain ⟨B, -, ⟨x, hx, y, hy, hxy⟩, hline⟩ := h
    obtain ⟨t, ht⟩ := hline x hx y hy
    simp only [Prod.mk_eq_zero] at h0
    rw [h0.1, h0.2, Int.cast_zero, Prod.mk_zero_zero, smul_zero, sub_eq_zero] at ht
    exact hxy ht.symm
  · rintro ⟨hab, u, v, huv, hd⟩
    obtain ⟨B, hB, hne, hline⟩ := huv.isPolygonSlope
    refine ⟨B, hB, hne, fun x hx y hy => ?_⟩
    obtain ⟨t, ht⟩ := hline x hx y hy
    have hdR : ((v.1 : ℝ) - u.1) * b = ((v.2 : ℝ) - u.2) * a := by exact_mod_cast hd
    rcases ne_or_eq a 0 with ha | ha
    · have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
      refine ⟨t * ((v.1 - u.1 : ℤ) : ℝ) / a, ?_⟩
      rw [ht]
      simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, Int.cast_sub]
      constructor <;> field_simp
      linear_combination -(t * hdR)
    · have hb : (b : ℝ) ≠ 0 := by
        have : b ≠ 0 := fun h => hab (by simp [ha, h])
        exact_mod_cast this
      have hu : (v.1 : ℝ) - u.1 = 0 := by
        simpa [ha, hb] using hdR
      refine ⟨t * ((v.2 - u.2 : ℤ) : ℝ) / b, ?_⟩
      rw [ht]
      simp [ha, hu, hb, Prod.smul_mk]

end MvPolynomial
