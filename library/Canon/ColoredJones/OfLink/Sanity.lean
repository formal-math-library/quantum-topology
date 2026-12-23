/-
Tests of the coloured Jones polynomials of a link.
-/
import Canon.ColoredJones.OfLink
import Canon.ColoredJones.Braid.Sanity
import Canon.ColoredJones.KnotFunction
import Canon.Knot.Torus.Witnesses.Trefoil
import Canon.Lemmas.ColoredJones.BraidPresentation
import Canon.Lemmas.ColoredJones.FigureEightSum
import Canon.Lemmas.ColoredJones.JonesPolynomial
import Canon.Lemmas.ColoredJones.JonesSkein
import Canon.Lemmas.ColoredJones.KnotUniqueness
import Canon.Lemmas.ColoredJones.Mirror
import Canon.Lemmas.Braid.ClosedBraid.FigureEight
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.StandardSymmetries
import Canon.Lemmas.LaurentPolynomial.Units
import Canon.Lemmas.ColoredJones.MurakamiPolynomial

/-!
# Tests of the coloured Jones polynomials of a link

The polynomial `ColoredJones.ofLink L N` of a link of the 3-sphere with at least one component
is given by every braid word that presents `L`, and there is such a word: the default value of
the definition is never used; it satisfies the source's formula.  The links that braids on at
least one strand present have a component, and to the link with no component the polynomial has
no extension with this formula.  It is an invariant of the link up to isotopy and renumbering of
the components, and on the image in the 3-sphere of a link of `ℝ³` it is the polynomial of the
braid words of which that link is a closure.  It is `1` on the unknot and for the colour `1`;
for the colour `2` it is the Jones polynomial, with the values of the two trefoils, of the torus
knots `T(3, 2)` and `T(-3, 2)` of the 3-sphere and of the figure-eight knot written out, the
skein relation of the source, and the values of the Hopf link and of the unlink with two
components; the figure-eight knot has Habiro's formula for every colour; it tells the
right-handed trefoil from the unknot and from the left-handed trefoil; the mirror image inverts
the variable; and the coloured Jones function of a knot of the 3-sphere
(`ColoredJones.IsJonesFunction`) is the quantum integer times it.  For every colour it is the
element of `ℚ(r)` that the R-matrix (2.2) of the source and Turaev's trace give for a braid word
(`ColoredJones.coloredJonesPolynomial`), with `r` in place of `T`; for `N = 2` the R-matrix of
the source, its identity (2.3) and its partial traces against `µ` are read off the braiding
operators from which the polynomial is computed.
-/

namespace ColoredJones

namespace OfLinkSanity

open scoped Manifold

open LaurentPolynomial Braid Braid.ClosedBraid

variable {k : ℕ}

/-- Property. The polynomial of a link of the 3-sphere with at least one component is given by
every braid word that presents the link: it is the normalised polynomial of the word with `T⁻¹`
in place of `T`, whatever the word (Markov's theorem) and whatever the closure `L₀` of its braid
in `ℝ³` whose image in the 3-sphere is isotopic to the link. -/
theorem ofLink_eq_invert_normalized
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)}
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k + 1)} {m : ℕ}
    (w : List (Fin (m - 1) × Bool)) (h : IsClosure (BraidGroup.mk m (FreeGroup.mk w)) L₀)
    (hL : L₀.toSphere.IsotopicB L) (N : ℕ) : ofLink L N = invert (normalized N m w) := by
  have hex : ∃! P : ℤ[T;T⁻¹], ∀ (m' : ℕ) (w' : List (Fin (m' - 1) × Bool))
      (L₀' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k + 1)),
      IsClosure (BraidGroup.mk m' (FreeGroup.mk w')) L₀' → L₀'.toSphere.IsotopicB L →
        invert (normalized N m' w') = P :=
    ⟨invert (normalized N m w), fun m' w' L₀' h' hL' => by
      rw [normalized_eq_normalized_of_isClosure h' h
        (Knot.Link.isotopic_of_isotopic_toSphere (hL'.trans hL.symm)).equivalent N],
      fun P hP => (hP m w L₀ h hL).symm⟩
  rw [ofLink, dif_pos hex]
  exact (hex.choose_spec.1 m w L₀ h hL).symm

/-- Property. The image in the 3-sphere of a link of `ℝ³` with at least one component has the
polynomial of every braid word of which the link of `ℝ³` is a closure: on links of `ℝ³` the
polynomial is the one that the source computes from a braid presentation. -/
theorem ofLink_toSphere {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k + 1)} {m : ℕ}
    (w : List (Fin (m - 1) × Bool)) (h : IsClosure (BraidGroup.mk m (FreeGroup.mk w)) L₀)
    (N : ℕ) : ofLink L₀.toSphere N = invert (normalized N m w) :=
  ofLink_eq_invert_normalized w h (Knot.Link.IsotopicB.refl _) N

/-- Property. Every link of the 3-sphere with at least one component is presented by a braid
word that gives its polynomial (Alexander's theorem): the default value of the definition is
never used. -/
theorem exists_isClosure_ofLink_eq
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)) (N : ℕ) :
    ∃ (m : ℕ) (w : List (Fin (m - 1) × Bool))
      (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k + 1)),
      IsClosure (BraidGroup.mk m (FreeGroup.mk w)) L₀ ∧ L₀.toSphere.IsotopicB L ∧
        ofLink L N = invert (normalized N m w) := by
  obtain ⟨L₀, hL₀⟩ := Knot.Link.exists_isotopic_toSphere L
  obtain ⟨m, w, hw⟩ := exists_isClosure_mk L₀
  exact ⟨m, w, L₀, hw, hL₀.symm, ofLink_eq_invert_normalized w hw hL₀.symm N⟩

/-- Property. The source's formula: for every braid word that presents the link, `{N}` times the
polynomial is `{1}` times the invariant of the enhanced Yang–Baxter operator, which is the
unnormalised polynomial of the word with `T⁻¹` for `T`; here `{n} = T^{2n} - T^{-2n}`. -/
theorem brace_mul_ofLink
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)}
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k + 1)} {m : ℕ}
    (w : List (Fin (m - 1) × Bool)) (h : IsClosure (BraidGroup.mk m (FreeGroup.mk w)) L₀)
    (hL : L₀.toSphere.IsotopicB L) (N : ℕ) :
    brace N * ofLink L N = brace 1 * invert (unnormalized N m w) := by
  rw [ofLink_eq_invert_normalized w h hL,
    unnormalized_of_ne_zero N (Nat.one_le_iff_ne_zero.1 (one_le_of_isClosure h)), map_mul,
    invert_qInt, brace_eq_qInt, brace_values.2.1, mul_assoc]

/-- Property. A link that a braid on at least one strand presents, as in the source, has a
component, so that the polynomial is defined on it, and it satisfies the source's formula. -/
theorem exists_neZero_brace_mul_ofLink {n : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (w : List (Fin (n + 1 - 1) × Bool))
    (h : IsClosure (BraidGroup.mk (n + 1) (FreeGroup.mk w)) L₀) (hL : L₀.toSphere.IsotopicB L)
    (N : ℕ) :
    ∃ _ : NeZero k, brace N * ofLink L N = brace 1 * invert (unnormalized N (n + 1) w) := by
  obtain ⟨c⟩ : Nonempty (Fin k) := by
    obtain ⟨w', L', -, ⟨f, hf, -⟩, -⟩ := h
    exact (hf 0).exists.nonempty
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := c.pos; omega⟩
  exact ⟨inferInstance, brace_mul_ofLink w h hL N⟩

/-- Property. The link with no component has no such polynomial for a colour `N ≥ 2`: the empty
braid on no strand has the unnormalised polynomial `1`, and no Laurent polynomial times `{N}`
is `{1}`.  This is why the links of the definition have a component. -/
theorem not_exists_brace_mul_eq_no_strand (N : ℕ) (hN : 2 ≤ N) :
    ¬ ∃ P : ℤ[T;T⁻¹], brace N * P = brace 1 * invert (unnormalized N 0 []) := by
  rintro ⟨P, hP⟩
  rw [unnormalized_zero_strands, map_one, mul_one, brace_values.2.1, brace_eq_qInt,
    mul_assoc] at hP
  refine not_exists_qInt_mul_eq_one (N := N) (by omega) ⟨P, ?_⟩
  have h0 : (T 2 - T (-2) : ℤ[T;T⁻¹]) ≠ 0 := fun hz => by
    have h := congrArg degree (sub_eq_zero.1 hz)
    rw [degree_T, degree_T] at h
    simp at h
  exact mul_left_cancel₀ h0 (hP.trans (mul_one _).symm)

/-- Property. For a colour `N ≥ 2` the polynomial has no extension to the link with no component
that satisfies the source's formula for the braid on no strand. -/
theorem not_exists_extension_ofLink (N : ℕ) (hN : 2 ≤ N) :
    ¬ ∃ J : ∀ k : ℕ, Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k →
        ℤ[T;T⁻¹],
      (∀ (k : ℕ) [NeZero k]
        (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k),
        J k L = ofLink L N) ∧
      ∀ (k m : ℕ) (w : List (Fin (m - 1) × Bool))
        (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k),
        IsClosure (BraidGroup.mk m (FreeGroup.mk w)) L₀ →
          brace N * J k L₀.toSphere = brace 1 * invert (unnormalized N m w) := by
  rintro ⟨J, -, hJ⟩
  obtain ⟨L₀, hL₀⟩ := exists_isClosedBraid (n := 0) []
  exact not_exists_brace_mul_eq_no_strand N hN ⟨_, hJ _ 0 [] L₀ (isClosure_of_isClosedBraid hL₀)⟩

/-- Property. The polynomial of a link of the 3-sphere with at least one component is the only
polynomial that all braid words presenting the link give. -/
theorem eq_ofLink_iff
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)) (N : ℕ)
    (P : ℤ[T;T⁻¹]) :
    P = ofLink L N ↔ ∀ (m : ℕ) (w : List (Fin (m - 1) × Bool))
      (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k + 1)),
      IsClosure (BraidGroup.mk m (FreeGroup.mk w)) L₀ → L₀.toSphere.IsotopicB L →
        invert (normalized N m w) = P := by
  constructor
  · rintro rfl m w L₀ hw hL₀
    exact (ofLink_eq_invert_normalized w hw hL₀ N).symm
  · intro hP
    obtain ⟨m, w, L₀, hw, hL₀, h⟩ := exists_isClosure_ofLink_eq L N
    rw [h, hP m w L₀ hw hL₀]

/-- Property. Equivalent links of the 3-sphere, that is links that are isotopic after a
renumbering of the components, have the same polynomials. -/
theorem ofLink_eq_of_equivalent
    {L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)}
    (h : L.Equivalent L') (N : ℕ) : ofLink L N = ofLink L' N := by
  obtain ⟨m, w, L₀, hw, hL₀, h1⟩ := exists_isClosure_ofLink_eq L N
  obtain ⟨m', w', L₀', hw', hL₀', h2⟩ := exists_isClosure_ofLink_eq L' N
  have he : L₀.Equivalent L₀' :=
    Knot.Link.equivalent_toSphere_iff.1
      ((hL₀.equivalent.trans h).trans hL₀'.symm.equivalent)
  rw [h1, h2, normalized_eq_normalized_of_isClosure hw hw' he N]

/-- Property. Isotopic links of the 3-sphere have the same polynomials. -/
theorem ofLink_eq_of_isotopic
    {L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)}
    (h : L.IsotopicB L') (N : ℕ) : ofLink L N = ofLink L' N :=
  ofLink_eq_of_equivalent h.equivalent N

/-- Value. The unknot has the polynomial `1` for every colour `N ≥ 1`. -/
theorem ofLink_unknot (N : ℕ) (hN : 1 ≤ N) : ofLink Knot.unknot.toSphere N = 1 := by
  rw [ofLink_toSphere [] isClosure_mk_nil_unknot, normalized_unknot N hN, map_one]

/-- Value. For the colour `1`, the trivial representation, every link with at least one
component has the polynomial `1`. -/
theorem ofLink_one
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)) :
    ofLink L 1 = 1 := by
  obtain ⟨m, w, L₀, hw, hL₀, h⟩ := exists_isClosure_ofLink_eq L 1
  rw [h, normalized_one, map_one]

/-- Value. For the colour `0`, outside the range `N ≥ 1` of the source, a link with at least one
component has the polynomial `0`. -/
theorem ofLink_zero
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)) :
    ofLink L 0 = 0 := by
  obtain ⟨m, w, L₀, hw, hL₀, h⟩ := exists_isClosure_ofLink_eq L 0
  rw [h, (normalized_zero_colour m (one_le_of_isClosure hw) w).1, map_zero]

/-- The entries of the braiding operator `B₊` for `N = 2`: the entry `c d a b` of the table is the
coefficient of `e_c ⊗ e_d` in the image of `e_a ⊗ e_b`. -/
private theorem rPlus_two_apply (c d a b : Fin 2) :
    rPlus 2 (c, d) (a, b) =
      ![![![![T (-1), 0], ![0, 0]], ![![0, 0], ![T 1, 0]]],
        ![![![0, T 1], ![T (-1) - T 3, 0]], ![![0, 0], ![0, T (-1)]]]] c d a b := by
  fin_cases c <;> fin_cases d <;> fin_cases a <;> fin_cases b <;>
    simp [rPlus, bPlus, fPlus, braceFactorial, brace, QuantumGroup.qBinomial_self]
  all_goals
    simp only [sub_mul, ← T_add]
    norm_num

/-- The entries of the inverse braiding operator `B₋` for `N = 2`, in the same arrangement. -/
private theorem rMinus_two_apply (c d a b : Fin 2) :
    rMinus 2 (c, d) (a, b) =
      ![![![![T 1, 0], ![0, 0]], ![![0, T 1 - T (-3)], ![T (-1), 0]]],
        ![![![0, T (-1)], ![0, 0]], ![![0, 0], ![0, T 1]]]] c d a b := by
  fin_cases c <;> fin_cases d <;> fin_cases a <;> fin_cases b <;>
    simp [rMinus, bMinus, fMinus, braceFactorial, brace, QuantumGroup.qBinomial_self]
  all_goals
    simp only [sub_mul, ← T_add]
    norm_num

/-- A sum over the pairs of indices, written as a double sum. -/
private theorem sum_two_arrow {M : Type*} [AddCommMonoid M] (f : (Fin 2 → Fin 2) → M) :
    ∑ g, f g = ∑ a, ∑ b, f ![a, b] := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin 2)).symm f]
  apply Fintype.sum_prod_type

/-- The normalised polynomial of the word `σ₀³` for `N = 2`. -/
private theorem normalized_trefoil :
    normalized 2 2 [(0, true), (0, true), (0, true)] = T 4 + T 12 - T 16 := by
  first
  | simp [normalized_eq_brokenTrace _ two_ne_zero, brokenTrace, braidMatrix,
      YangBaxter.wordMatrix, YangBaxter.letterMatrix, wordExponent, Matrix.mul_apply,
      sum_fin_two_arrow]
  | simp [normalized_eq_brokenTrace _ two_ne_zero, brokenTrace, braidMatrix,
      YangBaxter.wordMatrix, YangBaxter.letterMatrix, wordExponent, Matrix.mul_apply,
      sum_two_arrow]
  simp only [rPlus_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add,
    mul_add, add_mul, mul_sub, sub_mul, ← T_add]
  norm_num <;> ring

/-- The normalised polynomial of the word `σ₀⁻³` for `N = 2`. -/
private theorem normalized_trefoil_mirror :
    normalized 2 2 [(0, false), (0, false), (0, false)] = T (-4) + T (-12) - T (-16) := by
  first
  | simp [normalized_eq_brokenTrace _ two_ne_zero, brokenTrace, braidMatrix,
      YangBaxter.wordMatrix, YangBaxter.letterMatrix, wordExponent, Matrix.mul_apply,
      sum_fin_two_arrow]
  | simp [normalized_eq_brokenTrace _ two_ne_zero, brokenTrace, braidMatrix,
      YangBaxter.wordMatrix, YangBaxter.letterMatrix, wordExponent, Matrix.mul_apply,
      sum_two_arrow]
  simp only [rMinus_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add,
    mul_add, add_mul, mul_sub, sub_mul, ← T_add]
  norm_num <;> ring

/-- The normalised polynomial of the word `σ₀²` for `N = 2`. -/
private theorem normalized_hopf : normalized 2 2 [(0, true), (0, true)] = T 2 + T 10 := by
  first
  | simp [normalized_eq_brokenTrace _ two_ne_zero, brokenTrace, braidMatrix,
      YangBaxter.wordMatrix, YangBaxter.letterMatrix, wordExponent, Matrix.mul_apply,
      sum_fin_two_arrow]
  | simp [normalized_eq_brokenTrace _ two_ne_zero, brokenTrace, braidMatrix,
      YangBaxter.wordMatrix, YangBaxter.letterMatrix, wordExponent, Matrix.mul_apply,
      sum_two_arrow]
  simp only [rPlus_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, add_zero, zero_add,
    add_mul, ← T_add]
  norm_num <;> ring

/-- Value. The right-handed trefoil has, for the colour `2`, the polynomial `q⁻¹ + q⁻³ - q⁻⁴` in
`q = T⁴`: the Jones polynomial `t + t³ - t⁴` at `t = q⁻¹`. -/
theorem ofLink_rightTrefoil_two :
    ofLink Knot.rightTrefoil.toSphere 2 = T (-4) + T (-12) - T (-16) := by
  rw [ofLink_toSphere _ isClosure_mk_cube_rightTrefoil, normalized_trefoil]
  simp only [map_add, map_sub, invert_T]

/-- Value. The left-handed trefoil has, for the colour `2`, the polynomial `q + q³ - q⁴` in
`q = T⁴`. -/
theorem ofLink_leftTrefoil_two : ofLink Knot.leftTrefoil.toSphere 2 = T 4 + T 12 - T 16 := by
  rw [ofLink_toSphere _ isClosure_mk_inv_cube_leftTrefoil, normalized_trefoil_mirror]
  simp only [map_add, map_sub, invert_T, neg_neg]

/-- Value. The right-handed trefoil has, for the colour `3`, the polynomial
`q⁻² + q⁻⁵ - q⁻⁷ + q⁻⁸ - q⁻⁹ - q⁻¹⁰ + q⁻¹¹` in `q = T⁴`. -/
theorem ofLink_rightTrefoil_three :
    ofLink Knot.rightTrefoil.toSphere 3 =
      T (-8) + T (-20) - T (-28) + T (-32) - T (-36) - T (-40) + T (-44) := by
  rw [ofLink_toSphere _ isClosure_mk_cube_rightTrefoil, normalized_trefoil_three]
  simp only [map_add, map_sub, invert_T]

/-- Value. The torus knots `T(3, 2)` and `T(-3, 2)`, knots of the 3-sphere that are not given
as images of knots of `ℝ³`, have for the colour `2` the polynomials `q⁻¹ + q⁻³ - q⁻⁴` and
`q + q³ - q⁴` in `q = T⁴` of the right-handed and of the left-handed trefoil. -/
theorem ofLink_torusKnot_three_two (h : Int.gcd 3 2 = 1) (h' : Int.gcd (-3) 2 = 1) :
    ofLink (Knot.torusKnot 3 2 h) 2 = T (-4) + T (-12) - T (-16) ∧
      ofLink (Knot.torusKnot (-3) 2 h') 2 = T 4 + T 12 - T 16 := by
  rw [ofLink_eq_invert_normalized _ isClosure_mk_cube_rightTrefoil
      (Knot.TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot h),
    ofLink_eq_invert_normalized _ isClosure_mk_inv_cube_leftTrefoil
      (Knot.TrefoilTorus.leftTrefoil_toSphere_isotopic_torusKnot h'),
    normalized_trefoil, normalized_trefoil_mirror]
  simp only [map_add, map_sub, invert_T, neg_neg, and_self]

/-- The figure-eight knot is presented by the word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands. -/
theorem isClosure_mk_figureEight :
    IsClosure (BraidGroup.mk 3 (FreeGroup.mk [(0, true), (1, false), (0, true), (1, false)]))
      Knot.figureEight := by
  rw [mk_figureEightWord]
  exact isClosure_figureEight

/-- Value. The figure-eight knot has, for every colour `N`, the polynomial
`∑_{k < N} ∏_{i = 1}^{k} (q^N + q^{-N} - q^i - q^{-i})` in `q = T⁴` (Habiro's formula). -/
theorem ofLink_figureEight (N : ℕ) :
    ofLink Knot.figureEight.toSphere N =
      ∑ k ∈ Finset.range N, ∏ i ∈ Finset.range k,
        (T (4 * (N : ℤ)) + T (-(4 * (N : ℤ))) - T (4 * ((i : ℤ) + 1)) -
          T (-(4 * ((i : ℤ) + 1))) : ℤ[T;T⁻¹]) := by
  rw [ofLink_toSphere _ isClosure_mk_figureEight, normalized_figureEight_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [map_add, map_sub, invert_T, neg_neg]
  ring

/-- Value. The figure-eight knot has, for the colour `2`, the polynomial
`q² - q + 1 - q⁻¹ + q⁻²` in `q = T⁴`, its Jones polynomial. -/
theorem ofLink_figureEight_two :
    ofLink Knot.figureEight.toSphere 2 = T 8 - T 4 + 1 - T (-4) + T (-8) := by
  rw [ofLink_figureEight]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
    Finset.prod_range_zero, Nat.cast_ofNat, Nat.cast_zero, zero_add, one_mul, mul_one]
  ring

/-- Property. For the colour `2` the polynomial of a knot is its Jones polynomial `V(t)` at
`t = q⁻¹ = T⁻⁴`: for every oriented diagram of a knot of `ℝ³` whose image in the 3-sphere is
isotopic to the knot, it is the Jones polynomial of the diagram (`LinkPoly.jones`), whose
variable `t ^ (1 / 2)` is given the value `T⁻²`. -/
theorem ofLink_two_eq_jones
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K₀.toSphere.IsotopicB K)
    {P : Diagram.PD} {o : P.Orientation} (hP : P.IsDiagramOf o K₀) :
    ofLink K 2 =
      eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) (-2)).unit
        (LinkPoly.jones P o) := by
  obtain ⟨m, w, w₂, L₂, heq, hL₂, hiso⟩ := exists_isClosure_mk K₀
  have hm : 1 ≤ m := by
    obtain ⟨f, -⟩ := hL₂
    exact (f 0).pos
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hw₂ : IsClosure (BraidGroup.mk (n + 1) (FreeGroup.mk w₂)) K₀ :=
    ⟨w₂, L₂, rfl, hL₂, hiso⟩
  have hD : (closureDiagram w₂).IsDiagramOf (closureOrientation w₂) K₀ :=
    (Braid.IsClosedBraid.isDiagramOf hL₂).of_isotopic hiso
  have hc : (closureDiagram w₂).numComponentsB = 1 := hD.numComponents_eq
  have h1 : normalized 2 (n + 1) w₂ =
      LinkPoly.jonesAt v (closureDiagram w₂) (closureOrientation w₂) := by
    rw [normalized_two_eq_jonesAt]
    have h := LinkPoly.jonesSum_neg v (isPlanar_closureDiagram w₂) (by omega)
      (closureOrientation w₂)
    rw [hc, Nat.sub_self, pow_zero, one_mul] at h
    exact h
  have hunit : Units.map (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) (-2)).unit :
      ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 1).unit = v⁻¹ := by
    ext1
    have e3 : (T 1 : ℤ[T;T⁻¹]) = T ((1 : ℕ) : ℤ) := by rw [Nat.cast_one]
    rw [Units.coe_map]
    show eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) (-2)).unit (T 1) = T (-2)
    rw [e3, eval₂_T_n, IsUnit.unit_spec, pow_one]
  have hinv : invert (LinkPoly.jonesAt v P o) = LinkPoly.jonesAt v⁻¹ P o := by
    have h := LinkPoly.map_jonesAt ((invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹]) :
      ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]) v P o
    rw [units_map_invert_v] at h
    exact h
  rw [ofLink_eq_invert_normalized w₂ hw₂ hK, h1, LinkPoly.jonesAt_eq_of_isDiagramOf v hD hP,
    hinv, LinkPoly.jones, LinkPoly.map_jonesAt, hunit]

/-- Non-example. The polynomial for the colour `2` tells the right-handed trefoil from the
unknot and from the left-handed trefoil: it is no constant, and it sees the orientation of
space. -/
theorem ofLink_rightTrefoil_ne :
    ofLink Knot.rightTrefoil.toSphere 2 ≠ ofLink Knot.unknot.toSphere 2 ∧
      ofLink Knot.rightTrefoil.toSphere 2 ≠ ofLink Knot.leftTrefoil.toSphere 2 := by
  rw [ofLink_rightTrefoil_two, ofLink_leftTrefoil_two, ofLink_unknot 2 one_le_two]
  obtain ⟨f, hf⟩ : ∃ f : ℤ[T;T⁻¹] →+* ℚ, ∀ n : ℕ, f (T (n : ℤ)) = 2 ^ n :=
    ⟨eval₂ (Int.castRingHom ℚ) (Units.mk0 2 two_ne_zero),
      fun n => by rw [eval₂_T_n, Units.val_mk0]⟩
  have hg : ∀ n : ℕ, f (T (-(n : ℤ))) = (2 ^ n)⁻¹ := fun n =>
    eq_inv_of_mul_eq_one_left (by
      rw [← hf n, ← map_mul, ← T_add, neg_add_cancel, T_zero, map_one])
  have p4 : f (T 4) = 2 ^ 4 := hf 4
  have p12 : f (T 12) = 2 ^ 12 := hf 12
  have p16 : f (T 16) = 2 ^ 16 := hf 16
  have m4 : f (T (-4)) = (2 ^ 4)⁻¹ := hg 4
  have m12 : f (T (-12)) = (2 ^ 12)⁻¹ := hg 12
  have m16 : f (T (-16)) = (2 ^ 16)⁻¹ := hg 16
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := congrArg f h
    rw [map_sub, map_add, m4, m12, m16, map_one] at h'
    norm_num at h'
  · have h' := congrArg f h
    rw [map_sub, map_add, map_sub, map_add, m4, m12, m16, p4, p12, p16] at h'
    norm_num at h'

/-- Property. The polynomial of the mirror image of a knot of `ℝ³`, seen in the 3-sphere, is the
polynomial of the knot with the variable inverted. -/
theorem ofLink_mirror (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (N : ℕ) :
    ofLink K.mirror.toSphere N = invert (ofLink K.toSphere N) := by
  obtain ⟨m, w, w₂, L₂, heq, hL₂, hiso⟩ := exists_isClosure_mk K
  have hm : 1 ≤ m := by
    obtain ⟨f, -⟩ := hL₂
    exact (f 0).pos
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h1 : IsClosure (BraidGroup.mk (m + 1) (FreeGroup.mk (w₂.map fun x => (x.1, !x.2))))
      K.mirror := ⟨_, L₂.mirror, rfl, hL₂.mirror, Knot.Link.IsotopicB.mirror hiso⟩
  have h2 : IsClosure (BraidGroup.mk (m + 1) (FreeGroup.mk w₂)) K :=
    ⟨w₂, L₂, rfl, hL₂, hiso⟩
  rw [ofLink_toSphere _ h1, ofLink_toSphere _ h2, normalized_mirror]

/-- Property. The skein relation of the source for the colour `2`
(`q J₂(L₊) - q⁻¹ J₂(L₋) = (q^{1/2} - q^{-1/2}) J₂(L₀)` with `q = T⁴`): the three links of a
skein triple are presented by braid words `x σᵢ y`, `x σᵢ⁻¹ y` and `x y`, and may have
different numbers of components. -/
theorem ofLink_two_skein {a b c : ℕ}
    {Lp : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (a + 1)}
    {Lm : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (b + 1)}
    {L0 : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (c + 1)}
    {m : ℕ} (x y : List (Fin (m - 1) × Bool)) (i : Fin (m - 1))
    (hp : IsClosure (BraidGroup.mk m (FreeGroup.mk (x ++ (i, true) :: y))) Lp)
    (hm : IsClosure (BraidGroup.mk m (FreeGroup.mk (x ++ (i, false) :: y))) Lm)
    (h0 : IsClosure (BraidGroup.mk m (FreeGroup.mk (x ++ y))) L0) :
    T 4 * ofLink Lp.toSphere 2 - T (-4) * ofLink Lm.toSphere 2 =
      (T 2 - T (-2)) * ofLink L0.toSphere 2 := by
  rw [ofLink_toSphere _ hp, ofLink_toSphere _ hm, ofLink_toSphere _ h0]
  have h := congrArg invert (normalized_two_skein m x y i)
  simpa only [map_sub, map_mul, invert_T, neg_neg] using h

/-- A word on two strands whose permutation is trivial has a closed braid with two components. -/
theorem exists_isClosedBraid_two (w : List (Fin (2 - 1) × Bool))
    (hw : numCycles (strandPerm w) = 2) :
    ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2, IsClosedBraid w L := by
  have key : ∀ n : ℕ, numCycles (strandPerm w) = n →
      ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, IsClosedBraid w L := by
    rintro n rfl
    exact exists_isClosedBraid w
  exact key 2 hw

/-- Value, two components. The word `σ₀²` on two strands closes to a link with two components,
the Hopf link with two positive crossings, and for the colour `2` this link has the polynomial
`q^{-1/2} + q^{-5/2}` in `q = T⁴`, as the skein relation of the source gives from the unknot and
the unlink. -/
theorem exists_link_two_ofLink_sq :
    ∃ H : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
      IsClosure (BraidGroup.mk 2 (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true)])) H ∧
        ofLink H.toSphere 2 = T (-2) + T (-10) := by
  obtain ⟨H, hH⟩ := exists_isClosedBraid_two [(0, true), (0, true)] (by decide)
  have hcl := isClosure_of_isClosedBraid hH
  refine ⟨H, hcl, ?_⟩
  rw [ofLink_toSphere _ hcl, normalized_hopf]
  simp only [map_add, invert_T]

/-- Value, two components. The empty word on two strands closes to a link with two components,
the unlink, and for the colour `2` this link has the polynomial `q^{1/2} + q^{-1/2}` in
`q = T⁴`, the quantum integer `[2]`. -/
theorem exists_link_two_ofLink_nil :
    ∃ U : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
      IsClosure (BraidGroup.mk 2 (FreeGroup.mk ([] : List (Fin (2 - 1) × Bool)))) U ∧
        ofLink U.toSphere 2 = T 2 + T (-2) := by
  obtain ⟨U, hU⟩ := exists_isClosedBraid_two [] (by decide)
  have hcl := isClosure_of_isClosedBraid hU
  refine ⟨U, hcl, ?_⟩
  rw [ofLink_toSphere _ hcl, normalized_unlink_two]
  simp only [map_add, invert_T, neg_neg, add_comm]

/-- Property. For every colour `N ≥ 1` the polynomial is the one of the source's R-matrix (2.2): the
element `ColoredJones.coloredJonesPolynomial N m w` of `ℚ(r)`, which is `{1} / {N}` times the
invariant of the enhanced Yang–Baxter operator at a braid word that presents the link, with
`q = r⁴`, is the Laurent polynomial of the link with `r` in place of `T`. -/
theorem coloredJonesPolynomial_eq_eval₂_ofLink
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)}
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k + 1)} {m : ℕ}
    (w : List (Fin (m - 1) × Bool)) (h : IsClosure (BraidGroup.mk m (FreeGroup.mk w)) L₀)
    (hL : L₀.toSphere.IsotopicB L) {N : ℕ} (hN : 1 ≤ N) :
    coloredJonesPolynomial N m w =
      eval₂ (Int.castRingHom (RatFunc ℚ)) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
        (ofLink L N) := by
  rw [coloredJonesPolynomial_eq_eval₂_normalized N m (Nat.one_le_iff_ne_zero.1 hN)
      (Nat.one_le_iff_ne_zero.1 (one_le_of_isClosure h)),
    ofLink_eq_invert_normalized w h hL, eval₂_invert]

/-- Value. The R-matrix of the source for `N = 2`, in its basis `e₀ ⊗ e₀`, `e₀ ⊗ e₁`, `e₁ ⊗ e₀`,
`e₁ ⊗ e₁` and with `q^{1/4} = T`, has the rows `(T, 0, 0, 0)`, `(0, T - T⁻³, T⁻¹, 0)`,
`(0, T⁻¹, 0, 0)`, `(0, 0, 0, T)`.  The braiding operator `B₊(2, 2)` from which the polynomial is
computed is this matrix with `T⁻¹` for `T` and with the two basis vectors exchanged: its entry
at `e_c ⊗ e_d`, `e_a ⊗ e_b` becomes the entry of the source at the indices `1 - c`, `1 - d`,
`1 - a`, `1 - b`. -/
theorem invert_rPlus_two (c d a b : Fin 2) :
    invert (rPlus 2 (c, d) (a, b)) =
      ![![![![T 1, 0], ![0, 0]], ![![0, T 1 - T (-3)], ![T (-1), 0]]],
        ![![![0, T (-1)], ![0, 0]], ![![0, 0], ![0, T 1]]]]
        (Fin.rev c) (Fin.rev d) (Fin.rev a) (Fin.rev b) := by
  rw [rPlus_two_apply]
  fin_cases c <;> fin_cases d <;> fin_cases a <;> fin_cases b <;>
    simp [Fin.rev, map_sub, invert_T]

/-- Property. The identity (2.3) of the source for `N = 2`,
`q^{1/4} R - q^{-1/4} R⁻¹ = (q^{1/2} - q^{-1/2}) Id ⊗ Id`, with `q^{1/4} = T`: the source's `R`
and `R⁻¹` are the braiding operators `B₊(2, 2)` and `B₋(2, 2)` with `T⁻¹` for `T` and with the
two basis vectors exchanged, and the exchange keeps the form of the identity. -/
theorem invert_rPlus_two_sub_invert_rMinus_two (c d a b : Fin 2) :
    T 1 * invert (rPlus 2 (c, d) (a, b)) - T (-1) * invert (rMinus 2 (c, d) (a, b)) =
      (T 2 - T (-2)) * if c = a ∧ d = b then 1 else 0 := by
  have h := congrArg invert (rPlus_two_skein c d a b)
  simpa only [map_sub, map_mul, invert_T, neg_neg, apply_ite, map_one, map_zero] using h

/-- Property. For `N = 2` the source's `R` and `µ` satisfy `Tr₂ (R^{±1} (Id ⊗ µ)) = a^{±1} Id`
with `a = q^{3/4}`, the condition on an enhanced Yang–Baxter operator that gives the invariance
under a stabilisation.  With `q^{1/4} = T` the source's `µ` has the diagonal entries `T⁻²` at
`e₀` and `T²` at `e₁`; in the basis of the braiding operators, with the two basis vectors
exchanged, its entry at `e_d` is `T^{2 - 4d}`, the weight of the quantum trace of
`ColoredJones.framed` with `T⁻¹` for `T`. -/
theorem sum_invert_rPlus_two_mul (c a : Fin 2) :
    (∑ d : Fin 2, invert (rPlus 2 (c, d) (a, d)) * T (2 - 4 * ((d : ℕ) : ℤ)) =
        if c = a then T 3 else 0) ∧
      ∑ d : Fin 2, invert (rMinus 2 (c, d) (a, d)) * T (2 - 4 * ((d : ℕ) : ℤ)) =
        if c = a then T (-3) else 0 := by
  simp only [Fin.sum_univ_two, rPlus_two_apply, rMinus_two_apply, Fin.val_zero, Fin.val_one,
    Nat.cast_zero, Nat.cast_one]
  fin_cases c <;> fin_cases a <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, map_sub,
      invert_T, map_zero, sub_mul, ← T_add, zero_mul, add_zero, zero_add]
  all_goals norm_num

/-- Property. The coloured Jones function of a knot of the 3-sphere, with the value `[n]` on
the unknot (`ColoredJones.IsJonesFunction`), is at a colour `n ≥ 1` the quantum integer `[n]`
times the normalised polynomial of the knot, in the same variable. -/
theorem isJonesFunction_apply_eq {R : Type*} [CommRing R]
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {J : ℤ → R[T;T⁻¹]} (hJ : IsJonesFunction K J) (n : ℕ) (hn : 1 ≤ n) :
    J n = eval₂ (Int.castRingHom R[T;T⁻¹]) (isUnit_T (R := R) 1).unit
      (QuantumGroup.qInt v n * ofLink K n) := by
  obtain ⟨K₀, hK₀⟩ := Knot.Link.exists_isotopic_toSphere K
  obtain ⟨m, w, hw⟩ := exists_isClosure_mk K₀
  have hm : m ≠ 0 := Nat.one_le_iff_ne_zero.1 (one_le_of_isClosure hw)
  have hs : (n : ℤ).sign = 1 := Int.sign_eq_one_of_pos (by exact_mod_cast hn)
  have hu : ((isUnit_T (R := R) 1).unit)⁻¹ = (isUnit_T (R := R) (-1)).unit := by
    apply inv_eq_of_mul_eq_one_right
    ext1
    rw [Units.val_mul, IsUnit.unit_spec, IsUnit.unit_spec, ← T_add]
    simp
  rw [hJ.eq_wordFunction hK₀ hw, wordFunction, Int.natAbs_natCast,
    unnormalized_of_ne_zero n hm, ofLink_eq_invert_normalized w hw hK₀.symm, hs, one_smul, ← hu,
    ← eval₂_invert, map_mul, invert_qInt]

end OfLinkSanity

end ColoredJones
