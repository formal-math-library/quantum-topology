/-
Tests of the reduced coloured Jones polynomials of a knot.
-/
import Canon.ColoredJones.Reduced
import Canon.ColoredJones.KnotFunction
import Canon.ColoredJones.OfLink
import Canon.Lemmas.Braid.ClosedBraid.FigureEight
import Canon.Lemmas.ColoredJones.BraidPresentation
import Canon.Lemmas.ColoredJones.Closure
import Canon.Lemmas.ColoredJones.FigureEightSum
import Canon.Lemmas.ColoredJones.FramedNormalizedTrefoil
import Canon.Lemmas.ColoredJones.JonesPolynomial
import Canon.Lemmas.ColoredJones.KnotUniqueness
import Canon.Lemmas.ColoredJones.Mirror
import Canon.Lemmas.ColoredJones.OfLink
import Canon.Lemmas.ColoredJones.TorusKnotLimit
import Canon.Lemmas.ColoredJones.TrefoilThree
import Canon.Lemmas.LaurentPolynomial.ConwayVariable
import Canon.Lemmas.MelvinMorton.KnotExpansion
import Canon.Lemmas.MelvinMorton.Truncation
import Canon.Lemmas.Vassiliev.JonesExpansion

/-!
# Tests of the reduced coloured Jones polynomials of a knot

The polynomial `ColoredJones.reduced K n` of a knot `K` of `ℝ³` is the normalised polynomial of
every braid word whose braid has `K` as a closure, and there is such a word: the default value
of the definition is never used.  The quantum integer `[n]` times it is the coloured Jones
function `J_K(n)`, with the value `[n]` on the unknot, and for `n ≥ 1` it is the only such
quotient.  It is an invariant of the knot, `1` on the unknot and for the colour `1`, and `0` for
the colour `0`; the values for the two trefoils and for the figure-eight knot are written out,
with closed formulas for every colour; it tells the right-handed trefoil from the unknot and
from the left-handed trefoil, and the mirror image inverts the variable.  For every knot and
every colour it is a Laurent polynomial in `q = T⁴`, while `J_K(n)` itself is not.  It is linked
to the other forms of the coloured Jones polynomial of a knot: the polynomial
`ColoredJones.ofLink` of the knot seen in the 3-sphere, the coloured Jones function
`ColoredJones.IsJonesFunction`, and, for the colour `2`, the Jones polynomial of a diagram.
-/

namespace ColoredJones

namespace ReducedSanity

open scoped Manifold

open LaurentPolynomial Braid QuantumGroup

/-- Property. The reduced polynomial of a knot is the normalised polynomial of every braid word
whose braid has the knot as a closure, whatever the word (Markov's theorem). -/
theorem reduced_eq_normalized {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {m : ℕ}
    (w : List (Fin (m - 1) × Bool)) (h : IsClosure (BraidGroup.mk m (FreeGroup.mk w)) K)
    (n : ℕ) : reduced K n = normalized n m w := by
  have hex : ∃! P : ℤ[T;T⁻¹], ∀ (m' : ℕ) (w' : List (Fin (m' - 1) × Bool)),
      IsClosure (BraidGroup.mk m' (FreeGroup.mk w')) K → normalized n m' w' = P :=
    ⟨normalized n m w, fun m' w' h' =>
      normalized_eq_normalized_of_isClosure h' h (Knot.Link.IsotopicB.refl K).equivalent n,
      fun P hP => (hP m w h).symm⟩
  rw [reduced, dif_pos hex]
  exact (hex.choose_spec.1 m w h).symm

/-- Property. Every knot is a closure of the braid of a word, which gives its reduced polynomial
(Alexander's theorem): the default value of the definition is never used. -/
theorem exists_isClosure_reduced_eq (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (n : ℕ) :
    ∃ (m : ℕ) (w : List (Fin (m - 1) × Bool)),
      IsClosure (BraidGroup.mk m (FreeGroup.mk w)) K ∧ reduced K n = normalized n m w := by
  obtain ⟨m, w, hw⟩ := exists_isClosure_mk K
  exact ⟨m, w, hw, reduced_eq_normalized w hw n⟩

/-- Property. The reduced polynomial of a knot is the only polynomial that all braid words with
the knot as a closure give. -/
theorem eq_reduced_iff (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ)
    (P : ℤ[T;T⁻¹]) :
    P = reduced K n ↔ ∀ (m : ℕ) (w : List (Fin (m - 1) × Bool)),
      IsClosure (BraidGroup.mk m (FreeGroup.mk w)) K → normalized n m w = P := by
  constructor
  · rintro rfl m w hw
    exact (reduced_eq_normalized w hw n).symm
  · intro hP
    obtain ⟨m, w, hw, h⟩ := exists_isClosure_reduced_eq K n
    rw [h, hP m w hw]

/-- Property. The relation `J_K(n) = [n] · J'_K(n)` of the source: the quantum integer `[n]`
times the reduced polynomial of a knot is the unframed coloured Jones polynomial, with the value
`[n]` on the unknot, of every braid word with the knot as a closure. -/
theorem qInt_mul_reduced {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {m : ℕ}
    (w : List (Fin (m - 1) × Bool)) (h : IsClosure (BraidGroup.mk m (FreeGroup.mk w)) K)
    (n : ℕ) : qInt v n * reduced K n = unnormalized n m w := by
  rw [reduced_eq_normalized w h,
    unnormalized_of_ne_zero n (Nat.one_le_iff_ne_zero.1 (one_le_of_isClosure h))]

/-- Property. For a colour `n ≥ 1` the quotient is exact and unique: a Laurent polynomial `P`
with `[n] · P = J_K(n)`, for one braid word with the knot as a closure, is the reduced
polynomial. -/
theorem eq_reduced_of_qInt_mul_eq {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {m : ℕ}
    (w : List (Fin (m - 1) × Bool)) (h : IsClosure (BraidGroup.mk m (FreeGroup.mk w)) K)
    (n : ℕ) (hn : 1 ≤ n) (P : ℤ[T;T⁻¹]) (hP : qInt v n * P = unnormalized n m w) :
    P = reduced K n := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have hne : qInt v ((j + 1 : ℕ) : ℤ) ≠ 0 := by
    rw [Nat.cast_succ]
    exact qInt_v_succ_ne_zero j
  exact mul_left_cancel₀ hne (hP.trans (qInt_mul_reduced w h (j + 1)).symm)

/-- Property. Equivalent knots have the same reduced polynomials. -/
theorem reduced_eq_of_equivalent {K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.Equivalent K') (n : ℕ) : reduced K n = reduced K' n := by
  obtain ⟨m, w, hw, h1⟩ := exists_isClosure_reduced_eq K n
  obtain ⟨m', w', hw', h2⟩ := exists_isClosure_reduced_eq K' n
  rw [h1, h2, normalized_eq_normalized_of_isClosure hw hw' h n]

/-- Property. Isotopic knots have the same reduced polynomials: the reduced polynomial is an
invariant of the knot. -/
theorem reduced_eq_of_isotopic {K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.IsotopicB K') (n : ℕ) : reduced K n = reduced K' n :=
  reduced_eq_of_equivalent h.equivalent n

/-- Value. The unknot has the reduced polynomial `1` for every colour `n ≥ 1`: its coloured
Jones function is `J(n) = [n]`. -/
theorem reduced_unknot (n : ℕ) (hn : 1 ≤ n) : reduced Knot.unknot n = 1 := by
  rw [reduced_eq_normalized [] isClosure_mk_nil_unknot, normalized_one_nil n hn]

/-- Value. For the colour `1`, the trivial representation, every knot has the reduced
polynomial `1`. -/
theorem reduced_one (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) : reduced K 1 = 1 := by
  obtain ⟨m, w, -, h⟩ := exists_isClosure_reduced_eq K 1
  rw [h, normalized_colour_one]

/-- Value. For the colour `0`, outside the range `n ≥ 1` of the source, every knot has the
value `0`. -/
theorem reduced_zero (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) : reduced K 0 = 0 := by
  obtain ⟨m, w, hw, h⟩ := exists_isClosure_reduced_eq K 0
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := one_le_of_isClosure hw; omega⟩
  rw [h, normalized_zero_succ]

/-- Value. The right-handed trefoil has, for the colour `2`, the reduced polynomial
`q + q³ - q⁴` in `q = T⁴`, its Jones polynomial. -/
theorem reduced_rightTrefoil_two : reduced Knot.rightTrefoil 2 = T 4 + T 12 - T 16 := by
  rw [reduced_eq_normalized _ isClosure_mk_cube_rightTrefoil, normalized_two_rightTrefoil]

/-- Value. The right-handed trefoil has, for the colour `3`, the reduced polynomial
`q² + q⁵ - q⁷ + q⁸ - q⁹ - q¹⁰ + q¹¹` in `q = T⁴`. -/
theorem reduced_rightTrefoil_three :
    reduced Knot.rightTrefoil 3 = T 8 + T 20 - T 28 + T 32 - T 36 - T 40 + T 44 := by
  rw [reduced_eq_normalized _ isClosure_mk_cube_rightTrefoil, normalized_three_trefoil]

/-- Value. The right-handed trefoil has, for every colour `n`, the reduced polynomial
`q^{n-1} ∑_{k < n} q^{kn} ∏_{j = 1}^{k} (1 - q^{n-j})` in `q = T⁴`. -/
theorem reduced_rightTrefoil (n : ℕ) :
    reduced Knot.rightTrefoil n =
      T (4 * ((n : ℤ) - 1)) * ∑ k ∈ Finset.range n, T (4 * ((k : ℤ) * n)) *
        ∏ j ∈ Finset.range k, (1 - T (4 * ((n : ℤ) - 1 - j))) := by
  rw [reduced_eq_normalized _ isClosure_mk_cube_rightTrefoil,
    normalized_rightTrefoil_eq_sum_one_sub]

/-- Value. The left-handed trefoil has, for the colour `2`, the reduced polynomial
`q⁻¹ + q⁻³ - q⁻⁴` in `q = T⁴`. -/
theorem reduced_leftTrefoil_two :
    reduced Knot.leftTrefoil 2 = T (-4) + T (-12) - T (-16) := by
  have h := normalized_mirror 2 1 [((0 : Fin (1 + 1 - 1)), true), (0, true), (0, true)]
  rw [reduced_eq_normalized _ isClosure_mk_inv_cube_leftTrefoil]
  refine h.trans ?_
  rw [normalized_two_rightTrefoil]
  simp only [map_add, map_sub, invert_T]

/-- The figure-eight knot is a closure of the braid of the word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three
strands. -/
theorem isClosure_mk_figureEight :
    IsClosure (BraidGroup.mk 3 (FreeGroup.mk [(0, true), (1, false), (0, true), (1, false)]))
      Knot.figureEight := by
  rw [ClosedBraid.mk_figureEightWord]
  exact ClosedBraid.isClosure_figureEight

/-- Value. The figure-eight knot has, for every colour `n`, the reduced polynomial
`∑_{k < n} ∏_{i = 1}^{k} (q^n + q^{-n} - q^i - q^{-i})` in `q = T⁴` (Habiro's formula). -/
theorem reduced_figureEight (n : ℕ) :
    reduced Knot.figureEight n =
      ∑ k ∈ Finset.range n, ∏ i ∈ Finset.range k,
        (T (4 * (n : ℤ)) + T (-(4 * (n : ℤ))) - T (4 * ((i : ℤ) + 1)) -
          T (-(4 * ((i : ℤ) + 1))) : ℤ[T;T⁻¹]) := by
  rw [reduced_eq_normalized _ isClosure_mk_figureEight, normalized_figureEight_eq_sum]

/-- Value. The figure-eight knot has, for the colour `2`, the reduced polynomial
`q² - q + 1 - q⁻¹ + q⁻²` in `q = T⁴`, its Jones polynomial. -/
theorem reduced_figureEight_two :
    reduced Knot.figureEight 2 = T 8 - T 4 + 1 - T (-4) + T (-8) := by
  rw [reduced_figureEight]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
    Finset.prod_range_zero, zero_add]
  norm_num
  ring

/-- Non-example. The reduced polynomial for the colour `2` tells the right-handed trefoil from
the unknot and from the left-handed trefoil: it is no constant, and it sees the orientation of
space. -/
theorem reduced_rightTrefoil_ne :
    reduced Knot.rightTrefoil 2 ≠ reduced Knot.unknot 2 ∧
      reduced Knot.rightTrefoil 2 ≠ reduced Knot.leftTrefoil 2 := by
  rw [reduced_rightTrefoil_two, reduced_leftTrefoil_two, reduced_unknot 2 one_le_two]
  constructor
  · intro h
    simpa [-T_zero] using
      congrArg (fun P : ℤ[T;T⁻¹] => P.coeff 4) (h.trans (T_zero (R := ℤ)).symm)
  · intro h
    simpa using congrArg (fun P : ℤ[T;T⁻¹] => P.coeff 4) h

/-- Property. The reduced polynomial of the mirror image of a knot is the reduced polynomial of
the knot with the variable inverted. -/
theorem reduced_mirror (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ) :
    reduced K.mirror n = invert (reduced K n) := by
  obtain ⟨m, w, w₂, L₂, heq, hL₂, hiso⟩ := exists_isClosure_mk K
  have hm : 1 ≤ m := by
    obtain ⟨f, -⟩ := hL₂
    exact (f 0).pos
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h1 : IsClosure (BraidGroup.mk (m + 1) (FreeGroup.mk (w₂.map fun x => (x.1, !x.2))))
      K.mirror := ⟨_, L₂.mirror, rfl, hL₂.mirror, Knot.Link.IsotopicB.mirror hiso⟩
  have h2 : IsClosure (BraidGroup.mk (m + 1) (FreeGroup.mk w₂)) K :=
    ⟨w₂, L₂, rfl, hL₂, hiso⟩
  rw [reduced_eq_normalized _ h1, reduced_eq_normalized _ h2, normalized_mirror]

/-- Property. The statement `J'_K(n) ∈ ℤ[q^{±1}]` of the source: for every colour the reduced
polynomial of a knot is the value at `q = T⁴` of a Laurent polynomial with integer
coefficients. -/
theorem exists_eval₂_eq_reduced (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ) :
    ∃ P : ℤ[T;T⁻¹],
      eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 4).unit P = reduced K n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, by rw [map_zero, reduced_zero]⟩
  obtain ⟨m, w, hw, h⟩ := exists_isClosure_reduced_eq K n
  obtain ⟨hm, -, h2⟩ := normalized_eq_of_isClosure n hn w K hw
  have hu : Units.map (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 4).unit :
      ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 1).unit = v ^ 2 := by
    ext1
    have e1 : (T 1 : ℤ[T;T⁻¹]) = T ((1 : ℕ) : ℤ) := by rw [Nat.cast_one]
    rw [Units.coe_map]
    show eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 4).unit (T 1) = ((v ^ 2 : _ˣ) : _)
    rw [e1, eval₂_T_n, IsUnit.unit_spec, pow_one, Units.val_pow_eq_pow_val]
    show T 4 = (T 2 : ℤ[T;T⁻¹]) ^ 2
    rw [T_pow]
    norm_num
  refine ⟨MelvinMorton.normalisedStateSum ((isUnit_T (R := ℤ) 1).unit ^ n)
    (isUnit_T (R := ℤ) 1).unit (w.reverse.map toCrossing) (⟨0, hm⟩ : Fin m) (n - 1), ?_⟩
  rw [h, h2, MelvinMorton.map_normalisedStateSum, map_pow, hu]

/-- A Laurent polynomial in `T⁴` has no term `T^j` with `j` not divisible by `4`. -/
theorem coeff_eval₂_T_four (P : ℤ[T;T⁻¹]) (j : ℤ) (hj : ¬ (4 : ℤ) ∣ j) :
    (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 4).unit P).coeff j = 0 := by
  induction P using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, add_zero]
  | C_mul_T n a =>
    rw [eval₂_C_mul_T, LinkPoly.val_unit_T_zpow,
      RingHom.congr_fun (RingHom.ext_int (Int.castRingHom ℤ[T;T⁻¹]) C) a, coeff_C_mul_T_apply,
      if_neg]
    rintro rfl
    exact hj (dvd_mul_right 4 n)

/-- Property. In the reduced polynomial of a knot every exponent of `T = q^{1/4}` is divisible
by `4`: no fractional power of `q` occurs. -/
theorem coeff_reduced_eq_zero (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ)
    (j : ℤ) (hj : ¬ (4 : ℤ) ∣ j) : (reduced K n).coeff j = 0 := by
  obtain ⟨P, hP⟩ := exists_eval₂_eq_reduced K n
  rw [← hP]
  exact coeff_eval₂_T_four P j hj

/-- Non-example. The coloured Jones function `J_K(n) = [n] · J'_K(n)` itself is no Laurent
polynomial in `q`: for the unknot and the colour `2` it is `[2] = q^{1/2} + q^{-1/2}`, which is
not the value at `q = T⁴` of a Laurent polynomial. -/
theorem not_exists_eval₂_eq_qInt_mul_reduced_unknot :
    ¬ ∃ P : ℤ[T;T⁻¹], eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 4).unit P =
      qInt v 2 * reduced Knot.unknot 2 := by
  rintro ⟨P, hP⟩
  have h := coeff_eval₂_T_four P 2 (by norm_num)
  have hv : qInt v 2 = (T 2 + T (-2) : ℤ[T;T⁻¹]) := qInt_two v
  rw [hP, reduced_unknot 2 one_le_two, mul_one, hv] at h
  simp at h

/-- Property. The coloured Jones polynomial `ColoredJones.ofLink` of the knot seen in the
3-sphere, whose variable is `q⁻¹`, is the reduced polynomial with the variable inverted. -/
theorem ofLink_toSphere_eq_invert_reduced (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (n : ℕ) : ofLink K.toSphere n = invert (reduced K n) := by
  obtain ⟨m, w, hw, h⟩ := exists_isClosure_reduced_eq K n
  rw [h, ofLink_eq_invert_normalized hw (Knot.Link.IsotopicB.refl _)]

/-- Property. The coloured Jones function of the knot seen in the 3-sphere
(`ColoredJones.IsJonesFunction`), with the value `[n]` on the unknot, is at a colour `n ≥ 1` the
quantum integer `[n]` times the reduced polynomial, read in the variable `t = T⁻¹` of that
function. -/
theorem isJonesFunction_apply_eq {R : Type*} [CommRing R]
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) {J : ℤ → R[T;T⁻¹]}
    (hJ : IsJonesFunction K.toSphere J) (n : ℕ) (hn : 1 ≤ n) :
    J n = eval₂ (Int.castRingHom R[T;T⁻¹]) (isUnit_T (R := R) (-1)).unit
      (qInt v n * reduced K n) := by
  obtain ⟨m, w, hw, -⟩ := exists_isClosure_reduced_eq K n
  have hs : (n : ℤ).sign = 1 := Int.sign_eq_one_of_pos (by exact_mod_cast hn)
  rw [hJ.eq_wordFunction (Knot.Link.IsotopicB.refl _) hw, wordFunction, Int.natAbs_natCast, hs,
    one_smul, qInt_mul_reduced w hw]

/-- Property. For the colour `2` the reduced polynomial of a knot is its Jones polynomial `V(t)`
at `t = q = T⁴`: for every oriented diagram of the knot it is the Jones polynomial of the
diagram (`LinkPoly.jones`), whose variable `t ^ (1 / 2)` is given the value `T²`. -/
theorem reduced_two_eq_jones {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {P : Diagram.PD} {o : P.Orientation} (hP : P.IsDiagramOf o K) :
    reduced K 2 = eval₂ (Int.castRingHom ℤ[T;T⁻¹]) v (LinkPoly.jones P o) := by
  obtain ⟨m, w, w₂, L₂, heq, hL₂, hiso⟩ := exists_isClosure_mk K
  have hm : 1 ≤ m := by
    obtain ⟨f, -⟩ := hL₂
    exact (f 0).pos
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hw₂ : IsClosure (BraidGroup.mk (n + 1) (FreeGroup.mk w₂)) K :=
    ⟨w₂, L₂, rfl, hL₂, hiso⟩
  have hD : (closureDiagram w₂).IsDiagramOf (closureOrientation w₂) K :=
    (Braid.IsClosedBraid.isDiagramOf hL₂).of_isotopic hiso
  have hc : (closureDiagram w₂).numComponentsB = 1 := hD.numComponents_eq
  have h1 : normalized 2 (n + 1) w₂ =
      LinkPoly.jonesAt v (closureDiagram w₂) (closureOrientation w₂) := by
    rw [normalized_two_eq_jonesAt]
    have h := LinkPoly.jonesSum_neg v (isPlanar_closureDiagram w₂) (by omega)
      (closureOrientation w₂)
    rw [hc, Nat.sub_self, pow_zero, one_mul] at h
    exact h
  have hunit : Units.map (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) v : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹])
      (isUnit_T (R := ℤ) 1).unit = v := by
    ext1
    have e3 : (T 1 : ℤ[T;T⁻¹]) = T ((1 : ℕ) : ℤ) := by rw [Nat.cast_one]
    rw [Units.coe_map]
    show eval₂ (Int.castRingHom ℤ[T;T⁻¹]) v (T 1) = v
    rw [e3, eval₂_T_n, pow_one]
  rw [reduced_eq_normalized w₂ hw₂, h1, LinkPoly.jonesAt_eq_of_isDiagramOf v hD hP,
    LinkPoly.jones, LinkPoly.map_jonesAt, hunit]

end ReducedSanity

end ColoredJones
