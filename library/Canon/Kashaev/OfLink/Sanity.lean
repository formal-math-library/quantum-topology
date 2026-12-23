/-
Tests of Kashaev's invariant of a link.
-/
import Canon.Kashaev.OfLink
import Canon.Kashaev.Invariant.Sanity
import Canon.Kashaev.LinkInvariant
import Canon.ColoredJones.OfLink
import Canon.Knot.Torus.Witnesses.Trefoil
import Canon.Lemmas.Braid.ClosedBraid.FigureEight
import Canon.Lemmas.ColoredJones.BraidPresentation
import Canon.Lemmas.ColoredJones.FigureEightSum
import Canon.Lemmas.ColoredJones.Mirror
import Canon.Lemmas.ColoredJones.OfLink
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.StandardSymmetries

/-!
# Tests of Kashaev's invariant of a link

Kashaev's invariant `Kashaev.ofLink L N` of a link `L` of the 3-sphere is the number
`Kashaev.invariant N m w` of every braid word that presents `L`, that is, whose braid has a closure
in `ℝ³` that is isotopic to `L` in `S³ = ℝ³ ∪ {∞}`, and there is such a word: the default value of
the definition is never used.  It is an invariant of the link up to isotopy in the 3-sphere and
renumbering of the components.  For `N ≥ 1` and a link with at least one component it is the value
of the coloured Jones polynomial of the link (`ColoredJones.ofLink`) at `q = exp (2πi/N)`, the
theorem of Murakami and Murakami, and it is the scalar of the operator that a presenting word leaves
on one strand, so it agrees with `Kashaev.linkInvariant`.  It is `1` on the unknot; the two trefoils
have the value `-3` for `N = 2` and complex conjugate values, which are not real, for `N = 3`, and
the torus knot `T(3, 2)` of the 3-sphere has the values of the right-handed trefoil; the
figure-eight knot has the values `5` and `13`, and Kashaev's sum for every `N`; a Hopf link has the
value `-2i` for `N = 2`; it vanishes on two unlinked circles for `N ≥ 2`; and the mirror image of a
link has the complex conjugate invariant.
-/

namespace ColoredJones

open LaurentPolynomial

/-- The sixteen entries of the braiding operator `B₊` for `N = 2`: the entry with indices
`c d a b` of the table is the coefficient of `e_c ⊗ e_d` in the image of `e_a ⊗ e_b`. -/
private theorem rPlus_two_entries (c d a b : Fin 2) :
    rPlus 2 (c, d) (a, b) =
      ![![![![T (-1), 0], ![0, 0]], ![![0, 0], ![T 1, 0]]],
        ![![![0, T 1], ![T (-1) - T 3, 0]], ![![0, 0], ![0, T (-1)]]]] c d a b := by
  fin_cases c <;> fin_cases d <;> fin_cases a <;> fin_cases b <;>
    simp [rPlus, bPlus, fPlus, braceFactorial, brace, QuantumGroup.qBinomial_self]
  all_goals
    simp only [sub_mul, ← T_add]
    norm_num

/-- The positive Hopf link, the closure of `σ₀²`: for `N = 2` the polynomial is
`q^{1/2} + q^{5/2}`. -/
private theorem normalized_hopf : normalized 2 2 [(0, true), (0, true)] = T 2 + T 10 := by
  simp [normalized_eq_brokenTrace _ two_ne_zero, brokenTrace, braidMatrix, YangBaxter.wordMatrix,
    YangBaxter.letterMatrix, wordExponent,
    Matrix.mul_apply, sum_fin_two_arrow]
  simp only [rPlus_two_entries, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, add_zero, zero_add,
    add_mul, ← T_add]
  norm_num

end ColoredJones

namespace Kashaev

namespace OfLinkSanity

open scoped Manifold

open Complex LaurentPolynomial Braid Braid.ClosedBraid

variable {k : ℕ}

/-- Property. A braid word that presents the link with no component is the empty word on no
strand, so its number is the one of that word. -/
theorem invariant_eq_of_isClosure_of_zero_components
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0} {m : ℕ}
    {w : List (Fin (m - 1) × Bool)} (h : IsClosure (BraidGroup.mk m (FreeGroup.mk w)) L₀)
    (N : ℕ) : invariant N m w = invariant N 0 [] := by
  obtain ⟨w', L₁, -, ⟨f, hf, -⟩, -⟩ := h
  have hm0 : m = 0 := by
    by_contra hne
    obtain ⟨c, -⟩ := hf ⟨0, Nat.pos_of_ne_zero hne⟩
    exact c.elim0
  subst hm0
  have hw : w = [] := by
    cases w with
    | nil => rfl
    | cons x _ => exact x.1.elim0
  rw [hw]

/-- Property. Braid words whose braids have equivalent links of `ℝ³` as closures, that is links
that are isotopic after a renumbering of the components, have the same Kashaev invariant, for
every `N` and every number of components (Markov's theorem). -/
theorem invariant_eq_invariant_of_isClosure
    {L₀ L₁ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    {m m' : ℕ} {w : List (Fin (m - 1) × Bool)} {w' : List (Fin (m' - 1) × Bool)}
    (h : IsClosure (BraidGroup.mk m (FreeGroup.mk w)) L₀)
    (h' : IsClosure (BraidGroup.mk m' (FreeGroup.mk w')) L₁)
    (h₀₁ : L₀.Equivalent L₁) (N : ℕ) : invariant N m w = invariant N m' w' := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [invariant_zero, invariant_zero]
  cases k with
  | zero =>
    rw [invariant_eq_of_isClosure_of_zero_components h,
      invariant_eq_of_isClosure_of_zero_components h']
  | succ k =>
    exact invariant_eq_of_markovEquiv hN.ne' w w'
      (markovEquiv_of_equivalent_closures (ColoredJones.one_le_of_isClosure h)
        (ColoredJones.one_le_of_isClosure h') h h' h₀₁)

/-- Property. Kashaev's invariant of a link of the 3-sphere is the number of every braid word
that presents the link, whatever the word: of every word whose braid has a closure `L₀` in `ℝ³`
that is isotopic to the link in `S³ = ℝ³ ∪ {∞}`. -/
theorem ofLink_eq_invariant
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} {m : ℕ}
    (w : List (Fin (m - 1) × Bool)) (h : IsClosure (BraidGroup.mk m (FreeGroup.mk w)) L₀)
    (hL : L₀.toSphere.IsotopicB L) (N : ℕ) : ofLink L N = invariant N m w := by
  have hex : ∃! c : ℂ, ∀ (m' : ℕ) (w' : List (Fin (m' - 1) × Bool))
      (L₁ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k),
      IsClosure (BraidGroup.mk m' (FreeGroup.mk w')) L₁ → L₁.toSphere.IsotopicB L →
        invariant N m' w' = c :=
    ⟨invariant N m w, fun m' w' L₁ h' hL' =>
      invariant_eq_invariant_of_isClosure h' h
        (Knot.Link.isotopic_of_isotopic_toSphere (hL'.trans hL.symm)).equivalent N,
      fun c hc => (hc m w L₀ h hL).symm⟩
  rw [ofLink, dif_pos hex]
  exact (hex.choose_spec.1 m w L₀ h hL).symm

/-- Property. For a link of `ℝ³` seen in the 3-sphere, Kashaev's invariant is the number of
every braid word whose braid has the link as a closure. -/
theorem ofLink_toSphere {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} {m : ℕ}
    (w : List (Fin (m - 1) × Bool)) (h : IsClosure (BraidGroup.mk m (FreeGroup.mk w)) L₀)
    (N : ℕ) : ofLink L₀.toSphere N = invariant N m w :=
  ofLink_eq_invariant w h (Knot.Link.IsotopicB.refl _) N

/-- Property. Every link of the 3-sphere is presented by a braid word that gives its invariant:
it is isotopic to a link of `ℝ³`, which is a closure of a braid by the theorem of Alexander.
So the default value of the definition is never used. -/
theorem exists_isClosure_ofLink_eq
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) (N : ℕ) :
    ∃ (m : ℕ) (w : List (Fin (m - 1) × Bool))
      (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k),
      IsClosure (BraidGroup.mk m (FreeGroup.mk w)) L₀ ∧ L₀.toSphere.IsotopicB L ∧
        ofLink L N = invariant N m w := by
  obtain ⟨L₀, hL₀⟩ := Knot.Link.exists_isotopic_toSphere L
  obtain ⟨m, w, hw⟩ := ColoredJones.exists_isClosure_mk L₀
  exact ⟨m, w, L₀, hw, hL₀.symm, ofLink_eq_invariant w hw hL₀.symm N⟩

/-- Property. Kashaev's invariant of a link of the 3-sphere is the only number that all braid
words presenting the link give. -/
theorem eq_ofLink_iff
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) (N : ℕ) (c : ℂ) :
    c = ofLink L N ↔ ∀ (m : ℕ) (w : List (Fin (m - 1) × Bool))
      (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k),
      IsClosure (BraidGroup.mk m (FreeGroup.mk w)) L₀ → L₀.toSphere.IsotopicB L →
        invariant N m w = c := by
  constructor
  · rintro rfl m w L₀ hw hL
    exact (ofLink_eq_invariant w hw hL N).symm
  · intro hc
    obtain ⟨m, w, L₀, hw, hL, he⟩ := exists_isClosure_ofLink_eq L N
    rw [he, hc m w L₀ hw hL]

/-- Property. Links that are isotopic in the 3-sphere have the same Kashaev invariants. -/
theorem ofLink_eq_of_isotopic
    {L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : L.IsotopicB L') (N : ℕ) : ofLink L N = ofLink L' N := by
  obtain ⟨m, w, L₀, hw, hL, he⟩ := exists_isClosure_ofLink_eq L N
  rw [he, ofLink_eq_invariant w hw (hL.trans h)]

/-- Property. Equivalent links of the 3-sphere, that is links that are isotopic after a
renumbering of the components, have the same Kashaev invariants. -/
theorem ofLink_eq_of_equivalent
    {L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : L.Equivalent L') (N : ℕ) : ofLink L N = ofLink L' N := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨m, w, L₀, hw, hL, he⟩ := exists_isClosure_ofLink_eq L N
  have hw' : IsClosure (BraidGroup.mk m (FreeGroup.mk w)) (L₀.reindex σ) :=
    hw.of_equivalent ⟨σ, Knot.Link.IsotopicB.refl _⟩
  have hL' : (L₀.reindex σ).toSphere.IsotopicB L' :=
    Knot.Link.IsotopicB.trans (hL.reindex σ) hσ
  rw [he, ofLink_eq_invariant w hw' hL']

/-- Property (Murakami and Murakami, Theorem 4.9). For `N ≥ 1`, Kashaev's invariant of a link
of the 3-sphere with at least one component is the value of the coloured Jones polynomial of
the link for the colour `N` at `T = exp (2πi/(4N))`, that is at `q = T⁴ = exp (2πi/N)`. -/
theorem ofLink_eq_eval₂_coloredJones {N : ℕ} (hN : N ≠ 0)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)) :
    ofLink L N =
      eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (exp (2 * Real.pi * I / N / 4)) (exp_ne_zero _))
        (ColoredJones.ofLink L N) := by
  obtain ⟨m, w, L₀, hw, hL, he⟩ := exists_isClosure_ofLink_eq L N
  have hinv : (Units.mk0 (exp (2 * Real.pi * I / N / 4)) (exp_ne_zero _))⁻¹ =
      Units.mk0 (exp (-(2 * Real.pi * I / N / 4))) (exp_ne_zero _) := by
    ext
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_mk0, exp_neg]
  rw [he, invariant_eq_coloredJones hN (ColoredJones.one_le_of_isClosure hw),
    ColoredJones.eval₂_ofLink hw hL, hinv]

/-- Property. The source's form of the invariant, as the scalar of an operator on one strand:
for `N ≥ 1` and a braid word `w` that presents a link `L` with at least one component, the
operator on `ℂ^N` that is left when all strands of the word but the first are closed through
`μ_K` is `(-s)^e ⟨L⟩_N` times the identity, where `e` is the exponent sum of the word. -/
theorem oneTangle_eq_ofLink_smul {N : ℕ} (hN : N ≠ 0)
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)}
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k + 1)} {m : ℕ}
    (w : List (Fin (m - 1) × Bool)) (h : IsClosure (BraidGroup.mk m (FreeGroup.mk w)) L₀)
    (hL : L₀.toSphere.IsotopicB L) :
    YangBaxter.oneTangle (rMatrix N) (rMatrix N)⁻¹ (mu N) m w =
      ((-s N) ^ YangBaxter.wordExponent w * ofLink L N) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  rw [ofLink_eq_invariant w h hL]
  exact oneTangle_eq_invariant_smul hN (ColoredJones.one_le_of_isClosure h) w

/-- Property. Kashaev's invariant is the same number as `Kashaev.linkInvariant`, the common scalar
of the operators that the braid words presenting the link leave on one strand. -/
theorem ofLink_eq_linkInvariant {N : ℕ} (hN : N ≠ 0)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)) :
    ofLink L N = linkInvariant L N := by
  have : NeZero N := ⟨hN⟩
  have hs : -s N ≠ 0 := neg_ne_zero.2 (exp_ne_zero _)
  have key : ∀ (m : ℕ) (w : List (Fin (m - 1) × Bool))
      (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k + 1)),
      IsClosure (BraidGroup.mk m (FreeGroup.mk w)) L₀ → L₀.toSphere.IsotopicB L →
        (-s N) ^ (-YangBaxter.wordExponent w) •
            YangBaxter.oneTangle (rMatrix N) (rMatrix N)⁻¹ (mu N) m w =
          ofLink L N • (1 : Matrix (Fin N) (Fin N) ℂ) := fun m w L₀ h hL => by
    rw [oneTangle_eq_ofLink_smul hN w h hL, smul_smul, zpow_neg,
      inv_mul_cancel_left₀ (zpow_ne_zero _ hs)]
  rw [linkInvariant]
  split_ifs with hex
  · exact hex.unique key hex.choose_spec.1
  · refine (hex ⟨ofLink L N, key, fun c hc => ?_⟩).elim
    obtain ⟨m, w, L₀, hw, hL, -⟩ := exists_isClosure_ofLink_eq L N
    simpa using (congrFun₂ ((key m w L₀ hw hL).symm.trans (hc m w L₀ hw hL)) 0 0).symm

/-- Value. The unknot has Kashaev invariant `1` for every `N ≥ 1`. -/
theorem ofLink_unknot {N : ℕ} (hN : N ≠ 0) : ofLink Knot.unknot.toSphere N = 1 := by
  rw [ofLink_toSphere _ ColoredJones.isClosure_mk_nil_unknot, invariant_unknot hN]

/-- Value. For `N = 1`, outside the range `N ≥ 2` of the source, every link has the invariant
`1`. -/
theorem ofLink_one
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) :
    ofLink L 1 = 1 := by
  obtain ⟨m, w, L₀, hw, hL, he⟩ := exists_isClosure_ofLink_eq L 1
  rw [he, invariant_one]

/-- Value. For `N = 0`, outside the range `N ≥ 2` of the source, every link has the invariant
`0`. -/
theorem ofLink_zero
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) :
    ofLink L 0 = 0 := by
  obtain ⟨m, w, L₀, hw, hL, he⟩ := exists_isClosure_ofLink_eq L 0
  rw [he, invariant_zero]

/-- Value. The link with no component, presented only by the empty braid on no strand, has the
invariant `1` for every `N ≥ 1`, and not the default value `0`. -/
theorem ofLink_of_zero_components
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) {N : ℕ}
    (hN : N ≠ 0) : ofLink L N = 1 := by
  obtain ⟨m, w, L₀, hw, hL, he⟩ := exists_isClosure_ofLink_eq L N
  rw [he, invariant_eq_of_isClosure_of_zero_components hw, invariant_zero_strands hN]

/-- Value. The right-handed trefoil has, for `N = 2`, the invariant `-3`: the value of its
Jones polynomial at `-1`. -/
theorem ofLink_rightTrefoil_two : ofLink Knot.rightTrefoil.toSphere 2 = -3 := by
  rw [ofLink_toSphere _ ColoredJones.isClosure_mk_cube_rightTrefoil, invariant_two_trefoil]

/-- Value. The left-handed trefoil has, for `N = 2`, the invariant `-3` as well. -/
theorem ofLink_leftTrefoil_two : ofLink Knot.leftTrefoil.toSphere 2 = -3 := by
  rw [ofLink_toSphere _ ColoredJones.isClosure_mk_inv_cube_leftTrefoil,
    invariant_two_trefoil_mirror]

/-- Value. The right-handed trefoil has, for `N = 3`, the invariant `1 + 6q` with
`q = exp (2πi/3)`, the square of `Kashaev.s 3 = exp (πi/3)`: it is not a real number. -/
theorem ofLink_rightTrefoil_three : ofLink Knot.rightTrefoil.toSphere 3 = 1 + 6 * s 3 ^ 2 := by
  rw [ofLink_toSphere _ ColoredJones.isClosure_mk_cube_rightTrefoil, invariant_three_trefoil]

/-- Value. The left-handed trefoil has, for `N = 3`, the invariant `-5 - 6q = 1 + 6q²` with
`q = exp (2πi/3)`, the complex conjugate of the invariant of the right-handed trefoil. -/
theorem ofLink_leftTrefoil_three : ofLink Knot.leftTrefoil.toSphere 3 = -5 - 6 * s 3 ^ 2 := by
  rw [ofLink_toSphere _ ColoredJones.isClosure_mk_inv_cube_leftTrefoil,
    invariant_three_trefoil_mirror]

/-- Value. The torus knot `T(3, 2)` of the 3-sphere, which is the right-handed trefoil, has
the invariant `-3` for `N = 2` and `1 + 6q` with `q = exp (2πi/3)` for `N = 3`. -/
theorem ofLink_torusKnot_three_two (h : Int.gcd 3 2 = 1) :
    ofLink (Knot.torusKnot 3 2 h) 2 = -3 ∧ ofLink (Knot.torusKnot 3 2 h) 3 = 1 + 6 * s 3 ^ 2 := by
  rw [← ofLink_eq_of_isotopic (Knot.TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot h),
    ← ofLink_eq_of_isotopic (Knot.TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot h)]
  exact ⟨ofLink_rightTrefoil_two, ofLink_rightTrefoil_three⟩

/-- The figure-eight knot is presented by the word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands. -/
theorem isClosure_mk_figureEight :
    IsClosure (BraidGroup.mk 3 (FreeGroup.mk [(0, true), (1, false), (0, true), (1, false)]))
      Knot.figureEight := by
  rw [mk_figureEightWord]
  exact isClosure_figureEight

/-- Value. The figure-eight knot has the invariant `5` for `N = 2` and `13` for `N = 3`. -/
theorem ofLink_figureEight_two_three :
    ofLink Knot.figureEight.toSphere 2 = 5 ∧ ofLink Knot.figureEight.toSphere 3 = 13 := by
  rw [ofLink_toSphere _ isClosure_mk_figureEight, ofLink_toSphere _ isClosure_mk_figureEight,
    invariant_two_figureEight, invariant_three_figureEight]
  exact ⟨rfl, rfl⟩

/-- Value. The figure-eight knot has, for every `N ≥ 1`, Kashaev's sum
`∑_{k < N} ∏_{i = 1}^{k} |1 - q^i|²` with `q = exp (2πi/N)`. -/
theorem ofLink_figureEight {N : ℕ} (hN : N ≠ 0) :
    ofLink Knot.figureEight.toSphere N =
      ∑ k ∈ Finset.range N, ∏ i ∈ Finset.range k,
        ((normSq (1 - exp (2 * Real.pi * I / N) ^ (i + 1)) : ℝ) : ℂ) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [ofLink_toSphere _ isClosure_mk_figureEight,
    invariant_eq_coloredJones hN (by norm_num), ColoredJones.normalized_figureEight_eq_sum,
    map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hqn : ‖exp (2 * Real.pi * I / N) ^ (i + 1)‖ = 1 := by
    have e : 2 * (Real.pi : ℂ) * I / N = ((2 * Real.pi / N : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [norm_pow, e, norm_exp_ofReal_mul_I, one_pow]
  have hconj : starRingEnd ℂ (exp (2 * Real.pi * I / N) ^ (i + 1)) =
      (exp (2 * Real.pi * I / N) ^ (i + 1))⁻¹ := (inv_eq_conj hqn).symm
  have h1 : exp (-(2 * Real.pi * I / N / 4)) ^ (4 * (N : ℤ)) = 1 := by
    rw [← exp_int_mul]
    have e : ((4 * (N : ℤ) : ℤ) : ℂ) * -(2 * Real.pi * I / N / 4) = -(2 * Real.pi * I) := by
      push_cast
      field_simp
    rw [e, exp_neg, exp_two_pi_mul_I, inv_one]
  have h2 : exp (-(2 * Real.pi * I / N / 4)) ^ (-(4 * (N : ℤ))) = 1 := by
    rw [zpow_neg, h1, inv_one]
  have h3 : exp (-(2 * Real.pi * I / N / 4)) ^ (-(4 * ((i : ℤ) + 1))) =
      exp (2 * Real.pi * I / N) ^ (i + 1) := by
    rw [← exp_int_mul, ← exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have h4 : exp (-(2 * Real.pi * I / N / 4)) ^ (4 * ((i : ℤ) + 1)) =
      (exp (2 * Real.pi * I / N) ^ (i + 1))⁻¹ := by
    rw [← h3, zpow_neg, inv_inv]
  have hc : starRingEnd ℂ (1 - exp (2 * Real.pi * I / N) ^ (i + 1)) =
      1 - (exp (2 * Real.pi * I / N) ^ (i + 1))⁻¹ := by
    rw [map_sub, map_one, hconj]
  rw [← mul_conj, hc]
  simp only [map_add, map_sub, eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0, h1, h2, h3,
    h4]
  have hne : exp (2 * Real.pi * I / N) ^ (i + 1) ≠ 0 := pow_ne_zero _ (exp_ne_zero _)
  field_simp
  ring

/-- Example. A Hopf link: the word `σ₀²` on two strands has a closed braid with two components,
and every such link has, for `N = 2`, the invariant `-2i`. -/
theorem ofLink_hopf_two :
    (∃ L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
        IsClosedBraid ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) L₀) ∧
      ∀ L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
        IsClosedBraid ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) L₀ →
          ofLink L₀.toSphere 2 = -2 * I := by
  refine ⟨?_, fun L₀ hL₀ => ?_⟩
  · have hf : ∀ k : Fin 2, ∃! c : Fin 2,
        (strandPerm ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))).SameCycle
          (![0, 1] c) k := by
      unfold ExistsUnique
      decide
    exact ⟨closedBraid _ ![0, 1] hf, isClosedBraid_closedBraid _ _ hf⟩
  · have hx : exp (-(2 * Real.pi * I / (2 : ℕ) / 4)) ^ (2 : ℤ) = -I := by
      rw [← exp_int_mul]
      have e : ((2 : ℤ) : ℂ) * -(2 * Real.pi * I / (2 : ℕ) / 4) = (-(Real.pi / 2) : ℂ) * I := by
        push_cast
        ring
      rw [e, exp_mul_I, cos_neg, sin_neg, cos_pi_div_two, sin_pi_div_two]
      ring
    have hx10 : exp (-(2 * Real.pi * I / (2 : ℕ) / 4)) ^ (10 : ℤ) = -I := by
      have e : (10 : ℤ) = 2 * 5 := by norm_num
      rw [e, zpow_mul, hx]
      have h5 : (-I) ^ (5 : ℤ) = (-I) ^ (5 : ℕ) := by norm_cast
      rw [h5]
      have h2 : (-I) ^ 5 = ((-I) ^ 2) ^ 2 * (-I) := by ring
      rw [h2, neg_sq, I_sq]
      ring
    rw [ofLink_toSphere _ ⟨_, L₀, rfl, hL₀, Knot.Link.IsotopicB.refl L₀⟩,
      invariant_eq_coloredJones two_ne_zero (by norm_num), ColoredJones.normalized_hopf, map_add,
      eval₂_T, eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, Units.val_mk0, hx,
      hx10]
    ring

/-- Example. Two unlinked circles: the empty word on two strands has a closed braid with two
components, and every such link has the invariant `0` for every `N ≥ 2`: Kashaev's invariant
vanishes on a split link. -/
theorem ofLink_unlink {N : ℕ} (hN : 2 ≤ N) :
    (∃ L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
        IsClosedBraid ([] : List (Fin (2 - 1) × Bool)) L₀) ∧
      ∀ L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
        IsClosedBraid ([] : List (Fin (2 - 1) × Bool)) L₀ → ofLink L₀.toSphere N = 0 := by
  refine ⟨?_, fun L₀ hL₀ => ?_⟩
  · have hf : ∀ k : Fin 2, ∃! c : Fin 2,
        (strandPerm ([] : List (Fin (2 - 1) × Bool))).SameCycle (![0, 1] c) k := by
      unfold ExistsUnique
      decide
    exact ⟨closedBraid _ ![0, 1] hf, isClosedBraid_closedBraid _ _ hf⟩
  · rw [ofLink_toSphere _ ⟨_, L₀, rfl, hL₀, Knot.Link.IsotopicB.refl L₀⟩, invariant_unlink hN]

/-- Non-example. Kashaev's invariant tells the right-handed trefoil from the unknot for `N = 2`
and from the left-handed trefoil for `N = 3`: it is no constant, and it sees the orientation of
space. -/
theorem ofLink_rightTrefoil_ne :
    ofLink Knot.rightTrefoil.toSphere 2 ≠ ofLink Knot.unknot.toSphere 2 ∧
      ofLink Knot.rightTrefoil.toSphere 3 ≠ ofLink Knot.leftTrefoil.toSphere 3 := by
  rw [ofLink_rightTrefoil_two, ofLink_unknot two_ne_zero, ofLink_rightTrefoil_three,
    ofLink_leftTrefoil_three]
  refine ⟨by norm_num, fun h => ?_⟩
  have h2 : s 3 ^ 2 = -(1 / 2 : ℂ) := by linear_combination (1 / 12 : ℂ) * h
  have h3 := s_three_pow_three
  have h4 : s 3 = 2 := by
    have : s 3 ^ 3 = s 3 * s 3 ^ 2 := by ring
    rw [this, h2] at h3
    linear_combination (-2 : ℂ) * h3
  rw [h4] at h2
  norm_num at h2

/-- Property. The mirror image of a link of `ℝ³` has, in the 3-sphere, the complex conjugate
Kashaev invariant. -/
theorem ofLink_mirror (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (N : ℕ) :
    ofLink L₀.mirror.toSphere N = starRingEnd ℂ (ofLink L₀.toSphere N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [ofLink_zero, ofLink_zero, map_zero]
  cases k with
  | zero =>
    rw [ofLink_of_zero_components _ hN.ne', ofLink_of_zero_components _ hN.ne', map_one]
  | succ k =>
    obtain ⟨m, w, w₂, L₂, heq, hL₂, hiso⟩ := ColoredJones.exists_isClosure_mk L₀
    have hm : 1 ≤ m := by
      obtain ⟨f, -⟩ := hL₂
      exact (f 0).pos
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have h1 : IsClosure (BraidGroup.mk (m + 1) (FreeGroup.mk (w₂.map fun x => (x.1, !x.2))))
        L₀.mirror := ⟨_, L₂.mirror, rfl, hL₂.mirror, Knot.Link.IsotopicB.mirror hiso⟩
    have h2 : IsClosure (BraidGroup.mk (m + 1) (FreeGroup.mk w₂)) L₀ :=
      ⟨w₂, L₂, rfl, hL₂, hiso⟩
    have hnorm : ‖exp (-(2 * Real.pi * I / N / 4))‖ = 1 := by
      have e : -(2 * (Real.pi : ℂ) * I / N / 4) = ((-(2 * Real.pi / N / 4) : ℝ) : ℂ) * I := by
        push_cast
        ring
      rw [e, norm_exp_ofReal_mul_I]
    have hinv : (Units.mk0 (exp (-(2 * Real.pi * I / N / 4))) (exp_ne_zero _))⁻¹ =
        Units.map (starRingEnd ℂ : ℂ →* ℂ)
          (Units.mk0 (exp (-(2 * Real.pi * I / N / 4))) (exp_ne_zero _)) := by
      ext
      rw [Units.val_inv_eq_inv_val, Units.coe_map, Units.val_mk0]
      exact inv_eq_conj hnorm
    rw [ofLink_toSphere _ h1, ofLink_toSphere _ h2,
      invariant_eq_coloredJones hN.ne' (Nat.succ_pos m),
      invariant_eq_coloredJones hN.ne' (Nat.succ_pos m), ColoredJones.normalized_mirror,
      eval₂_invert, hinv, ColoredJones.eval₂_conj]

end OfLinkSanity

end Kashaev
