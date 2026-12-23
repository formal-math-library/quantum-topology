/-
The coloured Jones polynomials of a knot of the 3-sphere as polynomials of one braid word.
-/
import Canon.Alexander.NormalizedPolynomial
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Lemmas.ColoredJones.Closure
import Canon.Lemmas.ColoredJones.OfLink
import Canon.Lemmas.LinkPoly.JonesParity
import Canon.Lemmas.MelvinMorton.Truncation

/-!
# Knots of the 3-sphere as closed braids

A knot of the 3-sphere is presented by a single braid word: with `T⁻¹` in place of `T` the
normalised polynomials of that word are the coloured Jones polynomials of the knot for all
colours, and the Burau polynomial of its braid is the normalised Alexander polynomial of the
knot.  For a word whose closure is a knot the normalised polynomials only have powers of
`q = T⁴`.

## Main results

* `ColoredJones.exists_isClosure_invert_ofLink`: a knot of the 3-sphere has a braid word that
  gives all its coloured Jones polynomials.
* `ColoredJones.coeff_normalized_eq_zero_of_isClosure`, `ColoredJones.coeff_ofLink_eq_zero`: no
  power of `T` with exponent not divisible by `4` occurs for a knot.
* `Alexander.isNormalizedAlexanderPolynomial_iff_of_isClosure`: the normalised Alexander
  polynomial of the knot is the Burau polynomial of the braid.
-/

open scoped Manifold

open LaurentPolynomial

namespace ColoredJones

/-- A knot of the 3-sphere is presented by a braid word whose normalised polynomial is, for
every colour, the coloured Jones polynomial of the knot with the variable inverted. -/
theorem exists_isClosure_invert_ofLink
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (m : ℕ) (w : List (Fin (m - 1) × Bool))
      (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K₀ ∧
        K₀.toSphere.IsotopicB K ∧ ∀ n : ℕ, invert (ofLink K n) = normalized n m w := by
  obtain ⟨K₀, hK₀⟩ := Knot.Link.exists_isotopic_toSphere K
  obtain ⟨m, w, hw⟩ := exists_isClosure_mk K₀
  exact ⟨m, w, K₀, hw, hK₀.symm, fun n => by
    rw [ofLink_eq_invert_normalized hw hK₀.symm n]
    exact involutive_invert _⟩

/-- The coefficients of a Laurent polynomial in `T⁴` at exponents not divisible by `4` are
`0`. -/
theorem coeff_eval₂_unit_T_four (P : ℤ[T;T⁻¹]) {j : ℤ} (hj : ¬ (4 : ℤ) ∣ j) :
    (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 4).unit P).coeff j = 0 := by
  induction P using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, add_zero]
  | C_mul_T n a =>
    rw [eval₂_C_mul_T, LinkPoly.val_unit_T_zpow,
      RingHom.congr_fun (RingHom.ext_int (Int.castRingHom ℤ[T;T⁻¹]) C) a, coeff_C_mul_T_apply,
      if_neg]
    rintro rfl
    exact hj (dvd_mul_right 4 n)

/-- For a braid word whose closure is a knot the normalised polynomial is a Laurent polynomial
in `q = T⁴`: the state sum is taken at `Q = T⁴`, `t = Q ^ n`. -/
theorem exists_eval₂_unit_T_four_eq_normalized {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) (n : ℕ) :
    ∃ P : ℤ[T;T⁻¹],
      eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 4).unit P = normalized n m w := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.one_le_iff_ne_zero.1 (one_le_of_isClosure h))
    exact ⟨0, by rw [map_zero, normalized_zero_succ]⟩
  obtain ⟨hm, -, hJ⟩ := normalized_eq_of_isClosure n hn w K h
  have hu : Units.map (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 4).unit :
      ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 1).unit = v ^ 2 := by
    refine Units.ext ?_
    change eval₂ _ _ (T 1) = ((v ^ 2 : _ˣ) : ℤ[T;T⁻¹])
    rw [eval₂_T, zpow_one, IsUnit.unit_spec, Units.val_pow_eq_pow_val]
    change T 4 = (T 2 : ℤ[T;T⁻¹]) ^ 2
    rw [T_pow]
    norm_num
  refine ⟨MelvinMorton.normalisedStateSum ((isUnit_T (R := ℤ) 1).unit ^ n)
    (isUnit_T (R := ℤ) 1).unit (w.reverse.map toCrossing) (⟨0, hm⟩ : Fin m) (n - 1), ?_⟩
  rw [hJ, MelvinMorton.map_normalisedStateSum, map_pow, hu]

/-- For a braid word whose closure is a knot no exponent of `T` that is not divisible by `4`
occurs in the normalised polynomial. -/
theorem coeff_normalized_eq_zero_of_isClosure {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) (n : ℕ) {j : ℤ}
    (hj : ¬ (4 : ℤ) ∣ j) : (normalized n m w).coeff j = 0 := by
  obtain ⟨P, hP⟩ := exists_eval₂_unit_T_four_eq_normalized w K h n
  rw [← hP]
  exact coeff_eval₂_unit_T_four P hj

/-- In the coloured Jones polynomial of a knot of the 3-sphere every exponent of `T = q^{1/4}`
is divisible by `4`. -/
theorem coeff_ofLink_eq_zero
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (n : ℕ) {j : ℤ}
    (hj : ¬ (4 : ℤ) ∣ j) : (ofLink K n).coeff j = 0 := by
  obtain ⟨m, w, K₀, hw, -, hJ⟩ := exists_isClosure_invert_ofLink K
  have h : invert (normalized n m w) = ofLink K n := by
    rw [← hJ n]
    exact involutive_invert _
  rw [← h, invert_apply]
  exact coeff_normalized_eq_zero_of_isClosure w K₀ hw n (by rwa [Int.dvd_neg])

end ColoredJones

namespace Alexander

/-- Let a knot `K` of the 3-sphere be presented by a braid word.  Then the normalised Alexander
polynomial of `K` is the Burau polynomial of the braid of the word, and nothing else is. -/
theorem isNormalizedAlexanderPolynomial_iff_of_isClosure
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {n : ℕ} {β : Braid.BraidGroup n}
    (hK : K₀.toSphere.IsotopicB K) (hβ : Braid.IsClosure β K₀) (Δ : ℤ[T;T⁻¹]) :
    IsNormalizedAlexanderPolynomial ↥K.complement Δ ↔ Δ = Burau.alexander β := by
  refine ⟨fun h => IsConwayNormalized.eq_alexander_of_isClosure h.2 h.1 hK.symm hβ, ?_⟩
  rintro rfl
  obtain ⟨Δ₀, hΔ₀, hn⟩ := (existsUnique_isAlexanderPolynomial_and_isConwayNormalized K).exists
  rw [← hn.eq_alexander_of_isClosure hΔ₀ hK.symm hβ]
  exact ⟨hΔ₀, hn⟩

end Alexander
