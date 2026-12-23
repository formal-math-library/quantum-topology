import Canon.Lemmas.ColoredJones.TorusBraid
import Canon.Lemmas.ColoredJones.TorusAsymptotics
import Canon.Lemmas.ColoredJones.Invariance
import Canon.Lemmas.ColoredJones.Mirror
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosedBraid.TorusKnot
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.StandardSymmetries
import Canon.Lemmas.PLMarkov.Assembly

/-!
# The growth of the coloured Jones polynomials of torus knots

For a knot `K` of `ℝ³` whose image in the 3-sphere is isotopic to a torus knot `T(a, b)` with
coprime `a, b ≥ 2`, the values at `T = exp (2πi / (4N))`, that is at `q = exp (2πi / N)`, of the
coloured Jones polynomials `ColoredJones.normalized N m w` of any braid word `w` with closure `K`
are not zero for large `N`, and `log |J_N| / N` tends to `0`.

By Markov's theorem the polynomials do not depend on the braid word, so that the word of the
torus braid can be used; for it the polynomials are given by the formula of Rosso–Jones and
Morton (`ColoredJones.unnormalized_torusBraid`), whose values at the roots of unity are estimated
in `ColoredJones.eventually_ne_zero_and_tendsto_of_torus_formula`.

## Main results

* `ColoredJones.normalized_eq_of_isClosure_of_isotopic`: braid words with isotopic closures have
  the same coloured Jones polynomials.
* `ColoredJones.exists_isClosure_mirror_norm_eval₂_eq`: the mirror image has coloured Jones
  polynomials with the same absolute values on the unit circle.
* `ColoredJones.eventually_ne_zero_and_tendsto_of_isotopic_torusKnot`: the limit for knots
  isotopic to `T(a, b)`, `a, b ≥ 2`.
* `ColoredJones.eventually_ne_zero_and_tendsto_of_isotopic_unknot`: the limit for unknots.
* `ColoredJones.eventually_ne_zero_and_tendsto_of_mirror`: the limit passes from the mirror image
  of a knot to the knot.
-/

open scoped Manifold
open LaurentPolynomial

namespace ColoredJones

open Braid

/-- The unknot, as the closure of the braid on one strand, has the polynomial `1` for every
colour `N ≥ 1`. -/
theorem normalized_one_nil (N : ℕ) (hN : 1 ≤ N) : normalized N 1 [] = 1 := by
  have hnil : braidMatrix N 1 [] = 1 := by
    simp [braidMatrix, YangBaxter.wordMatrix]
  rw [normalized_eq_brokenTrace N one_ne_zero, brokenTrace, hnil,
    Finset.sum_eq_single (fun _ => (⟨0, hN⟩ : Fin N))]
  · simp [wordExponent]
  · intro a _ ha
    rw [if_neg]
    intro h
    apply ha
    funext j
    exact Fin.ext (h j (by omega))
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The points `exp (2πi / (4N))` lie on the unit circle. -/
theorem norm_exp_two_pi_div_four (N : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I / N / 4)‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I / N / 4 = ((2 * Real.pi / N / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Two braid words whose closures are isotopic knots have the same coloured Jones polynomials:
by Markov's theorem the braids are Markov equivalent. -/
theorem normalized_eq_of_isClosure_of_isotopic
    {K K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hiso : K.IsotopicB K₀) {m m₀ : ℕ}
    (w : List (Fin (m - 1) × Bool)) (w₀ : List (Fin (m₀ - 1) × Bool))
    (hw : IsClosure (BraidGroup.mk m (FreeGroup.mk w)) K)
    (h₀ : IsClosure (BraidGroup.mk m₀ (FreeGroup.mk w₀)) K₀) (N : ℕ) :
    normalized N m w = normalized N m₀ w₀ := by
  have hm : 1 ≤ m := by
    obtain ⟨w₂, L₂, -, ⟨f, -⟩, -⟩ := hw
    exact (f 0).pos
  have hm₀ : 1 ≤ m₀ := by
    obtain ⟨w₂, L₂, -, ⟨f, -⟩, -⟩ := h₀
    exact (f 0).pos
  exact normalized_eq_of_markovEquiv N w w₀
    (markovEquiv_of_equivalent_closures hm hm₀ hw h₀ hiso.equivalent)

/-- A braid word with closure the knot `K` gives a braid word with closure the mirror image of
`K` whose coloured Jones polynomials have, at every point of the unit circle, values of the same
absolute value. -/
theorem exists_isClosure_mirror_norm_eval₂_eq
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {m : ℕ}
    (w : List (Fin (m - 1) × Bool)) (hw : IsClosure (BraidGroup.mk m (FreeGroup.mk w)) K) :
    ∃ w' : List (Fin (m - 1) × Bool), IsClosure (BraidGroup.mk m (FreeGroup.mk w')) K.mirror ∧
      ∀ (N : ℕ) (ζ : ℂˣ), ‖(ζ : ℂ)‖ = 1 →
        ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) ζ (normalized N m w')‖ =
          ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) ζ (normalized N m w)‖ := by
  obtain ⟨w₂, L₂, heq, hL₂, hiso⟩ := hw
  have hm : 1 ≤ m := by
    obtain ⟨f, -⟩ := hL₂
    exact (f 0).pos
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  refine ⟨w₂.map fun x => (x.1, !x.2), ⟨_, L₂.mirror, rfl, hL₂.mirror, hiso.mirror⟩,
    fun N ζ hζ => ?_⟩
  rw [norm_eval₂_normalized_mirror N m w₂ ζ hζ, normalized_congr N (m + 1) heq]

/-- **Torus braids.** For coprime `a, b ≥ 2` the coloured Jones polynomials of a word of the
torus braid on `b` strands with `a` twists have non-zero values at `exp (2πi / (4N))` for all
large `N`, and the logarithms of their absolute values, divided by `N`, tend to `0`. -/
theorem eventually_ne_zero_and_tendsto_torusBraid (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : Nat.Coprime a b) (w : List (Fin (b - 1) × Bool))
    (hw : BraidGroup.mk b (FreeGroup.mk w) = torusBraid b a) :
    (∀ᶠ N : ℕ in Filter.atTop,
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
          (normalized N b w) ≠ 0) ∧
      Filter.Tendsto
        (fun N : ℕ =>
          Real.log ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
            (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
            (normalized N b w)‖ / N)
        Filter.atTop (nhds 0) :=
  eventually_ne_zero_and_tendsto_of_torus_formula b a hb ha hab.symm
    (fun N => normalized N b w) fun N _ =>
      (unnormalized_of_ne_zero N (by omega) w).symm.trans
        (unnormalized_torusBraid N b hb a (Nat.isCoprime_iff_coprime.2 hab.symm) w hw)

/-- **Knots isotopic to positive torus knots.** For coprime `a, b ≥ 2` and a knot `K` of `ℝ³`
whose image in the 3-sphere is isotopic to the torus knot `T(a, b)`, the coloured Jones
polynomials of every braid word with closure `K` have non-zero values at `exp (2πi / (4N))` for
all large `N`, and the logarithms of their absolute values, divided by `N`, tend to `0`. -/
theorem eventually_ne_zero_and_tendsto_of_isotopic_torusKnot (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : Int.gcd (a : ℤ) (b : ℤ) = 1) {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.toSphere.IsotopicB (Knot.torusKnot a b h)) {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (hw : IsClosure (BraidGroup.mk m (FreeGroup.mk w)) K) :
    (∀ᶠ N : ℕ in Filter.atTop,
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
          (normalized N m w) ≠ 0) ∧
      Filter.Tendsto
        (fun N : ℕ =>
          Real.log ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
            (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
            (normalized N m w)‖ / N)
        Filter.atTop (nhds 0) := by
  obtain ⟨K₀, hK₀, hsph⟩ := Braid.exists_isClosure_torusBraid b a hb (by omega) h
  have hiso : K.IsotopicB K₀ := Knot.Link.isotopic_toSphere_iff.1 (hsph ▸ hK)
  obtain ⟨g, hg⟩ := BraidGroup.mk_surjective b (torusBraid b a)
  obtain ⟨w₀, rfl⟩ : ∃ w₀, FreeGroup.mk w₀ = g := Quot.exists_rep g
  have hab : Nat.Coprime a b := by simpa [Int.gcd_natCast_natCast] using h
  have key := eventually_ne_zero_and_tendsto_torusBraid a b ha hb hab w₀ hg
  have heq : ∀ N, normalized N m w = normalized N b w₀ :=
    normalized_eq_of_isClosure_of_isotopic hiso w w₀ hw (hg ▸ hK₀)
  simp only [heq]
  exact key

/-- **Unknots.** The coloured Jones polynomials of every braid word whose closure is isotopic
to the unknot are `1` for all colours `N ≥ 1`: their values at `exp (2πi / (4N))` are not zero
and the logarithms of their absolute values vanish. -/
theorem eventually_ne_zero_and_tendsto_of_isotopic_unknot
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsotopicB Knot.unknot) {m : ℕ}
    (w : List (Fin (m - 1) × Bool)) (hw : IsClosure (BraidGroup.mk m (FreeGroup.mk w)) K) :
    (∀ᶠ N : ℕ in Filter.atTop,
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
          (normalized N m w) ≠ 0) ∧
      Filter.Tendsto
        (fun N : ℕ =>
          Real.log ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
            (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
            (normalized N m w)‖ / N)
        Filter.atTop (nhds 0) := by
  have h1 : IsClosure (BraidGroup.mk 1 (FreeGroup.mk ([] : List (Fin (1 - 1) × Bool))))
      Knot.unknot := by
    have h := Braid.ClosedBraid.isClosure_one_unknot
    rwa [← map_one (BraidGroup.mk 1), FreeGroup.one_eq_mk] at h
  have heq : ∀ N, 1 ≤ N → normalized N m w = 1 := fun N hN =>
    (normalized_eq_of_isClosure_of_isotopic hK w [] hw h1 N).trans (normalized_one_nil N hN)
  refine ⟨Filter.eventually_atTop.2 ⟨1, fun N hN => ?_⟩, ?_⟩
  · rw [heq N hN, map_one]
    exact one_ne_zero
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    rw [heq N hN, map_one, norm_one, Real.log_one, zero_div]

/-- **Mirror images.** If the coloured Jones polynomials of every braid word with closure the
mirror image of `K` have non-zero values at `exp (2πi / (4N))` for all large `N` and the
logarithms of their absolute values, divided by `N`, tend to `c`, then the same holds for every
braid word with closure `K`. -/
theorem eventually_ne_zero_and_tendsto_of_mirror
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {c : ℝ}
    (hmir : ∀ (m : ℕ) (w : List (Fin (m - 1) × Bool)),
      IsClosure (BraidGroup.mk m (FreeGroup.mk w)) K.mirror →
        (∀ᶠ N : ℕ in Filter.atTop,
          LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
            (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
            (normalized N m w) ≠ 0) ∧
        Filter.Tendsto
          (fun N : ℕ =>
            Real.log ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
              (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4))
                (Complex.exp_ne_zero _))
              (normalized N m w)‖ / N)
          Filter.atTop (nhds c))
    {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (hw : IsClosure (BraidGroup.mk m (FreeGroup.mk w)) K) :
    (∀ᶠ N : ℕ in Filter.atTop,
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
          (normalized N m w) ≠ 0) ∧
      Filter.Tendsto
        (fun N : ℕ =>
          Real.log ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
            (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
            (normalized N m w)‖ / N)
        Filter.atTop (nhds c) := by
  obtain ⟨w', hw', hnorm⟩ := exists_isClosure_mirror_norm_eval₂_eq w hw
  obtain ⟨h1, h2⟩ := hmir m w' hw'
  have hn : ∀ N : ℕ,
      ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
        (normalized N m w')‖ =
      ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
        (normalized N m w)‖ := fun N =>
    hnorm N _ (by rw [Units.val_mk0]; exact norm_exp_two_pi_div_four N)
  refine ⟨h1.mono fun N hN => ?_, ?_⟩
  · rw [← norm_ne_zero_iff, ← hn N, norm_ne_zero_iff]
    exact hN
  · simpa only [hn] using h2

end ColoredJones
