/-
Tests of Kashaev's volume conjecture for a knot.
-/
import Canon.ColoredJones.KashaevConjecture
import Canon.Hyperbolic.Volume.Sanity
import Canon.Kashaev.OfLink.Sanity
import Canon.Lemmas.ColoredJones.DeformedRoot
import Canon.Lemmas.ColoredJones.ExpValue
import Canon.Lemmas.Hyperbolic.Lobachevsky
import Canon.Lemmas.Knot.TorusKnotNoFiniteVolume

/-!
# Tests of Kashaev's volume conjecture for a knot

The terms `ColoredJones.kashaevTerm K N` of the sequence of the conjecture are `0` for the
unknot and for `N = 1`; the right-handed trefoil has the term `π log 3` for `N = 2`, where
`J_2 = -3`.  By the theorem of Murakami and Murakami the terms are
`2π log |⟨K⟩_N| / N` for Kashaev's invariant `⟨K⟩_N`.  For the figure-eight knot the terms
tend to `6 Λ(π/3) = 2.0298…`, and for the positive torus knots they tend to `0`.

The unknot and the positive torus knots, whose complements have no complete hyperbolic structure
of finite volume, so that their hyperbolic volume `⊤` gives the real number `0`, have the
property `ColoredJones.KashaevConjectureFor`; so has the right-handed trefoil, whose terms are
not `0`.  A knot isotopic to the figure-eight knot has
the property exactly when the hyperbolic volume of its complement is `6 Λ(π/3)`, and then its
complement carries a complete hyperbolic structure of finite volume; it would not have the
property if that volume gave the real number `0`.  A knot with the property has the limit of the
sequence as the real number given by the volume of its complement, and when this number is
positive the values of its coloured Jones
polynomials at the roots of unity are not zero from some `N` on, so that the value of `log 0`
is not used.  The property is invariant under isotopy, it can be stated for the terms with
`N ≥ 2` alone, and it can be stated through Kashaev's invariants.  When all complete hyperbolic
structures on the complement have one volume, as Mostow–Prasad rigidity says for a structure of
finite volume, the property is the convergence to that volume.

The complement of the figure-eight knot is not proved hyperbolic in these tests: that the
figure-eight knot has the property is reduced to the value of the volume of its complement.
-/

namespace ColoredJones

namespace KashaevConjectureSanity

open scoped Manifold Real Topology ENNReal

open LaurentPolynomial Complex Filter

/-- The term of the sequence is computed at `T = exp x` for every way `x` of writing the
exponent `2πi/(4N)`. -/
theorem kashaevTerm_eq
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (N : ℕ) {x : ℂ}
    (hx : 2 * π * I / N / 4 = x) :
    kashaevTerm K N = 2 * π * Real.log ‖eval₂ (Int.castRingHom ℂ)
      (Units.mk0 (exp x) (exp_ne_zero x)) (ofLink K N)‖ / N := by
  subst hx
  rfl

/-- Value. Every term of the sequence of the unknot is `0`: its polynomials are `1`. -/
theorem kashaevTerm_unknot (N : ℕ) : kashaevTerm Knot.unknot.toSphere N = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact div_eq_zero_iff.2 (Or.inr Nat.cast_zero)
  · rw [kashaevTerm, MelvinMorton.ofLink_unknot N hN, map_one, norm_one, Real.log_one, mul_zero,
      zero_div]

/-- Value. The term of `N = 1` is `0` for every knot: the polynomial of the colour `1` is
`1`. -/
theorem kashaevTerm_one
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    kashaevTerm K 1 = 0 := by
  rw [kashaevTerm, MelvinMorton.ofLink_colour_one, map_one, norm_one, Real.log_one, mul_zero,
    zero_div]

/-- Value. The right-handed trefoil has for `N = 2` the term `2π log 3 / 2 = π log 3`: its
Jones polynomial `q⁻¹ + q⁻³ - q⁻⁴` has the value `-3` at `q = exp (2πi/2) = -1`. -/
theorem kashaevTerm_rightTrefoil_two :
    kashaevTerm Knot.rightTrefoil.toSphere 2 = π * Real.log 3 := by
  have hx : 2 * (π : ℂ) * I / ((2 : ℕ) : ℂ) / 4 = π / 4 * I := by
    push_cast
    ring
  have h1 : -((4 : ℂ) * (π / 4 * I)) = -(π * I) := by ring
  have h2 : -((12 : ℂ) * (π / 4 * I)) = -(π * I) + -(2 * π * I) := by ring
  have h3 : -((16 : ℂ) * (π / 4 * I)) = -(2 * π * I) + -(2 * π * I) := by ring
  have h4 : ‖(-3 : ℂ)‖ = 3 := by norm_num
  rw [kashaevTerm_eq _ _ hx, eval₂_mk0_exp_ofLink_rightTrefoil_two, h1, h2, h3, exp_add, exp_add,
    exp_neg (π * I), exp_neg (2 * π * I), exp_pi_mul_I, exp_two_pi_mul_I]
  norm_num
  ring

/-- Property (Murakami and Murakami). For `N ≥ 1` the term is `2π log |⟨K⟩_N| / N` for
Kashaev's invariant `⟨K⟩_N` of the knot. -/
theorem kashaevTerm_eq_kashaev
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) {N : ℕ}
    (hN : N ≠ 0) : kashaevTerm K N = 2 * π * Real.log ‖Kashaev.ofLink K N‖ / N := by
  rw [kashaevTerm, Kashaev.OfLinkSanity.ofLink_eq_eval₂_coloredJones hN K]

/-- Value. For a knot isotopic to the figure-eight knot the terms tend to
`6 Λ(π/3) = 2.0298…`, with the Lobachevsky function `Λ`. -/
theorem tendsto_kashaevTerm_figureEight
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) :
    Tendsto (kashaevTerm K) atTop (𝓝 (6 * Hyperbolic.lobachevsky (π / 3))) := by
  have h := ((eventually_ne_zero_and_tendsto_ofLink_figureEight_one hK).2).const_mul (2 * π)
  have e : 2 * π * (6 * Hyperbolic.lobachevsky (π / 3) / (2 * π)) =
      6 * Hyperbolic.lobachevsky (π / 3) := by
    field_simp
  rw [e] at h
  exact h.congr fun N => (mul_div_assoc (2 * π) _ _).symm

/-- Value. For a knot isotopic to a torus knot `T(a, b)` with coprime `a, b ≥ 2` the terms tend
to `0`. -/
theorem tendsto_kashaevTerm_torusKnot (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : Int.gcd (a : ℤ) (b : ℤ) = 1)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB (Knot.torusKnot a b h)) : Tendsto (kashaevTerm K) atTop (𝓝 0) := by
  have h' := ((eventually_ne_zero_and_tendsto_ofLink_torusKnot a b ha hb h hK).2).const_mul
    (2 * π)
  rw [mul_zero] at h'
  exact h'.congr fun N => (mul_div_assoc (2 * π) _ _).symm

/-- Property. A knot with the property has the limit of the sequence as the real number given by
the hyperbolic volume of its complement: the limit is unique. -/
theorem KashaevConjectureFor.toReal_volume_eq
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : KashaevConjectureFor K) {L : ℝ} (hL : Tendsto (kashaevTerm K) atTop (𝓝 L)) :
    (Hyperbolic.volume ↥K.complement).toReal = L :=
  tendsto_nhds_unique h hL

/-- Example. The unknot has the property: its complement has no complete hyperbolic structure
of finite volume, so that the volume is `⊤`, which gives the real number `0`, and its terms are
`0`. -/
theorem kashaevConjectureFor_unknot : KashaevConjectureFor Knot.unknot.toSphere := by
  have hT : kashaevTerm Knot.unknot.toSphere = fun _ => 0 := funext kashaevTerm_unknot
  rw [KashaevConjectureFor, Hyperbolic.volume_eq_top_iff.2
    Hyperbolic.CompleteStructure.volume_complement_unknot_eq_top, ENNReal.toReal_top, hT]
  exact tendsto_const_nhds

/-- Example. A knot isotopic to a torus knot `T(a, b)` with coprime `a, b ≥ 2` has the property:
its complement has no complete hyperbolic structure of finite volume, so that the volume gives
the real number `0`, and its terms tend to `0`. -/
theorem kashaevConjectureFor_torusKnot (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : Int.gcd (a : ℤ) (b : ℤ) = 1)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB (Knot.torusKnot a b h)) : KashaevConjectureFor K := by
  rw [KashaevConjectureFor, Hyperbolic.volume_complement_eq_of_isotopic hK,
    Hyperbolic.volume_eq_top_iff.2
      (Knot.volume_eq_top_of_completeStructure_complement_torusKnot a b h),
    ENNReal.toReal_top]
  exact tendsto_kashaevTerm_torusKnot a b ha hb h hK

/-- Example. The trefoil `T(2, 3)` has the property. -/
theorem kashaevConjectureFor_trefoil :
    KashaevConjectureFor (Knot.torusKnot 2 3 (by decide)) :=
  kashaevConjectureFor_torusKnot 2 3 le_rfl (by norm_num) (by decide) (Knot.Link.IsotopicB.refl _)

/-- Example with a value. The right-handed trefoil has the property, its complement being not
hyperbolic and its terms tending to `0`; the terms themselves are not `0`: that of `N = 2` is
`2π log 3 / 2 = π log 3`, the Jones polynomial `q⁻¹ + q⁻³ - q⁻⁴` having the value `-3` at
`q = exp (2πi/2) = -1`. -/
theorem kashaevConjectureFor_rightTrefoil :
    KashaevConjectureFor Knot.rightTrefoil.toSphere ∧
      kashaevTerm Knot.rightTrefoil.toSphere 2 = π * Real.log 3 :=
  ⟨kashaevConjectureFor_torusKnot 3 2 (by norm_num) le_rfl (by decide)
    (Knot.TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot (by decide)),
    kashaevTerm_rightTrefoil_two⟩

/-- Property. A knot isotopic to the figure-eight knot has the property exactly when the
hyperbolic volume of its complement is `6 Λ(π/3)`. -/
theorem kashaevConjectureFor_figureEight_iff
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) :
    KashaevConjectureFor K ↔
      Hyperbolic.volume ↥K.complement = ENNReal.ofReal (6 * Hyperbolic.lobachevsky (π / 3)) := by
  have hpos : 0 ≤ 6 * Hyperbolic.lobachevsky (π / 3) := by
    have := Hyperbolic.six_mul_lobachevsky_pi_div_three_bounds.1
    linarith
  constructor
  · intro h
    have hL := KashaevConjectureFor.toReal_volume_eq h (tendsto_kashaevTerm_figureEight hK)
    have hne : Hyperbolic.volume ↥K.complement ≠ ⊤ := fun htop => by
      rw [htop, ENNReal.toReal_top] at hL
      have := Hyperbolic.six_mul_lobachevsky_pi_div_three_bounds.1
      linarith
    rw [← hL, ENNReal.ofReal_toReal hne]
  · intro h
    rw [KashaevConjectureFor, h, ENNReal.toReal_ofReal hpos]
    exact tendsto_kashaevTerm_figureEight hK

/-- Value. For a knot isotopic to the figure-eight knot the sequence of the conjecture
converges to `6 Λ(π/3)`, and the knot has the property exactly when this number is the
hyperbolic volume of its complement. -/
theorem kashaevConjectureFor_figureEight_iff_and_tendsto
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) :
    (KashaevConjectureFor K ↔
      Hyperbolic.volume ↥K.complement = ENNReal.ofReal (6 * Hyperbolic.lobachevsky (π / 3))) ∧
      Tendsto (kashaevTerm K) atTop (𝓝 (6 * Hyperbolic.lobachevsky (π / 3))) :=
  ⟨kashaevConjectureFor_figureEight_iff hK, tendsto_kashaevTerm_figureEight hK⟩

/-- Property. If a knot isotopic to the figure-eight knot has the property, then its complement
carries a complete hyperbolic structure of finite volume, and the hyperbolic volume of the
complement lies between `2.02986` and `2.02992`. -/
theorem KashaevConjectureFor.exists_completeStructure
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) (h : KashaevConjectureFor K) :
    (∃ S : Hyperbolic.CompleteStructure ↥K.complement, S.volume < ⊤) ∧
      ENNReal.ofReal 2.02986 < Hyperbolic.volume ↥K.complement ∧
      Hyperbolic.volume ↥K.complement < ENNReal.ofReal 2.02992 := by
  obtain ⟨h1, h2⟩ := Hyperbolic.six_mul_lobachevsky_pi_div_three_bounds
  have hV := (kashaevConjectureFor_figureEight_iff hK).1 h
  refine ⟨Hyperbolic.volume_lt_top_iff.1 ?_, ?_, ?_⟩
  · rw [hV]
    exact ENNReal.ofReal_lt_top
  · rw [hV]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 h1
  · rw [hV]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 h2

/-- Non-example. A knot isotopic to the figure-eight knot whose complement has a hyperbolic
volume that gives the real number `0`, as that of a complement that is not hyperbolic does, does
not have the property: the terms tend to `6 Λ(π/3) > 2`. -/
theorem not_kashaevConjectureFor_of_toReal_volume_eq_zero
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere)
    (hV : (Hyperbolic.volume ↥K.complement).toReal = 0) : ¬ KashaevConjectureFor K := by
  intro h
  have h1 := (kashaevConjectureFor_figureEight_iff hK).1 h
  have h2 := Hyperbolic.six_mul_lobachevsky_pi_div_three_bounds.1
  rw [h1, ENNReal.toReal_ofReal (by linarith)] at hV
  linarith

/-- Property. When all complete hyperbolic structures on the complement have the volume of one
structure `S`, as Mostow–Prasad rigidity says when that volume is finite, the knot has the
property exactly when the terms tend to the volume of `S`: the assertion of the conjecture for a
hyperbolic knot. -/
theorem kashaevConjectureFor_iff_of_forall_volume_eq
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (S : Hyperbolic.CompleteStructure ↥K.complement)
    (h : ∀ S' : Hyperbolic.CompleteStructure ↥K.complement, S'.volume = S.volume) :
    KashaevConjectureFor K ↔ Tendsto (kashaevTerm K) atTop (𝓝 S.volume.toReal) := by
  rw [KashaevConjectureFor, Hyperbolic.volume_eq_of_forall_eq S h]

/-- Property. The terms with `N ≥ 2` alone decide the property: a knot has it exactly when the
sequence `2π log |J_N(K; exp (2πi/N))| / N`, `N = 2, 3, …`, tends to the hyperbolic volume of
the complement. -/
theorem kashaevConjectureFor_iff_tendsto_add_two
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    KashaevConjectureFor K ↔
      Tendsto (fun N : ℕ => kashaevTerm K (N + 2)) atTop
        (𝓝 (Hyperbolic.volume ↥K.complement).toReal) :=
  (tendsto_add_atTop_iff_nat 2).symm

/-- Property. The conjecture through Kashaev's invariants: a knot has the property exactly when
`2π log |⟨K⟩_N| / N` tends to the hyperbolic volume of its complement. -/
theorem kashaevConjectureFor_iff_kashaev
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    KashaevConjectureFor K ↔
      Tendsto (fun N : ℕ => 2 * π * Real.log ‖Kashaev.ofLink K N‖ / N) atTop
        (𝓝 (Hyperbolic.volume ↥K.complement).toReal) := by
  refine tendsto_congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  exact kashaevTerm_eq_kashaev K hN

/-- Property. When the volume of the complement gives a positive real number, a knot with the
property has `J_N(K; exp (2πi/N)) ≠ 0` for all large `N`: the value `0` of `log 0` is not used. -/
theorem KashaevConjectureFor.eventually_ne_zero
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : KashaevConjectureFor K) (hV : 0 < (Hyperbolic.volume ↥K.complement).toReal) :
    ∀ᶠ N : ℕ in atTop, eval₂ (Int.castRingHom ℂ)
      (Units.mk0 (exp (2 * π * I / N / 4)) (exp_ne_zero _)) (ofLink K N) ≠ 0 := by
  filter_upwards [Filter.Tendsto.eventually_const_lt hV h] with N hN h0
  rw [kashaevTerm, h0, norm_zero, Real.log_zero, mul_zero, zero_div] at hN
  exact lt_irrefl _ hN

/-- Property. Isotopic knots of the 3-sphere have the property together: their polynomials
agree and their complements are homeomorphic. -/
theorem kashaevConjectureFor_congr
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : K.IsotopicB K') : KashaevConjectureFor K ↔ KashaevConjectureFor K' := by
  have hT : kashaevTerm K = kashaevTerm K' := by
    funext N
    rw [kashaevTerm, kashaevTerm, MelvinMorton.ofLink_eq_of_isotopic h]
  rw [KashaevConjectureFor, KashaevConjectureFor, Hyperbolic.volume_complement_eq_of_isotopic h,
    hT]

end KashaevConjectureSanity

end ColoredJones
