/-
Park's theorem: the Gukov–Manolescu series of a homogeneous braid knot.
-/
import Canon.GukovManolescu.Statements
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Lemmas.ColoredJones.KnotUniqueness
import Canon.Lemmas.ColoredJones.SphereKnot
import Canon.Lemmas.GukovManolescu.BraidKnot
import Canon.Lemmas.GukovManolescu.LaurentSeries
import Canon.Lemmas.HomogeneousBraid.HalfVariable
import Canon.Lemmas.HomogeneousBraid.Jets
import Canon.Lemmas.HomogeneousBraid.Rozansky

/-!
# The series of a homogeneous braid knot

The proof of `GukovManolescu.exists_series_of_isHomogeneous`.  The coefficients are Laurent
polynomials in `q`: the inverted state sum of the word has, power by power of `x ^ (1 / 2)`,
finitely many states.
-/

open scoped Manifold LaurentPolynomial

open LaurentPolynomial HomogeneousBraid

namespace GukovManolescu

/-- A proof of `GukovManolescu.exists_series_of_isHomogeneous`.

Route: the source proves the expansion for positive braids.  A bound on the degrees of the states
makes the quantum trace over Verma modules converge, with polynomials in `q` as coefficients; by the
theorem of Etnyre and Van Horn-Morris and the invariance under positive stabilisations the trace
depends on the knot alone; and by Rozansky's theorem it has the large colour expansion.  For
homogeneous words the labels on the right of a negative column are negative, as in Park's later
paper on inverted state sums.  Here the trace is `HomogeneousBraid.stateSum` with the positions of
`HomogeneousBraid.invertedOfSigns`, and the bound on the states is
`HomogeneousBraid.exists_forall_le_of_stateOrder_le`.  Rozansky's theorem is
`MelvinMorton.exists_isIntegralExpansion_ratSeries`, turned to `q = e ^ h` by
`HomogeneousBraid.exists_largeColour_expansion`; it reaches the inverted sum by
`HomogeneousBraid.exists_hasCommonNumerators`, which compares this sum with the classical one by
MacMahon's theorem, `HomogeneousBraid.sum_stateTerm_mul_det_sub_mem`.  Integrality, finiteness and
the boundary value are `HomogeneousBraid.exists_boundary_series`, with `c = 0` and `Δ = 0`.
Departures: (1) the series is taken from the given word, so the trace need not be invariant; neither
the Yang-Baxter equation on Verma modules nor the transverse Markov theorem nor the theorem of
Etnyre and Van Horn-Morris is used; (2) the annihilation, which the source only conjectures, passes
from the values at large colours to the two expansions by `HomogeneousBraid.sum_shifted_eq_zero`,
and a recurrence polynomial exists by `QHolonomic.exists_isRecurrencePolynomial_of_eval₂_sq`. -/
theorem exists_series_of_isHomogeneous_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (m : ℕ) (w : List (Fin (m - 1) × Bool))
    (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (hw : Braid.IsHomogeneous w)
    (hK₀ : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K₀)
    (hK : K₀.toSphere.IsotopicB K)
    (t : ℚ[T;T⁻¹]ˣ) (ht : (t : ℚ[T;T⁻¹]) = T 1) :
    (∃! Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) ∧
    (∃ J : ℤ → ℚ[T;T⁻¹],
      ColoredJones.IsJonesFunction K (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n))) ∧
    (∀ J : ℤ → ℚ[T;T⁻¹],
      ColoredJones.IsJonesFunction K (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n)) →
      ∃ α : Polynomial (Polynomial ℚ[T;T⁻¹]), QHolonomic.IsRecurrencePolynomial t J α) ∧
    ∀ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ →
      (∃! P : ℕ → ℚ[T;T⁻¹], MelvinMorton.IsRozanskyExpansion K Δ P) ∧
      ∀ P : ℕ → ℚ[T;T⁻¹], MelvinMorton.IsRozanskyExpansion K Δ P →
        ∃ (c : ℕ) (d : ℚ) (f : ℤ → HahnSeries ℚ ℚ),
          (∀ j : ℤ, Odd j → 0 < j → IsTwoPowerIntegral c d (f j) ∧ (f j).support.Finite) ∧
          (∀ k : ℤ, HasExpExpansion (antisymmetrization f k) (fun r => boundaryCoeff Δ P r k)) ∧
          ∀ (J : ℤ → ℚ[T;T⁻¹]) (α : Polynomial (Polynomial ℚ[T;T⁻¹])),
            ColoredJones.IsJonesFunction K
              (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n)) →
            QHolonomic.IsRecurrencePolynomial t J α →
              ∀ k : ℤ, operatorAction α (antisymmetrization f) k = 0 := by
  obtain ⟨hm, hcyc⟩ := ColoredJones.isCycleOn_of_isClosure w K₀ hK₀
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hm
  set sgn : Fin m → Bool := fun i => (hw i).1.choose with hsgn'
  have huse : ∀ i : Fin m, ∃ b, (i, b) ∈ w := fun i => (hw i).1
  have hsgn : ∀ x ∈ w, x.2 = sgn x.1 := by
    rintro ⟨i, b⟩ hx
    have hc : (i, sgn i) ∈ w := (hw i).1.choose_spec
    by_contra hne
    cases b <;> cases hsi : sgn i <;> rw [hsi] at hc hne <;>
      first | exact hne rfl | exact (hw i).2 ⟨hx, hc⟩ | exact (hw i).2 ⟨hc, hx⟩
  obtain ⟨ε, hnum⟩ := exists_hasCommonNumerators w hcyc sgn hsgn huse
  obtain ⟨P, W, f, hP0, hPinv, hW, hWeven, hJW, hfneg, hfeven, hS, hrec⟩ :=
    exists_boundary_series w hcyc sgn hsgn huse ε hnum
  set φ : ℤ[T;T⁻¹] →+* ℚ[T;T⁻¹] :=
    AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) with hφ
  have hword : ColoredJones.IsJonesFunction K (ColoredJones.wordFunction ℚ (m + 1) w) :=
    ColoredJones.isJonesFunction_wordFunction hK.symm hK₀
  have hJeq : ∀ J : ℤ → ℚ[T;T⁻¹],
      ColoredJones.IsJonesFunction K (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n)) →
      ∀ n, eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n) =
        ColoredJones.wordFunction ℚ (m + 1) w n :=
    fun J hJ n => congrFun (hJ.eq_wordFunction hK.symm hK₀) n
  refine ⟨Alexander.existsUnique_isAlexanderPolynomial_and_isConwayNormalized K, ?_, fun J hJ =>
    QHolonomic.exists_isRecurrencePolynomial_of_eval₂_sq t ht w J (funext (hJeq J hJ)), ?_⟩
  · choose x hx using exists_eval₂_sq_eq_wordFunction t ht (m + 1) w
    exact ⟨x, by rw [funext hx]; exact hword⟩
  intro Δ hΔ
  obtain rfl := (Alexander.isNormalizedAlexanderPolynomial_iff_of_isClosure hK hK₀ Δ).1 hΔ
  set Δ := Burau.alexander (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w))
  obtain ⟨-, hΔinv, hΔ0, hroz, huniq⟩ :=
    isRozanskyExpansion_of_isClosure hK₀ hK hP0 hW hWeven hJW
  refine ⟨⟨P, hroz, huniq⟩, fun P' hP' => ?_⟩
  obtain rfl := huniq P' hP'
  refine ⟨0, 0, fun k => halfPowerSeries (doubleExponents (φ (f k))),
    fun j _ _ => ⟨isTwoPowerIntegral_halfPowerSeries (f j), finite_support_halfPowerSeries _⟩,
    hasExpExpansion_antisymmetrization hfneg hfeven hΔinv hΔ0 hPinv hS,
    fun J α hJ hα k => ?_⟩
  obtain ⟨N₀, hN₀⟩ := exists_forall_sum_evalColour_eq_zero t ht w J (hJeq J hJ) hα
    (evalColour_mul_halfColour w hWeven hJW)
  exact operatorAction_antisymmetrization_eq_zero hfneg hfeven α
    (hrec (operatorSupport α) (operatorCoeff α) N₀ hN₀) k

end GukovManolescu
