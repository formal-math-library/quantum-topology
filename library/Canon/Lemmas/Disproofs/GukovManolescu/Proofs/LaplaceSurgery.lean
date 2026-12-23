import Canon.ColoredJones.KnotFunction
import Canon.EulerStructure.Charge
import Canon.GukovManolescu.PlumbedKnot
import Canon.Lemmas.GukovManolescu.Antisymmetrization
import Canon.Lemmas.Disproofs.GukovManolescu.LaplaceSurgery.NoSeries
import Canon.Lemmas.Disproofs.GukovManolescu.LaplaceSurgery.SeriesGrowth
import Canon.MelvinMorton.RozanskyExpansion
import Canon.QHolonomic.RecurrencePolynomial

/-!
# The surgery formula, as we formalise it, fails in Lean for one knot

For the knot left out in the surgery on two stars (on paper the sum of two positive trefoils) there
is no series `F` with the surgery formula of Gukov and Manolescu, unless no transform `L_{-1/r}` of
`(x^{1/(2r)} - x^{-1/(2r)}) F`, `r ≥ 1`, is defined.

## Main results

* `Disproofs.GukovManolescu.exists_knot_surgery_formula_false`: the knot.
* `Disproofs.GukovManolescu.not_exists_series_laplaceTransform_surgery`: the surgery formula for
  series that the recurrence polynomial kills, as we formalise it, fails in Lean.

Lemma-level file: no notion of the library is defined here.
-/

open scoped Manifold ContDiff LaurentPolynomial
open Filter LaurentPolynomial Topology _root_.GukovManolescu

noncomputable section

namespace Disproofs.GukovManolescu

/-- A series with bounded denominators has finitely many exponents below a bound. -/
theorem finite_of_isTwoPowerIntegral {c : ℕ} {δ : ℚ} {f : HahnSeries ℚ ℚ}
    (hf : IsTwoPowerIntegral c δ f) (N : ℚ) : {e | f.coeff e ≠ 0 ∧ e < N}.Finite := by
  obtain ⟨g, hg, hsupp⟩ := hf
  refine ((Set.finite_Icc g.order ⌈N - δ⌉).image fun a : ℤ => δ + a).subset ?_
  rintro e ⟨he, heN⟩
  obtain ⟨a, rfl⟩ := hsupp e he
  refine ⟨a, ⟨HahnSeries.order_le_of_coeff_ne_zero fun h => he ?_, ?_⟩, rfl⟩
  · rw [hg, h, Int.cast_zero, zero_div]
  · have h1 : (a : ℚ) ≤ ⌈N - δ⌉ := (show (a : ℚ) ≤ N - δ by linarith).trans (Int.le_ceil _)
    exact_mod_cast h1

/-- The antisymmetrization is odd. -/
theorem antisymmetrization_neg (f : ℤ → HahnSeries ℚ ℚ) (k : ℤ) :
    antisymmetrization f (-k) = -antisymmetrization f k := by
  rw [antisymmetrization_eq_ite, antisymmetrization_eq_ite]
  by_cases hk : Odd k
  · have h0 : k ≠ 0 := by
      rintro rfl
      simp at hk
    rcases lt_or_gt_of_ne h0 with h | h
    · simp [hk, h, not_lt.2 h.le]
    · simp [hk, h, not_lt.2 h.le]
  · simp [hk]

/-- The label with all entries `1` stands for a spinᶜ structure of the tree of two stars. -/
theorem isSpinCLabel_one (r : ℕ) : (twinGraph r).IsSpinCLabel 1 := fun v => by
  rw [degree_twinGraph]
  revert v
  decide

/-- The coefficients of the antisymmetrization have finitely many exponents below a bound. -/
theorem finite_antisymmetrization {f : ℤ → HahnSeries ℚ ℚ}
    (hint : ∀ m : ℤ, Odd m → 0 < m → ∃ (c : ℕ) (δ : ℚ), IsTwoPowerIntegral c δ (f m)) (k : ℤ)
    (N : ℚ) : {e | (antisymmetrization f k).coeff e ≠ 0 ∧ e < N}.Finite := by
  by_cases hk : Odd k
  · have h0 : k ≠ 0 := by
      rintro rfl
      simp at hk
    rcases lt_or_gt_of_ne h0 with h | h
    · obtain ⟨c, δ, hc⟩ := hint (-k) hk.neg (by omega)
      refine (finite_of_isTwoPowerIntegral hc N).subset fun e he => ⟨fun h1 => he.1 ?_, he.2⟩
      rw [antisymmetrization_eq_ite, if_pos hk, if_neg (not_lt.2 h.le)]
      simp [h1]
    · obtain ⟨c, δ, hc⟩ := hint k hk h
      refine (finite_of_isTwoPowerIntegral hc N).subset fun e he => ⟨fun h1 => he.1 ?_, he.2⟩
      rw [antisymmetrization_eq_ite, if_pos hk, if_pos h]
      simp [h1]
  · refine Set.finite_empty.subset fun e he => he.1 ?_
    rw [antisymmetrization_eq_ite, if_neg hk]
    rfl

/-- **A knot without a series.**  Let the coefficients of `F` have integral multiples by powers of
two and limits as `q → 1`, and let some transform `L_{-1/r}` be defined.  Then the surgery formula
as we read it fails in Lean for `F` at one of the slopes `-1/r` at which the transform is defined. -/
theorem exists_knot_surgery_formula_false :
    ∃ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      ∀ f : ℤ → HahnSeries ℚ ℚ,
        (∀ m : ℤ, Odd m → 0 < m → ∃ (c : ℕ) (δ : ℚ), IsTwoPowerIntegral c δ (f m)) →
        (∀ k : ℤ, (∀ᶠ h in 𝓝[<] (0 : ℝ), Summable fun e : ℚ =>
          ((antisymmetrization f k).coeff e : ℝ) * Real.exp ((e : ℝ) * h)) ∧
            ∃ a, Tendsto (fun h : ℝ => evalExp (antisymmetrization f k) h) (𝓝[<] 0) (𝓝 a)) →
        (∃ (r : ℕ) (i : ℤ), 0 < r ∧ IsLaplaceDefined (-1) r (i + ((r : ℚ) - 1) / 2)
          (surgerySeries r (antisymmetrization f))) →
        ∃ (r : ℕ) (M : Type) (_ : TopologicalSpace M)
          (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
          (o : Manifold.Orientation (𝓡 3) M)
          (ψ φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
          (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 8)
          (V : Knot.Tube L),
          0 < r ∧ IsKnotSurgery K (-1) r o ψ ∧ (twinGraph r).IsWeaklyNegativeDefinite ∧
            (twinGraph r).IsPlumbingPresentation V o φ ∧
            (∀ i : ℤ, IsLaplaceDefined (-1) r (i + ((r : ℚ) - 1) / 2)
              (surgerySeries r (antisymmetrization f))) ∧
            ∀ (i : ℤ) (ε : ℤˣ) (e₀ : ℚ), ∃ e, (twinGraph r).zhatCoeff 1 e ≠ ((ε : ℤ) : ℚ) *
              laplaceCoeff (-1) r (i + ((r : ℚ) - 1) / 2) (surgerySeries r (antisymmetrization f))
                (e - e₀) := by
  obtain ⟨K, hK⟩ := exists_isKnotSurgery_isPlumbingPresentation
  refine ⟨K, fun f hint hlim ⟨r₀, i₀, hr₀, hdef₀⟩ => ?_⟩
  have heven : ∀ k, Even k → antisymmetrization f k = 0 := fun k hk => by
    rw [antisymmetrization_eq_ite, if_neg (Int.not_odd_iff_even.2 hk)]
  obtain ⟨C, hC, hgrow⟩ :=
    exists_growth_of_isLaplaceDefined (antisymmetrization_neg f) heven hr₀ hdef₀
  by_contra hcon
  refine false_of_surgery_formula hC hgrow (antisymmetrization_neg f) heven (fun k N =>
    finite_antisymmetrization hint k N) hlim fun r hr hdef => ?_
  by_contra hno
  obtain ⟨M, i₁, i₂, i₃, o, ψ, φ, L, V, hψ, hφ⟩ := hK r hr
  refine hcon ⟨r, M, i₁, i₂, i₃, o, ψ, φ, L, V, hr, hψ, isWeaklyNegativeDefinite_twinGraph hr, hφ,
    hdef, fun i ε e₀ => ?_⟩
  by_contra he
  exact hno ⟨i, ε, e₀, fun e => not_not.1 fun hne => he ⟨e, hne⟩⟩

/-- **Our formalisation of the surgery formula fails in Lean for series that the recurrence polynomial kills.**  This is the
negation of the statement with the clause that every recurrence polynomial kills the series. -/
theorem not_exists_series_laplaceTransform_surgery :
    ¬ ∀ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (t : ℚ[T;T⁻¹]ˣ), (t : ℚ[T;T⁻¹]) = T 1 →
      (∃! Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) ∧
      (∃ J : ℤ → ℚ[T;T⁻¹],
        ColoredJones.IsJonesFunction K (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n))) ∧
      (∀ J : ℤ → ℚ[T;T⁻¹],
        ColoredJones.IsJonesFunction K (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n)) →
        ∃ α : Polynomial (Polynomial ℚ[T;T⁻¹]), QHolonomic.IsRecurrencePolynomial t J α) ∧
      ∀ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ →
        (∃! P : ℕ → ℚ[T;T⁻¹], MelvinMorton.IsRozanskyExpansion K Δ P) ∧
        ∀ P : ℕ → ℚ[T;T⁻¹], MelvinMorton.IsRozanskyExpansion K Δ P →
          ∃ f : ℤ → HahnSeries ℚ ℚ,
            (∀ m : ℤ, Odd m → 0 < m → ∃ δ : ℚ, IsTwoPowerIntegral 0 δ (f m)) ∧
            (∀ k : ℤ, HasExpExpansion (antisymmetrization f k) (fun j => boundaryCoeff Δ P j k)) ∧
            (∀ (J : ℤ → ℚ[T;T⁻¹]) (α : Polynomial (Polynomial ℚ[T;T⁻¹])),
              ColoredJones.IsJonesFunction K
                (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n)) →
              QHolonomic.IsRecurrencePolynomial t J α →
                ∀ k : ℤ, operatorAction α (antisymmetrization f) k = 0) ∧
            ∀ (p : ℤ) (r : ℕ), p ≠ 0 → 0 < r → IsCoprime p (r : ℤ) →
            ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
              [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
              (ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
              IsKnotSurgery K p r o ψ →
            ∀ (s : ℕ) (Γ : Plumbing.Graph s)
              (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) s)
              (V : Knot.Tube L) (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
              Γ.IsWeaklyNegativeDefinite → Γ.IsPlumbingPresentation V o φ →
              (∀ i : ℤ, IsLaplaceDefined p r (i + ((r : ℚ) - 1) / 2)
                (surgerySeries r (antisymmetrization f))) →
              ∃ (β : (Fin s → ℤ) → ℚ) (ε : ℤˣ) (e₀ : ℚ),
                (∀ a, Γ.IsSpinCLabel a → ∃ i : ℤ, β a = i + ((r : ℚ) - 1) / 2) ∧
                (∀ a a', Γ.IsSpinCLabel a → Γ.IsSpinCLabel a' →
                  ((∃ i : ℤ, β a - β a' = p * i) ↔ Γ.SameSpinCLabel a a')) ∧
                (∀ i : ℤ, ∃ a, Γ.IsSpinCLabel a ∧
                  ∃ j : ℤ, β a = i + ((r : ℚ) - 1) / 2 + p * j) ∧
                (∀ a, Γ.IsSpinCLabel a → ∃ j : ℤ, β (-a) = -β a + p * j) ∧
                (∀ a, Γ.IsSpinCLabel a → ∀ e : ℚ, Γ.zhatCoeff a e = ((ε : ℤ) : ℚ) *
                  laplaceCoeff p r (β a) (surgerySeries r (antisymmetrization f)) (e - e₀)) ∧
                (r = 1 → ∀ (a : Fin s → ℤ) (b : ℤ) (σ : SmoothEulerStructure (𝓡 3) M),
                  Γ.IsSpinCLabel a → β a = b →
                  (Manifold3.IsChargeStructure o V φ (fun i => a i + 1) σ ↔
                    ∃ U : Knot.Tube K,
                      Manifold3.IsChargeStructure o U ψ (fun _ => 2 * b + 1) σ)) := by
  intro h
  obtain ⟨K, hK⟩ := exists_knot_surgery_formula_false
  set t : ℚ[T;T⁻¹]ˣ := (isUnit_T 1).unit
  obtain ⟨⟨Δ, hΔ, -⟩, ⟨J, hJ⟩, hJα, hmain⟩ := h K t rfl
  obtain ⟨α, hα⟩ := hJα J hJ
  obtain ⟨⟨P, hP, -⟩, hf⟩ := hmain Δ hΔ
  obtain ⟨f, hint, hexp, hact, hsurg⟩ := hf P hP
  have hint' : ∀ m : ℤ, Odd m → 0 < m → ∃ (c : ℕ) (δ : ℚ), IsTwoPowerIntegral c δ (f m) :=
    fun m hm h0 => ⟨0, hint m hm h0⟩
  obtain ⟨C, hC, hgrow⟩ :=
    exists_growth hα.2.1.ne_zero (antisymmetrization_neg f) (hact J α hJ hα)
  obtain ⟨r₀, hr₀⟩ := exists_nat_ge (4 * (C + 1))
  have hr₀' : 0 < r₀ := by
    have : (0 : ℚ) < r₀ := by linarith
    exact_mod_cast this
  obtain ⟨r, M, i₁, i₂, i₃, o, ψ, φ, L, V, hr, hψ, hneg, hφ, hdef, hno⟩ := hK f hint'
    (fun k => ⟨(hexp k).1, _, (hexp k).tendsto⟩) ⟨r₀, 0, hr₀', isLaplaceDefined_of_growth hC hgrow
      (finite_antisymmetrization hint') hr₀ _⟩
  obtain ⟨β, ε, e₀, hβ, -, -, -, hz, -⟩ := hsurg (-1) r (by norm_num) hr
    isCoprime_one_left.neg_left M o ψ hψ 8 (twinGraph r) L V φ hneg hφ hdef
  obtain ⟨i, hi⟩ := hβ 1 (isSpinCLabel_one r)
  obtain ⟨e, he⟩ := hno i ε e₀
  exact he (by rw [hz 1 (isSpinCLabel_one r) e, hi])

end Disproofs.GukovManolescu

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
