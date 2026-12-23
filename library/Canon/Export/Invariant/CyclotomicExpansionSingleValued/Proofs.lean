import Canon.Export.Invariant.CyclotomicExpansionSingleValued.Statements
import Canon.WRT.Unified.Proofs.CyclotomicExpansion

/-!
# Two cyclotomic expansions of one Ohtsuki series: proof

The cyclotomic expansion in `q - 1` is substituted at `q - 1 = exp h - 1`.

## Main results

* `Export.exists_two_cyclotomicExpansions_of_singleValued_proved`
-/

open scoped Manifold ContDiff LaurentPolynomial

universe u

namespace Export

/-- Two distinct sequences give cyclotomic expansions at `q = exp h` of one Ohtsuki series.

Route: Habiro's expansion, proved in this library as
`WRT.exists_cyclotomic_expansion_of_isOhtsukiSeries_proved`, substituted at `exp h - 1`; there
the surgery presentation and the single value of the invariants are proved. -/
theorem exists_two_cyclotomicExpansions_of_singleValued_proved (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    ∃ s : PowerSeries ℚ,
      (∃ x : PowerSeries ℤ, WRT.IsOhtsukiSeries M o x ∧
        s = PowerSeries.subst (PowerSeries.exp ℚ - 1)
          (PowerSeries.map (Int.castRingHom ℚ) x)) ∧
      ∃ (q : (PowerSeries ℚ)ˣ) (c c' : ℕ → ℤ[T;T⁻¹]),
        (q : PowerSeries ℚ) = PowerSeries.exp ℚ ∧ c ≠ c' ∧
          IsCyclotomicExpansion q s c ∧ IsCyclotomicExpansion q s c' := by
  obtain ⟨⟨x, hx⟩, hall⟩ := WRT.exists_cyclotomic_expansion_of_isOhtsukiSeries_proved M o hM
  obtain ⟨q, l, l', hq, hne, h⟩ := hall x hx
  have hsub : PowerSeries.HasSubst (PowerSeries.exp ℚ - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  let φ : PowerSeries ℚ →+* PowerSeries ℚ := (PowerSeries.substAlgHom hsub).toRingHom
  have hφ : ∀ p, φ p = PowerSeries.subst (PowerSeries.exp ℚ - 1) p := fun p =>
    congrFun (PowerSeries.coe_substAlgHom hsub) p
  have hφX : φ PowerSeries.X = PowerSeries.exp ℚ - 1 := by
    rw [hφ, PowerSeries.subst_X hsub]
  let e : (PowerSeries ℚ)ˣ := Units.map φ.toMonoidHom q
  have he : (e : PowerSeries ℚ) = PowerSeries.exp ℚ := by
    simp [e, hq, hφX]
  have hev : ∀ p : ℤ[T;T⁻¹], φ (LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) q p) =
      LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) e p := fun p => by
    induction p using LaurentPolynomial.induction_on' with
    | add p p' hp hp' => rw [map_add, map_add, map_add, hp, hp']
    | C_mul_T n a =>
      rw [LaurentPolynomial.eval₂_C_mul_T, LaurentPolynomial.eval₂_C_mul_T, map_mul, ← map_zpow]
      exact congrArg₂ (· * ·) (by simp) (Units.coe_map _ _).symm
  have hexp : ∀ d, d = l ∨ d = l' →
      IsCyclotomicExpansion e (PowerSeries.subst (PowerSeries.exp ℚ - 1)
        (PowerSeries.map (Int.castRingHom ℚ) x)) d := fun d hd => by
    refine ⟨by simp [he], fun N => ?_⟩
    have hdvd := map_dvd φ ((h d hd).1 N)
    simp only [map_pow, hφX, map_sub, map_sum, map_mul, map_prod, map_one, hev] at hdvd
    rw [hφ] at hdvd
    exact dvd_trans (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 (by simp)) N) hdvd
  exact ⟨_, ⟨x, hx, rfl⟩, e, l, l', he, hne, hexp l (Or.inl rfl), hexp l' (Or.inr rfl)⟩

end Export
