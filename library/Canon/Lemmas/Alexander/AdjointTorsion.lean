/-
The torsion of a knot exterior at a diagonal representation of rank two in terms of the
Alexander polynomial.
-/
import Canon.Alexander.Normalized
import Canon.Lemmas.Alexander.ExteriorMeridian
import Canon.Lemmas.Alexander.SimplicialTorsion
import Canon.Lemmas.Alexander.UnitCircleValue
import Canon.Lemmas.Gauge.DiagonalHolonomy
import Canon.Lemmas.Triangulation.TwistedDiagonal

/-!
# The torsion of a knot exterior at a diagonal representation of rank two

Let `K` be a knot in the 3-sphere, `X` the exterior of a tube of `K`, and `a = N / k` a rational
number that is not an integer.

* The group of `X` has exactly one homomorphism `σ` to `SU(2)` with diagonal values that sends
  the meridians of `K` to `diag(e ^ (π i a), e ^ (-π i a))`; it sends a class `g` to the power
  `ψ(g)` of this matrix, for the abelianisation `ψ` of the group.
* Let `ρ` be a representation of rank two with `ρ g = diag(u², v²)` when `σ g = diag(u, v)`.
  It is the sum of the two representations of rank one given by the character
  `g ↦ ζ ^ ψ(g)`, `ζ = e ^ (2 π i a)`, and by its complex conjugate.  For an Alexander polynomial
  `Δ` of `K` with `Δ(t⁻¹) = Δ(t)`, `Δ(1) = 1` and `Δ(ζ) ≠ 0`, and every triangulation of `X`,
  the twisted chain complex of `ρ` is acyclic and its torsion `τ` satisfies
  `τ⁻¹ = ± (2 sin(π a) / Δ(ζ)) ^ 2`: the torsion of the character is `u Δ(ζ) / (ζ - 1)` for a
  unit `u` of `ℤ[t, t⁻¹]`, that of the conjugate character is the complex conjugate, and the
  torsion of the sum is their product up to the sign.

This is `Alexander.exists_diagonal_holonomy_inv_twistedTorsion`.
-/

open scoped Manifold LaurentPolynomial
open LaurentPolynomial Metric

namespace Alexander

/-- **The torsion of a knot exterior at a diagonal representation of rank two.**  Let `U` be a
tube of a knot `K` in the 3-sphere, `x₀` a point of its exterior and `N`, `k ≠ 0` integers such
that `k` does not divide `N`.  There is a homomorphism `σ` from the fundamental group of the
exterior to `SU(2)` with diagonal values that sends the meridians of `K` to
`diag(e ^ (π i N / k), e ^ (-π i N / k))`, it is the only one, and for every representation `ρ`
of rank two with `ρ g = diag(u², v²)` when `σ g = diag(u, v)` and every Alexander polynomial `Δ`
of `K` with `Δ(t⁻¹) = Δ(t)`, `Δ(1) = 1` and `Δ(e ^ (2 π i N / k)) ≠ 0`: for every triangulation
of the exterior and all lifts the twisted chain complex of `ρ` is acyclic, and its torsion `τ`,
for every order of the basis, satisfies
`τ⁻¹ = ± (2 sin(π N / k) / Δ(e ^ (2 π i N / k))) ^ 2`. -/
theorem exists_diagonal_holonomy_inv_twistedTorsion
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (N k : ℤ) (hk : k ≠ 0) (ha : ¬ k ∣ N) (U : Knot.Tube K) (x₀ : ↥U.exterior) :
    ∃ σ : FundamentalGroup ↥U.exterior x₀ →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
      (∀ g, (σ g : Matrix (Fin 2) (Fin 2) ℂ).IsDiag) ∧
      (∀ g, K.IsMeridian 0 (FundamentalGroup.map U.exteriorInclusion x₀ g) →
        (σ g : Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.diagonal ![Complex.exp (Real.pi * Complex.I * (N / k)),
            Complex.exp (-(Real.pi * Complex.I * (N / k)))]) ∧
      (∀ σ' : FundamentalGroup ↥U.exterior x₀ →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
        (∀ g, (σ' g : Matrix (Fin 2) (Fin 2) ℂ).IsDiag) →
        (∀ g, K.IsMeridian 0 (FundamentalGroup.map U.exteriorInclusion x₀ g) →
          (σ' g : Matrix (Fin 2) (Fin 2) ℂ) =
            Matrix.diagonal ![Complex.exp (Real.pi * Complex.I * (N / k)),
              Complex.exp (-(Real.pi * Complex.I * (N / k)))]) →
        σ' = σ) ∧
      ∀ ρ : FundamentalGroup ↥U.exterior x₀ →* Matrix.GeneralLinearGroup (Fin 2) ℂ,
        (∀ g, (ρ g : Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.diagonal ![(σ g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ^ 2,
            (σ g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ^ 2]) →
        ∀ Δ : ℤ[T;T⁻¹], IsAlexanderPolynomial ↥K.complement Δ → IsConwayNormalized Δ →
          LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
            (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (N / k)))
              (Complex.exp_ne_zero _)) Δ ≠ 0 →
          (∀ (𝒯 : TriangulationB ↥U.exterior) (γ : ∀ x, Path.Homotopic.Quotient x₀ x),
            (𝒯.twistedChainComplex ρ γ).Acyclic) ∧
          ∀ (𝒯 : TriangulationB ↥U.exterior) (γ : ∀ x, Path.Homotopic.Quotient x₀ x)
            {M : ℕ → ℕ} (e : ∀ n, 𝒯.Simplex n × Fin 2 ≃ Fin (M n)),
            (𝒯.twistedTorsion ρ γ e)⁻¹ = (2 * Complex.sin (Real.pi * (N / k)) /
                LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
                  (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (N / k)))
                    (Complex.exp_ne_zero _)) Δ) ^ 2 ∨
              (𝒯.twistedTorsion ρ γ e)⁻¹ = -(2 * Complex.sin (Real.pi * (N / k)) /
                LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
                  (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (N / k)))
                    (Complex.exp_ne_zero _)) Δ) ^ 2 := by
  classical
  obtain ⟨ψ, hψs, hψk, hψm, hψe⟩ := Knot.Tube.exists_monoidHom_exterior_meridian K U x₀
  have hzre : (Real.pi * Complex.I * (N / k) : ℂ).re = 0 := by
    have h : (Real.pi * Complex.I * (N / k) : ℂ) = ((Real.pi * (N / k) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, Complex.re_ofReal_mul, Complex.I_re, mul_zero]
  obtain ⟨σ, hσ, hσu⟩ := Gauge.exists_unique_diagonal_monoidHom ψ hψk
    (fun g => K.IsMeridian 0 (FundamentalGroup.map U.exteriorInclusion x₀ g)) hψm hψe
    (Real.pi * Complex.I * (N / k)) hzre
  refine ⟨σ, fun g => ?_, fun g hg => ?_, fun σ' h1 h2 => hσu σ' h1 h2,
    fun ρ hρ Δ hΔ hΔn hΔ0 => ?_⟩
  · rw [hσ]
    exact Matrix.isDiag_diagonal _
  · rw [hσ, hψm g hg]
    simp
  · have hι := eval₂_exp_T_one_sub_one_ne_zero N k hk ha
    have hconj : (starRingEnd ℂ) ((Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (N / k)))
        (Complex.exp_ne_zero _) : ℂˣ) : ℂ) = ((Units.mk0 (Complex.exp (2 * Real.pi * Complex.I *
        (N / k))) (Complex.exp_ne_zero _) : ℂˣ) : ℂ)⁻¹ := conj_exp_two_pi_mul N k
    have hsq : Complex.exp (Real.pi * Complex.I * (N / k)) ^ 2 =
        ((Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (N / k)))
          (Complex.exp_ne_zero _) : ℂˣ) : ℂ) := by
      rw [Units.val_mk0, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hkey := fun u : ℤ[T;T⁻¹]ˣ => inv_mul_conj_eval₂_eq_sq_sin_div N k Δ hΔn u
    generalize Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (N / k)))
      (Complex.exp_ne_zero _) = ζ at hι hΔ0 hconj hsq hkey ⊢
    let χ : FundamentalGroup ↥U.exterior x₀ →* ℂˣ := (zpowersHom ℂˣ ζ).comp ψ
    let ρ₀ : FundamentalGroup ↥U.exterior x₀ →* Matrix.GeneralLinearGroup (Fin 1) ℂ :=
      (Matrix.GeneralLinearGroup.scalar (Fin 1)).comp χ
    let ρ₁ : FundamentalGroup ↥U.exterior x₀ →* Matrix.GeneralLinearGroup (Fin 1) ℂ :=
      (Matrix.GeneralLinearGroup.scalar (Fin 1)).comp χ⁻¹
    have hχ : ∀ g, ((χ g : ℂˣ) : ℂ) = (ζ : ℂ) ^ Multiplicative.toAdd (ψ g) := fun g => by
      change ((zpowersHom ℂˣ ζ (ψ g) : ℂˣ) : ℂ) = _
      rw [zpowersHom_apply, Units.val_zpow_eq_zpow_val]
    have hρ₀' : ∀ g, (ρ₀ g : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = (χ g : ℂ) := fun g => by
      change (Matrix.scalar (Fin 1) ((χ g : ℂˣ) : ℂ)) 0 0 = _
      rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq]
    have hρ₁' : ∀ g, (ρ₁ g : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = ((χ g : ℂˣ) : ℂ)⁻¹ := fun g => by
      change (Matrix.scalar (Fin 1) (((χ g)⁻¹ : ℂˣ) : ℂ)) 0 0 = _
      rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq, Units.val_inv_eq_inv_val]
    have hρ₀ : ∀ g, (ρ₀ g : Matrix (Fin 1) (Fin 1) ℂ) 0 0 =
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) ζ (T (Multiplicative.toAdd (ψ g))) := by
      intro g
      rw [LaurentPolynomial.eval₂_T, hρ₀', hχ, Units.val_zpow_eq_zpow_val]
    have hρ₁ : ∀ g i j, (ρ₁ g : Matrix (Fin 1) (Fin 1) ℂ) i j =
        (starRingEnd ℂ) ((ρ₀ g : Matrix (Fin 1) (Fin 1) ℂ) i j) := by
      intro g i j
      obtain rfl : i = 0 := Subsingleton.elim i 0
      obtain rfl : j = 0 := Subsingleton.elim j 0
      rw [hρ₁', hρ₀', hχ, map_zpow₀, hconj, inv_zpow]
    have hρd : ∀ g, (ρ g : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal ![(ρ₀ g : Matrix (Fin 1) (Fin 1) ℂ) 0 0,
          (ρ₁ g : Matrix (Fin 1) (Fin 1) ℂ) 0 0] := by
      intro g
      have hinv : Complex.exp (-(Real.pi * Complex.I * (N / k))) ^ 2 = (ζ : ℂ)⁻¹ := by
        rw [Complex.exp_neg, inv_pow, hsq]
      have hpow : ∀ (a : ℂ) (n : ℤ), (a ^ n) ^ 2 = (a ^ 2) ^ n := fun a n => by
        rw [← zpow_natCast, ← zpow_natCast, zpow_comm]
      have e0 : (σ g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ^ 2 = (χ g : ℂ) := by
        rw [hσ, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, hpow, hsq, hχ]
      have e1 : (σ g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ^ 2 = ((χ g : ℂˣ) : ℂ)⁻¹ := by
        rw [hσ, Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_zero, hpow, hinv,
          hχ, inv_zpow]
      rw [hρ, e0, e1, hρ₀', hρ₁']
    have hK := fun (𝒯 : TriangulationB ↥U.exterior) (γ : ∀ x, Path.Homotopic.Quotient x₀ x) =>
      twistedTorsion_exterior_eq K U 𝒯 γ ψ hψs _ hι ρ₀ hρ₀ Δ hΔ hΔ0
    have hA := fun (𝒯 : TriangulationB ↥U.exterior) (γ : ∀ x, Path.Homotopic.Quotient x₀ x) =>
      𝒯.twistedTorsion_map (starRingEnd ℂ) ρ₀ ρ₁ hρ₁ γ (hK 𝒯 γ).1
    have hD := fun (𝒯 : TriangulationB ↥U.exterior) (γ : ∀ x, Path.Homotopic.Quotient x₀ x) =>
      𝒯.twistedTorsion_of_diagonal ρ ρ₀ ρ₁ hρd γ
    refine ⟨fun 𝒯 γ => ((hD 𝒯 γ).1).mpr ⟨(hK 𝒯 γ).1, (hA 𝒯 γ).1⟩, fun 𝒯 γ M e => ?_⟩
    obtain ⟨u, hu⟩ := (hK 𝒯 γ).2 (fun n => Fintype.equivFin (𝒯.Simplex n × Fin 1))
    have h1 := (hA 𝒯 γ).2 (fun n => Fintype.equivFin (𝒯.Simplex n × Fin 1))
    rcases (hD 𝒯 γ).2 e (fun n => Fintype.equivFin (𝒯.Simplex n × Fin 1))
      (fun n => Fintype.equivFin (𝒯.Simplex n × Fin 1)) with h | h
    · left
      rw [h, h1, hu]
      exact hkey u
    · right
      rw [h, h1, hu, inv_neg]
      exact congrArg Neg.neg (hkey u)

end Alexander
