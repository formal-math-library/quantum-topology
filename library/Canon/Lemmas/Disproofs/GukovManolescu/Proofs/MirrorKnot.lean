/-
The large colour expansion of the other mirror image of the knot `5₂`.
-/
import Canon.GukovManolescu.Proofs.ConjectureProofs.BorelSum
import Canon.GukovManolescu.Proofs.Recovers.BoundarySeries
import Canon.Lemmas.ColoredJones.ClosureParity

/-!
# The other mirror image of `5₂`

`ConjectureProofs.GukovManolescu.boundaryCoeff_twistKnot` gives the coefficients at `x ^ (1 / 2)`
of the balanced expansion for one of the two mirror images of the knot `5₂`.  For the other one
the coefficient of `h ^ k` is multiplied by `(-1) ^ k`.

* `Disproofs.GukovManolescu.exists_mirror_boundaryCoeff`: the knot, its expansion and these
  coefficients.
-/

open scoped Manifold LaurentPolynomial

open ConjectureProofs.GukovManolescu HomogeneousBraid

namespace Disproofs.GukovManolescu

/-- The balanced expansion is linear in the numerators. -/
theorem boundaryCoeff_C_mul (Δ : ℤ[T;T⁻¹]) (P : ℕ → ℚ[T;T⁻¹]) (a : ℕ → ℚ) (r : ℕ) (k : ℤ) :
    _root_.GukovManolescu.boundaryCoeff Δ (fun j => LaurentPolynomial.C (a j) * P j) r k =
      a r * _root_.GukovManolescu.boundaryCoeff Δ P r k := by
  have hC : ∀ c : ℚ, LaurentPolynomial.expansionAtOrigin (LaurentPolynomial.C c) =
      HahnSeries.C c := fun c => by
    rw [LaurentPolynomial.expansionAtOrigin, LaurentPolynomial.eval₂_C]
  have hmul : ∀ (c : ℚ) (p q : ℚ[T;T⁻¹]) (i : ℤ),
      (LaurentPolynomial.expansionAtOrigin (LaurentPolynomial.C c * p) /
        LaurentPolynomial.expansionAtOrigin q).coeff i =
      c * (LaurentPolynomial.expansionAtOrigin p /
        LaurentPolynomial.expansionAtOrigin q).coeff i := fun c p q i => by
    rw [map_mul, hC, mul_div_assoc, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  simp only [_root_.GukovManolescu.boundaryCoeff, LaurentPolynomial.balancedExpansion]
  rw [map_mul (LaurentPolynomial.eval₂ _ _), LaurentPolynomial.eval₂_C, mul_left_comm, hmul,
    map_mul LaurentPolynomial.invert (LaurentPolynomial.C _), LaurentPolynomial.invert_C, hmul]
  ring

/-- **The coefficients of the other mirror image.** -/
theorem exists_mirror_boundaryCoeff :
    ∃ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (Δ : ℤ[T;T⁻¹]) (P : ℕ → ℚ[T;T⁻¹]),
      MelvinMorton.IsRozanskyExpansion K Δ P ∧
      (∀ P', MelvinMorton.IsRozanskyExpansion K Δ P' → P' = P) ∧
      ∀ k, _root_.GukovManolescu.boundaryCoeff Δ P k 1 =
        -((-1) ^ k * abelValue (thetaPoly k)) / 2 := by
  obtain ⟨K₀, hK₀⟩ := exists_isClosure_twistKnotWord
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosure (Braid.BraidGroup.mk (2 + 1) (FreeGroup.mk twistWord)) K₁ :=
    Braid.exists_isClosure_of_sameCycle (by norm_num) (by decide)
  obtain ⟨P₀, W₀, h₀0, -, hW₀, hev₀, hJ₀⟩ :=
    Recovers.exists_numerators_colourSeries (m := 2) twistKnotWord
      (ColoredJones.isCycleOn_of_isClosure _ K₀ hK₀).2
  obtain ⟨P₁, W₁, h₁0, -, hW₁, hev₁, hJ₁⟩ :=
    Recovers.exists_numerators_colourSeries (m := 2) twistWord
      (ColoredJones.isCycleOn_of_isClosure _ K₁ hK₁).2
  have H₀ := _root_.GukovManolescu.isRozanskyExpansion_of_isClosure hK₀ (Knot.Link.IsotopicB.refl _)
    h₀0 hW₀ hev₀ hJ₀
  have H₁ := _root_.GukovManolescu.isRozanskyExpansion_of_isClosure hK₁ (Knot.Link.IsotopicB.refl _)
    h₁0 hW₁ hev₁ hJ₁
  set Δ₀ := Burau.alexander (Braid.BraidGroup.mk (2 + 1) (FreeGroup.mk twistKnotWord)) with hΔ₀
  set Δ₁ := Burau.alexander (Braid.BraidGroup.mk (2 + 1) (FreeGroup.mk twistWord)) with hΔ₁
  have hWW : W₁ -
      PowerSeries.mk (fun j => PowerSeries.C ((-1) ^ j) * PowerSeries.coeff j W₀) = 0 := by
    refine eq_zero_of_forall_evalColour _ (N₀ := 1) fun n hn => ?_
    have h := hJ₀ n hn
    rw [twistKnotWord, show ((twistWord : List (Fin (3 - 1) × Bool)).map fun x => (x.1, !x.2)) =
      ((twistWord : List (Fin (2 + 1 - 1) × Bool)).map fun x => (x.1, !x.2)) from rfl,
      ColoredJones.normalized_mirror, LaurentPolynomial.rescale_expSubst,
      LaurentPolynomial.expExpansion_invert_eq] at h
    have h' := hJ₁ n hn
    rw [LaurentPolynomial.rescale_expSubst] at h'
    rw [map_sub, sub_eq_zero, ← h', show (-1 / 4 : ℚ) = -1 * -(-1 / 4) by norm_num,
      ← LaurentPolynomial.rescale_expExpansion, h]
    ext k
    rw [PowerSeries.coeff_rescale, coeff_evalColour, coeff_evalColour, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨i, rfl⟩ : ∃ i, k = j + i := ⟨k - j, by have := Finset.mem_range.1 hj; omega⟩
    have he := congrArg (PowerSeries.coeff i) (hev₀ j)
    rw [PowerSeries.coeff_rescale] at he
    rw [Nat.add_sub_cancel_left, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, pow_add]
    linear_combination (-1 : ℚ) ^ j * (n : ℚ) ^ i * he
  rw [sub_eq_zero] at hWW
  have hcoeff : ∀ j, PowerSeries.coeff j W₁ =
      PowerSeries.C ((-1) ^ j) * PowerSeries.coeff j W₀ := fun j => by
    rw [hWW, PowerSeries.coeff_mk]
  have hΔ : Δ₁ = Δ₀ := by
    have h0 := hW₀ 0
    have h1 := hW₁ 0
    rw [hcoeff, pow_zero, map_one, one_mul, h₁0, map_one, mul_zero, zero_add, pow_one] at h1
    rw [h₀0, map_one, mul_zero, zero_add, pow_one, mul_comm] at h0
    have h2 := expandColour_injective (left_inv_eq_right_inv h0 h1)
    ext i
    have h3 := congrArg (fun p : ℚ[T;T⁻¹] => p.coeff i) h2
    simpa using h3.symm
  have hP : P₁ = fun j => LaurentPolynomial.C ((-1) ^ j) * P₀ j := by
    funext j
    refine expandColour_injective ?_
    rw [← hW₁ j, hcoeff, hΔ, mul_assoc, hW₀ j, map_mul, expandColour_C]
  refine ⟨_, _, P₁, H₁.2.2.2.1, H₁.2.2.2.2, fun k => ?_⟩
  rw [hP, hΔ, boundaryCoeff_C_mul, boundaryCoeff_twistKnot hK₀ H₀.2.2.2.1]
  ring

end Disproofs.GukovManolescu

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
