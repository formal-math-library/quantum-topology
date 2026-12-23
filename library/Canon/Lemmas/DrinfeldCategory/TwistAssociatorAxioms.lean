import Canon.Lemmas.DrinfeldCategory.HexagonUnique
import Canon.Lemmas.DrinfeldCategory.QuasitriangularTwist
import Canon.Lemmas.DrinfeldCategory.TwistPackage
import Canon.Lemmas.Hadic.CoproductTwist
import Canon.Lemmas.Lie.AssociatorAxioms
import Canon.Lemmas.Lie.LegPair

/-!
# The associator of a twist that carries a universal R-matrix to `exp(ℏ t / 2)`

Let `F` be an invertible series of the tensor square of `U(g)` and `𝓡` a series such that
`(F, 𝓡)` is a quasitriangular twist of the cocommutative coproduct of `U(g)[[ℏ]]`: the coproduct
`x ↦ F Δ(x) F⁻¹` is coassociative and `𝓡` is a universal R-matrix for it.  If `𝓡` is carried back
along `F` to `exp(ℏ t / 2)` for a symmetric invariant tensor `t`, that is if
`𝓡 = F₂₁ · exp(ℏ t / 2) · F⁻¹`, then the series `twistAssociator F`, which the twist by `F⁻¹`
sends to `1`, is an associator of `(g, t)`: no correction of `F` is needed.

## Main results

* `UniversalEnvelopingAlgebra.IsQuasitriangularTwist.isAlgAssociator`: the statement for a
  quasitriangular twist.
* `UniversalEnvelopingAlgebra.isAlgAssociator_twistAssociator_of_isUniversalRMatrix`: the
  statement for a coassociative coproduct `Δ'` on `U(g)[[ℏ]]` with a universal R-matrix `R`, an
  invertible series `F` with `Δ'(x) = F Δ(x) F⁻¹` and `R = F₂₁ · exp(ℏ t / 2) · F⁻¹`.
-/

open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

universe u v

open LieAlgebra

variable {k : Type u} [CommRing k] [Algebra ℚ k] {g : Type v} [LieRing g] [LieAlgebra k g]

/-- **The associator of a quasitriangular twist with braiding `exp(ℏ t / 2)`.**  Let `(F, 𝓡)`
be a quasitriangular twist of the cocommutative coproduct of `U(g)[[ℏ]]` and `t` a symmetric
invariant tensor such that `F₂₁⁻¹ · 𝓡 · F = exp(ℏ t / 2)`.  Then the series
`twistAssociator F` is an associator of `(g, t)`: it is invariant with constant term `1`, the
counits send it to `1`, it satisfies the pentagon relation and the hexagon relation with
`exp(ℏ t / 2)`, and its image under the reversal of the three factors is its inverse, as it
also satisfies the hexagon relation with the inverse of `exp(ℏ t / 2)`. -/
theorem IsQuasitriangularTwist.isAlgAssociator {t : g ⊗[k] g} (ht : IsSymmInvariantTensor k t)
    {F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ}
    {𝓡 : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    (h : IsQuasitriangularTwist k g F 𝓡) (hR : twistBraiding k g F 𝓡 = expHalf k g t) :
    IsAlgAssociator k g t (twistAssociator k g F) := by
  -- `𝓡` is invertible
  obtain ⟨Ru, rfl⟩ : ∃ Ru : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ,
      (Ru : PowerSeries _) = 𝓡 := by
    have hu : IsUnit 𝓡 := PowerSeries.isUnit_iff_constantCoeff.mpr (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, h.coeff_zero_rMatrix]
      exact isUnit_one)
    exact ⟨hu.unit, rfl⟩
  have hRR' := map_swap_twistBraiding_mul k g F Ru
  have hR'R := twistBraiding_mul_map_swap k g F Ru
  have hswinv : ∀ d, PowerSeries.coeff d (PowerSeries.map
      (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
        (twistBraiding k g F (Ru : PowerSeries _))) ∈ invariants k g 2 := fun d => by
    rw [← pull_fin]
    exact coeff_map_pull_mem_invariantsOn k g _ h.invariant_rMatrix d
  have hR'inv : ∀ d, PowerSeries.coeff d (twistBraiding k g F (PowerSeries.map
      (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
        ((Ru⁻¹ : (PowerSeries _)ˣ) : PowerSeries _))) ∈ invariants k g 2 :=
    coeff_inv_mem_invariantsOn k g (F := ⟨_, _, hRR', hR'R⟩) hswinv
  -- the flip of `exp(ℏ t / 2)` is itself, so the second braiding is its inverse
  have hsw : PowerSeries.map
      (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
        (twistBraiding k g F (Ru : PowerSeries _)) = expHalf k g t := by
    rw [hR, ← pull_fin]
    exact map_pull_swap_expHalf k g ht.1
  rw [hsw] at hRR' hR'R
  have h0 := coeff_zero_twistAssociator F h.coeff_zero
  have hex := hexagon_twistAssociator F h.invariant_rMatrix h.comul_snd
  have hex' := hexagon_twistAssociator F hR'inv (comul_snd_map_swap_inv k g F Ru h.comul_fst)
  rw [hR] at hex
  obtain ⟨h1, h2⟩ := mul_map_swap_eq_one_of_hexagon (coeff_zero_expHalf k g t) hRR' hR'R h0 hex hex'
  exact ⟨h.invariant, h0, map_counitAt_twistAssociator F h.counit, h1, h2,
    pentagon_twistAssociator F h.invariant, hex⟩

/-- **The associator of a twist of a quasitriangular coproduct on `U(g)[[ℏ]]`.**  Let `Δ'` be a
coassociative coproduct on `U(g)[[ℏ]]` over `k⟦X⟧` with a universal R-matrix `R`, and let `F`
be an invertible series of the tensor square of `U(g)`, with constant term `1` and sent to `1`
by the counit applied in either factor, such that `Δ'(x) = F Δ(x) F⁻¹` for the cocommutative
coproduct `Δ` and `R = F₂₁ · exp(ℏ t / 2) · F⁻¹` for a symmetric invariant tensor `t`.  Then
the series `twistAssociator F`, which the twist by `F⁻¹` sends to `1`, is an associator of
`(g, t)`. -/
theorem isAlgAssociator_twistAssociator_of_isUniversalRMatrix {t : g ⊗[k] g}
    (ht : IsSymmInvariantTensor k t)
    (Δ' : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[PowerSeries k]
      Hadic.completedTensor k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)))
    (R : Hadic.completedTensor k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
      (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)))
    (hcoassoc : Hadic.IsCoassociative k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) Δ')
    (hR : Hadic.IsUniversalRMatrix k Δ' R)
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hF0 : PowerSeries.coeff 0
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1)
    (hFε : ∀ i : Fin 2, PowerSeries.map (counitAt k g i).toRingHom
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1)
    (hΔ : ∀ x : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
      Hadic.FormalSeries.toPowerSeries
          (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) (Δ' x)) =
        (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          PowerSeries.map (comul k g).toRingHom (Hadic.FormalSeries.toPowerSeries x) *
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
    (hRF : Hadic.FormalSeries.toPowerSeries
          (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) R) =
        PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
            (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          expHalf k g t *
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) :
    IsAlgAssociator k g t (twistAssociator k g F) := by
  -- the braiding carried back along `F` is `exp(ℏ t / 2)`
  have hbr : twistBraiding k g F (Hadic.FormalSeries.toPowerSeries
      (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) R)) =
      expHalf k g t := by
    rw [twistBraiding, hRF, legs_swap_two]
    simp only [mul_assoc]
    rw [PowerSeries.map_inv_mul_map_mul, Units.inv_mul, mul_one]
  -- the constant term of the series of `R`
  have hF0' : PowerSeries.constantCoeff
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hF0]
  have hR0 : PowerSeries.coeff 0 (Hadic.FormalSeries.toPowerSeries
      (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) R)) = 1 := by
    have hFi := PowerSeries.constantCoeff_inv_of_constantCoeff_eq_one F hF0'
    have he := coeff_zero_expHalf k g t
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at he
    rw [hRF, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_mul, he, hFi, mul_one,
      mul_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, hF0]
    exact map_one _
  -- the coproduct of the constant series of an element of `g`
  have hcomul : ∀ x : g, comul k g (ι k x) = diag k g 2 x := fun x => lift_ι_apply k _ x
  have hconst : ∀ x : g,
      Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.tensorSquare k
      (UniversalEnvelopingAlgebra k g)
      (Δ' (Hadic.FormalSeries.toPowerSeries.symm (PowerSeries.C (ι k x))))) =
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          PowerSeries.C (diag k g 2 x) *
        ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
            (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := fun x => by
    rw [hΔ, RingEquiv.apply_symm_apply, PowerSeries.map_C]
    exact congrArg (fun d => (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.C d *
      ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
          (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) (hcomul x)
  have hd0 : ∀ x : g, comulAt k g 0 (diag k g 2 x) = diag k g 3 x := fun x => by
    rw [comulAt_zero_two]
    exact pull_diag k g _ (by decide) x
  have hd1 : ∀ x : g, comulAt k g 1 (diag k g 2 x) = diag k g 3 x := fun x => by
    rw [comulAt_one_two]
    exact pull_diag k g _ (by decide) x
  refine IsQuasitriangularTwist.isAlgAssociator ht ⟨hF0, hFε, hR0, ?_, ?_, ?_, ?_⟩ hbr
  · -- coassociativity gives the invariance of the associator
    refine coeff_twistAssociator_mem_invariants k g F fun x => ?_
    have e3 := map_comulAt_tensorSquare_of_isCoassociative Δ' F hΔ hcoassoc
      (Hadic.FormalSeries.toPowerSeries.symm (PowerSeries.C (ι k x)))
    rw [hconst x, map_mul, map_mul, map_mul, map_mul, PowerSeries.map_C, PowerSeries.map_C] at e3
    change _ * (_ * PowerSeries.C (comulAt k g 0 (diag k g 2 x)) * _) * _ =
      _ * (_ * PowerSeries.C (comulAt k g 1 (diag k g 2 x)) * _) * _ at e3
    rw [hd0, hd1] at e3
    simp only [mul_assoc] at e3 ⊢
    exact e3
  · -- the braiding is `exp(ℏ t / 2)`, whose coefficients are invariant
    intro d
    rw [hbr]
    exact coeff_expHalf_mem_invariants k g ht.2 d
  · exact map_comulAt_zero_tensorSquare_of_isUniversalRMatrix Δ' F hΔ hR
  · exact map_comulAt_one_tensorSquare_of_isUniversalRMatrix Δ' F hΔ hR

end UniversalEnvelopingAlgebra
