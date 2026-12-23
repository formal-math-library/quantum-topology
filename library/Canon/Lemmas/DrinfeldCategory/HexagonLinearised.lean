import Canon.Lemmas.Lie.Cabling.Pull
import Canon.Lemmas.PowerSeries.EqBelow

/-!
# The hexagon relation linearised in both series

Let `(Φ, R)` and `(Φ', R')` be two pairs of power series over the third and the second tensor
power of an enveloping algebra, all four with constant term `1`, that satisfy the hexagon
relation `Φ^{231} · (id ⊗ Δ)(R) · Φ = R₁₃ · Φ^{213} · R₁₂` below degree `n + 1`.  If `Φ'` agrees
with `Φ` and `R'` with `R` below degree `n`, the differences `ψ` and `r` of their coefficients
of degree `n` satisfy the linearised relation
`ψ^{231} + (id ⊗ Δ)(r) + ψ = r₁₃ + ψ^{213} + r₁₂`
(`UniversalEnvelopingAlgebra.hexagon_linearised`): in degree `n`, the difference of two products
of series with constant term `1` that agree below degree `n` is the sum of the differences of
the factors.
-/

open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

universe u v

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]

/-- A homomorphism of the coefficient algebras sends a series with constant term `1` to a
series with constant term `1`. -/
theorem coeff_zero_map_eq_one {A B : Type*} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    (F : A →ₐ[k] B) {P : PowerSeries A} (hP : PowerSeries.coeff 0 P = 1) :
    PowerSeries.coeff 0 (PowerSeries.map F.toRingHom P) = 1 := by
  rw [PowerSeries.coeff_map, hP]
  exact map_one F

/-- The coefficients of the difference of the images of two series under a homomorphism of the
coefficient algebras are the images of the coefficients of the difference. -/
theorem coeff_map_sub_map {A B : Type*} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    (F : A →ₐ[k] B) (P P' : PowerSeries A) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.map F.toRingHom P' - PowerSeries.map F.toRingHom P) =
      F (PowerSeries.coeff n (P' - P)) := by
  rw [← map_sub, PowerSeries.coeff_map]
  rfl

/-- The hexagon relation linearised in both series: if `(Φ, R)` and `(Φ', R')` satisfy it below
degree `n + 1`, the four series have constant term `1`, and `Φ'` agrees with `Φ` and `R'` with
`R` below degree `n`, then the first differences `ψ = (Φ' - Φ)ₙ` and `r = (R' - R)ₙ` satisfy
`ψ^{231} + (id ⊗ Δ)(r) + ψ = r₁₃ + ψ^{213} + r₁₂`. -/
theorem hexagon_linearised
    {Φ Φ' : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    {R R' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)} {n : ℕ}
    (hΦ0 : PowerSeries.coeff 0 Φ = 1) (hΦ'0 : PowerSeries.coeff 0 Φ' = 1)
    (hR0 : PowerSeries.coeff 0 R = 1) (hR'0 : PowerSeries.coeff 0 R' = 1)
    (hΦ : PowerSeries.EqBelow n Φ' Φ) (hR : PowerSeries.EqBelow n R' R)
    (hex : PowerSeries.EqBelow (n + 1)
      (PowerSeries.map
          (tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom Φ *
        PowerSeries.map (comulAt k g 1).toRingHom R * Φ)
      (PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom R *
        PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom Φ *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom R))
    (hex' : PowerSeries.EqBelow (n + 1)
      (PowerSeries.map
          (tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom Φ' *
        PowerSeries.map (comulAt k g 1).toRingHom R' * Φ')
      (PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom R' *
        PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom Φ' *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom R')) :
    pull k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3)) (PowerSeries.coeff n (Φ' - Φ)) +
        pull k g (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))
          (PowerSeries.coeff n (R' - R)) +
        PowerSeries.coeff n (Φ' - Φ) =
      pull k g (![some 0, none, some 1] : Fin 3 → Option (Fin 2)) (PowerSeries.coeff n (R' - R)) +
        pull k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))
          (PowerSeries.coeff n (Φ' - Φ)) +
        pull k g (![some 0, some 1, none] : Fin 3 → Option (Fin 2))
          (PowerSeries.coeff n (R' - R)) := by
  -- the difference of the left sides in degree `n`
  have hL := PowerSeries.coeff_mul_mul_sub_mul_mul
    (hΦ.map (tensorPowerMap k g
      (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom)
    (hR.map (comulAt k g 1).toRingHom) hΦ
    (coeff_zero_map_eq_one _ hΦ0) (coeff_zero_map_eq_one _ hR0) (coeff_zero_map_eq_one _ hR'0)
    hΦ'0
  -- the difference of the right sides in degree `n`
  have hRr := PowerSeries.coeff_mul_mul_sub_mul_mul
    (hR.map (legs k g (Fin.succAboveEmb 1)).toRingHom)
    (hΦ.map (tensorPowerMap k g
      (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom)
    (hR.map (legs k g Fin.castSuccEmb).toRingHom)
    (coeff_zero_map_eq_one _ hR0) (coeff_zero_map_eq_one _ hΦ0) (coeff_zero_map_eq_one _ hΦ'0)
    (coeff_zero_map_eq_one _ hR'0)
  -- the two differences agree, by the two hexagon relations in degree `n`
  have e := hL.symm.trans ((by
    rw [map_sub, map_sub, hex n (Nat.lt_succ_self n), hex' n (Nat.lt_succ_self n)] :
      PowerSeries.coeff n (_ - _) = PowerSeries.coeff n (_ - _)).trans hRr)
  rw [coeff_map_sub_map, coeff_map_sub_map, coeff_map_sub_map, coeff_map_sub_map,
    coeff_map_sub_map, comulAt_one_two, legs_succAboveEmb_one_two, legs_castSuccEmb_two] at e
  exact e

end UniversalEnvelopingAlgebra
