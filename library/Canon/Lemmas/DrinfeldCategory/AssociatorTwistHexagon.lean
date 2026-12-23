import Canon.Lemmas.Lie.Cabling.Series
import Canon.Lemmas.Lie.Casimir

/-!
# The hexagon relation of a twist

Let `t` be a symmetric invariant tensor of a Lie algebra `g` over a commutative `ℚ`-algebra, and
`R = exp(ℏ t / 2)`.  If a series `Φ` in `U(g)^{⊗ 3}[[ℏ]]` satisfies the hexagon relation
`Φ^{231} · (id ⊗ Δ)(R) · Φ = R₁₃ · Φ^{213} · R₁₂`, so does its twist by an invertible symmetric
series `F` in `U(g)^{⊗ 2}[[ℏ]]` with invariant coefficients.

The proof writes the twist and its two permuted copies as products of five cabled series; the
copies of `F` and of its inverse are then moved across the copies of `R`, either by sliding (a
cabled series commutes with an invariant series placed on factors over one factor) or because
`R` commutes with the series with invariant coefficients.

## Main results

* `UniversalEnvelopingAlgebra.hexagon_twistedAssociator`: the twist of a solution of the hexagon
  relation is a solution of the hexagon relation.
-/

open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

universe u v

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

section TwistHexagon

variable [Algebra ℚ k]

/-- The twist, by an invertible symmetric series with invariant coefficients, of a series that
satisfies the hexagon relation for a symmetric invariant tensor `t` satisfies the hexagon
relation. -/
theorem hexagon_twistedAssociator {t : g ⊗[k] g} (ht : LieAlgebra.IsSymmInvariantTensor k t)
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hinv : ∀ n, PowerSeries.coeff n
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈ invariants k g 2)
    (hsym : PowerSeries.map
      (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
        (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = F)
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (hΦ : PowerSeries.map
          (tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom Φ *
        PowerSeries.map (comulAt k g 1).toRingHom (expHalf k g t) * Φ =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
        PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom Φ *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (expHalf k g t)) :
    PowerSeries.map
          (tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom
          (twistedAssociator k g F⁻¹ Φ) *
        PowerSeries.map (comulAt k g 1).toRingHom (expHalf k g t) * twistedAssociator k g F⁻¹ Φ =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
        PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom
          (twistedAssociator k g F⁻¹ Φ) *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (expHalf k g t) := by
  -- The inverse of `F` is symmetric and has invariant coefficients; so has `R = exp(ℏ t / 2)`,
  -- which commutes with `F` and with its inverse.
  have hsym' : PowerSeries.map (pull k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
      (F⁻¹ : (PowerSeries _)ˣ) = (F⁻¹ : (PowerSeries _)ˣ) :=
    PowerSeries.map_inv_eq_of_map_eq _ hsym
  have hinv' := coeff_inv_mem_invariantsOn k g hinv
  have hR := coeff_expHalf_mem_invariants k g ht.2
  have cR : Commute (expHalf k g t) F :=
    commute_expHalf_of_forall_coeff_mem_invariants k g ht hinv
  have cR' : Commute (expHalf k g t) (F⁻¹ : (PowerSeries _)ˣ) :=
    commute_expHalf_of_forall_coeff_mem_invariants k g ht hinv'
  -- The two permuted twists and the twist itself, as products of five factors.
  have hA : PowerSeries.map
        (tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom
        (twistedAssociator k g F⁻¹ Φ) =
      PowerSeries.map (pull k g (![some 0, none, some 1] : Fin 3 → Option (Fin 2))).toRingHom F *
        PowerSeries.map (pull k g (![some 1, some 0, some 1] : Fin 3 → Option (Fin 2))).toRingHom
          F *
        PowerSeries.map
          (tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom Φ *
        PowerSeries.map (pull k g (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))).toRingHom
          (F⁻¹ : (PowerSeries _)ˣ) *
        PowerSeries.map (pull k g (![none, some 0, some 1] : Fin 3 → Option (Fin 2))).toRingHom
          (F⁻¹ : (PowerSeries _)ˣ) := by
    have h := map_pull_twistedAssociator k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3)) F
        Φ
      (e₁ := fun c => ((![some 0, none, some 1] : Fin 3 → Option (Fin 2)) c).bind
        (![some 1, some 0] : Fin 2 → Option (Fin 2)))
      (e₂ := ![some 1, some 0, some 1])
      (e₄ := fun c => ((![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) c).bind
        (![some 1, some 0] : Fin 2 → Option (Fin 2)))
      (e₅ := ![none, some 0, some 1])
      (by decide) (by decide) (by decide) (by decide)
    rw [map_pull_bind_of_map_pull_eq k g hsym ![some 0, none, some 1],
      map_pull_bind_of_map_pull_eq k g hsym' ![some 0, some 1, some 1]] at h
    exact h
  have hB : PowerSeries.map
        (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom
        (twistedAssociator k g F⁻¹ Φ) =
      PowerSeries.map (pull k g (![some 0, none, some 1] : Fin 3 → Option (Fin 2))).toRingHom F *
        PowerSeries.map (pull k g (![some 1, some 0, some 1] : Fin 3 → Option (Fin 2))).toRingHom
          F *
        PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom Φ *
        PowerSeries.map (pull k g (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2))).toRingHom
          (F⁻¹ : (PowerSeries _)ˣ) *
        PowerSeries.map (pull k g (![some 0, some 1, none] : Fin 3 → Option (Fin 2))).toRingHom
          (F⁻¹ : (PowerSeries _)ˣ) := by
    have h := map_pull_twistedAssociator k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3)) F
        Φ
      (e₁ := ![some 0, none, some 1])
      (e₂ := ![some 1, some 0, some 1])
      (e₄ := ![some 0, some 0, some 1])
      (e₅ := fun c => ((![some 0, some 1, none] : Fin 3 → Option (Fin 2)) c).bind
        (![some 1, some 0] : Fin 2 → Option (Fin 2)))
      (by decide) (by decide) (by decide) (by decide)
    rw [map_pull_bind_of_map_pull_eq k g hsym' ![some 0, some 1, none]] at h
    exact h
  have hT : twistedAssociator k g F⁻¹ Φ =
      PowerSeries.map (pull k g (![none, some 0, some 1] : Fin 3 → Option (Fin 2))).toRingHom F *
        PowerSeries.map (pull k g (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))).toRingHom
          F * Φ *
        PowerSeries.map (pull k g (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2))).toRingHom
          (F⁻¹ : (PowerSeries _)ˣ) *
        PowerSeries.map (pull k g (![some 0, some 1, none] : Fin 3 → Option (Fin 2))).toRingHom
          (F⁻¹ : (PowerSeries _)ˣ) := by
    rw [twistedAssociator_inv, legs_succEmb_two, comulAt_one_two, comulAt_zero_two,
        legs_castSuccEmb_two]
  -- The series `R₁₃`, `R₁₂` and `(id ⊗ Δ)(R)` are `R` cabled to three factors.
  rw [legs_succAboveEmb_one_two, legs_castSuccEmb_two, comulAt_one_two] at hΦ ⊢
  -- Sliding, and `R` commutes with `F` and with its inverse.
  have k1 : Commute
      (PowerSeries.map (pull k g (![none, some 0, some 1] : Fin 3 → Option (Fin 2))).toRingHom
        (F⁻¹ : (PowerSeries _)ˣ))
      (PowerSeries.map (pull k g (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))).toRingHom
        (expHalf k g t)) :=
    (commute_map_pull_map_pull_of_fibre k g _ _ (1 : Fin 2) (by decide) _ hinv').symm
  have k2 : Commute
      (PowerSeries.map (pull k g (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))).toRingHom
        (F⁻¹ : (PowerSeries _)ˣ))
      (PowerSeries.map (pull k g (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))).toRingHom
        (expHalf k g t)) :=
    (cR'.map (PowerSeries.map _)).symm
  have m1 : Commute
      (PowerSeries.map (pull k g (![some 0, none, some 1] : Fin 3 → Option (Fin 2))).toRingHom
        (expHalf k g t))
      (PowerSeries.map (pull k g (![some 0, none, some 1] : Fin 3 → Option (Fin 2))).toRingHom
        F) :=
    cR.map (PowerSeries.map _)
  have m2 : Commute
      (PowerSeries.map (pull k g (![some 0, none, some 1] : Fin 3 → Option (Fin 2))).toRingHom
        (expHalf k g t))
      (PowerSeries.map (pull k g (![some 1, some 0, some 1] : Fin 3 → Option (Fin 2))).toRingHom
        F) :=
    (commute_map_pull_map_pull_of_fibre k g _ _ (1 : Fin 2) (by decide) _ hR).symm
  have m3 : Commute
      (PowerSeries.map (pull k g (![some 0, some 1, none] : Fin 3 → Option (Fin 2))).toRingHom
        (F⁻¹ : (PowerSeries _)ˣ))
      (PowerSeries.map (pull k g (![some 0, some 1, none] : Fin 3 → Option (Fin 2))).toRingHom
        (expHalf k g t)) :=
    (cR'.map (PowerSeries.map _)).symm
  have m4 : Commute
      (PowerSeries.map (pull k g (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2))).toRingHom
        (F⁻¹ : (PowerSeries _)ˣ))
      (PowerSeries.map (pull k g (![some 0, some 1, none] : Fin 3 → Option (Fin 2))).toRingHom
        (expHalf k g t)) :=
    commute_map_pull_map_pull_of_fibre k g _ _ (0 : Fin 2) (by decide) _ hR
  have hΦ' : ∀ z, PowerSeries.map
        (tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom Φ *
        (PowerSeries.map (pull k g (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))).toRingHom
          (expHalf k g t) * (Φ * z)) =
      PowerSeries.map (pull k g (![some 0, none, some 1] : Fin 3 → Option (Fin 2))).toRingHom
          (expHalf k g t) *
        (PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom Φ *
        (PowerSeries.map (pull k g (![some 0, some 1, none] : Fin 3 → Option (Fin 2))).toRingHom
          (expHalf k g t) * z)) := fun z => by
    rw [← mul_assoc, ← mul_assoc, hΦ, mul_assoc, mul_assoc]
  rw [hA, hB, hT]
  simp only [mul_assoc]
  rw [k1.left_comm, PowerSeries.map_inv_mul_map_mul, k2.left_comm,
    PowerSeries.map_inv_mul_map_mul, hΦ', m1.left_comm, m2.left_comm, m3.eq, m4.left_comm]

end TwistHexagon

end UniversalEnvelopingAlgebra
