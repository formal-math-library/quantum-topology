import Canon.Lemmas.Lie.Cabling.Series

/-!
# The hexagon relation of a twist, for a general series `R`

Let `Φ` be a series in `U(g)^{⊗ 3}[[ℏ]]` and `R` a series in `U(g)^{⊗ 2}[[ℏ]]` with invariant
coefficients such that the pair `(Φ, R)` satisfies the hexagon relation
`Φ^{231} · (id ⊗ Δ)(R) · Φ = R₁₃ · Φ^{213} · R₁₂`.  For an invertible series `G` in
`U(g)^{⊗ 2}[[ℏ]]` with invariant coefficients, not necessarily symmetric, the twist of `Φ` by
`G⁻¹` and the series `G₂₁ · R · G⁻¹` satisfy the hexagon relation again.

The proof writes the twist and its two permuted copies as products of five cabled series, and
the three copies of `G₂₁ · R · G⁻¹` as products of three; the copies of `G` and of its inverse
then cancel in pairs, after sliding: a cabled series commutes with a series with invariant
coefficients placed on factors that lie over one factor.

## Main results

* `UniversalEnvelopingAlgebra.hexagon_twistedAssociator_of_invariant`: the twist of a solution
  `(Φ, R)` of the hexagon relation by `G` is the solution
  `(twistedAssociator G⁻¹ Φ, G₂₁ · R · G⁻¹)`.
-/

open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

universe u v

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]

/-- The image of `G₂₁ · R · G⁻¹` under a cabling map `e` is the product of the images of `G`
under `e` composed with the exchange of the two factors, of `R` and of the inverse of `G`. -/
theorem map_pull_swap_mul_mul {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ → Option (Fin 2))
    (G : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (R : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))
    {e' : κ → Option (Fin 2)}
    (h : (fun c => (e c).bind (![some 1, some 0] : Fin 2 → Option (Fin 2))) = e') :
    PowerSeries.map (pull k g e).toRingHom
        (PowerSeries.map
            (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
            (G : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) * R *
          ((G⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) =
      PowerSeries.map (pull k g e').toRingHom
          (G : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (pull k g e).toRingHom R *
        PowerSeries.map (pull k g e).toRingHom
          ((G⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
  subst h
  rw [map_mul, map_mul]
  exact congrArg (fun z => z * _ * _)
    (map_pull_map_pull k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) e _)

/-- The hexagon relation is kept by a twist by an invertible series `G` with invariant
coefficients, not necessarily symmetric: if `(Φ, R)` satisfies it and `R` has invariant
coefficients, then `(twistedAssociator G⁻¹ Φ, G₂₁ · R · G⁻¹)` satisfies it. -/
theorem hexagon_twistedAssociator_of_invariant
    (G : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hG : ∀ n, PowerSeries.coeff n
      (G : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈ invariants k g 2)
    {R : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    (hR : ∀ n, PowerSeries.coeff n R ∈ invariants k g 2)
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (hΦ : PowerSeries.map
          (tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom
          (Φ) *
        PowerSeries.map (comulAt k g 1).toRingHom (R) * (Φ) =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (R) *
        PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom
          (Φ) *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (R)) :
    PowerSeries.map
          (tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom
          (twistedAssociator k g G⁻¹ Φ) *
        PowerSeries.map (comulAt k g 1).toRingHom
          (PowerSeries.map
              (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
              (G : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) * R *
            ((G⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
              PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) *
        (twistedAssociator k g G⁻¹ Φ) =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom
          (PowerSeries.map
              (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
              (G : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) * R *
            ((G⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
              PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) *
        PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom
          (twistedAssociator k g G⁻¹ Φ) *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom
          (PowerSeries.map
              (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
              (G : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) * R *
            ((G⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
              PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) := by
  -- The inverse of `G` has invariant coefficients.
  have hG' := coeff_inv_mem_invariantsOn k g hG
  -- The two permuted twists and the twist itself, as products of five factors.
  have hA : PowerSeries.map
        (tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom
        (twistedAssociator k g G⁻¹ Φ) =
      PowerSeries.map (pull k g (![some 1, none, some 0] : Fin 3 → Option (Fin 2))).toRingHom G *
        PowerSeries.map (pull k g (![some 1, some 0, some 1] : Fin 3 → Option (Fin 2))).toRingHom
          G *
        PowerSeries.map
          (tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom Φ *
        PowerSeries.map (pull k g (![some 1, some 0, some 0] : Fin 3 → Option (Fin 2))).toRingHom
          (G⁻¹ : (PowerSeries _)ˣ) *
        PowerSeries.map (pull k g (![none, some 0, some 1] : Fin 3 → Option (Fin 2))).toRingHom
          (G⁻¹ : (PowerSeries _)ˣ) :=
    map_pull_twistedAssociator k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3)) G Φ
      (by decide) (by decide) (by decide) (by decide)
  have hB : PowerSeries.map
        (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom
        (twistedAssociator k g G⁻¹ Φ) =
      PowerSeries.map (pull k g (![some 0, none, some 1] : Fin 3 → Option (Fin 2))).toRingHom G *
        PowerSeries.map (pull k g (![some 1, some 0, some 1] : Fin 3 → Option (Fin 2))).toRingHom
          G *
        PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom Φ *
        PowerSeries.map (pull k g (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2))).toRingHom
          (G⁻¹ : (PowerSeries _)ˣ) *
        PowerSeries.map (pull k g (![some 1, some 0, none] : Fin 3 → Option (Fin 2))).toRingHom
          (G⁻¹ : (PowerSeries _)ˣ) :=
    map_pull_twistedAssociator k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3)) G Φ
      (by decide) (by decide) (by decide) (by decide)
  have hT : twistedAssociator k g G⁻¹ Φ =
      PowerSeries.map (pull k g (![none, some 0, some 1] : Fin 3 → Option (Fin 2))).toRingHom G *
        PowerSeries.map (pull k g (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))).toRingHom
          G * Φ *
        PowerSeries.map (pull k g (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2))).toRingHom
          (G⁻¹ : (PowerSeries _)ˣ) *
        PowerSeries.map (pull k g (![some 0, some 1, none] : Fin 3 → Option (Fin 2))).toRingHom
          (G⁻¹ : (PowerSeries _)ˣ) := by
    rw [twistedAssociator_inv, legs_succEmb_two, comulAt_one_two, comulAt_zero_two,
        legs_castSuccEmb_two]
  -- The three copies of `G₂₁ · R · G⁻¹`, as products of three factors.
  rw [legs_succAboveEmb_one_two, legs_castSuccEmb_two, comulAt_one_two] at hΦ ⊢
  rw [map_pull_swap_mul_mul (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) G R
      (e' := ![some 1, some 0, some 0]) (by decide),
    map_pull_swap_mul_mul (![some 0, none, some 1] : Fin 3 → Option (Fin 2)) G R
      (e' := ![some 1, none, some 0]) (by decide),
    map_pull_swap_mul_mul (![some 0, some 1, none] : Fin 3 → Option (Fin 2)) G R
      (e' := ![some 1, some 0, none]) (by decide)]
  -- Sliding.
  have c1 : Commute
      (PowerSeries.map (pull k g (![none, some 0, some 1] : Fin 3 → Option (Fin 2))).toRingHom
        (G⁻¹ : (PowerSeries _)ˣ))
      (PowerSeries.map (pull k g (![some 1, some 0, some 0] : Fin 3 → Option (Fin 2))).toRingHom
        (G : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) :=
    (commute_map_pull_map_pull_of_fibre k g _ _ (0 : Fin 2) (by decide) _ hG').symm
  have c2 : Commute
      (PowerSeries.map (pull k g (![none, some 0, some 1] : Fin 3 → Option (Fin 2))).toRingHom
        (G⁻¹ : (PowerSeries _)ˣ))
      (PowerSeries.map (pull k g (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))).toRingHom
        R) :=
    (commute_map_pull_map_pull_of_fibre k g _ _ (1 : Fin 2) (by decide) _ hG').symm
  have c3 : Commute
      (PowerSeries.map (pull k g (![none, some 0, some 1] : Fin 3 → Option (Fin 2))).toRingHom
        (G⁻¹ : (PowerSeries _)ˣ))
      (PowerSeries.map (pull k g (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))).toRingHom
        ((G⁻¹ : (PowerSeries _)ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) :=
    (commute_map_pull_map_pull_of_fibre k g _ _ (1 : Fin 2) (by decide) _ hG').symm
  have m2 : Commute
      (PowerSeries.map (pull k g (![some 1, some 0, some 1] : Fin 3 → Option (Fin 2))).toRingHom
        (G : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
      (PowerSeries.map (pull k g (![some 0, none, some 1] : Fin 3 → Option (Fin 2))).toRingHom
        R) :=
    commute_map_pull_map_pull_of_fibre k g _ _ (1 : Fin 2) (by decide) _ hR
  have m4 : Commute
      (PowerSeries.map (pull k g (![some 0, some 1, none] : Fin 3 → Option (Fin 2))).toRingHom
        R)
      (PowerSeries.map (pull k g (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2))).toRingHom
        ((G⁻¹ : (PowerSeries _)ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) :=
    (commute_map_pull_map_pull_of_fibre k g _ _ (0 : Fin 2) (by decide) _ hR).symm
  have hΦ' : ∀ z, PowerSeries.map
        (tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom Φ *
        (PowerSeries.map (pull k g (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))).toRingHom
          R * (Φ * z)) =
      PowerSeries.map (pull k g (![some 0, none, some 1] : Fin 3 → Option (Fin 2))).toRingHom
          R *
        (PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom Φ *
        (PowerSeries.map (pull k g (![some 0, some 1, none] : Fin 3 → Option (Fin 2))).toRingHom
          R * z)) := fun z => by
    rw [← mul_assoc, ← mul_assoc, hΦ, mul_assoc, mul_assoc]
  rw [hA, hB, hT]
  simp only [mul_assoc]
  rw [c1.left_comm, PowerSeries.map_inv_mul_map_mul, c2.left_comm, c3.left_comm,
    PowerSeries.map_inv_mul_map_mul, PowerSeries.map_inv_mul_map_mul, hΦ',
    PowerSeries.map_inv_mul_map_mul, PowerSeries.map_inv_mul_map_mul, m2.left_comm,
    m4.left_comm]

end UniversalEnvelopingAlgebra
