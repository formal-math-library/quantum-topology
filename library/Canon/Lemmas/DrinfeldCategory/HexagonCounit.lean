import Canon.Lemmas.Lie.AssociatorAxioms

/-!
# The counit of `R` from the hexagon relation

Let `Φ` be a series over the third tensor power of `U(g)` and `R` a series over the tensor square
that satisfy the hexagon relation `Φ^{231} · (id ⊗ Δ)(R) · Φ = R₁₃ · Φ^{213} · R₁₂`.  If the
counit applied in any factor sends `Φ` to `1` and `R` has a right inverse, then
`(id ⊗ ε)(R) = 1` (`UniversalEnvelopingAlgebra.map_counitAt_one_of_hexagon`).  This file contains
lemmas only.

The proof applies the counit in the third factor to the hexagon relation.  The three images of
`Φ` are `1`, the series `(id ⊗ Δ)(R)` and `R₁₂` go to `R`, and `R₁₃` goes to
`(id ⊗ ε)(R) ⊗ 1`; so `R = ((id ⊗ ε)(R) ⊗ 1) · R`, and `R` cancels on the right.
-/

open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

universe u v

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]

/-- If `(Φ, R)` satisfies the hexagon relation
`Φ^{231} · (id ⊗ Δ)(R) · Φ = R₁₃ · Φ^{213} · R₁₂`, the counit applied in any factor sends `Φ`
to `1`, and `R` has a right inverse, then the counit applied in the second factor sends `R` to
`1`. -/
theorem map_counitAt_one_of_hexagon
    {R R' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (hRR' : R * R' = 1)
    (hε : ∀ i : Fin 3, PowerSeries.map (counitAt k g i).toRingHom Φ = 1)
    (hf : PowerSeries.map
          (tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom
          (Φ) *
        PowerSeries.map (comulAt k g 1).toRingHom (R) * (Φ) =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (R) *
        PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom
          (Φ) *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (R)) :
    PowerSeries.map (counitAt k g 1).toRingHom R = 1 := by
  have hε1 := hε 1
  have hε2 := hε 2
  rw [legs_succAboveEmb_one_two, legs_castSuccEmb_two, comulAt_one_two, ← pull_fin,
    ← pull_fin] at hf
  rw [counitAt_eq_pull] at hε1 hε2 ⊢
  -- the counit in the third factor, applied to the hexagon relation
  have h := congrArg
    (PowerSeries.map (pull k g (fun a : Fin 2 => some ((2 : Fin 3).succAbove a))).toRingHom) hf
  rw [map_mul, map_mul, map_mul, map_mul] at h
  -- the six terms
  have e1 := map_pull_map_pull_eq k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))
    (fun a : Fin 2 => some ((2 : Fin 3).succAbove a))
    (fun a : Fin 2 => some ((1 : Fin 3).succAbove a))
    (![some 1, some 0] : Fin 2 → Option (Fin 2)) (by decide) Φ
  have e2 := map_pull_map_pull_eq_self k g (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))
    (fun a : Fin 2 => some ((2 : Fin 3).succAbove a)) (by decide) R
  have e3 := map_pull_map_pull_eq k g (![some 0, none, some 1] : Fin 3 → Option (Fin 2))
    (fun a : Fin 2 => some ((2 : Fin 3).succAbove a))
    (fun a : Fin 1 => some ((1 : Fin 2).succAbove a))
    (![some 0, none] : Fin 2 → Option (Fin 1)) (by decide) R
  have e4 := map_pull_map_pull_eq k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))
    (fun a : Fin 2 => some ((2 : Fin 3).succAbove a))
    (fun a : Fin 2 => some ((2 : Fin 3).succAbove a))
    (![some 1, some 0] : Fin 2 → Option (Fin 2)) (by decide) Φ
  have e5 := map_pull_map_pull_eq_self k g (![some 0, some 1, none] : Fin 3 → Option (Fin 2))
    (fun a : Fin 2 => some ((2 : Fin 3).succAbove a)) (by decide) R
  rw [e1, e2, e3, e4, e5, hε1, hε2, map_one, one_mul, mul_one, mul_one] at h
  -- cancel `R` on the right
  have h' := congrArg (· * R') h
  simp only [mul_assoc, hRR', mul_one] at h'
  -- the counit in the second factor once more
  have h2 := congrArg
    (PowerSeries.map (pull k g (fun a : Fin 1 => some ((1 : Fin 2).succAbove a))).toRingHom) h'
  rw [map_one] at h2
  rw [h2]
  exact (map_pull_map_pull_eq_self k g (![some 0, none] : Fin 2 → Option (Fin 1))
    (fun a : Fin 1 => some ((1 : Fin 2).succAbove a)) (by decide) _).symm

end UniversalEnvelopingAlgebra
