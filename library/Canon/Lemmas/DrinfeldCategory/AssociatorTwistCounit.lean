import Canon.Lemmas.Lie.Cabling.Series
import Canon.Lemmas.PowerSeries.EqBelow

/-!
# The constant term, the counits and the inverse of a twist

For an invertible series `F` of the tensor square of `U(g)` and a series `Φ` of the third tensor
power, the twist of `Φ` by `F` has constant term `1` when `F` and `Φ` do, the counit applied in
any factor sends it to `1` when this holds for `F` and for `Φ`, and when `F` is symmetric the
image of the twist under the exchange of the outer factors is its inverse as soon as this holds
for `Φ`.
-/

open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

universe u v

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

section TwistCounit

/-- The twist of a series with constant term `1` by a series with constant term `1` has constant
term `1`. -/
theorem coeff_zero_twistedAssociator
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (h0 : PowerSeries.coeff 0
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1)
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (hΦ : PowerSeries.coeff 0 Φ = 1) : PowerSeries.coeff 0 (twistedAssociator k g F⁻¹ Φ) = 1 := by
  have h0' : PowerSeries.coeff 0
      ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0 ⊢
    exact PowerSeries.constantCoeff_inv_of_constantCoeff_eq_one F h0
  have hmap : ∀ (φ : (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →+*
      ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)
      (x : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)),
      PowerSeries.coeff 0 x = 1 → PowerSeries.constantCoeff (PowerSeries.map φ x) = 1 :=
    fun φ x hx => by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, hx, map_one]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hΦ ⊢
  simp only [twistedAssociator_inv]
  rw [map_mul, map_mul, map_mul, map_mul, hmap _ _ h0, hmap _ _ h0, hΦ, hmap _ _ h0',
    hmap _ _ h0', mul_one, mul_one, mul_one, mul_one]

/-- A cabling map that factors through the counit applied in the factor `j` sends to `1` every
series that this counit sends to `1`. -/
private theorem map_pull_bind_succAbove_eq_one {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (j : Fin (n + 1)) {x : PowerSeries (⨂[k] (_ : Fin (n + 1)), UniversalEnvelopingAlgebra k g)}
    (h : PowerSeries.map (counitAt k g j).toRingHom x = 1) (e : κ → Option (Fin n)) :
    PowerSeries.map (pull k g (fun c => (e c).bind fun a => some (j.succAbove a))).toRingHom x =
      1 := by
  rw [← map_pull_map_pull, ← counitAt_eq_pull, h, map_one]

/-- The counit applied in a factor sends the twist of `Φ` by `F` to `1` when it does so for `Φ`
and for `F`. -/
theorem map_counitAt_twistedAssociator
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hcounit : ∀ i : Fin 2, PowerSeries.map (counitAt k g i).toRingHom
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1)
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (hΦ : ∀ i : Fin 3, PowerSeries.map (counitAt k g i).toRingHom Φ = 1) (i : Fin 3) :
    PowerSeries.map (counitAt k g i).toRingHom (twistedAssociator k g F⁻¹ Φ) = 1 := by
  have hinv : ∀ i : Fin 2, PowerSeries.map (counitAt k g i).toRingHom
      ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1 := fun i => by
    have h := PowerSeries.map_inv_eq_of_map_eq (counitAt k g i).toRingHom (u := F) (v := 1)
      (by rw [hcounit i, Units.val_one])
    rwa [inv_one, Units.val_one] at h
  have hΦ' : ∀ i : Fin 3,
      PowerSeries.map (pull k g (fun a : Fin 2 => some (i.succAbove a))).toRingHom Φ = 1 := hΦ
  have key0 : PowerSeries.map
      (pull k g (fun a : Fin 2 => some ((0 : Fin 3).succAbove a))).toRingHom
          (twistedAssociator k g F⁻¹ Φ) =
        1 := by
    have s2 := map_pull_bind_succAbove_eq_one k g 0 (hcounit 0)
      (fun _ : Fin 2 => some (0 : Fin 1))
    have s5 := map_pull_bind_succAbove_eq_one k g 0 (hinv 0) ![some (0 : Fin 1), none]
    rw [map_pull_twistedAssociator k g _ F Φ (e₁ := some)
      (e₂ := fun _ => (some (0 : Fin 1)).bind fun a => some ((0 : Fin 2).succAbove a))
      (e₄ := some)
      (e₅ := fun c => (![some (0 : Fin 1), none] c).bind
        fun a => some ((0 : Fin 2).succAbove a))
      (by decide) (by decide) (by decide) (by decide),
      map_pull_some, map_pull_some, hΦ' 0, s2, s5, mul_one, mul_one, mul_one, Units.mul_inv]
  have key1 : PowerSeries.map
      (pull k g (fun a : Fin 2 => some ((1 : Fin 3).succAbove a))).toRingHom
          (twistedAssociator k g F⁻¹ Φ) =
        1 := by
    have s1 := map_pull_bind_succAbove_eq_one k g 0 (hcounit 0) ![none, some (0 : Fin 1)]
    have s5 := map_pull_bind_succAbove_eq_one k g 1 (hinv 1) ![some (0 : Fin 1), none]
    rw [map_pull_twistedAssociator k g _ F Φ
      (e₁ := fun c => (![none, some (0 : Fin 1)] c).bind
        fun a => some ((0 : Fin 2).succAbove a))
      (e₂ := some) (e₄ := some)
      (e₅ := fun c => (![some (0 : Fin 1), none] c).bind
        fun a => some ((1 : Fin 2).succAbove a))
      (by decide) (by decide) (by decide) (by decide),
      map_pull_some, map_pull_some, hΦ' 1, s1, s5, one_mul, mul_one, mul_one, Units.mul_inv]
  have key2 : PowerSeries.map
      (pull k g (fun a : Fin 2 => some ((2 : Fin 3).succAbove a))).toRingHom
          (twistedAssociator k g F⁻¹ Φ) =
        1 := by
    have s1 := map_pull_bind_succAbove_eq_one k g 1 (hcounit 1) ![none, some (0 : Fin 1)]
    have s4 := map_pull_bind_succAbove_eq_one k g 1 (hinv 1)
      (fun _ : Fin 2 => some (0 : Fin 1))
    rw [map_pull_twistedAssociator k g _ F Φ
      (e₁ := fun c => (![none, some (0 : Fin 1)] c).bind
        fun a => some ((1 : Fin 2).succAbove a))
      (e₂ := some)
      (e₄ := fun _ => (some (0 : Fin 1)).bind fun a => some ((1 : Fin 2).succAbove a))
      (e₅ := some)
      (by decide) (by decide) (by decide) (by decide),
      map_pull_some, map_pull_some, hΦ' 2, s1, s4, one_mul, mul_one, mul_one, Units.mul_inv]
  have key : ∀ i : Fin 3, PowerSeries.map
      (pull k g (fun a : Fin 2 => some (i.succAbove a))).toRingHom (twistedAssociator k g F⁻¹ Φ) =
        1 := by
    intro i
    fin_cases i
    · exact key0
    · exact key1
    · exact key2
  exact key i

/-- The image under the exchange of the outer factors of the twist of `Φ` by a symmetric series
`F`: the product `F₁₂ · (Δ ⊗ id)(F) · Φ^{321} · (id ⊗ Δ)(F)⁻¹ · F₂₃⁻¹`. -/
private theorem map_swap_twistedAssociator
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hsym : PowerSeries.map
      (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
        (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = F)
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    PowerSeries.map
      (tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom
        (twistedAssociator k g F⁻¹ Φ) =
      PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom
          (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (comulAt k g 0).toRingHom
          (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map
          (tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Φ *
        PowerSeries.map (comulAt k g 1).toRingHom
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
  have hs : PowerSeries.map (pull k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = F := hsym
  have hs' : PowerSeries.map (pull k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
      ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
      (F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :=
    PowerSeries.map_inv_eq_of_map_eq _ hs
  have h := map_pull_twistedAssociator k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3)) F Φ
    (e₁ := fun c => ((![some 0, some 1, none] : Fin 3 → Option (Fin 2)) c).bind
      (![some 1, some 0] : Fin 2 → Option (Fin 2)))
    (e₂ := fun c => ((![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)) c).bind
      (![some 1, some 0] : Fin 2 → Option (Fin 2)))
    (e₄ := fun c => ((![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) c).bind
      (![some 1, some 0] : Fin 2 → Option (Fin 2)))
    (e₅ := fun c => ((![none, some 0, some 1] : Fin 3 → Option (Fin 2)) c).bind
      (![some 1, some 0] : Fin 2 → Option (Fin 2)))
    (by decide) (by decide) (by decide) (by decide)
  rw [map_pull_bind_of_map_pull_eq k g hs, map_pull_bind_of_map_pull_eq k g hs,
    map_pull_bind_of_map_pull_eq k g hs', map_pull_bind_of_map_pull_eq k g hs'] at h
  rw [legs_castSuccEmb_two, comulAt_zero_two, comulAt_one_two, legs_succEmb_two]
  exact h

/-- If `Φ * Φ^{321} = 1` and `F` is symmetric, then the twist of `Φ` by `F` times its image
under the exchange of the outer factors is `1`. -/
theorem twistedAssociator_mul_map_swap_twistedAssociator
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hsym : PowerSeries.map
      (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
        (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = F)
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (hΦ : Φ * PowerSeries.map
      (tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Φ = 1) :
    twistedAssociator k g F⁻¹ Φ * PowerSeries.map
      (tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom
        (twistedAssociator k g F⁻¹ Φ) = 1 := by
  have hΦ' : ∀ z, Φ * (PowerSeries.map
      (tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Φ *
        z) = z := fun z => by
    rw [← mul_assoc, hΦ, one_mul]
  rw [map_swap_twistedAssociator k g F hsym Φ]
  simp only [twistedAssociator_inv]
  simp only [mul_assoc]
  rw [PowerSeries.map_inv_mul_map_mul, PowerSeries.map_inv_mul_map_mul, hΦ',
    PowerSeries.map_mul_map_inv_mul, PowerSeries.map_mul_map_inv]

/-- If `Φ^{321} * Φ = 1` and `F` is symmetric, then the image under the exchange of the outer
factors of the twist of `Φ` by `F`, times this twist, is `1`. -/
theorem map_swap_twistedAssociator_mul_twistedAssociator
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hsym : PowerSeries.map
      (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
        (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = F)
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (hΦ : PowerSeries.map
      (tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Φ *
        Φ = 1) :
    PowerSeries.map
      (tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom
        (twistedAssociator k g F⁻¹ Φ) * twistedAssociator k g F⁻¹ Φ = 1 := by
  have hΦ' : ∀ z, PowerSeries.map
      (tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Φ *
        (Φ * z) = z := fun z => by
    rw [← mul_assoc, hΦ, one_mul]
  rw [map_swap_twistedAssociator k g F hsym Φ]
  simp only [twistedAssociator_inv]
  simp only [mul_assoc]
  rw [PowerSeries.map_inv_mul_map_mul, PowerSeries.map_inv_mul_map_mul, hΦ',
    PowerSeries.map_mul_map_inv_mul, PowerSeries.map_mul_map_inv]

end TwistCounit

end UniversalEnvelopingAlgebra
