import Canon.Lemmas.Lie.Cabling.Series
import Canon.Lemmas.PowerSeries.EqBelow

/-!
# Quasitriangular twists of the coproduct of `U(g)[[ℏ]]`

Let `Δ` be the coproduct of the universal enveloping algebra `U(g)` and let `F` be an invertible
series of its tensor square.  The twisted coproduct `x ↦ F Δ(x) F⁻¹` is coassociative up to the
series `twistAssociator F = (id ⊗ Δ)(F)⁻¹ · F₂₃⁻¹ · F₁₂ · (Δ ⊗ id)(F)`, which the twist by the
inverse of `F` sends to `1`, and a universal R-matrix `R` for the twisted coproduct is carried
back to the series `twistBraiding F R = F₂₁⁻¹ · R · F`.  This file shows that these two series
have invariant coefficients and satisfy the pentagon and the hexagon relations.

## Main definitions

* `UniversalEnvelopingAlgebra.twistAssociator`: the series
  `(id ⊗ Δ)(F)⁻¹ · F₂₃⁻¹ · F₁₂ · (Δ ⊗ id)(F)`.
* `UniversalEnvelopingAlgebra.twistBraiding`: the series `F₂₁⁻¹ · R · F`.
* `UniversalEnvelopingAlgebra.IsQuasitriangularTwist`: the pair `(F, R)` is a quasitriangular
  twist: normalisations, invariance of the two series, and the two coproduct rules of `R`.

## Main results

* `UniversalEnvelopingAlgebra.twistedAssociator_inv_twistAssociator`: the twist by `F⁻¹` sends
  `twistAssociator F` to `1`.
* `UniversalEnvelopingAlgebra.coeff_twistAssociator_mem_invariants`,
  `UniversalEnvelopingAlgebra.coeff_twistBraiding_mem_invariants`: invariance of the
  coefficients from the coassociativity of `x ↦ F Δ(x) F⁻¹` and from `R Δ' = Δ'ᵒᵖ R`.
* `UniversalEnvelopingAlgebra.pentagon_twistAssociator`: the pentagon relation from invariance.
* `UniversalEnvelopingAlgebra.hexagon_twistAssociator`: the hexagon relation from invariance
  and `(id ⊗ Δ')(R) = R₁₃ R₁₂`.
* `UniversalEnvelopingAlgebra.twistAssociator_mul`, `UniversalEnvelopingAlgebra.twistBraiding_mul`:
  for `J` with invariant coefficients, `twistAssociator (F J)` is the twist of `twistAssociator F`
  by `J`, and `twistBraiding (F J) R = J₂₁⁻¹ · twistBraiding F R · J`.
-/

open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

universe u v

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

/-- The series `(id ⊗ Δ)(F)⁻¹ · F₂₃⁻¹ · F₁₂ · (Δ ⊗ id)(F)` of the third tensor power of `U(g)`
attached to an invertible series `F` of the tensor square, the homomorphisms acting on
coefficients: the series that the twist by the inverse of `F` sends to `1`. -/
noncomputable def twistAssociator
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
    (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :=
  PowerSeries.map (comulAt k g 1).toRingHom ((F⁻¹ : (PowerSeries _)ˣ) : PowerSeries _) *
    PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom
      ((F⁻¹ : (PowerSeries _)ˣ) : PowerSeries _) *
    PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (F : PowerSeries _) *
    PowerSeries.map (comulAt k g 0).toRingHom (F : PowerSeries _)

/-- The series `F₂₁⁻¹ · R · F` of the tensor square of `U(g)`, for an invertible series `F` and
a series `R`: the R-matrix `R` for the coproduct `x ↦ F Δ(x) F⁻¹`, carried back to the
coproduct `Δ`. -/
noncomputable def twistBraiding
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) (R : PowerSeries
    (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) : PowerSeries
    (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :=
  PowerSeries.map (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
      ((F⁻¹ : (PowerSeries _)ˣ) : PowerSeries _) * R *
          (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))

/-- The pair `(F, R)` is a quasitriangular twist of the cocommutative coproduct `Δ` of
`U(g)[[ℏ]]`: `F` and `R` have constant term `1`, the counit applied in either factor sends `F`
to `1`, the coproduct `Δ' = F Δ F⁻¹` is coassociative, which is the invariance of
`twistAssociator F`, and `R` is a universal R-matrix for it: `R Δ' = Δ'ᵒᵖ R`, which is the
invariance of `twistBraiding F R`, `(Δ' ⊗ id)(R) = R₁₃ R₂₃` and `(id ⊗ Δ')(R) = R₁₃ R₁₂`, where
`Δ' ⊗ id` is `Δ ⊗ id` conjugated by `F₁₂` and `id ⊗ Δ'` is `id ⊗ Δ` conjugated by `F₂₃`. -/
structure IsQuasitriangularTwist
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (R : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) : Prop where
  /-- The constant term of `F` is `1`. -/
  coeff_zero : PowerSeries.coeff 0
    (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1
  /-- The counit applied in either factor sends `F` to `1`. -/
  counit : ∀ i : Fin 2, PowerSeries.map (counitAt k g i).toRingHom (F : PowerSeries _) = 1
  /-- The constant term of `R` is `1`. -/
  coeff_zero_rMatrix : PowerSeries.coeff 0 R = 1
  /-- The twisted coproduct is coassociative: `twistAssociator F` is invariant. -/
  invariant : ∀ d, PowerSeries.coeff d (twistAssociator k g F) ∈ invariants k g 3
  /-- `R` intertwines the twisted coproduct and its opposite: `twistBraiding F R` is
  invariant. -/
  invariant_rMatrix : ∀ d, PowerSeries.coeff d (twistBraiding k g F R) ∈ invariants k g 2
  /-- `(Δ' ⊗ id)(R) = R₁₃ R₂₃`. -/
  comul_fst :
    PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (F : PowerSeries _) *
        PowerSeries.map (comulAt k g 0).toRingHom R *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom
          ((F⁻¹ : (PowerSeries _)ˣ) : PowerSeries _) =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom R *
        PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom R
  /-- `(id ⊗ Δ')(R) = R₁₃ R₁₂`. -/
  comul_snd :
    PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (F : PowerSeries _) *
        PowerSeries.map (comulAt k g 1).toRingHom R *
        PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom
          ((F⁻¹ : (PowerSeries _)ˣ) : PowerSeries _) =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom R *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom R

/-- The series `twistAssociator F` as a product of cabled copies of `F` and of its inverse. -/
theorem twistAssociator_eq_pull
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
    twistAssociator k g F =
      PowerSeries.map (pull k g (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))).toRingHom
          ((F⁻¹ : (PowerSeries _)ˣ) : PowerSeries _) *
        PowerSeries.map (pull k g (![none, some 0, some 1] : Fin 3 → Option (Fin 2))).toRingHom
          ((F⁻¹ : (PowerSeries _)ˣ) : PowerSeries _) *
        PowerSeries.map (pull k g (![some 0, some 1, none] : Fin 3 → Option (Fin 2))).toRingHom
          (F : PowerSeries _) *
        PowerSeries.map (pull k g (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2))).toRingHom
          (F : PowerSeries _) := by
  unfold twistAssociator
  rw [comulAt_one_two, legs_succEmb_two, legs_castSuccEmb_two, comulAt_zero_two]

/-- The image of `twistAssociator F` under a cabling map is a product of four factors: images of the
inverse of `F` and of `F` under four cabling maps. -/
theorem map_pull_twistAssociator {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ → Option (Fin 3))
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) {e₁ e₂ e₃ e₄ : κ →
        Option (Fin 2)}
    (h₁ : (fun c => (e c).bind (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))) = e₁)
    (h₂ : (fun c => (e c).bind (![none, some 0, some 1] : Fin 3 → Option (Fin 2))) = e₂)
    (h₃ : (fun c => (e c).bind (![some 0, some 1, none] : Fin 3 → Option (Fin 2))) = e₃)
    (h₄ : (fun c => (e c).bind (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2))) = e₄) :
    PowerSeries.map (pull k g e).toRingHom (twistAssociator k g F) =
      PowerSeries.map (pull k g e₁).toRingHom ((F⁻¹ : (PowerSeries _)ˣ) : PowerSeries _) *
        PowerSeries.map (pull k g e₂).toRingHom
          ((F⁻¹ : (PowerSeries _)ˣ) : PowerSeries _) *
        PowerSeries.map (pull k g e₃).toRingHom (F : PowerSeries _) *
        PowerSeries.map (pull k g e₄).toRingHom (F : PowerSeries _) := by
  subst h₁ h₂ h₃ h₄
  rw [twistAssociator_eq_pull, map_mul, map_mul, map_mul, map_pull_map_pull, map_pull_map_pull,
    map_pull_map_pull, map_pull_map_pull]

variable {k g} in
/-- The twist by the inverse of `F` sends `twistAssociator F` to `1`. -/
theorem twistedAssociator_inv_twistAssociator
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
    twistedAssociator k g F⁻¹ (twistAssociator k g F) = 1 := by
  unfold twistedAssociator twistAssociator
  rw [inv_inv]
  simp only [mul_assoc]
  rw [PowerSeries.map_mul_map_inv_mul, PowerSeries.map_mul_map_inv_mul,
    PowerSeries.map_mul_map_inv_mul, PowerSeries.map_mul_map_inv]

variable {k g} in
/-- The series `twistAssociator F` has constant term `1` when `F` does. -/
theorem coeff_zero_twistAssociator
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (h0 : PowerSeries.coeff 0 (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
        1) :
    PowerSeries.coeff 0 (twistAssociator k g F) = 1 := by
  have h0' : PowerSeries.coeff 0 ((F⁻¹ : (PowerSeries
      (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
      (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0 ⊢
    exact PowerSeries.constantCoeff_inv_of_constantCoeff_eq_one F h0
  have hmap : ∀ (φ : (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →+*
      (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) (x : PowerSeries
      (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)),
      PowerSeries.coeff 0 x = 1 → PowerSeries.constantCoeff (PowerSeries.map φ x) = 1 :=
    fun φ x hx => by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, hx, map_one]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  unfold twistAssociator
  rw [map_mul, map_mul, map_mul, hmap _ _ h0', hmap _ _ h0', hmap _ _ h0, hmap _ _ h0, mul_one,
    mul_one, mul_one]

/-- A cabling map that factors through the counit applied in the factor `j` sends to `1` every
series that this counit sends to `1`. -/
private theorem map_pull_bind_succAbove_eq_one {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (j : Fin (n + 1)) {x : PowerSeries (⨂[k] (_ : Fin (n + 1)), UniversalEnvelopingAlgebra k g)}
    (h : PowerSeries.map (counitAt k g j).toRingHom x = 1) (e : κ → Option (Fin n)) :
    PowerSeries.map (pull k g (fun c => (e c).bind fun a => some (j.succAbove a))).toRingHom x =
      1 := by
  rw [← map_pull_map_pull, ← counitAt_eq_pull, h, map_one]

variable {k g} in
/-- The counit applied in a factor sends `twistAssociator F` to `1` when it does so for `F`. -/
theorem map_counitAt_twistAssociator
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hcounit : ∀ i : Fin 2,
      PowerSeries.map (counitAt k g i).toRingHom (F : PowerSeries _) = 1) (i : Fin 3) :
    PowerSeries.map (counitAt k g i).toRingHom (twistAssociator k g F) = 1 := by
  have hinv : ∀ i : Fin 2, PowerSeries.map (counitAt k g i).toRingHom
      ((F⁻¹ : (PowerSeries _)ˣ) : PowerSeries _) = 1 := fun i => by
    have h := PowerSeries.map_inv_eq_of_map_eq (counitAt k g i).toRingHom (u := F) (v := 1)
      (by rw [hcounit i, Units.val_one])
    rwa [inv_one, Units.val_one] at h
  have key0 : PowerSeries.map
      (pull k g (fun a : Fin 2 => some ((0 : Fin 3).succAbove a))).toRingHom
          (twistAssociator k g F) =
        1 := by
    have s1 := map_pull_bind_succAbove_eq_one k g 0 (hinv 0)
      (fun _ : Fin 2 => some (0 : Fin 1))
    have s3 := map_pull_bind_succAbove_eq_one k g 0 (hcounit 0) ![some (0 : Fin 1), none]
    rw [map_pull_twistAssociator k g _ F
      (e₁ := fun _ => (some (0 : Fin 1)).bind fun a => some ((0 : Fin 2).succAbove a))
      (e₂ := some)
      (e₃ := fun c => (![some (0 : Fin 1), none] c).bind
        fun a => some ((0 : Fin 2).succAbove a))
      (e₄ := some)
      (by decide) (by decide) (by decide) (by decide),
      map_pull_some, map_pull_some, s1, s3, one_mul, mul_one, Units.inv_mul]
  have key1 : PowerSeries.map
      (pull k g (fun a : Fin 2 => some ((1 : Fin 3).succAbove a))).toRingHom
          (twistAssociator k g F) =
        1 := by
    have s2 := map_pull_bind_succAbove_eq_one k g 0 (hinv 0) ![none, some (0 : Fin 1)]
    have s3 := map_pull_bind_succAbove_eq_one k g 1 (hcounit 1) ![some (0 : Fin 1), none]
    rw [map_pull_twistAssociator k g _ F
      (e₁ := some)
      (e₂ := fun c => (![none, some (0 : Fin 1)] c).bind
        fun a => some ((0 : Fin 2).succAbove a))
      (e₃ := fun c => (![some (0 : Fin 1), none] c).bind
        fun a => some ((1 : Fin 2).succAbove a))
      (e₄ := some)
      (by decide) (by decide) (by decide) (by decide),
      map_pull_some, map_pull_some, s2, s3, mul_one, mul_one, Units.inv_mul]
  have key2 : PowerSeries.map
      (pull k g (fun a : Fin 2 => some ((2 : Fin 3).succAbove a))).toRingHom
          (twistAssociator k g F) =
        1 := by
    have s2 := map_pull_bind_succAbove_eq_one k g 1 (hinv 1) ![none, some (0 : Fin 1)]
    have s4 := map_pull_bind_succAbove_eq_one k g 1 (hcounit 1)
      (fun _ : Fin 2 => some (0 : Fin 1))
    rw [map_pull_twistAssociator k g _ F
      (e₁ := some)
      (e₂ := fun c => (![none, some (0 : Fin 1)] c).bind
        fun a => some ((1 : Fin 2).succAbove a))
      (e₃ := some)
      (e₄ := fun _ => (some (0 : Fin 1)).bind fun a => some ((1 : Fin 2).succAbove a))
      (by decide) (by decide) (by decide) (by decide),
      map_pull_some, map_pull_some, s2, s4, mul_one, mul_one, Units.inv_mul]
  have key : ∀ i : Fin 3, PowerSeries.map
      (pull k g (fun a : Fin 2 => some (i.succAbove a))).toRingHom (twistAssociator k g F) = 1 := by
    intro i
    fin_cases i
    · exact key0
    · exact key1
    · exact key2
  exact key i

/-- In a monoid, if conjugating `c` by `a₁ a₂` and by `b₁ b₂` gives the same element, then `c`
commutes with `b₂⁻¹ b₁⁻¹ a₁ a₂`. -/
private theorem commute_of_conj_eq {M : Type*} [Monoid M] {a₁ a₂ a₁' a₂' b₁ b₂ b₁' b₂' c : M}
    (ha₁ : a₁' * a₁ = 1) (ha₂ : a₂' * a₂ = 1) (hb₁ : b₁' * b₁ = 1) (hb₂ : b₂' * b₂ = 1)
    (h : a₁ * a₂ * c * a₂' * a₁' = b₁ * b₂ * c * b₂' * b₁') :
    Commute c (b₂' * b₁' * a₁ * a₂) := by
  have ha₁' : ∀ z, a₁' * (a₁ * z) = z := fun z => by rw [← mul_assoc, ha₁, one_mul]
  have hb₁' : ∀ z, b₁' * (b₁ * z) = z := fun z => by rw [← mul_assoc, hb₁, one_mul]
  have hb₂' : ∀ z, b₂' * (b₂ * z) = z := fun z => by rw [← mul_assoc, hb₂, one_mul]
  have e : b₂' * b₁' * a₁ * a₂ * c = c * (b₂' * b₁' * a₁ * a₂) := by
    calc b₂' * b₁' * a₁ * a₂ * c
        = b₂' * b₁' * (a₁ * a₂ * c * a₂' * a₁') * a₁ * a₂ := by
          simp only [mul_assoc]
          rw [ha₁' a₂, ha₂, mul_one]
      _ = b₂' * b₁' * (b₁ * b₂ * c * b₂' * b₁') * a₁ * a₂ := by rw [h]
      _ = c * (b₂' * b₁' * a₁ * a₂) := by
          simp only [mul_assoc]
          rw [hb₁', hb₂']
  exact e.symm

/-- If the coproduct `x ↦ F Δ(x) F⁻¹` is coassociative on `g`, that is if
`F₁₂ (Δ ⊗ id)(F) Δ⁽³⁾(x) (Δ ⊗ id)(F)⁻¹ F₁₂⁻¹ = F₂₃ (id ⊗ Δ)(F) Δ⁽³⁾(x) (id ⊗ Δ)(F)⁻¹ F₂₃⁻¹`
for all `x` in `g`, then `twistAssociator F` has invariant coefficients. -/
theorem coeff_twistAssociator_mem_invariants
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (h : ∀ x : g,
      PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (F : PowerSeries _) *
          PowerSeries.map (comulAt k g 0).toRingHom (F : PowerSeries _) *
          PowerSeries.C (diag k g 3 x) *
          PowerSeries.map (comulAt k g 0).toRingHom
            ((F⁻¹ : (PowerSeries _)ˣ) : PowerSeries _) *
          PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom
            ((F⁻¹ : (PowerSeries _)ˣ) : PowerSeries _) =
        PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (F : PowerSeries _) *
          PowerSeries.map (comulAt k g 1).toRingHom (F : PowerSeries _) *
          PowerSeries.C (diag k g 3 x) *
          PowerSeries.map (comulAt k g 1).toRingHom
            ((F⁻¹ : (PowerSeries _)ˣ) : PowerSeries _) *
          PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom
            ((F⁻¹ : (PowerSeries _)ˣ) : PowerSeries _))
    (n : ℕ) : PowerSeries.coeff n (twistAssociator k g F) ∈ invariants k g 3 := by
  rw [invariants, Subalgebra.mem_centralizer_iff]
  rintro _ ⟨x, rfl⟩
  have hc : Commute (PowerSeries.C (diag k g 3 x)) (twistAssociator k g F) :=
    commute_of_conj_eq (PowerSeries.map_inv_mul_map _ F) (PowerSeries.map_inv_mul_map _ F)
      (PowerSeries.map_inv_mul_map _ F) (PowerSeries.map_inv_mul_map _ F) (h x)
  exact (PowerSeries.commute_C_iff_forall_coeff.mp hc n).eq

/-- The pentagon relation of `twistAssociator F`, for series of the fourth tensor power in place
of the images of `F`, of its inverse and of `twistAssociator F` under the cabling maps: the
relation follows from the expansions of the five images of `twistAssociator F`, from three
commutation relations and from
the cancellation of the images of `F` and of its inverse under one cabling map. -/
private theorem pentagon_of_twistAssociator_expansions {M : Type*} [Monoid M]
    (a b : (Fin 4 → Option (Fin 2)) → M) (q : (Fin 4 → Option (Fin 3)) → M)
    (hA : q ![none, some 0, some 1, some 2] =
      b ![none, some 0, some 1, some 1] * b ![none, none, some 0, some 1] *
        a ![none, some 0, some 1, none] * a ![none, some 0, some 0, some 1])
    (hB : q ![some 0, some 1, some 1, some 2] =
      b ![some 0, some 1, some 1, some 1] * b ![none, some 0, some 0, some 1] *
        a ![some 0, some 1, some 1, none] * a ![some 0, some 0, some 0, some 1])
    (hC : q ![some 0, some 1, some 2, none] =
      b ![some 0, some 1, some 1, none] * b ![none, some 0, some 1, none] *
        a ![some 0, some 1, none, none] * a ![some 0, some 0, some 1, none])
    (hD : q ![some 0, some 1, some 2, some 2] =
      b ![some 0, some 1, some 1, some 1] * b ![none, some 0, some 1, some 1] *
        a ![some 0, some 1, none, none] * a ![some 0, some 0, some 1, some 1])
    (hE : q ![some 0, some 0, some 1, some 2] =
      b ![some 0, some 0, some 1, some 1] * b ![none, none, some 0, some 1] *
        a ![some 0, some 0, some 1, none] * a ![some 0, some 0, some 0, some 1])
    (c1 : Commute (q ![none, some 0, some 1, some 2]) (b ![some 0, some 1, some 1, some 1]))
    (c2 : Commute (a ![some 0, some 0, some 0, some 1]) (q ![some 0, some 1, some 2, none]))
    (c3 : Commute (a ![some 0, some 1, none, none]) (b ![none, none, some 0, some 1]))
    (hab : ∀ e z, a e * (b e * z) = z) :
    q ![none, some 0, some 1, some 2] * q ![some 0, some 1, some 1, some 2] *
        q ![some 0, some 1, some 2, none] =
      q ![some 0, some 1, some 2, some 2] * q ![some 0, some 0, some 1, some 2] := by
  have hL : q ![none, some 0, some 1, some 2] * q ![some 0, some 1, some 1, some 2] *
        q ![some 0, some 1, some 2, none] =
      b ![some 0, some 1, some 1, some 1] * (b ![none, some 0, some 1, some 1] *
        (b ![none, none, some 0, some 1] * (a ![some 0, some 1, none, none] *
          (a ![some 0, some 0, some 1, none] * a ![some 0, some 0, some 0, some 1])))) := by
    rw [hB]
    simp only [mul_assoc]
    rw [c1.left_comm, c2.eq, hA, hC]
    simp only [mul_assoc]
    rw [hab, hab, hab]
  have hR : q ![some 0, some 1, some 2, some 2] * q ![some 0, some 0, some 1, some 2] =
      b ![some 0, some 1, some 1, some 1] * (b ![none, some 0, some 1, some 1] *
        (b ![none, none, some 0, some 1] * (a ![some 0, some 1, none, none] *
          (a ![some 0, some 0, some 1, none] * a ![some 0, some 0, some 0, some 1])))) := by
    rw [hD, hE]
    simp only [mul_assoc]
    rw [hab, c3.left_comm]
  rw [hL, hR]

variable {k g} in
/-- A series `twistAssociator F` with invariant coefficients satisfies the pentagon relation. -/
theorem pentagon_twistAssociator
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hinv : ∀ n, PowerSeries.coeff n (twistAssociator k g F) ∈ invariants k g 3) :
    PowerSeries.map (legs k g (Fin.succEmb 3)).toRingHom (twistAssociator k g F) *
        PowerSeries.map (comulAt k g 1).toRingHom (twistAssociator k g F) *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (twistAssociator k g F) =
      PowerSeries.map (comulAt k g 2).toRingHom (twistAssociator k g F) *
        PowerSeries.map (comulAt k g 0).toRingHom (twistAssociator k g F) := by
  rw [legs_succEmb_three, comulAt_one_three, legs_castSuccEmb_three, comulAt_two_three,
    comulAt_zero_three]
  exact pentagon_of_twistAssociator_expansions
    (fun e => PowerSeries.map (pull k g e).toRingHom (F : PowerSeries _))
    (fun e => PowerSeries.map (pull k g e).toRingHom
      ((F⁻¹ : (PowerSeries _)ˣ) : PowerSeries _))
    (fun e => PowerSeries.map (pull k g e).toRingHom (twistAssociator k g F))
    (map_pull_twistAssociator k g _ F (by decide) (by decide) (by decide) (by decide))
    (map_pull_twistAssociator k g _ F (by decide) (by decide) (by decide) (by decide))
    (map_pull_twistAssociator k g _ F (by decide) (by decide) (by decide) (by decide))
    (map_pull_twistAssociator k g _ F (by decide) (by decide) (by decide) (by decide))
    (map_pull_twistAssociator k g _ F (by decide) (by decide) (by decide) (by decide))
    (commute_map_pull_map_pull_of_fibre k g _ _ (1 : Fin 2) (by decide) _ hinv).symm
    (commute_map_pull_map_pull_of_fibre k g _ _ (0 : Fin 2) (by decide) _ hinv)
    (commute_map_pull_map_pull_of_disjoint k g _ _ (by decide) _ _)
    (fun e z => PowerSeries.map_mul_map_inv_mul (pull k g e).toRingHom F z)


/-- The exchange of the two factors of the tensor square is a cabling map. -/
theorem tensorPowerMap_swap_two :
    tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) =
      pull k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) :=
  (pull_fin k g _).symm

/-- A cabling map along a map defined everywhere sends the diagonal element of `x` to the
diagonal element of `x`. -/
theorem pull_diag {m n : ℕ} (e : Fin n → Option (Fin m)) (he : ∀ a, e a ≠ none) (x : g) :
    pull k g e (diag k g m x) = diag k g n x := by
  have h : Finset.univ.filter (fun a => e a ≠ none) = Finset.univ :=
    Finset.filter_true_of_mem fun a _ => he a
  change pull k g e (legSumOn k g (Fin m) Finset.univ x) = legSumOn k g (Fin n) Finset.univ x
  rw [pull_legSumOn_univ, h, legSumOn_apply]

/-- The image of `twistBraiding F R` under a cabling map. -/
theorem map_pull_twistBraiding {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ → Option (Fin 2))
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) (R : PowerSeries
        (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) {e' : κ → Option (Fin 2)}
    (h : (fun c => (e c).bind (![some 1, some 0] : Fin 2 → Option (Fin 2))) = e') :
    PowerSeries.map (pull k g e).toRingHom (twistBraiding k g F R) =
      PowerSeries.map (pull k g e').toRingHom ((F⁻¹ : (PowerSeries _)ˣ) : PowerSeries _) *
        PowerSeries.map (pull k g e).toRingHom R *
        PowerSeries.map (pull k g e).toRingHom (F : PowerSeries _) := by
  subst h
  unfold twistBraiding
  rw [tensorPowerMap_swap_two, map_mul, map_mul, map_pull_map_pull]

/-- In a monoid, if `r` intertwines the conjugate of `c` by `a` with its conjugate by `b`, then
`c` commutes with `b⁻¹ r a`. -/
private theorem commute_of_intertwine {M : Type*} [Monoid M] {a a' b b' r c : M}
    (ha : a' * a = 1) (hb : b' * b = 1) (h : r * (a * c * a') = b * c * b' * r) :
    Commute c (b' * r * a) := by
  have hb' : ∀ z, b' * (b * z) = z := fun z => by rw [← mul_assoc, hb, one_mul]
  have e : b' * r * a * c = c * (b' * r * a) := by
    calc b' * r * a * c = b' * (r * (a * c * a')) * a := by
          simp only [mul_assoc]
          rw [ha, mul_one]
      _ = b' * (b * c * b' * r) * a := by rw [h]
      _ = c * (b' * r * a) := by
          simp only [mul_assoc]
          rw [hb']
  exact e.symm

/-- If `R Δ_F(x) = Δ_F^{op}(x) R` for all `x` in `g`, where `Δ_F(x) = F Δ(x) F⁻¹`, then
`twistBraiding F R = F₂₁⁻¹ R F` has invariant coefficients. -/
theorem coeff_twistBraiding_mem_invariants
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) (R : PowerSeries
    (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))
    (h1 : ∀ x : g,
      R * ((F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          PowerSeries.C (diag k g 2 x) *
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) =
        PowerSeries.map (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
            (F : PowerSeries _) * PowerSeries.C (diag k g 2 x) *
          PowerSeries.map (tensorPowerMap k g (![some 1, some 0] : Fin 2 →
              Option (Fin 2))).toRingHom
            ((F⁻¹ : (PowerSeries _)ˣ) : PowerSeries _) * R)
    (n : ℕ) : PowerSeries.coeff n (twistBraiding k g F R) ∈ invariants k g 2 := by
  rw [invariants, Subalgebra.mem_centralizer_iff]
  rintro _ ⟨x, rfl⟩
  have hc : Commute (PowerSeries.C (diag k g 2 x)) (twistBraiding k g F R) :=
    commute_of_intertwine (Units.inv_mul F) (PowerSeries.map_inv_mul_map _ F) (h1 x)
  exact (PowerSeries.commute_C_iff_forall_coeff.mp hc n).eq

/-- The hexagon relation for `twistAssociator F` and `twistBraiding F R`, for elements of a
monoid in place of the cabled copies of `F`, of its inverse, of `R`, of `twistBraiding F R` and
of `twistAssociator F`. -/
private theorem hexagon_of_twistAssociator_expansions {M : Type*} [Monoid M]
    (a b r ρ : (Fin 3 → Option (Fin 2)) → M) (q : (Fin 3 → Option (Fin 3)) → M)
    (hq231 : q ![some 2, some 0, some 1] =
      b ![some 1, some 0, some 1] * b ![some 1, none, some 0] * a ![none, some 0, some 1] *
        a ![some 1, some 0, some 0])
    (hq213 : q ![some 1, some 0, some 2] =
      b ![some 1, some 0, some 1] * b ![some 0, none, some 1] * a ![some 1, some 0, none] *
        a ![some 0, some 0, some 1])
    (hq123 : q ![some 0, some 1, some 2] =
      b ![some 0, some 1, some 1] * b ![none, some 0, some 1] * a ![some 0, some 1, none] *
        a ![some 0, some 0, some 1])
    (hρ1 : ρ ![some 0, some 1, some 1] =
      b ![some 1, some 0, some 0] * r ![some 0, some 1, some 1] * a ![some 0, some 1, some 1])
    (hρ2 : ρ ![some 0, none, some 1] =
      b ![some 1, none, some 0] * r ![some 0, none, some 1] * a ![some 0, none, some 1])
    (hρ3 : ρ ![some 0, some 1, none] =
      b ![some 1, some 0, none] * r ![some 0, some 1, none] * a ![some 0, some 1, none])
    (h3 : a ![none, some 0, some 1] * r ![some 0, some 1, some 1] * b ![none, some 0, some 1] =
      r ![some 0, none, some 1] * r ![some 0, some 1, none])
    (c1 : Commute (ρ ![some 0, none, some 1]) (b ![some 1, some 0, some 1]))
    (c2 : Commute (ρ ![some 0, some 1, none]) (a ![some 0, some 0, some 1]))
    (hab : ∀ e z, a e * (b e * z) = z) :
    q ![some 2, some 0, some 1] * ρ ![some 0, some 1, some 1] * q ![some 0, some 1, some 2] =
      ρ ![some 0, none, some 1] * q ![some 1, some 0, some 2] * ρ ![some 0, some 1, none] := by
  have h3' : ∀ z, a ![none, some 0, some 1] * (r ![some 0, some 1, some 1] *
      (b ![none, some 0, some 1] * z)) =
      r ![some 0, none, some 1] * (r ![some 0, some 1, none] * z) := fun z => by
    have := congrArg (· * z) h3
    simpa only [mul_assoc] using this
  have hL : q ![some 2, some 0, some 1] * ρ ![some 0, some 1, some 1] *
        q ![some 0, some 1, some 2] =
      b ![some 1, some 0, some 1] * (b ![some 1, none, some 0] * (r ![some 0, none, some 1] *
        (r ![some 0, some 1, none] * (a ![some 0, some 1, none] *
          a ![some 0, some 0, some 1])))) := by
    rw [hq231, hρ1, hq123]
    simp only [mul_assoc]
    rw [hab, hab, h3']
  have hR : ρ ![some 0, none, some 1] * q ![some 1, some 0, some 2] *
        ρ ![some 0, some 1, none] =
      b ![some 1, some 0, some 1] * (b ![some 1, none, some 0] * (r ![some 0, none, some 1] *
        (r ![some 0, some 1, none] * (a ![some 0, some 1, none] *
          a ![some 0, some 0, some 1])))) := by
    rw [hq213]
    simp only [mul_assoc]
    rw [c1.left_comm, ← c2.eq, hρ2, hρ3]
    simp only [mul_assoc]
    rw [hab, hab]
  rw [hL, hR]

variable {k g} in
/-- **The hexagon relation for a twisted R-matrix.**  If `twistBraiding F R` has invariant
coefficients and `F₂₃ (id ⊗ Δ)(R) F₂₃⁻¹ = R₁₃ R₁₂`, then `Φ = twistAssociator F` and
`R' = twistBraiding F R` satisfy `Φ^{231} · (id ⊗ Δ)(R') · Φ = R'₁₃ · Φ^{213} · R'₁₂`. -/
theorem hexagon_twistAssociator
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    {R : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    (hinv : ∀ n, PowerSeries.coeff n (twistBraiding k g F R) ∈ invariants k g 2)
    (h3 : PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (F : PowerSeries _) *
          PowerSeries.map (comulAt k g 1).toRingHom R *
          PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom
            ((F⁻¹ : (PowerSeries _)ˣ) : PowerSeries _) =
        PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom R *
          PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom R) :
    PowerSeries.map
          (tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom
          (twistAssociator k g F) *
        PowerSeries.map (comulAt k g 1).toRingHom (twistBraiding k g F R) * twistAssociator k g F =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (twistBraiding k g F R) *
        PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom
          (twistAssociator k g F) *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (twistBraiding k g F R) := by
  have hinv : ∀ n, PowerSeries.coeff n (twistBraiding k g F R) ∈ invariantsOn k g (Fin 2) := hinv
  have hid : twistAssociator k g F = PowerSeries.map
      (pull k g (![some 0, some 1, some 2] : Fin 3 → Option (Fin 3))).toRingHom
      (twistAssociator k g F) := by
    rw [show (![some 0, some 1, some 2] : Fin 3 → Option (Fin 3)) = some from by decide,
      map_pull_some]
  rw [legs_succEmb_two, comulAt_one_two, legs_succAboveEmb_one_two, legs_castSuccEmb_two] at h3
  rw [comulAt_one_two, legs_succAboveEmb_one_two, legs_castSuccEmb_two, ← pull_fin, ← pull_fin]
  nth_rewrite 2 [hid]
  exact hexagon_of_twistAssociator_expansions
    (fun e => PowerSeries.map (pull k g e).toRingHom (F : PowerSeries _))
    (fun e => PowerSeries.map (pull k g e).toRingHom
      ((F⁻¹ : (PowerSeries _)ˣ) : PowerSeries _))
    (fun e => PowerSeries.map (pull k g e).toRingHom R)
    (fun e => PowerSeries.map (pull k g e).toRingHom (twistBraiding k g F R))
    (fun e => PowerSeries.map (pull k g e).toRingHom (twistAssociator k g F))
    (map_pull_twistAssociator k g _ F (by decide) (by decide) (by decide) (by decide))
    (map_pull_twistAssociator k g _ F (by decide) (by decide) (by decide) (by decide))
    (map_pull_twistAssociator k g _ F (by decide) (by decide) (by decide) (by decide))
    (map_pull_twistBraiding k g _ F R (by decide))
    (map_pull_twistBraiding k g _ F R (by decide))
    (map_pull_twistBraiding k g _ F R (by decide))
    h3
    (commute_map_pull_map_pull_of_fibre k g _ _ (1 : Fin 2) (by decide) _ hinv).symm
    (commute_map_pull_map_pull_of_fibre k g _ _ (0 : Fin 2) (by decide) _ hinv).symm
    (fun e z => PowerSeries.map_mul_map_inv_mul (pull k g e).toRingHom F z)

/-- The exchange of the two factors, applied twice, is the identity on series. -/
theorem map_swap_map_swap (x : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) :
    PowerSeries.map (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
        (PowerSeries.map (tensorPowerMap k g (![some 1, some 0] : Fin 2 →
            Option (Fin 2))).toRingHom x) = x := by
  rw [tensorPowerMap_swap_two, map_pull_map_pull,
    show (fun c => ((![some 1, some 0] : Fin 2 → Option (Fin 2)) c).bind
      (![some 1, some 0] : Fin 2 → Option (Fin 2))) = some from by decide, map_pull_some]

/-- In a monoid, if `a y a⁻¹ = p q` then `a y⁻¹ a⁻¹ = q⁻¹ p⁻¹`. -/
private theorem inv_conj_eq {M : Type*} [Monoid M] {a b y y' p p' q q' : M} (hab : a * b = 1)
    (hba : b * a = 1) (hy : y * y' = 1) (hp' : p' * p = 1) (hq' : q' * q = 1)
    (h : a * y * b = p * q) : a * y' * b = q' * p' := by
  have e1 : q' * p' * (p * q) = 1 := by rw [mul_assoc, ← mul_assoc p', hp', one_mul, hq']
  have e2 : a * y * b * (a * y' * b) = 1 := by
    simp only [mul_assoc]
    rw [← mul_assoc b, hba, one_mul, ← mul_assoc y, hy, one_mul, hab]
  calc a * y' * b = q' * p' * (p * q) * (a * y' * b) := by rw [e1, one_mul]
    _ = q' * p' * (a * y * b * (a * y' * b)) := by rw [← h, mul_assoc]
    _ = q' * p' := by rw [e2, mul_one]

/-- If the invertible series `R` satisfies `F₁₂ (Δ ⊗ id)(R) F₁₂⁻¹ = R₁₃ R₂₃`, then
`R' = (R^{21})⁻¹` satisfies `F₂₃ (id ⊗ Δ)(R') F₂₃⁻¹ = R'₁₃ R'₁₂`. -/
theorem comul_snd_map_swap_inv (F R : (PowerSeries
    (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (h2 : PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (F : PowerSeries _) *
          PowerSeries.map (comulAt k g 0).toRingHom (R : PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom
            ((F⁻¹ : (PowerSeries _)ˣ) : PowerSeries _) =
        PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (R : PowerSeries
            (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (R : PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) :
    PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (F : PowerSeries _) *
        PowerSeries.map (comulAt k g 1).toRingHom
          (PowerSeries.map (tensorPowerMap k g (![some 1, some 0] : Fin 2 →
              Option (Fin 2))).toRingHom
            ((R⁻¹ : (PowerSeries _)ˣ) : PowerSeries _)) *
        PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom
          ((F⁻¹ : (PowerSeries _)ˣ) : PowerSeries _) =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom
          (PowerSeries.map (tensorPowerMap k g (![some 1, some 0] : Fin 2 →
              Option (Fin 2))).toRingHom
            ((R⁻¹ : (PowerSeries _)ˣ) : PowerSeries _)) *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom
          (PowerSeries.map (tensorPowerMap k g (![some 1, some 0] : Fin 2 →
              Option (Fin 2))).toRingHom
            ((R⁻¹ : (PowerSeries _)ˣ) : PowerSeries _)) := by
  rw [legs_castSuccEmb_two, comulAt_zero_two, legs_succAboveEmb_one_two, legs_succEmb_two] at h2
  have e := congrArg (PowerSeries.map
    (pull k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom) h2
  simp only [map_mul, map_pull_map_pull] at e
  rw [legs_succEmb_two, comulAt_one_two, legs_succAboveEmb_one_two, legs_castSuccEmb_two,
    tensorPowerMap_swap_two]
  simp only [map_pull_map_pull]
  exact inv_conj_eq (PowerSeries.map_mul_map_inv _ F) (PowerSeries.map_inv_mul_map _ F)
    (PowerSeries.map_mul_map_inv _ R) (PowerSeries.map_inv_mul_map _ R)
    (PowerSeries.map_inv_mul_map _ R) e

/-- The series `twistBraiding F ((R^{21})⁻¹)` is a right inverse of the flip of
`twistBraiding F R`. -/
theorem map_swap_twistBraiding_mul (F R : (PowerSeries
    (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
    PowerSeries.map (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
          (twistBraiding k g F (R : PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) *
        twistBraiding k g F
          (PowerSeries.map (tensorPowerMap k g (![some 1, some 0] : Fin 2 →
              Option (Fin 2))).toRingHom
            ((R⁻¹ : (PowerSeries _)ˣ) : PowerSeries _)) = 1 := by
  unfold twistBraiding
  simp only [map_mul, map_swap_map_swap, mul_assoc]
  rw [PowerSeries.map_mul_map_inv_mul, PowerSeries.map_mul_map_inv_mul, Units.inv_mul]

/-- The series `twistBraiding F ((R^{21})⁻¹)` is a left inverse of the flip of
`twistBraiding F R`. -/
theorem twistBraiding_mul_map_swap (F R : (PowerSeries
    (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
    twistBraiding k g F
          (PowerSeries.map (tensorPowerMap k g (![some 1, some 0] : Fin 2 →
              Option (Fin 2))).toRingHom
            ((R⁻¹ : (PowerSeries _)ˣ) : PowerSeries _)) *
        PowerSeries.map (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
          (twistBraiding k g F (R : PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) = 1 := by
  unfold twistBraiding
  simp only [map_mul, map_swap_map_swap, mul_assoc]
  rw [Units.mul_inv_cancel_left, PowerSeries.map_inv_mul_map_mul, PowerSeries.map_inv_mul_map]

variable {k g} in
/-- For an invertible series `J` with invariant coefficients, the series
`twistAssociator (F J)` is the twist of `twistAssociator F` by `J`. -/
theorem twistAssociator_mul
    (F J : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hJ : ∀ d, PowerSeries.coeff d
      (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈ invariants k g 2) :
    twistAssociator k g (F * J) = twistedAssociator k g J (twistAssociator k g F) := by
  have c1 : Commute
      (PowerSeries.map (pull k g (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))).toRingHom
        ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
      (PowerSeries.map (pull k g (![none, some 0, some 1] : Fin 3 → Option (Fin 2))).toRingHom
        ((J⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) :=
    commute_map_pull_map_pull_of_fibre k g _ _ (1 : Fin 2) (by decide) _
      (coeff_inv_mem_invariantsOn k g hJ)
  have c1' : Commute
      (PowerSeries.map (pull k g (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))).toRingHom
        ((J⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
      (PowerSeries.map (pull k g (![none, some 0, some 1] : Fin 3 → Option (Fin 2))).toRingHom
        ((J⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) :=
    commute_map_pull_map_pull_of_fibre k g _ _ (1 : Fin 2) (by decide) _
      (coeff_inv_mem_invariantsOn k g hJ)
  have c2 : Commute
      (PowerSeries.map (pull k g (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2))).toRingHom
        (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
      (PowerSeries.map (pull k g (![some 0, some 1, none] : Fin 3 → Option (Fin 2))).toRingHom
        (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) :=
    commute_map_pull_map_pull_of_fibre k g _ _ (0 : Fin 2) (by decide) _ hJ
  have c2' : Commute
      (PowerSeries.map (pull k g (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2))).toRingHom
        (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
      (PowerSeries.map (pull k g (![some 0, some 1, none] : Fin 3 → Option (Fin 2))).toRingHom
        (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) :=
    commute_map_pull_map_pull_of_fibre k g _ _ (0 : Fin 2) (by decide) _ hJ
  unfold twistAssociator twistedAssociator
  rw [legs_succEmb_two, comulAt_one_two, comulAt_zero_two, legs_castSuccEmb_two, mul_inv_rev,
    Units.val_mul, Units.val_mul, map_mul, map_mul, map_mul, map_mul]
  simp only [mul_assoc]
  rw [c1.left_comm, c1'.left_comm, c2.symm.left_comm, c2'.symm.eq]

variable {k g} in
/-- The series `twistBraiding (F J) R` is `J₂₁⁻¹ · twistBraiding F R · J`. -/
theorem twistBraiding_mul
    (F J : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (𝓡 : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) :
    twistBraiding k g (F * J) 𝓡 =
      PowerSeries.map (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
          ((J⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        twistBraiding k g F 𝓡 *
        (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
  unfold twistBraiding
  rw [mul_inv_rev, Units.val_mul, Units.val_mul, map_mul]
  simp only [mul_assoc]

end UniversalEnvelopingAlgebra
