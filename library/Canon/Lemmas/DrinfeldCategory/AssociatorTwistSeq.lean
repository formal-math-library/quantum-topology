import Canon.Lemmas.Lie.Cabling.Pull
import Canon.Lemmas.Lie.LegPair
import Canon.Lemmas.PowerSeries.EqBelow

/-!
# The twists relating two series of the third tensor power of `U(g)`

For two series `Φ`, `Φ'` with coefficients in the third tensor power of the universal enveloping
algebra `U(g)` and an operator `P` from the third tensor power to the tensor square, the
invertible series `twistSeq P Φ Φ' n` of the tensor square are defined by recursion on `n`: each
is obtained from the preceding one by multiplication with `1 + f ℏ ^ (n + 1)`, where `f` is the
value of `P` at the first coefficient in which `Φ'` and the twist of `Φ` may still differ.  They
converge, coefficient by coefficient, to the series `twistBetween P Φ Φ'`.  When `P` solves the
coboundary equation and `Φ`, `Φ'` are associators, this is a twist that carries `Φ` to `Φ'`.

## Main definitions and results

* `LieAlgebra.twistSeq`, `LieAlgebra.twistBetween`: the twists, degree by degree, and their limit.
* `LieAlgebra.twistSeq_eqBelow`, `LieAlgebra.twistBetween_eqBelow`: the twist of index `n` is not
  changed below degree `n + 1` by the later steps, nor by the passage to the limit.
* `LieAlgebra.map_mapTensorPower_twistedAssociator`, `LieAlgebra.map_twistSeq`,
  `LieAlgebra.map_twistBetween`: twisting and the twists commute with the maps induced by a
  homomorphism of Lie algebras.
-/

open scoped TensorProduct

namespace LieAlgebra

universe u v

open UniversalEnvelopingAlgebra

section Twist

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

/-- The twists relating two series `Φ`, `Φ'` of the third tensor power of `U(g)`, degree by
degree, for an operator `P` from the third tensor power to the tensor square: the twist of index
`0` is `1`, and the twist of index `n + 1` is `(1 + f ℏ ^ (n + 1)) * F` for the twist `F` of
index `n` and the value `f` of `P` at the coefficient of `ℏ ^ (n + 1)` of
`Φ' - twistedAssociator F Φ`. -/
noncomputable def twistSeq
    (P : (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) →
      ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)
    (Φ Φ' : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    ℕ → (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ
  | 0 => 1
  | n + 1 =>
    PowerSeries.oneAddMonomial n
      (P (PowerSeries.coeff (n + 1)
        (Φ' - UniversalEnvelopingAlgebra.twistedAssociator k g (twistSeq P Φ Φ' n)⁻¹ Φ))) *
        twistSeq P Φ Φ' n

/-- The twist relating two series `Φ`, `Φ'` of the third tensor power of `U(g)`, for an operator
`P` from the third tensor power to the tensor square: the series whose coefficient of `ℏ ^ d` is
that of the twist of index `d` of `twistSeq`. -/
noncomputable def twistBetween
    (P : (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) →
      ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)
    (Φ Φ' : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
      simp [twistSeq]) :
    IsUnit (PowerSeries.mk fun d => PowerSeries.coeff d
      (twistSeq k g P Φ Φ' d :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))).unit

variable {k g}

/-- The twists of `twistSeq` of index `n` and of larger index agree below degree `n + 1`. -/
theorem twistSeq_eqBelow
    (P : (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) →
      ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)
    (Φ Φ' : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) {m n : ℕ}
    (h : n ≤ m) :
    PowerSeries.EqBelow (n + 1)
      (twistSeq k g P Φ Φ' m : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))
      (twistSeq k g P Φ Φ' n :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
  induction m, h using Nat.le_induction with
  | base => exact PowerSeries.EqBelow.refl _ _
  | succ m hnm ih =>
    have h1 : PowerSeries.EqBelow (n + 1)
        ((PowerSeries.oneAddMonomial m (P (PowerSeries.coeff (m + 1)
          (Φ' - UniversalEnvelopingAlgebra.twistedAssociator k g (twistSeq k g P Φ Φ' m)⁻¹ Φ))) :
            (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) 1 :=
      (PowerSeries.eqBelow_oneAddMonomial m _).mono (Nat.succ_le_succ hnm)
    have h2 := h1.mul ih
    rw [one_mul] at h2
    exact h2

/-- The underlying series of `twistBetween`: its coefficient of `ℏ ^ d` is that of the twist of
index `d`. -/
private theorem val_twistBetween
    (P : (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) →
      ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)
    (Φ Φ' : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    ((twistBetween k g P Φ Φ' :
      (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
      PowerSeries.mk fun d => PowerSeries.coeff d
        (twistSeq k g P Φ Φ' d :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) :=
  IsUnit.unit_spec _

/-- The series `twistBetween` agrees with the twist of index `n` of `twistSeq` below degree
`n + 1`. -/
theorem twistBetween_eqBelow
    (P : (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) →
      ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)
    (Φ Φ' : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) (n : ℕ) :
    PowerSeries.EqBelow (n + 1)
      (twistBetween k g P Φ Φ' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))
      (twistSeq k g P Φ Φ' n :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
  rw [val_twistBetween]
  exact PowerSeries.eqBelow_mk_of_forall_eqBelow_succ
    (fun d => (twistSeq k g P Φ Φ' d :
      PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
    (fun d => twistSeq_eqBelow P Φ Φ' (Nat.le_succ d)) n

end Twist

section Natural

variable {k : Type u} [CommRing k] {g g' : Type u} [LieRing g] [LieAlgebra k g]
  [LieRing g'] [LieAlgebra k g']

/-- The maps induced on series by a homomorphism of Lie algebras commute with the cabling maps
between tensor powers indexed by `Fin m` and `Fin n`. -/
private theorem map_mapTensorPower_map_pull (φ : g →ₗ⁅k⁆ g') {m n : ℕ} (f : Fin n → Option (Fin m))
    (x : PowerSeries (⨂[k] (_ : Fin m), UniversalEnvelopingAlgebra k g)) :
    PowerSeries.map (mapTensorPower k φ n).toRingHom
        (PowerSeries.map (pull k g f).toRingHom x) =
      PowerSeries.map (pull k g' f).toRingHom
        (PowerSeries.map (mapTensorPower k φ m).toRingHom x) := by
  refine PowerSeries.ext fun d => ?_
  simp only [PowerSeries.coeff_map]
  exact mapOn_pull k φ f (PowerSeries.coeff d x)

/-- Twisting commutes with a homomorphism of Lie algebras. -/
theorem map_mapTensorPower_twistedAssociator (φ : g →ₗ⁅k⁆ g')
    {F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ}
    {F' : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g'))ˣ}
    (h : PowerSeries.map (mapTensorPower k φ 2).toRingHom
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = F')
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    PowerSeries.map (mapTensorPower k φ 3).toRingHom
        (UniversalEnvelopingAlgebra.twistedAssociator k g F⁻¹ Φ) =
      UniversalEnvelopingAlgebra.twistedAssociator k g' F'⁻¹
        (PowerSeries.map (mapTensorPower k φ 3).toRingHom Φ) := by
  have hinv := PowerSeries.map_inv_eq_of_map_eq (mapTensorPower k φ 2).toRingHom h
  unfold UniversalEnvelopingAlgebra.twistedAssociator
  simp only [inv_inv]
  rw [legs_succEmb_two, comulAt_one_two, comulAt_zero_two, legs_castSuccEmb_two,
    legs_succEmb_two, comulAt_one_two, comulAt_zero_two, legs_castSuccEmb_two]
  simp only [map_mul]
  rw [map_mapTensorPower_map_pull, map_mapTensorPower_map_pull, map_mapTensorPower_map_pull,
    map_mapTensorPower_map_pull, h, hinv]

/-- The twists of `twistSeq` commute with a homomorphism of Lie algebras, for operators that
commute with it. -/
theorem map_twistSeq (φ : g →ₗ⁅k⁆ g')
    {P : (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) →
      ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g}
    {P' : (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g') →
      ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g'}
    (hPP' : ∀ ψ, mapTensorPower k φ 2 (P ψ) = P' (mapTensorPower k φ 3 ψ))
    (Φ Φ' : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) (n : ℕ) :
    PowerSeries.map (mapTensorPower k φ 2).toRingHom
        (twistSeq k g P Φ Φ' n : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
      (twistSeq k g' P' (PowerSeries.map (mapTensorPower k φ 3).toRingHom Φ)
        (PowerSeries.map (mapTensorPower k φ 3).toRingHom Φ') n :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g')) := by
  induction n with
  | zero =>
    show PowerSeries.map (mapTensorPower k φ 2).toRingHom
      ((1 : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
      ((1 : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g'))ˣ) :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g'))
    rw [Units.val_one, Units.val_one, map_one]
  | succ n ih =>
    have hf : mapTensorPower k φ 2 (P (PowerSeries.coeff (n + 1)
        (Φ' - UniversalEnvelopingAlgebra.twistedAssociator k g (twistSeq k g P Φ Φ' n)⁻¹ Φ))) =
        P' (PowerSeries.coeff (n + 1)
          (PowerSeries.map (mapTensorPower k φ 3).toRingHom Φ' -
            UniversalEnvelopingAlgebra.twistedAssociator k g'
              (twistSeq k g' P' (PowerSeries.map (mapTensorPower k φ 3).toRingHom Φ)
                (PowerSeries.map (mapTensorPower k φ 3).toRingHom Φ') n)⁻¹
              (PowerSeries.map (mapTensorPower k φ 3).toRingHom Φ))) := by
      rw [hPP', ← map_mapTensorPower_twistedAssociator φ ih Φ, ← map_sub, PowerSeries.coeff_map]
      rfl
    show PowerSeries.map (mapTensorPower k φ 2).toRingHom
      ((PowerSeries.oneAddMonomial n (P (PowerSeries.coeff (n + 1)
          (Φ' - UniversalEnvelopingAlgebra.twistedAssociator k g (twistSeq k g P Φ Φ' n)⁻¹ Φ))) *
        twistSeq k g P Φ Φ' n :
          (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = _
    rw [Units.val_mul, map_mul, ih, PowerSeries.map_oneAddMonomial]
    show _ = ((PowerSeries.oneAddMonomial n _ * twistSeq k g' P' _ _ n :
        (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g'))ˣ) :
      PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g'))
    rw [Units.val_mul]
    exact congrArg (fun f => ((PowerSeries.oneAddMonomial n f :
      (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g'))ˣ) :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g')) *
      (twistSeq k g' P' (PowerSeries.map (mapTensorPower k φ 3).toRingHom Φ)
        (PowerSeries.map (mapTensorPower k φ 3).toRingHom Φ') n :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g'))) hf

/-- The twist `twistBetween` commutes with a homomorphism of Lie algebras, for operators that
commute with it. -/
theorem map_twistBetween (φ : g →ₗ⁅k⁆ g')
    {P : (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) →
      ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g}
    {P' : (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g') →
      ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g'}
    (hPP' : ∀ ψ, mapTensorPower k φ 2 (P ψ) = P' (mapTensorPower k φ 3 ψ))
    (Φ Φ' : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    PowerSeries.map (mapTensorPower k φ 2).toRingHom
        (twistBetween k g P Φ Φ' :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
      (twistBetween k g' P' (PowerSeries.map (mapTensorPower k φ 3).toRingHom Φ)
        (PowerSeries.map (mapTensorPower k φ 3).toRingHom Φ') :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g')) := by
  refine PowerSeries.ext fun d => ?_
  rw [val_twistBetween, val_twistBetween, PowerSeries.coeff_map, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, ← map_twistSeq φ hPP' Φ Φ' d, PowerSeries.coeff_map]

end Natural

end LieAlgebra
