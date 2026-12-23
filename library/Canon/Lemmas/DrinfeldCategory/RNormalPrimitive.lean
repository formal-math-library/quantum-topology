import Canon.Lemmas.DrinfeldCategory.AssociatorTwistBetween
import Canon.Lemmas.DrinfeldCategory.HexagonLinearised
import Canon.Lemmas.DrinfeldCategory.HexagonUnique

/-!
# The mirror trick: the first difference of `R` and `exp(ℏ t / 2)` is primitive

Let `Φ` be an invariant series of the third tensor power of `U(g)` with constant term `1`, sent
to `1` by the counits, that satisfies the pentagon relation, and the hexagon relation
`Φ^{231} · (id ⊗ Δ)(R) · Φ = R₁₃ · Φ^{213} · R₁₂` for a series `R` with constant term `1` and for
its inverse.  Let `t` be a symmetric invariant tensor that has an associator.

* `LieAlgebra.pull_coeff_sub_expHalf_of_hexagon`: if `R` agrees with `exp(ℏ t / 2)` below degree
  `n`, the first difference `s = (R - exp(ℏ t / 2))ₙ` satisfies `(id ⊗ Δ)(s) = s₁₂ + s₁₃`.
-/

open scoped TensorProduct

namespace LieAlgebra

universe u v

open UniversalEnvelopingAlgebra

variable {k : Type u} [CommRing k] [Algebra ℚ k] {g : Type v} [LieRing g] [LieAlgebra k g]

/-- The inverses of two series with constant term `1` that agree below degree `n` have opposite
first differences. -/
private theorem coeff_inverse_sub_inverse {A : Type*} [Ring A] {x x' y y' : PowerSeries A}
    (hxx' : x * x' = 1) (hx'x : x' * x = 1) (hyy' : y * y' = 1) (hy'y : y' * y = 1)
    (hy0 : PowerSeries.coeff 0 y = 1) {n : ℕ} (h : PowerSeries.EqBelow (n + 1) x y) :
    PowerSeries.EqBelow (n + 1) x' y' ∧
      PowerSeries.coeff (n + 1) (x' - y') = -PowerSeries.coeff (n + 1) (x - y) := by
  have h' : PowerSeries.EqBelow (n + 1) x' y' :=
    PowerSeries.EqBelow.inv (u := ⟨x, x', hxx', hx'x⟩) (v := ⟨y, y', hyy', hy'y⟩) h
  have hx'0 : PowerSeries.coeff 0 x' = 1 := by
    have := congrArg PowerSeries.constantCoeff hyy'
    rw [map_mul, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hy0, one_mul] at this
    rw [h' 0 (Nat.succ_pos n), PowerSeries.coeff_zero_eq_constantCoeff_apply, this]
  have key := PowerSeries.coeff_mul_sub_mul h h' hy0 hx'0
  rw [hxx', hyy', sub_self, map_zero] at key
  exact ⟨h', eq_neg_of_add_eq_zero_right key.symm⟩

/-- **The mirror trick.**  Let `Φ` be an invariant series with constant term `1`, sent to `1` by
the counits, that satisfies the pentagon relation, and the hexagon relation for a series `R` with
constant term `1` and for its inverse `R'`.  If `R` agrees with `exp(ℏ t / 2)` below degree `n`,
for a symmetric invariant tensor `t` that has an associator `Φ₀`, then the first difference
`s = (R - exp(ℏ t / 2))ₙ` is primitive in the second factor: `(id ⊗ Δ)(s) = s₁₂ + s₁₃`.

(`Φ^{321}` is the inverse of `Φ`, so `Φ` satisfies the axioms of an associator of `(g, t)` below
degree `n` and agrees below degree `n` with an associator `Φ₁` of `(g, t)`; the pairs
`(Φ₁, exp(ℏ t / 2))` and `(Φ₁, exp(-ℏ t / 2))` satisfy the hexagon relation.  Linearise the
hexagon relations of `(Φ, R)` and of `(Φ, R')` at these two pairs: the first difference of the
inverses is `-s`, and the difference of the two linearised relations is
`2 (id ⊗ Δ)(s) = 2 s₁₃ + 2 s₁₂`.) -/
theorem pull_coeff_sub_expHalf_of_hexagon {t : g ⊗[k] g} (ht : IsSymmInvariantTensor k t)
    {P : (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) →
      ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g} (hP : IsPrimitiveOperator k g P)
    {Φ₀ Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    {R R' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    (hΦ₀ : IsAlgAssociator k g t Φ₀)
    (hΦinv : ∀ d, PowerSeries.coeff d Φ ∈ invariants k g 3)
    (hΦ0 : PowerSeries.coeff 0 Φ = 1)
    (hΦε : ∀ i : Fin 3, PowerSeries.map (counitAt k g i).toRingHom Φ = 1)
    (hpent : PowerSeries.map (legs k g (Fin.succEmb 3)).toRingHom (Φ) *
        PowerSeries.map (comulAt k g 1).toRingHom (Φ) *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (Φ) =
      PowerSeries.map (comulAt k g 2).toRingHom (Φ) *
        PowerSeries.map (comulAt k g 0).toRingHom (Φ))
    (hR0 : PowerSeries.coeff 0 R = 1) (hRR' : R * R' = 1) (hR'R : R' * R = 1)
    (hex : PowerSeries.map
          (tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom
          (Φ) *
        PowerSeries.map (comulAt k g 1).toRingHom (R) * (Φ) =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (R) *
        PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom
          (Φ) *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (R))
    (hex' : PowerSeries.map
          (tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom
          (Φ) *
        PowerSeries.map (comulAt k g 1).toRingHom (R') * (Φ) =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (R') *
        PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom
          (Φ) *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (R'))
    {n : ℕ} (hR : PowerSeries.EqBelow n R (expHalf k g t)) :
    pull k g (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))
        (PowerSeries.coeff n (R - expHalf k g t)) =
      pull k g (![some 0, some 1, none] : Fin 3 → Option (Fin 2))
          (PowerSeries.coeff n (R - expHalf k g t)) +
        pull k g (![some 0, none, some 1] : Fin 3 → Option (Fin 2))
          (PowerSeries.coeff n (R - expHalf k g t)) := by
  rcases n with _ | m
  · have hs : PowerSeries.coeff 0 (R - expHalf k g t) = 0 := by
      rw [map_sub, hR0, coeff_zero_expHalf, sub_self]
    rw [hs, map_zero, map_zero, map_zero, add_zero]
  · obtain ⟨h1, h2⟩ := mul_map_swap_eq_one_of_hexagon hR0 hRR' hR'R hΦ0 hex hex'
    -- `Φ` satisfies the axioms of an associator of `(g, t)` below degree `m + 1`
    have hBelow : IsAlgAssociatorBelow k g (m + 1) t Φ :=
      { invariant := fun d _ => hΦinv d
        coeff_zero := hΦ0
        counit := fun i => by rw [hΦε i]; exact PowerSeries.EqBelow.refl _ _
        mul_swap := by rw [h1]; exact PowerSeries.EqBelow.refl _ _
        swap_mul := by rw [h2]; exact PowerSeries.EqBelow.refl _ _
        pentagon := by rw [hpent]; exact PowerSeries.EqBelow.refl _ _
        hexagon := by
          refine (((PowerSeries.EqBelow.refl _ _).mul (hR.symm.map _)).mul
            (PowerSeries.EqBelow.refl _ _)).trans ?_
          rw [hex]
          exact ((hR.map _).mul (PowerSeries.EqBelow.refl _ _)).mul (hR.map _) }
    -- an associator `Φ₁` of `(g, t)` that agrees with `Φ` below degree `m + 1`
    obtain ⟨hGinv, hG0, hGsym, hGcounit, hrel⟩ := twistSeq_spec ht hP hΦ₀ m hBelow
    have hΦ₁ : IsAlgAssociator k g t
        (UniversalEnvelopingAlgebra.twistedAssociator k g (twistSeq k g P Φ₀ Φ m)⁻¹ Φ₀) :=
      hΦ₀.twistedAssociator k g ht _ hGinv hG0 hGsym hGcounit
    generalize UniversalEnvelopingAlgebra.twistedAssociator k g (twistSeq k g P Φ₀ Φ m)⁻¹ Φ₀ = Φ₁
      at hrel hΦ₁
    have hexE' := hexagon_inverse_of_mul_map_swap (expHalf_mul_neg k g t) (expHalf_neg_mul k g t)
      hΦ₁.mul_swap hΦ₁.swap_mul hΦ₁.hexagon
    obtain ⟨hR', hcoeff⟩ := coeff_inverse_sub_inverse hRR' hR'R (expHalf_mul_neg k g t)
      (expHalf_neg_mul k g t) (coeff_zero_expHalf k g t) hR
    have hR'0 : PowerSeries.coeff 0 R' = 1 := by
      rw [hR' 0 (Nat.succ_pos m), coeff_zero_expHalf]
    -- the two linearised hexagon relations
    have L1 := hexagon_linearised hΦ₁.coeff_zero hΦ0 (coeff_zero_expHalf k g t) hR0 hrel hR
      (by rw [hΦ₁.hexagon]; exact PowerSeries.EqBelow.refl _ _)
      (by rw [hex]; exact PowerSeries.EqBelow.refl _ _)
    have L2 := hexagon_linearised hΦ₁.coeff_zero hΦ0 (coeff_zero_expHalf k g (-t)) hR'0 hrel hR'
      (by rw [hexE']; exact PowerSeries.EqBelow.refl _ _)
      (by rw [hex']; exact PowerSeries.EqBelow.refl _ _)
    rw [hcoeff, map_neg, map_neg, map_neg] at L2
    have h2 : (2 : k) • pull k g (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))
        (PowerSeries.coeff (m + 1) (R - expHalf k g t)) =
      (2 : k) • (pull k g (![some 0, some 1, none] : Fin 3 → Option (Fin 2))
          (PowerSeries.coeff (m + 1) (R - expHalf k g t)) +
        pull k g (![some 0, none, some 1] : Fin 3 → Option (Fin 2))
          (PowerSeries.coeff (m + 1) (R - expHalf k g t))) := by
      rw [two_smul, two_smul]
      linear_combination (norm := module) L1 - L2
    have hunit : IsUnit (2 : k) := by
      refine IsUnit.of_mul_eq_one (algebraMap ℚ k (1 / 2)) ?_
      rw [← map_ofNat (algebraMap ℚ k) 2, ← map_mul]
      norm_num
    exact hunit.smul_left_cancel.mp h2

end LieAlgebra
