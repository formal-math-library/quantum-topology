import Canon.Lemmas.Lie.AssociatorAxioms
import Canon.Lemmas.Lie.Cabling.Series

/-!
# The hexagon relation for a series `R` and for its inverse

For a series `Φ` of the third tensor power of `U(g)` and a series `R` of the tensor square, the
hexagon relation of the pair `(Φ, R)` is `Φ^{231} · (id ⊗ Δ)(R) · Φ = R₁₃ · Φ^{213} · R₁₂`.

* `UniversalEnvelopingAlgebra.hexagon_map_swap_inverse`: if `(Φ, R)` satisfies the hexagon
  relation, so does `(Ψ^{321}, R⁻¹)` for the inverse `Ψ` of `Φ`.
* `UniversalEnvelopingAlgebra.mul_map_swap_eq_one_of_hexagon`: if `Φ` has constant term `1` and
  satisfies the hexagon relation for `R` and for `R⁻¹`, then `Φ^{321}` is the inverse of `Φ`.
* `UniversalEnvelopingAlgebra.hexagon_inverse_of_mul_map_swap`: conversely, if `Φ^{321}` is the
  inverse of `Φ` and `(Φ, R)` satisfies the hexagon relation, so does `(Φ, R⁻¹)`.
-/

open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

universe u v

variable (k : Type u) [CommRing k] [Algebra ℚ k] (g : Type v) [LieRing g] [LieAlgebra k g]

variable {k g}

/-- Two series with constant term `1` that satisfy the hexagon relation
`Φ^{231} · (id ⊗ Δ)(R) · Φ = R₁₃ · Φ^{213} · R₁₂` for the same series `R` with constant term
`1`, and such that each is inverse to the image of the other under the reversal of the three
factors, are equal. -/
theorem eq_of_hexagon_of_mul_eq_one
    {R : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    {Φ Φ' : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (hR : PowerSeries.coeff 0 R = 1)
    (h0 : PowerSeries.coeff 0 Φ = 1) (h0' : PowerSeries.coeff 0 Φ' = 1)
    (hf : PowerSeries.map
          (tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom
          (Φ) *
        PowerSeries.map (comulAt k g 1).toRingHom (R) * (Φ) =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (R) *
        PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom
          (Φ) *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (R))
    (hf' : PowerSeries.map
          (tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom
          (Φ') *
        PowerSeries.map (comulAt k g 1).toRingHom (R) * (Φ') =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (R) *
        PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom
          (Φ') *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (R))
    (h1 : PowerSeries.map
        (tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Φ *
        Φ' = 1)
    (h2 : PowerSeries.map
        (tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Φ' *
        Φ = 1) :
    Φ' = Φ := by
  rw [comulAt_one_two, legs_succAboveEmb_one_two, legs_castSuccEmb_two] at hf hf'
  simp only [← pull_fin k g] at hf hf' h1 h2
  exact LieAlgebra.eq_of_hexagon_of_mul_eq_one hR h0 h0' hf hf' h1 h2

/-- In a monoid, an identity `a b c = d e f` between products of invertible elements gives the
identity `c⁻¹ b⁻¹ a⁻¹ = f⁻¹ e⁻¹ d⁻¹` between the products of the inverses. -/
private theorem mul_mul_inverses_eq {M : Type*} [Monoid M] {a b c d e f a' b' c' d' e' f' : M}
    (h : a * b * c = d * e * f) (ha : a' * a = 1) (hb : b' * b = 1) (hc : c' * c = 1)
    (hd : d * d' = 1) (he : e * e' = 1) (hf : f * f' = 1) :
    c' * b' * a' = f' * e' * d' := by
  have h1 : c' * b' * a' * (a * b * c) = 1 := by
    calc c' * b' * a' * (a * b * c) = c' * (b' * (a' * a) * b) * c := by simp only [mul_assoc]
      _ = 1 := by rw [ha, mul_one, hb, mul_one, hc]
  have h2 : d * e * f * (f' * e' * d') = 1 := by
    calc d * e * f * (f' * e' * d') = d * (e * (f * f') * e') * d' := by simp only [mul_assoc]
      _ = 1 := by rw [hf, mul_one, he, mul_one, hd]
  calc c' * b' * a' = c' * b' * a' * (d * e * f * (f' * e' * d')) := by rw [h2, mul_one]
    _ = c' * b' * a' * (a * b * c) * (f' * e' * d') := by rw [← h, mul_assoc (c' * b' * a')]
    _ = f' * e' * d' := by rw [h1, one_mul]

omit [Algebra ℚ k] in
/-- A composite of two cabling maps of series is the cabling map of the composite partial
map. -/
private theorem map_pull_map_pull_of_eq {l m n : ℕ} (f : Fin m → Option (Fin l))
    (e : Fin n → Option (Fin m)) (f' : Fin n → Option (Fin l)) (h : ∀ c, (e c).bind f = f' c)
    (x : PowerSeries (⨂[k] (_ : Fin l), UniversalEnvelopingAlgebra k g)) :
    PowerSeries.map (pull k g e).toRingHom (PowerSeries.map (pull k g f).toRingHom x) =
      PowerSeries.map (pull k g f').toRingHom x := by
  rw [map_pull_map_pull]
  exact congrArg (fun φ => PowerSeries.map (pull k g φ).toRingHom x) (funext h)

omit [Algebra ℚ k] in
/-- If the pair `(Φ, R)` satisfies the hexagon relation
`Φ^{231} · (id ⊗ Δ)(R) · Φ = R₁₃ · Φ^{213} · R₁₂`, then so does the pair `(Ψ^{321}, R')` of the
image of the inverse `Ψ` of `Φ` under the reversal of the three factors and the inverse `R'` of
`R`.  (Invert the relation and exchange the last two factors, which fixes `(id ⊗ Δ)(R')`.) -/
theorem hexagon_map_swap_inverse
    {R R' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    {Φ Ψ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (hRR' : R * R' = 1) (hR'R : R' * R = 1) (hΦΨ : Φ * Ψ = 1) (hΨΦ : Ψ * Φ = 1)
    (hf : PowerSeries.map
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
          (PowerSeries.map
            (tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom
            Ψ) *
        PowerSeries.map (comulAt k g 1).toRingHom (R') *
        PowerSeries.map
          (tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Ψ =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (R') *
        PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom
          (PowerSeries.map
            (tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom
            Ψ) *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (R') := by
  rw [comulAt_one_two, legs_succAboveEmb_one_two, legs_castSuccEmb_two] at hf ⊢
  simp only [← pull_fin k g] at hf ⊢
  -- the inverse of the relation
  have hinv := mul_mul_inverses_eq hf
    (a' := PowerSeries.map
      (pull k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom Ψ)
    (b' := PowerSeries.map
      (pull k g (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))).toRingHom R')
    (c' := Ψ)
    (d' := PowerSeries.map
      (pull k g (![some 0, none, some 1] : Fin 3 → Option (Fin 2))).toRingHom R')
    (e' := PowerSeries.map
      (pull k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom Ψ)
    (f' := PowerSeries.map
      (pull k g (![some 0, some 1, none] : Fin 3 → Option (Fin 2))).toRingHom R')
    (by rw [← map_mul, hΨΦ, map_one]) (by rw [← map_mul, hR'R, map_one]) hΨΦ
    (by rw [← map_mul, hRR', map_one]) (by rw [← map_mul, hΦΨ, map_one])
    (by rw [← map_mul, hRR', map_one])
  -- the exchange of the last two factors
  have h := congrArg (PowerSeries.map
    (pull k g (![some 0, some 2, some 1] : Fin 3 → Option (Fin 3))).toRingHom) hinv
  rw [map_mul, map_mul, map_mul, map_mul] at h
  rw [map_pull_map_pull_of_eq (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))
      (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))
      (![some 0, some 2, some 1] : Fin 3 → Option (Fin 3)) (by decide),
    map_pull_map_pull_of_eq (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))
      (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))
      (![some 1, some 2, some 0] : Fin 3 → Option (Fin 3)) (by decide)]
  rw [map_pull_map_pull_of_eq (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))
      (![some 0, some 2, some 1] : Fin 3 → Option (Fin 3))
      (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) (by decide),
    map_pull_map_pull_of_eq (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))
      (![some 0, some 2, some 1] : Fin 3 → Option (Fin 3))
      (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3)) (by decide),
    map_pull_map_pull_of_eq (![some 0, some 1, none] : Fin 3 → Option (Fin 2))
      (![some 0, some 2, some 1] : Fin 3 → Option (Fin 3))
      (![some 0, none, some 1] : Fin 3 → Option (Fin 2)) (by decide),
    map_pull_map_pull_of_eq (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))
      (![some 0, some 2, some 1] : Fin 3 → Option (Fin 3))
      (![some 1, some 2, some 0] : Fin 3 → Option (Fin 3)) (by decide),
    map_pull_map_pull_of_eq (![some 0, none, some 1] : Fin 3 → Option (Fin 2))
      (![some 0, some 2, some 1] : Fin 3 → Option (Fin 3))
      (![some 0, some 1, none] : Fin 3 → Option (Fin 2)) (by decide)] at h
  exact h

omit [Algebra ℚ k] in
/-- Reversing the three factors twice is the identity on series. -/
private theorem map_reverse_map_reverse
    (P : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    PowerSeries.map
        (tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom
        (PowerSeries.map
          (tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom
          P) = P :=
  map_pull_map_pull_eq_self k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))
    (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3)) (by decide) P

/-- If `Φ` has constant term `1` and satisfies the hexagon relation
`Φ^{231} · (id ⊗ Δ)(R) · Φ = R₁₃ · Φ^{213} · R₁₂` for a series `R` with constant term `1` and
for its inverse `R'`, then `Φ^{321}` is the inverse of `Φ`.  (Let `Ψ` be the inverse of `Φ`.
By the relation for `R'`, the series `Ψ^{321}` satisfies the hexagon relation for `R`; two
solutions of the hexagon relation for `R`, each inverse to the image of the other under the
reversal of the three factors, are equal.) -/
theorem mul_map_swap_eq_one_of_hexagon
    {R R' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (hR : PowerSeries.coeff 0 R = 1) (hRR' : R * R' = 1) (hR'R : R' * R = 1)
    (h0 : PowerSeries.coeff 0 Φ = 1)
    (hf : PowerSeries.map
          (tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom
          (Φ) *
        PowerSeries.map (comulAt k g 1).toRingHom (R) * (Φ) =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (R) *
        PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom
          (Φ) *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (R))
    (hf' : PowerSeries.map
          (tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom
          (Φ) *
        PowerSeries.map (comulAt k g 1).toRingHom (R') * (Φ) =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (R') *
        PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom
          (Φ) *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (R')) :
    Φ * PowerSeries.map
      (tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Φ = 1 ∧
    PowerSeries.map
      (tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Φ * Φ =
        1 := by
  -- the inverse `Ψ` of `Φ`
  have hu : IsUnit Φ := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
    exact isUnit_one
  obtain ⟨Ψ, hΦΨ, hΨΦ⟩ : ∃ Ψ, Φ * Ψ = 1 ∧ Ψ * Φ = 1 :=
    ⟨((hu.unit⁻¹ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) :
      PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)), hu.mul_val_inv,
      hu.val_inv_mul⟩
  have h0Ψ : PowerSeries.coeff 0 Ψ = 1 := by
    have h := congrArg (PowerSeries.coeff 0) hΦΨ
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, one_mul] at h
    rw [h, PowerSeries.coeff_one, if_pos rfl]
  have h0' : PowerSeries.coeff 0 (PowerSeries.map
      (tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Ψ) =
      1 := by
    rw [PowerSeries.coeff_map, h0Ψ]
    exact map_one _
  -- `Ψ^{321}` satisfies the hexagon relation for `R`, and is mirror-inverse to `Φ`
  have hX := hexagon_map_swap_inverse hR'R hRR' hΦΨ hΨΦ hf'
  have h1 : PowerSeries.map
      (tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Φ *
      PowerSeries.map
        (tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Ψ =
      1 := by
    rw [← map_mul, hΦΨ, map_one]
  have h2 : PowerSeries.map
      (tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom
      (PowerSeries.map
        (tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Ψ) *
      Φ = 1 := by
    rw [map_reverse_map_reverse, hΨΦ]
  have key := eq_of_hexagon_of_mul_eq_one hR h0 h0' hf hX h1 h2
  have hσ : PowerSeries.map
      (tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Φ =
      Ψ := by
    rw [← key, map_reverse_map_reverse]
  rw [hσ]
  exact ⟨hΦΨ, hΨΦ⟩

omit [Algebra ℚ k] in
/-- If `Φ^{321}` is the inverse of `Φ` and the pair `(Φ, R)` satisfies the hexagon relation
`Φ^{231} · (id ⊗ Δ)(R) · Φ = R₁₃ · Φ^{213} · R₁₂`, then so does the pair `(Φ, R')` for the
inverse `R'` of `R`. -/
theorem hexagon_inverse_of_mul_map_swap
    {R R' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (hRR' : R * R' = 1) (hR'R : R' * R = 1)
    (h1 : Φ * PowerSeries.map
      (tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Φ = 1)
    (h2 : PowerSeries.map
      (tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom Φ * Φ =
        1)
    (hf : PowerSeries.map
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
          (Φ) *
        PowerSeries.map (comulAt k g 1).toRingHom (R') * (Φ) =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (R') *
        PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom
          (Φ) *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (R') := by
  have hX := hexagon_map_swap_inverse hRR' hR'R h1 h2 hf
  rwa [map_reverse_map_reverse] at hX

end UniversalEnvelopingAlgebra
