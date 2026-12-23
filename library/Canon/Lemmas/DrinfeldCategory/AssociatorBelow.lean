import Canon.Lemmas.Lie.Cabling.Pull
import Canon.Lemmas.Lie.LegPair
import Canon.Lemmas.PowerSeries.EqBelow

/-!
# The axioms of an associator below a degree, and their linearisation

The axioms of an associator of `(g, t)` as identities in the tensor powers of `U(g)` are
conditions on the coefficients of a series; `LieAlgebra.IsAlgAssociatorBelow` asks for them
below a degree only.

* `LieAlgebra.IsAlgAssociator.isAlgAssociatorBelow`,
  `LieAlgebra.isAlgAssociator_of_forall_isAlgAssociatorBelow`: a series is an associator exactly
  when it satisfies the axioms below every degree.
* `LieAlgebra.IsAlgAssociatorBelow.mono`, `LieAlgebra.IsAlgAssociatorBelow.congr`: the axioms
  below a degree pass to smaller degrees, and only depend on the coefficients below the degree.
* `LieAlgebra.IsAlgAssociatorBelow.linearised`: the first difference of two series that satisfy
  the axioms below degree `n + 1` and agree below degree `n` is an invariant cocycle.
-/

open scoped TensorProduct

namespace LieAlgebra

universe u v

open UniversalEnvelopingAlgebra

variable {k : Type u} [CommRing k] [Algebra ℚ k] {g : Type v} [LieRing g] [LieAlgebra k g]

/-- An associator satisfies the axioms below every degree. -/
theorem IsAlgAssociator.isAlgAssociatorBelow {t : g ⊗[k] g}
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (h : IsAlgAssociator k g t Φ) (n : ℕ) : IsAlgAssociatorBelow k g n t Φ where
  invariant := fun d _ => h.invariant d
  coeff_zero := h.coeff_zero
  counit := fun i => by
    rw [h.counit i]
    exact PowerSeries.EqBelow.refl n 1
  mul_swap := by
    rw [h.mul_swap]
    exact PowerSeries.EqBelow.refl n 1
  swap_mul := by
    rw [h.swap_mul]
    exact PowerSeries.EqBelow.refl n 1
  pentagon := by
    rw [h.pentagon]
    exact PowerSeries.EqBelow.refl n _
  hexagon := by
    rw [h.hexagon]
    exact PowerSeries.EqBelow.refl n _

/-- A series that satisfies the axioms below every degree is an associator. -/
theorem isAlgAssociator_of_forall_isAlgAssociatorBelow {t : g ⊗[k] g}
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (h : ∀ n, IsAlgAssociatorBelow k g n t Φ) : IsAlgAssociator k g t Φ where
  invariant := fun d => (h (d + 1)).invariant d (Nat.lt_succ_self d)
  coeff_zero := (h 0).coeff_zero
  counit := fun i => PowerSeries.eq_of_forall_eqBelow fun n => (h n).counit i
  mul_swap := PowerSeries.eq_of_forall_eqBelow fun n => (h n).mul_swap
  swap_mul := PowerSeries.eq_of_forall_eqBelow fun n => (h n).swap_mul
  pentagon := PowerSeries.eq_of_forall_eqBelow fun n => (h n).pentagon
  hexagon := PowerSeries.eq_of_forall_eqBelow fun n => (h n).hexagon

/-- The axioms below a degree imply the axioms below every smaller degree. -/
theorem IsAlgAssociatorBelow.mono {t : g ⊗[k] g}
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)} {m n : ℕ}
    (h : IsAlgAssociatorBelow k g n t Φ) (hmn : m ≤ n) : IsAlgAssociatorBelow k g m t Φ where
  invariant := fun d hd => h.invariant d (lt_of_lt_of_le hd hmn)
  coeff_zero := h.coeff_zero
  counit := fun i => (h.counit i).mono hmn
  mul_swap := h.mul_swap.mono hmn
  swap_mul := h.swap_mul.mono hmn
  pentagon := h.pentagon.mono hmn
  hexagon := h.hexagon.mono hmn

/-- The axioms below degree `n + 1` only depend on the coefficients of degree at most `n`. -/
theorem IsAlgAssociatorBelow.congr {t : g ⊗[k] g}
    {Φ Φ' : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)} {n : ℕ}
    (h : IsAlgAssociatorBelow k g (n + 1) t Φ) (h' : PowerSeries.EqBelow (n + 1) Φ' Φ) :
    IsAlgAssociatorBelow k g (n + 1) t Φ' where
  invariant := fun d hd => by
    rw [h' d hd]
    exact h.invariant d hd
  coeff_zero := (h' 0 (Nat.succ_pos n)).trans h.coeff_zero
  counit := fun i => (h'.map _).trans (h.counit i)
  mul_swap := (PowerSeries.EqBelow.mul h' (h'.map _)).trans h.mul_swap
  swap_mul := (PowerSeries.EqBelow.mul (h'.map _) h').trans h.swap_mul
  pentagon :=
    ((PowerSeries.EqBelow.mul (PowerSeries.EqBelow.mul (h'.map _) (h'.map _)) (h'.map _)).trans
      h.pentagon).trans (PowerSeries.EqBelow.mul (h'.map _) (h'.map _)).symm
  hexagon :=
    ((PowerSeries.EqBelow.mul (PowerSeries.EqBelow.mul (h'.map _)
      (PowerSeries.EqBelow.refl _ _)) h').trans h.hexagon).trans
      (PowerSeries.EqBelow.mul (PowerSeries.EqBelow.mul (PowerSeries.EqBelow.refl _ _)
        (h'.map _)) (PowerSeries.EqBelow.refl _ _)).symm

/-- Deleting a factor of the third tensor power and putting it back as an empty factor is the
cabling map of the partial identity that forgets this factor. -/
private theorem exists_bind_succAbove_eq (i : Fin 3) :
    ∃ e : Fin 3 → Option (Fin 2),
      (fun c => (e c).bind fun a : Fin 2 => some (i.succAbove a)) =
        fun a : Fin 3 => if a = i then none else some a := by
  fin_cases i
  · exact ⟨![none, some 0, some 1], funext (by decide)⟩
  · exact ⟨![some 0, none, some 1], funext (by decide)⟩
  · exact ⟨![some 0, some 1, none], funext (by decide)⟩

/-- The first difference of two series that satisfy the axioms of an associator below degree
`n + 1` and agree below degree `n` is an invariant cocycle. -/
theorem IsAlgAssociatorBelow.linearised {t : g ⊗[k] g}
    {Φ Φ' : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)} {n : ℕ}
    (hΦ : IsAlgAssociatorBelow k g (n + 1) t Φ) (hΦ' : IsAlgAssociatorBelow k g (n + 1) t Φ')
    (h : PowerSeries.EqBelow n Φ' Φ) :
    IsCocycle k g (PowerSeries.coeff n (Φ' - Φ)) ∧
      PowerSeries.coeff n (Φ' - Φ) ∈ invariants k g 3 := by
  have hn : n < n + 1 := Nat.lt_succ_self n
  have hm : ∀ {m : ℕ} (φ : (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) →ₐ[k]
      ⨂[k] (_ : Fin m), UniversalEnvelopingAlgebra k g),
      PowerSeries.EqBelow n (PowerSeries.map φ.toRingHom Φ') (PowerSeries.map φ.toRingHom Φ) :=
    fun φ => h.map _
  have hc : ∀ {m : ℕ} (φ : (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) →ₐ[k]
      ⨂[k] (_ : Fin m), UniversalEnvelopingAlgebra k g),
      PowerSeries.coeff n (PowerSeries.map φ.toRingHom Φ' - PowerSeries.map φ.toRingHom Φ) =
        φ (PowerSeries.coeff n (Φ' - Φ)) := by
    intro m φ
    rw [← map_sub (PowerSeries.map φ.toRingHom), PowerSeries.coeff_map]
    rfl
  have hz : ∀ {m : ℕ} (φ : (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) →ₐ[k]
      ⨂[k] (_ : Fin m), UniversalEnvelopingAlgebra k g),
      PowerSeries.coeff 0 (PowerSeries.map φ.toRingHom Φ) = 1 := by
    intro m φ
    rw [PowerSeries.coeff_map, hΦ.coeff_zero]
    exact map_one φ
  have hz' : ∀ {m : ℕ} (φ : (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) →ₐ[k]
      ⨂[k] (_ : Fin m), UniversalEnvelopingAlgebra k g),
      PowerSeries.coeff 0 (PowerSeries.map φ.toRingHom Φ') = 1 := by
    intro m φ
    rw [PowerSeries.coeff_map, hΦ'.coeff_zero]
    exact map_one φ
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · have hP := hΦ.pentagon n hn
    have hP' := hΦ'.pentagon n hn
    have e : PowerSeries.coeff n
        (PowerSeries.map (legs k g (Fin.succEmb 3)).toRingHom Φ' *
          PowerSeries.map (comulAt k g 1).toRingHom Φ' *
          PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom Φ' -
        PowerSeries.map (legs k g (Fin.succEmb 3)).toRingHom Φ *
          PowerSeries.map (comulAt k g 1).toRingHom Φ *
          PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom Φ) =
        PowerSeries.coeff n
          (PowerSeries.map (comulAt k g 2).toRingHom Φ' *
            PowerSeries.map (comulAt k g 0).toRingHom Φ' -
          PowerSeries.map (comulAt k g 2).toRingHom Φ *
            PowerSeries.map (comulAt k g 0).toRingHom Φ) := by
      rw [map_sub, map_sub, hP, hP']
    rw [PowerSeries.coeff_mul_mul_sub_mul_mul (hm _) (hm _) (hm _) (hz _) (hz _) (hz' _) (hz' _),
      PowerSeries.coeff_mul_sub_mul (hm _) (hm _) (hz _) (hz' _), hc, hc, hc, hc, hc,
      legs_succEmb_three, comulAt_one_three, legs_castSuccEmb_three, comulAt_two_three,
      comulAt_zero_three] at e
    rw [← sub_eq_zero] at e
    rw [← e]
    abel
  · have hH := hΦ.hexagon n hn
    have hH' := hΦ'.hexagon n hn
    have hR : ∀ {m : ℕ} (φ : (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →ₐ[k]
        ⨂[k] (_ : Fin m), UniversalEnvelopingAlgebra k g),
        PowerSeries.coeff 0 (PowerSeries.map φ.toRingHom (expHalf k g t)) = 1 := by
      intro m φ
      rw [PowerSeries.coeff_map, coeff_zero_expHalf]
      exact map_one φ
    have e : PowerSeries.coeff n
        (PowerSeries.map (tensorPowerMap k g
            (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom Φ' *
          PowerSeries.map (comulAt k g 1).toRingHom (expHalf k g t) * Φ' -
        PowerSeries.map (tensorPowerMap k g
            (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom Φ *
          PowerSeries.map (comulAt k g 1).toRingHom (expHalf k g t) * Φ) =
        PowerSeries.coeff n
          (PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
            PowerSeries.map (tensorPowerMap k g
              (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom Φ' *
            PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (expHalf k g t) -
          PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
            PowerSeries.map (tensorPowerMap k g
              (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom Φ *
            PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (expHalf k g t)) := by
      rw [map_sub, map_sub, hH, hH']
    rw [PowerSeries.coeff_mul_mul_sub_mul_mul (hm _) (PowerSeries.EqBelow.refl n _) h (hz _)
        (hR _) (hR _) hΦ'.coeff_zero,
      PowerSeries.coeff_mul_mul_sub_mul_mul (PowerSeries.EqBelow.refl n _) (hm _)
        (PowerSeries.EqBelow.refl n _) (hR _) (hz _) (hz' _) (hR _), hc, hc] at e
    simp only [sub_self, map_zero, add_zero, zero_add] at e
    exact e
  · intro i
    have h1 := hΦ.counit i n hn
    have h2 := hΦ'.counit i n hn
    rw [PowerSeries.coeff_map] at h1 h2
    have h0 : counitAt k g i (PowerSeries.coeff n (Φ' - Φ)) = 0 := by
      rw [map_sub, map_sub, sub_eq_zero]
      exact h2.trans h1.symm
    obtain ⟨e, he⟩ := exists_bind_succAbove_eq i
    rw [← he, ← pull_pull, ← counitAt_eq_pull, h0, map_zero]
  · rw [map_sub]
    exact Subalgebra.sub_mem _ (hΦ'.invariant n hn) (hΦ.invariant n hn)

end LieAlgebra
