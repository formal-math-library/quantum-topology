import Canon.Lemmas.PowerSeries.EqBelow
import Canon.Lemmas.Lie.Cabling.BaseChange

/-!
# Retraction of an associator along an extension of scalars

Let `g` be a Lie algebra over a commutative `ℚ`-algebra `k` with a tensor `t`, let `K` be a
commutative `k`-algebra and let `r` be a `k`-linear form on `K` with `r 1 = 1`.  If a series `Ψ`
satisfies the axioms of an associator of the extension of scalars of `(g, t)` to `K` and its
coefficients of degree less than `n` come from `k`, then the series obtained by applying the
retraction of `r` to the coefficients of `Ψ` satisfies the axioms of an associator of `(g, t)`
below degree `n + 1`.  The axioms below a degree pass to the extension of scalars.

## Main definitions

* `UniversalEnvelopingAlgebra.retractSeries`: the retraction applied to the coefficients of a
  series.
* `UniversalEnvelopingAlgebra.IsRationalBelow`: the coefficients of degree less than `n` of a
  series, and its constant term, are base changes.
-/

open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

universe u v v' w

section Series

variable (k : Type u) [CommRing k] (K : Type w) [CommRing K] [Algebra k K]
  (g : Type v) [LieRing g] [LieAlgebra k g] (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The retraction attached to a `k`-linear form `r` on `K`, applied to the coefficients of a
series. -/
noncomputable def retractSeries (r : K →ₗ[k] k)
    (Ψ : PowerSeries (⨂[K] (_ : ι), UniversalEnvelopingAlgebra K (K ⊗[k] g))) :
    PowerSeries (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :=
  PowerSeries.mk fun d => retract k K g ι r (PowerSeries.coeff d Ψ)

/-- The coefficients of the retraction of a series are the retractions of its coefficients. -/
theorem coeff_retractSeries (r : K →ₗ[k] k)
    (Ψ : PowerSeries (⨂[K] (_ : ι), UniversalEnvelopingAlgebra K (K ⊗[k] g))) (d : ℕ) :
    PowerSeries.coeff d (retractSeries k K g ι r Ψ) = retract k K g ι r (PowerSeries.coeff d Ψ) :=
  PowerSeries.coeff_mk _ _

/-- The retraction of the base change of a series is the series. -/
theorem retractSeries_map_baseChange {r : K →ₗ[k] k} (hr : r 1 = 1)
    (Φ : PowerSeries (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)) :
    retractSeries k K g ι r (PowerSeries.map (baseChange k K g ι) Φ) = Φ := by
  ext d
  rw [coeff_retractSeries, PowerSeries.coeff_map, retract_baseChange k K g ι hr]

/-- The retraction of the series `1`, for a form `r` with `r 1 = 1`, is `1`. -/
theorem retractSeries_one {r : K →ₗ[k] k} (hr : r 1 = 1) : retractSeries k K g ι r 1 = 1 := by
  rw [← map_one (PowerSeries.map (baseChange k K g ι)), retractSeries_map_baseChange k K g ι hr]

/-- The retraction of a series that is the base change of `Φ` below degree `n` is `Φ` below
degree `n`. -/
theorem eqBelow_retractSeries {r : K →ₗ[k] k} (hr : r 1 = 1) {n : ℕ}
    {Φ : PowerSeries (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)}
    {Ψ : PowerSeries (⨂[K] (_ : ι), UniversalEnvelopingAlgebra K (K ⊗[k] g))}
    (h : PowerSeries.EqBelow n (PowerSeries.map (baseChange k K g ι) Φ) Ψ) :
    PowerSeries.EqBelow n (retractSeries k K g ι r Ψ) Φ := by
  intro d hd
  rw [coeff_retractSeries, ← h d hd, PowerSeries.coeff_map, retract_baseChange k K g ι hr]

/-- A series over `K` is rational below degree `n` when its coefficients of degree less than `n`
and its constant term are base changes of elements over `k`. -/
def IsRationalBelow (n : ℕ)
    (X : PowerSeries (⨂[K] (_ : ι), UniversalEnvelopingAlgebra K (K ⊗[k] g))) : Prop :=
  ∀ d, d < n ∨ d = 0 → PowerSeries.coeff d X ∈ (baseChange k K g ι).range

variable {k K g ι}

/-- The base change of a series is rational below every degree. -/
theorem isRationalBelow_map_baseChange (n : ℕ)
    (Φ : PowerSeries (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)) :
    IsRationalBelow k K g ι n (PowerSeries.map (baseChange k K g ι) Φ) :=
  fun d _ => ⟨PowerSeries.coeff d Φ, (PowerSeries.coeff_map _ _ _).symm⟩

/-- A series with constant term `1` that is a base change below degree `n` is rational below
degree `n`. -/
theorem isRationalBelow_of_eqBelow {n : ℕ}
    {Φ : PowerSeries (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)}
    {Ψ : PowerSeries (⨂[K] (_ : ι), UniversalEnvelopingAlgebra K (K ⊗[k] g))}
    (h : PowerSeries.EqBelow n (PowerSeries.map (baseChange k K g ι) Φ) Ψ)
    (h0 : PowerSeries.coeff 0 Ψ = 1) : IsRationalBelow k K g ι n Ψ := by
  rintro d (hd | rfl)
  · exact ⟨PowerSeries.coeff d Φ, by rw [← h d hd, PowerSeries.coeff_map]⟩
  · exact ⟨1, by rw [h0, map_one]⟩

/-- Products of series that are rational below degree `n` are rational below degree `n`. -/
theorem IsRationalBelow.mul {n : ℕ}
    {X Y : PowerSeries (⨂[K] (_ : ι), UniversalEnvelopingAlgebra K (K ⊗[k] g))}
    (hX : IsRationalBelow k K g ι n X) (hY : IsRationalBelow k K g ι n Y) :
    IsRationalBelow k K g ι n (X * Y) := by
  intro d hd
  rw [PowerSeries.coeff_mul]
  refine Subring.sum_mem _ fun p hp => ?_
  have hp' := Finset.mem_antidiagonal.mp hp
  refine Subring.mul_mem _ (hX p.1 ?_) (hY p.2 ?_)
  · rcases hd with hd | hd
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rcases hd with hd | hd
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

/-- Below degree `n + 1`, the retraction of a product of two series that are rational below
degree `n` is the product of the retractions. -/
theorem IsRationalBelow.retractSeries_mul {r : K →ₗ[k] k} (hr : r 1 = 1) {n : ℕ}
    {X Y : PowerSeries (⨂[K] (_ : ι), UniversalEnvelopingAlgebra K (K ⊗[k] g))}
    (hX : IsRationalBelow k K g ι n X) (hY : IsRationalBelow k K g ι n Y) :
    PowerSeries.EqBelow (n + 1) (retractSeries k K g ι r (X * Y))
      (retractSeries k K g ι r X * retractSeries k K g ι r Y) := by
  intro d hd
  rw [coeff_retractSeries, PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := Finset.mem_antidiagonal.mp hp
  rw [coeff_retractSeries, coeff_retractSeries]
  by_cases h1 : p.1 < n ∨ p.1 = 0
  · obtain ⟨a, ha⟩ := hX p.1 h1
    rw [← ha, retract_baseChange_mul, retract_baseChange k K g ι hr]
  · have h2 : p.2 < n ∨ p.2 = 0 := Or.inr (by omega)
    obtain ⟨b, hb⟩ := hY p.2 h2
    rw [← hb, retract_mul_baseChange, retract_baseChange k K g ι hr]

/-- Below degree `n + 1`, the retraction of a product of three series that are rational below
degree `n` is the product of the retractions. -/
theorem IsRationalBelow.retractSeries_mul_mul {r : K →ₗ[k] k} (hr : r 1 = 1) {n : ℕ}
    {X Y Z : PowerSeries (⨂[K] (_ : ι), UniversalEnvelopingAlgebra K (K ⊗[k] g))}
    (hX : IsRationalBelow k K g ι n X) (hY : IsRationalBelow k K g ι n Y)
    (hZ : IsRationalBelow k K g ι n Z) :
    PowerSeries.EqBelow (n + 1) (retractSeries k K g ι r (X * Y * Z))
      (retractSeries k K g ι r X * retractSeries k K g ι r Y * retractSeries k K g ι r Z) :=
  ((hX.mul hY).retractSeries_mul hr hZ).trans
    ((hX.retractSeries_mul hr hY).mul (PowerSeries.EqBelow.refl _ _))

end Series

section Compatible

variable {k : Type u} [CommRing k] {K : Type w} [CommRing K] [Algebra k K]
  {g : Type v} [LieRing g] [LieAlgebra k g] {g' : Type v'} [LieRing g'] [LieAlgebra k g']
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {FK : (⨂[K] (_ : ι), UniversalEnvelopingAlgebra K (K ⊗[k] g)) →ₐ[K]
    ⨂[K] (_ : κ), UniversalEnvelopingAlgebra K (K ⊗[k] g')}
  {F : (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) →ₐ[k]
    ⨂[k] (_ : κ), UniversalEnvelopingAlgebra k g'}

/-- Compatible homomorphisms commute with the base change of series. -/
theorem BaseChangeCompatible.map_map_baseChange (h : BaseChangeCompatible FK F)
    (Φ : PowerSeries (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)) :
    PowerSeries.map FK.toRingHom (PowerSeries.map (baseChange k K g ι) Φ) =
      PowerSeries.map (baseChange k K g' κ) (PowerSeries.map F.toRingHom Φ) := by
  ext d
  simp only [PowerSeries.coeff_map]
  exact h.map_baseChange _

/-- Compatible homomorphisms commute with the retraction of series. -/
theorem BaseChangeCompatible.retractSeries_map (h : BaseChangeCompatible FK F) (r : K →ₗ[k] k)
    (X : PowerSeries (⨂[K] (_ : ι), UniversalEnvelopingAlgebra K (K ⊗[k] g))) :
    retractSeries k K g' κ r (PowerSeries.map FK.toRingHom X) =
      PowerSeries.map F.toRingHom (retractSeries k K g ι r X) := by
  ext d
  rw [coeff_retractSeries, PowerSeries.coeff_map, PowerSeries.coeff_map, coeff_retractSeries]
  exact h.retract_map r _

/-- Compatible homomorphisms preserve the series that are rational below degree `n`. -/
theorem BaseChangeCompatible.isRationalBelow_map (h : BaseChangeCompatible FK F) {n : ℕ}
    {X : PowerSeries (⨂[K] (_ : ι), UniversalEnvelopingAlgebra K (K ⊗[k] g))}
    (hX : IsRationalBelow k K g ι n X) :
    IsRationalBelow k K g' κ n (PowerSeries.map FK.toRingHom X) := by
  intro d hd
  obtain ⟨a, ha⟩ := hX d hd
  rw [PowerSeries.coeff_map]
  exact ⟨F a, by rw [← ha]; exact (h.map_baseChange a).symm⟩

end Compatible

end UniversalEnvelopingAlgebra

namespace LieAlgebra

universe u v w

open UniversalEnvelopingAlgebra

variable (k : Type u) [CommRing k] [Algebra ℚ k] (K : Type w) [CommRing K] [Algebra k K]
  [Algebra ℚ K] (g : Type v) [LieRing g] [LieAlgebra k g]

variable {k g} in
/-- The axioms of an associator below a degree pass to the extension of scalars. -/
theorem IsAlgAssociatorBelow.baseChange {n : ℕ} {t : g ⊗[k] g}
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (h : IsAlgAssociatorBelow k g n t Φ) :
    IsAlgAssociatorBelow K (K ⊗[k] g) n (extendScalarsTensor k K g t)
      (PowerSeries.map (UniversalEnvelopingAlgebra.baseChange k K g (Fin 3)) Φ) where
  invariant d hd := by
    rw [PowerSeries.coeff_map]
    exact baseChange_mem_invariantsOn k K g (Fin 3) (h.invariant d hd)
  coeff_zero := by rw [PowerSeries.coeff_map, h.coeff_zero, map_one]
  counit i := by
    rw [(baseChangeCompatible_counitAt k K g i).map_map_baseChange]
    have h1 := (h.counit i).map (UniversalEnvelopingAlgebra.baseChange k K g (Fin 2))
    rwa [map_one] at h1
  mul_swap := by
    rw [(baseChangeCompatible_tensorPowerMap k K g _).map_map_baseChange,
      ← (PowerSeries.map (UniversalEnvelopingAlgebra.baseChange k K g (Fin 3))).map_mul]
    have h1 := h.mul_swap.map (UniversalEnvelopingAlgebra.baseChange k K g (Fin 3))
    rwa [map_one] at h1
  swap_mul := by
    rw [(baseChangeCompatible_tensorPowerMap k K g _).map_map_baseChange,
      ← (PowerSeries.map (UniversalEnvelopingAlgebra.baseChange k K g (Fin 3))).map_mul]
    have h1 := h.swap_mul.map (UniversalEnvelopingAlgebra.baseChange k K g (Fin 3))
    rwa [map_one] at h1
  pentagon := by
    rw [(baseChangeCompatible_legs k K g (Fin.succEmb 3)).map_map_baseChange,
      (baseChangeCompatible_comulAt k K g (1 : Fin 3)).map_map_baseChange,
      (baseChangeCompatible_legs k K g (Fin.castSuccEmb (n := 3))).map_map_baseChange,
      (baseChangeCompatible_comulAt k K g (2 : Fin 3)).map_map_baseChange,
      (baseChangeCompatible_comulAt k K g (0 : Fin 3)).map_map_baseChange,
      ← (PowerSeries.map (UniversalEnvelopingAlgebra.baseChange k K g (Fin 4))).map_mul,
      ← (PowerSeries.map (UniversalEnvelopingAlgebra.baseChange k K g (Fin 4))).map_mul,
      ← (PowerSeries.map (UniversalEnvelopingAlgebra.baseChange k K g (Fin 4))).map_mul]
    exact h.pentagon.map _
  hexagon := by
    rw [← map_baseChange_expHalf,
      (baseChangeCompatible_tensorPowerMap k K g _).map_map_baseChange,
      (baseChangeCompatible_comulAt k K g (1 : Fin 2)).map_map_baseChange,
      (baseChangeCompatible_legs k K g (Fin.succAboveEmb (1 : Fin 3))).map_map_baseChange,
      (baseChangeCompatible_tensorPowerMap k K g _).map_map_baseChange,
      (baseChangeCompatible_legs k K g (Fin.castSuccEmb (n := 2))).map_map_baseChange,
      ← (PowerSeries.map (UniversalEnvelopingAlgebra.baseChange k K g (Fin 3))).map_mul,
      ← (PowerSeries.map (UniversalEnvelopingAlgebra.baseChange k K g (Fin 3))).map_mul,
      ← (PowerSeries.map (UniversalEnvelopingAlgebra.baseChange k K g (Fin 3))).map_mul,
      ← (PowerSeries.map (UniversalEnvelopingAlgebra.baseChange k K g (Fin 3))).map_mul]
    exact h.hexagon.map _

variable {k K g} in
/-- If a series over `K` satisfies the axioms of an associator of the extension of scalars of
`(g, t)` and is rational below degree `n`, then the retraction of the series, for a `k`-linear
form `r` on `K` with `r 1 = 1`, satisfies the axioms of an associator of `(g, t)` below degree
`n + 1`. -/
theorem IsAlgAssociator.isAlgAssociatorBelow_retractSeries {r : K →ₗ[k] k} (hr : r 1 = 1)
    {t : g ⊗[k] g} {Ψ : PowerSeries (⨂[K] (_ : Fin 3), UniversalEnvelopingAlgebra K (K ⊗[k] g))}
    (hΨ : IsAlgAssociator K (K ⊗[k] g) (extendScalarsTensor k K g t) Ψ) {n : ℕ}
    (hn : IsRationalBelow k K g (Fin 3) n Ψ) :
    IsAlgAssociatorBelow k g (n + 1) t (retractSeries k K g (Fin 3) r Ψ) := by
  have hE : retractSeries k K g (Fin 2) r
      (expHalf K (K ⊗[k] g) (extendScalarsTensor k K g t)) = expHalf k g t := by
    rw [← map_baseChange_expHalf, retractSeries_map_baseChange k K g _ hr]
  have hER : IsRationalBelow k K g (Fin 2) n
      (expHalf K (K ⊗[k] g) (extendScalarsTensor k K g t)) := by
    rw [← map_baseChange_expHalf]
    exact isRationalBelow_map_baseChange n _
  refine ⟨fun d _ => ?_, ?_, fun i => ?_, ?_, ?_, ?_, ?_⟩
  · rw [coeff_retractSeries]
    exact retract_mem_invariantsOn k K g (Fin 3) r (hΨ.invariant d)
  · rw [coeff_retractSeries, hΨ.coeff_zero, retract_one k K g _ hr]
  · rw [← (baseChangeCompatible_counitAt k K g i).retractSeries_map r, hΨ.counit i,
      retractSeries_one k K g _ hr]
    exact PowerSeries.EqBelow.refl _ _
  · rw [← (baseChangeCompatible_tensorPowerMap k K g _).retractSeries_map r]
    refine (hn.retractSeries_mul hr
      ((baseChangeCompatible_tensorPowerMap k K g _).isRationalBelow_map hn)).symm.trans ?_
    rw [hΨ.mul_swap, retractSeries_one k K g _ hr]
    exact PowerSeries.EqBelow.refl _ _
  · rw [← (baseChangeCompatible_tensorPowerMap k K g _).retractSeries_map r]
    refine (IsRationalBelow.retractSeries_mul hr
      ((baseChangeCompatible_tensorPowerMap k K g _).isRationalBelow_map hn) hn).symm.trans ?_
    rw [hΨ.swap_mul, retractSeries_one k K g _ hr]
    exact PowerSeries.EqBelow.refl _ _
  · rw [← (baseChangeCompatible_legs k K g (Fin.succEmb 3)).retractSeries_map r,
      ← (baseChangeCompatible_comulAt k K g (1 : Fin 3)).retractSeries_map r,
      ← (baseChangeCompatible_legs k K g (Fin.castSuccEmb (n := 3))).retractSeries_map r,
      ← (baseChangeCompatible_comulAt k K g (2 : Fin 3)).retractSeries_map r,
      ← (baseChangeCompatible_comulAt k K g (0 : Fin 3)).retractSeries_map r]
    refine (IsRationalBelow.retractSeries_mul_mul hr
      ((baseChangeCompatible_legs k K g (Fin.succEmb 3)).isRationalBelow_map hn)
      ((baseChangeCompatible_comulAt k K g (1 : Fin 3)).isRationalBelow_map hn)
      ((baseChangeCompatible_legs k K g (Fin.castSuccEmb (n := 3))).isRationalBelow_map
        hn)).symm.trans ?_
    rw [hΨ.pentagon]
    exact IsRationalBelow.retractSeries_mul hr
      ((baseChangeCompatible_comulAt k K g (2 : Fin 3)).isRationalBelow_map hn)
      ((baseChangeCompatible_comulAt k K g (0 : Fin 3)).isRationalBelow_map hn)
  · rw [← hE, ← (baseChangeCompatible_tensorPowerMap k K g _).retractSeries_map r,
      ← (baseChangeCompatible_comulAt k K g (1 : Fin 2)).retractSeries_map r,
      ← (baseChangeCompatible_legs k K g (Fin.succAboveEmb (1 : Fin 3))).retractSeries_map r,
      ← (baseChangeCompatible_tensorPowerMap k K g _).retractSeries_map r,
      ← (baseChangeCompatible_legs k K g (Fin.castSuccEmb (n := 2))).retractSeries_map r]
    refine (IsRationalBelow.retractSeries_mul_mul hr
      ((baseChangeCompatible_tensorPowerMap k K g _).isRationalBelow_map hn)
      ((baseChangeCompatible_comulAt k K g (1 : Fin 2)).isRationalBelow_map hER)
      hn).symm.trans ?_
    rw [hΨ.hexagon]
    exact IsRationalBelow.retractSeries_mul_mul hr
      ((baseChangeCompatible_legs k K g (Fin.succAboveEmb (1 : Fin 3))).isRationalBelow_map hER)
      ((baseChangeCompatible_tensorPowerMap k K g _).isRationalBelow_map hn)
      ((baseChangeCompatible_legs k K g (Fin.castSuccEmb (n := 2))).isRationalBelow_map hER)

end LieAlgebra
