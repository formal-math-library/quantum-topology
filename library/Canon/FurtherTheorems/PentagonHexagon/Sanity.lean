/-
Tests of the extension of scalars of formal series and of the coefficient of XY.
-/
import Canon.Associator.Drinfeld.Sanity
import Canon.Lemmas.KashiwaraVergne.AssExtend
import Canon.Lemmas.FurtherTheorems.Furusho.BaseChange
import Canon.FurtherTheorems.PentagonHexagon

/-!
# Tests of the extension of scalars and of the coefficient of `XY`

* A series over `k`, read over `K`, has the same coefficients; so nothing is lost, the letters and
  the values at elements of a `K`-algebra stay the same, and a series over `K` arises in this way
  exactly when all its coefficients lie in `k`.  Group-like series stay group-like, and solutions
  of the pentagon equation remain solutions.
* The extension of scalars is the coefficientwise map of the inclusion `k → K`.
* The coefficient `c₂` tells `XY` from `YX`.  Of a product of two series it is the sum over the
  three ways to cut the word `XY` in two.  For a Drinfeld associator with parameter `μ` it is
  `μ ^ 2 / 24`, so for the Knizhnik–Zamolodchikov associator it is `-π ^ 2 / 6`.
-/

namespace FurtherTheorems.PentagonHexagon.Sanity

open KV Ass

section ExtendScalars

variable {k : Type*} [Field k] (K : Type*) [Field K] [Algebra k K]

/-- **Every word keeps its coefficient.** -/
theorem coeff_extendScalars (φ : Ass k (Fin 2)) (w : List (Fin 2)) :
    coeff w (extendScalars K φ) = algebraMap k K (coeff w φ) := by
  have h : ![FreeAlgebra.ι K 0, FreeAlgebra.ι K 1] = FreeAlgebra.ι K :=
    funext fun i => by fin_cases i <;> rfl
  have h1 := Furusho.repr_freeMap (K := k) (L := K)
    (PowerSeries.coeff w.length (φ : PowerSeries (FreeAlgebra k (Fin 2)))) (FreeMonoid.ofList w)
  rw [Furusho.freeMap, ← h] at h1
  exact h1

/-- Different series over `k` stay different over `K`. -/
theorem extendScalars_injective : Function.Injective (extendScalars (k := k) K) :=
  fun φ ψ h => Ass.ext fun w => (algebraMap k K).injective <| by
    rw [← coeff_extendScalars, ← coeff_extendScalars, h]

/-- The letters are sent to the letters. -/
theorem extendScalars_gen (i : Fin 2) : extendScalars K (gen i : Ass k (Fin 2)) = gen i :=
  Ass.ext fun w => by rw [coeff_extendScalars, coeff_gen, coeff_gen]; split_ifs <;> simp

/-- Products are sent to products. -/
theorem extendScalars_mul (φ ψ : Ass k (Fin 2)) :
    extendScalars K (φ * ψ) = extendScalars K φ * extendScalars K ψ :=
  Subtype.ext (map_mul (PowerSeries.map _) _ _)

/-- Linear combinations are sent to linear combinations, with the coefficients read in `K`. -/
theorem extendScalars_smul_add (c : k) (φ ψ : Ass k (Fin 2)) :
    extendScalars K (c • φ + ψ) = algebraMap k K c • extendScalars K φ + extendScalars K ψ :=
  Ass.ext fun w => by
    rw [coeff_extendScalars, map_add, (coeff w).map_smul, map_add, smul_eq_mul, map_mul, map_add,
      (coeff w).map_smul, coeff_extendScalars, coeff_extendScalars, smul_eq_mul]

/-- Over the field itself nothing happens. -/
theorem extendScalars_self (φ : Ass k (Fin 2)) : extendScalars k φ = φ :=
  Ass.ext fun w => coeff_extendScalars k φ w

/-- Two extensions in succession are one extension. -/
theorem extendScalars_extendScalars (L : Type*) [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] (φ : Ass k (Fin 2)) :
    extendScalars L (extendScalars K φ) = extendScalars L φ :=
  Ass.ext fun w => by
    rw [coeff_extendScalars, coeff_extendScalars, coeff_extendScalars,
      ← IsScalarTower.algebraMap_apply]

/-- **The link with the coefficientwise maps**: the extension of scalars applies the inclusion
`k → K` to the coefficients. -/
theorem extendScalars_eq_mapCoeff (φ : Ass k (Fin 2)) :
    extendScalars K φ = mapCoeff (algebraMap k K).toAddMonoidHom φ :=
  Ass.ext fun w => by rw [coeff_extendScalars, coeff_mapCoeff]; rfl

/-- A series over `K` comes from one over `k` exactly when all its coefficients lie in `k`. -/
theorem exists_extendScalars_eq_iff (ψ : Ass K (Fin 2)) :
    (∃ φ : Ass k (Fin 2), extendScalars K φ = ψ) ↔ ∀ w, coeff w ψ ∈ (algebraMap k K).range := by
  classical
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨φ, rfl⟩ w
    exact ⟨coeff w φ, (coeff_extendScalars K φ w).symm⟩
  · choose c hc using h
    have hc0 : ∀ w, coeff w ψ = 0 → c w = 0 := fun w hw =>
      (algebraMap k K).injective (by rw [hc, hw, map_zero])
    refine ⟨⟨PowerSeries.mk fun d => ∑ w ∈ ((FreeAlgebra.basisFreeMonoid K (Fin 2)).repr
      (PowerSeries.coeff d (ψ : PowerSeries (FreeAlgebra K (Fin 2))))).support,
        c (FreeMonoid.toList w) • FreeAlgebra.basisFreeMonoid k (Fin 2) w, fun d => ?_⟩, ?_⟩
    · rw [PowerSeries.coeff_mk]
      refine Submodule.sum_mem _ fun w hw => Submodule.smul_mem _ _ ?_
      have hl : w.length = d := by
        by_contra hl
        exact (Finsupp.mem_support_iff.1 hw) (repr_coeff_eq_zero ψ hl)
      exact hl ▸ FreeAlgebra.basisFreeMonoid_mem_gradedPart w
    · refine Ass.ext fun w => ?_
      rw [coeff_extendScalars, ← hc w]
      congr 1
      rw [coeff_apply]
      simp only [PowerSeries.coeff_mk, map_sum, map_smul, Module.Basis.repr_self,
        Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero]
      rw [Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · exact (hc0 w (by rw [coeff_apply]; exact Finsupp.notMem_support_iff.1 h)).symm

variable {φ : Ass k (Fin 2)}

/-- The terms of a series over `K` that comes from one over `k`. -/
private theorem component_extendScalars (d : ℕ) :
    GradedCompletion.component (FreeAlgebra.gradedPart K (Fin 2)) d (extendScalars K φ) =
      Furusho.freeMap k K (Fin 2)
        (GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) d φ) :=
  Furusho.component_eq_of_coeff_eq (coeff_extendScalars K φ) d

/-- The value of a series at two elements of a `K`-algebra is the same over `k` and over `K`. -/
theorem eval_extendScalars {S : Type*} [Ring S] [Algebra K S] [Algebra k S] [IsScalarTower k K S]
    (a b : S) : Associator.eval (extendScalars K φ) a b = Associator.eval φ a b := by
  have h := Furusho.map_eval (component_extendScalars K (φ := φ)) (AlgHom.id k S) a b
  rw [AlgHom.id_apply, AlgHom.id_apply] at h
  exact h.symm.trans (congrFun (PowerSeries.map_id (R := S)) _)

/-- A group-like series over `k` is group-like over `K`. -/
theorem isGroupLike_extendScalars (h : Associator.IsGroupLike φ) :
    Associator.IsGroupLike (extendScalars K φ) :=
  Furusho.isGroupLike_of_component_eq (component_extendScalars K) h

/-- A solution of the pentagon equation over `k` is one over `K`. -/
theorem satisfiesPentagon_extendScalars (h : Associator.SatisfiesPentagon φ) :
    Associator.SatisfiesPentagon (extendScalars K φ) :=
  Furusho.satisfiesPentagon_of_component_eq (component_extendScalars K) h

end ExtendScalars

/-- Not every series over the complex numbers is one over the real numbers: `i X` is not. -/
theorem not_exists_extendScalars_eq :
    ¬ ∃ φ : Ass ℝ (Fin 2), extendScalars ℂ φ = Complex.I • gen 0 := by
  rintro ⟨φ, h⟩
  have h1 := congrArg (coeff [0]) h
  rw [coeff_extendScalars, map_smul, coeff_gen, if_pos rfl, smul_eq_mul, mul_one] at h1
  simpa using congrArg Complex.im h1

section Coefficient

variable {k : Type*} [Field k]

/-- The coefficient is `1` for `XY` and `0` for `YX`, `X ^ 2`, `X` and `1`. -/
theorem c₂_words :
    c₂ (gen 0 * gen 1 : Ass k (Fin 2)) = 1 ∧ c₂ (gen 1 * gen 0 : Ass k (Fin 2)) = 0 ∧
      c₂ (gen 0 * gen 0 : Ass k (Fin 2)) = 0 ∧ c₂ (gen 0 : Ass k (Fin 2)) = 0 ∧
      c₂ (1 : Ass k (Fin 2)) = 0 := by
  simp [c₂, coeff_gen_mul, coeff_gen, coeff_one]

/-- The coefficient of a product is the sum over the three ways to cut the word `XY` in two. -/
theorem c₂_mul (φ ψ : Ass k (Fin 2)) :
    c₂ (φ * ψ) = coeff [] φ * c₂ ψ + coeff [0] φ * coeff [1] ψ + c₂ φ * coeff [] ψ := by
  rw [c₂, coeff_mul]
  simp [Finset.sum_range_succ, c₂]

/-- Over an extension field the coefficient is the same. -/
theorem c₂_extendScalars (K : Type*) [Field K] [Algebra k K] (φ : Ass k (Fin 2)) :
    c₂ (extendScalars K φ) = algebraMap k K (c₂ φ) :=
  coeff_extendScalars K φ _

/-- **The value at an associator**: `24 c₂(φ) = μ ^ 2` for a Drinfeld associator `φ` with parameter
`μ`. -/
theorem mul_c₂_of_isDrinfeldAssociator [CharZero k] {μ : k} {φ : Ass k (Fin 2)}
    (h : Associator.IsDrinfeldAssociator μ φ) : 24 * c₂ φ = μ ^ 2 := by
  have hw : ∀ i j : Fin 2, (FreeAlgebra.basisFreeMonoid k (Fin 2)).repr
      (FreeAlgebra.ι k i * FreeAlgebra.ι k j) = Finsupp.single (FreeMonoid.ofList [i, j]) 1 :=
    fun i j => by
      rw [← (FreeAlgebra.basisFreeMonoid k (Fin 2)).repr_self, FreeAlgebra.basisFreeMonoid_apply]
      rfl
  have hne : FreeMonoid.ofList [(0 : Fin 2), 1] ≠ FreeMonoid.ofList [1, 0] := fun h =>
    absurd (congrArg FreeMonoid.toList h) (by decide)
  have h2 : c₂ φ = (24⁻¹ : ℚ) • μ ^ 2 := by
    rw [c₂, coeff_eq_repr_component]
    change (FreeAlgebra.basisFreeMonoid k (Fin 2)).repr
      (GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) 2 φ) _ = _
    rw [Associator.DrinfeldSanity.component_two_of_isDrinfeldAssociator h, map_smul, map_sub, hw,
      hw, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hne, sub_zero, smul_eq_mul, mul_one]
  rw [h2, Rat.smul_def]
  push_cast
  ring

/-- For the Knizhnik–Zamolodchikov associator it is `-π ^ 2 / 6`. -/
theorem c₂_kz : c₂ KZ.phi = -(Real.pi : ℂ) ^ 2 / 6 := by
  have h := mul_c₂_of_isDrinfeldAssociator Associator.DrinfeldSanity.isDrinfeldAssociator_kz
  linear_combination h / 24 + (Real.pi : ℂ) ^ 2 / 6 * Complex.I_sq

end Coefficient

end FurtherTheorems.PentagonHexagon.Sanity
