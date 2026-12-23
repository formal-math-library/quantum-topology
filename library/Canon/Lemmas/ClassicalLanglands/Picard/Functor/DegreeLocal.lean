import Canon.Lemmas.ClassicalLanglands.Picard.Functor.ChartIndex

/-!
# The degree is locally constant

If a class over `R` has degree `d` at a point of `R` with values in a field, it has degree `d` at
all such points near it, as it is there in a chart of degree `d`.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.exists_euler_baseChange_eq_near`.
-/

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] [IsAlgClosed k] {C : TwoChartCurve k} {R : Type u} [CommRing R]
  [Algebra k R]

/-- The degree of a class at the points of the base with values in fields is locally constant. -/
theorem exists_euler_baseChange_eq_near (a : C.BundleClass R) {K : Type u} [Field K] [Algebra k K]
    [Algebra R K] [IsScalarTower k R K] (d : ℤ)
    (h : (BundleClass.baseChange K a).euler = (1 : C.BundleClass K).euler + d) :
    ∃ r, algebraMap R K r ≠ 0 ∧ ∀ (K' : Type u) [Field K'] [Algebra k K'] [Algebra R K']
      [IsScalarTower k R K'], algebraMap R K' r ≠ 0 →
        (BundleClass.baseChange K' a).euler = (1 : C.BundleClass K').euler + d := by
  obtain ⟨i, hi⟩ := exists_chartIndex d h
  obtain ⟨r, hr, hin⟩ := inChartClass_near i.isGeneratingLocus hi
  obtain ⟨χ, hχ⟩ := (inChartClass_iff_exists_algHom i.isGeneratingLocus).1 hin
  refine ⟨r, hr, fun K' _ _ _ _ hr' ↦ ?_⟩
  let : Algebra (Localization.Away r) K' :=
    (IsLocalization.Away.lift r (isUnit_iff_ne_zero.2 hr') :
      Localization.Away r →+* K').toAlgebra
  have : IsScalarTower R (Localization.Away r) K' :=
    .of_algebraMap_eq fun z ↦ (IsLocalization.Away.lift_eq r _ z).symm
  have : IsScalarTower k (Localization.Away r) K' := .of_algebraMap_eq fun z ↦ by
    rw [IsScalarTower.algebraMap_apply k R (Localization.Away r),
      ← IsScalarTower.algebraMap_apply R (Localization.Away r) K',
      ← IsScalarTower.algebraMap_apply k R K']
  let : Algebra i.ring (Localization.Away r) := χ.toRingHom.toAlgebra
  have : IsScalarTower k i.ring (Localization.Away r) :=
    .of_algebraMap_eq fun z ↦ (χ.commutes z).symm
  let : Algebra i.ring K' :=
    ((algebraMap (Localization.Away r) K').comp χ.toRingHom).toAlgebra
  have : IsScalarTower i.ring (Localization.Away r) K' := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k i.ring K' := .of_algebraMap_eq fun z ↦
    ((congrArg (algebraMap (Localization.Away r) K') (χ.commutes z)).trans
      (IsScalarTower.algebraMap_apply k (Localization.Away r) K' z).symm).symm
  have hχ' : BundleClass.baseChange (Localization.Away r) i.cls =
      BundleClass.baseChange (Localization.Away r) a := hχ
  rw [← BundleClass.baseChange_baseChange (Localization.Away r) K' a, ← hχ',
    BundleClass.baseChange_baseChange, i.euler_baseChange_cls]

end ClassicalLanglands.Picard.TwoChartCurve
