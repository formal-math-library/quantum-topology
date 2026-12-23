/-
The components of complex valued forms on a complex manifold.
-/
import Canon.Lemmas.DeligneWeight.KaehlerForms.ComplexForms
import Canon.Lemmas.DeligneWeight.KaehlerForms.Types
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hodge.Filtration
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hodge.Forms

/-!
# The types of the forms on a complex manifold

On a manifold with holomorphic charts the components of a smooth complex valued form of the types
`(b, q - b)` are smooth.

## Main definitions

* `FurtherNotions.DeligneWeight.typeProjection hM b q`: the component of type `(b, q - b)`.
* `FurtherNotions.DeligneWeight.hodgeProjection hM a q`: the sum of those with `b ≥ a`.
* `FurtherNotions.DeligneWeight.delForm hM q`: the operator `∂`.
* `FurtherNotions.DeligneWeight.conjForms M q`: the complex conjugation.

## Main results

* `FurtherNotions.DeligneWeight.isType_delForm` and `FurtherNotions.DeligneWeight.isType_sub_delForm`: the
  operators `∂` and `d - ∂` on forms that have a type.
-/

open ComplexConjugate Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight

open FurtherNotions.WeightFiltration

universe u

variable {n : ℕ} {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {q : ℕ}

/-- A complex valued form at a point of a manifold, as an alternating form on the model space. -/
def formAt (x : M) :
    complexForms (𝓡 n) M q →ₗ[ℂ] EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℂ where
  toFun η := η.1 x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The component of type `(b, q - b)` of a smooth complex valued form. -/
def typeProjection (hM : CommutesWithCharts J M) (b q : ℕ) :
    complexForms (𝓡 n) M q →ₗ[ℂ] complexForms (𝓡 n) M q where
  toFun η := ⟨fun x => typePart J b (formAt x η), fun x₀ => by
    let T : (EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℂ) →L[ℝ]
        EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℂ :=
      ⟨(typePart J b).restrictScalars ℝ, continuous_typePart b⟩
    refine (T.contDiff.comp_contDiffOn (η.2 x₀)).congr fun z hz => ?_
    exact (typePart_compContinuousLinearMap (J := J) (J' := J)
      (L := tangentCoordChange (𝓡 n) x₀ _ _)
      (hM x₀ _ _ ((extChartAt (𝓡 n) x₀).map_target hz) (mem_extChartAt_source _)) b
        (formAt ((extChartAt (𝓡 n) x₀).symm z) η)).symm⟩
  map_add' η θ := Subtype.ext <| funext fun x => map_add (typePart J b) _ _
  map_smul' c η := Subtype.ext <| funext fun x => map_smul (typePart J b) _ _

/-- Two smooth complex valued forms are equal if they are so at every point. -/
theorem ext_formAt {η θ : complexForms (𝓡 n) M q} (h : ∀ x, formAt x η = formAt x θ) : η = θ :=
  Subtype.ext (funext h)

/-- The operator `∂` on smooth complex valued forms. -/
def delForm (hM : CommutesWithCharts J M) (q : ℕ) :
    complexForms (𝓡 n) M q →ₗ[ℂ] complexForms (𝓡 n) M (q + 1) :=
  (complexFormsEquiv (𝓡 n) M (q + 1)).symm ∘ₗ del (formDeriv (𝓡 n) M) (conjFormDeriv hM) q ∘ₗ
    (complexFormsEquiv (𝓡 n) M q).toLinearMap

theorem complexFormsEquiv_delForm (hM : CommutesWithCharts J M) (η : complexForms (𝓡 n) M q) :
    complexFormsEquiv (𝓡 n) M (q + 1) (delForm hM q η) =
      del (formDeriv (𝓡 n) M) (conjFormDeriv hM) q (complexFormsEquiv (𝓡 n) M q η) :=
  LinearEquiv.apply_symm_apply _ _

variable (M) in
/-- The complex conjugate of smooth complex valued forms. -/
def conjForms (q : ℕ) : complexForms (𝓡 n) M q →ₛₗ[starRingEnd ℂ] complexForms (𝓡 n) M q where
  toFun η := ⟨fun x => conjForm (formAt x η),
    isSmoothForm_comp_continuousLinearMap (Complex.conjCLE : ℂ →L[ℝ] ℂ) η.2⟩
  map_add' _ _ := Subtype.ext <| funext fun _ => ContinuousAlternatingMap.ext fun _ =>
    map_add (starRingEnd ℂ) _ _
  map_smul' _ _ := Subtype.ext <| funext fun _ => ContinuousAlternatingMap.ext fun _ =>
    map_mul (starRingEnd ℂ) _ _

theorem conjForms_conjForms (η : complexForms (𝓡 n) M q) : conjForms M q (conjForms M q η) = η :=
  ext_formAt fun x => ContinuousAlternatingMap.ext fun v => Complex.conj_conj (formAt x η v)

/-- The exterior derivative commutes with the conjugation. -/
theorem complexFormDeriv_conjForms (η : complexForms (𝓡 n) M q) :
    complexFormDeriv (𝓡 n) M q (conjForms M q η) =
      conjForms M (q + 1) (complexFormDeriv (𝓡 n) M q η) :=
  Subtype.ext <| funext fun x =>
    extDeriv_comp_continuousLinearMap (Complex.conjCLE : ℂ →L[ℝ] ℂ) η.2 x

theorem complexFormsEquiv_conjForms (η : complexForms (𝓡 n) M q) :
    complexFormsEquiv (𝓡 n) M q (conjForms M q η) =
      Complexification.conj _ (complexFormsEquiv (𝓡 n) M q η) :=
  Prod.ext rfl rfl

/-- The conjugate of `∂`. -/
theorem conjForms_delForm (hM : CommutesWithCharts J M) (η : complexForms (𝓡 n) M q) :
    conjForms M (q + 1) (delForm hM q η) =
      complexFormDeriv (𝓡 n) M q (conjForms M q η) - delForm hM q (conjForms M q η) := by
  refine (complexFormsEquiv (𝓡 n) M (q + 1)).injective ?_
  rw [map_sub, complexFormsEquiv_conjForms, complexFormsEquiv_delForm, complexFormsEquiv_delForm,
    complexFormsEquiv_complexFormDeriv, complexFormsEquiv_conjForms]
  exact conj_del (X := fun q => smoothForms (𝓡 n) M q) _

/-- A complex valued form that the rotation by `e^i` multiplies by a number. -/
theorem map_formRotation_eq_iff (hM : CommutesWithCharts J M) {η : complexForms (𝓡 n) M q} {c : ℂ} :
    Complexification.map (formRotation hM q) (complexFormsEquiv (𝓡 n) M q η) =
        c • complexFormsEquiv (𝓡 n) M q η ↔
      ∀ x v, formAt x η (fun i => complexSMul J rotationNumber (v i)) = c * formAt x η v := by
  have h : complexSMul J rotationNumber = rotationMap J 1 := by
    rw [complexSMul, rotationMap, rotationNumber, Complex.exp_re, Complex.exp_im]
    simp
  rw [h, ← map_smul]
  constructor
  · intro h1 x v
    exact Complex.ext
      (congrArg (fun u : Complexification (smoothForms (𝓡 n) M q) => u.1.1 x v) h1)
      (congrArg (fun u : Complexification (smoothForms (𝓡 n) M q) => u.2.1 x v) h1)
  · intro h1
    refine Prod.ext (Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => ?_))
      (Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => ?_))
    · exact congrArg Complex.re (h1 x v)
    · exact congrArg Complex.im (h1 x v)

/-- The operator `∂` on forms of type `(b, q - b)`. -/
theorem isType_delForm (hM : CommutesWithCharts J M) (hJ : ∀ v, J (J v) = -v) {b : ℕ} (hb : b ≤ q)
    {η : complexForms (𝓡 n) M q} (hη : ∀ x, IsType J b (formAt x η)) (x : M) :
    IsType J (b + 1) (formAt x (delForm hM q η)) := by
  have h1 := rotate_del (X := fun q => smoothForms (𝓡 n) M q) (R := formRotation hM)
    (d := formDeriv (𝓡 n) M) (c := conjFormDeriv hM)
    (fun q η => Subtype.ext (extDeriv_rotationMap hM hJ η.2))
    (fun q η => Subtype.ext (conjDeriv_rotationMap hM hJ η.2)) (complexFormsEquiv (𝓡 n) M q η)
  rw [(map_formRotation_eq_iff hM).2 fun x v => hη x rotationNumber v, map_smul, smul_smul,
    ← complexFormsEquiv_delForm, map_formRotation_eq_iff] at h1
  refine isType_of_apply_eq hJ (Nat.succ_le_succ hb) (c := rotationNumber) (fun i hi h => ?_)
    fun v => (h1 x v).trans ?_
  · have h2 (j : ℕ) (hj : j ≤ q + 1) : rotationNumber ^ j * conj rotationNumber ^ (q + 1 - j) =
        (rotationNumber ^ 2) ^ (j : ℤ) * (rotationNumber ^ (q + 1))⁻¹ := by
      have h3 : rotationNumber ^ (q + 1) = rotationNumber ^ j * rotationNumber ^ (q + 1 - j) := by
        rw [← pow_add, Nat.add_sub_cancel' hj]
      have := rotationNumber_ne_zero
      rw [conj_rotationNumber, h3, inv_pow, zpow_natCast, ← pow_mul, mul_comm 2, pow_mul, pow_two]
      field_simp
    rw [h2 i hi, h2 (b + 1) (Nat.succ_le_succ hb)] at h
    exact_mod_cast injective_rotationNumber_zpow
      (mul_right_cancel₀ (inv_ne_zero (pow_ne_zero _ rotationNumber_ne_zero)) h)
  · rw [Nat.succ_sub_succ, pow_succ]
    ring

/-- The operator `d - ∂` on forms of type `(b, q - b)`. -/
theorem isType_sub_delForm (hM : CommutesWithCharts J M) (hJ : ∀ v, J (J v) = -v) {b : ℕ}
    (hb : b ≤ q) {η : complexForms (𝓡 n) M q} (hη : ∀ x, IsType J b (formAt x η)) (x : M) :
    IsType J b (formAt x (complexFormDeriv (𝓡 n) M q η - delForm hM q η)) := by
  have h1 : complexFormDeriv (𝓡 n) M q η - delForm hM q η =
      conjForms M (q + 1) (delForm hM q (conjForms M q η)) := by
    rw [conjForms_delForm, conjForms_conjForms]
  have h2 := (isType_delForm hM hJ (Nat.sub_le q b) (η := conjForms M q η)
    (fun x => (hη x).conjForm hb) x).conjForm (by omega)
  rw [h1]
  rwa [show q + 1 - (q - b + 1) = b by omega] at h2

/-- Linear maps on the smooth complex valued forms are equal if they are so on the forms that have a
type. -/
theorem map_eq_of_isType (hM : CommutesWithCharts J M) (hJ : ∀ v, J (J v) = -v) {X : Type*}
    [AddCommGroup X] [Module ℂ X] {f g : complexForms (𝓡 n) M q →ₗ[ℂ] X}
    (h : ∀ b ≤ q, ∀ η, (∀ x, IsType J b (formAt x η)) → f η = g η) (η) : f η = g η := by
  have h1 : η = ∑ b ∈ Finset.range (q + 1), typeProjection hM b q η := ext_formAt fun x => by
    rw [map_sum]
    exact (sum_typePart (J := J) (formAt x η)).symm
  rw [h1, map_sum, map_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
  exact h b hb' _ fun x => isType_typePart hJ hb' _

/-- The sum of the components of the types `(b, q - b)` with `b ≥ a`. -/
def hodgeProjection (hM : CommutesWithCharts J M) (a q : ℕ) :
    complexForms (𝓡 n) M q →ₗ[ℂ] complexForms (𝓡 n) M q :=
  ∑ b ∈ Finset.Ico a (q + 1), typeProjection hM b q

theorem formAt_hodgeProjection (hM : CommutesWithCharts J M) (a : ℕ) (η : complexForms (𝓡 n) M q)
    (x : M) : formAt x (hodgeProjection hM a q η) = hodgePart J a (formAt x η) := by
  rw [hodgeProjection, LinearMap.sum_apply, map_sum, hodgePart_apply]
  rfl

end FurtherNotions.DeligneWeight
