import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# The two-term complex of a pulled back bundle

The Čech complex of the pullback of a bundle to an algebra `R'` is the extension of scalars of
its Čech complex. When it is surjective, so is every pullback, and the sections commute with
change of base.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard

section Chart

variable {k : Type u} [CommRing k] {R : Type u} [CommRing R] [Algebra k R] (R' : Type u)
  [CommRing R'] [Algebra k R'] [Algebra R R'] [IsScalarTower k R R']
  (A : Type u) [CommRing A] [Algebra k A]

attribute [local instance] chartAlgebra

theorem smulCommClass_chart : SMulCommClass (R ⊗[k] A) R' (R' ⊗[k] A) :=
  ⟨fun a s x ↦ by simp only [Algebra.smul_def]; ring⟩

attribute [local instance] smulCommClass_chart

variable {A} {M : Type u} [AddCommGroup M] [Module (R ⊗[k] A) M] [Module R M]
  [IsScalarTower R (R ⊗[k] A) M]

/-- Extending a module on a chart along the base is extending it along the rings of the chart. -/
noncomputable def chartEquiv : R' ⊗[R] M ≃ₗ[R'] (R' ⊗[k] A) ⊗[R ⊗[k] A] M :=
  let e := (bijective_chart_baseChange (k := k) (R := R) R' (A := A) (M₀ := M)).choose
  have he := (bijective_chart_baseChange (k := k) (R := R) R' (A := A) (M₀ := M)).choose_spec
  { e with
    map_add' := he.2
    map_smul' := fun s z ↦ by
      change e (s • z) = s • e z
      induction z using TensorProduct.induction_on with
      | zero =>
        have h0 : e 0 = 0 := by simpa using he.2 0 0
        rw [smul_zero, h0, smul_zero]
      | add z z' hz hz' => rw [smul_add, he.2, hz, hz', he.2, smul_add]
      | tmul s' m =>
        rw [TensorProduct.smul_tmul', he.1, he.1, TensorProduct.smul_tmul',
          TensorProduct.smul_tmul'] }

theorem chartEquiv_tmul (s : R') (m : M) :
    chartEquiv (A := A) R' (s ⊗ₜ[R] m) = (s ⊗ₜ[k] (1 : A)) ⊗ₜ[R ⊗[k] A] m :=
  (bijective_chart_baseChange (k := k) (R := R) R' (A := A) (M₀ := M)).choose_spec.1 s m

end Chart

namespace TwoChartCurve.Bundle

attribute [local instance] chartAlgebra smulCommClass_chart

variable {k : Type u} [Field k] {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]
  (L : C.Bundle R) (R' : Type u) [CommRing R'] [Algebra k R'] [Algebra R R'] [IsScalarTower k R R']

/-- The sections of a pullback over the first chart. -/
noncomputable def baseChangeEquiv₀ : R' ⊗[R] L.M₀ ≃ₗ[R'] (L.baseChange R').M₀ :=
  chartEquiv R'

/-- The sections of a pullback over the second chart. -/
noncomputable def baseChangeEquiv₁ : R' ⊗[R] L.M₁ ≃ₗ[R'] (L.baseChange R').M₁ :=
  chartEquiv R'

/-- The sections of a pullback over the overlap. -/
noncomputable def baseChangeEquiv : R' ⊗[R] L.M ≃ₗ[R'] (L.baseChange R').M :=
  chartEquiv R'

/-- The pairs of sections of a pullback on the two charts. -/
noncomputable def baseChangeProd :
    R' ⊗[R] (L.M₀ × L.M₁) ≃ₗ[R'] (L.baseChange R').M₀ × (L.baseChange R').M₁ :=
  TensorProduct.prodRight R R' R' L.M₀ L.M₁ ≪≫ₗ
    (L.baseChangeEquiv₀ R').prodCongr (L.baseChangeEquiv₁ R')

theorem baseChangeProd_tmul (s : R') (p : L.M₀ × L.M₁) :
    L.baseChangeProd R' (s ⊗ₜ p) =
      (L.baseChangeEquiv₀ R' (s ⊗ₜ p.1), L.baseChangeEquiv₁ R' (s ⊗ₜ p.2)) := by
  simp [baseChangeProd]

theorem baseChange_ι₀ (s : R') (p : L.M₀) :
    (L.baseChange R').ι₀ (L.baseChangeEquiv₀ R' (s ⊗ₜ p)) =
      L.baseChangeEquiv R' (s ⊗ₜ L.ι₀ p) := by
  simp only [baseChangeEquiv₀, baseChangeEquiv]
  erw [chartEquiv_tmul, chartEquiv_tmul]
  change C.res₀ R' (s ⊗ₜ 1) ⊗ₜ[R ⊗[k] C.A] L.ι₀ p = (s ⊗ₜ 1) ⊗ₜ[R ⊗[k] C.A] L.ι₀ p
  simp

theorem baseChange_ι₁ (s : R') (p : L.M₁) :
    (L.baseChange R').ι₁ (L.baseChangeEquiv₁ R' (s ⊗ₜ p)) =
      L.baseChangeEquiv R' (s ⊗ₜ L.ι₁ p) := by
  simp only [baseChangeEquiv₁, baseChangeEquiv]
  erw [chartEquiv_tmul, chartEquiv_tmul]
  change C.res₁ R' (s ⊗ₜ 1) ⊗ₜ[R ⊗[k] C.A] L.ι₁ p = (s ⊗ₜ 1) ⊗ₜ[R ⊗[k] C.A] L.ι₁ p
  simp

/-- The Čech complex of a pullback is the extension of scalars of the Čech complex. -/
theorem cech_baseChange (z : R' ⊗[R] (L.M₀ × L.M₁)) :
    (L.baseChange R').cech (L.baseChangeProd R' z) =
      L.baseChangeEquiv R' (L.cech.baseChange R' z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul s p =>
    rw [baseChangeProd_tmul, LinearMap.baseChange_tmul]
    simp [cech, baseChange_ι₀, baseChange_ι₁, TensorProduct.tmul_add]

theorem surjective_cech_baseChange_iff :
    Function.Surjective (L.baseChange R').cech ↔ Function.Surjective (L.cech.baseChange R') := by
  have h : (L.baseChange R').cech ∘ L.baseChangeProd R' =
      L.baseChangeEquiv R' ∘ L.cech.baseChange R' := funext (L.cech_baseChange R')
  rw [← (L.baseChangeProd R').surjective.of_comp_iff (L.baseChange R').cech, h,
    Function.Surjective.of_comp_iff' (L.baseChangeEquiv R').bijective]

variable {L}

/-- Surjectivity of the Čech complex is stable under change of base. -/
theorem surjective_cech_baseChange (h : Function.Surjective L.cech) :
    Function.Surjective (L.baseChange R').cech :=
  (L.surjective_cech_baseChange_iff R').2 (LinearMap.lTensor_surjective R' h)

/-- When the Čech complex is surjective the sections commute with change of base. -/
theorem exists_ker_baseChange (h : Function.Surjective L.cech) :
    ∃ e : R' ⊗[R] LinearMap.ker L.cech ≃ₗ[R'] LinearMap.ker (L.baseChange R').cech,
      ∀ s c, (e (s ⊗ₜ c)).1 = L.baseChangeProd R' (s ⊗ₜ c.1) := by
  have := L.projective_overlap
  obtain ⟨hinj, hrange⟩ := DetCohomology.Lattice.baseChange_ker (R := R) h R'
  have hmem : ∀ z, L.baseChangeProd R' ((LinearMap.ker L.cech).subtype.baseChange R' z) ∈
      LinearMap.ker (L.baseChange R').cech := fun z ↦ by
    rw [LinearMap.mem_ker, cech_baseChange,
      show L.cech.baseChange R' ((LinearMap.ker L.cech).subtype.baseChange R' z) = 0 from
        hrange.le ⟨z, rfl⟩, map_zero]
  refine ⟨LinearEquiv.ofBijective (((L.baseChangeProd R').toLinearMap.comp
    ((LinearMap.ker L.cech).subtype.baseChange R')).codRestrict _ hmem)
      ⟨fun z w hzw ↦ hinj ((L.baseChangeProd R').injective (congrArg Subtype.val hzw)),
        fun ⟨y, hy⟩ ↦ ?_⟩, fun s c ↦ rfl⟩
  obtain ⟨z, rfl⟩ := (L.baseChangeProd R').surjective y
  rw [LinearMap.mem_ker, cech_baseChange, LinearEquiv.map_eq_zero_iff] at hy
  obtain ⟨w, rfl⟩ := hrange.ge hy
  exact ⟨w, rfl⟩

end TwoChartCurve.Bundle

end ClassicalLanglands.Picard
