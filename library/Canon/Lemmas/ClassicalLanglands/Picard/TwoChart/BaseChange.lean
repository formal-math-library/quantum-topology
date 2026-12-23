import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.ChartBaseChange
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Operations

/-!
# Change of base for bundles on two charts

A bundle over `R` pulls back to every `R`-algebra, chart by chart; on each chart this is the
extension of scalars along `R → R'`.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard

section Chart

variable {k : Type u} [CommRing k] {R : Type u} [CommRing R] [Algebra k R] (R' : Type u)
  [CommRing R'] [Algebra k R'] [Algebra R R'] [IsScalarTower k R R']
  (A : Type u) [CommRing A] [Algebra k A]

/-- The functions on a chart over `R'` as an algebra over those over `R`. -/
@[reducible]
noncomputable def chartAlgebra : Algebra (R ⊗[k] A) (R' ⊗[k] A) :=
  (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R R') (AlgHom.id k A)).toRingHom.toAlgebra

variable {A} {M₀ : Type u} [AddCommGroup M₀] [Module (R ⊗[k] A) M₀] [Module R M₀]
  [IsScalarTower R (R ⊗[k] A) M₀]

set_option linter.unusedSectionVars false in
/-- Extension of scalars of a module on a chart along the chart's algebras is extension of
scalars along the base. -/
theorem bijective_chart_baseChange :
    letI := chartAlgebra (k := k) (R := R) R' A
    ∃ e : R' ⊗[R] M₀ ≃ (R' ⊗[k] A) ⊗[R ⊗[k] A] M₀,
      (∀ s m, e (s ⊗ₜ m) = (s ⊗ₜ[k] (1 : A)) ⊗ₜ[R ⊗[k] A] m) ∧
        ∀ x y, e (x + y) = e x + e y := by
  let := chartAlgebra (k := k) (R := R) R' A
  have hsmul : ∀ (r : R) (a : A) (c : R' ⊗[k] A),
      (r ⊗ₜ[k] a : R ⊗[k] A) • c = (algebraMap R R' r ⊗ₜ[k] a) * c := fun r a c ↦ rfl
  -- the inverse, defined first on `R' ⊗ A`
  let g : R' ⊗[k] A →+ M₀ →+ R' ⊗[R] M₀ := TensorProduct.liftAddHom
    { toFun := fun s ↦
        { toFun := fun a ↦
            { toFun := fun m ↦ s ⊗ₜ[R] (((1 : R) ⊗ₜ[k] a) • m)
              map_zero' := by rw [smul_zero, TensorProduct.tmul_zero]
              map_add' := fun m m' ↦ by rw [smul_add, TensorProduct.tmul_add] }
          map_zero' := AddMonoidHom.ext fun m ↦ by simp
          map_add' := fun a a' ↦ AddMonoidHom.ext fun m ↦ by
            simp [TensorProduct.tmul_add, add_smul] }
      map_zero' := by ext; simp
      map_add' := fun s s' ↦ by ext; simp [TensorProduct.add_tmul] }
    fun c s a ↦ AddMonoidHom.ext fun m ↦ by
      change (c • s) ⊗ₜ[R] (((1 : R) ⊗ₜ[k] a) • m) = s ⊗ₜ[R] (((1 : R) ⊗ₜ[k] (c • a)) • m)
      rw [← IsScalarTower.algebraMap_smul R c s, TensorProduct.smul_tmul, ← smul_assoc,
        IsScalarTower.algebraMap_smul, TensorProduct.tmul_smul c (1 : R) a]
  have hg : ∀ (s : R') (a : A) (m : M₀), g (s ⊗ₜ a) m = s ⊗ₜ[R] (((1 : R) ⊗ₜ[k] a) • m) :=
    fun _ _ _ ↦ rfl
  have hbal : ∀ (x : R ⊗[k] A) (c : R' ⊗[k] A) (m : M₀), g (x • c) m = g c (x • m) := by
    intro x c m
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [add_smul, add_smul, map_add, map_add, AddMonoidHom.add_apply, hx, hy]
    | tmul r a =>
      induction c using TensorProduct.induction_on with
      | zero => simp
      | add c c' hc hc' =>
        rw [smul_add, map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, hc, hc']
      | tmul s a' =>
        rw [hsmul, Algebra.TensorProduct.tmul_mul_tmul, hg, hg, ← Algebra.smul_def,
          TensorProduct.smul_tmul, ← smul_assoc, smul_smul]
        congr 2
        rw [TensorProduct.smul_tmul', Algebra.TensorProduct.tmul_mul_tmul]
        simp [mul_comm]
  let inv := TensorProduct.liftAddHom g hbal
  let toFun : R' ⊗[R] M₀ →+ (R' ⊗[k] A) ⊗[R ⊗[k] A] M₀ := TensorProduct.liftAddHom
    { toFun := fun s ↦
        { toFun := fun m ↦ (s ⊗ₜ[k] (1 : A)) ⊗ₜ[R ⊗[k] A] m
          map_zero' := TensorProduct.tmul_zero _ _
          map_add' := TensorProduct.tmul_add _ }
      map_zero' := AddMonoidHom.ext fun m ↦ by simp
      map_add' := fun s s' ↦ AddMonoidHom.ext fun m ↦ by simp [TensorProduct.add_tmul] }
    fun r s m ↦ by
      change ((r • s) ⊗ₜ[k] (1 : A)) ⊗ₜ[R ⊗[k] A] m = (s ⊗ₜ[k] (1 : A)) ⊗ₜ[R ⊗[k] A] (r • m)
      rw [show r • m = (r ⊗ₜ[k] (1 : A) : R ⊗[k] A) • m by
          rw [← IsScalarTower.algebraMap_smul (R ⊗[k] A) r m]; rfl,
        ← TensorProduct.smul_tmul, hsmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        Algebra.smul_def]
  refine ⟨⟨toFun, inv, fun z ↦ ?_, fun z ↦ ?_⟩, fun _ _ ↦ rfl, map_add toFun⟩
  · induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => rw [map_add, map_add, hz, hz']
    | tmul s m =>
      change g (s ⊗ₜ 1) m = _
      rw [hg, ← Algebra.TensorProduct.one_def, one_smul]
  · induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => rw [map_add, map_add, hz, hz']
    | tmul c m =>
      induction c using TensorProduct.induction_on with
      | zero => simp
      | add c c' hc hc' => rw [TensorProduct.add_tmul, map_add, map_add, hc, hc']
      | tmul s a =>
        change (s ⊗ₜ[k] (1 : A)) ⊗ₜ[R ⊗[k] A] (((1 : R) ⊗ₜ[k] a) • m) = _
        rw [← TensorProduct.smul_tmul, hsmul, Algebra.TensorProduct.tmul_mul_tmul, map_one,
          one_mul, mul_one]

end Chart

namespace TwoChartCurve.Bundle

variable {k : Type u} [Field k] {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]
  (L : C.Bundle R) (R' : Type u) [CommRing R'] [Algebra k R'] [Algebra R R'] [IsScalarTower k R R']

/-- The pullback of a bundle to an `R`-algebra. -/
noncomputable def baseChange : C.Bundle R' :=
  letI := chartAlgebra (k := k) (R := R) R' C.A₀
  letI := chartAlgebra (k := k) (R := R) R' C.A₁
  letI := chartAlgebra (k := k) (R := R) R' C.A
  haveI : SMulCommClass (R ⊗[k] C.A₀) R' (R' ⊗[k] C.A₀) :=
    ⟨fun a s x ↦ by simp only [Algebra.smul_def]; ring⟩
  haveI : SMulCommClass (R ⊗[k] C.A₁) R' (R' ⊗[k] C.A₁) :=
    ⟨fun a s x ↦ by simp only [Algebra.smul_def]; ring⟩
  haveI : SMulCommClass (R ⊗[k] C.A) R' (R' ⊗[k] C.A) :=
    ⟨fun a s x ↦ by simp only [Algebra.smul_def]; ring⟩
  have hcomm₀ : ∀ a, C.res₀ R' (algebraMap (R ⊗[k] C.A₀) (R' ⊗[k] C.A₀) a) =
      algebraMap (R ⊗[k] C.A) (R' ⊗[k] C.A) (C.res₀ R a) := fun a ↦ by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | tmul r a => rfl
  have hcomm₁ : ∀ a, C.res₁ R' (algebraMap (R ⊗[k] C.A₁) (R' ⊗[k] C.A₁) a) =
      algebraMap (R ⊗[k] C.A) (R' ⊗[k] C.A) (C.res₁ R a) := fun a ↦ by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | tmul r a => rfl
  have hv : (C.coord R' : R' ⊗[k] C.A) =
      algebraMap (R ⊗[k] C.A) (R' ⊗[k] C.A) (C.coord R : R ⊗[k] C.A) := by
    simp [coord, RingHom.algebraMap_toAlgebra]
  have hv' : (↑(C.coord R')⁻¹ : R' ⊗[k] C.A) =
      algebraMap (R ⊗[k] C.A) (R' ⊗[k] C.A) (↑(C.coord R)⁻¹ : R ⊗[k] C.A) := by
    simp [coord, RingHom.algebraMap_toAlgebra]
  have h₀ := L.isLocalChart₀.baseChange hcomm₀ (C.res₀_injective R') hv (C.exists_pow_res₀ R')
  have h₁ := L.isLocalChart₁.baseChange hcomm₁ (C.res₁_injective R') hv' (C.exists_pow_res₁ R')
  { M₀ := (R' ⊗[k] C.A₀) ⊗[R ⊗[k] C.A₀] L.M₀
    M₁ := (R' ⊗[k] C.A₁) ⊗[R ⊗[k] C.A₁] L.M₁
    M := (R' ⊗[k] C.A) ⊗[R ⊗[k] C.A] L.M
    ι₀ := L.isLocalChart₀.baseChangeMap hcomm₀
    ι₁ := L.isLocalChart₁.baseChangeMap hcomm₁
    map_smul₀ := h₀.map_smul
    map_smul₁ := h₁.map_smul
    injective₀ := h₀.injective
    injective₁ := h₁.injective
    exists_pow₀ := h₀.exists_pow
    exists_pow₁ := h₁.exists_pow }

end TwoChartCurve.Bundle

end ClassicalLanglands.Picard
