import Canon.Lemmas.ClassicalLanglands.Picard.DualBaseChange
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.CechBaseChange

/-!
# Evaluation at a section of a module on a chart after change of base

The maps `(f, a) ↦ f(m) + a t` and `(a, f) ↦ ∑ aⱼ ⊗ bⱼ + f(m)` of a finite projective module on a
chart become, after change of base, the same maps of the extended module.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard

variable {k : Type u} [CommRing k] {R : Type u} [CommRing R] [Algebra k R] (R' : Type u)
  [CommRing R'] [Algebra k R'] [Algebra R R'] [IsScalarTower k R R']
  {A : Type u} [CommRing A] [Algebra k A]

attribute [local instance] chartAlgebra smulCommClass_chart

/-- The functions on a chart over `R'` are the extension of those over `R`. -/
noncomputable def chartRingEquiv : R' ⊗[R] (R ⊗[k] A) ≃ₗ[R'] R' ⊗[k] A :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange k R R' R' A

theorem chartRingEquiv_tmul (s : R') (x : R ⊗[k] A) :
    chartRingEquiv R' (s ⊗ₜ[R] x) =
      (s ⊗ₜ[k] (1 : A)) * algebraMap (R ⊗[k] A) (R' ⊗[k] A) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [TensorProduct.tmul_add, map_add, hx, hy, map_add, mul_add]
  | tmul r a =>
    simp [chartRingEquiv, RingHom.algebraMap_toAlgebra, Algebra.smul_def, mul_comm]

variable {M : Type u} [AddCommGroup M] [Module (R ⊗[k] A) M] [Module R M]
  [IsScalarTower R (R ⊗[k] A) M] [Module.Finite (R ⊗[k] A) M] [Module.Projective (R ⊗[k] A) M]

/-- Forms on a module on a chart commute with change of base. -/
noncomputable def chartDualEquiv : R' ⊗[R] Module.Dual (R ⊗[k] A) M ≃ₗ[R']
    Module.Dual (R' ⊗[k] A) ((R' ⊗[k] A) ⊗[R ⊗[k] A] M) :=
  chartEquiv R' ≪≫ₗ
    (LinearEquiv.ofBijective (dualBaseChange (R' ⊗[k] A) M)
      (bijective_dualBaseChange (R' ⊗[k] A) M)).restrictScalars R'

omit [Module R M] [IsScalarTower R (R ⊗[k] A) M] in
theorem chartDualEquiv_tmul (s : R') (f : Module.Dual (R ⊗[k] A) M) (m : M) :
    chartDualEquiv R' (s ⊗ₜ[R] f) ((1 : R' ⊗[k] A) ⊗ₜ[R ⊗[k] A] m) =
      chartRingEquiv R' (s ⊗ₜ[R] f m) := by
  rw [chartRingEquiv_tmul, chartDualEquiv, LinearEquiv.trans_apply, chartEquiv_tmul,
    LinearEquiv.restrictScalars_apply, LinearEquiv.ofBijective_apply, dualBaseChange_tmul,
    Algebra.smul_def, mul_one]

/-- The map `(f, a) ↦ f(m) + a t`. -/
noncomputable def evalMap (m : M) (t : A) :
    (Module.Dual (R ⊗[k] A) M × (R ⊗[k] A)) →ₗ[R] R ⊗[k] A :=
  ((Module.Dual.eval _ M m).restrictScalars R).coprod
    (LinearMap.mulRight R ((1 : R) ⊗ₜ[k] t))

omit [Module.Finite (R ⊗[k] A) M] [Module.Projective (R ⊗[k] A) M] [Module R M]
  [IsScalarTower R (R ⊗[k] A) M] in
theorem surjective_evalMap_iff (m : M) (t : A) :
    Function.Surjective (evalMap (k := k) (R := R) m t) ↔
      LinearMap.range (Module.Dual.eval (R ⊗[k] A) M m) ⊔ Ideal.span {(1 : R) ⊗ₜ[k] t} = ⊤ := by
  refine ⟨fun h ↦ eq_top_iff.2 fun x _ ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨⟨f, a⟩, rfl⟩ := h x
    exact Submodule.add_mem_sup ⟨f, rfl⟩ (Ideal.mem_span_singleton'.2 ⟨a, rfl⟩)
  · obtain ⟨_, ⟨f, rfl⟩, y, hy, rfl⟩ := Submodule.mem_sup.1 (h ▸ Submodule.mem_top : x ∈ _)
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    exact ⟨(f, a), rfl⟩

omit [Module R M] [IsScalarTower R (R ⊗[k] A) M] in
/-- `evalMap` commutes with change of base. -/
theorem evalMap_baseChange (m : M) (t : A)
    (z : R' ⊗[R] (Module.Dual (R ⊗[k] A) M × (R ⊗[k] A))) :
    evalMap (k := k) ((1 : R' ⊗[k] A) ⊗ₜ[R ⊗[k] A] m) t
        ((TensorProduct.prodRight R R' R' _ _ ≪≫ₗ
          (chartDualEquiv R').prodCongr (chartRingEquiv R')) z) =
      chartRingEquiv R' ((evalMap (k := k) m t).baseChange R' z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul s p =>
    simp only [evalMap, LinearEquiv.trans_apply, TensorProduct.prodRight_tmul,
      LinearEquiv.prodCongr_apply, LinearMap.coprod_apply, LinearMap.restrictScalars_apply,
      Module.Dual.eval_apply, LinearMap.baseChange_tmul, TensorProduct.tmul_add, map_add,
      chartDualEquiv_tmul, LinearMap.mulRight_apply, chartRingEquiv_tmul, map_mul]
    simp [RingHom.algebraMap_toAlgebra, mul_assoc]

omit [Module R M] [IsScalarTower R (R ⊗[k] A) M] in
theorem surjective_evalMap_baseChange_iff (m : M) (t : A) :
    Function.Surjective (evalMap (k := k) (R := R') ((1 : R' ⊗[k] A) ⊗ₜ[R ⊗[k] A] m) t) ↔
      Function.Surjective ((evalMap (k := k) (R := R) m t).baseChange R') := by
  let E := TensorProduct.prodRight R R' R' (Module.Dual (R ⊗[k] A) M) (R ⊗[k] A) ≪≫ₗ
    (chartDualEquiv R').prodCongr (chartRingEquiv R')
  have h : evalMap (R := R') ((1 : R' ⊗[k] A) ⊗ₜ[R ⊗[k] A] m) t ∘ E =
      chartRingEquiv R' ∘ (evalMap (k := k) (R := R) m t).baseChange R' :=
    funext (evalMap_baseChange R' m t)
  rw [← E.surjective.of_comp_iff (evalMap (k := k) (R := R') _ t), h,
    Function.Surjective.of_comp_iff' (chartRingEquiv R').bijective]

variable {ι : Type u} [Fintype ι]

/-- The map `(a, f) ↦ ∑ aⱼ ⊗ bⱼ + f(m)`. -/
noncomputable def combinationEval (b : ι → A) (m : M) :
    ((ι → R) × Module.Dual (R ⊗[k] A) M) →ₗ[R] R ⊗[k] A :=
  (∑ j, (LinearMap.proj j).smulRight ((1 : R) ⊗ₜ[k] b j)).coprod
    ((Module.Dual.eval _ M m).restrictScalars R)

omit [Module.Finite (R ⊗[k] A) M] [Module.Projective (R ⊗[k] A) M] [Module R M]
  [IsScalarTower R (R ⊗[k] A) M] in
theorem combinationEval_apply (b : ι → A) (m : M) (a : ι → R) (f : Module.Dual (R ⊗[k] A) M) :
    combinationEval b m (a, f) = ∑ j, a j ⊗ₜ[k] b j + f m := by
  simp [combinationEval, TensorProduct.smul_tmul']

/-- The source of `combinationEval` after change of base. -/
noncomputable def combinationEquiv [DecidableEq ι] :
    R' ⊗[R] ((ι → R) × Module.Dual (R ⊗[k] A) M) ≃ₗ[R']
      (ι → R') × Module.Dual (R' ⊗[k] A) ((R' ⊗[k] A) ⊗[R ⊗[k] A] M) :=
  TensorProduct.prodRight R R' R' (ι → R) (Module.Dual (R ⊗[k] A) M) ≪≫ₗ
    (TensorProduct.piScalarRight R R' R' ι).prodCongr (chartDualEquiv R')

omit [Module R M] [IsScalarTower R (R ⊗[k] A) M] in
theorem combinationEquiv_tmul_fst [DecidableEq ι] (s : R')
    (p : (ι → R) × Module.Dual (R ⊗[k] A) M) (j : ι) :
    (combinationEquiv (k := k) R' (s ⊗ₜ[R] p)).1 j = s * algebraMap R R' (p.1 j) := by
  simp [combinationEquiv, Algebra.smul_def, mul_comm]

omit [Module R M] [IsScalarTower R (R ⊗[k] A) M] in
/-- `combinationEval` commutes with change of base. -/
theorem combinationEval_baseChange [DecidableEq ι] (b : ι → A) (m : M)
    (z : R' ⊗[R] ((ι → R) × Module.Dual (R ⊗[k] A) M)) :
    combinationEval (k := k) (R := R') b ((1 : R' ⊗[k] A) ⊗ₜ[R ⊗[k] A] m)
        (combinationEquiv R' z) =
      chartRingEquiv R' ((combinationEval (k := k) (R := R) b m).baseChange R' z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul s p =>
    rw [LinearMap.baseChange_tmul, show p = (p.1, p.2) from rfl, combinationEval_apply,
      combinationEval_apply, TensorProduct.tmul_add, map_add, TensorProduct.tmul_sum, map_sum]
    simp only [combinationEquiv, LinearEquiv.trans_apply, TensorProduct.prodRight_tmul,
      LinearEquiv.prodCongr_apply, chartDualEquiv_tmul,
      TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
    simp [chartRingEquiv, Algebra.smul_def, mul_comm]

omit [Module R M] [IsScalarTower R (R ⊗[k] A) M] in
theorem bijective_combinationEval_baseChange_iff (b : ι → A) (m : M) :
    Function.Bijective (combinationEval (k := k) (R := R') b
        ((1 : R' ⊗[k] A) ⊗ₜ[R ⊗[k] A] m)) ↔
      Function.Bijective ((combinationEval (k := k) (R := R) b m).baseChange R') := by
  classical
  have h : combinationEval (k := k) (R := R') b ((1 : R' ⊗[k] A) ⊗ₜ[R ⊗[k] A] m) ∘
      combinationEquiv R' =
      chartRingEquiv R' ∘ (combinationEval (k := k) (R := R) b m).baseChange R' :=
    funext (combinationEval_baseChange R' b m)
  rw [← Function.Bijective.of_comp_iff _ (combinationEquiv R').bijective, h,
    Function.Bijective.of_comp_iff' (chartRingEquiv R').bijective]

end ClassicalLanglands.Picard
