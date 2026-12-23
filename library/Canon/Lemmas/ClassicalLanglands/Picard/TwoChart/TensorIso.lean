import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.DualIso

/-!
# The group of bundles up to isomorphism

The tensor product of bundles is functorial in isomorphisms, associative, has the structure bundle
as unit and the dual as inverse, and commutes with change of base. In particular one may cancel.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard

/-- Additive maps out of a tensor product agreeing on pure tensors agree. -/
theorem forall_apply_eq_of_tmul {B M N P : Type*} [CommRing B] [AddCommGroup M] [AddCommGroup N]
    [Module B M] [Module B N] [AddCommMonoid P] (F G : M ⊗[B] N →+ P)
    (h : ∀ m n, F (m ⊗ₜ n) = G (m ⊗ₜ n)) (z : M ⊗[B] N) : F z = G z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul m n => exact h m n

namespace TwoChartCurve.Bundle

variable {k : Type u} [Field k] {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]
  {L L' M M' : C.Bundle R}

/-- The tensor product of two isomorphisms. -/
noncomputable def Iso.tensor (e : Iso L L') (e' : Iso M M') :
    Iso (L.tensor M) (L'.tensor M') where
  equiv₀ := TensorProduct.congr e.equiv₀ e'.equiv₀
  equiv₁ := TensorProduct.congr e.equiv₁ e'.equiv₁
  equiv := TensorProduct.congr e.equiv e'.equiv
  equiv_ι₀ := forall_apply_eq_of_tmul
    ((TensorProduct.congr e.equiv e'.equiv).toLinearMap.toAddMonoidHom.comp
      (L.tensor M).ι₀.toAddMonoidHom)
    ((L'.tensor M').ι₀.toAddMonoidHom.comp
      (TensorProduct.congr e.equiv₀ e'.equiv₀).toLinearMap.toAddMonoidHom) fun m n ↦ by
    change e.equiv (L.ι₀ m) ⊗ₜ[R ⊗[k] C.A] e'.equiv (M.ι₀ n) =
      L'.ι₀ (e.equiv₀ m) ⊗ₜ[R ⊗[k] C.A] M'.ι₀ (e'.equiv₀ n)
    rw [e.equiv_ι₀, e'.equiv_ι₀]
  equiv_ι₁ := forall_apply_eq_of_tmul
    ((TensorProduct.congr e.equiv e'.equiv).toLinearMap.toAddMonoidHom.comp
      (L.tensor M).ι₁.toAddMonoidHom)
    ((L'.tensor M').ι₁.toAddMonoidHom.comp
      (TensorProduct.congr e.equiv₁ e'.equiv₁).toLinearMap.toAddMonoidHom) fun m n ↦ by
    change e.equiv (L.ι₁ m) ⊗ₜ[R ⊗[k] C.A] e'.equiv (M.ι₁ n) =
      L'.ι₁ (e.equiv₁ m) ⊗ₜ[R ⊗[k] C.A] M'.ι₁ (e'.equiv₁ n)
    rw [e.equiv_ι₁, e'.equiv_ι₁]

variable (L M) (N : C.Bundle R)

/-- The tensor product of bundles is associative. -/
noncomputable def tensorAssoc : Iso ((L.tensor M).tensor N) (L.tensor (M.tensor N)) where
  equiv₀ := TensorProduct.assoc (R ⊗[k] C.A₀) L.M₀ M.M₀ N.M₀
  equiv₁ := TensorProduct.assoc (R ⊗[k] C.A₁) L.M₁ M.M₁ N.M₁
  equiv := TensorProduct.assoc (R ⊗[k] C.A) L.M M.M N.M
  equiv_ι₀ := forall_apply_eq_of_tmul
    ((TensorProduct.assoc (R ⊗[k] C.A) L.M M.M N.M).toLinearMap.toAddMonoidHom.comp
      ((L.tensor M).tensor N).ι₀.toAddMonoidHom)
    ((L.tensor (M.tensor N)).ι₀.toAddMonoidHom.comp
      (TensorProduct.assoc (R ⊗[k] C.A₀) L.M₀ M.M₀ N.M₀).toLinearMap.toAddMonoidHom) fun x n ↦
    forall_apply_eq_of_tmul
      (((TensorProduct.assoc (R ⊗[k] C.A) L.M M.M N.M).toLinearMap.toAddMonoidHom.comp
        ((L.tensor M).tensor N).ι₀.toAddMonoidHom).comp
          ((TensorProduct.mk (R ⊗[k] C.A₀) (L.M₀ ⊗[R ⊗[k] C.A₀] M.M₀) N.M₀).flip n).toAddMonoidHom)
      (((L.tensor (M.tensor N)).ι₀.toAddMonoidHom.comp
        (TensorProduct.assoc (R ⊗[k] C.A₀) L.M₀ M.M₀ N.M₀).toLinearMap.toAddMonoidHom).comp
          ((TensorProduct.mk (R ⊗[k] C.A₀) (L.M₀ ⊗[R ⊗[k] C.A₀] M.M₀) N.M₀).flip n).toAddMonoidHom)
      (fun _ _ ↦ rfl) x
  equiv_ι₁ := forall_apply_eq_of_tmul
    ((TensorProduct.assoc (R ⊗[k] C.A) L.M M.M N.M).toLinearMap.toAddMonoidHom.comp
      ((L.tensor M).tensor N).ι₁.toAddMonoidHom)
    ((L.tensor (M.tensor N)).ι₁.toAddMonoidHom.comp
      (TensorProduct.assoc (R ⊗[k] C.A₁) L.M₁ M.M₁ N.M₁).toLinearMap.toAddMonoidHom) fun x n ↦
    forall_apply_eq_of_tmul
      (((TensorProduct.assoc (R ⊗[k] C.A) L.M M.M N.M).toLinearMap.toAddMonoidHom.comp
        ((L.tensor M).tensor N).ι₁.toAddMonoidHom).comp
          ((TensorProduct.mk (R ⊗[k] C.A₁) (L.M₁ ⊗[R ⊗[k] C.A₁] M.M₁) N.M₁).flip n).toAddMonoidHom)
      (((L.tensor (M.tensor N)).ι₁.toAddMonoidHom.comp
        (TensorProduct.assoc (R ⊗[k] C.A₁) L.M₁ M.M₁ N.M₁).toLinearMap.toAddMonoidHom).comp
          ((TensorProduct.mk (R ⊗[k] C.A₁) (L.M₁ ⊗[R ⊗[k] C.A₁] M.M₁) N.M₁).flip n).toAddMonoidHom)
      (fun _ _ ↦ rfl) x

/-- The structure bundle is a unit for the tensor product. -/
noncomputable def tensorTrivial : Iso (L.tensor (trivial C R)) L where
  equiv₀ := TensorProduct.rid (R ⊗[k] C.A₀) L.M₀
  equiv₁ := TensorProduct.rid (R ⊗[k] C.A₁) L.M₁
  equiv := TensorProduct.rid (R ⊗[k] C.A) L.M
  equiv_ι₀ := forall_apply_eq_of_tmul
    ((TensorProduct.rid (R ⊗[k] C.A) L.M).toLinearMap.toAddMonoidHom.comp
      (L.tensor (trivial C R)).ι₀.toAddMonoidHom)
    (L.ι₀.toAddMonoidHom.comp
      (TensorProduct.rid (R ⊗[k] C.A₀) L.M₀).toLinearMap.toAddMonoidHom)
    fun m (a : R ⊗[k] C.A₀) ↦ (L.map_smul₀ a m).symm
  equiv_ι₁ := forall_apply_eq_of_tmul
    ((TensorProduct.rid (R ⊗[k] C.A) L.M).toLinearMap.toAddMonoidHom.comp
      (L.tensor (trivial C R)).ι₁.toAddMonoidHom)
    (L.ι₁.toAddMonoidHom.comp
      (TensorProduct.rid (R ⊗[k] C.A₁) L.M₁).toLinearMap.toAddMonoidHom)
    fun m (a : R ⊗[k] C.A₁) ↦ (L.map_smul₁ a m).symm

/-- The dual is an inverse for the tensor product. -/
noncomputable def tensorDual : Iso (L.tensor L.dual) (trivial C R) where
  equiv₀ := TensorProduct.comm (R ⊗[k] C.A₀) L.M₀ (Module.Dual (R ⊗[k] C.A₀) L.M₀) ≪≫ₗ
    Module.Invertible.linearEquiv (R ⊗[k] C.A₀) L.M₀
  equiv₁ := TensorProduct.comm (R ⊗[k] C.A₁) L.M₁ (Module.Dual (R ⊗[k] C.A₁) L.M₁) ≪≫ₗ
    Module.Invertible.linearEquiv (R ⊗[k] C.A₁) L.M₁
  equiv := TensorProduct.comm (R ⊗[k] C.A) L.M (Module.Dual (R ⊗[k] C.A) L.M) ≪≫ₗ
    Module.Invertible.linearEquiv (R ⊗[k] C.A) L.M
  equiv_ι₀ := forall_apply_eq_of_tmul
    ((TensorProduct.comm (R ⊗[k] C.A) L.M (Module.Dual (R ⊗[k] C.A) L.M) ≪≫ₗ
      Module.Invertible.linearEquiv (R ⊗[k] C.A) L.M).toLinearMap.toAddMonoidHom.comp
        (L.tensor L.dual).ι₀.toAddMonoidHom)
    ((trivial C R).ι₀.toAddMonoidHom.comp
      (TensorProduct.comm (R ⊗[k] C.A₀) L.M₀ (Module.Dual (R ⊗[k] C.A₀) L.M₀) ≪≫ₗ
        Module.Invertible.linearEquiv (R ⊗[k] C.A₀) L.M₀).toLinearMap.toAddMonoidHom)
    fun m (f : Module.Dual (R ⊗[k] C.A₀) L.M₀) ↦ L.isLocalChart₀.dualMap_apply f m
  equiv_ι₁ := forall_apply_eq_of_tmul
    ((TensorProduct.comm (R ⊗[k] C.A) L.M (Module.Dual (R ⊗[k] C.A) L.M) ≪≫ₗ
      Module.Invertible.linearEquiv (R ⊗[k] C.A) L.M).toLinearMap.toAddMonoidHom.comp
        (L.tensor L.dual).ι₁.toAddMonoidHom)
    ((trivial C R).ι₁.toAddMonoidHom.comp
      (TensorProduct.comm (R ⊗[k] C.A₁) L.M₁ (Module.Dual (R ⊗[k] C.A₁) L.M₁) ≪≫ₗ
        Module.Invertible.linearEquiv (R ⊗[k] C.A₁) L.M₁).toLinearMap.toAddMonoidHom)
    fun m (f : Module.Dual (R ⊗[k] C.A₁) L.M₁) ↦ L.isLocalChart₁.dualMap_apply f m

variable {L M}

/-- Tensoring with a bundle and then with its dual gives back the bundle. -/
noncomputable def tensorTensorDual : Iso ((L.tensor N).tensor N.dual) L :=
  ((L.tensorAssoc N N.dual).trans ((Iso.refl L).tensor N.tensorDual)).trans L.tensorTrivial

/-- A factor of a tensor product cancels. -/
noncomputable def Iso.tensorCancel (e : Iso (L.tensor N) (L'.tensor N)) : Iso L L' :=
  ((tensorTensorDual N).symm.trans (e.tensor (Iso.refl N.dual))).trans (tensorTensorDual N)

variable (L M) in
/-- The tensor product of bundles is commutative. -/
noncomputable def tensorComm : Iso (L.tensor M) (M.tensor L) where
  equiv₀ := TensorProduct.comm (R ⊗[k] C.A₀) L.M₀ M.M₀
  equiv₁ := TensorProduct.comm (R ⊗[k] C.A₁) L.M₁ M.M₁
  equiv := TensorProduct.comm (R ⊗[k] C.A) L.M M.M
  equiv_ι₀ := forall_apply_eq_of_tmul
    ((TensorProduct.comm (R ⊗[k] C.A) L.M M.M).toLinearMap.toAddMonoidHom.comp
      (L.tensor M).ι₀.toAddMonoidHom)
    ((M.tensor L).ι₀.toAddMonoidHom.comp
      (TensorProduct.comm (R ⊗[k] C.A₀) L.M₀ M.M₀).toLinearMap.toAddMonoidHom) fun _ _ ↦ rfl
  equiv_ι₁ := forall_apply_eq_of_tmul
    ((TensorProduct.comm (R ⊗[k] C.A) L.M M.M).toLinearMap.toAddMonoidHom.comp
      (L.tensor M).ι₁.toAddMonoidHom)
    ((M.tensor L).ι₁.toAddMonoidHom.comp
      (TensorProduct.comm (R ⊗[k] C.A₁) L.M₁ M.M₁).toLinearMap.toAddMonoidHom) fun _ _ ↦ rfl

variable (L M) (R' : Type u) [CommRing R'] [Algebra k R'] [Algebra R R'] [IsScalarTower k R R']

/-- Change of base commutes with tensor products. -/
noncomputable def baseChangeTensor :
    Iso ((L.tensor M).baseChange R') ((L.baseChange R').tensor (M.baseChange R')) :=
  letI := chartAlgebra (k := k) (R := R) R' C.A₀
  letI := chartAlgebra (k := k) (R := R) R' C.A₁
  letI := chartAlgebra (k := k) (R := R) R' C.A
  { equiv₀ := TensorProduct.AlgebraTensorModule.distribBaseChange (R ⊗[k] C.A₀) (R' ⊗[k] C.A₀)
      L.M₀ M.M₀
    equiv₁ := TensorProduct.AlgebraTensorModule.distribBaseChange (R ⊗[k] C.A₁) (R' ⊗[k] C.A₁)
      L.M₁ M.M₁
    equiv := TensorProduct.AlgebraTensorModule.distribBaseChange (R ⊗[k] C.A) (R' ⊗[k] C.A)
      L.M M.M
    equiv_ι₀ := forall_apply_eq_of_tmul
      ((TensorProduct.AlgebraTensorModule.distribBaseChange (R ⊗[k] C.A) (R' ⊗[k] C.A)
        L.M M.M).toLinearMap.toAddMonoidHom.comp ((L.tensor M).baseChange R').ι₀.toAddMonoidHom)
      (((L.baseChange R').tensor (M.baseChange R')).ι₀.toAddMonoidHom.comp
        (TensorProduct.AlgebraTensorModule.distribBaseChange (R ⊗[k] C.A₀) (R' ⊗[k] C.A₀)
          L.M₀ M.M₀).toLinearMap.toAddMonoidHom) fun c x ↦ by
      induction x using TensorProduct.induction_on with
      | zero =>
        erw [TensorProduct.tmul_zero]
        exact (map_zero _).trans (map_zero _).symm
      | add x y hx hy => erw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
      | tmul m n =>
        change (C.res₀ R' c ⊗ₜ[R ⊗[k] C.A] L.ι₀ m) ⊗ₜ[R' ⊗[k] C.A]
            ((1 : R' ⊗[k] C.A) ⊗ₜ[R ⊗[k] C.A] M.ι₀ n) =
          (C.res₀ R' c ⊗ₜ[R ⊗[k] C.A] L.ι₀ m) ⊗ₜ[R' ⊗[k] C.A]
            (C.res₀ R' 1 ⊗ₜ[R ⊗[k] C.A] M.ι₀ n)
        rw [map_one]
    equiv_ι₁ := forall_apply_eq_of_tmul
      ((TensorProduct.AlgebraTensorModule.distribBaseChange (R ⊗[k] C.A) (R' ⊗[k] C.A)
        L.M M.M).toLinearMap.toAddMonoidHom.comp ((L.tensor M).baseChange R').ι₁.toAddMonoidHom)
      (((L.baseChange R').tensor (M.baseChange R')).ι₁.toAddMonoidHom.comp
        (TensorProduct.AlgebraTensorModule.distribBaseChange (R ⊗[k] C.A₁) (R' ⊗[k] C.A₁)
          L.M₁ M.M₁).toLinearMap.toAddMonoidHom) fun c x ↦ by
      induction x using TensorProduct.induction_on with
      | zero =>
        erw [TensorProduct.tmul_zero]
        exact (map_zero _).trans (map_zero _).symm
      | add x y hx hy => erw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
      | tmul m n =>
        change (C.res₁ R' c ⊗ₜ[R ⊗[k] C.A] L.ι₁ m) ⊗ₜ[R' ⊗[k] C.A]
            ((1 : R' ⊗[k] C.A) ⊗ₜ[R ⊗[k] C.A] M.ι₁ n) =
          (C.res₁ R' c ⊗ₜ[R ⊗[k] C.A] L.ι₁ m) ⊗ₜ[R' ⊗[k] C.A]
            (C.res₁ R' 1 ⊗ₜ[R ⊗[k] C.A] M.ι₁ n)
        rw [map_one] }

attribute [local instance] chartAlgebra in
variable (C R) in
/-- The pullback of the structure bundle is the structure bundle. -/
noncomputable def trivialBaseChange :
    Iso ((trivial C R).baseChange R') (trivial C R') where
  equiv₀ := TensorProduct.AlgebraTensorModule.rid (R ⊗[k] C.A₀) (R' ⊗[k] C.A₀) (R' ⊗[k] C.A₀)
  equiv₁ := TensorProduct.AlgebraTensorModule.rid (R ⊗[k] C.A₁) (R' ⊗[k] C.A₁) (R' ⊗[k] C.A₁)
  equiv := TensorProduct.AlgebraTensorModule.rid (R ⊗[k] C.A) (R' ⊗[k] C.A) (R' ⊗[k] C.A)
  equiv_ι₀ := forall_apply_eq_of_tmul
    ((TensorProduct.AlgebraTensorModule.rid (R ⊗[k] C.A) (R' ⊗[k] C.A)
      (R' ⊗[k] C.A)).toLinearMap.toAddMonoidHom.comp
        ((trivial C R).baseChange R').ι₀.toAddMonoidHom)
    ((trivial C R').ι₀.toAddMonoidHom.comp
      (TensorProduct.AlgebraTensorModule.rid (R ⊗[k] C.A₀) (R' ⊗[k] C.A₀)
        (R' ⊗[k] C.A₀)).toLinearMap.toAddMonoidHom) fun c (a : R ⊗[k] C.A₀) ↦ by
    change C.res₀ R a • C.res₀ R' c = C.res₀ R' (a • c)
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    congr 1
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add a a' ha ha' => simp [ha, ha']
    | tmul r a => rfl
  equiv_ι₁ := forall_apply_eq_of_tmul
    ((TensorProduct.AlgebraTensorModule.rid (R ⊗[k] C.A) (R' ⊗[k] C.A)
      (R' ⊗[k] C.A)).toLinearMap.toAddMonoidHom.comp
        ((trivial C R).baseChange R').ι₁.toAddMonoidHom)
    ((trivial C R').ι₁.toAddMonoidHom.comp
      (TensorProduct.AlgebraTensorModule.rid (R ⊗[k] C.A₁) (R' ⊗[k] C.A₁)
        (R' ⊗[k] C.A₁)).toLinearMap.toAddMonoidHom) fun c (a : R ⊗[k] C.A₁) ↦ by
    change C.res₁ R a • C.res₁ R' c = C.res₁ R' (a • c)
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    congr 1
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add a a' ha ha' => simp [ha, ha']
    | tmul r a => rfl

end TwoChartCurve.Bundle

end ClassicalLanglands.Picard
