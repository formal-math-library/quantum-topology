import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.BaseChange
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Morphism

/-!
# Isomorphisms of bundles on two charts

An isomorphism is a linear equivalence on each chart and on the overlap commuting with
restriction. Pullback is functorial up to isomorphism.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve.Bundle

variable {k : Type u} [Field k] {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]

/-- An isomorphism of bundles on two charts. -/
structure Iso (L L' : C.Bundle R) where
  /-- The equivalence on the first chart. -/
  equiv₀ : L.M₀ ≃ₗ[R ⊗[k] C.A₀] L'.M₀
  /-- The equivalence on the second chart. -/
  equiv₁ : L.M₁ ≃ₗ[R ⊗[k] C.A₁] L'.M₁
  /-- The equivalence on the overlap. -/
  equiv : L.M ≃ₗ[R ⊗[k] C.A] L'.M
  equiv_ι₀ : ∀ p, equiv (L.ι₀ p) = L'.ι₀ (equiv₀ p)
  equiv_ι₁ : ∀ p, equiv (L.ι₁ p) = L'.ι₁ (equiv₁ p)

namespace Iso

variable {L L' L'' : C.Bundle R}

/-- The identity isomorphism. -/
@[simps] def refl (L : C.Bundle R) : Iso L L where
  equiv₀ := .refl _ _
  equiv₁ := .refl _ _
  equiv := .refl _ _
  equiv_ι₀ _ := rfl
  equiv_ι₁ _ := rfl

/-- The inverse of an isomorphism. -/
@[simps] def symm (e : Iso L L') : Iso L' L where
  equiv₀ := e.equiv₀.symm
  equiv₁ := e.equiv₁.symm
  equiv := e.equiv.symm
  equiv_ι₀ p := by rw [LinearEquiv.symm_apply_eq, e.equiv_ι₀, LinearEquiv.apply_symm_apply]
  equiv_ι₁ p := by rw [LinearEquiv.symm_apply_eq, e.equiv_ι₁, LinearEquiv.apply_symm_apply]

/-- The composite of two isomorphisms. -/
@[simps] def trans (e : Iso L L') (e' : Iso L' L'') : Iso L L'' where
  equiv₀ := e.equiv₀.trans e'.equiv₀
  equiv₁ := e.equiv₁.trans e'.equiv₁
  equiv := e.equiv.trans e'.equiv
  equiv_ι₀ p := by simp [e.equiv_ι₀, e'.equiv_ι₀]
  equiv_ι₁ p := by simp [e.equiv_ι₁, e'.equiv_ι₁]

/-- The morphism of an isomorphism. -/
def toHom (e : Iso L L') : Hom L L' where
  map₀ := e.equiv₀.toLinearMap
  map₁ := e.equiv₁.toLinearMap
  map := e.equiv.toLinearMap
  map_ι₀ := e.equiv_ι₀
  map_ι₁ := e.equiv_ι₁

theorem cech_equiv (e : Iso L L') (p : L.M₀ × L.M₁) :
    L'.cech (e.equiv₀ p.1, e.equiv₁ p.2) = e.equiv (L.cech p) := by
  simp [cech, e.equiv_ι₀, e.equiv_ι₁]

variable (R' : Type u) [CommRing R'] [Algebra k R'] [Algebra R R'] [IsScalarTower k R R']

/-- Pullback of isomorphisms. -/
noncomputable def baseChange (e : Iso L L') : Iso (L.baseChange R') (L'.baseChange R') :=
  letI := chartAlgebra (k := k) (R := R) R' C.A₀
  letI := chartAlgebra (k := k) (R := R) R' C.A₁
  letI := chartAlgebra (k := k) (R := R) R' C.A
  { equiv₀ := e.equiv₀.baseChange (R ⊗[k] C.A₀) (R' ⊗[k] C.A₀)
    equiv₁ := e.equiv₁.baseChange (R ⊗[k] C.A₁) (R' ⊗[k] C.A₁)
    equiv := e.equiv.baseChange (R ⊗[k] C.A) (R' ⊗[k] C.A)
    equiv_ι₀ := fun p ↦ by
      change (R' ⊗[k] C.A₀) ⊗[R ⊗[k] C.A₀] L.M₀ at p
      induction p using TensorProduct.induction_on with
      | zero => exact (congrArg _ (map_zero _)).trans ((map_zero _).trans ((congrArg _ (map_zero _)).trans (map_zero _)).symm)
      | add p q hp hq => erw [map_add, map_add, hp, hq, ← map_add, ← map_add]; rfl
      | tmul c m =>
        change (C.res₀ R' c) ⊗ₜ[R ⊗[k] C.A] e.equiv (L.ι₀ m) =
          (C.res₀ R' c) ⊗ₜ[R ⊗[k] C.A] L'.ι₀ (e.equiv₀ m)
        rw [e.equiv_ι₀]
    equiv_ι₁ := fun p ↦ by
      change (R' ⊗[k] C.A₁) ⊗[R ⊗[k] C.A₁] L.M₁ at p
      induction p using TensorProduct.induction_on with
      | zero => exact (congrArg _ (map_zero _)).trans ((map_zero _).trans ((congrArg _ (map_zero _)).trans (map_zero _)).symm)
      | add p q hp hq => erw [map_add, map_add, hp, hq, ← map_add, ← map_add]; rfl
      | tmul c m =>
        change (C.res₁ R' c) ⊗ₜ[R ⊗[k] C.A] e.equiv (L.ι₁ m) =
          (C.res₁ R' c) ⊗ₜ[R ⊗[k] C.A] L'.ι₁ (e.equiv₁ m)
        rw [e.equiv_ι₁] }

end Iso

variable (L : C.Bundle R) (R' R'' : Type u) [CommRing R'] [Algebra k R'] [Algebra R R']
  [IsScalarTower k R R'] [CommRing R''] [Algebra k R''] [Algebra R R''] [IsScalarTower k R R'']
  [Algebra R' R''] [IsScalarTower k R' R''] [IsScalarTower R R' R'']

theorem isScalarTower_chart (A : Type u) [CommRing A] [Algebra k A] :
    letI := chartAlgebra (k := k) (R := R) R' A
    letI := chartAlgebra (k := k) (R := R) R'' A
    letI := chartAlgebra (k := k) (R := R') R'' A
    IsScalarTower (R ⊗[k] A) (R' ⊗[k] A) (R'' ⊗[k] A) := by
  let := chartAlgebra (k := k) (R := R) R' A
  let := chartAlgebra (k := k) (R := R) R'' A
  let := chartAlgebra (k := k) (R := R') R'' A
  refine IsScalarTower.of_algebraMap_eq fun x ↦ ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul r a => simp [RingHom.algebraMap_toAlgebra, ← IsScalarTower.algebraMap_apply]

/-- Pullback along a composite is the composite of the pullbacks. -/
noncomputable def baseChangeBaseChange :
    Iso ((L.baseChange R').baseChange R'') (L.baseChange R'') :=
  letI := chartAlgebra (k := k) (R := R) R' C.A₀
  letI := chartAlgebra (k := k) (R := R) R' C.A₁
  letI := chartAlgebra (k := k) (R := R) R' C.A
  letI := chartAlgebra (k := k) (R := R) R'' C.A₀
  letI := chartAlgebra (k := k) (R := R) R'' C.A₁
  letI := chartAlgebra (k := k) (R := R) R'' C.A
  letI := chartAlgebra (k := k) (R := R') R'' C.A₀
  letI := chartAlgebra (k := k) (R := R') R'' C.A₁
  letI := chartAlgebra (k := k) (R := R') R'' C.A
  haveI := isScalarTower_chart (k := k) (R := R) R' R'' C.A₀
  haveI := isScalarTower_chart (k := k) (R := R) R' R'' C.A₁
  haveI := isScalarTower_chart (k := k) (R := R) R' R'' C.A
  { equiv₀ := TensorProduct.AlgebraTensorModule.cancelBaseChange (R ⊗[k] C.A₀) (R' ⊗[k] C.A₀)
      (R'' ⊗[k] C.A₀) (R'' ⊗[k] C.A₀) L.M₀
    equiv₁ := TensorProduct.AlgebraTensorModule.cancelBaseChange (R ⊗[k] C.A₁) (R' ⊗[k] C.A₁)
      (R'' ⊗[k] C.A₁) (R'' ⊗[k] C.A₁) L.M₁
    equiv := TensorProduct.AlgebraTensorModule.cancelBaseChange (R ⊗[k] C.A) (R' ⊗[k] C.A)
      (R'' ⊗[k] C.A) (R'' ⊗[k] C.A) L.M
    equiv_ι₀ := fun p ↦ by
      change (R'' ⊗[k] C.A₀) ⊗[R' ⊗[k] C.A₀] ((R' ⊗[k] C.A₀) ⊗[R ⊗[k] C.A₀] L.M₀) at p
      induction p using TensorProduct.induction_on with
      | zero => exact (congrArg _ (map_zero _)).trans ((map_zero _).trans ((congrArg _ (map_zero _)).trans (map_zero _)).symm)
      | add p q hp hq => erw [map_add, map_add, hp, hq, ← map_add, ← map_add]; rfl
      | tmul c n =>
        induction n using TensorProduct.induction_on with
        | zero =>
          erw [TensorProduct.tmul_zero]
          exact (congrArg _ (map_zero _)).trans ((map_zero _).trans ((congrArg _ (map_zero _)).trans (map_zero _)).symm)
        | add n n' hn hn' =>
          rw [TensorProduct.tmul_add]
          erw [map_add, map_add, hn, hn', ← map_add, ← map_add]; rfl
        | tmul d m =>
          change ((C.res₀ R' d) • C.res₀ R'' c) ⊗ₜ[R ⊗[k] C.A] L.ι₀ m =
            C.res₀ R'' (d • c) ⊗ₜ[R ⊗[k] C.A] L.ι₀ m
          congr 1
          rw [Algebra.smul_def, Algebra.smul_def, map_mul]
          congr 1
          induction d using TensorProduct.induction_on with
          | zero => simp
          | add d d' hd hd' => simp [hd, hd']
          | tmul r a => rfl
    equiv_ι₁ := fun p ↦ by
      change (R'' ⊗[k] C.A₁) ⊗[R' ⊗[k] C.A₁] ((R' ⊗[k] C.A₁) ⊗[R ⊗[k] C.A₁] L.M₁) at p
      induction p using TensorProduct.induction_on with
      | zero => exact (congrArg _ (map_zero _)).trans ((map_zero _).trans ((congrArg _ (map_zero _)).trans (map_zero _)).symm)
      | add p q hp hq => erw [map_add, map_add, hp, hq, ← map_add, ← map_add]; rfl
      | tmul c n =>
        induction n using TensorProduct.induction_on with
        | zero =>
          erw [TensorProduct.tmul_zero]
          exact (congrArg _ (map_zero _)).trans ((map_zero _).trans ((congrArg _ (map_zero _)).trans (map_zero _)).symm)
        | add n n' hn hn' =>
          rw [TensorProduct.tmul_add]
          erw [map_add, map_add, hn, hn', ← map_add, ← map_add]; rfl
        | tmul d m =>
          change ((C.res₁ R' d) • C.res₁ R'' c) ⊗ₜ[R ⊗[k] C.A] L.ι₁ m =
            C.res₁ R'' (d • c) ⊗ₜ[R ⊗[k] C.A] L.ι₁ m
          congr 1
          rw [Algebra.smul_def, Algebra.smul_def, map_mul]
          congr 1
          induction d using TensorProduct.induction_on with
          | zero => simp
          | add d d' hd hd' => simp [hd, hd']
          | tmul r a => rfl }

end ClassicalLanglands.Picard.TwoChartCurve.Bundle
