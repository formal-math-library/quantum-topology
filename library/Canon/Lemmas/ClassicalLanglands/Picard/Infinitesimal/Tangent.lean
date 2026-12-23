import Canon.Lemmas.ClassicalLanglands.Picard.Infinitesimal.Deformation
import Mathlib.Algebra.DualNumber

/-!
# First-order deformations of a bundle

Over the dual numbers the units reducing to one are `1 + ε c` for a function `c` on the overlap,
and two twists of a bundle by such units are isomorphic exactly when their functions differ by
functions regular on the charts: the deformations of a bundle are the cokernel of the Čech
complex of the structure bundle.
-/

open scoped TensorProduct DualNumber

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] {C : TwoChartCurve k}

theorem eps_tmul_mul_eps_tmul {A : Type u} [CommRing A] [Algebra k A] (x y : A) :
    ((ε : k[ε]) ⊗ₜ[k] x) * ((ε : k[ε]) ⊗ₜ[k] y) = 0 := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, DualNumber.eps_mul_eps, TensorProduct.zero_tmul]

variable (C) in
/-- The unit `1 + ε c` on the overlap over the dual numbers. -/
noncomputable def oneAddEps (c : C.A) : (k[ε] ⊗[k] C.A)ˣ where
  val := 1 + (ε : k[ε]) ⊗ₜ c
  inv := 1 - (ε : k[ε]) ⊗ₜ c
  val_inv := by linear_combination -eps_tmul_mul_eps_tmul (k := k) c c
  inv_val := by linear_combination -eps_tmul_mul_eps_tmul (k := k) c c

theorem oneAddEps_zero : C.oneAddEps 0 = 1 := Units.ext (by simp [oneAddEps])

/-- A unit `1 + ε c` reduces to one where `ε` vanishes. -/
theorem scalarsMap_oneAddEps (f : k[ε] →ₐ[k] k) (hf : f ε = 0) (c : C.A) :
    scalarsMap C.A f (C.oneAddEps c) = 1 := by
  simp [oneAddEps, scalarsMap, hf]

variable (k) in
/-- The two coefficients of a function over the dual numbers. -/
noncomputable def dualCoeff (A : Type u) [CommRing A] [Algebra k A] : k[ε] ⊗[k] A →ₐ[k] A[ε] :=
  Algebra.TensorProduct.lift
    (DualNumber.lift ⟨(Algebra.ofId k (A[ε]), ε), DualNumber.eps_mul_eps, fun _ ↦ .all ..⟩)
    (TrivSqZeroExt.inlAlgHom k A A) fun _ _ ↦ .all ..

theorem dualCoeff_tmul (A : Type u) [CommRing A] [Algebra k A] (x : k[ε]) (a : A) :
    dualCoeff k A (x ⊗ₜ a) =
      TrivSqZeroExt.inl (TrivSqZeroExt.fst x • a) + TrivSqZeroExt.inr (TrivSqZeroExt.snd x • a) := by
  rw [dualCoeff, Algebra.TensorProduct.lift_tmul, DualNumber.lift_apply_apply]
  ext <;> simp [Algebra.ofId_apply, Algebra.smul_def, TrivSqZeroExt.algebraMap_eq_inl', mul_comm]

theorem dualCoeff_map {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (r : A →ₐ[k] B) (z : k[ε] ⊗[k] A) :
    TrivSqZeroExt.fst (dualCoeff k B (Algebra.TensorProduct.map (AlgHom.id k[ε] k[ε]) r z)) =
        r (TrivSqZeroExt.fst (dualCoeff k A z)) ∧
      TrivSqZeroExt.snd (dualCoeff k B (Algebra.TensorProduct.map (AlgHom.id k[ε] k[ε]) r z)) =
        r (TrivSqZeroExt.snd (dualCoeff k A z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp [hz.1, hz.2, hz'.1, hz'.2]
  | tmul x a => simp [dualCoeff_tmul]

/-- The images in the dual numbers of a function over a square-zero extension: the constant term
and the coefficient along a linear form. -/
theorem scalarsMap_trivSqZeroExtMap {W : Type u} [AddCommGroup W] [Module k W] [Module kᵐᵒᵖ W]
    [IsCentralScalar k W] (l : W →ₗ[k] k) (A : Type u) [CommRing A] [Algebra k A]
    (z : TrivSqZeroExt k W ⊗[k] A) :
    scalarsMap A (TrivSqZeroExt.map l) z =
      (1 : k[ε]) ⊗ₜ TensorProduct.lid k A
          ((TrivSqZeroExt.fstHom k k W).toLinearMap.rTensor A z) +
        (ε : k[ε]) ⊗ₜ TensorProduct.lid k A ((l ∘ₗ TrivSqZeroExt.sndHom k W).rTensor A z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' =>
    simp only [map_add, hz, hz', TensorProduct.tmul_add]
    abel
  | tmul x a =>
    simp only [scalarsMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, LinearMap.rTensor_tmul,
      TensorProduct.lid_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    congr 1
    ext <;> simp

/-- Two deformations of a bundle by `1 + ε c` and `1 + ε c'` are isomorphic exactly when
`c' - c` is a sum of functions regular on the two charts. -/
theorem Bundle.twistBy_oneAddEps_iso_iff (L : C.Bundle k[ε]) (c c' : C.A) :
    Nonempty (Bundle.Iso (L.twistBy (C.oneAddEps c)) (L.twistBy (C.oneAddEps c'))) ↔
      c' - c ∈ LinearMap.range (C.i₀.toLinearMap.coprod C.i₁.toLinearMap) := by
  rw [Bundle.twistBy_iso_iff]
  refine ⟨fun ⟨a₀, a₁, h⟩ ↦ ?_, fun ⟨⟨x, y⟩, hxy⟩ ↦ ?_⟩
  · have h' := congrArg (dualCoeff k C.A) h
    have hf := congrArg TrivSqZeroExt.fst h'
    have hsn := congrArg TrivSqZeroExt.snd h'
    simp [oneAddEps, dualCoeff_tmul, dualCoeff_map, Algebra.TensorProduct.one_def] at hf hsn
    obtain ⟨u, hu⟩ :=
      a₀.isUnit.map ((TrivSqZeroExt.fstHom k C.A₀ C.A₀).comp (dualCoeff k C.A₀)).toRingHom
    obtain ⟨u', hu'⟩ :=
      a₁.isUnit.map ((TrivSqZeroExt.fstHom k C.A₁ C.A₁).comp (dualCoeff k C.A₁)).toRingHom
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
      TrivSqZeroExt.fstHom_apply] at hu hu'
    rw [← hu, ← hu'] at hf hsn
    have hinv : C.i₁ ↑u'⁻¹ = C.i₀ ↑u⁻¹ := by
      rw [← mul_one (C.i₁ ↑u'⁻¹), ← map_one C.i₀, ← Units.mul_inv u, map_mul, ← hf, ← mul_assoc,
        ← map_mul, Units.inv_mul, map_one, one_mul]
    have h1 : C.i₀ ↑u * C.i₀ ↑u⁻¹ = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    refine ⟨(TrivSqZeroExt.snd (dualCoeff k C.A₀ ↑a₀) * ↑u⁻¹,
      -(TrivSqZeroExt.snd (dualCoeff k C.A₁ ↑a₁) * ↑u'⁻¹)), ?_⟩
    simp only [LinearMap.coprod_apply, AlgHom.toLinearMap_apply, map_neg, map_mul, hinv]
    linear_combination (-C.i₀ ↑u⁻¹) * hsn + (c' * C.i₀ ↑u⁻¹) * hf + (c' - c) * h1
  · refine ⟨⟨1 + (ε : k[ε]) ⊗ₜ x, 1 - (ε : k[ε]) ⊗ₜ x,
        by linear_combination -eps_tmul_mul_eps_tmul (k := k) x x,
        by linear_combination -eps_tmul_mul_eps_tmul (k := k) x x⟩,
      ⟨1 - (ε : k[ε]) ⊗ₜ y, 1 + (ε : k[ε]) ⊗ₜ y,
        by linear_combination -eps_tmul_mul_eps_tmul (k := k) y y,
        by linear_combination -eps_tmul_mul_eps_tmul (k := k) y y⟩, ?_⟩
    simp only [LinearMap.coprod_apply, AlgHom.toLinearMap_apply] at hxy
    have hc : c' = c + C.i₀ x + C.i₁ y := by linear_combination -hxy
    subst hc
    simp only [oneAddEps, map_add, map_sub, map_one, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, TensorProduct.tmul_add]
    linear_combination -eps_tmul_mul_eps_tmul (k := k) c (C.i₁ y) -
      eps_tmul_mul_eps_tmul (k := k) (C.i₀ x) (C.i₁ y) -
      eps_tmul_mul_eps_tmul (k := k) (C.i₁ y) (C.i₁ y) -
      eps_tmul_mul_eps_tmul (k := k) (C.i₀ x) c

end ClassicalLanglands.Picard.TwoChartCurve
