import Canon.Lemmas.DerivedGeometry.EtaleLift.IntervalIntegral
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.PathForms

/-!
# Integration along paths

Over a `ℚ`-algebra the integral over the interval sends a path in a commutative dg algebra to an
element one degree higher; it is a chain homotopy between the two evaluations.

## Main definitions and results

* `DerivedGeometry.PathForms.integral`, with `integral_d` the homotopy formula and
  `integral_const_mul` the linearity over degree-zero elements.
-/

universe u

open CategoryTheory DirectSum CommDGAlgCat
open scoped TensorProduct

namespace DerivedGeometry.PathForms

variable {k : Type u} [CommRing k] [Algebra ℚ k] (S : CommDGAlgCat.{u} k)

/-- The integral of a path over the interval. -/
noncomputable def integral : (obj S).obj.carrier →ₗ[k] S.obj.carrier :=
  (TensorProduct.rid k S.obj.carrier).toLinearMap ∘ₗ
    TensorProduct.map (degreeSign S) PolynomialForm.intervalIntegral ∘ₗ
      (ofTensor S).symm.toLinearMap

variable {S}

theorem integral_pure (a : S.obj.carrier) (w : PolynomialForm k 1) :
    integral S (pure S a w) = PolynomialForm.intervalIntegral w • degreeSign S a := by
  rw [integral, pure, LinearMap.comp_apply, LinearMap.comp_apply]
  simp

/-- The homotopy formula. -/
theorem integral_d (z : (obj S).obj.carrier) :
    integral S ((obj S).obj.d z) =
      (eval S 1).hom.toAlgHom z - (eval S 0).hom.toAlgHom z - S.obj.d (integral S z) := by
  obtain ⟨z, rfl⟩ := (ofTensor S).surjective z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | tmul a w =>
    show integral S (ofTensor S (PolynomialForm.tensorD (degreeSign S) S.obj.d (a ⊗ₜ[k] w))) =
      (eval S 1).hom.toAlgHom (pure S a w) - (eval S 0).hom.toAlgHom (pure S a w) -
        S.obj.d (integral S (pure S a w))
    rw [PolynomialForm.tensorD_tmul, map_add, map_add]
    show integral S (pure S _ w) + integral S (pure S _ (PolynomialForm.d w)) = _
    rw [integral_pure, integral_pure, integral_pure, eval_pure, eval_pure, degreeSign_d,
      degreeSign_degreeSign, PolynomialForm.intervalIntegral_d, map_smul, sub_smul,
      Algebra.smul_def (PolynomialForm.vertexValue 1 w) a,
      Algebra.smul_def (PolynomialForm.vertexValue 0 w) a, Algebra.commutes, Algebra.commutes,
      smul_neg]
    abel

/-- The integral raises degrees by one. -/
theorem integral_mem {m : ℤ} {z : (obj S).obj.carrier} (hz : z ∈ (obj S).obj.deg m) :
    integral S z ∈ S.obj.deg (m + 1) := by
  have key : ∀ (i j : ℤ) (a : S.obj.carrier) (w : PolynomialForm k 1), i + j = m →
      a ∈ S.obj.deg i → w ∈ PolynomialForm.deg k 1 j →
        integral S (pure S a w) ∈ S.obj.deg (m + 1) := fun i j a w hij ha hw => by
    rw [integral_pure]
    by_cases hj : j = -1
    · rw [degreeSign_apply ha, show m + 1 = i by omega]
      exact Submodule.smul_mem _ _ (zsmul_mem ha _)
    · rw [PolynomialForm.intervalIntegral_of_deg hj hw, zero_smul]
      exact zero_mem _
  have hle : tensorDeg S (PolynomialForm.dgAlgebra k 1) m ≤
      (S.obj.deg (m + 1)).comap (integral S :
        TensorCarrier S (PolynomialForm.dgAlgebra k 1) →ₗ[k] S.obj.carrier) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, j, a, w, hij, ha, hw, rfl⟩
    exact key i j a w hij ha hw
  exact hle hz

/-- A constant path has no integral. -/
theorem integral_const (a : S.obj.carrier) : integral S ((const S).hom.toAlgHom a) = 0 := by
  rw [const_apply, integral_pure, ← map_one (algebraMap (MvPolynomial (Fin 1) k) (PolynomialForm k 1)),
    PolynomialForm.intervalIntegral_algebraMap, zero_smul]

/-- The integral is linear over the elements of degree zero. -/
theorem integral_const_mul {c : S.obj.carrier} (hc : c ∈ S.obj.deg 0)
    (z : (obj S).obj.carrier) :
    integral S ((const S).hom.toAlgHom c * z) = c * integral S z := by
  obtain ⟨z, rfl⟩ := (ofTensor S).surjective z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | tmul a w =>
    show integral S ((const S).hom.toAlgHom c * pure S a w) = c * integral S (pure S a w)
    induction a using DirectSum.Decomposition.inductionOn S.obj.deg with
    | zero => simp [pure]
    | add a b ha hb =>
      simp only [pure, TensorProduct.add_tmul, map_add, mul_add] at ha hb ⊢
      rw [ha, hb]
    | @homogeneous i a =>
      have h : (const S).hom.toAlgHom c * pure S a.1 w = pure S (c * a.1) w := by
        refine (tm_mul (B := PolynomialForm.dgAlgebra k 1) c w
          (SetLike.one_mem_graded (PolynomialForm.dgAlgebra k 1).obj.deg) a.2).trans ?_
        rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
        exact congrArg (tm (c * a.1)) (one_mul (w : (PolynomialForm.dgAlgebra k 1).obj.carrier))
      rw [h, integral_pure, integral_pure,
        degreeSign_apply (by simpa using SetLike.mul_mem_graded hc a.2), degreeSign_apply a.2,
        mul_smul_comm, mul_smul_comm]

end DerivedGeometry.PathForms
