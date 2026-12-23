import Canon.Lemmas.ClassicalLanglands.BunDeterminant.AdjointPoint
import Canon.Lemmas.ClassicalLanglands.SemidirectWeights

/-!
# The torus of `𝔾ₘ ⋉ 𝔾ₐⁿ` on the Lie algebra

A point `s` of the torus of the semidirect product with weights `w` acts on the Lie algebra with
determinant `∏ᵢ s (wᵢ)`.

## Main statements

* `HopfAlgebra.SemidirectWeights.det_pointOp_adjoint`.
-/

noncomputable section

open TensorProduct WithConv ClassicalLanglands AlgebraicGeometry

/-- An affine group of finite type over a field is locally of finite presentation. -/
theorem ClassicalLanglands.locallyOfFinitePresentation_asOver {k : Type} [Field k] {H : Type}
    [CommRing H] [Algebra k H] [Algebra.FiniteType k H] :
    LocallyOfFinitePresentation
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
    (RingHom.finitePresentation_algebraMap.mpr
      ((Algebra.FinitePresentation.of_finiteType).mp inferInstance))

namespace HopfAlgebra.SemidirectWeights

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ} {w : Fin n → ℤ}

instance : Algebra.FiniteType k (CoordRing k w) :=
  Algebra.FiniteType.of_finitePresentation

/-- The values of a tangent vector on `t` and on the coordinates. -/
def coordHom : PointDerivation k (CoordRing k w) →ₗ[k] (Fin (n + 1) → k) where
  toFun ξ := Fin.cons (PointDerivation.toForm k _ ξ (tpow 1))
    fun i => PointDerivation.toForm k _ ξ (x i)
  map_add' ξ η := funext (Fin.cases (by simp) fun i => by simp)
  map_smul' c ξ := funext (Fin.cases (by simp) fun i => by simp)

omit [IsAlgClosed k] [CharZero k] in
theorem bijective_coordHom : Function.Bijective (coordHom (k := k) (w := w)) := by
  refine ⟨fun _ _ h => derivation_ext (congrFun h 0) fun i => congrFun h i.succ, fun v => ?_⟩
  let t : (DualNumber k)ˣ :=
    { val := 1 + v 0 • DualNumber.eps
      inv := 1 - v 0 • DualNumber.eps
      val_inv := by simp [add_mul, mul_sub]
      inv_val := by simp [sub_mul, mul_add] }
  let N : CoordRing k w →ₐ[k] DualNumber k := lift t fun i => v i.succ • DualNumber.eps
  have hN : ∀ c, TrivSqZeroExt.fst (N c) = Coalgebra.counit (R := k) c := by
    refine fun c => AlgHom.congr_fun (algHom_ext (f := (TrivSqZeroExt.fstHom k k k).comp N)
      (g := Bialgebra.counitAlgHom k (CoordRing k w)) ?_ fun i => ?_) c
    · simp [N, t, counit_tpow]
    · simp [N, counit_x]
  refine ⟨PointDerivation.mk (TrivSqZeroExt.sndHom k k ∘ₗ N.toLinearMap) fun a b => ?_,
    funext (Fin.cases ?_ fun i => ?_)⟩
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, TrivSqZeroExt.sndHom_apply,
      TrivSqZeroExt.snd_mul, hN, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  · show TrivSqZeroExt.snd (N (tpow 1)) = v 0
    simp [N, t]
  · show TrivSqZeroExt.snd (N (x i)) = v i.succ
    simp [N]

/-- A point `s` of the torus has determinant `∏ᵢ s (wᵢ)` on the Lie algebra. -/
theorem det_pointOp_adjoint (hw : ∀ i, w i ≠ 0) (s : Multiplicative ℤ →* k) :
    LinearMap.det (pointOp (adjointComodule k (CoordRing k w))
      (toConv ((borelTorus k hw).torusPoint s))) = ∏ i, s (Multiplicative.ofAdd (w i)) := by
  refine (LinearMap.det_eq_prod_of_coordinates coordHom bijective_coordHom _
    (Fin.cons 1 fun i => s (Multiplicative.ofAdd (w i))) ?_).trans (by simp [Fin.prod_univ_succ])
  intro ξ i
  induction i using Fin.cases with
  | zero =>
    refine (congrArg (fun η => PointDerivation.toForm k _ η (tpow 1))
      (pointOp_adjointComodule ((borelTorus k hw).torusPoint s) ξ)).trans ?_
    simp [PointDerivation.adjoint_apply, conj_tpow, coordHom]
  | succ i =>
    refine (congrArg (fun η => PointDerivation.toForm k _ η (x i))
      (pointOp_adjointComodule ((borelTorus k hw).torusPoint s) ξ)).trans ?_
    simp [PointDerivation.adjoint_apply, conj_x, coordHom]

end HopfAlgebra.SemidirectWeights

end
