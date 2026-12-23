import Canon.DerivedGeometry.DG.ModuleTensor
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The tensor product with a semifree module as a quotient of the tensor product of complexes

Over a commutative dg algebra `R` the tensor product of a dg module `N` with a semifree module `F`
is written on the generators of `F`.  It is the tensor product of the two complexes, with elements
`x ⊗ y` of degree `|x| + |y|` and differential `d x ⊗ y + (-1)^|x| x ⊗ d y`, divided by the
relations `x r ⊗ y = x ⊗ r y`, where `x r = (-1)^(|x| |r|) r x`.

See more: Loday and Vallette, *Algebraic operads*, Section 1.5.

## Main results

* `DerivedGeometry.DGModule.exists_tensorProduct_quotient`.
-/

universe u v

open CategoryTheory DirectSum TensorProduct

namespace DerivedGeometry.DGModule

open Twist

variable {k : Type v} [CommRing k] {R : CommDGAlgCat.{u} k} (N : DGModule R.obj)
  (F : SemifreeModule R.obj)

private lemma exists_quotient :
    ∃ μ : N.carrier ⊗[ℤ] (F.basis →₀ R.obj.carrier) →+ (F.basis →₀ N.carrier),
      Function.Surjective μ ∧
      μ.ker = AddSubgroup.closure
        {t | ∃ m e : ℤ, ∃ x ∈ N.deg m, ∃ r ∈ R.obj.deg e, ∃ y : F.basis →₀ R.obj.carrier,
          t = ((m * e).negOnePow : ℤ) • ((r • x) ⊗ₜ[ℤ] y) - x ⊗ₜ[ℤ] (r • y)} ∧
      (∀ (r : R.obj.carrier) (x : N.carrier) (y : F.basis →₀ R.obj.carrier),
        μ ((r • x) ⊗ₜ[ℤ] y) = r • μ (x ⊗ₜ[ℤ] y)) ∧
      ∀ {m n : ℤ} {x : N.carrier} {y : F.basis →₀ R.obj.carrier}, x ∈ N.deg m →
        y ∈ F.degSubgroup n →
        μ (x ⊗ₜ[ℤ] y) ∈ N.tensorDegree F (m + n) ∧
        N.tensorDiff F (μ (x ⊗ₜ[ℤ] y)) = μ (N.d x ⊗ₜ[ℤ] y +
          (m.negOnePow : ℤ) • (x ⊗ₜ[ℤ] SemifreeModule.extendD R.obj F.differential y)) := by
  classical
  let := N.isInternal.chooseDecomposition
  let g : N.carrier →+ (F.basis →₀ R.obj.carrier) →+ (F.basis →₀ N.carrier) :=
    (DirectSum.toAddMonoid fun m => AddMonoidHom.mk' (fun c : N.deg m => N.rightMulVec m c.1)
      fun a b => AddMonoidHom.ext fun y => N.rightMulVec_add m a.1 b.1 y).comp
      (decomposeAddEquiv N.deg).toAddMonoidHom
  have hg : ∀ {m : ℤ} {x : N.carrier}, x ∈ N.deg m → g x = N.rightMulVec m x := fun {m x} hx => by
    simp [g, decompose_of_mem N.deg hx]
  let μ : N.carrier ⊗[ℤ] (F.basis →₀ R.obj.carrier) →+ (F.basis →₀ N.carrier) :=
    TensorProduct.liftAddHom g fun r x y =>
      (DFunLike.congr_fun (map_zsmul g r x) y).trans (map_zsmul (g x) r y).symm
  have hμ : ∀ x y, μ (x ⊗ₜ y) = g x y := fun _ _ => rfl
  let ι : (F.basis →₀ N.carrier) →+ N.carrier ⊗[ℤ] (F.basis →₀ R.obj.carrier) :=
    Finsupp.liftAddHom fun i =>
      ((TensorProduct.mk ℤ N.carrier (F.basis →₀ R.obj.carrier)).flip
        (Finsupp.single i 1)).toAddMonoidHom
  have hι : ∀ i x, ι (Finsupp.single i x) = x ⊗ₜ Finsupp.single i 1 := fun i x =>
    Finsupp.liftAddHom_apply_single _ i x
  have hsingle : ∀ {m e : ℤ} (i : F.basis) {x : N.carrier} {r : R.obj.carrier}, x ∈ N.deg m →
      r ∈ R.obj.deg e →
      μ (x ⊗ₜ Finsupp.single i r) = Finsupp.single i (((m * e).negOnePow : ℤ) • (r • x)) :=
    fun {m e} i x r hx hr => by
      rw [hμ, hg hx, rightMulVec_single, twistPow_apply m hr, smul_assoc]
  have hsmul : ∀ (r : R.obj.carrier) (x : N.carrier) (y : F.basis →₀ R.obj.carrier),
      μ ((r • x) ⊗ₜ y) = r • μ (x ⊗ₜ y) := fun r x y => by
    simp only [hμ]
    induction r using DirectSum.Decomposition.inductionOn R.obj.deg with
    | zero => simp
    | add r s hr hs => simp only [add_smul, map_add, AddMonoidHom.add_apply, hr, hs]
    | @homogeneous e r =>
      induction x using DirectSum.Decomposition.inductionOn N.deg with
      | zero => simp
      | add x z hx hz => simp only [smul_add, map_add, AddMonoidHom.add_apply, hx, hz]
      | @homogeneous m x =>
        ext i
        rw [hg x.2, hg (N.smul_mem r.2 x.2), Finsupp.smul_apply, rightMulVec_apply,
          rightMulVec_apply, smul_smul, smul_smul, mul_eq_twistPow_mul r.2, twistPow_twistPow]
  set K := AddSubgroup.closure
    {t | ∃ m e : ℤ, ∃ x ∈ N.deg m, ∃ r ∈ R.obj.deg e, ∃ y : F.basis →₀ R.obj.carrier,
      t = ((m * e).negOnePow : ℤ) • ((r • x) ⊗ₜ[ℤ] y) - x ⊗ₜ[ℤ] (r • y)}
  have hrel : ∀ t, t - ι (μ t) ∈ K := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht =>
      rw [map_add, map_add, add_sub_add_comm]
      exact add_mem hs ht
    | tmul x y =>
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y z hy hz =>
        rw [tmul_add, map_add, map_add, add_sub_add_comm]
        exact add_mem hy hz
      | single i r =>
        induction r using DirectSum.Decomposition.inductionOn R.obj.deg with
        | zero => simp
        | add r s hr hs =>
          rw [Finsupp.single_add, tmul_add, map_add, map_add, add_sub_add_comm]
          exact add_mem hr hs
        | @homogeneous e r =>
          induction x using DirectSum.Decomposition.inductionOn N.deg with
          | zero => simp
          | add x z hx hz =>
            rw [add_tmul, map_add, map_add, add_sub_add_comm]
            exact add_mem hx hz
          | @homogeneous m x =>
            rw [hsingle i x.2 r.2, hι, ← neg_sub]
            refine neg_mem (AddSubgroup.subset_closure
              ⟨m, e, x, x.2, r, r.2, Finsupp.single i 1, ?_⟩)
            rw [Finsupp.smul_single, smul_eq_mul, mul_one, smul_tmul']
  refine ⟨μ, fun z => ⟨ι z, ?_⟩, le_antisymm (fun t ht => ?_) ?_, hsmul, fun {m n x y} hx hy =>
    ⟨fun i => ?_, ?_⟩⟩
  · induction z using Finsupp.induction_linear with
    | zero => simp
    | add z w hz hw => rw [map_add, map_add, hz, hw]
    | single i x =>
      rw [hι]
      induction x using DirectSum.Decomposition.inductionOn N.deg with
      | zero => simp
      | add x z hx hz => rw [add_tmul, map_add, hx, hz, Finsupp.single_add]
      | @homogeneous m x =>
        rw [hsingle i x.2 (SetLike.GradedOne.one_mem (A := R.obj.deg)), mul_zero,
          Int.negOnePow_zero, Units.val_one, one_smul, one_smul]
  · have := hrel t
    rwa [AddMonoidHom.mem_ker.1 ht, map_zero, sub_zero] at this
  · refine (AddSubgroup.closure_le _).2 ?_
    rintro - ⟨m, e, x, hx, r, hr, y, rfl⟩
    refine AddMonoidHom.mem_ker.2 ?_
    rw [map_sub, map_zsmul, hsmul, hμ, hμ, hg hx, sub_eq_zero]
    ext i
    rw [Finsupp.smul_apply, Finsupp.smul_apply, rightMulVec_apply, rightMulVec_apply,
      Finsupp.smul_apply, smul_eq_mul, twistPow_mul, twistPow_apply m hr, smul_mul_assoc,
      smul_assoc, smul_smul]
  · rw [hμ, hg hx, rightMulVec_apply]
    convert N.smul_mem (twistPow_mem m (hy i)) hx using 2
    ring
  · rw [map_add, map_zsmul, hμ, hμ, hμ, hg hx, hg (N.d_mem hx), tensorDiff_rightMulVec N F hx]

/-- **The tensor product of complexes, divided by the balance relations.**  The map `x ⊗ y ↦ x ⊗ y`
from the tensor product of the two complexes to the tensor product over `R` is onto, adds degrees,
commutes with the differential and the action of `R`, and its kernel is generated by the
differences of `x r ⊗ y` and `x ⊗ r y`. -/
theorem exists_tensorProduct_quotient :
    ∃ μ : N.carrier ⊗[ℤ] F.toDGModule.carrier →+ (N.tensorSemifree F).carrier,
      Function.Surjective μ ∧
      μ.ker = AddSubgroup.closure
        {t | ∃ m e : ℤ, ∃ x ∈ N.deg m, ∃ r ∈ R.obj.deg e, ∃ y : F.toDGModule.carrier,
          t = ((m * e).negOnePow : ℤ) • ((r • x) ⊗ₜ[ℤ] y) - x ⊗ₜ[ℤ] (r • y)} ∧
      (∀ (r : R.obj.carrier) (x : N.carrier) (y : F.toDGModule.carrier),
        μ ((r • x) ⊗ₜ[ℤ] y) = r • μ (x ⊗ₜ[ℤ] y)) ∧
      ∀ {m n : ℤ} {x : N.carrier} {y : F.toDGModule.carrier}, x ∈ N.deg m →
        y ∈ F.toDGModule.deg n →
        μ (x ⊗ₜ[ℤ] y) ∈ (N.tensorSemifree F).deg (m + n) ∧
        (N.tensorSemifree F).d (μ (x ⊗ₜ[ℤ] y)) =
          μ (N.d x ⊗ₜ[ℤ] y + (m.negOnePow : ℤ) • (x ⊗ₜ[ℤ] F.toDGModule.d y)) :=
  exists_quotient N F

end DerivedGeometry.DGModule
