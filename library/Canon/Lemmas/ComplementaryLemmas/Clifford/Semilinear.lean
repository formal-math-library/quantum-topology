import Mathlib.LinearAlgebra.CliffordAlgebra.BaseChange
import Mathlib.RingTheory.Flat.Basic

/-!
# Semilinear isometries and Clifford algebras

A semilinear map `f : V → W` over a homomorphism `σ : K → L` with `P(f(x)) = σ(Q(x))` extends to a
homomorphism of Clifford algebras. If `f` carries a basis to a basis, then the extension preserves
linear independence.
-/

open TensorProduct Module

noncomputable section

namespace ComplementaryLemmas.Clifford

open CliffordAlgebra

section Map

variable {K L V W : Type*} [CommRing K] [CommRing L] {σ : K →+* L} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module L W] {Q : QuadraticForm K V} {P : QuadraticForm L W}

/-- The homomorphism of Clifford algebras of a semilinear map that is compatible with the quadratic
forms. -/
def semilinearMap (f : V →ₛₗ[σ] W) (hf : ∀ x, P (f x) = σ (Q x)) :
    CliffordAlgebra Q →+* CliffordAlgebra P :=
  letI : Algebra K (CliffordAlgebra P) := Algebra.compHom _ σ
  (lift Q ⟨{ toFun := fun x => ι P (f x)
             map_add' := fun x y => by rw [map_add, map_add]
             map_smul' := fun c x => by rw [map_smulₛₗ, map_smul]; rfl },
    fun x => by
      change ι P (f x) * ι P (f x) = algebraMap L _ (σ (Q x))
      rw [ι_sq_scalar, hf]⟩).toRingHom

variable (f : V →ₛₗ[σ] W) (hf : ∀ x, P (f x) = σ (Q x))

/-- `semilinearMap` on vectors. -/
@[simp]
theorem semilinearMap_ι (x : V) : semilinearMap f hf (ι Q x) = ι P (f x) :=
  letI : Algebra K (CliffordAlgebra P) := Algebra.compHom _ σ
  lift_ι_apply _ _ x

/-- `semilinearMap` on scalars. -/
@[simp]
theorem semilinearMap_algebraMap (c : K) :
    semilinearMap f hf (algebraMap K _ c) = algebraMap L _ (σ c) :=
  letI : Algebra K (CliffordAlgebra P) := Algebra.compHom _ σ
  AlgHom.commutes _ c

/-- `semilinearMap` is semilinear. -/
theorem semilinearMap_smul (c : K) (x : CliffordAlgebra Q) :
    semilinearMap f hf (c • x) = σ c • semilinearMap f hf x := by
  rw [Algebra.smul_def, map_mul, semilinearMap_algebraMap, Algebra.smul_def]

/-- `semilinearMap` commutes with the grading involutions. -/
theorem semilinearMap_involute (x : CliffordAlgebra Q) :
    semilinearMap f hf (involute x) = involute (semilinearMap f hf x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, semilinearMap_algebraMap, AlgHom.commutes]
  | ι x => rw [involute_ι, map_neg, semilinearMap_ι, involute_ι]
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy, map_mul, map_mul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end Map

section Basis

variable {K L V W : Type*} [Field K] [Field L] [Invertible (2 : K)] {σ : K →+* L} [AddCommGroup V]
  [Module K V] [AddCommGroup W] [Module L W] {Q : QuadraticForm K V} {P : QuadraticForm L W}
  (f : V →ₛₗ[σ] W) (hf : ∀ x, P (f x) = σ (Q x))

/-- If `f` carries a basis of `V` to a basis of `W`, then its extension carries linearly independent
elements of the Clifford algebra of `V` to linearly independent ones. -/
theorem linearIndependent_semilinearMap {n m : Type*} (b : Basis n K V) (c : Basis n L W)
    (hbc : ∀ i, c i = f (b i)) {x : m → CliffordAlgebra Q} (hx : LinearIndependent K x) :
    LinearIndependent L fun i => semilinearMap f hf (x i) := by
  let := σ.toAlgebra
  let e : L ⊗[K] V ≃ₗ[L] W := (b.baseChange L).equiv c (Equiv.refl n)
  have he : ∀ x, e (1 ⊗ₜ x) = f x := fun x => by
    let f' : V →ₛₗ[σ] W :=
      { toFun := fun x => e (1 ⊗ₜ x)
        map_add' := fun x y => by rw [tmul_add, map_add]
        map_smul' := fun k x => by
          rw [tmul_smul, smul_tmul', Algebra.smul_def, mul_one, ← map_smul, smul_tmul', smul_eq_mul,
            mul_one]
          rfl }
    have h : f' = f := b.ext fun i => by
      rw [← hbc]
      change e (1 ⊗ₜ b i) = c i
      rw [← Basis.baseChange_apply, Basis.equiv_apply]
      rfl
    exact DFunLike.congr_fun h x
  let E : (Q.baseChange L).IsometryEquiv P := ⟨e, fun x => by
    have h : P.comp e.toLinearMap = Q.baseChange L := baseChange_ext fun m => by
      rw [QuadraticForm.baseChange_tmul, one_mul, Algebra.smul_def, mul_one]
      exact (congrArg P (he m)).trans (hf m)
    exact DFunLike.congr_fun h x⟩
  let g : L ⊗[K] CliffordAlgebra Q ≃ₐ[L] CliffordAlgebra P :=
    (equivBaseChange L Q).symm.trans (equivOfIsometry E)
  have hg : ∀ x, g (1 ⊗ₜ x) = semilinearMap f hf x := fun x => by
    induction x using CliffordAlgebra.induction with
    | algebraMap r =>
      rw [semilinearMap_algebraMap, Algebra.algebraMap_eq_smul_one, tmul_smul, smul_tmul',
        Algebra.smul_def, mul_one]
      exact g.commutes (σ r)
    | ι x =>
      rw [semilinearMap_ι, ← he]
      change equivOfIsometry E (ofBaseChange L Q (1 ⊗ₜ ι Q x)) = _
      rw [ofBaseChange_tmul_ι]
      exact map_apply_ι _ _
    | mul x y hx hy =>
      rw [map_mul, ← hx, ← hy, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    | add x y hx hy => rw [tmul_add, map_add, map_add, hx, hy]
  have h := (Module.Flat.linearIndependent_one_tmul (S := L) hx).map' g.toLinearMap
    g.toLinearEquiv.ker
  simpa [Function.comp_def, hg] using h

end Basis

end ComplementaryLemmas.Clifford
