import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Matrices with entries in an algebra as operators

Let `L` be an algebra over `k`.  A matrix with entries in `L` acts on the vectors with entries in
`L`, that is, on `V ⊗ L` for a module `V` with a basis.

## Main definitions

* `AGS.GraphPresentation.HasMatrix b c T X`: the map `T` from `V ⊗ L` to `W ⊗ L` is the
  multiplication by the matrix `X`.
-/

open TensorProduct
open scoped Kronecker

noncomputable section

namespace AGS.GraphPresentation

variable {k L : Type*} [CommRing k] [Ring L] [Algebra k L] {V W U : Type*} [AddCommGroup V]
  [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U] {i j l : Type*}
  [Fintype i] [Fintype j] [Fintype l] (a : Module.Basis i k V) (b : Module.Basis j k W)
  (c : Module.Basis l k U)

/-- The map `T` from `V ⊗ L` to `W ⊗ L` is the multiplication by the matrix `X`. -/
def HasMatrix (T : V ⊗[k] L →ₗ[k] W ⊗[k] L) (X : Matrix j i L) : Prop :=
  ∀ p x, T (a p ⊗ₜ x) = ∑ q, b q ⊗ₜ (X q p * x)

variable {a b c}

omit [Fintype i] in
/-- A composite is the multiplication by the product. -/
theorem HasMatrix.comp {T : V ⊗[k] L →ₗ[k] W ⊗[k] L} {S : W ⊗[k] L →ₗ[k] U ⊗[k] L}
    {X : Matrix j i L} {Y : Matrix l j L} (hS : HasMatrix b c S Y) (hT : HasMatrix a b T X) :
    HasMatrix a c (S ∘ₗ T) (Y * X) := fun p x => by
  rw [LinearMap.comp_apply, hT, map_sum]
  simp only [hS _ _, Matrix.mul_apply, Finset.sum_mul, TensorProduct.tmul_sum, mul_assoc]
  exact Finset.sum_comm

omit [Fintype i] in
/-- The matrix of a map is unique. -/
theorem HasMatrix.unique {T : V ⊗[k] L →ₗ[k] W ⊗[k] L} {X Y : Matrix j i L}
    (h : HasMatrix a b T X) (h' : HasMatrix a b T Y) : X = Y := by
  classical
  ext q p
  have e : ∀ Z : Matrix j i L, TensorProduct.lid k L ((b.coord q).rTensor L
      (∑ r, b r ⊗ₜ[k] (Z r p * 1))) = Z q p := fun Z => by
    simp [Finsupp.single_apply]
  rw [← e X, ← e Y, ← h, ← h']

/-- A linear map of the modules has a constant matrix. -/
theorem hasMatrix_rTensor [DecidableEq i] (f : V →ₗ[k] W) :
    HasMatrix a b (f.rTensor L) ((LinearMap.toMatrix a b f).map (algebraMap k L)) := fun p x => by
  rw [LinearMap.rTensor_tmul]
  conv_lhs => rw [← b.sum_repr (f (a p)), TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.map_apply, LinearMap.toMatrix_apply, ← Algebra.smul_def, TensorProduct.smul_tmul]

/-- The operator on the last two of three factors. -/
def onLast (V : Type*) [AddCommGroup V] [Module k V] (T : W ⊗[k] L →ₗ[k] W ⊗[k] L) :
    (V ⊗[k] W) ⊗[k] L →ₗ[k] (V ⊗[k] W) ⊗[k] L :=
  (TensorProduct.assoc k V W L).symm.toLinearMap ∘ₗ T.lTensor V ∘ₗ
    (TensorProduct.assoc k V W L).toLinearMap

/-- A matrix on the second of two factors. -/
theorem HasMatrix.onLast [DecidableEq i] {T : W ⊗[k] L →ₗ[k] W ⊗[k] L} {X : Matrix j j L}
    (h : HasMatrix b b T X) : HasMatrix (a.tensorProduct b) (a.tensorProduct b)
      (GraphPresentation.onLast V T) ((1 : Matrix i i L) ⊗ₖ X) := fun p x => by
  rw [Module.Basis.tensorProduct_apply]
  simp only [GraphPresentation.onLast, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, h _ _, TensorProduct.tmul_sum, map_sum,
    TensorProduct.assoc_symm_tmul, Fintype.sum_prod_type, Module.Basis.tensorProduct_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single p.1 (fun r _ hr => ?_) fun hp => absurd (Finset.mem_univ _) hp]
  · simp
  · simp [hr]

/-- The matrix on the first of two factors is that on the second after the flip. -/
theorem HasMatrix.flip [DecidableEq i] {T : W ⊗[k] L →ₗ[k] W ⊗[k] L} {X : Matrix j j L}
    (h : HasMatrix b b T X) : HasMatrix (b.tensorProduct a) (b.tensorProduct a)
      ((TensorProduct.comm k V W).toLinearMap.rTensor L ∘ₗ GraphPresentation.onLast V T ∘ₗ
        (TensorProduct.comm k W V).toLinearMap.rTensor L) (X ⊗ₖ (1 : Matrix i i L)) := fun p x => by
  rw [Module.Basis.tensorProduct_apply]
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul]
  have h' := h.onLast (a := a) (p.2, p.1) x
  rw [Module.Basis.tensorProduct_apply] at h'
  rw [h', map_sum, ← (Equiv.prodComm j i).sum_comp]
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨q, r⟩ := q
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, Module.Basis.tensorProduct_apply,
    LinearMap.rTensor_tmul, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp

section Relations

variable [DecidableEq i] [DecidableEq j] {r s : Module.End k (V ⊗[k] W)}
  {S : V ⊗[k] L →ₗ[k] V ⊗[k] L} {T : W ⊗[k] L →ₗ[k] W ⊗[k] L} {X : Matrix i i L} {Y : Matrix j j L}

variable (L a b) in
/-- The matrix with entries in `L` of an endomorphism of `V ⊗ W`. -/
def endMatrix (f : Module.End k (V ⊗[k] W)) : Matrix (i × j) (i × j) L :=
  (LinearMap.toMatrix (a.tensorProduct b) (a.tensorProduct b) f).map (algebraMap k L)

/-- **Fusion** of matrices, from that of their operators: `β` is `r` followed by the flip. -/
theorem fusion_of_operator (hS : HasMatrix a a S X) (hT : HasMatrix b b T Y)
    {U : (V ⊗[k] W) ⊗[k] L →ₗ[k] (V ⊗[k] W) ⊗[k] L} {Z : Matrix (i × j) (i × j) L}
    (hU : HasMatrix (a.tensorProduct b) (a.tensorProduct b) U Z)
    (h : ((TensorProduct.comm k V W).toLinearMap ∘ₗ r).rTensor L ∘ₗ U = onLast W S ∘ₗ
      ((TensorProduct.comm k V W).toLinearMap ∘ₗ r).rTensor L ∘ₗ onLast V T) :
    (X ⊗ₖ 1) * endMatrix L a b r * (1 ⊗ₖ Y) = endMatrix L a b r * Z := by
  have h' := congrArg (fun f => (TensorProduct.comm k W V).toLinearMap.rTensor L ∘ₗ f) h
  have e : (TensorProduct.comm k W V).toLinearMap.rTensor L ∘ₗ
      ((TensorProduct.comm k V W).toLinearMap ∘ₗ r).rTensor L = r.rTensor L := by
    rw [← LinearMap.rTensor_comp, ← LinearMap.comp_assoc]
    congr 1
    ext
    simp
  simp only [← LinearMap.comp_assoc, e] at h'
  simp only [LinearMap.rTensor_comp, ← LinearMap.comp_assoc] at h'
  refine HasMatrix.unique ?_ ((hasMatrix_rTensor r).comp hU)
  rw [h']
  exact (hS.flip (a := b)).comp (hasMatrix_rTensor r) |>.comp hT.onLast

/-- **The exchange** of two matrices, from that of their operators: `r` followed by the flip is the
first crossing and the flip followed by `s` is the second. -/
theorem exchange_of_operator (hS : HasMatrix a a S X) (hT : HasMatrix b b T Y)
    (h : onLast W S ∘ₗ ((TensorProduct.comm k V W).toLinearMap ∘ₗ r).rTensor L ∘ₗ onLast V T =
      ((TensorProduct.comm k V W).toLinearMap ∘ₗ r).rTensor L ∘ₗ onLast V T ∘ₗ
        (s ∘ₗ (TensorProduct.comm k W V).toLinearMap).rTensor L ∘ₗ onLast W S ∘ₗ
          ((TensorProduct.comm k V W).toLinearMap ∘ₗ r).rTensor L) :
    (X ⊗ₖ 1) * endMatrix L a b r * (1 ⊗ₖ Y) =
      endMatrix L a b r * (1 ⊗ₖ Y) * endMatrix L a b s * (X ⊗ₖ 1) * endMatrix L a b r := by
  have h' := congrArg (fun f => (TensorProduct.comm k W V).toLinearMap.rTensor L ∘ₗ f) h
  have e : (TensorProduct.comm k W V).toLinearMap.rTensor L ∘ₗ
      ((TensorProduct.comm k V W).toLinearMap ∘ₗ r).rTensor L = r.rTensor L := by
    rw [← LinearMap.rTensor_comp, ← LinearMap.comp_assoc]
    congr 1
    ext
    simp
  simp only [← LinearMap.comp_assoc, e] at h'
  simp only [LinearMap.rTensor_comp, ← LinearMap.comp_assoc] at h'
  refine HasMatrix.unique ((hS.flip (a := b)).comp (hasMatrix_rTensor r) |>.comp hT.onLast) ?_
  have hr := fun f => hasMatrix_rTensor (L := L) (a := a.tensorProduct b) (b := a.tensorProduct b) f
  have key := (hr r).comp hT.onLast |>.comp (hr s) |>.comp (hS.flip (a := b)) |>.comp (hr r)
  simp only [← LinearMap.comp_assoc] at key ⊢
  rw [h']
  exact key

end Relations

end AGS.GraphPresentation

end
