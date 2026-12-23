import Canon.Lemmas.Vertex.CommutativeFields
import Canon.Lemmas.Vertex.LocalFields
import Mathlib.Algebra.DirectSum.Module

/-!
# Fields on a sum of tensor products

A linear map from a space `V` to the fields on `M i`, for every `i`, acts on the left factors of the
direct sum of the spaces `M i ⊗ N i`, and on the right factors of the direct sum of the `N i ⊗ M i`.

## Main definitions

* `ComplementaryLemmas.leftField`, `ComplementaryLemmas.rightField`
-/

noncomputable section

open VertexOperator
open scoped TensorProduct DirectSum

namespace ComplementaryLemmas

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The poles of a sequence of operators have to be bounded on a spanning set only. -/
theorem bddBelow_support_of_span {f : ℤ → Module.End R V} {s : Set V} (hs : Submodule.span R s = ⊤)
    (h : ∀ x ∈ s, BddBelow (Function.support fun n => f n x)) (x : V) :
    BddBelow (Function.support fun n => f n x) := by
  refine Submodule.span_induction h ?_ (fun x y _ _ hx hy => ?_) (fun r x _ hx => ?_)
    (hs ▸ Submodule.mem_top : x ∈ Submodule.span R s)
  · simp
  · simp only [map_add]
    exact (hx.union hy).mono (Function.support_add _ _)
  · simp only [map_smul]
    exact hx.mono (Function.support_const_smul_subset _ _)

variable {ι : Type*} [DecidableEq ι] {M N : ι → Type*} [∀ i, AddCommGroup (M i)]
  [∀ i, Module R (M i)] [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

theorem span_lof_tmul : Submodule.span R {x | ∃ (i : ι) (y : M i) (z : N i),
    DirectSum.lof R ι (fun i => M i ⊗[R] N i) i (y ⊗ₜ z) = x} = ⊤ := by
  refine (Submodule.eq_top_iff').2 fun x => ?_
  induction x using DirectSum.induction_on with
  | zero => exact Submodule.zero_mem _
  | of i x =>
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | tmul y z => exact Submodule.subset_span ⟨i, y, z, rfl⟩
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | add x y hx hy => exact Submodule.add_mem _ hx hy

theorem bddBelow_support_coeff (A : VertexOperator R V) (v : V) :
    BddBelow (Function.support fun n => HVertexOperator.coeff A n v) := by
  obtain ⟨N, hN⟩ := Local.exists_ncoeff_eq_zero A v
  refine ⟨-N, fun n hn => ?_⟩
  by_contra h
  refine hn ?_
  change HVertexOperator.coeff A n v = 0
  rw [coeff_eq_ncoeff, hN _ (by omega)]

/-- Operators on the spaces `M i` act on the left factors of a sum of tensor products. -/
def leftOperator (A : ∀ i, VertexOperator R (M i)) : VertexOperator R (⨁ i, M i ⊗[R] N i) :=
  VertexOperator.of_coeff
    (fun n => DirectSum.lmap fun i => (HVertexOperator.coeff (A i) n).rTensor (N i))
    (bddBelow_support_of_span span_lof_tmul (by
      rintro _ ⟨i, y, z, rfl⟩
      refine BddBelow.mono (Function.support_subset_iff'.2 fun n hn => ?_)
        (bddBelow_support_coeff (A i) y)
      rw [DirectSum.lmap_lof, LinearMap.rTensor_tmul, Function.notMem_support.1 hn,
        TensorProduct.zero_tmul, map_zero]))

theorem ncoeff_leftOperator (A : ∀ i, VertexOperator R (M i)) (n : ℤ) :
    ncoeff (leftOperator (N := N) A) n = DirectSum.lmap fun i => (ncoeff (A i) n).rTensor (N i) :=
  ncoeff_of_coeff _ _ n

/-- Operators on the spaces `N i` act on the right factors of a sum of tensor products. -/
def rightOperator (A : ∀ i, VertexOperator R (N i)) : VertexOperator R (⨁ i, M i ⊗[R] N i) :=
  VertexOperator.of_coeff
    (fun n => DirectSum.lmap fun i => (HVertexOperator.coeff (A i) n).lTensor (M i))
    (bddBelow_support_of_span span_lof_tmul (by
      rintro _ ⟨i, y, z, rfl⟩
      refine BddBelow.mono (Function.support_subset_iff'.2 fun n hn => ?_)
        (bddBelow_support_coeff (A i) z)
      rw [DirectSum.lmap_lof, LinearMap.lTensor_tmul, Function.notMem_support.1 hn,
        TensorProduct.tmul_zero, map_zero]))

theorem ncoeff_rightOperator (A : ∀ i, VertexOperator R (N i)) (n : ℤ) :
    ncoeff (rightOperator (M := M) A) n = DirectSum.lmap fun i => (ncoeff (A i) n).lTensor (M i) :=
  ncoeff_of_coeff _ _ n

/-- The action on the left factors of a sum of tensor products. -/
def leftField (Y : ∀ i, V →ₗ[R] VertexOperator R (M i)) :
    V →ₗ[R] VertexOperator R (⨁ i, M i ⊗[R] N i) where
  toFun a := leftOperator fun i => Y i a
  map_add' a b := ext_ncoeff fun n => by
    simp only [map_add, Pi.add_apply, ncoeff_leftOperator, LinearMap.rTensor_add]
    ext
    simp
  map_smul' r a := ext_ncoeff fun n => by
    simp only [map_smul, Pi.smul_apply, ncoeff_leftOperator, LinearMap.rTensor_smul]
    ext
    simp

theorem ncoeff_leftField (Y : ∀ i, V →ₗ[R] VertexOperator R (M i)) (a : V) (n : ℤ) (i : ι) (y : M i)
    (z : N i) : ncoeff (leftField (N := N) Y a) n (DirectSum.lof R ι _ i (y ⊗ₜ z)) =
      DirectSum.lof R ι _ i (ncoeff (Y i a) n y ⊗ₜ z) := by
  refine (LinearMap.congr_fun (ncoeff_leftOperator _ n) _).trans ?_
  rw [DirectSum.lmap_lof, LinearMap.rTensor_tmul]

/-- The action on the right factors of a sum of tensor products. -/
def rightField (Y : ∀ i, V →ₗ[R] VertexOperator R (N i)) :
    V →ₗ[R] VertexOperator R (⨁ i, M i ⊗[R] N i) where
  toFun a := rightOperator fun i => Y i a
  map_add' a b := ext_ncoeff fun n => by
    simp only [map_add, Pi.add_apply, ncoeff_rightOperator, LinearMap.lTensor_add]
    ext
    simp
  map_smul' r a := ext_ncoeff fun n => by
    simp only [map_smul, Pi.smul_apply, ncoeff_rightOperator, LinearMap.lTensor_smul]
    ext
    simp

theorem ncoeff_rightField (Y : ∀ i, V →ₗ[R] VertexOperator R (N i)) (a : V) (n : ℤ) (i : ι)
    (y : M i) (z : N i) : ncoeff (rightField (M := M) Y a) n (DirectSum.lof R ι _ i (y ⊗ₜ z)) =
      DirectSum.lof R ι _ i (y ⊗ₜ ncoeff (Y i a) n z) := by
  refine (LinearMap.congr_fun (ncoeff_rightOperator _ n) _).trans ?_
  rw [DirectSum.lmap_lof, LinearMap.lTensor_tmul]

end ComplementaryLemmas
