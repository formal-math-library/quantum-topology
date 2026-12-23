/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.TraceForm
import Canon.StateSum.Invariant

/-!
# The simplicial invariant is the trace of the composite of the partition functions

Barrett and Westbury (Definitions 1.5 and 1.6, pages 3 and 4 of their paper) define the
simplicial invariant `Z(M)` of a labelled closed simplicial manifold as a trace: the partition
functions of all tetrahedra are tensored to a linear map from the tensor product `V(M)` of the
state spaces of all triangles to the same product with its factors permuted, the factors are put
back in their places, and the trace of the resulting endomorphism of `V(M)` is `Z(M)`.  The
definition `StateSum.simplicialInvariant` is a sum over states instead.

The endomorphism of the source is the linear map whose matrix coefficients between pure tensors
are the products over the tetrahedra of the matrix coefficients of the partition functions.  There
is exactly one such map, and its trace is `StateSum.simplicialInvariant`:
`Checks.StateSumTrace.simplicialInvariant_eq_trace`.  The simplices of the complex are ordered
as in Definition 1.2 of the source, one by one; no order of all the vertices is needed.

For a spherical category the simplicial invariants add up to the state sum of Section 5 of the
source, `StateSum.invariant`: `Checks.StateSumTrace.pow_mul_invariant`.
-/

namespace Checks.StateSumTrace

open PreAbstractSimplicialComplex TensorNetwork StateSum
open scoped TensorProduct

universe u v w

variable {k : Type u} [Field k]

/-- An endomorphism of a tensor product of finitely many finite-dimensional spaces is determined
by its matrix coefficients between pure tensors. -/
theorem end_ext_of_dualDistrib {T : Type*} [Fintype T] {X : T → Type*}
    [∀ t, AddCommGroup (X t)] [∀ t, Module k (X t)] [∀ t, Module.Finite k (X t)]
    {Z Z' : Module.End k (⨂[k] t, X t)}
    (h : ∀ (x : ∀ t, X t) (φ : ∀ t, Module.Dual k (X t)),
      PiTensorProduct.dualDistrib (⨂ₜ[k] t, φ t) (Z (⨂ₜ[k] t, x t)) =
        PiTensorProduct.dualDistrib (⨂ₜ[k] t, φ t) (Z' (⨂ₜ[k] t, x t))) : Z = Z' := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  refine (tensorEvalEquiv (k := k) (X := X)).injective
    (PiTensorProduct.ext (MultilinearMap.ext fun φ => ?_))
  simpa only [LinearMap.compMultilinearMap_apply, tensorEvalEquiv_apply_tprod] using h x φ

variable {I : Type v} {V : Type*} [LT V] [DecidableEq V] {K : PreAbstractSimplicialComplex V}
  [K.IsOrdered] {P : Set (Fin 4 → V)}

open Classical in
/-- **Definition 1.6 of the source.**  Let the simplices of the singular manifold `K` be ordered
compatibly, let `P` be an orientation of it and `ℓ` a labelling of its edges.  There is exactly
one endomorphism `Z` of the tensor product of the state spaces of all triangles whose matrix
coefficient between a pure tensor of vectors `x t` and a pure tensor of linear forms `φ t` is the
product over the tetrahedra of the matrix coefficients of their partition functions: a positively
oriented tetrahedron `(0123)` takes the vectors of its faces `(023)` and `(012)`, which have the
sign `-` in its boundary, and the forms of its faces `(123)` and `(013)`, which have the sign
`+`; a negatively oriented one the other way round.  The trace of `Z` is the simplicial
invariant. -/
theorem simplicialInvariant_eq_trace (M : Model.{u, v, w} k I) (hK : K.IsSingularManifold)
    (hP : K.IsOrientation P) (ℓ : K.OrdEdge → I) [Fintype K.OrdTriangle]
    [Fintype K.OrdTetrahedron] :
    ∃ Z : Module.End k (⨂[k] t : K.OrdTriangle, M.H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)),
      (∀ Z' : Module.End k
            (⨂[k] t : K.OrdTriangle, M.H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)),
        Z' = Z ↔ ∀ (x : ∀ t : K.OrdTriangle, M.H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
          (φ : ∀ t : K.OrdTriangle, Module.Dual k (M.H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))),
          PiTensorProduct.dualDistrib (⨂ₜ[k] t, φ t) (Z' (⨂ₜ[k] t, x t)) =
            ∏ σ : K.OrdTetrahedron,
              if σ.toFun ∈ P then
                TensorProduct.dualDistrib k _ _ (φ σ.face0 ⊗ₜ[k] φ σ.face2)
                  (M.pos (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0)
                    (ℓ σ.face0.edge0) (ℓ σ.face0.edge1) (ℓ σ.face1.edge1)
                    (x σ.face1 ⊗ₜ[k] x σ.face3))
              else
                TensorProduct.dualDistrib k _ _ (φ σ.face1 ⊗ₜ[k] φ σ.face3)
                  (M.neg (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0)
                    (ℓ σ.face0.edge0) (ℓ σ.face0.edge1) (ℓ σ.face1.edge1)
                    (x σ.face0 ⊗ₜ[k] x σ.face2))) ∧
      LinearMap.trace k _ Z = simplicialInvariant M K P ℓ := by
  refine ⟨_, fun Z' => ?_, trace_formEnd_prodWeight_eq_simplicialInvariant M hK hP ℓ⟩
  have key := fun (x : ∀ t : K.OrdTriangle, M.H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
      (φ : ∀ t : K.OrdTriangle, Module.Dual k (M.H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))) =>
    dualDistrib_formEnd_tprod (prodWeight (k := k)
      (X := fun t : K.OrdTriangle => M.H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
      (Y := fun t : K.OrdTriangle => Module.Dual k (M.H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)))
      (fun σ : K.OrdTetrahedron => σ.toFun ∈ P)
      OrdTetrahedron.face0 OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3
      (fun σ => coeffForm (M.pos (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0)
        (ℓ σ.face0.edge0) (ℓ σ.face0.edge1) (ℓ σ.face1.edge1)))
      (fun σ => coeffForm (M.neg (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0)
        (ℓ σ.face0.edge0) (ℓ σ.face0.edge1) (ℓ σ.face1.edge1)))
      (fun σ => ⟨σ.face0_ne_face2, σ.face1_ne_face3⟩)
      (existsUnique_vectorSlot hK hP) (existsUnique_covectorSlot hK hP)) x φ
  constructor
  · rintro rfl x φ
    refine (key x φ).trans (Finset.prod_congr rfl fun σ _ => ?_)
    unfold weight
    split_ifs <;> rfl
  · refine fun h => end_ext_of_dualDistrib fun x φ => (h x φ).trans (Eq.symm ?_)
    refine (key x φ).trans (Finset.prod_congr rfl fun σ _ => ?_)
    unfold weight
    split_ifs <;> rfl

open CategoryTheory MonoidalCategory in
omit [K.IsOrdered] in
/-- **The state sum of Section 5 of the source.**  Let `J` be a finite choice of one object from
each isomorphism class of simple objects of an additive spherical category of dimension `D ≠ 0`,
and `K` an oriented singular manifold with `n` vertices.  Then `D ^ n` times the state sum is the
sum over all labellings of the edges by members of `J` of the simplicial invariant times the
product of the dimensions of the labels. -/
theorem pow_mul_invariant (k : Type u) [Field k] {C : Type v} [Category.{w} C]
    [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
    {J : Set {X : C // IsSimpleObject k X}} [Fintype J]
    (hJ : ∀ X : C, IsSimpleObject k X → ∃! a, a ∈ J ∧ Nonempty (X ≅ (a : C)))
    (hD : IsAdditiveSpherical.categoryDim k C ≠ 0) (hK : K.IsSingularManifold)
    (hP : K.IsOrientation P) [Fintype K.OrdEdge] [DecidableEq K.OrdEdge] :
    IsAdditiveSpherical.categoryDim k C ^ K.vertices.ncard * StateSum.invariant k J K P =
      ∑ ℓ : K.OrdEdge → J, simplicialInvariant (categoryModel k C) K P (fun e => (ℓ e).1) *
        ∏ e, sphericalTrace k (ℓ e).1.1 (𝟙 _) := by
  rw [StateSum.invariant, if_pos ⟨hK, hP, hJ⟩, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hD, one_pow,
    one_mul, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun ℓ _ => by rw [finprod_eq_prod_of_fintype]

end Checks.StateSumTrace
