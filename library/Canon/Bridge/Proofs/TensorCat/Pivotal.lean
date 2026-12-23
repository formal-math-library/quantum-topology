import Canon.Other.Proofs.Category.QuantumDimension
import Canon.TensorCat.Pivotal
import Canon.Lemmas.TensorCat.EndScalar

/-!
# Pivotal and spherical categories in the two parts of the library

A pivotal structure in the sense of `CategoryTheory.PivotalCategoryB` is one in the sense of
`Canon.PivotalCategory`: the two comparisons of double duals are the same morphism.  The trace of
the other part of the library is the right trace and its right trace is the left trace, so the two notions of
sphericity agree, and so do the scalars of endomorphisms and the dimensions.

## Main results

* `CategoryTheory.PivotalCategoryB.toOther`: the pivotal structure of the other part of the library.
* `CategoryTheory.PivotalCategoryB.other_ext`: a pivotal structure is given by its isomorphisms.
* `CategoryTheory.IsSpherical.toOther`: sphericity.
* `TensorCat.hasScalarEnd_other`, `TensorCat.otherEndScalar_eq`: scalar endomorphisms and the
  scalars of endomorphisms.
* `CategoryTheory.PivotalCategoryB.qdim_toOther`: the two scalar dimensions.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable (C) in
/-- The pivotal category of the other part of the library with the same pivotal isomorphisms. -/
@[reducible]
def PivotalCategoryB.toOther [PivotalCategoryB C] : Canon.PivotalCategory C where
  pivotalIso := PivotalCategoryB.pivotalIso
  pivotalIso_naturality := PivotalCategoryB.pivotalIso_naturality
  pivotalIso_tensor := PivotalCategoryB.pivotalIso_tensor

/-- Two pivotal structures of the other part of the library with the same isomorphisms are equal. -/
theorem PivotalCategoryB.other_ext {P P' : Canon.PivotalCategory C}
    (h : ∀ X : C, P.pivotalIso X = P'.pivotalIso X) : P = P' := by
  cases P with
  | mk p n t =>
    cases P' with
    | mk p' n' t' =>
      obtain rfl : p = p' := funext h
      rfl

/-- A spherical category of this library is one of the other part of the library. -/
theorem IsSpherical.toOther [PivotalCategoryB C] [IsSpherical C] :
    letI := PivotalCategoryB.toOther C
    Canon.IsSpherical C :=
  letI := PivotalCategoryB.toOther C
  ⟨fun f => (IsSpherical.leftTrace_eq_rightTrace f).symm⟩

end CategoryTheory

namespace TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- An object whose endomorphisms are the scalars has scalar endomorphisms in the sense of
`Canon.HasScalarEnd_o`. -/
theorem hasScalarEnd_other {X : C} (hX : Function.Bijective (algebraMap k (End X))) :
    Canon.HasScalarEnd_o k X :=
  ⟨by
    have h : ⇑(algebraMap k (End X)) = fun c : k => c • 𝟙 X := funext fun c =>
      algebraMap_end_apply X c
    rwa [h] at hX⟩

/-- The two readings of an endomorphism as a scalar agree. -/
theorem otherEndScalar_eq {X : C} [h : Canon.HasScalarEnd_o k X] (f : X ⟶ X) :
    Canon.endScalar k f = endScalar k f := by
  have hu : ∃! a : k, a • 𝟙 X = f :=
    ⟨Canon.endScalar k f, Canon.endScalar_smul_id f, fun a ha =>
      (Canon.endScalar_eq_iff.2 ha.symm).symm⟩
  unfold endScalar
  rw [dif_pos hu]
  exact hu.unique (Canon.endScalar_smul_id f) hu.choose_spec.1

end TensorCat

namespace CategoryTheory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C]
  [Canon.HasScalarEnd_o k (𝟙_ C)]

/-- The dimension of the other part of the library is the scalar of the dimension of this library. -/
theorem PivotalCategoryB.qdim_toOther (X : C) :
    letI := PivotalCategoryB.toOther C
    Canon.qdim k X = PivotalCategoryB.scalarDim k X := by
  rw [scalarDim, dim, IsSpherical.leftTrace_eq_rightTrace, ← TensorCat.otherEndScalar_eq]
  refine congrArg (Canon.endScalar k) ?_
  simp only [Canon.catDim, Canon.leftQuantumTrace, rightTrace, Category.id_comp]
  rfl

end CategoryTheory
