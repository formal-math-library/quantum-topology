/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Assembly.UnionLaws
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Existence.Mark
import Canon.Lemmas.HQFT.StateSum.KernelTheory

/-!
# The matrix kernel of the state sum

Once the values of fillings satisfy the laws of transport and of disjoint unions, marks, their
colourings and the collared matrices form a `HQFT.StateSum.MatrixKernel`, so that the state sum
is an HQFT.

## Main definitions

* `HQFT.StateSum.TransportLaws.kernel`: the matrix kernel.

## Main statements

* `HQFT.StateSum.TransportLaws.cobMatrix_apply_of_isEmpty`: between empty bases the matrix of an
  X-cobordism is the value of every filling.
-/

open CategoryTheory MonoidalCategory TensorCat Matrix
open scoped Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum.TransportLaws

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X}
  {φ : FundamentalGroup.Concat X x ≃* G} {R : Reps k γ}
  (L : TransportLaws.{u} φ R) (U : UnionLaws.{u} φ R)
include L U

open Classical in
/-- The matrix kernel of the state sum: marks, their colourings and the collared matrices. -/
def kernel : MatrixKernel.{u} X x 2 k where
  Mark M := Mark x M
  nonempty := nonempty_mark
  Col m := m.Col φ R
  fintype _ := inferInstance
  act f m m' := actMatrix φ R f m m'
  act_comp := L.actMatrix_comp
  act_isotopic := L.actMatrix_isotopic
  union D a b := a.union D b
  colUnion D a b := a.unionColEquiv D b φ R
  act_union := L.actMatrix_union U
  act_swap := L.actMatrix_swap
  act_assoc := L.actMatrix_assoc
  act_union_empty := L.actMatrix_union_empty
  unique_col h m := m.nonempty_unique_col φ R h
  act_empty := L.actMatrix_empty
  mat := cobMatrix φ R
  mat_natural := L.cobMatrix_natural
  mat_union := L.cobMatrix_union U
  mat_gluing := L.cobMatrix_gluing
  mat_cylinder := L.cobMatrix_cylinder
  mat_homotopy := L.cobMatrix_homotopy

omit U in
/-- Between empty bases the matrix of an X-cobordism is the value of every filling. -/
theorem cobMatrix_apply_of_isEmpty {W : XCobordism.{u} X x 2} (h₀ : IsEmpty W.xBase₀.M)
    (h₁ : IsEmpty W.xBase₁.M) {a : Mark x W.xBase₀} {b : Mark x W.xBase₁} (F : Filling W a b)
    (j : b.Col φ R) (i : a.Col φ R) : cobMatrix φ R W a b j i = F.value φ R j i := by
  classical
  rw [L.cobMatrix_eq F, Mark.idem, Mark.idem, a.collarValue_eq_one φ R h₀,
    b.collarValue_eq_one φ R h₁, one_pow, one_pow, Matrix.one_mul, Matrix.mul_one]

end HQFT.StateSum.TransportLaws

end
