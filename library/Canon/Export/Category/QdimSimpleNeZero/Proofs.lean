import Canon.Export.Category.QdimSimpleNeZero.Statements
import Canon.Lemmas.Export.Category.PivotalDimension

/-!
# Dimensions of simple objects in pivotal fusion categories: proof

Proof of `Export.qdim_simple_ne_zero`.
-/

open CategoryTheory MonoidalCategory

namespace Export

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [TensorCat.IsFusion k C]

/-- In a pivotal fusion category over an algebraically closed field, both traces of the identity
of a simple object are non-zero scalar multiples of the identity of the unit object.

Route: Etingof–Nikshych–Ostrik, Theorem 2.3, in the form of its pivotal case. The left dimension is
`TensorCat.scalarDim_ne_zero_of_simple` (the trace pairing of a simple with its dual), the right
one is that dimension of the dual object, which is simple
(`Export.endScalar_rightTrace_id_ne_zero_of_simple`); both traces are scalars because the
endomorphisms of the unit are scalars. Departure: squared norms are not used. -/
theorem qdim_simple_ne_zero_proved (X : C) [Simple X] :
    (∃ d : k, d ≠ 0 ∧ PivotalCategoryB.dim X = d • 𝟙 (𝟙_ C)) ∧
      ∃ d' : k, d' ≠ 0 ∧ PivotalCategoryB.rightTrace (𝟙 X) = d' • 𝟙 (𝟙_ C) := by
  let R := TensorCat.IsMultitensor.rigidCategory k C
  let _ : RigidCategory C :=
    { toRightRigidCategory := ‹RightRigidCategory C›
      toLeftRigidCategory := R.toLeftRigidCategory }
  have hU := TensorCat.IsTensor.unit_end (k := k) (C := C)
  exact ⟨⟨_, TensorCat.scalarDim_ne_zero_of_simple k ‹TensorCat.IsFusion k C› X,
      (TensorCat.endScalar_smul_id_eq hU _).symm⟩,
    _, endScalar_rightTrace_id_ne_zero_of_simple k X, (TensorCat.endScalar_smul_id_eq hU _).symm⟩

end Export
