/-
Statement: existence of induced objects in the Drinfeld centre.
-/
import Canon.CategoryTheory.Monoidal.Center.InducedObject
import Canon.CategoryTheory.Monoidal.Fusion.PivotalDimension
import Canon.TensorCat.SemisimpleSpherical
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Induced objects in the Drinfeld centre

For a category split by finitely many simple objects with invertible dimensions, induction to the
centre exists at every object and is adjoint to forgetting the half-braiding on both sides.
-/

open CategoryTheory MonoidalCategory Limits

namespace Export

universe w v u

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [HasFiniteBiproducts C]

/-- Let `s` be a finite family of simple objects with `s u` isomorphic to the unit, `ψ` chosen
isomorphisms to double duals and `δ` their scalars.  If the trace conditions hold, every object
`X` has an object `Y` of the centre, with underlying object isomorphic to
`⨁ s j ⊗ X ⊗ (s j)ᘁ`, and maps `i` and `p` exhibiting it as induced and as coinduced from `X`; in
particular `X` is a retract of the underlying object of `Y`.  Thus the idempotent cutting `Y` out
of that sum is the identity, which asserts more than that some idempotent does so, and neither an
auxiliary half-braiding on the sum nor idempotent completeness of the centre is needed.

Catalogue: qt-thm-w-export-exists-isinduced
Convention: C is linear over a field with right duals; the simples have scalar endomorphisms, are pairwise orthogonal and every object is a finite sum of them, else our formalisation of the text fails in Lean; the right trace of `b : X** ⟶ X` is the left trace of its transpose; induction is adjoint to forgetting on both sides. -/
theorem exists_isInduced {ι : Type w} [Fintype ι] (s : ι → C)
    (hsimple : ∀ j, CategoryTheory.IsSimpleObject k (s j))
    (horth : ∀ i j, i ≠ j → ∀ f : s i ⟶ s j, f = 0)
    (hdecomp : ∀ A : C, ∃ (n : ℕ) (idx : Fin n → ι) (b : Bicone fun a => s (idx a)),
      Nonempty b.IsBilimit ∧ Nonempty (A ≅ b.pt))
    (u : ι) (hu : Nonempty (s u ≅ 𝟙_ C)) (h1 : 𝟙 (𝟙_ C) ≠ 0)
    (ψ : ∀ j, s j ≅ (((s j)ᘁ)ᘁ : C)) (δ : ι → k)
    (hδ : ∀ j, CategoryTheory.MonoidalCategory.leftQuantumTrace (rightAdjointMate (ψ j).inv) =
      δ j • 𝟙 (𝟙_ C))
    (hδ0 : ∀ j, δ j ≠ 0)
    (hδu : δ u • CategoryTheory.MonoidalCategory.leftQuantumTrace (ψ u).hom = 𝟙 (𝟙_ C)) (X : C) :
    ∃ (Y : Center C) (i : X ⟶ Y.1) (p : Y.1 ⟶ X), i ≫ p = 𝟙 X ∧
      Center.IsInducedObject Y i ∧ Center.IsCoinducedObject Y p ∧
      Nonempty (Y.1 ≅ ⨁ fun j => (s j ⊗ X) ⊗ ((s j)ᘁ : C)) :=
  sorry

end Export
