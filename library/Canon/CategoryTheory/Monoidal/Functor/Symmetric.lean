import Canon.CategoryTheory.Monoidal.Functor.Strong

/-!
# Symmetric monoidal functors

A symmetric monoidal functor between symmetric monoidal categories is a strict monoidal functor
which respects the symmetries: it commutes with the tensor products and the unit objects on the
nose and carries the symmetry `τ_{X,Y}` of the source to the symmetry `τ'_{F X, F Y}` of the
target.

## Main definitions

* `CategoryTheory.Functor.IsSymmetricMonoidal`: the functor `F` is a symmetric monoidal functor.
-/

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

/-- `F.IsSymmetricMonoidal` says that the functor `F` between symmetric monoidal categories is a
symmetric monoidal functor: a strict monoidal functor which respects the symmetries. In terms of
Mathlib's monoidal functors, which carry comparison maps `ε : 𝟙 ⟶ F 𝟙` and
`μ : F X ⊗ F Y ⟶ F (X ⊗ Y)`, the functor `F` has a monoidal structure which is strict, so that
`F 𝟙 = 𝟙` and `F (X ⊗ Y) = F X ⊗ F Y` as objects and `ε` and all `μ` are the identity maps, and
which is braided: `μ ≫ F (τ_{X,Y}) = τ'_{F X, F Y} ≫ μ`, that is `F (τ_{X,Y}) = τ'_{F X, F Y}`.

See more: kock-frobenius-algebras-2d-tqft-notes p.34
See more: kock-frobenius-algebras-2d-tqft-notes p.32; kock-frobenius-algebras-2d-tqft-notes p.34
Convention: the categories are Mathlib's symmetric monoidal categories, which need not be strict; a strict monoidal functor is a monoidal functor whose comparison maps are identities (`Functor.Monoidal.IsStrict`). -/
def Functor.IsSymmetricMonoidal {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [SymmetricCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    [SymmetricCategory D] (F : C ⥤ D) : Prop :=
  ∃ _ : F.Braided, Functor.Monoidal.IsStrict F

end CategoryTheory
