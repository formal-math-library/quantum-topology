/-
Statement: multiplicity decomposition of objects of a split semisimple category.
-/
import Canon.TensorCat.SemisimpleSpherical
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Simple
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Multiplicity decomposition in a split semisimple category

An object of a linear category split by absolutely simple objects `S i` is the biproduct of the
`S i`, each repeated as often as the dimension of `Hom (S i, X)`.
-/

open CategoryTheory Limits Module

namespace Export

universe w v u

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {ι : Type w}

/-- Let `S` be a family of simple objects with only scalar endomorphisms and no nonzero morphisms
between distinct members, such that every object is a finite direct sum of members.  If `T` is a
finite set of indices outside which all morphisms `S i ⟶ X` vanish, then some bilimit bicone with
apex `X` itself exhibits `X` as the biproduct of `dim Hom (S i, X)` copies of each `S i`, `i ∈ T`.

Catalogue: qt-thm-w-export-exists-bicone -/
theorem exists_bicone (S : ι → C) (hsimple : ∀ i, Simple (S i))
    (hend : ∀ i, CategoryTheory.IsSimpleObject k (S i))
    (horth : ∀ i j, i ≠ j → ∀ f : S i ⟶ S j, f = 0)
    (hdecomp : ∀ Y : C, ∃ (n : ℕ) (idx : Fin n → ι) (b : Bicone fun a => S (idx a)),
      Nonempty b.IsBilimit ∧ Nonempty (Y ≅ b.pt))
    (X : C) (T : Finset ι) (hT : ∀ i ∉ T, ∀ f : S i ⟶ X, f = 0) :
    ∃ b : Bicone fun p : Σ i : T, Fin (finrank k (S i ⟶ X)) => S p.1,
      Nonempty b.IsBilimit ∧ b.pt = X :=
  sorry

end Export
