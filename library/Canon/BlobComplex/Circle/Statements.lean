import Canon.BlobComplex.Circle
import Canon.CategoryTheory.Linear.HochschildComplex
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.QuasiIso

/-!
# The blob complex of the circle and Hochschild homology

Statement: the blob complex of the circle with coefficients in a linear category computes the
Hochschild homology of that category.
-/

open CategoryTheory

universe u v w

namespace BlobComplex.Circle

/-- Over a field, the blob complex of the circle with coefficients in a small `k`-linear
category `C` is joined to the Hochschild complex of `C` by a chain map that is an isomorphism on
homology in every degree; so `Hₘ(B_*(S¹; C)) ≅ HHₘ(C)` for every `m`.

Catalogue: qt-thm-w-circle-blob-complex-of-a-linear-1-category-recov
First proved or stated (we believe): Morrison–Walker (2010), The blob complex. -/
theorem exists_quasiIso_hochschildComplex (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [CategoryTheory.Linear k C] :
    (∃ φ : blobComplex k C ⟶ CategoryTheory.Linear.hochschildComplex k C, QuasiIso φ) ∧
      ∀ m : ℕ, Nonempty ((blobComplex k C).homology m ≅
        (CategoryTheory.Linear.hochschildComplex k C).homology m) :=
  sorry

end BlobComplex.Circle
