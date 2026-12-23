import Canon.BlobComplex.Circle.Statements
import Canon.Lemmas.Blob.CircleHomology
import Canon.Lemmas.Blob.VectorComplex

/-!
# The blob complex of the circle and Hochschild homology: proof

Proof that the blob complex of the circle with coefficients in a linear category computes its
Hochschild homology.
-/

open CategoryTheory

universe u v w

namespace BlobComplex.Circle

/-- The blob complex of the circle computes Hochschild homology.

Route: departs from the source, which compares both complexes through blob complexes of bimodules
marked at a point. Here the configurations with touching arcs are first reduced to those with
closed arcs disjoint or nested by shrinking every arc a little, which is homotopic to the identity
through a prism (`exists_homologyEquiv_touchingFields`). Chains of pairs (such blobs, finite set of
cut points off the blobs) are contractible in the cut direction (`BlobComplex.exists_cone_point`)
and, over fixed cut points, reduce to the fields evaluated at the cut points
(`BlobComplex.exists_column_eq`); these form the strict chains of a linear order in the cyclic bar
construction (`exists_homologyEquiv_bar`), which computes Hochschild homology
(`Blob.CyclicBar.exists_homologyEquiv_hochschildComplex`). Over a field the isomorphisms in homology
come from a chain map (`Blob.exists_quasiIso_of_homology_iso`). -/
theorem exists_quasiIso_hochschildComplex_proved (k : Type w) [Field k] (C : Type u)
    [Category.{v} C] [Preadditive C] [CategoryTheory.Linear k C] :
    (∃ φ : blobComplex k C ⟶ CategoryTheory.Linear.hochschildComplex k C, QuasiIso φ) ∧
      ∀ m : ℕ, Nonempty ((blobComplex k C).homology m ≅
        (CategoryTheory.Linear.hochschildComplex k C).homology m) := by
  have h : ∀ m : ℕ, Nonempty ((blobComplex k C).homology m ≅
      (CategoryTheory.Linear.hochschildComplex k C).homology m) := fun m ↦ by
    obtain ⟨e₁⟩ := exists_homologyEquiv_bar k C m
    obtain ⟨e₂⟩ := Blob.CyclicBar.exists_homologyEquiv_hochschildComplex k (C := C) m
    exact ⟨(e₁.trans e₂).toModuleIso⟩
  exact ⟨Blob.exists_quasiIso_of_homology_iso fun m ↦ (h m).some, h⟩

end BlobComplex.Circle
