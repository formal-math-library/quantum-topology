/-
Manifolds with faces with an ordered list of faces: the ⟨n⟩-manifolds of Jänich.
-/
import Canon.Geometry.Manifold.Corners.Face

/-!
# ⟨n⟩-manifolds

A manifold with faces `X` becomes an ⟨n⟩-manifold once `n` of its faces `∂₀ X, …, ∂ₙ₋₁ X` are
listed, in order, so that they cover the boundary of `X` and any two of them meet in a face of
each. The quadrant of the plane with its two axes is a ⟨2⟩-manifold, and a manifold with faces
without boundary is a ⟨0⟩-manifold.

## Main definitions

* `ChartedSpace.FacedStructure X n`: a structure of ⟨n⟩-manifold on `X`.
-/

namespace ChartedSpace

variable {m : ℕ} (X : Type*) [TopologicalSpace X] [ChartedSpace (EuclideanQuadrant m) X]

/-- A structure of **⟨n⟩-manifold** on `X`, in the sense of Jänich: `X` is a manifold with
faces, and `n` faces `∂₀ X, …, ∂ₙ₋₁ X` of `X` are listed, in this order, such that

1. the boundary of `X` is the union `∂₀ X ∪ ⋯ ∪ ∂ₙ₋₁ X`;
2. for `i ≠ j` the intersection `∂ᵢ X ∩ ∂ⱼ X`, which may be empty, is a face of `∂ᵢ X` and a
   face of `∂ⱼ X`.

A face of `X` is a union of pairwise disjoint connected faces of `X`, and a face may occur
several times in the list only if it is empty.

See more: schommer-pries-thesis-2d-extended-tqft p.206
See more: calaque-scheimbauer-infinity-n-cobordisms p.56
Convention: the faces are indexed by `Fin n`; the faces of the face `∂ᵢ X` are formed in `X`, from its points of depth `2`, which are the points of depth `1` of the manifold with corners `∂ᵢ X`; Mathlib's quadrant `[0, ∞)^m` is the model. -/
structure FacedStructure (n : ℕ) where
  /-- The faces `∂₀ X, …, ∂ₙ₋₁ X` of the list. -/
  face : Fin n → Set X
  isManifoldWithFaces : IsManifoldWithFaces (m := m) X
  isFace : ∀ i, IsFace (m := m) X (face i)
  iUnion_face : ⋃ i, face i = (modelWithCornersEuclideanQuadrant m).boundary X
  isFaceOfFace_inter : ∀ i j, i ≠ j →
    IsFaceOfFace (m := m) X (face i) (face i ∩ face j) ∧
      IsFaceOfFace (m := m) X (face j) (face i ∩ face j)

end ChartedSpace
