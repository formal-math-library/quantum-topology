import Canon.Geometry.Manifold.Corners
import Canon.Geometry.Manifold.Bordism.Cobordism
import Mathlib.Data.Set.Card
import Mathlib.Topology.UnitInterval

open Set Topology Manifold
open scoped ContDiff

noncomputable section

universe u

local notation "𝓠" m:max => modelWithCornersEuclideanQuadrant m

namespace ChartedSpace

variable {m : ℕ} (X : Type*) [TopologicalSpace X] [ChartedSpace (EuclideanQuadrant m) X]

/-- The *depth* of a point `x` of a manifold with corners `X` modelled on the quadrant
`[0, ∞)^m`: the number of the `m` coordinates of `x`, in the preferred chart at `x`, that are
zero. Points of depth `0` are the interior points, and the points of positive depth make up the
boundary.
See more: freed-teleman-gapped-boundary-3d p.31
See more: lauda-pfeiffer-open-closed-strings p.12
Convention: Mathlib's quadrant `[0, ∞)^m` stands for the orthant of non-positive coordinates of the source, and the count is read in `chartAt x`; for `X` of class `C^n`, `n ≥ 1`, every chart of the maximal atlas around `x` gives the same count, which a chart of a merely topological atlas need not. -/
def cornerIndex {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanQuadrant m) X]
    (x : X) : ℕ :=
  (chartAt (EuclideanQuadrant m) x).cornerIndex x

def connectedFaces : Set (Set X) :=
  {F | ∃ x : X, cornerIndex (m := m) x = 1 ∧
    F = closure (connectedComponentIn {y : X | cornerIndex (m := m) y = 1} x)}

def IsFace (F : Set X) : Prop :=
  ∃ 𝓕 ⊆ connectedFaces (m := m) X, 𝓕.PairwiseDisjoint id ∧ F = ⋃₀ 𝓕

/-- The connected faces of a face `S` of a manifold with faces `X`. The face `S` is a manifold
with corners of dimension `m - 1`, in which the depth of a point is one less than its depth in
`X`; so the points of `S` of depth `1` in `S` are its points of depth `2` in `X`, and the
connected faces of `S` are the closures of the connected components of the set of these
points. -/
def connectedFacesOfFace (S : Set X) : Set (Set X) :=
  {G | ∃ x ∈ S, cornerIndex (m := m) x = 2 ∧
    G = closure (connectedComponentIn {y ∈ S | cornerIndex (m := m) y = 2} x)}

/-- The set `G` is a face of the face `S` of the manifold with faces `X`: it is a union of
pairwise disjoint connected faces of `S`. The empty set is a face of `S`. -/
def IsFaceOfFace (S G : Set X) : Prop :=
  ∃ 𝓖 ⊆ connectedFacesOfFace (m := m) X S, 𝓖.PairwiseDisjoint id ∧ G = ⋃₀ 𝓖

/-- A *Jänich structure* with `n` faces on a smooth manifold with corners `X`, which makes `X`
an ⟨n⟩-manifold. It asks that `X` be a manifold with faces, that is, that each point lie in as
many connected faces of `X` as its depth, and it lists faces `∂₀ X, …, ∂ₙ₋₁ X` of `X`, each a
union of pairwise disjoint connected faces, in this order, so that

1. the listed faces cover the boundary, `∂₀ X ∪ ⋯ ∪ ∂ₙ₋₁ X = ∂X`;
2. for `i ≠ j` the set `∂ᵢ X ∩ ∂ⱼ X`, which may be empty, is a face of the face `∂ᵢ X` and a
   face of the face `∂ⱼ X`.

See more: schommer-pries-thesis-2d-extended-tqft p.206
See more: calaque-scheimbauer-infinity-n-cobordisms p.56
Convention: the list is indexed by `Fin n`; the faces of the face `∂ᵢ X` are formed in `X` from the points of `∂ᵢ X` of depth `2`, its points of depth `1` as a manifold with corners of dimension `m - 1`; the model is Mathlib's quadrant `[0, ∞)^m`, and `X` is not asked to be Hausdorff or second countable. -/
structure JanichStructure (n : ℕ) where
  /-- The faces `∂₀ X, …, ∂ₙ₋₁ X` of the list. -/
  face : Fin n → Set X
  encard_connectedFaces :
    ∀ x : X, {F ∈ connectedFaces (m := m) X | x ∈ F}.encard = cornerIndex (m := m) x
  isFace : ∀ i, IsFace (m := m) X (face i)
  iUnion_face : ⋃ i, face i = (𝓠 m).boundary X
  isFaceOfFace_inter : ∀ i j, i ≠ j →
    IsFaceOfFace (m := m) X (face i) (face i ∩ face j) ∧
      IsFaceOfFace (m := m) X (face j) (face i ∩ face j)
  isManifold : IsManifold (𝓠 m) ∞ X := by infer_instance

end ChartedSpace
