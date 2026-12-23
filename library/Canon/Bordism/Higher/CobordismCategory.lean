import Canon.Bordism.Higher.Structured
import Canon.HigherCat.HomotopyNCategory
import Canon.Topology.ClassifyingReduction
import Canon.Topology.RotationGroup
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The extended bordism k-category `Cob_k(n)`

For `k ≤ n` the k-category `Cob_k(n)` has as objects the closed oriented manifolds of dimension
`n - k`, as j-morphisms the oriented bordisms of dimension `n - k + j` between parallel
(j-1)-morphisms, trivial along their common boundary, and as k-morphisms the oriented
n-dimensional manifolds with corners up to diffeomorphism relative to the boundary. Composition
is gluing.

It is made precise as the homotopy k-category of the bordisms of dimension `n` cut along `k`
directions, in the model of Calaque and Scheimbauer: a point of the level with intervals in the
`k` directions is an n-manifold in `ℝ^∞ × ℝ^k`, read between the cuts as a composable array of
bordisms, and the path components of the spaces of top morphisms are the diffeomorphism classes
relative to the boundary. An orientation is a structure for a bundle over a classifying space
of orientations.

## Main definitions

* `HigherBord.IsOrientationBundle n E`: the bundle `E` classifies orientations in dimension `n`.
* `HigherBord.Cob hE k`: the symmetric monoidal k-category `Cob_k(n)`.
-/

open CategoryTheory HigherCat Bundle

namespace HigherBord

/-- The bundle `E` of rank `n` with inner product over the space `X` is a universal bundle for
orientations in dimension `n`, so that an `(X, E)`-structure on a manifold of dimension at most
`n` is an orientation of its tangent bundle stabilised to rank `n`. For `n ≥ 1` it is a
classifying pair of the inclusion of the rotation group `SO(n)` in `O(n)`: the space `X` is
`BSO(n)` and `E` its bundle. For `n = 0`, where a point has the two orientations `+` and `-`,
the space `X` is discrete with two points.

This is not the question whether `E` can be oriented. A manifold can be oriented when its tangent
bundle is pulled back from such a bundle `E`; the trivial plane bundle over a point can be oriented
too, but its structures are framings.

See more: lurie-classification-tft-cobordism-hypothesis p.46
Convention: BSO(n) with its bundle is any classifying pair of SO(n) ⊆ O(n) for n ≥ 1; for n = 0, where SO(0) = O(0) does not see signs, it is replaced by the two-point space of orientations of a point. -/
def IsOrientationBundle (n : ℕ) {X : Type} [TopologicalSpace X] (E : X → Type)
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] : Prop :=
  (n = 0 → DiscreteTopology X ∧ Nat.card X = 2) ∧
    (n ≠ 0 → ∃ (Q : Type) (_ : TopologicalSpace Q) (_ : MulAction (Matrix.rotationGroup n) Q)
      (pr : Q → X) (φ : Q → (orthonormalFrameBundle n E).TotalSpace),
      IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
        Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)

/-- The extended bordism k-category `Cob_k(n)` of oriented manifolds, with its symmetric
monoidal structure by disjoint union in the form of a `Γ`-object. A term has a functor `obj`
from Segal's category `Γ` to k-uple simplicial spaces and a map `incl` to it from the
`Γ`-object of tuples of pairwise disjoint n-dimensional oriented bordisms in `k` directions,
embedded in `ℝ^∞ × ℝ^k`. The map factors as a levelwise weak homotopy equivalence followed by
maps that exhibit every value as a homotopy k-category. The k-category `Cob_k(n)` is the value
at `⟨1⟩`: its objects are the closed oriented (n-k)-manifolds, as products with `ℝ^k`, its
j-morphisms for `j < k` are the oriented bordisms of dimension `n - k + j`, composed by gluing,
and its k-morphisms are the n-dimensional bordisms up to diffeomorphism relative to the
boundary, that is, up to a path in the space of bordisms.

So this is the type of all models of `Cob_k(n)`, not one k-category. For `k = 0` a model exists and
any two are the same, but for `k ≥ 1` neither is proved in the library: it has homotopy k-categories
as a property of maps alone, and no construction of one.

See more: lurie-classification-tft-cobordism-hypothesis p.12
See more: lurie-classification-tft-cobordism-hypothesis p.13
See more: lurie-classification-tft-cobordism-hypothesis p.12
See more: lurie-classification-tft-cobordism-hypothesis p.23
Convention: a Γ-object, symmetric monoidal by ⊔, Cob_k(n) at ⟨1⟩; made precise as in the source as the homotopy k-category of Calaque–Scheimbauer's k-fold Segal space of embedded oriented bordisms, up to equivalence, so given with its map; any k, not only k ≤ n: morphisms of dimension < k - n are empty then. -/
structure Cob {n : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
    (hE : IsOrientationBundle n E) (k : ℕ) where
  /-- The `Γ`-object; its value at `⟨1⟩` is `Cob_k(n)`. -/
  obj : SegalGamma ⥤ NUpleSimplicialSpace.{0} k
  /-- The map from the `Γ`-object of oriented bordisms. -/
  incl : PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n k ⟶ obj
  /-- The map is a levelwise weak homotopy equivalence followed, at every `⟨m⟩`, by a homotopy
  k-category map. -/
  isHomotopyNCategory : ∃ (P : SegalGamma ⥤ NUpleSimplicialSpace.{0} k)
    (j : PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n k ⟶ P) (c : P ⟶ obj),
    j ≫ c = incl ∧ (∀ m K, IsWeakEquivalence ((j.app m).app K)) ∧
      ∀ m, IsHomotopyNCategory (c.app m)

end HigherBord
