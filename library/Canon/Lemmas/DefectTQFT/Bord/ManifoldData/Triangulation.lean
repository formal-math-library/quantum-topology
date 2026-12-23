/-
Triangulations of decorated manifolds, and defect data that triangulate one another.
-/
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData
import Canon.Lemmas.DefectTQFT.SmoothSphere.Labelled
import Canon.Lemmas.FurtherTheory.PointDefects.Raise

/-!
# Defect data of complexes and of manifolds

A labelled complex triangulates a decorated manifold with smooth strata when a homeomorphism of its
realisation keeps labels and orientations.  Defect data whose spheres are complexes triangulate
data whose spheres are manifolds when they have the same labels and the spheres around each label
triangulate one another.

## Main definitions

* `DefectTQFT.StratifiedComplex.IsDecoratedTriangulation`: triangulations of decorated manifolds.
* `DefectTQFT.DefectData.IsTriangulationOf`: triangulations of adjacency maps.
-/

open OrientedStratified
open FurtherTheory.PointDefects (raise tail)

universe u v

namespace DefectTQFT

/-- The homeomorphism `h` of the realisation of the complex `P` triangulates the decorated manifold
`M`: it keeps the labels, and the coordinates of a simplex that is top in its stratum have its sign
for the orientation of the stratum. -/
abbrev StratifiedComplex.IsDecoratedTriangulation {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ}
    {L : Fin (n + 1) → Type v} {X : Type u} [TopologicalSpace X] (P : StratifiedComplex L 0)
    (M : Decorated C L X) (h : P.Space ≃ₜ X) : Prop :=
  P.IsLabelledTriangulation M.toStratification M.label h

open StratifiedComplex in
/-- The defect data `D` triangulate the system `F` of adjacency maps on the same labels: around a
point with any label and sign, a complex in the class that `D` prescribes triangulates a manifold in
the class that `F` prescribes, and the same holds for the strata of positive dimension. -/
def DefectData.IsTriangulationOf :
    ∀ {n : ℕ} (D : DefectData.{u} n), (adjacencyLevel.{u} n).Maps D.Label → Prop
  | 0, _, _ => True
  | n + 1, D, F => (tail D).IsTriangulationOf F.1 ∧ ∀ (x : D.Label 0) (ε : ℤˣ),
      ∃ (P : StratifiedComplex (tail D).Label 0)
        (M : modelledSpheres ((adjacencyLevel n).models F.1)) (h : P.Space ≃ₜ UnitSphere n),
        Class.mk (raise P) = D.adjacency 0 x ε ∧ Quot.mk _ M = F.2.1 x ε ∧
          P.IsDecoratedTriangulation M.1 h

end DefectTQFT
