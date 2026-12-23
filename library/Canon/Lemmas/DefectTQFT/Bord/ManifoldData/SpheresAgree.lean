/-
Decorated spheres as complexes and as manifolds.
-/
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData.Triangulation

/-!
# Decorated spheres as complexes and as manifolds

The spheres of defect data `D` and those of a system `F` of adjacency maps agree when triangulating
is a bijection between their classes.

## Main definitions

* `DefectTQFT.DefectData.IsSphere`: the complexes that are decorated spheres of given data.
* `DefectTQFT.SpheresAgree`: triangulating is a bijection of classes.
-/

open OrientedStratified

universe u

namespace DefectTQFT

open StratifiedComplex

variable {n : ℕ}

/-- The complex `P` is a decorated sphere of dimension `n` of the data `D`. -/
def DefectData.IsSphere (D : DefectData.{u} n) (P : StratifiedComplex D.Label 0) : Prop :=
  (∀ v ∈ P.vertices, IsModelledAt D.adjacency P v) ∧ ∃ o : ℤˣ,
    Equivalent P.underlying
      (joinSphere 0 ⟨Fin.last n, ⟨⟨⟩, rfl⟩⟩ o (empty (bulkLabels.{u} n) (n + 1)))

/-- Triangulating is a bijection between the classes of decorated spheres of the data `D` and of the
adjacency maps `F`: every sphere triangulates one, every sphere is triangulated by one, and two
complexes are equivalent exactly when the spheres that they triangulate are isomorphic. -/
structure SpheresAgree (D : DefectData.{u} n) (F : (adjacencyLevel.{u} n).Maps D.Label) :
    Prop where
  exists_manifold : ∀ P, D.IsSphere P → ∃ M ∈ modelledSpheres ((adjacencyLevel n).models F),
    ∃ h : P.Space ≃ₜ UnitSphere n, P.IsDecoratedTriangulation M h
  exists_complex : ∀ M ∈ modelledSpheres ((adjacencyLevel n).models F), ∃ P, D.IsSphere P ∧
    ∃ h : P.Space ≃ₜ UnitSphere n, P.IsDecoratedTriangulation M h
  equivalent_iff : ∀ {P P' : StratifiedComplex D.Label 0}
    {M M' : Decorated fullSpace D.Label (UnitSphere n)} {h : P.Space ≃ₜ UnitSphere n}
    {h' : P'.Space ≃ₜ UnitSphere n}, D.IsSphere P → D.IsSphere P' → M.IsTopOriented →
    M'.IsTopOriented → P.IsDecoratedTriangulation M h → P'.IsDecoratedTriangulation M' h' →
      (P.Equivalent P' ↔ M.Equivalent M')

end DefectTQFT
