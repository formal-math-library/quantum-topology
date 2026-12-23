/-
The categories of theories on decorated complexes and on decorated manifolds.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.BraidedFunctorPrecomp
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.TriangulationsMatch

/-!
# Categories of defect theories

In dimensions up to three, the symmetric monoidal functors on the bordisms of decorated complexes
and those on the bordisms of decorated manifolds with smooth strata form equivalent categories.

## Main result

* `DefectTQFT.DefectData.IsTriangulationOf.isEquivalence_precomp`
-/

open CategoryTheory

universe v w u

namespace DefectTQFT

/-- **Theories on decorated complexes are those on decorated manifolds with smooth strata**, in
dimensions up to three.  Let the data `D` triangulate the adjacency maps `F`.  A symmetric monoidal
equivalence `G` takes each complex and each bordism over `D` to one over `F` that it triangulates,
and `Z ↦ G ⋙ Z` is an equivalence of the categories of symmetric monoidal functors into any
symmetric monoidal category `𝒞`, with monoidal transformations. -/
theorem DefectData.IsTriangulationOf.isEquivalence_precomp {n : ℕ} (hn : n + 1 ≤ 3)
    {D : DefectData.{u} (n + 1)} {F : (adjacencyLevel.{u} (n + 1)).Maps D.Label}
    (hF : D.IsTriangulationOf F) :
    ∃ (G : DefectObj D ⥤ DecoratedClosed F) (_ : G.Braided) (a : ∀ M, Triangulation M (G.obj M)),
      G.IsEquivalence ∧
      (∀ {M N : DefectObj D} (f : M ⟶ N), Triangulates (a M) (a N) f (G.map f)) ∧
      ∀ (𝒞 : Type w) [Category.{v} 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞],
        (BraidedFunctor.precomp 𝒞 G).IsEquivalence :=
  have ⟨G, hG, a, he, h⟩ := (triangulationsMatch hF hn).exists_equivalence
  ⟨G, hG, a, he, h, fun 𝒞 => BraidedFunctor.isEquivalence_precomp 𝒞 G⟩

end DefectTQFT
