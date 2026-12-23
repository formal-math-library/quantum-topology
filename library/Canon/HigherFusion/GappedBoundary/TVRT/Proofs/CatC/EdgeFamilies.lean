/-
Edges over finite pointed sets as families.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Triangles

/-!
# Families of edges

In a symmetric monoidal 2-category the 1-morphisms between two objects over `⟨m⟩` and the
2-morphisms between them are families of `m` such over `⟨1⟩`. Over `⟨0⟩` there is exactly one of
each.

## Main definitions

* `FurtherProofs.CatC.HasEdgeFamilies Q`: diagrams of strings with this property.
-/

open CategoryTheory HigherCat Opposite

namespace FurtherProofs.CatC

/-- The edges and the maps of edges over `⟨m⟩` are families of such over `⟨1⟩`. -/
class HasEdgeFamilies (Q : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{0, 0}) : Prop where
  /-- Families of edges come from an edge. -/
  exists_edge : ∀ {m : ℕ} (x y : Simplices Q 0 m) (f : Fin m → Simplices Q 1 (1 : ℕ)),
    (∀ j, (vertex 0).obj (f j) = (Images.push (SegalGamma.segalMorphism m j)).obj x) →
      (∀ j, (vertex 1).obj (f j) = (Images.push (SegalGamma.segalMorphism m j)).obj y) →
        ∃ g : Simplices Q 1 m, (vertex 0).obj g = x ∧ (vertex 1).obj g = y ∧
          ∀ j, Nonempty ((Images.push (SegalGamma.segalMorphism m j)).obj g ≅ f j)
  /-- Families of maps of edges with equal ends come from a unique one. -/
  existsUnique_hom : ∀ {m : ℕ} {g g' : Simplices Q 1 m}, (vertex 0).obj g = (vertex 0).obj g' →
    (vertex 1).obj g = (vertex 1).obj g' →
      ∀ u : ∀ j : Fin m, (Images.push (SegalGamma.segalMorphism m j)).obj g ⟶
        (Images.push (SegalGamma.segalMorphism m j)).obj g',
        ∃! v : g ⟶ g', ∀ j, (Images.push (SegalGamma.segalMorphism m j)).map v = u j

end FurtherProofs.CatC
