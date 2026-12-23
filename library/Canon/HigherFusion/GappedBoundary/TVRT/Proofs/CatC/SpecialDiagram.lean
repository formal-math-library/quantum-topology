/-
Diagrams of strings over finite pointed sets with the Segal condition.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.StringLabels

/-!
# Special diagrams of strings

The space of a diagram of strings over the finite pointed sets is a symmetric monoidal 2-fold Segal
space when the points, the edges and the maps of edges over `⟨m⟩` are families of `m` such over
`⟨1⟩`, the points up to invertible edges and the edges up to isomorphism.

## Main definitions

* `FurtherProofs.CatC.IsSpecialDiagram`: the diagrams with this property.
-/

open CategoryTheory HigherCat Simplicial Opposite
open BraidedDualizability.BrTensModel.Universe

namespace FurtherProofs.CatC

/-- The points, the edges and the maps of edges of a diagram of strings over `⟨m⟩` are families of
such over `⟨1⟩`. -/
structure IsSpecialDiagram (Q : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{1, 1}) : Prop where
  /-- The columns are simplicial categories of strings. -/
  isStringColumn (m : SegalGamma) : IsStringColumn (column Q m)
  /-- Points have no morphisms but identities. -/
  eq_of_hom (m : SegalGamma) (x y : (column Q m).obj (op ⦋0⦌)) : (x ⟶ y) → x = y
  /-- Families of points come from a point, up to invertible edges. -/
  exists_point (m : ℕ) (x : Fin m → (column Q (1 : ℕ)).obj (op ⦋0⦌)) :
    ∃ y : (column Q m).obj (op ⦋0⦌), ∀ j, ∃ f : Strings ![(columnMap Q
      (SegalGamma.segalMorphism m j) _).obj y, x j], IsInvertibleString (column Q (1 : ℕ)) f.obj
  /-- Families of edges come from an edge. -/
  exists_edge (m : ℕ) (x y : (column Q m).obj (op ⦋0⦌))
    (f : ∀ j : Fin m, Strings ![(columnMap Q (SegalGamma.segalMorphism m j) _).obj x,
      (columnMap Q (SegalGamma.segalMorphism m j) _).obj y]) : ∃ g : Strings ![x, y],
    ∀ j, Nonempty ((columnMap Q (SegalGamma.segalMorphism m j) _).obj g.obj ≅ (f j).obj)
  /-- Families of maps of edges come from a unique one. -/
  existsUnique_hom (m : ℕ) (x y : (column Q m).obj (op ⦋0⦌)) (g g' : Strings ![x, y])
    (u : ∀ j : Fin m, (columnMap Q (SegalGamma.segalMorphism m j) _).obj g.obj ⟶
      (columnMap Q (SegalGamma.segalMorphism m j) _).obj g'.obj) :
    ∃! v : g.obj ⟶ g'.obj, ∀ j, (columnMap Q (SegalGamma.segalMorphism m j) _).map v = u j

end FurtherProofs.CatC
