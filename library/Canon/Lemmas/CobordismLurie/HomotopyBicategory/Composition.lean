/-
The composition of the homotopy bicategory, by the spaces of triangles.
-/
import Canon.CobordismLurie.HomotopyBicategory.Diagram.Bicategory

/-!
# The composition of the homotopy bicategory

The horizontal composition of the homotopy bicategory of an n-fold Segal space is the way from the
pairs of short edges back to the triangles, an equivalence, and on to the long edge.

## Main results

* `CobordismLurie.IsSegalDiagram.exists_comp_iso_edge`
-/

universe u

open CategoryTheory CategoryTheory.Prod HigherCat

namespace CobordismLurie.IsSegalDiagram

open LabelledSimplex

/-- The comparison of the composite of the short edges with the long edge is natural. -/
private theorem map_comp_pairIso {O : Type*} {P : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{u, u}}
    (hP : IsSegalDiagram P) {a b c : O} {T T' : level P (triple a b c)} (w : T ⟶ T') :
    (hP.compFunctor a b c).map ((pr P (edge₀₁ a b c)).map w ×ₘ 𝟙 ((pr P (edge₁₂ a b c)).obj T)) ≫
      (hP.compFunctor a b c).map (𝟙 ((pr P (edge₀₁ a b c)).obj T') ×ₘ
        (pr P (edge₁₂ a b c)).map w) ≫ ((hP.pairIso a b c).app T').hom =
    ((hP.pairIso a b c).app T).hom ≫ (pr P (edge₀₂ a b c)).map w := by
  rw [← Functor.map_comp_assoc]
  refine Eq.trans (congrArg (fun v => (hP.compFunctor a b c).map v ≫ _) ?_)
    ((hP.pairIso a b c).hom.naturality w)
  exact CategoryTheory.Prod.hom_ext (Category.comp_id _) (Category.id_comp _)

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}

/-- **The horizontal composition.**  For objects `a`, `b`, `c` the functor from the first homotopy
category of the triangles over them to the pairs of 1-morphisms, given by the two short edges, is an
equivalence, and the composite of the short edges of a triangle is its long edge, naturally in the
triangle. -/
theorem exists_comp_iso_edge (hX : IsNFoldSegal X) (a b c : X.Obj) :
    (pairFunctor (simplexDiagram hX).toFunctor a b c).IsEquivalence ∧
      ∃ e : ∀ T : level (simplexDiagram hX).toFunctor (triple a b c),
        (bicategory hX).comp ((pr (simplexDiagram hX).toFunctor (edge₀₁ a b c)).obj T)
          ((pr (simplexDiagram hX).toFunctor (edge₁₂ a b c)).obj T) ≅
        (pr (simplexDiagram hX).toFunctor (edge₀₂ a b c)).obj T,
        ∀ {T T' : level (simplexDiagram hX).toFunctor (triple a b c)} (w : T ⟶ T'),
          (bicategory hX).whiskerRight ((pr (simplexDiagram hX).toFunctor (edge₀₁ a b c)).map w)
              ((pr (simplexDiagram hX).toFunctor (edge₁₂ a b c)).obj T) ≫
            (bicategory hX).whiskerLeft ((pr (simplexDiagram hX).toFunctor (edge₀₁ a b c)).obj T')
              ((pr (simplexDiagram hX).toFunctor (edge₁₂ a b c)).map w) ≫ (e T').hom =
          (e T).hom ≫ (pr (simplexDiagram hX).toFunctor (edge₀₂ a b c)).map w := by
  have hP := isSegalDiagram_simplexDiagram hX
  refine ⟨hP.isEquivalence_pairFunctor a b c, fun T => (hP.pairIso a b c).app T, fun {T T'} w => ?_⟩
  exact map_comp_pairIso hP w

end CobordismLurie.IsSegalDiagram
