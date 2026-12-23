/-
The restriction of diagrams of categories along maps of simplicial sets.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.CatDiagram

/-!
# Restrictions and strict transformations of diagrams of categories

* `ComparisonTheorems.TCPresentation.CatDiagram.comap f A`, `ComparisonTheorems.TCPresentation.CatTrans.comap`:
  restriction along a map of simplicial sets.
* `ComparisonTheorems.TCPresentation.CatTrans.ofEq`: functors that commute with those of the edges.
-/

universe a v₁ v₂ u₁ u₂

open CategoryTheory Simplicial SSet

namespace ComparisonTheorems.TCPresentation

variable {K L : SSet.{a}}

/-- The restriction of a diagram of categories along a map of simplicial sets. -/
def CatDiagram.comap (f : K ⟶ L) (A : CatDiagram.{a, v₁, u₁} L) : CatDiagram.{a, v₁, u₁} K where
  obj x := A.obj (f.app _ x)
  map e := A.map (e.map f)
  comp t := A.comp (t.map f)

namespace CatTrans

/-- The restriction of a transformation of diagrams of categories. -/
def comap (f : K ⟶ L) {A : CatDiagram.{a, v₁, u₁} L} {T : CatDiagram.{a, v₂, u₂} L}
    (σ : CatTrans A T) : CatTrans (A.comap f) (T.comap f) where
  app x := σ.app (f.app _ x)
  naturality e := σ.naturality (e.map f)
  naturality_comp t := σ.naturality_comp (t.map f)

/-- Functors that commute with those of the edges form a transformation if the isomorphisms of the
triangles are equalities. -/
def ofEq {A : CatDiagram.{a, v₁, u₁} K} {T : CatDiagram.{a, v₂, u₂} K}
    (app : ∀ x, A.obj x ⥤ T.obj x)
    (h : ∀ {x y : K _⦋0⦌} (e : Edge x y), app x ⋙ T.map e = A.map e ⋙ app y)
    (hA : ∀ {x y z : K _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
      (t : Edge.CompStruct e f g), ∃ p, A.comp t = eqToIso p)
    (hT : ∀ {x y z : K _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
      (t : Edge.CompStruct e f g), ∃ p, T.comp t = eqToIso p) : CatTrans A T where
  app := app
  naturality e := eqToIso (h e)
  naturality_comp t a := by
    obtain ⟨p, hp⟩ := hA t
    obtain ⟨q, hq⟩ := hT t
    simp [hp, hq, eqToHom_app, eqToHom_map]

end CatTrans

end ComparisonTheorems.TCPresentation
