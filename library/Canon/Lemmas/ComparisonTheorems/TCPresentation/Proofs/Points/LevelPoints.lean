import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.Algebra
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.LevelDiagram

/-!
# The points of a level diagram at places

A simplicial set over the nerve of the category of places gives, for every level diagram, the
diagram of the categories of points of its restrictions.  The spines of points form a transformation
to the diagram of the families of categories.

## Main definitions

* `ComparisonTheorems.TCPresentation.Points.levelPoints`: the diagram of the categories of points.
* `ComparisonTheorems.TCPresentation.Points.levelSpine`: the spines of points.
-/

universe w u

noncomputable section

open CategoryTheory Simplicial SSet Canon

namespace ComparisonTheorems.TCPresentation.Points

variable {k : Type w} [Field k] {m a : ℕ}

/-- An isomorphism and its inverse cancel at the end of a composite. -/
theorem comp_inv_comp_hom {C : Type*} [Category C] {x₀ x₁ x₂ x₃ x₄ : C} {f : x₀ ⟶ x₁} {g : x₁ ⟶ x₂}
    {h : x₂ ⟶ x₃} (e : x₄ ≅ x₃) : (f ≫ g ≫ h ≫ e.inv) ≫ e.hom = f ≫ g ≫ h := by
  simp

/-- The 2-cells of composites on the spines of points are the comparisons of the points. -/
theorem Place.arrowComp_hom_app {L M O : LevelData k m (Fin (a + 1))} {F : LevelHom L M}
    {G : LevelHom M O} {H : LevelHom L O} (c : F.comp G ≅ H) {p q s : Place.{u} m a} {u : p ⟶ q}
    {v : q ⟶ s} {uv : p ⟶ s} (h : u ≫ v = uv) (x : LevelPoint (L.pullback p.colourMap p.index)) :
    (arrowComp c h).hom.natTrans.app ((p.spine L).obj x) ≫ (arrowIso H uv).hom.app x =
      (arrow G v).functor.map ((arrowIso F u).hom.app x) ≫
        (arrowIso G v).hom.app ((move F u).obj x) ≫ (s.spine O).map ((moveComp c h).hom.app x) :=
  (congrArg (· ≫ _) (compCell_hom_app (arrowIso F u) (arrowIso G v) (arrowIso H uv) (moveComp c h)
    (congrArg Hom.cellMap h) x)).trans (comp_inv_comp_hom ((arrowIso H uv).app x))

section

variable {K : SSet.{u}} (P : K ⟶ nerve (Place.{u} m a)) (L : LevelData k m (Fin (a + 1)))

/-- The restriction of a level diagram to the place of a vertex. -/
abbrev levelAt (s : K _⦋0⦌) :
    LevelData k (placeAt P s).colours (Fin ((placeAt P s).steps + 1)) :=
  L.pullback (placeAt P s).colourMap (placeAt P s).index

/-- The diagram of the categories of points of a level diagram at places. -/
def levelPoints : CatDiagram.{u, w, w} K where
  obj s := LevelPoint (levelAt P L s)
  map e := Place.move (LevelHom.id L) (placeHom P e)
  comp t := Place.moveComp (LevelHom.idCompIso (LevelHom.id L)) (placeHom_comp P t)

end

/-- The spines of the points of a level diagram at places. -/
def levelSpine {K : SSet.{w + 2}} (P : K ⟶ nerve (Place.{w + 2} m a))
    (L : LevelData k m (Fin (a + 1))) :
    CatTrans (levelPoints P L) (totalDiagram (levelDiagram P L).as) where
  app s := (placeAt P s).spine L
  naturality e := Place.arrowIso (LevelHom.id L) (placeHom P e)
  naturality_comp t x := Place.arrowComp_hom_app _ (placeHom_comp P t) x

end ComparisonTheorems.TCPresentation.Points
