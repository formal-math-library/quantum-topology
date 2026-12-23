/-
The values at vertices of the families of strings of level diagrams.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Compatible.FirstRow
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.StringCurry
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.StringFamily
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.UniversalArrows
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows

/-!
# The values at vertices of the families of strings of level diagrams

The family of a string of level diagrams has at a vertex of the string the diagram of the level
diagram there.  It comes from the first row, and for a level diagram of the Morita 3-category its
edges are coCartesian over the restrictions that keep steps.

## Main results

* `ComparisonTheorems.TCPresentation.Points.stringFamily_evalVertex`: the values at vertices.
* `ComparisonTheorems.TCPresentation.Points.isCoCartesianEdge_levelDiagram`: the coCartesian edges.
-/

universe v w u w'

noncomputable section

open CategoryTheory Bicategory Simplicial SSet Opposite MonoidalCategory InfinityCat Canon
open CartesianMonoidalCategory (fst snd lift)
open Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation

/-- The edge of the first row of a bicategory that a diagram gives. -/
theorem toHom_firstRow_app_edge {B : Type v} [Bicategory.{w, w'} B] {K : SSet.{max v w w'}}
    (X : Diagram K B) {x y : K _⦋0⦌} (e : Edge x y) :
    (X.toHom ≫ firstRow B).app _ e.edge = cellEdge (Chains.const ⦋0⦌ (X.map e)) :=
  (congrArg ((firstRow B).app _) (toHom_app_edge X e)).trans (firstRow_cellEdge _)

/-- The value at a vertex of a curried map. -/
theorem curry_comp_evalVertex {K T N N' W W' : SSet.{u}} {P : K ⊗ T ⟶ N} {Φ : N ⟶ W} {v : K _⦋0⦌}
    {Q : T ⟶ N'} {j : N' ⟶ N} {D : N' ⟶ W'} {r : W' ⟶ W}
    (h : lift (SSet.const v) (𝟙 T) ≫ P = Q ≫ j) (h' : j ≫ Φ = D ≫ r) :
    MonoidalClosed.curry (P ≫ Φ) ≫ evalVertex W v = (Q ≫ D) ≫ r := by
  rw [StrongArrows.comp_evalVertex, MonoidalClosed.uncurry_curry, ← Category.assoc, h,
    Category.assoc, h', Category.assoc]

namespace Points

variable {k : Type w} [Field k] {m a : ℕ}

/-- The diagram of a string is at each vertex the diagram of the level diagram there. -/
theorem comap_stringDiagram {b : ℕ} {V : Fin (b + 1) → LevelData k m (Fin (a + 1))}
    {c : SimplexCategory} (X : Fin (c.len + 1) ⥤ LevelString V) (hX : ∀ i, IsNormal (X.obj i))
    (v : Fin (b + 1)) :
    (stringDiagram X hX).comap (nerveMap (CategoryTheory.Prod.sectR v (Place.{w + 2} m a))) =
      Chains.constDiagram c (levelDiagram (𝟙 _) (V v)).as :=
  congrArg Diagrams.as (curry_obj (𝟙 _) X hX v)

/-- The morphism of places of the image of an edge. -/
theorem placeHom_map {K : SSet.{u}} (P : K ⟶ nerve (Place.{u} m a)) {x y : K _⦋0⦌} (e : Edge x y) :
    placeHom (𝟙 _) (e.map P) = placeHom P e :=
  congrArg nerve.homEquiv (Edge.ext rfl)

/-- The diagram of a level diagram over other places. -/
theorem comap_levelDiagram {K : SSet.{u}} (P : K ⟶ nerve (Place.{u} m a))
    (L : LevelData k m (Fin (a + 1))) :
    (levelDiagram (𝟙 _) L).as.comap P = (levelDiagram P L).as :=
  Diagram.ext_heq (fun _ => rfl)
    (fun e => heq_of_eq (congrArg (Place.arrow (LevelHom.id L)) (placeHom_map P e)))
      fun {_ _ _ e f _} _ =>
        arrowComp_heq rfl rfl rfl HEq.rfl (placeHom_map P e) (placeHom_map P f) _ _

/-- The map to a row of a diagram of constant chains comes from the first row. -/
theorem constDiagram_toHom {K : SSet.{w + 2}} (l : Fin 1 → SimplexCategory)
    (X : Diagram K (RexOp.{w} k)) : (Chains.constDiagram (l 0) X).toHom =
      (X.toHom ≫ firstRow _) ≫ (rows (RexOp.{w} k)).map (HigherCat.toZero l).op :=
  rfl

/-- The edges of the diagram of a level diagram of the Morita 3-category are coCartesian over the
restrictions that keep steps. -/
theorem isCoCartesianEdge_levelDiagram {L : LevelData k m (Fin (a + 1))} (hL : L.IsMoritaLevel)
    (e : (nerve (Place.{w + 2} m a)) _⦋1⦌) (he : ∀ s : Fin (ComposableArrows.right e).steps,
      Fin.val ((ComposableArrows.hom e).index s.succ) =
        (ComposableArrows.hom e).index s.castSucc + 1) :
    IsCoCartesianEdge ((rexProj k).app (op (HigherCat.zeroIndex 1)))
      (((levelDiagram (𝟙 _) L).as.toHom ≫ firstRow _).app _ e) := by
  obtain ⟨p, q, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have h : (levelDiagram (𝟙 _) L).as.map (nerve.edgeMk f) = Place.arrow (LevelHom.id L) f :=
    congrArg (Place.arrow _) (nerve.homEquiv_edgeMk f)
  have key := toHom_firstRow_app_edge (levelDiagram (𝟙 _) L).as (nerve.edgeMk f)
  rw [h] at key
  exact key ▸ (Place.isUniversalHom_arrow hL f he).isCoCartesianEdge (op (HigherCat.zeroIndex 1))

/-- The places of the families at a vertex of a simplex. -/
theorem lift_const_placeMap (A : FinPtd.{u}) (I : Fin 1 → SimplexCategory) (b : SimplexCategory)
    (v : (stdSimplex.{u}.obj b) _⦋0⦌) :
    lift (SSet.const v) (𝟙 _) ≫ placeMap A I b = (nerveProd _ _ ≫ nerveMap (placeFunctor A I)) ≫
      nerveMap (CategoryTheory.Prod.sectR ((stdSimplex.objEquiv v).toOrderHom 0) _) :=
  rfl

/-- The value at a vertex of the family of a string is the diagram of the level diagram there. -/
theorem stringFamily_evalVertex {I : Fin 1 → SimplexCategory} {b : SimplexCategory}
    {l : Fin 1 → SimplexCategory} {V : Fin (b.len + 1) → LevelData k m (Fin ((I 0).len + 1))}
    (X : Fin ((l 0).len + 1) ⥤ LevelString V) (hX : ∀ i, IsNormal (X.obj i))
    (v : (stdSimplex.{w + 2}.obj b) _⦋0⦌) : stringFamily X hX ≫ evalVertex _ v =
      ((nerveProd _ _ ≫ nerveMap (placeFunctor (FinPtd.ofGamma.obj (m : ℕ)) I)) ≫
        (levelDiagram (𝟙 _) (V ((stdSimplex.objEquiv v).toOrderHom 0))).as.toHom ≫ firstRow _) ≫
          (rows (RexOp.{w} k)).map (HigherCat.toZero l).op :=
  curry_comp_evalVertex (lift_const_placeMap _ I b v) ((toHom_comap _ _).symm.trans
    ((congrArg Diagram.toHom (comap_stringDiagram X hX _)).trans (constDiagram_toHom l _)))

end Points

end ComparisonTheorems.TCPresentation
