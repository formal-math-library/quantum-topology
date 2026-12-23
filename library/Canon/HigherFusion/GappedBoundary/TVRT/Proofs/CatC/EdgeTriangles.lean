/-
Right exact displayed functors compose as edges of the diagram of strings.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.EdgeEquivalence
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.EdgeTriangle

/-!
# Composites of edges between families of linear categories

## Main results

* `FurtherProofs.CatC.exists_triangle`
* `FurtherProofs.CatC.isInvertibleString_edgeString`
-/

open CategoryTheory HigherCat Simplicial Opposite BraidedDualizability.BrTensModel.Universe

namespace FurtherProofs.CatC

open Displayed

variable {m : SegalGamma}

/-- The triangle of right exact displayed functors is a string of right exact functors. -/
theorem prop_triangle {V V' V'' : Displayed m (Fin 1)} (hV : V.IsRexFamily)
    (hV' : V'.IsRexFamily) (hV'' : V''.IsRexFamily) {F : Map V V'} (hF : IsRexMap F)
    {G : Map V' V''} (hG : IsRexMap G) :
    rexEdge.toCondition.prop (triangle F G) := by
  refine rexEdge.isLocal_toCondition.glue (n := 1) (hasPushes_triangle F G) ?_ ?_
  · have h : (Canon.SimplicialSpace.frontIncl 1 1).toOrderHom =
        (SimplexCategory.δ (2 : Fin 3)).toOrderHom := by
      ext i
      fin_cases i <;> rfl
    rw [h]
    exact rexEdge.isLocal_toCondition.of_iso (firstFaceIso F G) (isVertical_firstFace F G)
      (isRexEdge_mapEdge hV hV' hF).prop
  · have h : (Canon.SimplicialSpace.backIncl 1 1).toOrderHom =
        (SimplexCategory.δ (0 : Fin 3)).toOrderHom := by
      ext i
      fin_cases i <;> rfl
    rw [h]
    exact rexEdge.isLocal_toCondition.of_iso (lastFaceIso F G) (isVertical_lastFace F G)
      (isRexEdge_mapEdge hV' hV'' hG).prop

/-- The triangle of right exact displayed functors, as a string. -/
def triangleString {x y z : RexPoint m} (F : RexHom x.val y.val) (G : RexHom y.val z.val) :
    Strings ![x, y, z] :=
  ⟨⟨triangle F.map G.map, prop_triangle x.isRexFamily y.isRexFamily z.isRexFamily F.isRexMap
    G.isRexMap⟩, fun i => match i with
      | 0 => Condition.Cell.ext_val (vertex_obj x.val 0)
      | 1 => Condition.Cell.ext_val (vertex_obj y.val 0)
      | 2 => Condition.Cell.ext_val (vertex_obj z.val 0)⟩

/-- Right exact displayed functors compose as edges. -/
theorem exists_triangle (x y z : RexPoint m) :
    ∃ (T : RexHom x.val y.val × RexHom y.val z.val → Strings ![x, y, z])
      (a : ∀ p, (firstEdge _ _ _).obj (T p) ≅ (edgeString x y).obj p.1)
      (b : ∀ p, (secondEdge _ _ _).obj (T p) ≅ (edgeString y z).obj p.2)
      (c : ∀ p, (longEdge _ _ _).obj (T p) ≅
        (edgeString x z).obj ((RexHom.trans.obj p.1).obj p.2)),
      ∀ {p q : RexHom x.val y.val × RexHom y.val z.val} (s : p.1 ⟶ q.1) (t : p.2 ⟶ q.2),
        ∃ u : T p ⟶ T q, (firstEdge _ _ _).map u ≫ (a q).hom = (a p).hom ≫ (edgeString x y).map s ∧
          (secondEdge _ _ _).map u ≫ (b q).hom = (b p).hom ≫ (edgeString y z).map t ∧
            (longEdge _ _ _).map u ≫ (c q).hom = (c p).hom ≫ (edgeString x z).map
              ((RexHom.trans.map s).app p.2 ≫ (RexHom.trans.obj q.1).map t) := by
  refine ⟨fun p => triangleString p.1 p.2,
    fun p => ObjectProperty.isoMk _ (Condition.cellIso (firstFaceIso p.1.map p.2.map).symm
      (IsVertical.inv (e := firstFaceIso p.1.map p.2.map) (isVertical_firstFace _ _))),
    fun p => ObjectProperty.isoMk _ (Condition.cellIso (lastFaceIso p.1.map p.2.map).symm
      (IsVertical.inv (e := lastFaceIso p.1.map p.2.map) (isVertical_lastFace _ _))),
    fun p => ObjectProperty.isoMk _ (Condition.cellIso (longFaceIso p.1.map p.2.map).symm
      (IsVertical.inv (e := longFaceIso p.1.map p.2.map) (isVertical_longFace _ _))),
    fun {p q} s t => ⟨⟨triangleMap s t, isVertical_triangleMap s t⟩, ?_, ?_, ?_⟩⟩
  · exact ObjectProperty.hom_ext _ (Subtype.ext (firstFace_naturality s t))
  · exact ObjectProperty.hom_ext _ (Subtype.ext (lastFace_naturality s t))
  · exact ObjectProperty.hom_ext _ (Subtype.ext (longFace_naturality s t))

/-- Edges with an inverse are invertible. -/
theorem isInvertibleString_edgeString {x y : RexPoint m} {F : RexHom x.val y.val}
    {G : RexHom y.val x.val} (h : Nonempty ((RexHom.trans.obj F).obj G ≅ RexHom.refl x.val))
    (h' : Nonempty ((RexHom.trans.obj G).obj F ≅ RexHom.refl y.val)) :
    IsInvertibleString (column rexDiagram m) ((edgeString x y).obj F).obj := by
  obtain ⟨T, a, b, c, -⟩ := exists_triangle x y x
  obtain ⟨T', a', b', c', -⟩ := exists_triangle y x y
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := h'
  obtain ⟨d⟩ := nonempty_edgeString_refl_iso x
  obtain ⟨d'⟩ := nonempty_edgeString_refl_iso y
  exact ⟨⟨(T (F, G)).obj, x, ⟨(ObjectProperty.ι _).mapIso (a (F, G))⟩,
    ⟨(ObjectProperty.ι _).mapIso (c (F, G) ≪≫ (edgeString x x).mapIso e) ≪≫ d⟩⟩,
    ⟨(T' (G, F)).obj, y, ⟨(ObjectProperty.ι _).mapIso (b' (G, F))⟩,
      ⟨(ObjectProperty.ι _).mapIso (c' (G, F) ≪≫ (edgeString y y).mapIso e') ≪≫ d'⟩⟩⟩

end FurtherProofs.CatC
