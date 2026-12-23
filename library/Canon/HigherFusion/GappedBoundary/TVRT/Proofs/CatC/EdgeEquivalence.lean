/-
Right exact displayed functors are the edges of the diagram of strings.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.EdgeStrings

/-!
# Edges between families of linear categories

The edges between two families of finitely cocomplete linear categories are the right exact
displayed functors, identities are degenerate edges, and edges restrict as functors do.

## Main results

* `FurtherProofs.CatC.isEquivalence_edgeString`
* `FurtherProofs.CatC.nonempty_edgeString_refl_iso`
* `FurtherProofs.CatC.nonempty_edgeString_restrict_iso`
-/

open CategoryTheory HigherCat Simplicial Opposite BraidedDualizability.BrTensModel.Universe

namespace FurtherProofs.CatC

open Displayed

variable {m m' : SegalGamma}

/-- All edges between two points are right exact displayed functors. -/
theorem isEquivalence_edgeString (x y : RexPoint m) : (edgeString x y).IsEquivalence where
  faithful := ⟨fun h => transMap_injective (congrArg (fun u => u.hom.1) h)⟩
  full := ⟨fun u => by
    obtain ⟨t, ht, -⟩ := existsUnique_transMap u.hom.2
    exact ⟨t, ObjectProperty.hom_ext _ (Subtype.ext ht)⟩⟩
  essSurj := ⟨fun e => by
    obtain ⟨F, hF, a, ha⟩ := IsRexEdge.exists_mapEdge (W := e.obj.val)
      (e.obj.property.2 OrderHom.id) (congrArg Condition.Cell.val (e.property 0))
        (congrArg Condition.Cell.val (e.property 1))
    exact ⟨⟨F, hF⟩, ⟨ObjectProperty.isoMk _ (Condition.cellIso a ha)⟩⟩⟩

/-- The edge of the identity, as a degenerate edge. -/
def reflEdge (V : Displayed m (Fin 1)) :
    mapEdge (𝟙 V : V ⟶ V) ⟶ V.restrict (𝟙 m) (SimplexCategory.σ (0 : Fin 1)).toOrderHom where
  obj {i k r} x := match i with
    | 0 => x
    | 1 => x
  map {i j h k l r g x y} a := match i, j with
    | 0, 0 => a
    | 0, 1 => a
    | 1, 1 => a
    | 1, 0 => a.elim
  map_id {i k r} x := match i with
    | 0 => rfl
    | 1 => rfl
  map_comp {i j l h h' k k' k'' r g g' x y z} a b := by
    match i, j, l with
    | 0, 0, 0 => rfl
    | 0, 0, 1 => rfl
    | 0, 1, 1 => rfl
    | 1, 1, 1 => rfl
    | 0, 1, 0 => exact b.elim
    | 1, 0, 0 => exact a.elim
    | 1, 0, 1 => exact a.elim
    | 1, 1, 0 => exact b.elim

instance (V : Displayed m (Fin 1)) : IsIso (reflEdge V) := by
  refine isIso_of_bijective _ (fun {i k r} => ?_) (fun {i j h k l r g x y} => ?_)
  · match i with
    | 0 => exact Function.bijective_id
    | 1 => exact Function.bijective_id
  · match i, j with
    | 0, 0 => exact Function.bijective_id
    | 0, 1 => exact Function.bijective_id
    | 1, 1 => exact Function.bijective_id
    | 1, 0 => exact absurd h (by decide)

/-- The edge of the identity is degenerate. -/
noncomputable def reflEdgeIso (V : Displayed m (Fin 1)) :
    mapEdge (𝟙 V : V ⟶ V) ≅ V.restrict (𝟙 m) (SimplexCategory.σ (0 : Fin 1)).toOrderHom :=
  asIso (reflEdge V)

theorem isVertical_reflEdge (V : Displayed m (Fin 1)) : IsVertical (reflEdge V) := fun i =>
  match i with
  | 0 => ⟨rfl, rfl⟩
  | 1 => ⟨rfl, rfl⟩

/-- The identity is a degenerate edge. -/
theorem nonempty_edgeString_refl_iso (x : RexPoint m) :
    Nonempty (((edgeString x x).obj (RexHom.refl x.val)).obj ≅
      (restrictFunctor (column rexDiagram m) (SimplexCategory.σ 0)).obj x) :=
  ⟨Condition.cellIso (reflEdgeIso x.val) (isVertical_reflEdge x.val)⟩

/-- Edges restrict as displayed functors. -/
theorem nonempty_edgeString_restrict_iso (f : m ⟶ m') (x y : RexPoint m) :
    Nonempty (edgeString x y ⋙ ObjectProperty.ι _ ⋙ columnMap rexDiagram f (op ⦋1⦌) ≅
      RexHom.restrict f ⋙ edgeString ((columnMap rexDiagram f (op ⦋0⦌)).obj x)
        ((columnMap rexDiagram f (op ⦋0⦌)).obj y) ⋙ ObjectProperty.ι _) := by
  refine ⟨NatIso.ofComponents (fun F => ?_) fun {F G} t => ?_⟩
  · exact (Condition.cellIso
      (W := ((RexHom.restrict f ⋙ edgeString ((columnMap rexDiagram f (op ⦋0⦌)).obj x)
        ((columnMap rexDiagram f (op ⦋0⦌)).obj y) ⋙ ObjectProperty.ι _).obj F))
      (W' := ((edgeString x y ⋙ ObjectProperty.ι _ ⋙ columnMap rexDiagram f (op ⦋1⦌)).obj F))
      (edgeRestrictIso F.map f) (isVertical_edgeRestrict F.map f)).symm
  · exact Subtype.ext (edgeRestrict_naturality t f)

end FurtherProofs.CatC
