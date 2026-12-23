/-
Values of a hub at rectangles as edges with ends on its empty leg.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.HubRows

/-!
# Values in the hub and its leg of units

A value of length one in a hub has an edge, the value at the rectangle over the whole interval, and
at each vertex an edge in the other direction to the value at the vertex.  The rows of lines are
degenerate in that direction, and a unit line reads as its unit on the leg of units.  So lines with
ends at units give edges with ends on that leg.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.valueEdge`, `valueHead`, `valueVertex`: edge, sides and vertices.
* `FusionFieldTheory.CosliceTwo.lineLeg`: **lines with unit ends as edges with ends on the leg.**
* `FusionFieldTheory.CosliceTwo.lift_lineLeg`, `hubRows_valueEdge`: strict lines.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace
open CartesianMonoidalCategory (lift fst snd)
open FusionFieldTheory.Codiagonal (pairIndex pairHom IsBelow)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

section Rectangles

variable (Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) {n a b : SimplexCategory}

/-- The value at a rectangle, as a map. -/
def valueRect (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) :
    (values Y).obj (op n) ⟶ Y.obj (op (pairIndex a b)) :=
  (values Y).map (joinDesc f g h).op ≫ (valuesEval Y).app (op (pairIndex a b))

/-- The values at rectangles of a family. -/
theorem comp_valueRect {W : SSet.{0}} (x : W ⟶ (values Y).obj (op n)) (f : a ⟶ n) (g : b ⟶ n)
    (h : IsBelow f g) : x ≫ valueRect Y f g h = (rectangleValues x).map f g h :=
  rfl

/-- The values do not depend on how the rectangle is written. -/
theorem valueRect_congr {f f' : a ⟶ n} {g g' : b ⟶ n} (hf : f = f') (hg : g = g')
    (h : IsBelow f g) (h' : IsBelow f' g') : valueRect Y f g h = valueRect Y f' g' h' := by
  subst hf hg
  rfl

/-- The values of a face are those after the map of simplices. -/
theorem map_valueRect {m : SimplexCategory} (d : m ⟶ n) (f : a ⟶ m) (g : b ⟶ m)
    (h : IsBelow f g) :
    (values Y).map d.op ≫ valueRect Y f g h = valueRect Y (f ≫ d) (g ≫ d) (h.postcomp d) := by
  refine (congrArg (· ≫ valueRect Y f g h) (Category.id_comp _).symm).trans ?_
  rw [comp_valueRect, ← rectangleValues_comap d (𝟙 _) f g h, ← comp_valueRect, Category.id_comp]

/-- The values at a smaller rectangle. -/
theorem valueRect_map {a' b' : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g)
    (s : a' ⟶ a) (t : b' ⟶ b) :
    valueRect Y f g h ≫ Y.map (pairHom s t).op = valueRect Y (s ≫ f) (t ≫ g) (h.precomp s t) := by
  have e := (rectangleValues (𝟙 ((values Y).obj (op n)))).map_map f g h s t
  rwa [← comp_valueRect, ← comp_valueRect, Category.id_comp, Category.id_comp] at e

end Rectangles

variable {U X : NUpleSimplicialSpace.{0} 3} (u : U ⟶ X)

/-- The pairs of the hub. -/
abbrev hubPairs : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  hubPlace.op ⋙ relHom u

/-- The place of the cells with no steps in the last direction among the pairs. -/
def hubCellIndex (s : SimplexCategory) :
    (consFunctor 1).obj (s, zeroIndex 1) ⟶ hubPlace.obj (pairIndex ⦋0⦌ s) :=
  fun i ↦ match i with
    | 0 => 𝟙 s
    | 1 => 𝟙 ⦋0⦌

/-- The cells with no steps in the last direction. -/
def hubCell (s : SimplexCategory) :
    (hubPairs u).obj (op (pairIndex ⦋0⦌ s)) ⟶
      ((relHom u).curry.obj (op s)).obj (op (zeroIndex 1)) :=
  (relHom u).map (hubCellIndex s).op

/-- Cells are natural in the first direction. -/
theorem hubCell_map {s s' : SimplexCategory} (t : s' ⟶ s) :
    hubCell u s ≫ ((relHom u).curry.map t.op).app (op (zeroIndex 1)) =
      (hubPairs u).map (pairHom (𝟙 ⦋0⦌) t).op ≫ hubCell u s' := by
  refine ((relHom u).map_comp _ _).symm.trans (Eq.trans (congrArg (relHom u).map
    (Quiver.Hom.unop_inj (funext fun i ↦ ?_))) ((relHom u).map_comp _ _))
  fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

/-- The ends of edges of the hub. -/
abbrev hubEnds :
    ((relHom u).curry.obj (op ⦋1⦌)).obj (op (zeroIndex 1)) ⟶
      ((relHom u).curry.obj (op ⦋0⦌)).obj (op (zeroIndex 1)) ⊗
        ((relHom u).curry.obj (op ⦋0⦌)).obj (op (zeroIndex 1)) :=
  lift (((relHom u).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op (zeroIndex 1)))
    (((relHom u).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op (zeroIndex 1)))

/-- The leg of units, with no steps. -/
abbrev hubLegAt :
    ((U.curry.obj (op ⦋1⦌)).curry.obj (op ⦋0⦌)).obj (op (zeroIndex 1)) ⟶
      ((relHom u).curry.obj (op ⦋0⦌)).obj (op (zeroIndex 1)) :=
  ((curryMap (relUnit u)).app (op ⦋0⦌)).app (op (zeroIndex 1))

/-- Edges of the hub with ends on the leg of units. -/
abbrev hubLegEdges : SSet.{0} :=
  hoPullback (hubEnds u) (hubLegAt u ⊗ₘ hubLegAt u)

/-- An end of an edge in the other direction, the first the outer one. -/
def hubSide (v : Fin 2) :
    (hubPairs u).obj (op (pairIndex ⦋1⦌ ⦋0⦌)) ⟶
      ((relHom u).curry.obj (op ⦋0⦌)).obj (op (zeroIndex 1)) :=
  (hubPairs u).map (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ v.rev) (𝟙 ⦋0⦌)).op ≫ hubCell u ⦋0⦌

/-- The collapse of the other direction. -/
def hubCollapse : hubPlace.obj (pairIndex ⦋1⦌ ⦋0⦌) ⟶ (consFunctor 1).obj (⦋0⦌, zeroIndex 1) :=
  fun i ↦ match i with
    | 0 => 𝟙 ⦋0⦌
    | 1 => SimplexCategory.const ⦋1⦌ ⦋0⦌ 0

/-- The degenerate edge in the other direction. -/
def hubDegenerate :
    ((relHom u).curry.obj (op ⦋0⦌)).obj (op (zeroIndex 1)) ⟶
      (hubPairs u).obj (op (pairIndex ⦋1⦌ ⦋0⦌)) :=
  (relHom u).map hubCollapse.op

/-- Degenerate edges have equal sides. -/
theorem hubDegenerate_hubSide (v : Fin 2) : hubDegenerate u ≫ hubSide u v = 𝟙 _ := by
  refine ((congrArg (hubDegenerate u ≫ ·) ((relHom u).map_comp _ _).symm).trans
    ((relHom u).map_comp _ _).symm).trans (Eq.trans (congrArg (relHom u).map
      (Quiver.Hom.unop_inj (funext fun i ↦ ?_))) ((relHom u).map_id _))
  fin_cases i <;> exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- The interval is above its vertices. -/
theorem isBelow_lastVertex {b : SimplexCategory} (g : b ⟶ ⦋1⦌) :
    IsBelow (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) g := fun _ _ ↦ Fin.le_last _

/-- **The edge of a value of length one.** -/
def valueEdge :
    (values (hubPairs u)).obj (op ⦋1⦌) ⟶ ((relHom u).curry.obj (op ⦋1⦌)).obj (op (zeroIndex 1)) :=
  valueRect (hubPairs u) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌) (isBelow_lastVertex _) ≫
    hubCell u ⦋1⦌

/-- The rectangle of the edge in the other direction at a vertex, over that vertex and the last. -/
def headRect (v : Fin 2) : ⦋1⦌ ⟶ ⦋1⦌ :=
  consVertex (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
    (isBelow_lastVertex _)

/-- It is above its vertex. -/
theorem isBelow_headRect (v : Fin 2) :
    IsBelow (headRect v) (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) :=
  isBelow_consVertex _ _ _

/-- **The edge in the other direction at a vertex.** -/
def valueHead (v : Fin 2) :
    (values (hubPairs u)).obj (op ⦋1⦌) ⟶ (hubPairs u).obj (op (pairIndex ⦋1⦌ ⦋0⦌)) :=
  valueRect (hubPairs u) (headRect v) (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (isBelow_headRect v)

/-- **The vertex of a value of length zero.** -/
def valueVertex :
    (values (hubPairs u)).obj (op ⦋0⦌) ⟶ ((relHom u).curry.obj (op ⦋0⦌)).obj (op (zeroIndex 1)) :=
  valueRect (hubPairs u) (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _) ≫ hubCell u ⦋0⦌

/-- The ends of the edge are the outer ends of the edges at the vertices. -/
theorem valueEdge_ends :
    valueEdge u ≫ hubEnds u =
      lift (valueHead u 0 ≫ hubSide u 0) (valueHead u 1 ≫ hubSide u 0) := by
  have e : ∀ v : Fin 2, valueEdge u ≫
      ((relHom u).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op (zeroIndex 1)) =
      valueHead u v ≫ hubSide u 0 := fun v ↦ by
    refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hubCell_map u _)).trans
      (Category.assoc _ _ _).symm)).trans ((congrArg (· ≫ hubCell u ⦋0⦌) ?_).trans
        (Category.assoc _ _ _))
    refine (valueRect_map _ _ _ _ _ _).trans (Eq.trans (valueRect_congr _ ?_ ?_ _ _)
      (valueRect_map _ _ _ _ _ _).symm)
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  rw [CartesianMonoidalCategory.comp_lift, e 0, e 1]

/-- The inner end of the edge at a vertex is that vertex. -/
theorem valueHead_vertex (v : Fin 2) :
    valueHead u v ≫ hubSide u 1 =
      (values (hubPairs u)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op ≫ valueVertex u := by
  rw [valueHead, hubSide, valueVertex, ← Category.assoc, valueRect_map, ← Category.assoc,
    map_valueRect]
  refine congrArg (· ≫ _) (valueRect_congr _ ?_ ?_ _ _)
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))
  · rfl

/-- The inner ends of the edges at the vertices are the vertices. -/
theorem valueHead_zero :
    valueHead u 0 ≫ hubSide u 1 =
      valueEnds (values (hubPairs u)) ≫ fst _ _ ≫ valueVertex u := by
  rw [valueHead_vertex, CartesianMonoidalCategory.lift_fst_assoc]

/-- The inner end at the last vertex is that vertex. -/
theorem valueHead_one :
    valueHead u 1 ≫ hubSide u 1 =
      valueEnds (values (hubPairs u)) ≫ snd _ _ ≫ valueVertex u := by
  rw [valueHead_vertex, CartesianMonoidalCategory.lift_snd_assoc]

/-- The units of lines on the leg of units. -/
def unitLeg (U : NUpleSimplicialSpace.{0} 3) :
    (unitLineDiagram (truncated U)).obj (op ⦋0⦌) ⟶
      ((U.curry.obj (op ⦋1⦌)).curry.obj (op ⦋0⦌)).obj (op (zeroIndex 1)) :=
  rowCell U ⦋1⦌ (pairIndex ⦋0⦌ ⦋0⦌) (𝟙 ⦋0⦌) ≫
    (U.curry.obj (op ⦋1⦌)).map (hubCellIndex ⦋0⦌).op

/-- Rows of units are units. -/
theorem unitLines_hubRow (K : Fin 2 → SimplexCategory) {n : SimplexCategory} (g : K 1 ⟶ n) :
    (unitLines (truncatedMap u)).app (op n) ≫ hubRow u K g =
      rowCell U ⦋1⦌ K g ≫ (relUnit u).app (op (hubPlace.obj K)) := by
  refine (hoPullback.lift_map (NatTrans.congr_app (ends_comp_tensorHom (truncatedMap u)).symm
    (op (lineLevel n))) _ _ _ (rowCell_ends X K g) (rowCell_units u K g)).trans
    (Eq.trans (hoPullback.lift_congr _ (rowCell_natural u ⦋1⦌ K g) (rowCell_ends U K g))
      (hoPullback.comp_lift (NatTrans.congr_app (ends_comp_tensorHom u).symm
        (op (hubPlace.obj K))) _).symm)

/-- **A unit line at a vertex is its unit on the leg.** -/
theorem unitLines_hubCell :
    (unitLines (truncatedMap u)).app (op ⦋0⦌) ≫
        hubRow u (pairIndex ⦋0⦌ ⦋0⦌) (𝟙 ⦋0⦌) ≫ hubCell u ⦋0⦌ =
      unitLeg U ≫ hubLegAt u :=
  ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ hubCell u ⦋0⦌)
    (unitLines_hubRow u (pairIndex ⦋0⦌ ⦋0⦌) (𝟙 ⦋0⦌))).trans (Category.assoc _ _ _))).trans
      ((congrArg (rowCell U ⦋1⦌ (pairIndex ⦋0⦌ ⦋0⦌) (𝟙 ⦋0⦌) ≫ ·)
        ((relUnit u).naturality (hubCellIndex ⦋0⦌).op).symm).trans (Category.assoc _ _ _).symm)

/-- The value of a unit line at a vertex is its unit on the leg. -/
theorem unitLines_valueVertex :
    (unitLines (truncatedMap u) ≫ hubRows u).app (op ⦋0⦌) ≫ valueVertex u =
      unitLeg U ≫ hubLegAt u := by
  rw [valueVertex, NatTrans.comp_app, ← Category.assoc, comp_valueRect, rectangleValues_hubRows,
    Category.assoc]
  exact unitLines_hubCell u

/-- A line at the edge and the vertices. -/
def hubLine (s : SimplexCategory) :
    (lineDiagram (truncatedMap u)).obj (op s) ⟶
      ((relHom u).curry.obj (op s)).obj (op (zeroIndex 1)) :=
  hubRow u (pairIndex ⦋0⦌ s) (𝟙 s) ≫ hubCell u s

/-- The edge of a line as a value is that line. -/
theorem hubRows_valueEdge : (hubRows u).app (op ⦋1⦌) ≫ valueEdge u = hubLine u ⦋1⦌ := by
  rw [valueEdge, ← Category.assoc, comp_valueRect]
  refine congrArg (· ≫ hubCell u ⦋1⦌) ?_
  have h := rectangleValues_hubRows u (𝟙 ((lineDiagram (truncatedMap u)).obj (op ⦋1⦌)))
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌) (isBelow_lastVertex _)
  rwa [Category.id_comp, Category.id_comp] at h

/-- Lines commute with their ends. -/
theorem hubLine_ends :
    valueEnds (lineDiagram (truncatedMap u)) ≫ (hubLine u ⦋0⦌ ⊗ₘ hubLine u ⦋0⦌) =
      hubLine u ⦋1⦌ ≫ hubEnds u := by
  have e : ∀ v : Fin 2, hubLine u ⦋1⦌ ≫
      ((relHom u).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op (zeroIndex 1)) =
      (lineDiagram (truncatedMap u)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op ≫ hubLine u ⦋0⦌ :=
    fun v ↦ by
      refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hubCell_map u _)).trans
        (Category.assoc _ _ _).symm)).trans ((congrArg (· ≫ hubCell u ⦋0⦌) ?_).trans
          (Category.assoc _ _ _))
      refine (hubRow_map _ _).trans (Eq.trans ?_ (lineMap_hubRow _ _ _).symm)
      exact congrArg (hubRow u (pairIndex ⦋0⦌ ⦋0⦌))
        ((Category.comp_id _).trans (Category.id_comp _).symm)
  rw [CartesianMonoidalCategory.comp_lift, e 0, e 1]
  exact CartesianMonoidalCategory.lift_map _ _ _ _

/-- **Lines with ends at units as edges with ends on the leg of units.** -/
def lineLeg :
    hoPullback (valueEnds (lineDiagram (truncatedMap u)))
        ((unitLines (truncatedMap u)).app (op ⦋0⦌) ⊗ₘ (unitLines (truncatedMap u)).app (op ⦋0⦌)) ⟶
      hubLegEdges u :=
  hoPullback.map (hubLine u ⦋1⦌) (unitLeg U ⊗ₘ unitLeg U) (hubLine u ⦋0⦌ ⊗ₘ hubLine u ⦋0⦌)
    (hubLine_ends u) (tensorHom_comp_congr (unitLines_hubCell u))

/-- The edges of a line in the other direction are degenerate. -/
theorem hubRows_valueHead_degenerate (v w : Fin 2) :
    (hubRows u).app (op ⦋1⦌) ≫ valueHead u v ≫ hubSide u w ≫ hubDegenerate u =
      (hubRows u).app (op ⦋1⦌) ≫ valueHead u v := by
  have h := rectangleValues_hubRows u (𝟙 ((lineDiagram (truncatedMap u)).obj (op ⦋1⦌)))
    (headRect v) (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (isBelow_headRect v)
  rw [Category.id_comp, Category.id_comp, ← comp_valueRect] at h
  simp only [valueHead, reassoc_of% h]
  rw [h]
  let φ : pairIndex ⦋1⦌ ⦋0⦌ ⟶ pairIndex ⦋1⦌ ⦋0⦌ :=
    pairHom (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ w.rev) (𝟙 ⦋0⦌)
  have e : hubSide u w ≫ hubDegenerate u = (hubPairs u).map φ.op := by
    refine ((congrArg (· ≫ hubDegenerate u) ((relHom u).map_comp _ _).symm).trans
      ((relHom u).map_comp _ _).symm).trans (congrArg (relHom u).map
        (Quiver.Hom.unop_inj (funext fun i ↦ ?_)))
    fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
  rw [e]
  exact (hubRow_map φ _).trans (congrArg (hubRow u (pairIndex ⦋1⦌ ⦋0⦌)) (Category.id_comp _))

/-- A head which is constant on degenerate edges is constant on the edges of lines. -/
theorem hubRows_curry_head
    {h : (Δ[1] : SSet.{0}) ⊗ (hubPairs u).obj (op (pairIndex ⦋1⦌ ⦋0⦌)) ⟶
      ((relHom u).curry.obj (op ⦋0⦌)).obj (op (zeroIndex 1))}
    (hs : (Δ[1] : SSet.{0}) ◁ hubDegenerate u ≫ h = snd _ _) (v : Fin 2) :
    (hubRows u).app (op ⦋1⦌) ≫ valueHead u v ≫ curry h =
      ((hubRows u).app (op ⦋1⦌) ≫ valueHead u v ≫ hubSide u 0) ≫ pathSpace.const _ := by
  conv_lhs => rw [← Category.assoc, ← hubRows_valueHead_degenerate u v 0]
  simp only [Category.assoc]
  refine congrArg (fun t ↦ (hubRows u).app (op ⦋1⦌) ≫ valueHead u v ≫ hubSide u 0 ≫ t) ?_
  rw [pathSpace.const, ← curry_natural_left, hs]

/-- A commuting square composed with a map of cospans. -/
theorem strict_square {W A B C A' B' C' : SSet.{0}} {f : A ⟶ C} {g : B ⟶ C} {f' : A' ⟶ C'}
    {g' : B' ⟶ C'} {x : W ⟶ A} {b : W ⟶ B} (hx : x ≫ f = b ≫ g) {α : A ⟶ A'} {β : B ⟶ B'}
    {γ : C ⟶ C'} (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') :
    (x ≫ α) ≫ f' = (b ≫ β) ≫ g' := by
  rw [Category.assoc, ← hf, reassoc_of% hx, Category.assoc, hg]

/-- **A strict line on the leg**: its edge, its units and constant paths. -/
theorem lift_lineLeg {W : SSet.{0}} (x : W ⟶ (lineDiagram (truncatedMap u)).obj (op ⦋1⦌))
    (b : W ⟶ (unitLineDiagram (truncated U)).obj (op ⦋0⦌) ⊗
      (unitLineDiagram (truncated U)).obj (op ⦋0⦌))
    (hx : x ≫ valueEnds (lineDiagram (truncatedMap u)) =
      b ≫ ((unitLines (truncatedMap u)).app (op ⦋0⦌) ⊗ₘ
        (unitLines (truncatedMap u)).app (op ⦋0⦌))) :
    hoPullback.lift hx ≫ lineLeg u =
      hoPullback.lift (a := x ≫ hubLine u ⦋1⦌) (b := b ≫ (unitLeg U ⊗ₘ unitLeg U))
        (f := hubEnds u) (g := hubLegAt u ⊗ₘ hubLegAt u)
        (strict_square hx (hubLine_ends u) (tensorHom_comp_congr (unitLines_hubCell u))) :=
  hoPullback.lift_map hx _ _ _ (hubLine_ends u) (tensorHom_comp_congr (unitLines_hubCell u))

end FusionFieldTheory.CosliceTwo
