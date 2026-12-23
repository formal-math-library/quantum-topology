/-
Slides of lines against the natural join of their values.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.CircleFillers
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SlidingLines
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ValuesJoins

/-!
# Loops of slices

Let natural surfaces of lines be joined, natural in the length and constantly on a section, by
values at rectangles to those of the lines forgotten and restored.  A path of lines which is still
at its second vertex, constant when forgotten, whose vertices come from the section and agree at
its two ends, so gives one circle at the first vertex: the cell at the start of the path moved
along the values over the interval of that line is the circle followed by the cell at its end
moved along those of that line.  The values of a line see the line alone, so the circle is that of
every member with these faces.  Its cell is that of the loop of the lines at the first vertex,
read through any filler of the join at those lines.

## Main results

* `FusionFieldTheory.CosliceTwo.SquareValues.pathMaps_start`, `pathMaps_end`: the ends of the
  values over the interval.
* `FusionFieldTheory.CosliceTwo.SquareValues.exists_sliceLoop`: **the loop of a slice.**
* `FusionFieldTheory.CosliceTwo.SquareValues.exists_sliceFiller`: fillers over lines forgotten to
  one.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.Bridge
open CartesianMonoidalCategory (lift fst snd)
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (pairIndex pairHom IsBelow)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SquareValues

variable {Z : Canon.GammaSpace.{0} 3} {m : ℕ} {z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (V : SquareValues (endsDomain Z m (totalPoint Z m z)) Y)
  {L L' : SimplexCategoryᵒᵖ ⥤ SSet.{0}} {φ : L ⟶ L} {ι : L' ⟶ L} {g : L ⟶ surfaces Z m z}
  {q : L ⟶ Canon.pathDiagram (values Y)}
  (hq₀ : q ≫ Canon.pathDiagram.eval _ 0 = g ≫ surfaceValues (atChain 0 _ ≫ V.value))
  (hq₁ : q ≫ Canon.pathDiagram.eval _ 1 = (φ ≫ g) ≫ surfaceValues (atChain 0 _ ≫ V.value))
  (hqι : ι ≫ q = (ι ≫ g ≫ surfaceValues (atChain 0 _ ≫ V.value)) ≫ constPaths _)
  {x : Δ[1] ⟶ L.obj (op ⦋1⦌)} {v : (L.obj (op ⦋1⦌)) _⦋0⦌}
  (hv : x ≫ φ.app (op ⦋1⦌) = SSet.const v)

/-- The values of the chain at the first vertex, at a point. -/
theorem atChain_value_app_apply {a b : SimplexCategory}
    (t : ((endsDomain Z m (totalPoint Z m z)).obj (op (pairIndex a b))) _⦋0⦌) :
    ((atChain 0 _ ≫ V.value).app (op (pairIndex a b))).app (op ⦋0⦌) t =
      V.valueAt (q := op (pairIndex a b)) (SimplexCategory.const b ⦋1⦌ 0) t :=
  (congrArg (fun u ↦ u.app (op ⦋0⦌) t) (V.atChain_value_app _)).trans (V.valueMap_app _ t)

/-- The join of the values at the lines of length zero. -/
def vertexJoin (q : L ⟶ Canon.pathDiagram (values Y)) :
    L.obj (op ⦋0⦌) ⊗ Δ[1] ⟶ ((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌) :=
  (homotopyOf q).app (op ⦋0⦌) ≫ (values Y).map (joinDesc (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _)).op ≫
    (valuesEval Y).app (op (pairIndex ⦋0⦌ ⦋0⦌))

include hq₀ in
/-- The values over the interval start at the values of the surface. -/
theorem pathMaps_start (j : Fin 2) {a b : SimplexCategory} (f : a ⟶ ⦋1⦌) (f' : b ⟶ ⦋1⦌)
    (h : IsBelow f f') :
    intervalVertex 0 ≫ (pathMaps q (pathEnd x j)).map f f' h =
      SSet.const (V.rectValue ((surfacePath (x ≫ g.app (op ⦋1⦌))).at_ j)
        (SimplexCategory.const b ⦋1⦌ 0) f f' h) := by
  refine (comp_pathMaps_surfaceValues hq₀ _ f f' h).trans (congrArg SSet.const ?_)
  refine (V.atChain_value_app_apply _).trans ?_
  rw [at_surfacePath]
  rfl

include hq₁ hv in
/-- The values over the interval end at the values of the surface of the forgotten path. -/
theorem pathMaps_end (j : Fin 2) {a b : SimplexCategory} (f : a ⟶ ⦋1⦌) (f' : b ⟶ ⦋1⦌)
    (h : IsBelow f f') :
    intervalVertex 1 ≫ (pathMaps q (pathEnd x j)).map f f' h =
      SSet.const (V.rectValue (surfaceData ((g.app (op ⦋1⦌)).app (op ⦋0⦌) v))
        (SimplexCategory.const b ⦋1⦌ 0) f f' h) := by
  refine (comp_pathMaps_surfaceValues hq₁ _ f f' h).trans (congrArg SSet.const ?_)
  refine (V.atChain_value_app_apply _).trans (congrArg (fun t ↦ V.rectValue (surfaceData
    ((g.app (op ⦋1⦌)).app (op ⦋0⦌) t)) (SimplexCategory.const b ⦋1⦌ 0) f f' h) ?_)
  exact (congrArg (fun t ↦ pathEnd t j) hv).trans (pathEnd_eq_of_comp_eq (SSet.comp_const _ _))

include hqι in
/-- The values over the interval have the marks of the start of the path at its two vertices. -/
theorem hasVertices_slice
    (hι : ∀ i : ⦋0⦌ ⟶ ⦋1⦌, ∃ η,
      (L.map i.op).app (op ⦋0⦌) (pathEnd x 0) = (ι.app (op ⦋0⦌)).app (op ⦋0⦌) η)
    (hends : ∀ i : ⦋0⦌ ⟶ ⦋1⦌,
      (L.map i.op).app (op ⦋0⦌) (pathEnd x 1) = (L.map i.op).app (op ⦋0⦌) (pathEnd x 0))
    (j : Fin 2) :
    (pathMaps q (pathEnd x j)).HasVertices fun i ↦ V.vertexMark
      (surfaceData ((g.app (op ⦋1⦌)).app (op ⦋0⦌) (pathEnd x 0))) firstVertex i := by
  have h' : ∀ i : ⦋0⦌ ⟶ ⦋1⦌,
      (L.map i.op).app (op ⦋0⦌) (pathEnd x j) = (L.map i.op).app (op ⦋0⦌) (pathEnd x 0) :=
      fun i ↦ by
    fin_cases j
    exacts [rfl, hends i]
  refine fun i ↦ (hasVertices_pathMaps hqι _ (fun i ↦ (h' i).symm ▸ hι i) i).trans
    (congrArg SSet.const ((V.atChain_value_app_apply _).trans ?_))
  refine congrArg (V.valueAt (q := op (pairIndex ⦋0⦌ ⦋0⦌)) _) ?_
  have e : ∀ (t : (L.obj (op ⦋1⦌)) _⦋0⦌),
      (surfaceData ((g.app (op ⦋1⦌)).app (op ⦋0⦌) t)).point i i (isBelow_self i) =
        (surfaceData ((g.app (op ⦋0⦌)).app (op ⦋0⦌) ((L.map i.op).app (op ⦋0⦌) t))).point
          (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _) := fun t ↦ by
    refine Eq.trans ?_ (congrArg (fun u ↦ (surfaceData u).point (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (g.naturality i.op) (op ⦋0⦌)) t)).symm
    exact ((surfaceData _).point_congr (Category.id_comp i).symm (Category.id_comp i).symm _
      ((isBelow_self _).postcomp i)).trans (surfaceData_map_point i _ _ _ _).symm
  rw [e, h', ← e]

include hq₀ hq₁ hqι hv in
/-- **The loop of a slice**: the cell at the start of a slide of lines moved along the values over
the interval of its line is the cell of one circle followed by the cell at the end moved along
those of that line. -/
theorem exists_sliceLoop [SSet.KanComplex (((stepSpace Y) _⦋0⦌).obj (op ⦋1⦌))]
    {y : (L.obj (op ⦋0⦌)) _⦋0⦌} (hy : x ≫ L.map secondVertex.op = SSet.const y)
    (hι : ∀ i : ⦋0⦌ ⟶ ⦋1⦌, ∃ η,
      (L.map i.op).app (op ⦋0⦌) (pathEnd x 0) = (ι.app (op ⦋0⦌)).app (op ⦋0⦌) η)
    (hends : ∀ i : ⦋0⦌ ⟶ ⦋1⦌,
      (L.map i.op).app (op ⦋0⦌) (pathEnd x 1) = (L.map i.op).app (op ⦋0⦌) (pathEnd x 0)) :
    let P := surfacePath (x ≫ g.app (op ⦋1⦌))
    let D' := surfaceData ((g.app (op ⦋1⦌)).app (op ⦋0⦌) v)
    ∃ (hfix : P.path secondVertex secondVertex (isBelow_self _) =
        SSet.const ((P.at_ 0).point secondVertex secondVertex (isBelow_self _)))
      (S : V.SlidePins P),
      (∀ {W : SSet.{0}} (u : W ⟶ L.obj (op ⦋0⦌)) {w₀ : W _⦋0⦌} {δ : Δ[1] ⟶ W},
        δ ≫ u = x ≫ L.map firstVertex.op → (∀ j, pathEnd δ j = w₀) →
        ∀ {G : (Δ[1] ⊗ W) ⊗ Δ[1] ⟶ ((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌)}
          [SSet.KanComplex (((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌))]
          (C : V.IsCircleFiller (u ≫ g.app (op ⦋0⦌)) w₀ (u ▷ Δ[1] ≫ vertexJoin q) G),
          S.IsReadBy hfix (δ ≫ C.reading)) ∧
      ∀ {hW : IsMarked (pinnedMark (stepSpace Y))} {a b o : MarkedBicat hW}
      {fi : a ⟶ o} {fj : b ⟶ o} (ha : V.circleObj (P.at_ 0) 0 = a)
      (hb : V.circleObj (P.at_ 0) 1 = b) (ha' : V.circleObj (P.at_ 1) 0 = a)
      (hb' : V.circleObj (P.at_ 1) 1 = b) (hc : V.circleObj D' 0 = a) (hc' : V.circleObj D' 1 = b)
      (ho : V.lastObj (P.at_ 0) = o) (ho' : V.lastObj (P.at_ 1) = o)
      (hi : fi.edge = (V.circleArr (hW := hW) (P.at_ 0) 0 0 le_rfl).edge)
      (hj : fj.edge = (V.circleArr (hW := hW) (P.at_ 0) 1 1 le_rfl).edge)
      (hi' : fi.edge = (V.circleArr (hW := hW) (P.at_ 1) 0 0 le_rfl).edge)
      (hj' : fj.edge = (V.circleArr (hW := hW) (P.at_ 1) 1 1 le_rfl).edge),
      V.surfaceHomAt (P.at_ 0) 0 1 (by decide) ha hb ho hi hj ≫
          Bicategory.whiskerRight (V.fixedHomAt (V.hasVertices_slice hqι hι hends 0)
            (V.pathMaps_start hq₀ 0) (V.pathMaps_end hq₁ hv 0) 0 1 (by decide) ha hb hc hc') fj =
        S.circleLoop hfix hi hi' ≫
          (V.surfaceHomAt (P.at_ 1) 0 1 (by decide) ha' hb' ho' hi' hj' ≫
            Bicategory.whiskerRight (V.fixedHomAt (V.hasVertices_slice hqι hι hends 1)
              (V.pathMaps_start hq₀ 1) (V.pathMaps_end hq₁ hv 1) 0 1 (by decide)
              ha' hb' hc hc') fj) := by
  intro P D'
  let Q : RectangleMaps Y (Δ[1] ⊗ L.obj (op ⦋1⦌)) ⦋1⦌ :=
    rectangleValues ((β_ _ _).hom ≫ (homotopyOf q).app (op ⦋1⦌))
  have hincl : ∀ (k : Fin 2) {a b : SimplexCategory} (f : a ⟶ ⦋1⦌) (f' : b ⟶ ⦋1⦌)
      (h : IsBelow f f'), pathSpace.incl (L.obj (op ⦋1⦌)) k ≫ Q.map f f' h =
        (rectangleValues ((q ≫ Canon.pathDiagram.eval _ k).app (op ⦋1⦌))).map f f' h := by
    intro k a b f f' h
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans
      (homotopyOf_vertex q k (op ⦋1⦌)))
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [pathSpace.incl]
  have h₀ : ∀ {a b : SimplexCategory} (f : a ⟶ ⦋1⦌) (f' : b ⟶ ⦋1⦌) (h : IsBelow f f'),
      pathSpace.incl _ 0 ≫ Q.map f f' h = g.app (op ⦋1⦌) ≫ surfaceRestrict Z m z f f' h ≫
        V.valueMap (q := op (pairIndex a b)) (SimplexCategory.const b ⦋1⦌ 0) := by
    intro a b f f' h
    rw [hincl 0, hq₀, NatTrans.comp_app]
    exact (rectangleValues_surfaceValues _ _ f f' h).trans
      ((congrArg (_ ≫ ·) (V.atChain_value_app _)).trans (Category.assoc _ _ _))
  have h₁ : ∀ {a b : SimplexCategory} (f : a ⟶ ⦋1⦌) (f' : b ⟶ ⦋1⦌) (h : IsBelow f f'),
      x ≫ pathSpace.incl _ 1 ≫ Q.map f f' h =
        SSet.const (V.rectValue D' (SimplexCategory.const b ⦋1⦌ 0) f f' h) := by
    intro a b f f' h
    rw [hincl 1, hq₁, NatTrans.comp_app]
    refine ((congrArg (x ≫ ·) (rectangleValues_surfaceValues _ _ f f' h)).trans
      (Eq.trans ?_ (rectangleValues_const_surfaceValues _ _ f f' h))).trans
        (congrArg SSet.const (V.atChain_value_app_apply _))
    refine Eq.trans ?_ (rectangleValues_surfaceValues _ _ f f' h).symm
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    rw [NatTrans.comp_app, ← Category.assoc, hv, SSet.const_comp]
  have hQR : ∀ (j : Fin 2) {a b : SimplexCategory} (f : a ⟶ ⦋1⦌) (f' : b ⟶ ⦋1⦌)
      (h : IsBelow f f'), lift (𝟙 _) (SSet.const (pathEnd x j)) ≫ Q.map f f' h =
        (pathMaps q (pathEnd x j)).map f f' h := by
    intro j a b f f' h
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  obtain ⟨hfix, S, ⟨K, hK, hK₀, hK₁, hKj, hKe⟩, hS⟩ := V.exists_slideLoop g h₀ h₁ hQR
    (V.hasVertices_slice hqι hι hends) hy ⟨(β_ _ _).hom ≫ (homotopyOf q).app (op ⦋0⦌) ≫
      (values Y).map (joinDesc (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _)).op ≫
      (valuesEval Y).app (op (pairIndex ⦋0⦌ ⦋0⦌)), by
    refine (Q.map_congr (Category.id_comp _).symm (Category.id_comp _).symm _
      ((isBelow_self _).postcomp secondVertex)).trans
        ((rectangleValues_comap secondVertex _ (𝟙 _) (𝟙 _) (isBelow_self _)).trans ?_)
    refine Eq.trans (congrArg (fun u ↦ (rectangleValues u).map (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _))
      (?_ : _ = (Δ[1] : SSet.{0}) ◁ L.map secondVertex.op ≫ (β_ _ _).hom ≫
        (homotopyOf q).app (op ⦋0⦌))) ?_
    · rw [Category.assoc, ← (homotopyOf q).naturality secondVertex.op]
      simp [BraidedCategory.braiding_naturality_right_assoc]
    · simp only [rectangleValues, Category.assoc]⟩
  refine ⟨hfix, S, ?_, hS⟩
  intro W u w₀ δ hu hδ G _ C
  have hP : ∀ {b : SimplexCategory} (f' : b ⟶ ⦋0⦌) (h : IsBelow (𝟙 ⦋0⦌) f'),
      P.path firstVertex (f' ≫ firstVertex)
          ((Category.id_comp firstVertex) ▸ h.postcomp firstVertex) =
        δ ≫ (u ≫ g.app (op ⦋0⦌)) ≫ surfaceRestrict Z m z (𝟙 ⦋0⦌) f' h := by
    intro b f' h
    refine (P.path_congr (Category.id_comp firstVertex).symm rfl _
      (h.postcomp firstVertex)).trans ?_
    change (x ≫ g.app (op ⦋1⦌)) ≫ surfaceRestrict Z m z (𝟙 ⦋0⦌ ≫ firstVertex) _ _ = _
    rw [← map_surfaceRestrict Z m z firstVertex (𝟙 ⦋0⦌) f' h]
    simp only [Category.assoc]
    rw [← NatTrans.naturality_assoc g firstVertex.op, reassoc_of% hu]
  have hμ := IsCircleFiller.vertexMark_slide (V := V) (γ := u ≫ g.app (op ⦋0⦌)) hδ hP 0 firstVertex
  have hD : V.vertexMark D' firstVertex firstVertex =
      V.vertexMark (P.at_ 0) firstVertex firstVertex :=
    eq_of_const_eq ((V.pathMaps_end hq₁ hv 0 firstVertex firstVertex (isBelow_self _)).symm.trans
      ((congrArg (intervalVertex 1 ≫ ·) (V.hasVertices_slice hqι hι hends 0 firstVertex)).trans
        (SSet.comp_const _ _)))
  have hloop : V.baseLoop (u ≫ g.app (op ⦋0⦌)) w₀ =
      V.headPath (P.at_ 0) firstVertex firstVertex firstVertex (isBelow_self _) := by
    rw [baseLoop, headPath_vertex, headPath_vertex, hμ]
  intro hW a o fi hi hi'
  refine C.isReadBy S hfix hδ hP K hK (hK₀.trans ?_) (hK₁.trans ?_)
    (fun j ↦ (hKj j).trans ?_) (hKe.trans ?_) hi hi'
  · change slideSquare x ≫ Q.map _ _ _ = _
    rw [Q.map_congr (Category.id_comp _).symm (Category.id_comp _).symm _
      ((isBelow_self _).postcomp firstVertex), rectangleValues_comap firstVertex _ (𝟙 _) (𝟙 _)
      (isBelow_self _)]
    simp only [rectangleValues, vertexJoin, ← Category.assoc]
    refine congrArg (· ≫ _) ?_
    simp only [Category.assoc]
    rw [← (homotopyOf q).naturality firstVertex.op]
    simp only [← Category.assoc]
    refine congrArg (· ≫ _) ?_
    rw [← comp_whiskerRight, hu, comp_whiskerRight]
    refine Eq.trans ?_ (congrArg (· ≫ _) (?_ : slideSquare x ≫ (β_ _ _).hom = x ▷ Δ[1]))
    · simp [Category.assoc]
    · ext n t <;> rfl
  · exact congrArg (fun t ↦ SSet.const (degeneratePoint (op ⦋0⦌) t)) hμ
  · rw [hloop]
    exact V.vertexPaths_vertex (V.hasVertices_slice hqι hι hends j) _ _ rfl
  · rw [hloop, headPath_vertex, headPath_vertex, hD]

omit hv in
include hq₀ hq₁ hqι in
/-- **Fillers exist over lines forgotten to one**, based at a line of the section. -/
theorem exists_sliceFiller [SSet.KanComplex (((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌))] {W : SSet.{0}}
    (u : W ⟶ L.obj (op ⦋0⦌)) {w₀ : W _⦋0⦌} {η : (L'.obj (op ⦋0⦌)) _⦋0⦌}
    (hη : u.app (op ⦋0⦌) w₀ = (ι.app (op ⦋0⦌)).app (op ⦋0⦌) η)
    (hu : u ≫ φ.app (op ⦋0⦌) = SSet.const ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) (u.app (op ⦋0⦌) w₀))) :
    ∃ G, V.IsCircleFiller (u ≫ g.app (op ⦋0⦌)) w₀ (u ▷ Δ[1] ≫ vertexJoin q) G := by
  have hend : ∀ k : Fin 2,
      lift (𝟙 W) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm k)) ≫ u ▷ Δ[1] ≫ vertexJoin q =
        (rectangleValues (u ≫ (q ≫ Canon.pathDiagram.eval _ k).app (op ⦋0⦌))).map
          (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _) := fun k ↦ by
    rw [← homotopyOf_vertex]
    simp only [vertexJoin, rectangleValues, ← Category.assoc]
    refine congrArg (· ≫ _) (congrArg (· ≫ _) ?_)
    simp [SSet.comp_const]
  have hw : lift (SSet.const w₀) (𝟙 Δ[1]) ≫ u ▷ Δ[1] ≫ vertexJoin q =
      SSet.const (V.baseMark (u ≫ g.app (op ⦋0⦌)) w₀) := by
    have e : lift (SSet.const w₀) (𝟙 (Δ[1] : SSet.{0})) ≫ u ▷ Δ[1] ≫ vertexJoin q =
        (pathMaps q ((ι.app (op ⦋0⦌)).app (op ⦋0⦌) η)).map (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _) := by
      rw [← hη]
      simp only [pathMaps, vertexJoin, rectangleValues, ← Category.assoc]
      refine congrArg (· ≫ _) (congrArg (· ≫ _) ?_)
      simp [SSet.const_comp]
    rw [e, pathMaps_const hqι, NatTrans.comp_app, NatTrans.comp_app, ← Category.assoc,
      SSet.const_comp, ← Category.assoc, SSet.const_comp, rectangleValues_const_surfaceValues]
    refine congrArg SSet.const ((V.atChain_value_app_apply _).trans ?_)
    rw [← hη]
    exact (V.baseMark_eq _ _).symm
  refine V.exists_circleFiller _ _ ?_ ?_ hw
  · refine (hend 0).trans ?_
    rw [hq₀, NatTrans.comp_app, ← Category.assoc]
    exact (rectangleValues_surfaceValues _ _ _ _ _).trans ((congrArg (_ ≫ ·)
      (V.atChain_value_app _)).trans (Category.assoc _ _ _))
  · obtain ⟨c, hc⟩ : ∃ c, SSet.ι₁ ≫ u ▷ Δ[1] ≫ vertexJoin q = SSet.const c := by
      have h := hend 1
      rw [hq₁, NatTrans.comp_app, NatTrans.comp_app, Category.assoc, ← Category.assoc u, hu,
        SSet.const_comp] at h
      simp only [rectangleValues, SSet.const_comp] at h
      exact ⟨_, h⟩
    rw [hc]
    refine congrArg SSet.const (eq_of_const_eq ((SSet.comp_const (SSet.const w₀) c).symm.trans
      (((congrArg (SSet.const w₀ ≫ ·) hc).symm.trans ?_).trans
        ((congrArg (intervalVertex 1 ≫ ·) hw).trans (SSet.comp_const _ _)))))
    simp only [← Category.assoc]
    refine congrArg (· ≫ _) (congrArg (· ≫ _) ?_)
    ext n t <;> rfl

end FusionFieldTheory.CosliceTwo.SquareValues
