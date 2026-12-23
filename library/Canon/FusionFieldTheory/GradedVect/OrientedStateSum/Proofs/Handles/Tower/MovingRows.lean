/-
Cut surfaces moved along values whose middle vertices move.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SlidingSides
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.ColouredRows
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.MovingPins

/-!
# Surfaces moved along values with moving middle vertices

Values over an interval move the values of one family to those of another.  At a vertex where
they move, the head and the path of values join the vertex of the first family to the mark of the
second; with these pins the row of the first moves to that of the second.  So a surface over four
vertices, moved along values still at the outer two, is the pasting of three parts at the row of
the second family, with the middle circles those of the first at the moved pins.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.SquareValues.movedPins`: the pins at the moved marks.
* `FusionFieldTheory.CosliceTwo.SquareValues.movedCircle`: a circle at the moved pins.
* `FusionFieldTheory.CosliceTwo.SquareValues.exists_movingParts`: **cut surfaces moved.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CartesianMonoidalCategory (lift fst snd)
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (pairIndex IsBelow)

noncomputable section

namespace HigherCat.Bridge

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} {N a : SimplexCategoryᵒᵖ}

/-- The point of the interval at an end, as a first edge of the square. -/
theorem intervalVertex_comp_lift_const (i j : Fin 2) :
    intervalVertex j ≫ lift (𝟙 (Δ[1] : SSet.{0}))
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) =
      intervalVertex i ≫ pathSpace.incl Δ[1] j := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
    simp [intervalVertex, pathSpace.incl, SSet.comp_const]

/-- The pins at an end of a path of points. -/
def VertexPathFamily.atEnd {y : Δ[1] ⟶ (Y.obj N).obj a} (P : VertexPathFamily y) (i : Fin 2)
    {z : ((Y.obj N).obj a) _⦋0⦌} (hz : intervalVertex i ≫ y = SSet.const z) : VertexPaths z where
  mark := P.mark
  path v := lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ P.path v
  path_start v := by
    rw [reassoc_of% (intervalVertex_comp_lift_const i 0), P.path_start, ← Category.assoc, hz]
    exact SSet.const_comp _ _
  path_end v := by
    rw [reassoc_of% (intervalVertex_comp_lift_const i 1), P.path_end, SSet.comp_const]

/-- An end of a path of pinned points has the pins of that end. -/
theorem intervalVertex_comp_pinFamily {y : Δ[1] ⟶ (Y.obj N).obj a} (P : VertexPathFamily y)
    (i : Fin 2) {z : ((Y.obj N).obj a) _⦋0⦌} (hz : intervalVertex i ≫ y = SSet.const z) :
    intervalVertex i ≫ pinFamily P = SSet.const (HigherCat.Bridge.pinPoint (P.atEnd i hz)) :=
  const_comp_pinFamily P _ (P.atEnd i hz) hz rfl fun v =>
    (congrArg (· ≫ P.path v) (whiskerLeft_intervalVertex i)).trans (Category.assoc _ _ _)

end HigherCat.Bridge

namespace FusionFieldTheory.CosliceTwo

/-- The end of the parameter at the end of the head: the last one where the vertex moves. -/
abbrev movingEnd (moving : Bool) : (Δ[1] : SSet.{0}) ⟶ Δ[1] :=
  cond moving (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _)

/-- The parameters of the pins of a vertex: along the head, and there at most as late as it where
the vertex moves. -/
abbrev pinSkew (moving : Bool) : (Δ[1] ⊗ Δ[1] : SSet.{0}) ⟶ Δ[1] ⊗ Δ[1] :=
  cond moving (lift (fst _ _) intervalMax) (𝟙 _)

/-- The skewed parameters start at the parameters. -/
theorem incl_zero_pinSkew (moving : Bool) :
    pathSpace.incl Δ[1] 0 ≫ pinSkew moving = pathSpace.incl Δ[1] 0 := by
  cases moving
  · exact Category.comp_id _
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [pinSkew]
    · simp only [pinSkew, cond_true, pathSpace.incl, Category.assoc,
        CartesianMonoidalCategory.lift_snd]
      exact lift_const_zero_id_intervalMax

/-- The skewed parameters end at the ends of the parameters. -/
theorem incl_one_pinSkew (moving : Bool) :
    pathSpace.incl Δ[1] 1 ≫ pinSkew moving = movingEnd moving ≫ pathSpace.incl Δ[1] 1 := by
  cases moving
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [pinSkew, pathSpace.incl, SSet.comp_const]
    · simp only [pinSkew, movingEnd, cond_true, pathSpace.incl, Category.assoc,
        CartesianMonoidalCategory.lift_snd, Category.comp_id]
      exact lift_const_one_id_intervalMax

/-- At the end of the parameter the skew is still. -/
theorem lift_one_pinSkew (moving : Bool) :
    lift (𝟙 (Δ[1] : SSet.{0})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ pinSkew moving =
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) := by
  cases moving
  · exact Category.comp_id _
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [pinSkew]
    · simp only [pinSkew, cond_true, Category.assoc, CartesianMonoidalCategory.lift_snd]
      exact lift_id_const_one_intervalMax

variable {F Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}

namespace SquareValues

variable (V : SquareValues F Y) {N : ℕ} {R : RectangleMaps Y Δ[1] ⦋N⦌}
  {D D' : RectangleData F ⦋N⦌} {mv : Fin (N + 1) → Bool} {a b : SimplexCategory}
  (h₀ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋N⦌) (g : b' ⟶ ⦋N⦌) (h : IsBelow f g),
    intervalVertex 0 ≫ R.map f g h =
      SSet.const (V.rectValue D (SimplexCategory.const b' ⦋1⦌ 0) f g h))
  (h₁ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋N⦌) (g : b' ⟶ ⦋N⦌) (h : IsBelow f g),
    intervalVertex 1 ≫ R.map f g h =
      SSet.const (V.rectValue D' (SimplexCategory.const b' ⦋1⦌ 0) f g h))
  (hs : ∀ i : ⦋0⦌ ⟶ ⦋N⦌, mv (i.toOrderHom 0) = false →
    R.map i i (isBelow_self i) =
      SSet.const (V.vertexMark D' (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) i))

include h₁ hs in
/-- The values at the end of the head. -/
theorem movingEnd_comp_map (i : ⦋0⦌ ⟶ ⦋N⦌) :
    movingEnd (mv (i.toOrderHom 0)) ≫ R.map i i (isBelow_self i) =
      SSet.const (V.vertexMark D' (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) i) := by
  cases hm : mv (i.toOrderHom 0) with
  | false => exact (Category.id_comp _).trans (hs i hm)
  | true =>
    let u : (Δ[1] : SSet.{0}) ⟶ Δ[0] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
    have e : movingEnd true = u ≫ intervalVertex 1 :=
      (SSet.comp_const u (SSet.stdSimplex.obj₀Equiv.symm 1)).symm
    rw [e, Category.assoc, h₁ i i (isBelow_self i)]
    exact SSet.comp_const _ _

/-- The pins over a path of values, moved where the vertices move. -/
def movingVertices (f : a ⟶ ⦋N⦌) (g : b ⟶ ⦋N⦌) (h : IsBelow f g) :
    VertexPathFamily (Y := stepSpace Y) (N := op b) (a := op a) (R.map f g h) where
  mark v := V.vertexMark D' (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (SimplexCategory.const ⦋0⦌ b v ≫ g)
  path v := pinSkew (mv (g.toOrderHom v)) ≫
    CosliceTwo.vertexPaths V.head R f (SimplexCategory.const ⦋0⦌ b v ≫ g) (isBelow_vertex h v)
  path_start v := by
    rw [reassoc_of% (incl_zero_pinSkew (mv (g.toOrderHom v))),
      incl_zero_vertexPaths ⟨V.head_start, V.head_end⟩]
    exact (R.map_congr (Category.id_comp _).symm rfl _ _).trans
      (R.map_map f g h (𝟙 a) (SimplexCategory.const ⦋0⦌ b v)).symm
  path_end v := by
    rw [reassoc_of% (incl_one_pinSkew (mv (g.toOrderHom v))),
      incl_one_vertexPaths_eq ⟨V.head_start, V.head_end⟩]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (V.movingEnd_comp_map h₁ hs
      (SimplexCategory.const ⦋0⦌ b v ≫ g))).trans (SSet.const_comp _ _))

/-- **The pins at the moved marks** of the values of the first family. -/
def movedPins (f : a ⟶ ⦋N⦌) (g : b ⟶ ⦋N⦌) (h : IsBelow f g) :
    VertexPaths (Y := stepSpace Y) (N := op b) (a := op a)
      (V.rectValue D (SimplexCategory.const b ⦋1⦌ 0) f g h) :=
  (V.movingVertices h₁ hs f g h).atEnd 0 (h₀ f g h)

/-- An end of the paths of values is the path of the head of that end. -/
theorem lift_comp_vertexPaths {j : Fin 2} {C : RectangleData F ⦋N⦌}
    (hk : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋N⦌) (g : b' ⟶ ⦋N⦌) (h : IsBelow f g),
      intervalVertex j ≫ R.map f g h =
        SSet.const (V.rectValue C (SimplexCategory.const b' ⦋1⦌ 0) f g h))
    {k : ⦋0⦌ ⟶ ⦋1⦌} (hk₀ : k = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
    (f : a ⟶ ⦋N⦌) (i : ⦋0⦌ ⟶ ⦋N⦌) (h : IsBelow f i) :
    lift (𝟙 (Δ[1] : SSet.{0})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) ≫
        CosliceTwo.vertexPaths V.head R f i h = V.headPath C k f i h := by
  subst hk₀
  let u : (Δ[1] : SSet.{0}) ⟶ Δ[0] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  have e : SSet.const (SSet.stdSimplex.obj₀Equiv.symm j) = u ≫ intervalVertex j :=
    (SSet.comp_const u _).symm
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_))
  · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.lift_snd_assoc]
    rw [e, Category.assoc]
    exact (congrArg (u ≫ ·) (hk _ _ (isBelow_consVertex _ _ _))).trans (SSet.comp_const _ _)
  · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.lift_fst]
    exact (CartesianMonoidalCategory.lift_snd _ _).symm

/-- At a still vertex the moved pins are those of the first family. -/
theorem movedPins_path_of_still (f : a ⟶ ⦋N⦌) (g : b ⟶ ⦋N⦌) (h : IsBelow f g)
    {v : Fin (b.len + 1)} (hv : mv (g.toOrderHom v) = false) :
    (V.movedPins h₀ h₁ hs f g h).path v =
      (V.vertexPaths D (SimplexCategory.const b ⦋1⦌ 0) f g h).path v := by
  change lift (𝟙 _) (SSet.const _) ≫ pinSkew (mv (g.toOrderHom v)) ≫ _ = _
  rw [hv]
  refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans ?_
  exact V.lift_comp_vertexPaths h₀ (SimplexCategory.const_comp _ _ _) f _ _

include h₀ hs in
/-- At a still vertex the two families have one mark. -/
theorem vertexMark_of_still (i : ⦋0⦌ ⟶ ⦋N⦌) (hi : mv (i.toOrderHom 0) = false) :
    V.vertexMark D' (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) i =
      V.vertexMark D (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) i :=
  eq_of_const_eq (((SSet.comp_const (intervalVertex 0) _).symm.trans
    (congrArg (intervalVertex 0 ≫ ·) (hs i hi).symm)).trans (h₀ i i (isBelow_self i)))

/-- The moved pins commute with the operators of the first entry. -/
theorem movedPins_map {a' : SimplexCategory} (s : a' ⟶ a) (f : a ⟶ ⦋N⦌) (g : b ⟶ ⦋N⦌)
    (h : IsBelow f g) (v : Fin (b.len + 1)) {f' : a' ⟶ ⦋N⦌} (hf : s ≫ f = f')
    (h' : IsBelow f' g) :
    (V.movedPins h₀ h₁ hs f g h).path v ≫ ((stepSpace Y) _⦋0⦌).map s.op =
      (V.movedPins h₀ h₁ hs f' g h').path v := by
  subst hf
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (vertexPaths_map R s f _ (isBelow_vertex h v)))))

/-- The path at the start of the row of the first family at the moved pins, to that of the
second. -/
def movingCells {hW : IsMarked (pinnedMark (stepSpace Y))} :
    SimplexFamily.CellFamily hW
      (SimplexFamily.ofPoint (HigherCat.Bridge.pinPoint (V.movedPins h₀ h₁ hs
        (SimplexCategory.const ⦋0⦌ ⦋N⦌ (Fin.last N)) (𝟙 ⦋N⦌)
          (isBelow_vertexLe fun _ ↦ Fin.le_last _))))
      (SimplexFamily.ofPoint (V.lastRow D')) :=
  SimplexFamily.CellFamily.ofPath
    (pinFamily (V.movingVertices h₁ hs (SimplexCategory.const ⦋0⦌ ⦋N⦌ (Fin.last N)) (𝟙 ⦋N⦌)
      (isBelow_vertexLe fun _ ↦ Fin.le_last _)))
    (intervalVertex_comp_pinFamily _ 0 (h₀ _ _ _))
    ((intervalVertex_comp_pinFamily _ 1 (h₁ _ _ _)).trans (congrArg SSet.const
      (pinPoint_congr rfl
        (funext fun v ↦ congrArg
          (fun k ↦ V.vertexMark D' k (SimplexCategory.const ⦋0⦌ ⦋N⦌ v ≫ 𝟙 ⦋N⦌))
          (SimplexCategory.const_comp ⦋0⦌ (SimplexCategory.const ⦋N⦌ ⦋1⦌ 0) v).symm)
        (funext fun v ↦ by
          change lift (𝟙 _) (SSet.const _) ≫ pinSkew _ ≫ _ = _
          rw [reassoc_of% (lift_one_pinSkew _)]
          exact V.lift_comp_vertexPaths h₁ (SimplexCategory.const_comp _ _ _) _ _ _))))

/-- The cells to the row of the second family are invertible. -/
theorem isIso_movingCells {hW : IsMarked (pinnedMark (stepSpace Y))} {i j : Fin (N + 1)}
    (hij : i ≤ j) : IsIso ((V.movingCells (hW := hW) h₀ h₁ hs).at_ hij) :=
  SimplexFamily.CellFamily.isIso_at_ofPath _ _ _ hij

variable {hW : IsMarked (pinnedMark (stepSpace Y))}

/-- The edge between the pins of a vertex and the moved ones, read at a later vertex. -/
def movingEdge (i f : Fin (N + 1)) (hi : i ≤ f) {x x' : MarkedBicat hW}
    (hx : V.circleObj D i = x) (hx' : V.circleObj D' i = x') : x ⟶ x' :=
  pinArr ((V.vertexPaths D (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (SimplexCategory.const ⦋0⦌ ⦋N⦌ f)
      (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) (isBelow_vertexLe fun _ ↦ hi)).pair
    (V.movedPins h₀ h₁ hs (SimplexCategory.const ⦋0⦌ ⦋N⦌ f) (SimplexCategory.const ⦋0⦌ ⦋N⦌ i)
      (isBelow_vertexLe fun _ ↦ hi)))
    ((V.rectValue_congr D (SimplexCategory.const_comp _ _ _) (SimplexCategory.const_comp _ _ _)
      (SimplexCategory.const_comp _ _ _) _ _).trans (congrArg MarkedBicat.mark hx))
    ((V.rectValue_congr D' rfl (SimplexCategory.const_comp _ _ _)
      (SimplexCategory.const_comp _ _ _) _ _).trans (congrArg MarkedBicat.mark hx'))

section Segal

variable (hrows : ∀ a, IsSegalSpace ((stepSpace Y).obj a))
  (hcols : ∀ m, IsSegalSpace (stepSpace Y ⋙ (evaluation _ _).obj m))

include hrows hcols in
/-- The edges between the pins read at two vertices are isomorphic. -/
theorem nonempty_movingEdge_iso (i f f' : Fin (N + 1)) (hi : i ≤ f) (hf : f ≤ f')
    {x x' : MarkedBicat hW} (hx : V.circleObj D i = x) (hx' : V.circleObj D' i = x') :
    Nonempty (V.movingEdge h₀ h₁ hs i f hi hx hx' ≅
      V.movingEdge h₀ h₁ hs i f' (hi.trans hf) hx hx') := by
  let d := SimplexCategory.mkOfLe f f' hf
  let u := SimplexCategory.const ⦋0⦌ ⦋N⦌ i
  let c := SimplexCategory.const ⦋0⦌ ⦋1⦌ 0
  have hd : IsBelow d u := fun _ y ↦ by fin_cases y; exacts [hi, hi.trans hf]
  let Q := V.vertexPaths D c d u hd
  let Q' := V.movedPins h₀ h₁ hs d u hd
  have e : ∀ (j : Fin 2) (l : Fin (N + 1)) (hl : i ≤ l),
      SimplexCategory.const ⦋0⦌ ⦋1⦌ j ≫ d = SimplexCategory.const ⦋0⦌ ⦋N⦌ l →
      HigherCat.Bridge.pinPoint ((Q.endPins j).pair (Q'.endPins j)) =
        (V.movingEdge (hW := hW) h₀ h₁ hs i l hl hx hx').edge := fun j l hl hjl => by
    refine pinPoint_congr (congrArg (fun t => (((stepSpace Y).map
      (SimplexCategory.σ (0 : Fin 1)).op).app (op ⦋0⦌)).app (op ⦋0⦌) t) ?_)
      (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
    · exact (V.map_rectValue D c d u hd (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) (𝟙 ⦋0⦌)).trans
        (V.rectValue_congr D (Category.id_comp _) hjl (Category.id_comp _) _ _)
    · exact (V.headPath_map D (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) _ d _ _).trans
        (V.headPath_congr D rfl hjl rfl _ _)
    · exact V.movedPins_map h₀ h₁ hs _ d u hd (0 : Fin 1) hjl _
  obtain ⟨φ⟩ := nonempty_pinArr_pair_iso (h := hW) (b := x) (c := x') hrows hcols Q Q'
    ((V.rectValue_congr D (SimplexCategory.const_comp _ _ _) (SimplexCategory.const_comp _ _ _)
      (SimplexCategory.const_comp _ _ _) _ _).trans (congrArg MarkedBicat.mark hx))
    ((V.rectValue_congr D' rfl (SimplexCategory.const_comp _ _ _)
      (SimplexCategory.const_comp _ _ _) _ _).trans (congrArg MarkedBicat.mark hx'))
  exact ⟨eqToIso (MarkedArr.ext' (e 0 f hi (SimplexCategory.const_comp _ _ _)).symm) ≪≫ φ ≪≫
    eqToIso (MarkedArr.ext' (e 1 f' (hi.trans hf) (SimplexCategory.const_comp _ _ _)))⟩

end Segal

/-- The pins of a circle at the moved mark. -/
def circlePins (i : Fin (N + 1)) :
    VertexPaths (Y := stepSpace Y) (N := op ⦋1⦌) (a := op ⦋0⦌) (V.rectValue D (𝟙 ⦋1⦌)
      (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) (SimplexCategory.const ⦋1⦌ ⦋N⦌ i)
      (isBelow_vertexLe fun _ ↦ le_rfl)) where
  mark := ![(V.movedPins h₀ h₁ hs (SimplexCategory.const ⦋0⦌ ⦋N⦌ i)
      (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) (isBelow_self _)).mark (0 : Fin 1),
    (V.vertexPaths D (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋N⦌ i)
      (SimplexCategory.const ⦋1⦌ ⦋N⦌ i) (isBelow_vertexLe fun _ ↦ le_rfl)).mark (1 : Fin 2)]
  path := ![(V.movedPins h₀ h₁ hs (SimplexCategory.const ⦋0⦌ ⦋N⦌ i)
      (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) (isBelow_self _)).path (0 : Fin 1),
    (V.vertexPaths D (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋N⦌ i)
      (SimplexCategory.const ⦋1⦌ ⦋N⦌ i) (isBelow_vertexLe fun _ ↦ le_rfl)).path (1 : Fin 2)]
  path_start := Fin.forall_fin_two.2
    ⟨((V.movedPins h₀ h₁ hs (SimplexCategory.const ⦋0⦌ ⦋N⦌ i)
        (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) (isBelow_self _)).path_start (0 : Fin 1)).trans
      (congrArg SSet.const
        ((V.map_rectValue D (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (SimplexCategory.const ⦋0⦌ ⦋N⦌ i)
            (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) (isBelow_self _) (𝟙 ⦋0⦌)
            (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)).trans
          ((V.rectValue_congr D
              (show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 =
                SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ 𝟙 ⦋1⦌ from
                (SimplexCategory.const_comp _ _ _).trans (Category.comp_id _).symm) rfl
              (show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋N⦌ i =
                SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.const ⦋1⦌ ⦋N⦌ i from
                (SimplexCategory.const_comp _ _ _).trans
                  (SimplexCategory.const_comp _ _ _).symm) _ _).trans
            (V.map_rectValue D (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋N⦌ i)
              (SimplexCategory.const ⦋1⦌ ⦋N⦌ i) (isBelow_vertexLe fun _ ↦ le_rfl) (𝟙 ⦋0⦌)
              (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).symm))),
    (V.vertexPaths D (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋N⦌ i)
      (SimplexCategory.const ⦋1⦌ ⦋N⦌ i) (isBelow_vertexLe fun _ ↦ le_rfl)).path_start (1 : Fin 2)⟩
  path_end := Fin.forall_fin_two.2
    ⟨(V.movedPins h₀ h₁ hs (SimplexCategory.const ⦋0⦌ ⦋N⦌ i)
        (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) (isBelow_self _)).path_end (0 : Fin 1),
      (V.vertexPaths D (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋N⦌ i)
        (SimplexCategory.const ⦋1⦌ ⦋N⦌ i) (isBelow_vertexLe fun _ ↦ le_rfl)).path_end (1 : Fin 2)⟩

/-- The marks of the pins of a circle at the moved mark. -/
theorem circlePins_mark (i : Fin (N + 1)) :
    (V.circlePins h₀ h₁ hs i).mark (0 : Fin 2) =
        V.vertexMark D' (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) ∧
      (V.circlePins h₀ h₁ hs i).mark (1 : Fin 2) = (V.lastObj (hW := hW) D).mark :=
  ⟨V.rectValue_congr D' rfl (SimplexCategory.const_comp _ _ _)
      (SimplexCategory.const_comp _ _ _) _ _,
    ((markAt_pinPoint (V.vertexPaths D (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋N⦌ i)
      (SimplexCategory.const ⦋1⦌ ⦋N⦌ i) (isBelow_vertexLe fun _ ↦ le_rfl)) (1 : Fin 2)).symm.trans
      ((congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ ↦ markOf (pinnedMark (stepSpace Y)) (levelMap θ _))
        (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2))).trans
          (V.circleArr (hW := hW) D i i le_rfl).end_eq))⟩

/-- **A circle at the moved mark.** -/
def movedCircle (i : Fin (N + 1)) {x' o : MarkedBicat hW} (hx' : V.circleObj D' i = x')
    (ho : V.lastObj D = o) : x' ⟶ o :=
  pinArr (V.circlePins h₀ h₁ hs i)
    ((V.circlePins_mark (hW := hW) h₀ h₁ hs i).1.trans (congrArg MarkedBicat.mark hx'))
    ((V.circlePins_mark (hW := hW) h₀ h₁ hs i).2.trans (congrArg MarkedBicat.mark ho))

/-- The edge between the pins is that between the pins of the two circles. -/
theorem movingEdge_edge (i : Fin (N + 1)) :
    HigherCat.Bridge.pinPoint (N := op ⦋1⦌) (a := op ⦋0⦌)
        (((V.vertexPaths D (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋N⦌ i)
            (SimplexCategory.const ⦋1⦌ ⦋N⦌ i) (isBelow_vertexLe fun _ ↦ le_rfl)).vertex
              (0 : Fin 2)).pair ((V.circlePins h₀ h₁ hs i).vertex (0 : Fin 2))) =
      (V.movingEdge (hW := hW) h₀ h₁ hs i i le_rfl rfl rfl).edge := by
  let u := SimplexCategory.const ⦋0⦌ ⦋N⦌ i
  let c := SimplexCategory.const ⦋0⦌ ⦋1⦌ 0
  have hk : c ≫ 𝟙 ⦋1⦌ = SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 ≫ c :=
    (Category.comp_id _).trans (SimplexCategory.const_comp ⦋0⦌ c (0 : Fin 1)).symm
  have hi : c ≫ SimplexCategory.const ⦋1⦌ ⦋N⦌ i = SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 ≫ u :=
    (SimplexCategory.const_comp ⦋0⦌ (SimplexCategory.const ⦋1⦌ ⦋N⦌ i) (0 : Fin 2)).trans
      (SimplexCategory.const_comp ⦋0⦌ u (0 : Fin 1)).symm
  refine pinPoint_congr (congrArg (fun t => (((stepSpace Y).map
      (SimplexCategory.σ (0 : Fin 1)).op).app (op ⦋0⦌)).app (op ⦋0⦌) t) ?_)
    (funext (Fin.forall_fin_two.2 ⟨?_, rfl⟩)) (funext (Fin.forall_fin_two.2 ⟨?_, rfl⟩))
  · exact (V.map_rectValue D (𝟙 ⦋1⦌) u (SimplexCategory.const ⦋1⦌ ⦋N⦌ i)
      (isBelow_vertexLe fun _ ↦ le_rfl) (𝟙 ⦋0⦌) c).trans (V.rectValue_congr D (Category.comp_id _)
        (Category.id_comp _) (SimplexCategory.const_comp _ _ _) _ _)
  · exact V.rectValue_congr D hk hi hi _ _
  · exact V.headPath_congr D hk rfl hi _ _

/-- **A circle is the edge between the pins followed by the circle at the moved mark.** -/
theorem nonempty_circle_iso (i : Fin (N + 1)) :
    Nonempty (V.circleHom D hW i ≅ CategoryStruct.comp (obj := MarkedBicat hW)
      (V.movingEdge h₀ h₁ hs i i le_rfl rfl rfl) (V.movedCircle h₀ h₁ hs i rfl rfl)) := by
  let P := V.vertexPaths D (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋N⦌ i)
    (SimplexCategory.const ⦋1⦌ ⦋N⦌ i) (isBelow_vertexLe fun _ ↦ le_rfl)
  have hm₀ : P.mark (0 : Fin 2) = (V.circleObj (hW := hW) D i).mark :=
    V.rectValue_congr D (Category.comp_id _) (SimplexCategory.const_comp _ _ _)
      (SimplexCategory.const_comp _ _ _) _ _
  obtain ⟨hm₀', hm₁⟩ := V.circlePins_mark (hW := hW) h₀ h₁ hs i
  obtain ⟨φ⟩ := SimplexFamily.nonempty_pinArr_comp_iso (h := hW) P (V.circlePins h₀ h₁ hs i)
    (a := V.circleObj D i) (a' := V.circleObj D' i) (o := V.lastObj D) rfl rfl hm₀ hm₀' hm₁ hm₁
  have e := V.movingEdge_edge (hW := hW) h₀ h₁ hs i
  have hc : V.circleHom D hW i = pinArr P hm₀ hm₁ := MarkedArr.ext' rfl
  rw [← (MarkedArr.ext' e : pinArr (h := hW) ((P.vertex (0 : Fin 2)).pair
    ((V.circlePins h₀ h₁ hs i).vertex (0 : Fin 2))) hm₀ hm₀' =
      V.movingEdge h₀ h₁ hs i i le_rfl rfl rfl), hc]
  exact ⟨φ⟩

/-- The pins of a vertex in the row of the first family. -/
abbrev rowPins :=
  V.vertexPaths D (SimplexCategory.const ⦋N⦌ ⦋1⦌ 0) (SimplexCategory.const ⦋0⦌ ⦋N⦌ (Fin.last N))
    (𝟙 ⦋N⦌) (isBelow_vertexLe fun _ ↦ Fin.le_last _)

/-- The moved pins in the row of the first family. -/
abbrev rowMovedPins :=
  V.movedPins h₀ h₁ hs (SimplexCategory.const ⦋0⦌ ⦋N⦌ (Fin.last N))
    (𝟙 ⦋N⦌) (isBelow_vertexLe fun _ ↦ Fin.le_last _)

/-- The edge between the pins in the row is the edge between the pins at the last vertex. -/
theorem rowPins_edge (i : Fin (N + 1)) :
    HigherCat.Bridge.pinPoint (N := op ⦋1⦌) (a := op ⦋0⦌)
        (((V.rowPins (D := D)).vertex i).pair ((V.rowMovedPins h₀ h₁ hs).vertex i)) =
      (V.movingEdge (hW := hW) h₀ h₁ hs i (Fin.last N) (Fin.le_last i) rfl rfl).edge := by
  let u := SimplexCategory.const ⦋0⦌ ⦋N⦌ i
  let c := SimplexCategory.const ⦋0⦌ ⦋1⦌ 0
  have hi : u ≫ 𝟙 ⦋N⦌ = SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 ≫ u :=
    (Category.comp_id _).trans (SimplexCategory.const_comp ⦋0⦌ u (0 : Fin 1)).symm
  have hk : u ≫ SimplexCategory.const ⦋N⦌ ⦋1⦌ 0 = SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 ≫ c :=
    (SimplexCategory.const_comp ⦋0⦌ (SimplexCategory.const ⦋N⦌ ⦋1⦌ 0) i).trans
      (SimplexCategory.const_comp ⦋0⦌ c (0 : Fin 1)).symm
  refine pinPoint_congr (congrArg (fun t => (((stepSpace Y).map
      (SimplexCategory.σ (0 : Fin 1)).op).app (op ⦋0⦌)).app (op ⦋0⦌) t) ?_)
    (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  · exact (V.map_rectValue D _ _ (𝟙 ⦋N⦌) (isBelow_vertexLe fun _ ↦ Fin.le_last _) (𝟙 ⦋0⦌)
      u).trans (V.rectValue_congr D (SimplexCategory.const_comp ⦋0⦌ _ i) (Category.id_comp _)
        (Category.comp_id _) _ _)
  · exact V.rectValue_congr D hk hi hi _ _
  · exact congrArg (V.vertexMark D' c) hi
  · exact V.headPath_congr D hk rfl hi _ _
  · change lift (𝟙 _) (SSet.const _) ≫ pinSkew (mv i) ≫ _ =
      lift (𝟙 _) (SSet.const _) ≫ pinSkew (mv i) ≫ _
    exact congrArg (fun t ↦ _ ≫ _ ≫ t) (vertexPaths_congr R rfl hi _ _)

/-- **A circle at the pins of the row**, as the edge between them and the moved circle. -/
theorem nonempty_circle_iso_row (hrows : ∀ a, IsSegalSpace ((stepSpace Y).obj a))
    (hcols : ∀ m, IsSegalSpace (stepSpace Y ⋙ (evaluation _ _).obj m)) (i : Fin (N + 1))
    (hm₀ : (V.rowPins (D := D)).mark i = (V.circleObj (hW := hW) D i).mark)
    (hm₁ : (V.rowMovedPins h₀ h₁ hs).mark i = (V.circleObj (hW := hW) D' i).mark) :
    Nonempty (V.circleHom D hW i ≅ CategoryStruct.comp (obj := MarkedBicat hW)
      (pinArr (h := hW) (b := V.circleObj D i) (c := V.circleObj D' i)
        (((V.rowPins (D := D)).vertex i).pair ((V.rowMovedPins h₀ h₁ hs).vertex i)) hm₀ hm₁)
      (V.movedCircle h₀ h₁ hs i rfl rfl)) := by
  obtain ⟨φ⟩ := V.nonempty_circle_iso (hW := hW) h₀ h₁ hs i
  obtain ⟨ψ⟩ := V.nonempty_movingEdge_iso (hW := hW) h₀ h₁ hs hrows hcols i i (Fin.last N)
    le_rfl (Fin.le_last i) rfl rfl
  exact ⟨φ ≪≫ CategoryTheory.Bicategory.whiskerRightIso
    (ψ ≪≫ eqToIso (MarkedArr.ext' (V.rowPins_edge h₀ h₁ hs i).symm)) _⟩

/-- The long edge, between vertices which stand still. -/
abbrev longEdge (N : ℕ) : ⦋1⦌ ⟶ ⦋N⦌ :=
  SimplexCategory.mkOfLe 0 (Fin.last N) (Fin.zero_le _)

include hs in
/-- The values on the long edge have constant vertices where its two vertices stand still. -/
theorem hasVertices_longEdge (h0 : mv 0 = false) (hl : mv (Fin.last N) = false) :
    (R.comap (longEdge N)).HasVertices fun l ↦
      V.vertexMark D' (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (l ≫ longEdge N) := by
  intro l
  refine hs (l ≫ longEdge N) ?_
  obtain ⟨v, rfl⟩ : ∃ v : Fin 2, l = SimplexCategory.const ⦋0⦌ ⦋1⦌ v :=
    ⟨l.toOrderHom 0, SimplexCategory.eq_const_of_zero l⟩
  fin_cases v
  exacts [h0, hl]

/-- The path of the long edge: the points of the values on it. -/
abbrev longPath (h0 : mv 0 = false) (hl : mv (Fin.last N) = false) :
    Δ[1] ⟶ ((pinned (stepSpace Y)).obj (op ⦋1⦌)).obj (op ⦋0⦌) :=
  V.fixedRow (V.hasVertices_longEdge hs h0 hl) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌)
    (isBelow_vertexLe fun _ ↦ Fin.le_last _)

omit h₀ h₁ in
include hs in
/-- The ends of the path of the long edge. -/
theorem pathEnd_longPath {j : Fin 2} {C : RectangleData F ⦋N⦌}
    (hk : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋N⦌) (g : b' ⟶ ⦋N⦌) (h : IsBelow f g),
      intervalVertex j ≫ R.map f g h =
        SSet.const (V.rectValue C (SimplexCategory.const b' ⦋1⦌ 0) f g h))
    (h0 : mv 0 = false) (hl : mv (Fin.last N) = false) :
    pathEnd (V.longPath hs h0 hl) j =
      (V.sideArr (hW := hW) C (Fin.last N) 0 (Fin.last N) (Fin.zero_le _) le_rfl).edge :=
  ((congrArg SSet.yonedaEquiv (V.comp_fixedRow (V.hasVertices_longEdge hs h0 hl) (intervalVertex j)
    (C.comap (longEdge N)) (fun f g h ↦ hk (f ≫ longEdge N) (g ≫ longEdge N) (h.postcomp _)) _ _
      _)).trans (SSet.yonedaEquiv_const _)).trans ((V.rowPoint_comap (longEdge N) C _ _ _ _).trans
        (V.rowPoint_congr C rfl
          (show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ longEdge N =
            SimplexCategory.const ⦋0⦌ ⦋N⦌ (Fin.last N) from
            SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl)))
          (Category.id_comp _) _ _))

/-- **The cell of the long side**: the path of the values on it. -/
def movingLong (h0 : mv 0 = false) (hl : mv (Fin.last N) = false) {x y : MarkedBicat hW}
    (hx : V.circleObj D 0 = x) (hy : V.circleObj D (Fin.last N) = y)
    (hx' : V.circleObj D' 0 = x) (hy' : V.circleObj D' (Fin.last N) = y) :
    V.sideHomAt D 0 (Fin.last N) (Fin.zero_le _) hx hy ⟶
      V.sideHomAt D' 0 (Fin.last N) (Fin.zero_le _) hx' hy' :=
  HoPoint.pathCell (V.longPath hs h0 hl) (V.pathEnd_longPath (hW := hW) hs h₀ h0 hl)
    (V.pathEnd_longPath (hW := hW) hs h₁ h0 hl)

/-- The moving cells on the long edge are the cell of the long side. -/
theorem longPath_eq (h0 : mv 0 = false) (hl : mv (Fin.last N) = false) :
    pinFamily (V.movingVertices h₁ hs (SimplexCategory.const ⦋0⦌ ⦋N⦌ (Fin.last N)) (𝟙 ⦋N⦌)
        (isBelow_vertexLe fun _ ↦ Fin.le_last _)) ≫
        ((pinned (stepSpace Y)).map (SimplexCategory.mkHom
          (SimplexFamily.twoChain (Fin.zero_le (Fin.last N)))).op).app (op ⦋0⦌) =
      V.longPath hs h0 hl := by
  let d := longEdge N
  have hd : SimplexCategory.mkHom (SimplexFamily.twoChain (Fin.zero_le (Fin.last N))) = d :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v ↦ by fin_cases v <;> rfl))
  have hf : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ d = SimplexCategory.const ⦋0⦌ ⦋N⦌ (Fin.last N) :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))
  rw [hd]
  refine pinFamily_levelMap d.op _ _ ?_ (fun v ↦ ?_) fun v ↦ ?_
  · exact (R.map_map _ (𝟙 ⦋N⦌) (isBelow_vertexLe fun _ ↦ Fin.le_last _) (𝟙 ⦋0⦌) d).trans
      (R.map_congr ((Category.id_comp _).trans hf.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm) _ _)
  · exact congrArg (V.vertexMark D' _) ((Category.comp_id _).trans
      ((SimplexCategory.const_comp ⦋0⦌ d v).symm.trans
        (congrArg (· ≫ d) (Category.comp_id _).symm)))
  · change pinSkew (mv ((𝟙 ⦋N⦌ : ⦋N⦌ ⟶ ⦋N⦌).toOrderHom (d.toOrderHom v))) ≫ _ = _
    have hmv : mv ((𝟙 ⦋N⦌ : ⦋N⦌ ⟶ ⦋N⦌).toOrderHom (d.toOrderHom v)) = false := by
      obtain ⟨v, hv⟩ : ∃ w : Fin 2, w = v := ⟨v, rfl⟩
      subst hv
      fin_cases v
      exacts [h0, hl]
    rw [hmv]
    refine (Category.id_comp _).trans ((vertexPaths_congr R hf.symm ((Category.comp_id _).trans
      ((SimplexCategory.const_comp ⦋0⦌ d v).symm.trans
        (congrArg (· ≫ d) (Category.comp_id _).symm))) _
      ((isBelow_vertex (b := ⦋1⦌) (g := 𝟙 ⦋1⦌)
        (isBelow_vertexLe fun _ ↦ Fin.le_last _) v).postcomp d)).trans ?_)
    refine congrArg (fun r ↦ lift (snd Δ[1] Δ[1] ≫ r) (fst Δ[1] Δ[1]) ≫ V.head.app _) ?_
    exact R.map_congr (consVertex_postcomp d _ _ _) rfl _ _

section Parts

variable {R : RectangleMaps Y Δ[1] ⦋3⦌} {D D' : RectangleData F ⦋3⦌}
  (h₀ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋3⦌) (g : b' ⟶ ⦋3⦌) (h : IsBelow f g),
    intervalVertex 0 ≫ R.map f g h =
      SSet.const (V.rectValue D (SimplexCategory.const b' ⦋1⦌ 0) f g h))
  (h₁ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋3⦌) (g : b' ⟶ ⦋3⦌) (h : IsBelow f g),
    intervalVertex 1 ≫ R.map f g h =
      SSet.const (V.rectValue D' (SimplexCategory.const b' ⦋1⦌ 0) f g h))
  {mv : Fin 4 → Bool}
  (hs : ∀ i : ⦋0⦌ ⟶ ⦋3⦌, mv (i.toOrderHom 0) = false →
    R.map i i (isBelow_self i) =
      SSet.const (V.vertexMark D' (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) i))
  [IsIso (V.moveSide (hW := hW) D 2 (Fin.last 3) 1 2 (Fin.le_last _) (by decide) le_rfl)]
  [IsIso (V.moveSide (hW := hW) D 1 (Fin.last 3) 0 1 (Fin.le_last _) (by decide) le_rfl)]
  [IsIso (V.moveSide (hW := hW) D' 2 (Fin.last 3) 1 2 (Fin.le_last _) (by decide) le_rfl)]
  [IsIso (V.moveSide (hW := hW) D' 1 (Fin.last 3) 0 1 (Fin.le_last _) (by decide) le_rfl)]
  (hrows : ∀ a, IsSegalSpace ((stepSpace Y).obj a))
  (hcols : ∀ m, IsSegalSpace (stepSpace Y ⋙ (evaluation _ _).obj m))

omit [IsIso (V.moveSide (hW := hW) D 2 (Fin.last 3) 1 2 (Fin.le_last _) (by decide) le_rfl)]
  [IsIso (V.moveSide (hW := hW) D 1 (Fin.last 3) 0 1 (Fin.le_last _) (by decide) le_rfl)]
  [IsIso (V.moveSide (hW := hW) D' 2 (Fin.last 3) 1 2 (Fin.le_last _) (by decide) le_rfl)]
  [IsIso (V.moveSide (hW := hW) D' 1 (Fin.last 3) 0 1 (Fin.le_last _) (by decide) le_rfl)] in
/-- The long edge of the row of the first family at the moved pins is that of the row itself. -/
theorem rowMovedPins_edge (h0 : mv 0 = false) (hl : mv (Fin.last 3) = false) :
    (SimplexFamily.ofPoint (N := 3) (HigherCat.Bridge.pinPoint
        (V.rowMovedPins h₀ h₁ hs))).edge (Fin.le_last (0 : Fin 4)) =
      (SimplexFamily.ofPoint (V.lastRow D)).edge (Fin.le_last (0 : Fin 4)) := by
  have hm : ∀ i : Fin 4, mv i = false →
      (V.rowMovedPins h₀ h₁ hs).mark i = (V.rowPins (D := D)).mark i := fun i hi ↦
    (V.vertexMark_of_still h₀ hs (SimplexCategory.const ⦋0⦌ ⦋3⦌ i ≫ 𝟙 _) hi).trans
      (congrArg (fun k ↦ V.vertexMark D k (SimplexCategory.const ⦋0⦌ ⦋3⦌ i ≫ 𝟙 ⦋3⦌))
        (SimplexCategory.const_comp ⦋0⦌ (SimplexCategory.const ⦋3⦌ ⦋1⦌ 0) i).symm)
  exact SimplexFamily.edge_ofPoint_pinPoint_congr (V.rowMovedPins h₀ h₁ hs) (V.rowPins (D := D))
    (Fin.le_last (0 : Fin 4)) ⟨hm 0 h0, hm _ hl⟩
    ⟨V.movedPins_path_of_still h₀ h₁ hs _ _ _ (v := (0 : Fin 4)) h0,
      V.movedPins_path_of_still h₀ h₁ hs _ _ _ (v := Fin.last 3) hl⟩

omit [IsIso (V.moveSide (hW := hW) D' 2 (Fin.last 3) 1 2 (Fin.le_last _) (by decide) le_rfl)]
  [IsIso (V.moveSide (hW := hW) D' 1 (Fin.last 3) 0 1 (Fin.le_last _) (by decide) le_rfl)] in
open scoped CategoryTheory.Bicategory in
include hrows hcols in
/-- A cut surface in the row of its family at the moved pins. -/
theorem exists_parts_at_movedPins (h0 : mv 0 = false) (hl : mv (Fin.last 3) = false)
    {f' : V.circleObj (hW := hW) D 0 ⟶ V.circleObj D' 1}
    {g' : V.circleObj (hW := hW) D' 1 ⟶ V.circleObj D' 2}
    {k' : V.circleObj (hW := hW) D' 2 ⟶ V.circleObj D (Fin.last 3)}
    (α : (⟨(SimplexFamily.ofPoint (N := 3) (HigherCat.Bridge.pinPoint
      (V.rowMovedPins h₀ h₁ hs))).edge (Fin.zero_le (1 : Fin 4))⟩ :
      HoPoint (hW.isPinned.segal 1)) ≅ MarkedArr.point f')
    (β : (⟨(SimplexFamily.ofPoint (N := 3) (HigherCat.Bridge.pinPoint
      (V.rowMovedPins h₀ h₁ hs))).edge (by decide : (1 : Fin 4) ≤ 2)⟩ : HoPoint _) ≅
        MarkedArr.point g')
    (γ : (⟨(SimplexFamily.ofPoint (N := 3) (HigherCat.Bridge.pinPoint
      (V.rowMovedPins h₀ h₁ hs))).edge (Fin.le_last (2 : Fin 4))⟩ : HoPoint _) ≅
        MarkedArr.point k') :
    ∃ (gp : V.circleHom D hW 0 ⟶ CategoryStruct.comp f' (V.movedCircle h₀ h₁ hs 1 rfl rfl))
      (γc : V.movedCircle h₀ h₁ hs 1 rfl rfl ⟶
        CategoryStruct.comp g' (V.movedCircle h₀ h₁ hs 2 rfl rfl))
      (g₃ : V.movedCircle h₀ h₁ hs 2 rfl rfl ⟶
        CategoryStruct.comp k' (V.circleHom D hW (Fin.last 3))),
      V.surfaceHom D hW 0 (Fin.last 3) (Fin.le_last _) ≫
          ((SimplexFamily.ofPoint (N := 3) (HigherCat.Bridge.pinPoint
            (V.rowMovedPins h₀ h₁ hs))).cutEndIso (V.circleHom D hW (Fin.last 3))
              (Fin.zero_le (1 : Fin 4)) (by decide : (1 : Fin 4) ≤ 2) (Fin.le_last (2 : Fin 4))
              (t := V.sideHomAt D 0 (Fin.last 3) (Fin.le_last _) rfl rfl)
              (eqToIso (congrArg HoPoint.mk (V.rowMovedPins_edge h₀ h₁ hs h0 hl)) ≪≫
                V.rowLastIso D 0 rfl rfl) α β γ).hom =
        gp ≫ CategoryTheory.Bicategory.whiskerLeft f'
          (γc ≫ CategoryTheory.Bicategory.whiskerLeft g' g₃) := by
  let P : Fin 2 → VertexPaths (Y := stepSpace Y) (N := op ⦋3⦌) (a := op ⦋0⦌)
      (V.rectValue D (SimplexCategory.const ⦋3⦌ ⦋1⦌ 0)
        (SimplexCategory.const ⦋0⦌ ⦋3⦌ (Fin.last 3)) (𝟙 ⦋3⦌)
        (isBelow_vertexLe fun _ ↦ Fin.le_last _)) :=
    ![V.rowPins (D := D), V.rowMovedPins h₀ h₁ hs]
  have hm : ∀ i : Fin 4, mv i = false → (P 0).mark i = (P 1).mark i := fun i hi ↦
    (V.rectValue_congr D (SimplexCategory.const_comp _ _ _) rfl rfl _ _).trans
      (V.vertexMark_of_still h₀ hs (SimplexCategory.const ⦋0⦌ ⦋3⦌ i ≫ 𝟙 _) hi).symm
  have hp : ∀ i : Fin 4, mv i = false → (P 0).path i = (P 1).path i := fun i hi ↦
    (V.movedPins_path_of_still h₀ h₁ hs _ (𝟙 ⦋3⦌) _ (v := i) hi).symm
  have hm₀ : ∀ i : Fin 4, (P 0).mark i = (V.circleObj (hW := hW) D i).mark := fun i ↦
    V.rectValue_congr D (SimplexCategory.const_comp _ _ _) (Category.comp_id _)
      (Category.comp_id _) _ _
  have hm₁ : ∀ i : Fin 4, (P 1).mark i = (V.circleObj (hW := hW) D' i).mark := fun i ↦
    V.rectValue_congr D' rfl (Category.comp_id _) (Category.comp_id _) _ _
  obtain ⟨ey₁⟩ := V.nonempty_circle_iso_row (hW := hW) h₀ h₁ hs hrows hcols (1 : Fin 4)
    (hm₀ 1) (hm₁ 1)
  obtain ⟨ey₂⟩ := V.nonempty_circle_iso_row (hW := hW) h₀ h₁ hs hrows hcols (2 : Fin 4)
    (hm₀ 2) (hm₁ 2)
  have hv := (congrArg (V.surfaceHom D hW 0 (Fin.last 3) (Fin.le_last _) ≫ ·)
    (V.cutMove_eq_cutEndIso (hW := hW) D 0 1 2 _ _).symm).trans
      (V.surfaceHom_cutMove D 0 1 2 (Fin.last 3) _ _ (Fin.le_last _))
  exact SimplexFamily.exists_parts_of_pins (h := hW) hrows hcols P
    ⟨hm 0 h0, hm 3 hl⟩ ⟨hp 0 h0, hp 3 hl⟩ _ _ _ _ _ _ _ α β γ
    (hm₀ 1) (hm₁ 1) (hm₀ 2) (hm₁ 2) (V.circleHom D hW (Fin.last 3)) ey₁ ey₂ _ _ _ _ hv

omit [IsIso (V.moveSide (hW := hW) D 2 (Fin.last 3) 1 2 (Fin.le_last _) (by decide) le_rfl)]
  [IsIso (V.moveSide (hW := hW) D 1 (Fin.last 3) 0 1 (Fin.le_last _) (by decide) le_rfl)]
  [IsIso (V.moveSide (hW := hW) D' 2 (Fin.last 3) 1 2 (Fin.le_last _) (by decide) le_rfl)]
  [IsIso (V.moveSide (hW := hW) D' 1 (Fin.last 3) 0 1 (Fin.le_last _) (by decide) le_rfl)] in
/-- The moving cell on the long edge is the cell of the long side. -/
theorem rowLastIso_comp_movingLong (h0 : mv 0 = false) (hl : mv (Fin.last 3) = false)
    {x y : MarkedBicat hW} (e₀ : V.circleObj D 0 = x) (e₃ : V.circleObj D (Fin.last 3) = y)
    (e₀' : V.circleObj D' 0 = x) (e₃' : V.circleObj D' (Fin.last 3) = y) :
    (eqToIso (congrArg HoPoint.mk (V.rowMovedPins_edge h₀ h₁ hs h0 hl)) ≪≫
        V.rowLastIso D 0 e₀ e₃).hom ≫ V.movingLong h₀ h₁ hs h0 hl e₀ e₃ e₀' e₃' =
      (V.movingCells (hW := hW) h₀ h₁ hs).at_ (Fin.le_last (0 : Fin 4)) ≫
        (V.rowLastIso D' 0 e₀' e₃').hom := by
  have glue : ∀ {A A' B C T T' U' : HoPoint (hW.isPinned.segal 1)} (e : A = B) (e₁ : B = C)
      (e₂ : C = T) (e₁' : A' = U') (e₂' : U' = T') (c : A ⟶ A') (ψ : T ⟶ T'),
      eqToHom ((e.trans e₁).trans e₂) ≫ ψ = c ≫ eqToHom (e₁'.trans e₂') →
      (eqToIso e ≪≫ eqToIso e₁ ≪≫ eqToIso e₂).hom ≫ ψ =
        c ≫ (eqToIso e₁' ≪≫ eqToIso e₂').hom := by
    intro A A' B C T T' U' e e₁ e₂ e₁' e₂' c ψ hc
    subst e e₁ e₂ e₁' e₂'
    simpa using hc
  exact glue _ _ _ _ _ _ _ (HoPoint.eqToHom_comp_pathCell (V.longPath_eq h₁ hs h0 hl) _ _
    (pathEnd_comp_of_eq _ (intervalVertex_comp_pinFamily _ 0 (h₀ _ _ _)))
    (pathEnd_comp_of_eq _ (show intervalVertex 1 ≫ _ = SSet.const (V.lastRow D') from
      (intervalVertex_comp_pinFamily _ 1 (h₁ _ _ _)).trans (congrArg SSet.const (pinPoint_congr rfl
        (funext fun v ↦ congrArg
          (fun k ↦ V.vertexMark D' k (SimplexCategory.const ⦋0⦌ ⦋3⦌ v ≫ 𝟙 ⦋3⦌))
          (SimplexCategory.const_comp ⦋0⦌ (SimplexCategory.const ⦋3⦌ ⦋1⦌ 0) v).symm)
        (funext fun v ↦ by
          change lift (𝟙 _) (SSet.const _) ≫ pinSkew _ ≫ _ = _
          rw [reassoc_of% (lift_one_pinSkew _)]
          exact V.lift_comp_vertexPaths h₁ (SimplexCategory.const_comp _ _ _) _ _ _))))) _ _)

open scoped CategoryTheory.Bicategory in
include hrows hcols in
/-- **Cut surfaces moved along values with moving middle vertices.**  See the module's doc. -/
theorem exists_movingParts (h0 : mv 0 = false) (hl : mv (Fin.last 3) = false)
    {x₀ x₁' x₂' x₃ o : MarkedBicat hW} (e₀ : V.circleObj D 0 = x₀)
    (e₃ : V.circleObj D (Fin.last 3) = x₃) (e₀' : V.circleObj D' 0 = x₀)
    (e₁' : V.circleObj D' 1 = x₁') (e₂' : V.circleObj D' 2 = x₂')
    (e₃' : V.circleObj D' (Fin.last 3) = x₃) (ho : V.lastObj D = o) {f₀ : x₀ ⟶ o} {f₃ : x₃ ⟶ o}
    (hf₀ : f₀.edge = (V.circleArr (hW := hW) D 0 0 le_rfl).edge)
    (hf₃ : f₃.edge = (V.circleArr (hW := hW) D (Fin.last 3) (Fin.last 3) le_rfl).edge) :
    ∃ (gp : f₀ ⟶ CategoryStruct.comp (V.sideHomAt D' 0 1 (Fin.zero_le _) e₀' e₁')
          (V.movedCircle h₀ h₁ hs 1 e₁' ho))
      (γ : V.movedCircle h₀ h₁ hs 1 e₁' ho ⟶ CategoryStruct.comp
          (V.sideHomAt D' 1 2 (by decide) e₁' e₂') (V.movedCircle h₀ h₁ hs 2 e₂' ho))
      (g₃ : V.movedCircle h₀ h₁ hs 2 e₂' ho ⟶ CategoryStruct.comp
          (V.sideHomAt D' 2 (Fin.last 3) (Fin.le_last _) e₂' e₃') f₃),
      (V.surfaceHomAt D 0 (Fin.last 3) (Fin.le_last _) e₀ e₃ ho hf₀ hf₃ ≫
          CategoryTheory.Bicategory.whiskerRight
            (V.movingLong h₀ h₁ hs h0 hl e₀ e₃ e₀' e₃') f₃) ≫
          ((SimplexFamily.ofPoint (V.lastRow D')).cutEndIso f₃ (Fin.zero_le (1 : Fin 4))
            (by decide : (1 : Fin 4) ≤ 2) (Fin.le_last (2 : Fin 4))
            (V.rowLastIso D' 0 e₀' e₃') (V.rowEdgeIso D' 0 1 (Fin.zero_le _) e₀' e₁')
            (V.rowEdgeIso D' 1 2 _ e₁' e₂') (V.rowLastIso D' 2 e₂' e₃')).hom =
        gp ≫ CategoryTheory.Bicategory.whiskerLeft (V.sideHomAt D' 0 1 (Fin.zero_le _) e₀' e₁')
          (γ ≫ CategoryTheory.Bicategory.whiskerLeft (V.sideHomAt D' 1 2 (by decide) e₁' e₂')
            g₃) := by
  subst e₀ e₃ e₁' e₂' ho
  obtain rfl : f₀ = V.circleHom D hW 0 := MarkedArr.ext' hf₀
  obtain rfl : f₃ = V.circleHom D hW (Fin.last 3) := MarkedArr.ext' hf₃
  have hhom : V.surfaceHomAt (hW := hW) (fi := V.circleHom D hW 0)
      (fj := V.circleHom D hW (Fin.last 3)) D 0 (Fin.last 3) (Fin.le_last _) rfl rfl rfl rfl rfl =
        V.surfaceHom D hW 0 (Fin.last 3) (Fin.le_last _) :=
    (Category.id_comp _).trans (Category.comp_id _)
  have i₀ := V.isIso_movingCells (hW := hW) h₀ h₁ hs (Fin.zero_le (1 : Fin 4))
  have i₁ := V.isIso_movingCells (hW := hW) h₀ h₁ hs (by decide : (1 : Fin 4) ≤ 2)
  have i₂ := V.isIso_movingCells (hW := hW) h₀ h₁ hs (Fin.le_last (2 : Fin 4))
  obtain ⟨gp, γ, g₃, hv⟩ := V.exists_parts_at_movedPins h₀ h₁ hs hrows hcols h0 hl
    (asIso ((V.movingCells (hW := hW) h₀ h₁ hs).at_ _) ≪≫
      V.rowEdgeIso D' 0 1 (Fin.zero_le _) e₀' rfl)
    (asIso ((V.movingCells (hW := hW) h₀ h₁ hs).at_ _) ≪≫ V.rowEdgeIso D' 1 2 _ rfl rfl)
    (asIso ((V.movingCells (hW := hW) h₀ h₁ hs).at_ _) ≪≫ V.rowLastIso D' 2 rfl e₃')
  refine ⟨gp, γ, g₃, ?_⟩
  rw [hhom]
  refine (SimplexFamily.paste_cutEndIso _ (V.circleHom D hW (Fin.last 3))
    (V.movingCells (hW := hW) h₀ h₁ hs) _ _ _ _ _ _ _
    (V.rowLastIso D' 0 e₀' e₃') (V.rowEdgeIso D' 0 1 (Fin.zero_le _) e₀' rfl)
    (V.rowEdgeIso D' 1 2 _ rfl rfl) (V.rowLastIso D' 2 rfl e₃')
    (V.movingLong h₀ h₁ hs h0 hl rfl rfl e₀' e₃') (𝟙 _) (𝟙 _) (𝟙 _)
    (V.rowLastIso_comp_movingLong h₀ h₁ hs h0 hl rfl rfl e₀' e₃') (Category.comp_id _)
    (Category.comp_id _) (Category.comp_id _) _ _ _ _ hv).trans ?_
  rw [CategoryTheory.Bicategory.id_whiskerRight, CategoryTheory.Bicategory.id_whiskerRight,
    CategoryTheory.Bicategory.id_whiskerRight, Category.comp_id, Category.comp_id,
    Category.comp_id]

end Parts

end SquareValues

end FusionFieldTheory.CosliceTwo
