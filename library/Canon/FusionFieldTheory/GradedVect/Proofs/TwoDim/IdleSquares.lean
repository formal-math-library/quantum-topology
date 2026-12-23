/-
Squares whose boundary has no critical point and whose bottom and sides have no point.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.DiscArrows
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.CapConnection
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SliceEmpty
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.CornerPathSides
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.ExtremumSides

/-!
# Idle squares

A square of bordisms with a frame of the plane is idle when its boundary has no critical point of
the last time and its bottom and sides have no point. The cut of its upper side is then a curve
without colours with empty ends, a closed arc. The standard discs are idle, with their circles as
arcs, and so are the squares with one minimum and the squares lowering the corner of the cap; so
the standard disc lies in the component of the square of the cap among idle squares.

## Main definitions

* `FusionFieldTheory.TwoDim.idleSquares`, `idleFace`: the squares and their faces.
* `FusionFieldTheory.TwoDim.levelCut`: the cuts of bordisms over one level of the last time.
* `FusionFieldTheory.TwoDim.closedArcs`, `topCut`, `circlesToArcs`: the arcs of idle squares.

## Main results

* `FusionFieldTheory.TwoDim.discSquares_topCut`: the arcs of discs are their circles.
* `FusionFieldTheory.TwoDim.π₀_mk_cornerSquare`: **the disc and the square of the cap.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set
  Canon.Bordism CobordismLow
open HigherCat hiding cellIndex
open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.Framed
open CobordismLow.DimensionTwo.DualPart (cellIndex squareFace not_surjective_const)
open CobordismLow.Local (Index Sub unitIndex part corep boundary face vertexMap insertParam)
open CobordismLow.Opens (fieldBord fieldBord_map_apply)
open CobordismLow.Slices (Directions directionSimplices colouredFields forgetLast appendLast
  appendLastAdjunction regularSub)
open CobordismGeneral.Values (planeCap)
open FusionFieldTheory.RotationSphere

noncomputable section

namespace FusionFieldTheory.TwoDim

set_option backward.isDefEq.respectTransparency false

variable {d d' : Index 2}

/-- The faces of the square in its bottom or in one of its sides. -/
def IsOuterFace (f : discIndex ⟶ d) : Prop :=
  (∀ j, vertexMap f 1 j = (0 : Fin 2)) ∨ ∃ i : Fin 2, ∀ j, vertexMap f 0 j = i

/-- **The idle squares**: regular boundary, empty bottom and sides. -/
def idleSquares : ((fieldBord (frameType 2 2)).obj discIndex).Subcomplex where
  obj L := {σ | ∀ (d : Index 2) (f : discIndex ⟶ d),
    (face f ∈ boundary 1 unitIndex →
      planeRegular.Mem (((fieldBord (frameType 2 2)).map f).app L σ)) ∧
    (IsOuterFace f →
      (Rotation.emptyPart (frameType 2 2)).Mem (((fieldBord (frameType 2 2)).map f).app L σ))}
  map {L L'} θ σ h d f := by
    have e := NatTrans.naturality_apply ((fieldBord (frameType 2 2)).map f) θ σ
    exact ⟨fun hf ↦ e.symm ▸ planeRegular.mem_map θ ((h d f).1 hf),
      fun hf ↦ e.symm ▸ (Rotation.emptyPart _).mem_map θ ((h d f).2 hf)⟩

/-- A proper face of idle squares, among the bordisms without critical points. -/
def idleFace (f : discIndex ⟶ d) (hf : face f ∈ boundary 1 unitIndex) :
    (idleSquares : SSet.{0}) ⟶ planeRegular.toDiagram.obj d :=
  SSet.Subcomplex.lift (idleSquares.ι ≫ (fieldBord (frameType 2 2)).map f) fun L ↦ by
    rintro _ ⟨σ, rfl⟩
    exact (σ.2 d f).1 hf

/-- Among all bordisms it is the face. -/
theorem idleFace_ι (f : discIndex ⟶ d) (hf : face f ∈ boundary 1 unitIndex) :
    idleFace f hf ≫ planeRegular.ι.app d =
      idleSquares.ι ≫ (fieldBord (frameType 2 2)).map f :=
  rfl

/-- Faces of faces. -/
theorem idleFace_comp (f : discIndex ⟶ d) (hf : face f ∈ boundary 1 unitIndex) (u : d ⟶ d') :
    idleFace f hf ≫ planeRegular.toDiagram.map u =
      idleFace (f ≫ u) ((boundary 1 unitIndex).lower (Local.face_comp_le f u) hf) := by
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext ?_
  exact (congrArg (fun t ↦ t.app L σ.1)
    ((fieldBord (frameType 2 2)).map_comp f u)).symm

/-- Outer faces have no point. -/
theorem idleFace_mem_emptyPlane (f : discIndex ⟶ d) (hf : face f ∈ boundary 1 unitIndex)
    (ho : IsOuterFace f) {L : SimplexCategoryᵒᵖ} (σ : (idleSquares : SSet.{0}).obj L) :
    emptyPlane.Mem ((idleFace f hf).app L σ) :=
  (σ.2 d f).2 ho

/-! ### The cuts over one level -/

/-- An index with no interval of the second direction is over one level. -/
theorem isIso_counit_cellIndex (a : ℕ) :
    IsIso (appendLastAdjunction.counit.app (Index.mk 1 (cellIndex a 0))) := by
  let c := CobordismLow.Slices.cellAppend 1 a
  have : IsIso c := (isIso_prod_iff ..).2 ⟨inferInstanceAs (IsIso (𝟙 _)), by
    have : ∀ i, IsIso (c.2.unop i) := by
      intro i
      fin_cases i <;> exact inferInstanceAs (IsIso (𝟙 _))
    have : IsIso c.2.unop := (isIso_pi_iff _).2 this
    exact inferInstanceAs (IsIso c.2.unop.op)⟩
  have := Extension.isIso_counit_appendLast (DimensionOne.Index.mk 1 a)
  have h := appendLastAdjunction.counit.naturality c
  exact IsIso.of_isIso_fac_right h.symm

/-- The inclusion is an isomorphism over these indices. -/
theorem isIso_planeInclusion_cellIndex (a : ℕ) :
    IsIso (planeInclusion.app (Index.mk 1 (cellIndex a 0))) := by
  have := isIso_counit_cellIndex a
  exact inferInstanceAs (IsIso (planeRegular.toDiagram.map
    (appendLastAdjunction.counit.app (Index.mk 1 (cellIndex a 0)))))

attribute [local instance] isIso_planeInclusion_cellIndex

/-- **The cuts**, at these indices. -/
def levelCut (a : ℕ) : planeRegular.toDiagram.obj (Index.mk 1 (cellIndex a 0)) ⟶
    (forgetLast ⋙ fieldBord (frameType 1 1)).obj (Index.mk 1 (cellIndex a 0)) :=
  inv (planeInclusion.app (Index.mk 1 (cellIndex a 0))) ≫ planeCut.app _

/-- Cuts are natural. -/
theorem levelCut_naturality {a b : ℕ}
    (u : Index.mk 1 (cellIndex a 0) ⟶ Index.mk 1 (cellIndex b 0)) :
    planeRegular.toDiagram.map u ≫ levelCut b =
      levelCut a ≫ (forgetLast ⋙ fieldBord (frameType 1 1)).map u := by
  rw [levelCut, levelCut, Category.assoc, ← planeCut.naturality, IsIso.eq_inv_comp,
    ← Category.assoc, ← planeInclusion.naturality, Category.assoc, IsIso.hom_inv_id_assoc]

/-- On products of coloured curves the cut forgets the colours. -/
theorem regularFields_levelCut (a : ℕ) :
    regularFields.app (Index.mk 1 (cellIndex a 0)) ≫ levelCut a =
      forgetColour.app (Index.mk 1 (cellIndex a 0)) := by
  rw [← planeLevel_planeInclusion, NatTrans.comp_app, levelCut, Category.assoc,
    IsIso.hom_inv_id_assoc, planeCut, NatTrans.comp_app, ← Category.assoc,
    ← NatTrans.comp_app (Functor.whiskerLeft forgetLast planeLevel),
    ← Functor.whiskerLeft_comp, planeLevel_planeSlice, Functor.whiskerLeft_id']
  exact Category.id_comp _

/-- Bordisms without points have cuts without points. -/
theorem levelCut_mem_emptyCurves {a : ℕ} {L : SimplexCategoryᵒᵖ}
    (z : (planeRegular.toDiagram.obj (Index.mk 1 (cellIndex a 0))).obj L) (hz : emptyPlane.Mem z) :
    emptyCurves.Mem ((levelCut a).app L z) := by
  let w := (inv (planeInclusion.app (Index.mk 1 (cellIndex a 0)))).app L z
  have hw : (planeInclusion.app (Index.mk 1 (cellIndex a 0))).app L w = z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (IsIso.inv_hom_id (planeInclusion.app (Index.mk 1 (cellIndex a 0)))) L) z
  exact planeCut_mem_emptyCurves w ((mem_emptyPlane_iff w).1 (hw.symm ▸ hz))

/-- **The closed arcs**: curves without colours with empty ends. -/
def closedArcs :
    ((forgetLast ⋙ fieldBord (frameType 1 1)).obj (Index.mk 1 (cellIndex 1 0))).Subcomplex where
  obj L := {z | ∀ i : Fin 2, emptyCurves.Mem
    (((forgetLast ⋙ fieldBord (frameType 1 1)).map (endVertex i)).app L z)}
  map {L L'} θ z h i := by
    rw [NatTrans.naturality_apply]
    exact emptyCurves.mem_map θ (h i)

/-- The upper side of the square. -/
abbrev topFace : discIndex ⟶ Index.mk 1 (cellIndex 1 0) :=
  squareFace (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)

/-- It is a proper face. -/
theorem topFace_mem : face (d := Index.mk 1 (cellIndex 1 0)) topFace ∈ boundary 1 unitIndex :=
  DimensionTwo.DualPart.squareFace_mem_boundary (.inr (not_surjective_const 1))

/-- Its ends are outer. -/
theorem isOuterFace_topFace_endVertex (i : Fin 2) : IsOuterFace (topFace ≫ endVertex i) :=
  .inr ⟨i, fun _ ↦ rfl⟩

/-- The ends of the cut of the upper side of an idle square are cuts of outer faces. -/
theorem idleTopCut_mem (i : Fin 2) {L : SimplexCategoryᵒᵖ}
    (σ : (idleSquares : SSet.{0}).obj L) :
    emptyCurves.Mem ((((forgetLast ⋙ fieldBord (frameType 1 1)).map (endVertex i)).app L)
      ((idleFace topFace topFace_mem ≫ levelCut 1).app L σ)) := by
  have hf : face (topFace ≫ endVertex i) ∈ boundary 1 unitIndex :=
    (boundary 1 unitIndex).lower (Local.face_comp_le topFace (endVertex i)) topFace_mem
  have e : (idleFace topFace topFace_mem ≫ levelCut 1) ≫
        (forgetLast ⋙ fieldBord (frameType 1 1)).map (endVertex i) =
      idleFace (topFace ≫ endVertex i) hf ≫ levelCut 0 :=
    (Category.assoc _ _ _).trans ((congrArg (idleFace topFace topFace_mem ≫ ·)
      (levelCut_naturality (endVertex i)).symm).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ levelCut 0) (idleFace_comp topFace topFace_mem (endVertex i)))))
  rw [← NatTrans.comp_app_apply, e, NatTrans.comp_app_apply]
  exact levelCut_mem_emptyCurves ((idleFace (topFace ≫ endVertex i) hf).app L σ)
    (idleFace_mem_emptyPlane (topFace ≫ endVertex i) hf (isOuterFace_topFace_endVertex i) σ)

/-- **The arc of an idle square**, the cut of its upper side. -/
def topCut : (idleSquares : SSet.{0}) ⟶ (closedArcs : SSet.{0}) :=
  SSet.Subcomplex.lift (idleFace topFace topFace_mem ≫ levelCut 1) fun L ↦ by
    rintro _ ⟨σ, rfl⟩ i
    exact idleTopCut_mem i σ

/-- Among the curves it is the cut. -/
theorem topCut_ι : topCut ≫ closedArcs.ι = idleFace topFace topFace_mem ≫ levelCut 1 :=
  rfl

/-! ### Families of idle squares -/

/-- The squares of a family, each at its own parameter. -/
def cellFamily {S : SSet.{0}}
    (H : corep discIndex ⋙ tensorRight S ⟶ fieldBord (frameType 2 2)) :
    S ⟶ (fieldBord (frameType 2 2)).obj discIndex :=
  lift (SSet.const (𝟙 discIndex : ((corep discIndex).obj discIndex) _⦋0⦌)) (𝟙 S) ≫ H.app discIndex

/-- Faces of the squares of a family are its values at those faces. -/
theorem map_cellFamily {S : SSet.{0}}
    (H : corep discIndex ⋙ tensorRight S ⟶ fieldBord (frameType 2 2)) (f : discIndex ⟶ d)
    {L : SimplexCategoryᵒᵖ} (x : S.obj L) :
    ((fieldBord (frameType 2 2)).map f).app L ((cellFamily H).app L x) =
      (H.app d).app L ((f, x) : ((corep discIndex ⋙ tensorRight S).obj d).obj L) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (H.naturality f) L) _).symm.trans ?_
  exact congrArg ((H.app d).app L) (Prod.ext (Category.id_comp (X := discIndex) (Y := d) f) rfl)

/-- The squares of a family are the values of its members. -/
theorem cellFamily_app {S : SSet.{0}}
    (H : corep discIndex ⋙ tensorRight S ⟶ fieldBord (frameType 2 2)) (x : S _⦋0⦌) :
    (cellFamily H).app (op ⦋0⦌) x =
      ((insertParam (corep discIndex) x ≫ H).app discIndex).app (op ⦋0⦌) (𝟙 discIndex) := by
  have e : ∀ {T : SSet.{0}} (t : T _⦋0⦌), T.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op t = t :=
    fun t ↦ by
      rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]
  exact congrArg ((H.app discIndex).app (op ⦋0⦌)) (Prod.ext (e
      (T := (corep discIndex).obj discIndex) (𝟙 discIndex)) (e x).symm)

/-- A family with a regular boundary and empty outer faces gives idle squares. -/
def idleFamily {S : SSet.{0}}
    (H : corep discIndex ⋙ tensorRight S ⟶ fieldBord (frameType 2 2))
    (G : (part (boundary 1 unitIndex)).toDiagram ⋙ tensorRight S ⟶ planeRegular.toDiagram)
    (hG : G ≫ planeRegular.ι =
      Functor.whiskerRight (part (boundary 1 unitIndex)).ι (tensorRight S) ≫ H)
    (ho : ∀ {d : Index 2} {L : SimplexCategoryᵒᵖ} (f : discIndex ⟶ d) (x : S.obj L),
      IsOuterFace f → (Rotation.emptyPart (frameType 2 2)).Mem
        ((H.app d).app L ((f, x) : ((corep discIndex ⋙ tensorRight S).obj d).obj L))) :
    S ⟶ (idleSquares : SSet.{0}) :=
  SSet.Subcomplex.lift (cellFamily H) fun L ↦ by
    rintro _ ⟨x, rfl⟩ d f
    rw [map_cellFamily]
    refine ⟨fun hf ↦ ?_, ho f x⟩
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hG d) L)
      ((⟨f, hf⟩, x) : (((part (boundary 1 unitIndex)).toDiagram ⋙ tensorRight S).obj d).obj L)
    exact e ▸ ((G.app d).app L _).2

/-- **The standard discs are idle.** -/
def discSquares : discSimplices ⟶ (idleSquares : SSet.{0}) :=
  SSet.Subcomplex.lift discMap fun L ↦ by
    rintro _ ⟨σ, rfl⟩ d f
    have ho : IsOuterFace f → (Rotation.emptyPart (frameType 2 2)).Mem
        (((fieldBord (frameType 2 2)).map f).app L (discMap.app L σ)) := fun h ↦
      h.elim (discRim.bottom f L σ) fun ⟨i, hi⟩ ↦ discRim.side f L σ i hi
    refine ⟨fun hf ↦ ?_, ho⟩
    by_cases ht : IsTopFace f
    · show planeRegular.Mem (discRim.squareValue f σ)
      rw [discRim.squareValue_top ht σ]
      exact ((regularFields.app d).app L (discRim.curveValue f σ)).2
    · intro p hp
      exact ((discRim.total_squareValue hf ht σ).subset hp).elim

/-- **The arcs of discs are their circles.** -/
theorem discSquares_topCut : discSquares ≫ topCut ≫ closedArcs.ι =
    boundaryCircle ≫ forgetColour.app discIndex ≫
      (forgetLast ⋙ fieldBord (frameType 1 1)).map topFace := by
  have e : discSquares ≫ idleFace topFace topFace_mem =
      boundaryCircle ≫ (colouredFields Directions).map topFace ≫
        regularFields.app (Index.mk 1 (cellIndex 1 0)) := by
    refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext ?_
    exact discRim.squareValue_top (f := topFace) (fun _ ↦ rfl) σ
  rw [topCut_ι, ← Category.assoc, e, Category.assoc, Category.assoc, regularFields_levelCut,
    forgetColour.naturality]

/-- **The circles as closed arcs.** -/
def circlesToArcs : circles ⟶ (closedArcs : SSet.{0}) :=
  SSet.Subcomplex.lift ((SSet.Subcomplex.range (boundaryCircle ≫ forgetColour.app discIndex)).ι ≫
    (forgetLast ⋙ fieldBord (frameType 1 1)).map topFace) fun L ↦ by
    rintro _ ⟨⟨_, σ, rfl⟩, rfl⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app discSquares_topCut L) σ) ▸
      ((discSquares ≫ topCut).app L σ).2

/-- The circle of a disc is its arc. -/
theorem toCircles_circlesToArcs : toCircles ≫ circlesToArcs = discSquares ≫ topCut := by
  rw [← cancel_mono closedArcs.ι, Category.assoc, Category.assoc, discSquares_topCut, circlesToArcs,
    SSet.Subcomplex.lift_ι, ← Category.assoc, SSet.Subcomplex.toRange_ι, Category.assoc]

/-- The squares with one minimum have empty bottom and sides. -/
theorem minimumCell_outer {L : SimplexCategoryᵒᵖ} (f : discIndex ⟶ d)
    (x : minimumSquares.obj L) (ho : IsOuterFace f) :
    (Rotation.emptyPart (frameType 2 2)).Mem
      ((minimumCell.app d).app L ((f, x) : ((corep discIndex ⋙ tensorRight _).obj d).obj L)) := by
  have hx : Sites.IsExtremumAt 1 univ (0 : Fin 1) squareSlots
      (x.1 : StructuredFamily (fieldStructure labelType) _ _ L.unop) := x.2
  suffices h : (((fieldBord labelType).map f).app L x.1 :
      StructuredFamily (fieldStructure labelType) _ _ L.unop).family.total = ∅ by
    change (((forgetLabels.app d).app L ((labelledMinimumCell.app d).app L _)) :
      StructuredFamily (fieldStructure (frameType 2 2)) _ _ L.unop).family.total = ∅
    rw [labelledMinimumCell, Local.cellMap]
    exact h
  rw [fieldBord_map_apply]
  refine eq_empty_of_forall_notMem fun p hp ↦ ?_
  obtain ⟨β', hbox, β, -, hp'⟩ := mem_iUnion.1 hp
  have hid : Canon.TopologicalSimplex.map (𝟙 L.unop) p.2 = p.2 := by
    simp [Canon.TopologicalSimplex.map_id]
  rw [hid] at hp'
  have hmem := mem_iUnion.2 ⟨β, hp'⟩
  have hI : ∀ r, p.1.2 r ∈ Ioo
      (((x.1 : StructuredFamily (fieldStructure labelType) _ _ L.unop).family.intervals r).lo
        (vertexMap f r 0) p.2)
      (((x.1 : StructuredFamily (fieldStructure labelType) _ _ L.unop).family.intervals r).hi
        (vertexMap f r (Fin.last _)) p.2) := fun r ↦ by
    have := hbox r
    simp only [IntervalGrid.reindex, IntervalFamily.reindex, timeParam,
      Function.comp_apply] at this
    rw [hid] at this
    exact this
  rcases ho with h | ⟨i, h⟩
  · have h1 := hI 1
    rw [h 0, h (Fin.last _)] at h1
    have hc := hx.isExtremum.isCentre_centre p.2
    have hb := Sites.isBetween_of_not_surjects hc.1 (le_refl (1 : Fin 2)) hc.2
    have := (hb.slot_eq_zero_iff (0 : Fin 2)).1
      (congrArg (fun t ↦ t (0 : Fin 2)) (hx.slot_eq p.2 1))
    linarith [h1.2, hx.isExtremum.centre_time_le hmem]
  · have h0 := hI 0
    rw [h 0, h (Fin.last _)] at h0
    exact hx.isExtremum.notMem_interval_of_mem_total hmem i ⟨h0.1.le, h0.2.le⟩

/-- **The squares with one minimum are idle.** -/
def minimumIdle : minimumSquares ⟶ (idleSquares : SSet.{0}) :=
  idleFamily minimumCell minimumBoundary minimumBoundary_ι minimumCell_outer

/-- The squares lowering the corner of the cap are idle. -/
def capIdle (p : Directions) : (Δ[1] : SSet.{0}) ⟶ (idleSquares : SSet.{0}) :=
  idleFamily (capPath p) (capPathBoundary p) (capPathBoundary_ι p) fun f x ho ↦
    Sites.rotatedFrames.total_cornerPath_eq_empty p ((f, x) :
      ((corep discIndex ⋙ tensorRight (Δ[1] : SSet.{0})).obj _).obj _) ho

/-- **The square of the cap**, the start of the path, as an idle square. -/
def cornerSquare (s : directionSimplices _⦋0⦌) : (idleSquares : SSet.{0}) _⦋0⦌ :=
  (capIdle (Sites.directionPoint s)).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)

/-- It is the value of the cap on the square of the corner. -/
theorem cornerSquare_val (s : directionSimplices _⦋0⦌) (k : corep discIndex ⟶
      (part Local.pairCorner).toDiagram)
    (hk : k ≫ (part Local.pairCorner).ι =
      Local.faceMap Local.cornerVertices (Function.Embedding.refl (Fin 1))) :
    (cornerSquare s).1 = ((k ≫ planeCap s).app discIndex).app (op ⦋0⦌) (𝟙 discIndex) := by
  obtain ⟨k', hk', hstart⟩ := exists_capPath s
  obtain rfl : k' = k := (cancel_mono (part Local.pairCorner).ι).1 (hk'.trans hk.symm)
  exact (cellFamily_app _ _).trans
    (congrArg (fun t : corep discIndex ⟶ fieldBord (frameType 2 2) ↦
      (t.app discIndex).app (op ⦋0⦌) (𝟙 discIndex)) hstart)

/-- **The standard disc and the square of the cap lie in one component of idle squares.** -/
theorem π₀_mk_cornerSquare (s : directionSimplices _⦋0⦌) :
    SSet.π₀.mk (cornerSquare s) = SSet.π₀.mk (discSquares.app (op ⦋0⦌) standardDiscVertex) := by
  let p := Sites.directionPoint s
  have hpath : SSet.π₀.mk (cornerSquare s) =
      SSet.π₀.mk ((capIdle p).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1)) := by
    rw [cornerSquare, ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk]
    refine congrArg (SSet.mapπ₀ (capIdle p))
      (isWeakEquivalence_stdSimplex_one_from.bijective_mapπ₀.1 ?_)
    exact Subsingleton.elim (h := subsingleton_π₀_stdSimplex_zero.{0}) _ _
  have hend : (capIdle p).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) =
      minimumIdle.app (op ⦋0⦌) (capEnd p) := by
    refine Subtype.ext ?_
    have h := congrArg (fun t : corep discIndex ⟶ fieldBord (frameType 2 2) ↦
      (t.app discIndex).app (op ⦋0⦌) (𝟙 discIndex)) (insertParam_capEnd p)
    exact (cellFamily_app _ _).trans (h.symm.trans (cellFamily_app _ _).symm)
  have hdisc : minimumIdle.app (op ⦋0⦌) discExtremum =
      discSquares.app (op ⦋0⦌) standardDiscVertex := by
    refine Subtype.ext ?_
    have h := congrArg (fun t : corep discIndex ⟶ fieldBord (frameType 2 2) ↦
      (t.app discIndex).app (op ⦋0⦌) (𝟙 discIndex)) insertParam_discExtremum
    exact (cellFamily_app _ _).trans
      (h.trans (insertParam_cellMap_app discMap standardDiscVertex))
  rw [hpath, hend, ← hdisc, ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk]
  exact congrArg _ (((Bridge.isWeakEquivalence_iff _).1
    isContractible_minimumSquares).bijective_mapπ₀.1
      (Subsingleton.elim (h := subsingleton_π₀_stdSimplex_zero.{0}) _ _))

end FusionFieldTheory.TwoDim
