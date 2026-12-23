import Canon.CobordismProgram.Wall.Proofs.Base.Cap.Transfer
import Canon.CobordismProgram.Wall.Proofs.Base.Cover

/-!
# The sides of the turned sheared cap

Turned towards the wall, the sides of the sheared cap are products of sliced walls: their left
part lies in the lower part of the regular walls, their right short edge in the upper part and the
ends of that edge in the overlap.  Theories on the lower part give left sides of universal caps.

## Main definitions

* `CobordismProgram.Walls.turnedSides j`: the sides among the regular walls.
* `CobordismProgram.Walls.turnedLeftSide`, `turnedRightSide`, `turnedRightEnds`: their parts.

## Main results

* `CobordismProgram.Walls.π₀_mk_cubeSide_turnedLeftSide_mem`: the left sides are idle.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism CobordismLow
open CobordismLow.Local (part part_mono boundary corep Sub.homOfLE pairCorner cornerLeft
  cornerLeft_le cornerSides cornerSides_le cornerBoundary_le)
open CobordismLow.Opens (fieldBord)
open CobordismGeneral.Generation (cubeWith cubeWith_mono cubeIndex)
open CobordismGeneral.Slices (forgetLast slicedType)
open CobordismGeneral.Values
open Canon (mapSpace)

noncomputable section

namespace CobordismProgram.Walls

/-- **Products of sliced walls, among the regular walls.** -/
abbrev wallProductBase (k : ℕ) :
    forgetLast k ⋙ (slicedWallSub k).toDiagram ⟶ (baseSub k).toDiagram :=
  wallProduct (fun _ _ ↦ True) ≫ Sub.homOfLE (regularClass_le_baseSub _)

/-- Lifts to a smaller subdiagram, included into a larger one, are lifts to that one. -/
theorem liftForget_homOfLE {N : ℕ} {W W' : Local.Diagram (N + 1)} {F : Local.Diagram N}
    (e : W' ⟶ W) (g : W ⟶ forgetLast N ⋙ F) {s t : Local.Sub F} (hst : s ≤ t)
    (hs : ∀ {d : Local.Index (N + 1)} {l : SimplexCategoryᵒᵖ} (z : (W'.obj d).obj l),
      s.Mem (((e ≫ g).app d).app l z))
    (ht : ∀ {d : Local.Index (N + 1)} {l : SimplexCategoryᵒᵖ} (z : (W.obj d).obj l),
      t.Mem ((g.app d).app l z)) :
    liftForget (e ≫ g) s hs ≫ Functor.whiskerLeft (forgetLast N) (Sub.homOfLE hst) =
      e ≫ liftForget g t ht :=
  rfl

/-- Turning the lower half, read among the regular walls. -/
theorem turnHalf_lowerProduct (k : ℕ) :
    (Functor.whiskerLeft (forgetLast (k + 1)) (turnHalf k (-1)) ≫ lowerProduct k) ≫
        Sub.homOfLE lowerBase_le_baseSub =
      Functor.whiskerLeft (forgetLast (k + 1))
          (Sub.homOfLE (Local.Sub.inter_le_right (halfSub k (-1)) (turnableSub k))) ≫
        Functor.whiskerLeft (forgetLast (k + 1)) (turnWall k) ≫ wallProductBase (k + 1) :=
  rfl

/-- The overlap turns within the lower half. -/
theorem inter_overlapSub_le (k : ℕ) :
    Local.Sub.inter (overlapSub k) (turnableSub k) ≤
      Local.Sub.inter (halfSub k (-1)) (turnableSub k) :=
  fun _ _ ρ h ↦ ⟨overlapSub_le ρ h.1, h.2⟩

/-- Turning the overlap, read in the lower part. -/
theorem turnOverlap_lowerBase (k : ℕ) :
    (Functor.whiskerLeft (forgetLast (k + 1)) (turnOverlap k) ≫ overlapProduct k) ≫
        Sub.homOfLE overlapBase_le_lowerBase =
      Functor.whiskerLeft (forgetLast (k + 1)) (Sub.homOfLE (inter_overlapSub_le k)) ≫
        Functor.whiskerLeft (forgetLast (k + 1)) (turnHalf k (-1)) ≫ lowerProduct k :=
  rfl

/-- Turning the upper half, read among the regular walls. -/
theorem turnHalf_upperProduct (k : ℕ) :
    (Functor.whiskerLeft (forgetLast (k + 1)) (turnHalf k 1) ≫ wallProduct (InWallHalf 1)) ≫
        Sub.homOfLE (regularClass_le_baseSub (InWallHalf 1)) =
      Functor.whiskerLeft (forgetLast (k + 1))
          (Sub.homOfLE (Local.Sub.inter_le_right (halfSub k 1) (turnableSub k))) ≫
        Functor.whiskerLeft (forgetLast (k + 1)) (turnWall k) ≫ wallProductBase (k + 1) :=
  rfl

variable {j : ℕ}

variable (j) in
/-- **The turned sides of the sheared cap**, among the regular walls. -/
def turnedSides : (part (cubeWith (j + 1) pairCorner cornerSides)).toDiagram ⟶
    (baseSub (j + 1 + 1)).toDiagram :=
  liftForget (shearedSides j) (turnableSub (j + 1)) mem_turnableSub_shearedSides ≫
    Functor.whiskerLeft (forgetLast (j + 2)) (turnWall (j + 1)) ≫ wallProductBase (j + 1 + 1)

/-- The left part of the sheared sides turns, in the lower half. -/
theorem mem_inter_shearedSides_left {d : Local.Index (j + 3)} {m : SimplexCategoryᵒᵖ}
    (z : ((part (cubeWith (j + 1) pairCorner cornerLeft)).toDiagram.obj d).obj m) :
    (Local.Sub.inter (halfSub (j + 1) (-1)) (turnableSub (j + 1))).Mem
      (((Sub.homOfLE (part_mono (cubeWith_mono (j + 1) cornerLeft_le)) ≫ shearedSides j).app d).app
        m z) :=
  ⟨isLowerLeft_shearedSides z, by
    have h := mem_turnableSub_shearedSides
      (((Sub.homOfLE (part_mono (cubeWith_mono (j + 1) cornerLeft_le))).app d).app m z)
    rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply]
    exact h⟩

/-- The right short edge of the sheared sides turns, in the upper half. -/
theorem mem_inter_shearedSides_right {d : Local.Index (j + 3)} {m : SimplexCategoryᵒᵖ}
    (z : ((forgetLast (j + 2) ⋙ corep (Local.Index.mk 1 (cubeIndex (j + 2)))).obj d).obj m) :
    (Local.Sub.inter (halfSub (j + 1) 1) (turnableSub (j + 1))).Mem
      (((cubeEdgeFace (j + 1) ≫ shearedSides j).app d).app m z) :=
  ⟨isUpperRight_shearedSides z, by
    have h := mem_turnableSub_shearedSides (((cubeEdgeFace (j + 1)).app d).app m z)
    rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply]
    exact h⟩

/-- The ends of that edge turn, in the overlap. -/
theorem mem_inter_shearedEnds {d : Local.Index (j + 3)} {m : SimplexCategoryᵒᵖ}
    (z : ((forgetLast (j + 2) ⋙
      (part (boundary 1 (cubeIndex (j + 2)))).toDiagram).obj d).obj m) :
    (Local.Sub.inter (overlapSub (j + 1)) (turnableSub (j + 1))).Mem
      (((cubeEdgeEnds (j + 1) ≫ Sub.homOfLE (part_mono (cubeWith_mono (j + 1) cornerLeft_le)) ≫
        shearedSides j).app d).app m z) :=
  ⟨cubeEdgeEnds_mem_overlapSub isLowerLeft_shearedSides isUpperRight_shearedSides z, by
    have h := mem_turnableSub_shearedSides
      (((Sub.homOfLE (part_mono (cubeWith_mono (j + 1) cornerLeft_le))).app d).app m
        (((cubeEdgeEnds (j + 1)).app d).app m z))
    rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
      NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply]
    exact h⟩

variable (j) in
/-- **The turned left part of the sides**, in the lower part. -/
def turnedLeftSide : (part (cubeWith (j + 1) pairCorner cornerLeft)).toDiagram ⟶
    (lowerBase (j + 1)).toDiagram :=
  liftForget (Sub.homOfLE (part_mono (cubeWith_mono (j + 1) cornerLeft_le)) ≫ shearedSides j)
      (Local.Sub.inter (halfSub (j + 1) (-1)) (turnableSub (j + 1)))
      mem_inter_shearedSides_left ≫
    Functor.whiskerLeft (forgetLast (j + 2)) (turnHalf (j + 1) (-1)) ≫ lowerProduct (j + 1)

variable (j) in
/-- **The turned right short edge times the cube**, in the upper part. -/
def turnedRightSide : forgetLast (j + 2) ⋙ corep (Local.Index.mk 1 (cubeIndex (j + 2))) ⟶
    (upperBase (j + 1)).toDiagram :=
  liftForget (cubeEdgeFace (j + 1) ≫ shearedSides j)
      (Local.Sub.inter (halfSub (j + 1) 1) (turnableSub (j + 1)))
      mem_inter_shearedSides_right ≫
    Functor.whiskerLeft (forgetLast (j + 2)) (turnHalf (j + 1) 1) ≫ wallProduct (InWallHalf 1)

variable (j) in
/-- **The turned ends of that edge**, in the overlap. -/
def turnedRightEnds :
    forgetLast (j + 2) ⋙ (part (boundary 1 (cubeIndex (j + 2)))).toDiagram ⟶
      (overlapBase (j + 1)).toDiagram :=
  liftForget (cubeEdgeEnds (j + 1) ≫
      Sub.homOfLE (part_mono (cubeWith_mono (j + 1) cornerLeft_le)) ≫ shearedSides j)
      (Local.Sub.inter (overlapSub (j + 1)) (turnableSub (j + 1)))
      mem_inter_shearedEnds ≫
    Functor.whiskerLeft (forgetLast (j + 2)) (turnOverlap (j + 1)) ≫ overlapProduct (j + 1)

/-- The left part of the turned sides. -/
theorem homOfLE_turnedSides :
    Sub.homOfLE (part_mono (cubeWith_mono (j + 1) cornerLeft_le)) ≫ turnedSides j =
      turnedLeftSide j ≫ Sub.homOfLE lowerBase_le_baseSub := by
  rw [turnedSides, turnedLeftSide, ← Category.assoc,
    ← liftForget_homOfLE _ _ (Local.Sub.inter_le_right (halfSub (j + 1) (-1)) (turnableSub (j + 1)))
      mem_inter_shearedSides_left, Category.assoc, ← turnHalf_lowerProduct]
  simp only [Category.assoc]

/-- The right short edge of the turned sides. -/
theorem cubeEdgeFace_turnedSides :
    cubeEdgeFace (j + 1) ≫ turnedSides j =
      turnedRightSide j ≫ Sub.homOfLE (regularClass_le_baseSub (InWallHalf 1)) := by
  rw [turnedSides, turnedRightSide, ← Category.assoc,
    ← liftForget_homOfLE _ _ (Local.Sub.inter_le_right (halfSub (j + 1) 1) (turnableSub (j + 1)))
      mem_inter_shearedSides_right,
    Category.assoc, ← turnHalf_upperProduct]
  simp only [Category.assoc]

/-- The ends are those of the left part. -/
theorem cubeEdgeEnds_turnedLeftSide :
    cubeEdgeEnds (j + 1) ≫ turnedLeftSide j =
      turnedRightEnds j ≫ Sub.homOfLE overlapBase_le_lowerBase := by
  rw [turnedLeftSide, turnedRightEnds, ← Category.assoc,
    ← liftForget_homOfLE _ _ (inter_overlapSub_le (j + 1))
      mem_inter_shearedEnds, Category.assoc, ← turnOverlap_lowerBase]
  simp only [Category.assoc]

/-- The ends are those of the right short edge. -/
theorem turnedRightEnds_homOfLE :
    turnedRightEnds j ≫ Sub.homOfLE overlapBase_le_upperBase =
      Functor.whiskerLeft (forgetLast (j + 2)) (part (boundary 1 (cubeIndex (j + 2)))).ι ≫
        turnedRightSide j := by
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun m ↦
    ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_)
  have e := congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (rightSideEnds_rightSide (isLowerLeft_shearedSides (j := j)) isUpperRight_shearedSides) d) m) z)
  exact congrArg (fun σ ↦ ((Functor.whiskerLeft (forgetLast (j + 1 + 1)) (turnSliced (j + 1)) ≫
    CobordismGeneral.Slices.suspension ≫
      (CobordismGeneral.Assembly.framesIso (j + 1 + 1 + 1)).hom).app d).app m σ) e

/-- A bordism without labels has no point, so lies in every class of places and values. -/
theorem mem_placeSub_of_isEmpty {N : ℕ} {D : FieldType N} {P : Ambient N × D.Value → Prop}
    {d : Local.Index N} {L : SimplexCategoryᵒᵖ} (σ : ((fieldBord D).obj d).obj L)
    (h : (Bridge.toCanonGamma.obj d.1).card = 0) :
    (placeSub D isShapeProperty_true P).Mem σ :=
  ⟨trivial, fun p ↦ (Fin.cast h (mem_iUnion.1 p.2).choose).elim0⟩

/-- A value read along a map of indices stays one after a map of diagrams. -/
theorem comp_app_apply_of_eq {N : ℕ} {W F F' : Local.Diagram N} (a : W ⟶ F) (φ : F ⟶ F')
    {d d' : Local.Index N} (g : d ⟶ d') {L : SimplexCategoryᵒᵖ} (z : (W.obj d').obj L)
    {w : (F.obj d).obj L} (hw : (a.app d').app L z = (F.map g).app L w) :
    ((a ≫ φ).app d').app L z = (F'.map g).app L ((φ.app d).app L w) :=
  (congrArg ((φ.app d').app L) hw).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality g) L) w)

/-- **Theories on the lower part have the left sides of universal caps.** -/
theorem π₀_mk_cubeSide_turnedLeftSide_mem
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)} (hC : IsSymmetricMonoidalComplete C)
    (hA : HasAdjoints (C.obj (1 : ℕ)))
    (z : (mapSpace (lowerBase (j + 1)).toDiagram (Local.model C)) _⦋0⦌) :
    SSet.π₀.mk ((mapSpace.precomp
      (cubeSide (cornerLeft_le.trans (cornerSides_le.trans cornerBoundary_le)) (j + 1) ≫
        turnedLeftSide j) (Local.model C)).app (op ⦋0⦌) z) ∈ leftSideClasses hC := by
  obtain ⟨g₀, hg₀⟩ := exists_lowerSide_bottom (isEmptyAtEnds_shearedVertex (j := j))
    isLowerLeft_shearedSides
  let a := liftForget
    (Sub.homOfLE (part_mono (cubeWith_mono (j + 1) cornerLeft_le)) ≫ shearedSides j)
    (Local.Sub.inter (halfSub (j + 1) (-1)) (turnableSub (j + 1))) mem_inter_shearedSides_left
  let φ := Functor.whiskerLeft (forgetLast (j + 2)) (turnHalf (j + 1) (-1)) ≫ lowerProduct (j + 1)
  let g : Local.Index.mk 0 (DimensionTwo.DualPart.cellIndex 1 0) ⟶
    Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0) := (g₀, 𝟙 _)
  have h := π₀_mk_mem_preimage_leftSideClasses_of_bottom hC hA
    (cornerLeft_le.trans (cornerSides_le.trans cornerBoundary_le)) (a ≫ φ) z g₀
    fun h ↦ by
      obtain ⟨w, hw⟩ := hg₀ h
      have hcard : (Bridge.toCanonGamma.obj
          ((lastTwo (j + 1)).obj (Local.Index.mk 0 (DimensionTwo.DualPart.cellIndex 1 0))).1).card =
            0 :=
        congrArg (fun c ↦ (Bridge.toCanonGamma.obj c).card) (lastTwo_obj_fst (j + 1) _)
      exact ⟨_, comp_app_apply_of_eq a φ ((lastTwo (j + 1)).map g) _
        (w := ⟨w.1, w.2, mem_placeSub_of_isEmpty _ hcard⟩)
        (Subtype.ext (congrArg Subtype.val hw :))⟩
  rw [Set.mem_preimage, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, ← mapSpace.precomp_comp] at h
  exact h

end CobordismProgram.Walls
