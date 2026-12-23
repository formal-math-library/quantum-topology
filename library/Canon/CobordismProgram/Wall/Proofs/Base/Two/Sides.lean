import Canon.CobordismProgram.Wall.Proofs.Base.Cap.SidesHomotopy

/-!
# The sides of the turned cap

Turned towards the wall, the sides of the cap are products of sliced walls, as those of the sheared
cap are, with no shear: their left part lies in the lower part of the regular walls, their right
short edge in the upper part and is the turned start of the upper hemisphere, and the ends of that
edge lie in the overlap.  Theories on the lower part give left sides of universal caps.

## Main definitions

* `CobordismProgram.Walls.turnedCapSides n`: the sides among the regular walls.
* `CobordismProgram.Walls.turnedCapLeft`, `turnedCapEnds`: the left part and the ends.
* `CobordismProgram.Walls.turnedCapEdge n`: the turned right short edge, an element.

## Main results

* `CobordismProgram.Walls.isHomotopic_precomp_turnedCapSides`: they are the boundary of the cap.
* `CobordismProgram.Walls.π₀_mk_cubeSide_turnedCapLeft_mem`: the left sides are idle.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism CobordismLow
open CobordismLow.Local (part part_mono boundary corep Sub.homOfLE pairCorner cornerLeft
  cornerLeft_le cornerSides cornerSides_le cornerBoundary_le)
open CobordismLow.Opens (fieldBord value valueSub)
open CobordismLow.Slices (edgeVertices elementMap)
open CobordismGeneral.Generation (cubeWith cubeWith_mono cubeIndex prefixVertices)
open CobordismGeneral.Slices (forgetLast slicedType)
open CobordismGeneral.Values
open Canon (mapSpace)

noncomputable section

namespace CobordismProgram.Walls

variable {n : ℕ}

/-- **Left of the middle the cut sphere lies in the lower half.** -/
theorem value_map_cutSphere_mem_lower {d : Local.Index (n + 2)}
    (f : Local.Index.mk 1 (cubeCutIndex n) ⟶ d)
    (h : ∀ t, (cutMaps f (Fin.last n) t : ℕ) ≤ 1) :
    (halfSub n (-1)).Mem
      (((forgetLast (n + 1) ⋙ fieldBord (slicedType (n + 1))).map f).app (op ⦋0⦌)
        (cutSphere n)) := by
  rw [map_cutSphere]
  intro p
  obtain ⟨b, hb, he, hbox⟩ := exists_of_mem_total_reindex_sphereEdge p.2
  rw [show value ((sphereEdge n).reindex _ (cutMaps f) (𝟙 _)) p = sphereValue b hb from
    value_sphereEdge (Opens.basePoint (sphereEdge n) _ (cutMaps f) (𝟙 _) p) hb he]
  refine sphereValue_mem_halfTimes hb (by norm_num) ?_
  have h₂ := (hbox (Fin.last n)).2
  change p.1.1.2 (Fin.last n) <
    collarHi 1 (Fin.last n).castSucc (cutMaps f (Fin.last n) (Fin.last _)) at h₂
  rw [he, sphereIncl_snd_last] at h₂
  obtain ⟨i, hi, e⟩ : ∃ i : ℕ, i ≤ 1 ∧
      ((cutMaps f (Fin.last n) (Fin.last _) : Fin _) : ℕ) = i := ⟨_, h _, rfl⟩
  rw [e] at h₂
  interval_cases i <;> norm_num [collarHi] at h₂ <;> linarith

/-- **The left part of the sides of the cap lies in the lower half.** -/
theorem isLowerLeft_capSides : IsLowerLeft (capSides n) :=
  isLowerLeft_vertexSides _ value_map_cutSphere_mem_lower

variable (n) in
/-- The start of the upper hemisphere, in the upper half. -/
def upperStart : ((halfSub n 1).toDiagram.obj (cubeCell n)) _⦋0⦌ :=
  ⟨upperMember (ContinuousMap.const _ 0), value_upperMember_mem _⟩

/-- On the cube of the sides the cut sphere is the start of the upper hemisphere. -/
theorem map_cutSphere_cubeEdge :
    ((forgetLast (n + 1) ⋙ fieldBord (slicedType (n + 1))).map (cubeClip n ≫
        Local.faceHom (prefixVertices n edgeVertices) (Function.Embedding.refl (Fin 1)))).app
        (op ⦋0⦌) (cutSphere n) =
      ((fieldBord (slicedType (n + 1))).map
        (initRead (r := 1) (prefixIndex_edgeIndex_castSucc n))).app (op ⦋0⦌) (upperStart n).1 := by
  obtain ⟨hφ, hx⟩ := initRead_spec (r := 1) (prefixIndex_edgeIndex_castSucc n)
  refine (map_cutSphere _).trans (Eq.trans ?_ (Opens.fieldBord_map_apply _ _).symm)
  refine Eq.trans ?_ (((congrArg (fun σ ↦ StructuredFamily.reindex σ _ _ _)
    (reindex_upperMaps_sphereEdge (n := n)).symm)).trans
      (StructuredFamily.reindex_reindex _ _ _ _ _ _ _)).symm
  congr 1
  · funext γ
    rw [hφ]
    exact congrFun toFun_cubeClip_faceHom γ
  · funext r
    refine OrderHom.ext _ _ (funext fun x ↦ Fin.ext ?_)
    refine (cutMaps_cubeClip _ r x).trans ((prefixMap_prefixVertices n r x).trans ?_)
    exact congrArg₂ (fun a b ↦ a - 1 + b) (len_cubeCutIndex n _) (hx r x).symm

/-- **The right short edge of the sides of the cap lies in the upper half.** -/
theorem isUpperRight_capSides : IsUpperRight (capSides n) :=
  isUpperRight_vertexSides _ (y := upperStart n) map_cutSphere_cubeEdge

/-- The sides of the cap turn. -/
theorem mem_turnableSub_capSides {d : Local.Index (n + 2)} {l : SimplexCategoryᵒᵖ}
    (z : ((part (cubeWith n pairCorner cornerSides)).toDiagram.obj d).obj l) :
    (turnableSub n).Mem (((capSides n).app d).app l z) :=
  vertexSides_mem (turnableSub n) _ (turnableCut n).2 z

variable (n) in
/-- **The turned sides of the cap**, among the regular walls. -/
def turnedCapSides : (part (cubeWith n pairCorner cornerSides)).toDiagram ⟶
    (baseSub (n + 1)).toDiagram :=
  liftForget (capSides n) (turnableSub n) mem_turnableSub_capSides ≫
    Functor.whiskerLeft (forgetLast (n + 1)) (turnWall n) ≫ wallProductBase (n + 1)

/-- The left part of the sides turns, in the lower half. -/
theorem mem_inter_capSides_left {d : Local.Index (n + 2)} {m : SimplexCategoryᵒᵖ}
    (z : ((part (cubeWith n pairCorner cornerLeft)).toDiagram.obj d).obj m) :
    (Local.Sub.inter (halfSub n (-1)) (turnableSub n)).Mem
      (((Sub.homOfLE (part_mono (cubeWith_mono n cornerLeft_le)) ≫ capSides n).app d).app m z) :=
  ⟨isLowerLeft_capSides z, by
    have h := mem_turnableSub_capSides
      (((Sub.homOfLE (part_mono (cubeWith_mono n cornerLeft_le))).app d).app m z)
    rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply]
    exact h⟩

variable (n) in
/-- **The turned left part of the sides**, in the lower part. -/
def turnedCapLeft : (part (cubeWith n pairCorner cornerLeft)).toDiagram ⟶
    (lowerBase n).toDiagram :=
  liftForget (Sub.homOfLE (part_mono (cubeWith_mono n cornerLeft_le)) ≫ capSides n)
      (Local.Sub.inter (halfSub n (-1)) (turnableSub n)) mem_inter_capSides_left ≫
    Functor.whiskerLeft (forgetLast (n + 1)) (turnHalf n (-1)) ≫ lowerProduct n

variable (n) in
/-- The start of the upper hemisphere turns. -/
def turnableStart :
    ((Local.Sub.inter (halfSub n 1) (turnableSub n)).toDiagram.obj (cubeCell n)) _⦋0⦌ :=
  ⟨upperMember (ContinuousMap.const _ 0), value_upperMember_mem _, trivial, fun p ↦ by
    revert p
    rw [← reindex_upperMaps_sphereEdge]
    exact fun p ↦ turnPlace_sphereEdge (Opens.basePoint (sphereEdge n) _ _ _ p)⟩

variable (n) in
/-- **The turned right short edge**, in the sliced walls of the upper half. -/
def turnedCapEdge : ((slicedWallSubOn (InWallHalf (k := n) 1)).toDiagram.obj (cubeCell n)) _⦋0⦌ :=
  ((turnHalf n 1).app (cubeCell n)).app (op ⦋0⦌) (turnableStart n)

/-- The ends of the edge turn, in the overlap. -/
theorem mem_inter_capEnds {d : Local.Index (n + 2)} {m : SimplexCategoryᵒᵖ}
    (z : ((forgetLast (n + 1) ⋙
      (part (boundary 1 (cubeIndex (n + 1)))).toDiagram).obj d).obj m) :
    (Local.Sub.inter (overlapSub n) (turnableSub n)).Mem
      (((cubeEdgeEnds n ≫ Sub.homOfLE (part_mono (cubeWith_mono n cornerLeft_le)) ≫
        capSides n).app d).app m z) :=
  ⟨cubeEdgeEnds_mem_overlapSub isLowerLeft_capSides isUpperRight_capSides z, by
    have h := mem_turnableSub_capSides
      (((Sub.homOfLE (part_mono (cubeWith_mono n cornerLeft_le))).app d).app m
        (((cubeEdgeEnds n).app d).app m z))
    rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
      NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply]
    exact h⟩

variable (n) in
/-- **The turned ends of the edge**, in the overlap. -/
def turnedCapEnds :
    forgetLast (n + 1) ⋙ (part (boundary 1 (cubeIndex (n + 1)))).toDiagram ⟶
      (overlapBase n).toDiagram :=
  liftForget (cubeEdgeEnds n ≫
      Sub.homOfLE (part_mono (cubeWith_mono n cornerLeft_le)) ≫ capSides n)
      (Local.Sub.inter (overlapSub n) (turnableSub n))
      mem_inter_capEnds ≫
    Functor.whiskerLeft (forgetLast (n + 1)) (turnOverlap n) ≫ overlapProduct n

/-- The left part of the turned sides. -/
theorem homOfLE_turnedCapSides :
    Sub.homOfLE (part_mono (cubeWith_mono n cornerLeft_le)) ≫ turnedCapSides n =
      turnedCapLeft n ≫ Sub.homOfLE lowerBase_le_baseSub := by
  rw [turnedCapSides, turnedCapLeft, ← Category.assoc,
    ← liftForget_homOfLE _ _ (Local.Sub.inter_le_right (halfSub n (-1)) (turnableSub n))
      mem_inter_capSides_left, Category.assoc, ← turnHalf_lowerProduct]
  simp only [Category.assoc]

variable (n) in
/-- Turning a half, read among the regular walls. -/
theorem turnHalf_wallProduct :
    (Functor.whiskerLeft (forgetLast (n + 1)) (turnHalf n 1) ≫ wallProduct (InWallHalf 1)) ≫
        Sub.homOfLE (regularClass_le_baseSub (InWallHalf 1)) =
      Functor.whiskerLeft (forgetLast (n + 1))
          (Sub.homOfLE (Local.Sub.inter_le_right (halfSub n 1) (turnableSub n))) ≫
        Functor.whiskerLeft (forgetLast (n + 1)) (turnWall n) ≫ wallProductBase (n + 1) :=
  rfl

/-- On the right short edge the sides are the start of the upper hemisphere, which turns. -/
theorem cubeEdgeFace_liftForget_capSides :
    cubeEdgeFace n ≫ liftForget (capSides n) (turnableSub n) mem_turnableSub_capSides =
      Functor.whiskerLeft (forgetLast (n + 1)) (elementMap (turnableStart n) ≫
        Sub.homOfLE (Local.Sub.inter_le_right (halfSub n 1) (turnableSub n))) := by
  have : Mono (Functor.whiskerLeft (forgetLast (n + 1)) (turnableSub n).ι) :=
    Canon.mono_whiskerLeft (F := forgetLast (n + 1)) (turnableSub n).ι inferInstance
  refine (cancel_mono (Functor.whiskerLeft (forgetLast (n + 1)) (turnableSub n).ι)).1 ?_
  rw [Category.assoc, liftForget_ι, ← Functor.whiskerLeft_comp, Category.assoc,
    CobordismGeneral.Slices.elementMap_comp]
  refine (cubeEdgeFace_vertexSides isEmptyAtEnds_cutSphere (y := upperStart n)
    map_cutSphere_cubeEdge).trans ?_
  rw [CobordismGeneral.Slices.elementMap_comp]
  rfl

/-- The right short edge of the turned sides is the turned edge times the cube. -/
theorem cubeEdgeFace_turnedCapSides :
    cubeEdgeFace n ≫ turnedCapSides n =
      (Functor.whiskerLeft (forgetLast (n + 1)) (elementMap (turnedCapEdge n)) ≫
          wallProduct (InWallHalf 1)) ≫
        Sub.homOfLE (regularClass_le_baseSub (InWallHalf 1)) := by
  have h : elementMap (turnableStart n) ≫ turnHalf n 1 = elementMap (turnedCapEdge n) :=
    CobordismGeneral.Slices.elementMap_comp _ _
  rw [turnedCapSides, ← Category.assoc, cubeEdgeFace_liftForget_capSides, ← h,
    Functor.whiskerLeft_comp, Functor.whiskerLeft_comp, Category.assoc, Category.assoc,
    Category.assoc, ← turnHalf_wallProduct n, Category.assoc]

/-- The ends are those of the left part. -/
theorem cubeEdgeEnds_turnedCapLeft :
    cubeEdgeEnds n ≫ turnedCapLeft n =
      turnedCapEnds n ≫ Sub.homOfLE overlapBase_le_lowerBase := by
  rw [turnedCapLeft, turnedCapEnds, ← Category.assoc,
    ← liftForget_homOfLE _ _ (inter_overlapSub_le n) mem_inter_capEnds, Category.assoc,
    ← turnOverlap_lowerBase]
  simp only [Category.assoc]

/-- The ends are those of the right short edge. -/
theorem turnedCapEnds_homOfLE :
    turnedCapEnds n ≫ Sub.homOfLE overlapBase_le_upperBase =
      Functor.whiskerLeft (forgetLast (n + 1)) (part (boundary 1 (cubeIndex (n + 1)))).ι ≫
        Functor.whiskerLeft (forgetLast (n + 1)) (elementMap (turnedCapEdge n)) ≫
          wallProduct (InWallHalf 1) := by
  have : Mono (Sub.homOfLE (regularClass_le_baseSub (InWallHalf (k := n) 1))) := inferInstance
  refine (cancel_mono (Sub.homOfLE (regularClass_le_baseSub (InWallHalf (k := n) 1)))).1 ?_
  rw [Category.assoc, Category.assoc _ _ (Sub.homOfLE _),
    ← cubeEdgeFace_turnedCapSides]
  ext d l z
  exact Subtype.ext rfl

/-- **The turned sides are the boundary of the cap, up to homotopy.** -/
theorem isHomotopic_precomp_turnedCapSides (n : ℕ) (G : Local.Diagram (n + 1 + 1)) :
    Canon.IsHomotopic
      (mapSpace.precomp (Local.Sub.homOfLE (part_mono cubeSides_le_cubeCornerBoundary) ≫
        capBoundaryBase n) G)
      (mapSpace.precomp (turnedCapSides n) G) := by
  let i := Local.Sub.homOfLE (part_mono (cubeWith_mono n cornerSides_le) :
    part (CobordismGeneral.Generation.cubeWith n pairCorner cornerSides) ≤
      part (CobordismGeneral.Generation.cubeCornerBoundary n))
  have hlift : i ≫ cubeSidesAt (isEmptyAtEnds_turnableCut (n := n)) =
      liftForget (capSides n) (turnableSub n) mem_turnableSub_capSides := by
    have : Mono (Functor.whiskerLeft (forgetLast (n + 1)) (turnableSub n).ι) :=
      Canon.mono_whiskerLeft (F := forgetLast (n + 1)) (turnableSub n).ι inferInstance
    refine (cancel_mono (Functor.whiskerLeft (forgetLast (n + 1)) (turnableSub n).ι)).1 ?_
    rw [Category.assoc, cubeSidesAt_comp, liftForget_ι]
    rfl
  have h := (isHomotopic_precomp_capBoundaryBase_cutSphere n G).postcomp
    (mapSpace.precomp i G)
  rw [← mapSpace.precomp_comp, ← mapSpace.precomp_comp, ← Category.assoc i _ _, hlift] at h
  exact h

/-- **Theories on the lower part have the left sides of universal caps.** -/
theorem π₀_mk_cubeSide_turnedCapLeft_mem
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 2)} (hC : IsSymmetricMonoidalComplete C)
    (hA : HasAdjoints (C.obj (1 : ℕ)))
    (z : (mapSpace (lowerBase n).toDiagram (Local.model C)) _⦋0⦌) :
    SSet.π₀.mk ((mapSpace.precomp
      (cubeSide (cornerLeft_le.trans (cornerSides_le.trans cornerBoundary_le)) n ≫
        turnedCapLeft n) (Local.model C)).app (op ⦋0⦌) z) ∈ leftSideClasses hC := by
  obtain ⟨g₀, hg₀⟩ := exists_lowerSide_bottom (isEmptyAtEnds_cutSphere (n := n))
    isLowerLeft_capSides
  let a := liftForget
    (Sub.homOfLE (part_mono (cubeWith_mono n cornerLeft_le)) ≫ capSides n)
    (Local.Sub.inter (halfSub n (-1)) (turnableSub n)) mem_inter_capSides_left
  let φ := Functor.whiskerLeft (forgetLast (n + 1)) (turnHalf n (-1)) ≫ lowerProduct n
  let g : Local.Index.mk 0 (DimensionTwo.DualPart.cellIndex 1 0) ⟶
    Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0) := (g₀, 𝟙 _)
  have h := π₀_mk_mem_preimage_leftSideClasses_of_bottom hC hA
    (cornerLeft_le.trans (cornerSides_le.trans cornerBoundary_le)) (a ≫ φ) z g₀
    fun h ↦ by
      obtain ⟨w, hw⟩ := hg₀ h
      have hcard : (Bridge.toCanonGamma.obj
          ((lastTwo n).obj (Local.Index.mk 0 (DimensionTwo.DualPart.cellIndex 1 0))).1).card =
            0 :=
        congrArg (fun c ↦ (Bridge.toCanonGamma.obj c).card) (lastTwo_obj_fst n _)
      exact ⟨_, comp_app_apply_of_eq a φ ((lastTwo n).map g) _
        (w := ⟨w.1, w.2, mem_placeSub_of_isEmpty _ hcard⟩)
        (Subtype.ext (congrArg Subtype.val hw :))⟩
  rw [Set.mem_preimage, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, ← mapSpace.precomp_comp] at h
  exact h

end CobordismProgram.Walls
