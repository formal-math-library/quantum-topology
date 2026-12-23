/-
The cut of the top of the boundary of the cap.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.OrientedSlice
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SelectedNullTurn
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SelectedTopEdges

/-!
# The cut circle of the selected boundary

The triangle on the top of the boundary of the cap is cut in curves over two intervals. The theory
of curves there is the top of the selected boundary, the long side is on the nose the arc of the
square of the cap, and the whole lies in the component of the coloured circle without its colours.

## Main definitions

* `FusionFieldTheory.TwoDim.topBordism`, `topArcs`: the triangle and its cut.

## Main results

* `FusionFieldTheory.TwoDim.boundaryTop_eq_topArcs`: the top of the selected boundary.
* `FusionFieldTheory.TwoDim.topArcs_long`: the long side is the arc of the square of the cap.
* `FusionFieldTheory.TwoDim.π₀_mk_topArcs`: **it is a circle up to a path.**
-/

open CategoryTheory Simplicial Opposite Canon.Bordism CobordismLow
open HigherCat hiding cellIndex
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (Index Sub part model)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (Directions directionSimplices forgetLast colouredFrameType cutEdgeIndex
  clipTop circleRead circleVertex capColour circleEdge curveMap OnTop)
open CobordismGeneral.Values (planeCap planeCapBoundary forgetPlane)
open FusionFieldTheory.RotationSphere (regularFields exists_capPath discIndex)
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.TwoDim

set_option backward.isDefEq.respectTransparency false

/-- The face of the triangle on the top. -/
abbrev topPairFace : Index.mk 1 Local.pairIndex ⟶ Index.mk 1 (cellIndex 2 0) :=
  pairFace (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)

/-- **The triangle on the top of the boundary of the cap.** -/
def topBordism (s : directionSimplices _⦋0⦌) :
    (planeRegular.toDiagram.obj (Index.mk 1 (cellIndex 2 0))) _⦋0⦌ :=
  ((planeCapBoundary s).app (Index.mk 1 (cellIndex 2 0))).app (op ⦋0⦌)
    ⟨topPairFace, pairFace_mem_cornerBoundary (by decide) (by decide) (Or.inr (by decide))
      (Or.inr (Or.inl (by decide)))⟩

/-- **Its cut.** -/
def topArcs (s : directionSimplices _⦋0⦌) :
    ((forgetLast ⋙ fieldBord (frameType 1 1)).obj (Index.mk 1 (cellIndex 2 0))) _⦋0⦌ :=
  (levelCut 2).app (op ⦋0⦌) (topBordism s)

/-- The reading of the circle as a triangle of rows. -/
def circleTop :
    DimensionOne.Index.mk 1 2 ⟶ forgetLast.obj (Index.mk 1 (cellIndex 2 0)) :=
  circleRead ≫ forgetLast.map (clipTop ≫ topPairFace)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌}
  {g : planeRegular.toDiagram ⟶ model C}
  (hcut : planeInclusion ≫ g =
    Functor.whiskerLeft forgetLast planeSlice ≫ RotationSphere.forgetColour ≫ strictHom u)
  (s : directionSimplices _⦋0⦌)

include hcut in
/-- **The top of the selected boundary** is the value of the theory of curves at the cut. -/
theorem boundaryTop_eq_topArcs :
    boundaryTop ((mapSpace.precomp (planeCapBoundary s) (model C)).app (op ⦋0⦌)
        (mapSpace.ofHom g)) =
      ((strictHom u).app (Index.mk 1 (cellIndex 2 0))).app (op ⦋0⦌) (topArcs s) := by
  rw [mapSpace.precomp_ofHom, boundaryTop, cellValue_ofHom]
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (app_eq_levelCut_comp hcut 2) (op ⦋0⦌)) (topBordism s)

/-- **The long side is the arc of the square of the cap.** -/
theorem topArcs_long :
    (topCut.app (op ⦋0⦌) (cornerSquare s)).1 =
      ((forgetLast ⋙ fieldBord (frameType 1 1)).map (Local.vertexIndex 1
        ((cellIndexFunctor 1 2).map ((SimplexCategory.δ (1 : Fin 3), 𝟙 ⦋0⦌) :
          ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋2⦌, ⦋0⦌))))).app (op ⦋0⦌)
            (topArcs s) := by
  let θ := Local.vertexIndex 1 ((cellIndexFunctor 1 2).map ((SimplexCategory.δ (1 : Fin 3), 𝟙 ⦋0⦌) :
    ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋2⦌, ⦋0⦌)))
  obtain ⟨k, hk, -⟩ := exists_capPath s
  have hn := ConcreteCategory.congr_hom
    (NatTrans.congr_app (levelCut_naturality θ) (op ⦋0⦌)) (topBordism s)
  refine Eq.trans ?_ hn
  change (levelCut 1).app (op ⦋0⦌) ((idleFace topFace topFace_mem).app (op ⦋0⦌) (cornerSquare s)) =
    (levelCut 1).app (op ⦋0⦌) ((planeRegular.toDiagram.map θ).app (op ⦋0⦌) (topBordism s))
  refine congrArg _ (Subtype.ext ?_)
  change ((fieldBord (frameType 2 2)).map topFace).app (op ⦋0⦌) (cornerSquare s).1 =
    ((fieldBord (frameType 2 2)).map θ).app (op ⦋0⦌)
      (((planeCapBoundary s ≫ planeRegular.ι).app _).app (op ⦋0⦌) _)
  rw [cornerSquare_val s k hk, CobordismGeneral.Values.planeCapBoundary_ι,
    ← NatTrans.comp_app_apply, ← (k ≫ planeCap s).naturality,
    ← NatTrans.comp_app_apply _ ((fieldBord (frameType 2 2)).map θ),
    ← (Sub.homOfLE (Local.part_mono Local.cornerBoundary_le) ≫ planeCap s).naturality]
  refine congrArg (((planeCap s).app (Index.mk 1 (cellIndex 1 0))).app (op ⦋0⦌))
    (Subtype.ext (Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (NatTrans.congr_app hk (Index.mk 1 (cellIndex 1 0))) (op ⦋0⦌))
        (topFace : ((Local.corep discIndex).obj (Index.mk 1 (cellIndex 1 0))) _⦋0⦌)).trans ?_)))
  · exact congrArg (fun t ↦ ((k.app (Index.mk 1 (cellIndex 1 0))).app (op ⦋0⦌) t).1)
      (Category.id_comp _)
  · change Local.faceHom Local.cornerVertices (Function.Embedding.refl (Fin 1)) ≫ topFace =
      topPairFace ≫ θ
    rw [Local.faceHom_refl Local.cornerVertices
      (fun i ↦ SimplexCategory.Hom.mk (Local.cornerVertices i).toOrderHom) fun _ _ ↦ rfl]
    refine (Local.vertexIndex_comp 1 _ _).trans
      (Eq.trans (congrArg (Local.vertexIndex 1) (funext fun i ↦ ?_))
        (Local.vertexIndex_comp 1 _ _).symm)
    fin_cases i <;> refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ ?_)) <;>
      fin_cases j <;> rfl

/-- The sides given by a vertex read at a face on the top. -/
theorem plainSides_app_of_onTop {F : Local.Diagram 2}
    (x : (F.obj (Index.mk 1 cutEdgeIndex)) _⦋0⦌)
    (hx : ∀ e, (F.map (CobordismLow.Slices.constEnd e)).app _ x =
      (F.map (CobordismLow.Slices.dropLabel cutEdgeIndex ≫ CobordismLow.Slices.constEnd e)).app _ x)
    {d : Index 2} (z : ((part Local.cornerBoundary).toDiagram.obj d) _⦋0⦌)
    (hz : OnTop (z.1 : Index.mk 1 Local.pairIndex ⟶ d)) :
    ((CobordismLow.Slices.plainSides x hx).app d).app (op ⦋0⦌) z =
      (F.map (clipTop ≫ z.1)).app (op ⦋0⦌) x := by
  refine (CobordismLow.Slices.sidesAt_app x _ _ hx z).trans ?_
  rw [CobordismLow.Slices.sidesValue, if_pos hz, SSet.const_comp, SSet.const_app_vertex]

/-- **The cut is the coloured circle without its colours, up to a path.** -/
theorem π₀_mk_topArcs :
    SSet.π₀.mk (topArcs s) = SSet.π₀.mk (((fieldBord (frameType 1 1)).map circleTop).app (op ⦋0⦌)
      (((Extension.forgetColour Directions).app _).app (op ⦋0⦌) (circleVertex capColour))) := by
  have h := ((CobordismLow.Slices.isHomotopic_precomp_cornerCapBoundary s
    planeRegular.toDiagram).π₀_mk_eq (mapSpace.ofHom forgetPlane))
  rw [mapSpace.precomp_ofHom, mapSpace.precomp_ofHom] at h
  have h₂ := π₀_mk_cellValue_eq (α := SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide)
      (by decide)) (β := SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
    (h := pairFace_mem_cornerBoundary (by decide) (by decide) (Or.inr (by decide))
      (Or.inr (Or.inl (by decide)))) h
  rw [cellValue_ofHom, cellValue_ofHom, Category.assoc, curveMap_forgetPlane] at h₂
  have h₃ := congrArg (SSet.mapπ₀ (levelCut 2)) h₂
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h₃
  refine h₃.trans (congrArg SSet.π₀.mk ?_)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (regularFields_levelCut 2) (op ⦋0⦌))
    _).trans ?_
  have htop : OnTop (topPairFace : Index.mk 1 Local.pairIndex ⟶ Index.mk 1 (cellIndex 2 0)) :=
    fun _ ↦ rfl
  have key := plainSides_app_of_onTop circleEdge CobordismLow.Slices.map_constEnd_circleEdge
    (d := Index.mk 1 (cellIndex 2 0))
    ⟨topPairFace, pairFace_mem_cornerBoundary (by decide) (by decide) (Or.inr (by decide))
      (Or.inr (Or.inl (by decide)))⟩ htop
  refine (congrArg ((RotationSphere.forgetColour.app (Index.mk 1 (cellIndex 2 0))).app (op ⦋0⦌)).hom
    key).trans ?_
  let η := Extension.forgetColour Directions
  let f := forgetLast.map (clipTop ≫ topPairFace)
  refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app
    (η.naturality (circleRead ≫ f)) (op ⦋0⦌)) (circleVertex capColour)))
  rw [(fieldBord (colouredFrameType Directions)).map_comp]
  rfl

end FusionFieldTheory.TwoDim
