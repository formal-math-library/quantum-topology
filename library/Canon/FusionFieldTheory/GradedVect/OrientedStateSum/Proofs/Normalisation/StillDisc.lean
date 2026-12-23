/-
Squares over the value of an oriented theory at the standard disc have still sides.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.SelectedSlabSquare
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Complete
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.StillSurfaces
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.StillSquares
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.DiscSplit
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.HalfSquares
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SelectedNullTurn

/-!
# The disc half is still

An oriented theory which forgets to a framed one has at the standard disc the idle square of the
framed theory at the cap, as the disc is in the component of the minimum and the minimum is the
cap at the positive sign.  So when that idle square is a square with a still side, so is every
square over the value at the standard disc.  A surface of length one over such a value so has a
still first vertex.

## Main results

* `FusionFieldTheory.Normalisation.hasStillSide_of_discValue`: **squares over the disc are still.**
* `FusionFieldTheory.Normalisation.exists_π₀_mk_point_of_discValue`: **surfaces over the disc
  have a still first vertex.**
* `FusionFieldTheory.Normalisation.exists_π₀_mk_point_of_strictify`: the same for a surface whose
  line is that of a cell with a value at the disc.
* `FusionFieldTheory.Normalisation.exists_π₀_mk_point_of_naturalSurfaces`: **the disc half of a
  natural surface is still.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord Canon.Bordism
open HigherCat hiding cellIndex pairIndex mapSpace
open CobordismLow.DimensionTwo.DualPart (cellIndex squareFace)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Local (Index)
open CobordismGeneral.Values (planeVertex)
open FusionFieldTheory.Codiagonal (pairIndex)
open FusionFieldTheory.Extension (Signs frameAt)
open FusionFieldTheory.TwoDim (idleValue cornerSquare fromFieldModel)
open FusionFieldTheory.Colour (pairCell modelSquare)
open FusionFieldTheory.CosliceTwo (familyObj HasStillSide levels lineLevel lineHom lengthCells
  lineCell)
open HigherCat.NUpleSimplicialSpace (loopIndexMap relHom)

noncomputable section

namespace FusionFieldTheory.Normalisation

/-- The index of squares is that of pairs. -/
theorem isIso_pairCell : IsIso (pairCell 1 1) :=
  ⟨⟨fun i ↦ match i with
      | (0 : Fin 2) => (𝟙 ⦋1⦌ : _)
      | (1 : Fin 2) => (𝟙 ⦋1⦌ : _),
    funext fun i ↦ by fin_cases i <;> exact Category.id_comp (𝟙 ⦋1⦌),
    funext fun i ↦ by fin_cases i <;> exact Category.id_comp (𝟙 ⦋1⦌)⟩⟩

variable {T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)}

/-- **Squares over the value at the standard disc have still sides**, when the oriented theory
forgets to a framed theory whose idle square at the cap is a square with a still side. -/
theorem hasStillSide_of_discValue (hC : IsSymmetricMonoidalComplete (familyObj T))
    (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj (familyObj T))) _⦋0⦌)
    (ψ : (coherentNat (fieldBord (frameType 2 2)) (Functor.uncurry.obj (familyObj T))) _⦋0⦌)
    (hW : SSet.π₀.mk ((fromFieldModel (familyObj T)).app (op ⦋0⦌)
        ((coherentNat.precomp (frameAt (QuotientGroup.mk 1 : Signs 2)) _).app (op ⦋0⦌) W)) =
      SSet.π₀.mk ((fromFieldModel (familyObj T)).app (op ⦋0⦌) ψ))
    (hy : ∃ y : (((familyObj T).obj (1 : ℕ)).obj (op (pairIndex ⦋1⦌ ⦋1⦌))) _⦋0⦌,
      HasStillSide y ∧
        SSet.π₀.mk ((idleValue (strictHom ψ)).app (op ⦋0⦌) (cornerSquare planeVertex)) =
          SSet.π₀.mk ((modelSquare (familyObj T)).app (op ⦋0⦌) y))
    (x : (((familyObj T).obj (1 : ℕ)).obj (op (pairIndex ⦋1⦌ ⦋1⦌))) _⦋0⦌)
    (hx : SSet.π₀.mk (X := ((((familyObj T).obj (1 : ℕ)).cells 1).obj (op ⦋1⦌)).obj (op ⦋1⦌))
        ((((familyObj T).obj (1 : ℕ)).map (pairCell 1 1).op).app (op ⦋0⦌) x) =
      SSet.π₀.mk (Handles.discValue W orientedDisc)) :
    HasStillSide x := by
  obtain ⟨y, hys, hy⟩ := hy
  let C := familyObj T
  let d := Index.mk 1 (cellIndex 1 1)
  let q := ((fieldBord (frameType 2 2)).map (squareFace (𝟙 ⦋1⦌) (𝟙 ⦋1⦌))).app (op ⦋0⦌)
    (cornerSquare planeVertex).1
  have hk : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d) :=
    fun d ↦ (hC.2 d.1).2.1 d.2.unop
  have h₀ : SSet.π₀.mk ((coherentNat.precomp (frameAt (QuotientGroup.mk 1 : Signs 2)) _).app
      (op ⦋0⦌) W) = SSet.π₀.mk ψ :=
    (TwoDim.isWeakEquivalence_fromFieldModel C hC).bijective_mapπ₀.1
      ((SSet.mapπ₀_mk _ _).trans (hW.trans (SSet.mapπ₀_mk _ _).symm))
  have hq : SSet.π₀.mk ((coherentNat.evalAt (G := Functor.uncurry.obj C) d
        (((frameAt (QuotientGroup.mk 1 : Signs 2)).app d).app (op ⦋0⦌) q)).app (op ⦋0⦌) W) =
      SSet.π₀.mk ((coherentNat.evalAt (G := Functor.uncurry.obj C) d q).app (op ⦋0⦌) ψ) :=
    (congrArg (fun t ↦ SSet.π₀.mk (t.app (op ⦋0⦌) W)) (coherentNat.precomp_evalAt
      (frameAt (QuotientGroup.mk 1 : Signs 2)) d q)).symm.trans
        ((congrArg SSet.π₀.mk (NatTrans.comp_app_apply _ _ _ _)).trans
          (Bridge.π₀_mk_app_eq (coherentNat.evalAt (G := Functor.uncurry.obj C) d q) h₀))
  have key : SSet.π₀.mk ((((Handles.toModelCells C).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
      (Handles.discValue W orientedDisc)) = SSet.π₀.mk ((modelSquare C).app (op ⦋0⦌) y) :=
    (Handles.π₀_mk_toModelCells_discValue hC W orientedDisc).trans
      ((Bridge.π₀_mk_app_eq ((strictHom W).app d) π₀_mk_squareMember_orientedDisc).trans
        ((congrArg (fun z ↦ SSet.π₀.mk (((strictHom W).app d).app (op ⦋0⦌) z))
          Extension.minimumMember_eq_idleMember).trans
        ((π₀_mk_strictHom_app hk W d _).trans ((Bridge.π₀_mk_app_eq
          ((Canon.InjectiveReplacement.unit (Functor.uncurry.obj C)).app d) hq).trans
          ((π₀_mk_strictHom_app hk ψ d q).symm.trans hy)))))
  have hxy : SSet.π₀.mk (((C.obj (1 : ℕ)).map (pairCell 1 1).op).app (op ⦋0⦌) x) =
      SSet.π₀.mk (((C.obj (1 : ℕ)).map (pairCell 1 1).op).app (op ⦋0⦌) y) := by
    refine
      (Extension.isWeakEquivalence_toModel (C := C) (1 : ℕ) (op (cellIndex 1 1))).bijective_mapπ₀.1
      ((SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm))
    exact ((Bridge.π₀_mk_app_eq (((Handles.toModelCells C).app (op ⦋1⦌)).app (op ⦋1⦌)) hx).trans
      key).trans rfl
  have := isIso_pairCell
  exact hys.of_π₀_eq ((isWeakEquivalence_of_isIso ((C.obj (1 : ℕ)).map (pairCell 1 1).op)
    ).bijective_mapπ₀.1 ((SSet.mapπ₀_mk _ _).trans (hxy.trans (SSet.mapπ₀_mk _ _).symm))).symm

/-- A theory has at a cell of length one the value of an oriented theory at the standard disc. -/
abbrev HasDiscValue {P C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}
    (R : (symmMonoidalFun P C).Obj) (q : (CosliceTwo.lengthCells P ⦋1⦌) _⦋0⦌)
    (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj C)) _⦋0⦌) : Prop :=
  SSet.π₀.mk (((Dualizable.placeInv (C.obj (1 : ℕ)) (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
      ((symmMonoidalFun.evalAt C
        (op (NUpleSimplicialSpace.loopIndex 1 (n := 1) (CosliceTwo.lineLevel ⦋1⦌))) q).app
          (op ⦋0⦌) R)) = SSet.π₀.mk (Handles.discValue W orientedDisc)

/-- A line over the line of a cell with a value at the disc has this value as square. -/
theorem π₀_mk_lineSquare_of_hasDiscValue {P C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}
    {R : (symmMonoidalFun P C).Obj} {q : (CosliceTwo.lengthCells P ⦋1⦌) _⦋0⦌}
    {W : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj C)) _⦋0⦌}
    (hq : closedCells.HasUnitFaces 1 (n := 1) P (CosliceTwo.lineLevel ⦋1⦌) q)
    (y : ((NUpleSimplicialSpace.relHom (CosliceTwo.gammaUnit C)).obj
      (op (CosliceTwo.lineLevel ⦋1⦌))) _⦋0⦌)
    (hy : SSet.π₀.mk ((CosliceTwo.gammaLinesMap (symmMonoidalFun.resolutionUnit C)
        (op (CosliceTwo.lineLevel ⦋1⦌))).app (op ⦋0⦌) y) =
      SSet.π₀.mk ((CosliceTwo.gammaLinesMap (symmMonoidalFun.strictify R)
        (op (CosliceTwo.lineLevel ⦋1⦌))).app (op ⦋0⦌) (CosliceTwo.lineCell P q hq)))
    (hR : HasDiscValue R q W) :
    SSet.π₀.mk (Handles.lineSquare (C := C) (m := 1) y) =
      SSet.π₀.mk (Handles.discValue W orientedDisc) :=
  (π₀_mk_lineSquare_of_strictify R q hq y hy).trans hR

/-- A pair whose line has as square a value at the standard disc has a still horizontal side. -/
theorem exists_horEdge_of_lineSquare (hC : IsSymmetricMonoidalComplete (familyObj T))
    (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj (familyObj T))) _⦋0⦌)
    (ψ : (coherentNat (fieldBord (frameType 2 2)) (Functor.uncurry.obj (familyObj T))) _⦋0⦌)
    (hW : SSet.π₀.mk ((fromFieldModel (familyObj T)).app (op ⦋0⦌)
        ((coherentNat.precomp (frameAt (QuotientGroup.mk 1 : Signs 2)) _).app (op ⦋0⦌) W)) =
      SSet.π₀.mk ((fromFieldModel (familyObj T)).app (op ⦋0⦌) ψ))
    (hy : ∃ y : (((familyObj T).obj (1 : ℕ)).obj (op (pairIndex ⦋1⦌ ⦋1⦌))) _⦋0⦌,
      HasStillSide y ∧
        SSet.π₀.mk ((idleValue (strictHom ψ)).app (op ⦋0⦌) (cornerSquare planeVertex)) =
          SSet.π₀.mk ((modelSquare (familyObj T)).app (op ⦋0⦌) y))
    {k : 𝟙_ _ ⟶ Codiagonal.total (T.obj (op ⦋0⦌)) 1}
    {k₀ : 𝟙_ _ ⟶ Codiagonal.total (T.obj (op ⦋0⦌)) 0}
    (hk : k₀ ≫ CosliceTwo.familyTotalUnit T = k)
    (φ : ((hoPullbackFunctor (CartesianMonoidalCategory.lift (CosliceTwo.familyTotalEnd T 0)
      (CosliceTwo.familyTotalEnd T 1)) (CartesianMonoidalCategory.lift k k)).obj (op ⦋1⦌)) _⦋0⦌)
    (hφ : SSet.π₀.mk (Handles.lineSquare (C := familyObj T) (m := 1)
        ((CosliceTwo.lineOfPair hk ⦋1⦌).app (op ⦋0⦌) φ)) =
      SSet.π₀.mk (Handles.discValue W orientedDisc)) :
    ∃ y, SSet.π₀.mk ((Codiagonal.horEdge (T.obj (op ⦋1⦌)) 1).app (op ⦋0⦌)
        ((hoPullback.fst _ _).app (op ⦋0⦌) φ)) =
      SSet.π₀.mk (((Codiagonal.levels (T.obj (op ⦋1⦌)) 1).map
        (Codiagonal.pairHom (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌)).op).app (op ⦋0⦌) y) := by
  obtain ⟨y, hy'⟩ := hasStillSide_of_discValue hC W ψ hW hy _ hφ
  refine ⟨y, Eq.trans ?_ hy'⟩
  have e := (hoPullback.map_fst _ _ _ _ _ :
    CosliceTwo.lineOfPair hk ⦋1⦌ ≫ hoPullback.fst _ _ = _ ≫ 𝟙 _)
  exact congrArg (fun x ↦ SSet.π₀.mk ((Codiagonal.horEdge (T.obj (op ⦋1⦌)) 1).app (op ⦋0⦌) x))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (e.trans (Category.comp_id _)) (op ⦋0⦌)) φ).symm

/-- **A surface over the disc has a still first vertex**: if the line of an arrow of a surface has
as square a value at the standard disc, the surface is still from the source of the arrow. -/
theorem exists_π₀_mk_point_of_discValue {Z : Canon.GammaSpace.{0} 3}
    (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hZ' : Canon.IsInjectivelyFibrant Z)
    (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj (familyObj (levels Z)))) _⦋0⦌)
    (ψ : (coherentNat (fieldBord (frameType 2 2))
      (Functor.uncurry.obj (familyObj (levels Z)))) _⦋0⦌)
    (hW : SSet.π₀.mk ((fromFieldModel (familyObj (levels Z))).app (op ⦋0⦌)
        ((coherentNat.precomp (frameAt (QuotientGroup.mk 1 : Signs 2)) _).app (op ⦋0⦌) W)) =
      SSet.π₀.mk ((fromFieldModel (familyObj (levels Z))).app (op ⦋0⦌) ψ))
    (hy : ∃ y : (((familyObj (levels Z)).obj (1 : ℕ)).obj (op (pairIndex ⦋1⦌ ⦋1⦌))) _⦋0⦌,
      HasStillSide y ∧
        SSet.π₀.mk ((idleValue (strictHom ψ)).app (op ⦋0⦌) (cornerSquare planeVertex)) =
          SSet.π₀.mk ((modelSquare (familyObj (levels Z))).app (op ⦋0⦌) y))
    (z₀ : ((CosliceTwo.levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌) {n : SimplexCategory}
    (φ : ((CosliceTwo.surfaces Z 1 (CosliceTwo.totalUnitPoint z₀)).obj (op n)) _⦋0⦌)
    {i j : Fin (n.len + 1)} (hij : i ≤ j)
    (hφ : SSet.π₀.mk (Handles.lineSquare (C := familyObj (levels Z)) (m := 1)
        ((CosliceTwo.lineOfSurface z₀ ⦋1⦌).app (op ⦋0⦌)
          (((CosliceTwo.surfaces Z 1 (CosliceTwo.totalUnitPoint z₀)).map
            (SimplexCategory.mkOfLe i j hij).op).app (op ⦋0⦌) φ))) =
      SSet.π₀.mk (Handles.discValue W orientedDisc)) :
    ∃ x, SSet.π₀.mk ((CosliceTwo.surfaceData φ).point (SimplexCategory.mkOfLe i j hij)
        (SimplexCategory.const ⦋0⦌ n i) (CosliceTwo.isBelow_mkOfLe_const hij _)) =
      SSet.π₀.mk (((CosliceTwo.endsDomain Z 1
          (CosliceTwo.totalPoint Z 1 (CosliceTwo.totalUnitPoint z₀))).map
        (Codiagonal.pairHom (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌)).op).app (op ⦋0⦌) x) := by
  obtain ⟨x, hx⟩ := CosliceTwo.exists_π₀_mk_point_of_hasStillSide hZ hZ' _
    (exists_horEdge_of_lineSquare (CosliceTwo.isSymmetricMonoidalComplete_levels hZ hZ') W ψ hW hy
      (CosliceTwo.constantSimplex_unit z₀) _ hφ)
  refine ⟨x, Eq.trans (congrArg SSet.π₀.mk ?_) hx⟩
  rw [CosliceTwo.surfaceData_map_point]
  exact ((CosliceTwo.surfaceData φ).point_congr
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v ↦ by fin_cases v <;> rfl)))
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))) _ _).symm


/-- **A surface over a cell of the disc has a still first vertex**: if the line of an arrow of a
surface is, up to paths, that of a cell at which a theory has a value at the standard disc, the
surface is still from the source of the arrow. -/
theorem exists_π₀_mk_point_of_strictify {Z : Canon.GammaSpace.{0} 3}
    (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hZ' : Canon.IsInjectivelyFibrant Z)
    (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj (familyObj (levels Z)))) _⦋0⦌)
    (ψ : (coherentNat (fieldBord (frameType 2 2))
      (Functor.uncurry.obj (familyObj (levels Z)))) _⦋0⦌)
    (hW : SSet.π₀.mk ((fromFieldModel (familyObj (levels Z))).app (op ⦋0⦌)
        ((coherentNat.precomp (frameAt (QuotientGroup.mk 1 : Signs 2)) _).app (op ⦋0⦌) W)) =
      SSet.π₀.mk ((fromFieldModel (familyObj (levels Z))).app (op ⦋0⦌) ψ))
    (hy : ∃ y : (((familyObj (levels Z)).obj (1 : ℕ)).obj (op (pairIndex ⦋1⦌ ⦋1⦌))) _⦋0⦌,
      HasStillSide y ∧
        SSet.π₀.mk ((idleValue (strictHom ψ)).app (op ⦋0⦌) (cornerSquare planeVertex)) =
          SSet.π₀.mk ((modelSquare (familyObj (levels Z))).app (op ⦋0⦌) y))
    (z₀ : ((CosliceTwo.levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌) {n : SimplexCategory}
    (φ : ((CosliceTwo.surfaces Z 1 (CosliceTwo.totalUnitPoint z₀)).obj (op n)) _⦋0⦌)
    {i j : Fin (n.len + 1)} (hij : i ≤ j) {P : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}
    (R : (symmMonoidalFun (n := 0 + 2) P (familyObj (levels Z))).Obj)
    (q : (CosliceTwo.lengthCells P ⦋1⦌) _⦋0⦌)
    (hq : closedCells.HasUnitFaces 1 (n := 1) P (CosliceTwo.lineLevel ⦋1⦌) q)
    (hφ : SSet.π₀.mk ((CosliceTwo.gammaLinesMap
        (symmMonoidalFun.resolutionUnit (n := 0 + 2) (familyObj (levels Z)))
        (op (CosliceTwo.lineLevel ⦋1⦌))).app (op ⦋0⦌)
          ((CosliceTwo.lineOfSurface z₀ ⦋1⦌).app (op ⦋0⦌)
            (((CosliceTwo.surfaces Z 1 (CosliceTwo.totalUnitPoint z₀)).map
              (SimplexCategory.mkOfLe i j hij).op).app (op ⦋0⦌) φ))) =
      SSet.π₀.mk ((CosliceTwo.gammaLinesMap (symmMonoidalFun.strictify R)
        (op (CosliceTwo.lineLevel ⦋1⦌))).app (op ⦋0⦌) (CosliceTwo.lineCell P q hq)))
    (hR : HasDiscValue R q W) :
    ∃ x, SSet.π₀.mk ((CosliceTwo.surfaceData φ).point (SimplexCategory.mkOfLe i j hij)
        (SimplexCategory.const ⦋0⦌ n i) (CosliceTwo.isBelow_mkOfLe_const hij _)) =
      SSet.π₀.mk (((CosliceTwo.endsDomain Z 1
          (CosliceTwo.totalPoint Z 1 (CosliceTwo.totalUnitPoint z₀))).map
        (Codiagonal.pairHom (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌)).op).app (op ⦋0⦌) x) :=
  exists_π₀_mk_point_of_discValue hZ hZ' W ψ hW hy z₀ φ hij
    (π₀_mk_lineSquare_of_hasDiscValue (C := familyObj (levels Z)) hq _ hφ hR)

/-- **The natural surface of a cut cell over the disc has a still first half**: natural surfaces of
the lines of a theory send a cell of length two, whose first short face has a value at the
standard disc, to a surface still from its first to its second vertex. -/
theorem exists_π₀_mk_point_of_naturalSurfaces {Z : Canon.GammaSpace.{0} 3}
    (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hZ' : Canon.IsInjectivelyFibrant Z)
    (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj (familyObj (levels Z)))) _⦋0⦌)
    (ψ : (coherentNat (fieldBord (frameType 2 2))
      (Functor.uncurry.obj (familyObj (levels Z)))) _⦋0⦌)
    (hW : SSet.π₀.mk ((fromFieldModel (familyObj (levels Z))).app (op ⦋0⦌)
        ((coherentNat.precomp (frameAt (QuotientGroup.mk 1 : Signs 2)) _).app (op ⦋0⦌) W)) =
      SSet.π₀.mk ((fromFieldModel (familyObj (levels Z))).app (op ⦋0⦌) ψ))
    (hy : ∃ y : (((familyObj (levels Z)).obj (1 : ℕ)).obj (op (pairIndex ⦋1⦌ ⦋1⦌))) _⦋0⦌,
      HasStillSide y ∧
        SSet.π₀.mk ((idleValue (strictHom ψ)).app (op ⦋0⦌) (cornerSquare planeVertex)) =
          SSet.π₀.mk ((modelSquare (familyObj (levels Z))).app (op ⦋0⦌) y))
    (z₀ : ((CosliceTwo.levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌)
    {P : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}
    (R : (symmMonoidalFun (n := 0 + 2) P (familyObj (levels Z))).Obj)
    (g : CosliceTwo.lineDiagram (CosliceTwo.gammaUnit P) ⟶
      CosliceTwo.surfaces Z 1 (CosliceTwo.totalUnitPoint z₀))
    (hg : ∀ {W₀ : SSet.{0}} (a : SimplexCategory)
          (x : W₀ ⟶ (relHom (CosliceTwo.gammaUnit P)).obj (op (lineLevel a))),
        HomotopyClass.mk (((x ≫ g.app (op a)) ≫ CosliceTwo.lineOfSurface z₀ a) ≫
            CosliceTwo.gammaLinesMap (symmMonoidalFun.resolutionUnit (n := 0 + 2)
              (familyObj (levels Z))) (op (lineLevel a))) =
          HomotopyClass.mk (x ≫ CosliceTwo.gammaLinesMap (symmMonoidalFun.strictify R)
            (op (lineLevel a))))
    (q : (lengthCells P ⦋2⦌) _⦋0⦌)
    (h : closedCells.HasUnitFaces 1 (n := 1) P (lineLevel ⦋2⦌) q)
    (h' : closedCells.HasUnitFaces 1 (n := 1) P (lineLevel ⦋1⦌)
      (((P.obj (1 : ℕ)).map (loopIndexMap 1 (n := 1)
        (lineHom (SimplexCategory.δ (2 : Fin 3)))).op).app (op ⦋0⦌) q))
    (hR : HasDiscValue R (((P.obj (1 : ℕ)).map (loopIndexMap 1 (n := 1)
        (lineHom (SimplexCategory.δ (2 : Fin 3)))).op).app (op ⦋0⦌) q) W) :
    ∃ x, SSet.π₀.mk ((CosliceTwo.surfaceData
          ((g.app (op ⦋2⦌)).app (op ⦋0⦌) (lineCell P q h))).point
        (SimplexCategory.mkOfLe (0 : Fin 3) 1 (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
        (CosliceTwo.isBelow_mkOfLe_const (by decide) _)) =
      SSet.π₀.mk (((CosliceTwo.endsDomain Z 1
          (CosliceTwo.totalPoint Z 1 (CosliceTwo.totalUnitPoint z₀))).map
        (Codiagonal.pairHom (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌)).op).app (op ⦋0⦌) x) := by
  refine exists_π₀_mk_point_of_strictify hZ hZ' W ψ hW hy z₀ _ (i := (0 : Fin 3)) (j := 1)
    (by decide) R _ h' ?_ hR
  have e : SimplexCategory.mkOfLe (0 : Fin 3) 1 (by decide) = SimplexCategory.δ 2 :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v ↦ by fin_cases v <;> rfl))
  rw [e, CosliceTwo.map_app_lineCell g _ q h h']
  have := π₀_mk_app_eq_of_mk_eq (hg ⦋1⦌ (SSet.const (X := Δ[0]) (lineCell P _ h')))
    (SSet.stdSimplex.objEquiv.symm (𝟙 _))
  simp only [NatTrans.comp_app_apply, SSet.const_app_vertex] at this
  exact this

end FusionFieldTheory.Normalisation
