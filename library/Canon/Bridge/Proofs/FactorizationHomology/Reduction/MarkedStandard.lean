/-
The readings of a square-zero extension at the standard morphisms beside the marked plane.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.PowerWords
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.ReflectedReadings
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedShapes
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedStable
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SquareZero.TensorSides
import Canon.PrTensor.ModuleCells

/-!
# The action read beside the marked plane

Reflected to the summands, the product of an object of `M` and one of `A` is their action, so the
data of a square-zero extension are identified at the attachment, at the two multiplications
beside the marked plane and at the empty attachment with the morphisms of the action.

* `actPieces`, `actTensorPieces`, `actLeftPieces`, `actUnitPieces`: the morphisms of the action.
* `attachReflect`, `mulBesideReflect`, `dotBesideReflect`, `emptyBesideReflect`: the reflected
  functors.
* `attachCell`, `mulBesideCell`, `dotBesideCell`, `emptyBesideCell`: the identifications.
-/

open CategoryTheory Limits MonoidalCategory MonoidalRightAction InfinityCat
  InfinityCat.OperadicNerve Canon
open ZeroObject

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam Disk2Op

universe w

variable {k : Type w} [Field k] (A M : Pr.{w, w, w+1} k)

theorem pairCats : (fun i => SquareZero.sideValue A M (pairColour i)) = ![M, A] :=
  funext fun i => by fin_cases i <;> rfl

theorem tripleCats : (fun i => SquareZero.sideValue A M (tripleColour i)) = ![M, A, A] :=
  funext fun i => by fin_cases i <;> rfl

theorem oneCats : (fun i => SquareZero.sideValue A M (oneColour i)) = fun _ => M :=
  rfl

/-- The marked plane and a plane have the categories of the action. -/
theorem piecesValue_pairColour :
    piecesValue (SquareZero.sideValue A M) pairColour = PrOp.Fam.pair M A :=
  congrArg PrOp.Fam.of (pairCats A M)

/-- The marked plane and two planes have the categories of the action. -/
theorem piecesValue_tripleColour :
    piecesValue (SquareZero.sideValue A M) tripleColour = PrOp.Fam.triple M A A :=
  congrArg PrOp.Fam.of (tripleCats A M)

/-- The marked plane has the category `M`. -/
theorem piecesValue_oneColour :
    piecesValue (SquareZero.sideValue A M) oneColour = PrOp.Fam.single M :=
  congrArg PrOp.Fam.of (oneCats A M)

variable [MonoidalCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
  (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))
  (hM : IsCocontinuousMultilinear k
    (uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip))

/-- The action, on the categories of the planes. -/
abbrev actPieces : piecesValue (SquareZero.sideValue A M) pairColour ⟶
    piecesValue (SquareZero.sideValue A M) oneColour :=
  (CellMap.readHom (piecesValue_pairColour A M).symm (piecesValue_oneColour A M).symm).obj
    (actionHom A M hM)

/-- The tensor product beside `M`, on the categories of the planes. -/
abbrev actTensorPieces : piecesValue (SquareZero.sideValue A M) tripleColour ⟶
    piecesValue (SquareZero.sideValue A M) pairColour :=
  (CellMap.readHom (piecesValue_tripleColour A M).symm (piecesValue_pairColour A M).symm).obj
    (actionTensorHom A M hA)

/-- The first action, on the categories of the planes. -/
abbrev actLeftPieces : piecesValue (SquareZero.sideValue A M) tripleColour ⟶
    piecesValue (SquareZero.sideValue A M) pairColour :=
  (CellMap.readHom (piecesValue_tripleColour A M).symm (piecesValue_pairColour A M).symm).obj
    (actionLeftHom A M hM)

/-- The unit beside `M`, on the categories of the planes. -/
abbrev actUnitPieces : piecesValue (SquareZero.sideValue A M) oneColour ⟶
    piecesValue (SquareZero.sideValue A M) pairColour :=
  (CellMap.readHom (piecesValue_oneColour A M).symm (piecesValue_pairColour A M).symm).obj
    (actionUnitHom A M)

variable [BraidedCategory A.carrier] [Pr.IsTensorCategory k A] [Pr.IsRightModuleCategory k A M]

omit [MonoidalCategory A.carrier] in
/-- The tensor product of the last two of three objects, beside the first. -/
def tensorLastFun (B : Type (w + 1)) [Category.{w} B] [MonoidalCategory B] :
    (Fin 3 → B) ⥤ (Fin 2 → B) :=
  Pi.comap (fun _ : Fin 3 => B) ![1, 2, 0] ⋙ DiscTuple.merge B 1 ⋙
    Pi.comap (fun _ : Fin 2 => B) ![1, 0]

/-- The unit added after an object. -/
def unitLastFun (B : Type (w + 1)) [Category.{w} B] [MonoidalCategory B] :
    (Fin 1 → B) ⥤ (Fin 2 → B) :=
  DiscTuple.addUnit B 1 ⋙ Pi.comap (fun _ : Fin 2 => B) ![1, 0]

/-- The reflected product of an object of `M` and one of `A` is the action. -/
def attachReflect :
    Hom.functor ((SquareZero.sides A M).inclHom pairColour) ⋙
        DiscTuple.merge (SquareZero A M) 0 ⋙
          Hom.functor ((SquareZero.sides A M).projHom oneColour) ≅
      Hom.functor (actPieces A M hM) :=
  NatIso.ofComponents (G := castTuple (pairCats A M).symm.symm ⋙
      Hom.functor (actionHom A M hM) ⋙ castTuple (oneCats A M).symm)
    (fun x => Pi.isoMk fun j => match j with
      | 0 => SquareZero.actionSide (A := A) (M := M) (x (0 : Fin 2) : M.carrier)
          (x (1 : Fin 2) : A.carrier))
    (fun {x y} f => funext fun j => by
      fin_cases j
      exact (SquareZero.actionSide_naturality (A := A) (M := M)
          (show (x (0 : Fin 2) : M.carrier) ⟶ (y (0 : Fin 2) : M.carrier) from f (0 : Fin 2))
          (show (x (1 : Fin 2) : A.carrier) ⟶ (y (1 : Fin 2) : A.carrier) from f (1 : Fin 2))).trans
        (congrArg (_ ≫ ·) (actionHom_def _ _))) ≪≫
    eqToIso (functor_readFamHom (pairCats A M).symm (oneCats A M).symm (actionHom A M hM)).symm

/-- The reflected product of two objects of `A` beside one of `M` is their tensor product. -/
def mulBesideReflect :
    Hom.functor ((SquareZero.sides A M).inclHom tripleColour) ⋙
        tensorLastFun (SquareZero A M) ⋙
          Hom.functor ((SquareZero.sides A M).projHom pairColour) ≅
      Hom.functor (actTensorPieces A M hA) :=
  NatIso.ofComponents (G := castTuple (tripleCats A M).symm.symm ⋙
      Hom.functor (actionTensorHom A M hA) ⋙ castTuple (pairCats A M).symm)
    (fun x => Pi.isoMk fun j => match j with
      | 0 => Iso.refl (x (0 : Fin 3) : M.carrier)
      | 1 => Iso.refl (MonoidalCategory.tensorObj (C := A.carrier) (x (1 : Fin 3))
          (x (2 : Fin 3))))
    (fun {x y} f => funext fun j => by
      fin_cases j
      · exact (Category.comp_id (X := (x (0 : Fin 3) : M.carrier)) _).trans
          (Category.id_comp _).symm
      · exact (Category.comp_id _).trans ((MonoidalCategory.tensorHom_def (C := A.carrier)
          (show (x (1 : Fin 3) : A.carrier) ⟶ (y (1 : Fin 3) : A.carrier) from f (1 : Fin 3))
          (show (x (2 : Fin 3) : A.carrier) ⟶ (y (2 : Fin 3) : A.carrier) from f (2 : Fin 3))).trans
            (Category.id_comp _).symm)) ≪≫
    eqToIso (functor_readFamHom (tripleCats A M).symm (pairCats A M).symm
      (actionTensorHom A M hA)).symm

/-- The reflected product of the first two of three objects is the action beside the third. -/
def dotBesideReflect :
    Hom.functor ((SquareZero.sides A M).inclHom tripleColour) ⋙
        DiscTuple.merge (SquareZero A M) 1 ⋙
          Hom.functor ((SquareZero.sides A M).projHom pairColour) ≅
      Hom.functor (actLeftPieces A M hM) :=
  NatIso.ofComponents (G := castTuple (tripleCats A M).symm.symm ⋙
      Hom.functor (actionLeftHom A M hM) ⋙ castTuple (pairCats A M).symm)
    (fun x => Pi.isoMk fun j => match j with
      | 0 => SquareZero.actionSide (A := A) (M := M) (x (0 : Fin 3) : M.carrier)
          (x (1 : Fin 3) : A.carrier)
      | 1 => Iso.refl (x (2 : Fin 3) : A.carrier))
    (fun {x y} f => funext fun j => by
      fin_cases j
      · exact (SquareZero.actionSide_naturality (A := A) (M := M)
          (show (x (0 : Fin 3) : M.carrier) ⟶ (y (0 : Fin 3) : M.carrier) from f (0 : Fin 3))
          (show (x (1 : Fin 3) : A.carrier) ⟶ (y (1 : Fin 3) : A.carrier) from f (1 : Fin 3))).trans
          (congrArg (_ ≫ ·) (actionHom_def _ _))
      · exact (Category.comp_id (X := (x (2 : Fin 3) : A.carrier)) _).trans
          (Category.id_comp _).symm) ≪≫
    eqToIso (functor_readFamHom (tripleCats A M).symm (pairCats A M).symm
      (actionLeftHom A M hM)).symm

/-- The reflected unit beside an object of `M` is the unit of `A`. -/
def emptyBesideReflect :
    Hom.functor ((SquareZero.sides A M).inclHom oneColour) ⋙
        unitLastFun (SquareZero A M) ⋙
          Hom.functor ((SquareZero.sides A M).projHom pairColour) ≅
      Hom.functor (actUnitPieces A M) :=
  NatIso.ofComponents (G := castTuple (oneCats A M).symm.symm ⋙
      Hom.functor (actionUnitHom A M) ⋙ castTuple (pairCats A M).symm)
    (fun x => Pi.isoMk fun j => match j with
      | 0 => Iso.refl (x (0 : Fin 1) : M.carrier)
      | 1 => Iso.refl (𝟙_ A.carrier))
    (fun {x y} f => funext fun j => by
      fin_cases j
      · exact (Category.comp_id (X := (x (0 : Fin 1) : M.carrier)) _).trans
          (Category.id_comp _).symm
      · exact (Category.comp_id _).trans (Category.id_comp _).symm) ≪≫
    eqToIso (functor_readFamHom (oneCats A M).symm (pairCats A M).symm
      (actionUnitHom A M)).symm

section Cells

variable {A M} [BraidedCategory (SquareZero A M)] [BalancedBraided (SquareZero A M)]
  {σ : DiscCocone k (SquareZero A M) (SquareZero A M) HalfPlane.orientation}
  {ψ : σ.oneDisc HalfPlane.whole ≅ 𝟭 (SquareZero A M)}
  (V : HalfPlane.ValComparison σ ψ)

/-- The multiplication of the last two of three planes is read as their tensor product beside
the first. -/
def tensorLastRead : (HalfPlane.Val σ 3 2).obj
    ⟨HalfPlane.planesMor mulRightMap.toHom.{w + 1}⟩ ≅ tensorLastFun (SquareZero A M) :=
  V.mulRightRead ≪≫ eqToIso (by
    rw [HalfPlane.inertLabel_eq_comap _ (HalfPlane.Mor.isInert_equiv (rotateThree 0)) ![1, 2, 0]
        (fun j => by fin_cases j <;> rfl),
      HalfPlane.inertLabel_eq_comap _ (HalfPlane.Mor.isInert_equiv (swapFirst 0)) ![1, 0]
        (fun j => by fin_cases j <;> rfl)]
    rfl)

/-- The unit on the right is read as the unit after an object. -/
def unitLastRead : (HalfPlane.Val σ 1 2).obj
    ⟨HalfPlane.planesMor unitRightMap.toHom.{w + 1}⟩ ≅ unitLastFun (SquareZero A M) :=
  V.unitRightRead ≪≫ eqToIso (by
    rw [HalfPlane.inertLabel_eq_comap _ (HalfPlane.Mor.isInert_equiv (swapFirst 0)) ![1, 0]
        (fun j => by fin_cases j <;> rfl)]
    rfl)

/-- The attachment identified with the action. -/
def attachCell :
    ((markedPlanes
        (isStable_planesPseudo (A := A) (M := M) V)).val pairColour oneColour).obj ⟨markedHom keepsMarks_attach⟩ ⟶ actPieces A M hM :=
  Parts.readingCell (isStable_planesPseudo (A := A) (M := M) V) _
    ((index_readFamHom (pairCats A M).symm (oneCats A M).symm (actionHom A M hM)).trans
      (funext fun i => by fin_cases i <;> rfl))
    (HalfPlane.castRead
      (congrArg HalfPlane.planesMor (markedForget_map_markedHom keepsMarks_attach))
      (HalfPlane.attachRead (A := SquareZero.pr A M) σ ψ))
    (attachReflect A M hM)

/-- The multiplication beside the marked plane identified with the tensor product. -/
def mulBesideCell :
    ((markedPlanes
        (isStable_planesPseudo (A := A) (M := M) V)).val tripleColour pairColour).obj ⟨markedHom keepsMarks_mulBeside⟩ ⟶
      actTensorPieces A M hA :=
  Parts.readingCell (isStable_planesPseudo (A := A) (M := M) V) _
    ((index_readFamHom (tripleCats A M).symm (pairCats A M).symm (actionTensorHom A M hA)).trans
      (funext fun i => by fin_cases i <;> rfl))
    (HalfPlane.castRead
      (congrArg HalfPlane.planesMor (markedForget_map_markedHom keepsMarks_mulBeside))
      (tensorLastRead V))
    (mulBesideReflect A M hA)

/-- The attachment of the first of two planes, with a reading as the product of the first two of
three, identified with the first action. -/
def dotBesideCell {h : ∀ i i', i < i' → (![0, 0, 1] : Fin 3 → Fin 2) i = ![0, 0, 1] i' →
      ∀ x y, dotMaps i x ≠ dotMaps i' y}
    (r : (HalfPlane.Val σ 3 2).obj
        ⟨HalfPlane.planesMor (strips ![0, 0, 1] dotMaps h).toHom.{w + 1}⟩ ≅
      DiscTuple.merge (SquareZero A M) 1) :
    ((markedPlanes
        (isStable_planesPseudo (A := A) (M := M) V)).val tripleColour pairColour).obj ⟨markedHom (keepsMarks_dotBeside h)⟩ ⟶
      actLeftPieces A M hM :=
  Parts.readingCell (isStable_planesPseudo (A := A) (M := M) V) _
    ((index_readFamHom (tripleCats A M).symm (pairCats A M).symm (actionLeftHom A M hM)).trans
      (funext fun i => by fin_cases i <;> rfl))
    (HalfPlane.castRead
      (congrArg HalfPlane.planesMor (markedForget_map_markedHom (keepsMarks_dotBeside h))) r)
    (dotBesideReflect A M hM)

/-- The empty attachment identified with the unit beside `M`. -/
def emptyBesideCell :
    ((markedPlanes
        (isStable_planesPseudo (A := A) (M := M) V)).val oneColour pairColour).obj ⟨markedHom keepsMarks_emptyBeside⟩ ⟶
      actUnitPieces A M :=
  Parts.readingCell (isStable_planesPseudo (A := A) (M := M) V) _
    ((index_readFamHom (oneCats A M).symm (pairCats A M).symm (actionUnitHom A M)).trans
      (funext fun i => by fin_cases i; rfl))
    (HalfPlane.castRead
      (congrArg HalfPlane.planesMor (markedForget_map_markedHom keepsMarks_emptyBeside))
      (unitLastRead V))
    (emptyBesideReflect A M)

end Cells

end FactorizationHomology.Bridge

end
