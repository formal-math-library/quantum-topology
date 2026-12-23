/-
The cells of sides from the squares of short faces.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SideValues
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.LabelEdges
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.SphereSides

/-!
# The cells of sides from the squares of faces

The values of a theory follow the operators of the levels up to paths.  So when a face of a cell
of a theory in a truncated target has the square of a bimodule functor, the restriction of the
value at the cell between the two heights of that face is the placed square of the functor.

## Main results

* `FusionFieldTheory.Normalisation.π₀_mk_evalAt_map`: values and operators.
* `FusionFieldTheory.Normalisation.squareComponent_eq_of_face`: **sides from faces.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge TensorCat
open HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart
open TensorCat.FinTensorCat (vect)
open FusionFieldTheory.CosliceTwo (lineLevel lengthCells lineHom sideIndex)

noncomputable section

namespace FusionFieldTheory.Normalisation

/-- The values of a theory follow the operators of the levels up to paths. -/
theorem π₀_mk_evalAt_map {n : ℕ} {P A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (T : (symmMonoidalFun P A).Obj) {K K' : (Fin n → SimplexCategory)ᵒᵖ} (f : K ⟶ K')
    (q : ((P.obj (1 : ℕ)).obj K) _⦋0⦌) :
    SSet.π₀.mk ((symmMonoidalFun.evalAt A K' (((P.obj (1 : ℕ)).map f).app (op ⦋0⦌) q)).app
        (op ⦋0⦌) T) =
      SSet.π₀.mk (((A.obj (1 : ℕ)).map f).app (op ⦋0⦌)
        ((symmMonoidalFun.evalAt A K q).app (op ⦋0⦌) T)) := by
  let R := symmMonoidalFun.resolution A
  let v := (symmMonoidalFun.evalAt A K q).app (op ⦋0⦌) T
  have h₁ : ((R.obj (1 : ℕ)).map f).app (op ⦋0⦌)
        ((((symmMonoidalFun.resolutionUnit A).app (1 : ℕ)).app K).app (op ⦋0⦌) v) =
      (((symmMonoidalFun.resolutionUnit A).app (1 : ℕ)).app K').app (op ⦋0⦌)
        (((A.obj (1 : ℕ)).map f).app (op ⦋0⦌) v) := by
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, NatTrans.naturality]
  have h₂ : ((R.obj (1 : ℕ)).map f).app (op ⦋0⦌)
        ((((symmMonoidalFun.strictify T).app (1 : ℕ)).app K).app (op ⦋0⦌) q) =
      (((symmMonoidalFun.strictify T).app (1 : ℕ)).app K').app (op ⦋0⦌)
        (((P.obj (1 : ℕ)).map f).app (op ⦋0⦌) q) := by
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, NatTrans.naturality]
  have h := Bridge.π₀_mk_app_eq ((R.obj (1 : ℕ)).map f)
    (symmMonoidalFun.π₀_mk_strictify T (1 : ℕ) K q)
  refine (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A
    (1 : ℕ) K').bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  exact (symmMonoidalFun.π₀_mk_strictify T (1 : ℕ) K' _).symm.trans
    (((congrArg SSet.π₀.mk h₂).symm.trans h).trans (congrArg SSet.π₀.mk h₁))

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {X : NUpleSimplicialSpace.{0} 3}

/-- The place of an edge in the cells of the plane. -/
def edgeToSquare : loopIndex 1 ((cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌)) ⟶
    (appendZeroFunctor 2 1).obj (cellIndex 1 1) := fun l ↦ match l with
  | 0 => 𝟙 ⦋1⦌
  | 1 => 𝟙 ⦋1⦌
  | 2 => 𝟙 ⦋0⦌

/-- **The image of the square of a functor at a side**: a value whose face between the two heights
has the square of `s` restricts there to an edge with the component of the square of `s`. -/
theorem squareComponent_eq_of_face (η : A.obj (1 : ℕ) ⟶ X)
    {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}
    (S : (symmMonoidalFun R (A ⋙ truncation 2 1)).Obj) {N : ℕ}
    (q : (lengthCells R ⦋N⦌) _⦋0⦌) (i j : Fin (N + 1)) (hij : i ≤ j)
    {M M' : FinBimodCat k (vect k) (vect k)} (s : M ⟶ M')
    (h : SSet.π₀.mk (((Dualizable.placeInv ((A ⋙ truncation 2 1).obj (1 : ℕ)) (op ⦋1⦌)).app
          (op ⦋1⦌)).app (op ⦋0⦌)
        ((symmMonoidalFun.evalAt (A ⋙ truncation 2 1)
          (op (loopIndex 1 (n := 1) (lineLevel ⦋1⦌)))
            (((R.obj (1 : ℕ)).map
              (loopIndexMap 1 (n := 1) (lineHom (SimplexCategory.mkOfLe i j hij))).op).app (op ⦋0⦌)
                q)).app (op ⦋0⦌) S)) =
      SSet.π₀.mk (Handles.labelSquare P s)) :
    SSet.π₀.mk ((η.app (op (loopIndex 1 ((cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌))))).app (op ⦋0⦌)
        (((A.obj (1 : ℕ)).map (sideIndex i j hij).op).app (op ⦋0⦌)
          ((symmMonoidalFun.evalAt (A ⋙ truncation 2 1)
            (op (loopIndex 1 (n := 1) (lineLevel ⦋N⦌))) q).app (op ⦋0⦌) S))) =
      Handles.squareComponent P η s := by
  let L₁ : Fin (0 + 2) → SimplexCategory := loopIndex 1 (n := 1) (lineLevel ⦋1⦌)
  let f := loopIndexMap 1 (n := 1) (lineHom (SimplexCategory.mkOfLe i j hij))
  let v := (symmMonoidalFun.evalAt (A ⋙ truncation 2 1)
    (op (loopIndex 1 (n := 1) (lineLevel ⦋N⦌))) q).app (op ⦋0⦌) S
  have h' := (π₀_mk_app_eq ((Dualizable.placeInv ((A ⋙ truncation 2 1).obj (1 : ℕ)) (op ⦋1⦌)).app
    (op ⦋1⦌)) (π₀_mk_evalAt_map S f.op q)).symm.trans h
  have h'' := π₀_mk_app_eq ((A.obj (1 : ℕ)).map edgeToSquare.op ≫
    η.app (op (loopIndex 1 ((cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌))))) h'
  refine Eq.trans (congrArg SSet.π₀.mk ?_) (h''.trans (congrArg SSet.π₀.mk ?_))
  · refine congrArg (fun t => (η.app _).app (op ⦋0⦌) t) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (?_ : (A.obj (1 : ℕ)).map (sideIndex i j hij).op =
        ((A ⋙ truncation 2 1).obj (1 : ℕ)).map f.op ≫
          (Dualizable.placeInv ((A ⋙ truncation 2 1).obj (1 : ℕ)) (op ⦋1⦌)).app (op ⦋1⦌) ≫
            (A.obj (1 : ℕ)).map edgeToSquare.op) (op ⦋0⦌)) v)
    refine Eq.trans (congrArg (A.obj (1 : ℕ)).map ?_)
      ((Functor.map_comp _ _ _).trans (congrArg (_ ≫ ·) (Functor.map_comp _ _ _)))
    refine Quiver.Hom.unop_inj (funext fun l ↦ ?_)
    fin_cases l <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ by
      fin_cases t <;> rfl))
  · refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
      (((curryMap η).app (op ⦋1⦌)).naturality ((cellPlaceIso (n := 0) ⦋1⦌ ⦋0⦌).inv ≫
        (consFunctor 1).map ((𝟙 ⦋1⦌, toZero ((onePlace 0).obj ⦋0⦌)) :
          (⦋1⦌, (onePlace 0).obj ⦋0⦌) ⟶ (⦋1⦌, zeroIndex 1))).op) (op ⦋0⦌))
      (objMap (TCPresentation.doubleArrowMap (A.obj (1 : ℕ)) (P.one M) (P.one M')) (P.two s)))
    refine congrArg (fun t => (η.app _).app (op ⦋0⦌) t) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (((A.obj (1 : ℕ)).map_comp _ _).symm.trans
        (congrArg (A.obj (1 : ℕ)).map ?_)) (op ⦋0⦌)) _)
    refine Quiver.Hom.unop_inj (funext fun l ↦ ?_)
    simp only [unop_comp, Quiver.Hom.unop_op, CategoryTheory.Pi.comp_apply,
      CategoryTheory.Functor.eqToHom_proj]
    fin_cases l <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ by
      fin_cases t <;> rfl))

end FusionFieldTheory.Normalisation
