import Canon.DerivedGeometry.SurfaceTFT.Proofs.Assembly.Setting
import Canon.Bridge.Proofs.InfinityCat.SpanDiagram.Descent
import Canon.Lemmas.InfinityCat.BarConeCategories
import Canon.Lemmas.InfinityCat.Proofs.BaseChangeFold
import Canon.Lemmas.InfinityCat.SpanDiagram.Insertion

/-!
# The tuples of the bar construction below a fold

Let two stacks `A` and `B` over `S` receive maps from `P`, giving a map of tuples `(A, B) ⟶ (P)`
over the fold of two points.  Inserting it along the cone of the bar construction below the fold
gives the tuples `(A, S, …, S, B)` with apex `(P)`, and their sheaves give a strict cone of
infinity-categories.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Theorem 4.7.

## Main definitions

* `FieldTheoryResults.SurfaceTFT.foldMap`, `FieldTheoryResults.SurfaceTFT.foldTuples`
* `FieldTheoryResults.SurfaceTFT.coneTuples`, `FieldTheoryResults.SurfaceTFT.barTuples`
* `FieldTheoryResults.SurfaceTFT.coneValues`, `FieldTheoryResults.SurfaceTFT.barValues`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.PointedTuple
open InfinityCat.SemiInertOver
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

variable {k : Type u} [CommRing k] {S : Prestack k} (hS : IsPerfectQC S)

/-- The tuple of two stacks. -/
abbrev pairTuple (A B : PerfectOver S) : PointedTuple (PerfectOver S) :=
  ⟨FinPtd.of.{u + 2} 2, ![A, B]⟩

/-- The tuple of one stack. -/
abbrev singleTuple (P : PerfectOver S) : PointedTuple (PerfectOver S) :=
  (PointedTuple.constant 1).obj (op P)

variable {A B P : PerfectOver S} (φA : P ⟶ A) (φB : P ⟶ B)

/-- Two maps out of one stack, as a map of tuples over the fold of two points. -/
def foldMap : pairTuple A B ⟶ singleTuple P where
  index := FinPtd.fold.{u + 2} 2
  map i _ _ := Fin.cases (motive := fun i => P ⟶ ![A, B] i) φA
    (fun i => match i with | ⟨0, _⟩ => φB) i

/-- The map lies over the fold. -/
theorem foldMap_toFinPtd :
    ComposableArrows.mk₁ (foldMap φA φB) ⋙ PointedTuple.toFinPtd = foldChain.{u + 2} :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The semi-inert map out of the positions of the fold at an object over it. -/
abbrev foldArrow (a : SemiInertOver foldChain.{u + 2}) :
    ((ComposableArrows.mk₁ (foldMap φA φB)).obj a.obj.left).index ⟶ a.obj.right :=
  eqToHom (Functor.congr_obj (foldMap_toFinPtd φA φB) a.obj.left) ≫ a.obj.hom

/-- The semi-inert maps are natural. -/
theorem foldArrow_naturality {a b : SemiInertOver foldChain.{u + 2}} (g : a ⟶ b) :
    foldArrow φA φB a ≫ g.hom.right =
      ((ComposableArrows.mk₁ (foldMap φA φB)).map g.hom.left).index ≫ foldArrow φA φB b := by
  have h := Functor.congr_hom (foldMap_toFinPtd φA φB) g.hom.left
  change ((ComposableArrows.mk₁ (foldMap φA φB)).map g.hom.left).index =
    eqToHom _ ≫ foldChain.map g.hom.left ≫ eqToHom _ at h
  rw [h]
  have key : ∀ {x x' y y' z z' : FinPtd.{u + 2}} (e : x = y) (e' : x' = y') (L : y ⟶ y')
      (s : y ⟶ z) (s' : y' ⟶ z') (R : z ⟶ z'), L ≫ s' = s ≫ R →
      (eqToHom e ≫ s) ≫ R = (eqToHom e ≫ L ≫ eqToHom e'.symm) ≫ eqToHom e' ≫ s' := by
    rintro x x' y y' z z' rfl rfl L s s' R w
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact w.symm
  exact key _ _ _ _ _ _ g.hom.w

/-- The map of tuples inserted along all semi-inert maps out of the fold. -/
def foldTuples : SemiInertOver foldChain.{u + 2} ⥤ PointedTuple (PerfectOver S) :=
  insertDiagram (isTerminalBasePoint hS)
    ((ObjectProperty.ι _ ⋙ Comma.fst foldChain (𝟭 FinPtd.{u + 2})) ⋙
      ComposableArrows.mk₁ (foldMap φA φB))
    (ObjectProperty.ι _ ⋙ Comma.snd foldChain (𝟭 FinPtd.{u + 2}))
    (foldArrow φA φB) (fun a => a.property.eqToHom_comp _) (foldArrow_naturality φA φB)

/-- The tuples `(A, S, …, S, B)` with apex `(P)`. -/
def coneTuples : Join (DeltaN.{u + 2} 1)ᵒᵖ (Fin 1) ⥤ PointedTuple (PerfectOver S) :=
  foldBarCone ⋙ foldTuples hS φA φB

/-- The tuples of the bar construction. -/
abbrev barTuples : (DeltaN.{u + 2} 1)ᵒᵖ ⥤ PointedTuple (PerfectOver S) :=
  Join.inclLeft _ (Fin 1) ⋙ coneTuples hS φA φB

/-- The sheaves on the tuples, as a strict cone of infinity-categories. -/
def coneValues : Join (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1) ⥤ CatObj.{u + 1} :=
  Join.mapPair (DeltaN.changeUniverse 1) (𝟭 (Fin 1)) ⋙ coneTuples hS φA φB ⋙
    SpanDescent.catObjFunctor (sheaves S) quasicategory_sheaves

/-- The sheaves on the tuples of the bar construction. -/
abbrev barValues : (DeltaN.{u + 1} 1)ᵒᵖ ⥤ CatObj.{u + 1} :=
  Join.inclLeft _ (Fin 1) ⋙ coneValues hS φA φB

/-- The apex of the tuples is the one stack. -/
theorem coneTuples_obj_right (j : Fin 1) :
    (coneTuples hS φA φB).obj (Join.right j) = singleTuple P :=
  congrArg (PointedTuple.mk (FinPtd.of.{u + 2} 1)) (funext fun i =>
    insertEntry_eq _ (foldTop.property.eqToHom_comp _) (i := i) rfl)

/-- The position of the first stack in a tuple of the bar construction. -/
abbrev firstPosition (X : (DeltaN.{u + 2} 1)ᵒᵖ) :
    Fin ((barTuples hS φA φB).obj X).index.card :=
  DeltaN.barNum X.unop 0

/-- The position of the second stack in a tuple of the bar construction. -/
abbrev lastPosition (X : (DeltaN.{u + 2} 1)ᵒᵖ) :
    Fin ((barTuples hS φA φB).obj X).index.card :=
  DeltaN.barNum X.unop (Fin.last _)

/-- The first entry is the first stack. -/
theorem barTuples_obj_first (X : (DeltaN.{u + 2} 1)ᵒᵖ) :
    ((barTuples hS φA φB).obj X).obj (firstPosition hS φA φB X) = A :=
  insertEntry_eq (X := pairTuple A B) (basePoint hS) (s := (foldBarObj X).obj.hom)
    (foldBarObj X).property (i := (0 : Fin 2)) (DeltaN.cutArrow_bar_hom X.unop 0)

/-- The last entry is the second stack. -/
theorem barTuples_obj_last (X : (DeltaN.{u + 2} 1)ᵒᵖ) :
    ((barTuples hS φA φB).obj X).obj (lastPosition hS φA φB X) = B :=
  insertEntry_eq (X := pairTuple A B) (basePoint hS) (s := (foldBarObj X).obj.hom)
    (foldBarObj X).property (i := (1 : Fin 2)) (DeltaN.cutArrow_bar_hom X.unop 1)

/-- The other entries are the base. -/
theorem barTuples_obj_middle (X : (DeltaN.{u + 2} 1)ᵒᵖ)
    {p : Fin ((barTuples hS φA φB).obj X).index.card} (h₀ : p ≠ firstPosition hS φA φB X)
    (h₁ : p ≠ lastPosition hS φA φB X) :
    ((barTuples hS φA φB).obj X).obj p = basePoint hS := by
  refine insertEntry_eq_one _ fun i hi => ?_
  have e := (DeltaN.cutArrow_bar_hom X.unop i).symm.trans hi
  fin_cases i
  · exact h₀ (Option.some.inj e).symm
  · exact h₁ (Option.some.inj e).symm

end FieldTheoryResults.SurfaceTFT

end
