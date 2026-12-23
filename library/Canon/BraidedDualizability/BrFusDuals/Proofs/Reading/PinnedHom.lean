/-
The spaces of arrows between two objects inside the pinned edges.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reduction.MarkedCells
import Canon.BraidedDualizability.TensExistence.Proofs.Homotopy.Points
import Canon.CobordismGeneral.Algebras.Proofs.Reflect.HomSpace

/-!
# Spaces of arrows as pinned edges

An arrow between two objects `x` and `y` is a 1-cell with paths from its ends to the two
degenerate objects, that is an edge of the pinned space of 1- and 2-cells with the marks of `x`
and `y`. In the same way a composition witness over three objects is a pinned triangle, whose sides
are the pinned edges of the sides of the witness.

* `BraidedDualizability.Reading.pinHom`, `pinComp`: the two maps.
* `BraidedDualizability.Reading.marksOf_pinHom`: the marks of a pinned arrow.
-/

noncomputable section

universe v

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismGeneral.Algebras

namespace BraidedDualizability.Reading

variable {n : ℕ} (X : NUpleSimplicialSpace.{v} (n + 2))

/-- The object of the mark of an object is the object. -/
theorem markObj_levelObject (x : X.Obj) : markObj X (levelObject x) = x := by
  refine (map_app_map_app X _ _ x).trans ?_
  rw [hom_zeroIndex_ext (markIndexHom n ≫ _) (𝟙 _), op_id, CategoryTheory.Functor.map_id]
  rfl

/-- A level of the space split in the first direction, as a level of the cells. -/
abbrev cellsLevel (a : SimplexCategoryᵒᵖ) :
    (onePlace n).op ⋙ X.curry.obj a ⟶ (X.cells 1).obj a :=
  (cellsPlace X).inv.app a

/-- It commutes with operators. -/
theorem curry_map_comp_cellsLevel {a a' : SimplexCategoryᵒᵖ} (θ : a ⟶ a') (b : SimplexCategoryᵒᵖ) :
    (X.curry.map θ).app (placeIndex n b) ≫ (cellsLevel X a').app b =
      (cellsLevel X a).app b ≫ ((X.cells 1).map θ).app b :=
  congrArg (fun t => t.app b) ((cellsPlace X).inv.naturality θ)

/-- A degenerate object is the degenerate mark of its object. -/
theorem objPoint_comp_cellsLevel (x : X.Obj) (b : SimplexCategoryᵒᵖ) :
    (X.objPoint x).app (placeIndex n b) ≫ (cellsLevel X (op ⦋0⦌)).app b =
      SSet.const ((((pointsMap ((X.cells 1) _⦋0⦌)).app b).app (op ⦋0⦌)) (levelObject x)) := by
  have h : placeMap X (op ⦋0⦌) b ≫ (cellsLevel X (op ⦋0⦌)).app b = 𝟙 _ :=
    congrArg (fun t => (t.app (op ⦋0⦌)).app b) (cellsPlace X).hom_inv_id
  have e := const_comp_placeMap X (levelObject x) b
  rw [markObj_levelObject] at e
  rw [← e, Category.assoc, h, Category.comp_id]

/-- Pairs of objects of the levels, as families over the two vertices of an edge. -/
def endsBack :
    (onePlace n).op ⋙ (X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌) ⟶
      (vertexRows ((X.cells 1) _⦋0⦌)).obj (op ⦋1⦌) where
  app b := vertexPower.lift (op ⦋1⦌) fun v : Fin 2 =>
    ![fst _ _ ≫ (cellsLevel X (op ⦋0⦌)).app b, snd _ _ ≫ (cellsLevel X (op ⦋0⦌)).app b] v
  naturality b b' ψ := vertexPower.hom_ext fun (v : Fin 2) => by
    have e := (cellsLevel X (op ⦋0⦌)).naturality ψ
    refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (vertexPower.lift_π (a := op ⦋1⦌) _ v)).trans
        (Eq.trans ?_ ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (vertexPower.map_π (a := op ⦋1⦌) _ v)).trans
            ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ _) (vertexPower.lift_π (a := op ⦋1⦌) _ v))))).symm))
    fin_cases v
    · exact (congrArg (fst _ _ ≫ ·) e)
    · exact (congrArg (snd _ _ ≫ ·) e)

/-- Triples of objects of the levels, as families over the three vertices of a triangle. -/
def verticesBack :
    (onePlace n).op ⋙ (X.curry _⦋0⦌ ⊗ (X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌)) ⟶
      (vertexRows ((X.cells 1) _⦋0⦌)).obj (op ⦋2⦌) where
  app b := vertexPower.lift (op ⦋2⦌) fun v : Fin 3 =>
    ![fst _ _ ≫ (cellsLevel X (op ⦋0⦌)).app b,
      (snd _ _ ≫ fst _ _) ≫ (cellsLevel X (op ⦋0⦌)).app b,
      (snd _ _ ≫ snd _ _) ≫ (cellsLevel X (op ⦋0⦌)).app b] v
  naturality b b' ψ := vertexPower.hom_ext fun (v : Fin 3) => by
    have e := (cellsLevel X (op ⦋0⦌)).naturality ψ
    refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (vertexPower.lift_π (a := op ⦋2⦌) _ v)).trans
        (Eq.trans ?_ ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (vertexPower.map_π (a := op ⦋2⦌) _ v)).trans
            ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ _) (vertexPower.lift_π (a := op ⦋2⦌) _ v))))).symm))
    fin_cases v
    · exact (congrArg (fst _ _ ≫ ·) e)
    · exact (congrArg ((snd _ _ ≫ fst _ _) ≫ ·) e)
    · exact (congrArg ((snd _ _ ≫ snd _ _) ≫ ·) e)

/-- A constant family of marks, as a map from the point. -/
def marksPoint {a : ℕ} (i : Fin (a + 1) → levelPoint (X.cells 1) 0) :
    (onePlace n).op ⋙ (Functor.const (Fin (n + 1) → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{v}) ⟶
      marksRow (X.cells 1) (op ⦋a⦌) where
  app _ := SSet.const i
  naturality _ _ _ := by
    refine vertexPower.hom_ext fun v => ?_
    rfl

/-- A constant family of marks at a vertex. -/
theorem marksPoint_comp_π {a : ℕ} (i : Fin (a + 1) → levelPoint (X.cells 1) 0)
    (b : SimplexCategoryᵒᵖ) (v : Fin (a + 1)) :
    (marksPoint X i ≫ (markLeg (X.cells 1)).app (op ⦋a⦌)).app b ≫
        vertexPower.π (op ⦋a⦌) _ v =
      SSet.const ((((pointsMap ((X.cells 1) _⦋0⦌)).app b).app (op ⦋0⦌)) (i v)) := by
  change (SSet.const (X := Δ[0]) i ≫ markFamily (X.cells 1) (op ⦋a⦌) b) ≫
    vertexPower.π (op ⦋a⦌) _ v = _
  rw [Category.assoc, SSet.const_comp]
  rfl

/-- The ends of an arrow, as vertices of the cells. -/
theorem ends_comp_endsBack :
    Functor.whiskerLeft (onePlace n).op
      (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)) ≫ endsBack X =
      cellsLevel X (op ⦋1⦌) ≫ (vertexLeg (X.cells 1)).app (op ⦋1⦌) := by
  refine NatTrans.ext (funext fun b => vertexPower.hom_ext fun (v : Fin 2) => ?_)
  refine ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (vertexPower.lift_π (a := op ⦋1⦌) _ v))).trans ?_
  fin_cases v
  · exact curry_map_comp_cellsLevel X (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op b
  · exact curry_map_comp_cellsLevel X (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op b

/-- A pair of degenerate objects is the pair of their degenerate marks. -/
theorem objPoints_comp_endsBack (x y : X.Obj) :
    Functor.whiskerLeft (onePlace n).op (lift (X.objPoint x) (X.objPoint y)) ≫ endsBack X =
      marksPoint X (a := 1) ![levelObject x, levelObject y] ≫
        (markLeg (X.cells 1)).app (op ⦋1⦌) := by
  refine NatTrans.ext (funext fun b => vertexPower.hom_ext fun (v : Fin 2) => ?_)
  refine ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (vertexPower.lift_π (a := op ⦋1⦌) _ v))).trans ?_
  fin_cases v
  · exact (objPoint_comp_cellsLevel X x b).trans
      (marksPoint_comp_π X (a := 1) ![levelObject x, levelObject y] b 0).symm
  · exact (objPoint_comp_cellsLevel X y b).trans
      (marksPoint_comp_π X (a := 1) ![levelObject x, levelObject y] b 1).symm

/-- The spaces of arrows, inside the pinned edges. -/
def pinHom (x y : X.Obj) : (X.homSpace x y).zeroSlice ⟶ (pinned (X.cells 1)).obj (op ⦋1⦌) :=
  hoPullbackFunctor.map
    (f := Functor.whiskerLeft (onePlace n).op
      (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)))
    (g := Functor.whiskerLeft (onePlace n).op (lift (X.objPoint x) (X.objPoint y)))
    (f' := (vertexLeg (X.cells 1)).app (op ⦋1⦌)) (g' := (markLeg (X.cells 1)).app (op ⦋1⦌))
    (cellsLevel X (op ⦋1⦌)) (marksPoint X (a := 1) ![levelObject x, levelObject y]) (endsBack X)
    (ends_comp_endsBack X) (objPoints_comp_endsBack X x y)

/-- The spaces of composition witnesses, inside the pinned triangles. -/
def pinComp (x y z : X.Obj) :
    (X.compSpace x y z).zeroSlice ⟶ (pinned (X.cells 1)).obj (op ⦋2⦌) :=
  hoPullbackFunctor.map
    (f := Functor.whiskerLeft (onePlace n).op
      (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
        (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
          (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op))))
    (g := Functor.whiskerLeft (onePlace n).op
      (lift (X.objPoint x) (lift (X.objPoint y) (X.objPoint z))))
    (f' := (vertexLeg (X.cells 1)).app (op ⦋2⦌)) (g' := (markLeg (X.cells 1)).app (op ⦋2⦌))
    (cellsLevel X (op ⦋2⦌))
    (marksPoint X (a := 2) ![levelObject x, levelObject y, levelObject z]) (verticesBack X)
    (by
      refine NatTrans.ext (funext fun b => vertexPower.hom_ext fun (v : Fin 3) => ?_)
      refine ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (vertexPower.lift_π (a := op ⦋2⦌) _ v))).trans ?_
      fin_cases v
      · exact curry_map_comp_cellsLevel X (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op b
      · exact curry_map_comp_cellsLevel X (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op b
      · exact curry_map_comp_cellsLevel X (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op b)
    (by
      refine NatTrans.ext (funext fun b => vertexPower.hom_ext fun (v : Fin 3) => ?_)
      refine ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (vertexPower.lift_π (a := op ⦋2⦌) _ v))).trans ?_
      fin_cases v
      · exact (objPoint_comp_cellsLevel X x b).trans
          (marksPoint_comp_π X (a := 2) ![levelObject x, levelObject y, levelObject z] b 0).symm
      · exact (objPoint_comp_cellsLevel X y b).trans
          (marksPoint_comp_π X (a := 2) ![levelObject x, levelObject y, levelObject z] b 1).symm
      · exact (objPoint_comp_cellsLevel X z b).trans
          (marksPoint_comp_π X (a := 2) ![levelObject x, levelObject y, levelObject z] b 2).symm)

/-- The pinned triangle of a witness has the side `compFirst`. -/
theorem pinComp_δ_two (x y z : X.Obj) :
    pinComp X x y z ≫ (pinned (X.cells 1)).map (SimplexCategory.δ (2 : Fin 3)).op =
      zeroSliceMap' (X.compFirst x y z) ≫ pinHom X x y := by
  refine NatTrans.ext (funext fun b => ?_)
  change (pinComp X x y z).app b ≫ ((pinned (X.cells 1)).map _).app b =
    (zeroSliceMap' (X.compFirst x y z)).app b ≫ (pinHom X _ _).app b
  dsimp only [pinComp, pinHom, compFirst, hoPullbackFunctor.map, zeroSliceMap', Bridge.pinned,
    hoPullbackRows, Functor.whiskerLeft_app]
  erw [hoPullback.map_comp, hoPullback.map_comp]
  refine hoPullback.map_congr _ _ ?_ ?_ ?_
  · exact (curry_map_comp_cellsLevel X (SimplexCategory.δ (2 : Fin 3)).op b).symm
  · refine ((SSet.const_comp _ _).trans (congrArg SSet.const (funext fun (v : Fin 2) => ?_))).trans
      (Category.id_comp _).symm
    fin_cases v <;> rfl
  · refine vertexPower.hom_ext fun (v : Fin 2) => ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (vertexPower.lift_π (a := op ⦋1⦌) _ v))).symm)
    fin_cases v
    · exact vertexPower.lift_π (a := op ⦋2⦌) _ _
    · exact vertexPower.lift_π (a := op ⦋2⦌) _ _
  all_goals
    rw [← NatTrans.comp_app, ← NatTrans.comp_app]
    congr 1
    all_goals ext : 1
    all_goals simp [SimplicialObject.δ, ← Functor.map_comp, ← op_comp, SimplexCategory.const_comp]
    all_goals rfl

/-- The pinned triangle of a witness has the side `compSecond`. -/
theorem pinComp_δ_zero (x y z : X.Obj) :
    pinComp X x y z ≫ (pinned (X.cells 1)).map (SimplexCategory.δ (0 : Fin 3)).op =
      zeroSliceMap' (X.compSecond x y z) ≫ pinHom X y z := by
  refine NatTrans.ext (funext fun b => ?_)
  change (pinComp X x y z).app b ≫ ((pinned (X.cells 1)).map _).app b =
    (zeroSliceMap' (X.compSecond x y z)).app b ≫ (pinHom X _ _).app b
  dsimp only [pinComp, pinHom, compSecond, hoPullbackFunctor.map, zeroSliceMap', Bridge.pinned,
    hoPullbackRows, Functor.whiskerLeft_app]
  erw [hoPullback.map_comp, hoPullback.map_comp]
  refine hoPullback.map_congr _ _ ?_ ?_ ?_
  · exact (curry_map_comp_cellsLevel X (SimplexCategory.δ (0 : Fin 3)).op b).symm
  · refine ((SSet.const_comp _ _).trans (congrArg SSet.const (funext fun (v : Fin 2) => ?_))).trans
      (Category.id_comp _).symm
    fin_cases v <;> rfl
  · refine vertexPower.hom_ext fun (v : Fin 2) => ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (vertexPower.lift_π (a := op ⦋1⦌) _ v))).symm)
    fin_cases v
    · exact vertexPower.lift_π (a := op ⦋2⦌) _ _
    · exact vertexPower.lift_π (a := op ⦋2⦌) _ _
  all_goals
    rw [← NatTrans.comp_app, ← NatTrans.comp_app]
    congr 1
    all_goals ext : 1
    all_goals simp [SimplicialObject.δ, ← Functor.map_comp, ← op_comp, SimplexCategory.const_comp]
    all_goals rfl

/-- The pinned triangle of a witness has the side `compComposite`. -/
theorem pinComp_δ_one (x y z : X.Obj) :
    pinComp X x y z ≫ (pinned (X.cells 1)).map (SimplexCategory.δ (1 : Fin 3)).op =
      zeroSliceMap' (X.compComposite x y z) ≫ pinHom X x z := by
  refine NatTrans.ext (funext fun b => ?_)
  change (pinComp X x y z).app b ≫ ((pinned (X.cells 1)).map _).app b =
    (zeroSliceMap' (X.compComposite x y z)).app b ≫ (pinHom X _ _).app b
  dsimp only [pinComp, pinHom, compComposite, hoPullbackFunctor.map, zeroSliceMap', Bridge.pinned,
    hoPullbackRows, Functor.whiskerLeft_app]
  erw [hoPullback.map_comp, hoPullback.map_comp]
  refine hoPullback.map_congr _ _ ?_ ?_ ?_
  · exact (curry_map_comp_cellsLevel X (SimplexCategory.δ (1 : Fin 3)).op b).symm
  · refine ((SSet.const_comp _ _).trans (congrArg SSet.const (funext fun (v : Fin 2) => ?_))).trans
      (Category.id_comp _).symm
    fin_cases v <;> rfl
  · refine vertexPower.hom_ext fun (v : Fin 2) => ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (vertexPower.lift_π (a := op ⦋1⦌) _ v))).symm)
    fin_cases v
    · exact vertexPower.lift_π (a := op ⦋2⦌) _ _
    · exact vertexPower.lift_π (a := op ⦋2⦌) _ _
  all_goals
    rw [← NatTrans.comp_app, ← NatTrans.comp_app]
    congr 1
    all_goals ext : 1
    all_goals simp [SimplicialObject.δ, ← Functor.map_comp, ← op_comp, SimplexCategory.const_comp]
    all_goals rfl

/-- The marks of a pinned arrow between two objects are those of the objects. -/
theorem marksOf_pinHom (x y : X.Obj) (g : ((X.homSpace x y).zeroSlice _⦋0⦌) _⦋0⦌) :
    marksOf (W := X.cells 1) (a := 1) (((pinHom X x y).app (op ⦋0⦌)).app (op ⦋0⦌) g) =
      ![levelObject x, levelObject y] :=
  congrArg (fun t => t.app (op ⦋0⦌) g) (hoPullback.map_snd
    ((cellsLevel X (op ⦋1⦌)).app (op ⦋0⦌))
    ((marksPoint X (a := 1) ![levelObject x, levelObject y]).app (op ⦋0⦌))
    ((endsBack X).app (op ⦋0⦌))
    (congrArg (fun t => t.app (op ⦋0⦌)) (ends_comp_endsBack X))
    (congrArg (fun t => t.app (op ⦋0⦌)) (objPoints_comp_endsBack X x y)))

end BraidedDualizability.Reading

end
