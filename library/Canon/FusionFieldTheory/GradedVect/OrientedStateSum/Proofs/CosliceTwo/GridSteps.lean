/-
Steps of the grids with pinned ends.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.ClosedEdges
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.CartesianReduction

/-!
# Steps of the grids with pinned ends

Cells over grids give, at each number of steps of the first direction, the steps in the second
direction whose end and start are pinned, the end first.

## Main definitions

* `FusionFieldTheory.CosliceTwo.endSteps`, `unitSteps`: steps with pinned end, and pinned ends.
* `FusionFieldTheory.CosliceTwo.unitStepsMap`: their maps.
-/

open CategoryTheory Simplicial Opposite HigherCat
open FusionFieldTheory.Codiagonal (pairHom)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- The grids with a given height, as the steps vary. -/
abbrev gridLine (s : SimplexCategory) : SimplexCategoryᵒᵖ ⥤ (Fin 2 → SimplexCategory)ᵒᵖ :=
  (withSecond s).op

/-- A vertex of a step of the grids. -/
def gridLineStep (j : Fin 2) : gridLine ⦋1⦌ ⟶ gridLine ⦋0⦌ where
  app r := gridStep r.unop j
  naturality r r' f := by
    refine (op_comp ..).symm.trans (Eq.trans ?_ (op_comp ..))
    exact congrArg Quiver.Hom.op ((Codiagonal.pairHom_comp _ _ _ _).trans
      (Eq.trans (by simp) (Codiagonal.pairHom_comp _ _ _ _).symm))

variable {X X' X'' : NUpleSimplicialSpace.{0} 2} {A B A' B' A'' B'' : SimplexCategoryᵒᵖ ⥤ SSet.{0}}

/-- A vertex of the steps of cells over grids. -/
abbrev stepVertex (X : NUpleSimplicialSpace.{0} 2) (j : Fin 2) :
    gridLine ⦋1⦌ ⋙ X ⟶ gridLine ⦋0⦌ ⋙ X :=
  Functor.whiskerRight (gridLineStep j) X

/-- Steps with pinned end. -/
abbrev endSteps (b : B ⟶ gridLine ⦋0⦌ ⋙ X) : SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  hoPullbackFunctor (stepVertex X 1) b

/-- The start of a step with pinned end. -/
abbrev endStepsStart (b : B ⟶ gridLine ⦋0⦌ ⋙ X) : endSteps b ⟶ gridLine ⦋0⦌ ⋙ X :=
  hoPullbackFunctor.fst _ _ ≫ stepVertex X 0

/-- **Steps with pinned ends.** -/
abbrev unitSteps (a : A ⟶ gridLine ⦋0⦌ ⋙ X) (b : B ⟶ gridLine ⦋0⦌ ⋙ X) :
    SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  hoPullbackFunctor (endStepsStart b) a

/-- The pin at the start. -/
abbrev unitStepsStart (a : A ⟶ gridLine ⦋0⦌ ⋙ X) (b : B ⟶ gridLine ⦋0⦌ ⋙ X) :
    unitSteps a b ⟶ A :=
  hoPullbackFunctor.snd _ _

/-- The vertices of steps commute with maps of cells. -/
theorem stepVertex_map (F : X ⟶ X') (j : Fin 2) :
    stepVertex X j ≫ Functor.whiskerLeft _ F = Functor.whiskerLeft _ F ≫ stepVertex X' j :=
  NatTrans.ext (funext fun _ ↦ F.naturality _)

variable {a : A ⟶ gridLine ⦋0⦌ ⋙ X} {b : B ⟶ gridLine ⦋0⦌ ⋙ X} {a' : A' ⟶ gridLine ⦋0⦌ ⋙ X'}
  {b' : B' ⟶ gridLine ⦋0⦌ ⋙ X'}

/-- Steps with pinned end move along maps of cells and pins. -/
abbrev endStepsMap (F : X ⟶ X') (β : B ⟶ B') (hb : b ≫ Functor.whiskerLeft _ F = β ≫ b') :
    endSteps b ⟶ endSteps b' :=
  hoPullbackFunctor.map (Functor.whiskerLeft _ F) β (Functor.whiskerLeft _ F) (stepVertex_map F 1)
    hb

/-- The start of a moved step is the moved start. -/
theorem endStepsMap_start (F : X ⟶ X') (β : B ⟶ B')
    (hb : b ≫ Functor.whiskerLeft _ F = β ≫ b') :
    endStepsStart b ≫ Functor.whiskerLeft _ F = endStepsMap F β hb ≫ endStepsStart b' := by
  rw [Category.assoc, stepVertex_map]
  refine ((Category.assoc _ _ _).symm.trans ?_).trans (Category.assoc _ _ _)
  exact congrArg (· ≫ _) (NatTrans.ext (funext fun r ↦ (hoPullback.map_fst _ _ _
    (NatTrans.congr_app (stepVertex_map F 1) r) (NatTrans.congr_app hb r)).symm))

/-- **Steps with pinned ends move along maps of cells and pins.** -/
abbrev unitStepsMap (F : X ⟶ X') (α : A ⟶ A') (β : B ⟶ B')
    (ha : a ≫ Functor.whiskerLeft _ F = α ≫ a') (hb : b ≫ Functor.whiskerLeft _ F = β ≫ b') :
    unitSteps a b ⟶ unitSteps a' b' :=
  hoPullbackFunctor.map (endStepsMap F β hb) α (Functor.whiskerLeft _ F)
    (endStepsMap_start F β hb) ha

/-- A step of the grids which does not move. -/
def gridLineDegenerate : gridLine ⦋0⦌ ⟶ gridLine ⦋1⦌ where
  app r := (pairHom (𝟙 r.unop) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).op
  naturality r r' f := by
    refine (op_comp ..).symm.trans (Eq.trans ?_ (op_comp ..))
    exact congrArg Quiver.Hom.op ((Codiagonal.pairHom_comp _ _ _ _).trans
      (Eq.trans (by simp) (Codiagonal.pairHom_comp _ _ _ _).symm))

/-- A step which does not move has its vertices at the point. -/
theorem gridLineDegenerate_step (j : Fin 2) : gridLineDegenerate ≫ gridLineStep j = 𝟙 _ :=
  NatTrans.ext (funext fun _ ↦ (op_comp ..).symm.trans
    ((congrArg Quiver.Hom.op ((Codiagonal.pairHom_comp _ _ _ _).trans (congrArg₂ pairHom
      (Category.id_comp _) (hom_zero_ext _ _)))).trans (congrArg Quiver.Hom.op
        (Codiagonal.pairHom_id _ _))))

/-- A vertex of a step which does not move is the cell. -/
theorem gridLineDegenerate_vertex (X : NUpleSimplicialSpace.{0} 2) (j : Fin 2) :
    Functor.whiskerRight gridLineDegenerate X ≫ stepVertex X j = 𝟙 _ := by
  rw [← Functor.whiskerRight_comp, gridLineDegenerate_step, Functor.whiskerRight_id']

variable {W W' : NUpleSimplicialSpace.{0} 2}

/-- The cells under `b₀` as steps which do not move. -/
abbrev endStepsUnit (b₀ : W ⟶ X) :
    gridLine ⦋0⦌ ⋙ W ⟶ endSteps (Functor.whiskerLeft (gridLine ⦋0⦌) b₀) :=
  hoPullbackFunctor.lift
    (a := Functor.whiskerLeft (gridLine ⦋0⦌) b₀ ≫ Functor.whiskerRight gridLineDegenerate X)
    (b := 𝟙 _) (f := stepVertex X 1) (g := Functor.whiskerLeft (gridLine ⦋0⦌) b₀)
    (by rw [Category.assoc, gridLineDegenerate_vertex, Category.comp_id, Category.id_comp])

/-- A step which does not move starts at its cell. -/
theorem endStepsUnit_start (b₀ : W ⟶ X) :
    endStepsUnit b₀ ≫ endStepsStart (Functor.whiskerLeft (gridLine ⦋0⦌) b₀) =
      Functor.whiskerLeft (gridLine ⦋0⦌) b₀ := by
  have e : endStepsUnit b₀ ≫ hoPullbackFunctor.fst _ _ =
      Functor.whiskerLeft (gridLine ⦋0⦌) b₀ ≫ Functor.whiskerRight gridLineDegenerate X := by
    have h : (Functor.whiskerLeft (gridLine ⦋0⦌) b₀ ≫ Functor.whiskerRight gridLineDegenerate X) ≫
        stepVertex X 1 = 𝟙 _ ≫ Functor.whiskerLeft (gridLine ⦋0⦌) b₀ := by
      rw [Category.assoc, gridLineDegenerate_vertex, Category.comp_id, Category.id_comp]
    exact NatTrans.ext (funext fun r ↦ hoPullback.lift_fst (NatTrans.congr_app h r))
  rw [← Category.assoc, e, Category.assoc, gridLineDegenerate_vertex, Category.comp_id]

/-- **Pins which are cells under `b₀` as steps which do not move.** -/
abbrev unitStepsUnit (b₀ : W ⟶ X) (t : A ⟶ gridLine ⦋0⦌ ⋙ W)
    (h : t ≫ Functor.whiskerLeft (gridLine ⦋0⦌) b₀ = a) :
    A ⟶ unitSteps a (Functor.whiskerLeft (gridLine ⦋0⦌) b₀) :=
  hoPullbackFunctor.lift (a := t ≫ endStepsUnit b₀) (b := 𝟙 A)
    (f := endStepsStart (Functor.whiskerLeft (gridLine ⦋0⦌) b₀)) (g := a)
    (by rw [Category.assoc, endStepsUnit_start, h, Category.id_comp])

/-- A step which does not move starts at its pin. -/
theorem unitStepsUnit_start (b₀ : W ⟶ X) (t : A ⟶ gridLine ⦋0⦌ ⋙ W)
    (h : t ≫ Functor.whiskerLeft (gridLine ⦋0⦌) b₀ = a) :
    unitStepsUnit b₀ t h ≫ unitStepsStart a _ = 𝟙 A := by
  have h' : (t ≫ endStepsUnit b₀) ≫ endStepsStart _ = 𝟙 A ≫ a := by
    rw [Category.assoc, endStepsUnit_start, h, Category.id_comp]
  exact NatTrans.ext (funext fun r ↦ hoPullback.lift_snd (NatTrans.congr_app h' r))

/-- A square of cells along the lines of the grids. -/
theorem whiskerLeft_line_comm {b₀ : W ⟶ X} {b₀' : W' ⟶ X'} {F : X ⟶ X'} {w : W ⟶ W'}
    (hw : b₀ ≫ F = w ≫ b₀') :
    Functor.whiskerLeft (gridLine ⦋0⦌) b₀ ≫ Functor.whiskerLeft (gridLine ⦋0⦌) F =
      Functor.whiskerLeft (gridLine ⦋0⦌) w ≫ Functor.whiskerLeft (gridLine ⦋0⦌) b₀' := by
  rw [← Functor.whiskerLeft_comp, hw, Functor.whiskerLeft_comp]

/-- Steps which do not move go to steps which do not move. -/
theorem unitStepsUnit_map {b₀ : W ⟶ X} {b₀' : W' ⟶ X'} {t : A ⟶ gridLine ⦋0⦌ ⋙ W}
    {t' : A' ⟶ gridLine ⦋0⦌ ⋙ W'} {h : t ≫ Functor.whiskerLeft (gridLine ⦋0⦌) b₀ = a}
    {h' : t' ≫ Functor.whiskerLeft (gridLine ⦋0⦌) b₀' = a'} (F : X ⟶ X') (α : A ⟶ A')
    (w : W ⟶ W') (ha : a ≫ Functor.whiskerLeft _ F = α ≫ a') (hw : b₀ ≫ F = w ≫ b₀')
    (ht : t ≫ Functor.whiskerLeft _ w = α ≫ t') :
    unitStepsUnit b₀ t h ≫ unitStepsMap F α (Functor.whiskerLeft _ w) ha
        (whiskerLeft_line_comm hw) =
      α ≫ unitStepsUnit b₀' t' h' := by
  have h₁ : (α ≫ t' ≫ endStepsUnit b₀') ≫ endStepsStart _ = (α ≫ 𝟙 A') ≫ a' := by
    rw [Category.assoc, Category.assoc, endStepsUnit_start, h', Category.comp_id]
  have hd : Functor.whiskerRight gridLineDegenerate X ≫ Functor.whiskerLeft _ F =
      Functor.whiskerLeft _ F ≫ Functor.whiskerRight gridLineDegenerate X' :=
    NatTrans.ext (funext fun _ ↦ F.naturality _)
  have e : endStepsUnit b₀ ≫ endStepsMap F (Functor.whiskerLeft _ w)
      (whiskerLeft_line_comm hw) =
      Functor.whiskerLeft _ w ≫ endStepsUnit b₀' := by
    have hw' : (Functor.whiskerLeft (gridLine ⦋0⦌) b₀' ≫
        Functor.whiskerRight gridLineDegenerate X') ≫ stepVertex X' 1 =
          𝟙 _ ≫ Functor.whiskerLeft (gridLine ⦋0⦌) b₀' := by
      rw [Category.assoc, gridLineDegenerate_vertex, Category.comp_id, Category.id_comp]
    refine (hoPullbackFunctor_lift_comp_map _ _ _ _ _ _
      (show (Functor.whiskerLeft (gridLine ⦋0⦌) w ≫ Functor.whiskerLeft (gridLine ⦋0⦌) b₀' ≫
          Functor.whiskerRight gridLineDegenerate X') ≫ stepVertex X' 1 =
            (Functor.whiskerLeft (gridLine ⦋0⦌) w ≫ 𝟙 _) ≫ Functor.whiskerLeft (gridLine ⦋0⦌) b₀' by
        rw [Category.assoc, hw', Category.assoc]) ?_
        ((Category.id_comp _).trans (Category.comp_id _).symm)).trans
        (NatTrans.ext (funext fun r ↦ ?_))
    · rw [Category.assoc, hd, ← Category.assoc, ← Functor.whiskerLeft_comp, hw,
        Functor.whiskerLeft_comp, Category.assoc]
    · exact (hoPullback.comp_lift (NatTrans.congr_app hw' r) _).symm
  refine (hoPullbackFunctor_lift_comp_map _ _ _ _ _ _ h₁ ?_
    ((Category.id_comp α).trans (Category.comp_id α).symm)).trans
    (NatTrans.ext (funext fun r ↦ ?_))
  · rw [Category.assoc, e, ← Category.assoc, ht, Category.assoc]
  · exact (hoPullback.comp_lift (NatTrans.congr_app
        (show (t' ≫ endStepsUnit b₀') ≫ endStepsStart _ = 𝟙 A' ≫ a' by
          rw [Category.assoc, endStepsUnit_start, h', Category.id_comp]) r) _).symm

end FusionFieldTheory.CosliceTwo
