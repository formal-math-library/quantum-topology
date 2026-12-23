/-
Arrows of the hub whose pinned edges are sides of values.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.HubLegs
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.EndSquares
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SideTransport
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedHub
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutLegs
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.MovingEnds
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.HomBridge

/-!
# Arrows on pinned sides

An arrow between objects of a hub, read as a pinned edge, may be the pinned side of values read
in the hub.  Then its edge is the value over the whole interval and its paths are those of the
head at the two vertices, so on legs through its objects it is an edge with ends on the legs.

## Main results

* `FusionFieldTheory.CosliceTwo.homSpace_fst_of_pins`: **the edge.**
* `FusionFieldTheory.CosliceTwo.homSpace_path_of_pins`: **the paths.**
* `FusionFieldTheory.CosliceTwo.toLegsHom_of_pins`: **both, on the legs.**
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open CartesianMonoidalCategory (lift fst snd)
open FusionFieldTheory.Codiagonal (pairIndex pairHom IsBelow)
open FusionFieldTheory.Dualizable (pairPins placeInv endsInv)

noncomputable section

namespace HigherCat

/-- Five maps, bracketed afresh. -/
theorem assoc_five {C : Type*} [Category C] {a b c d e f : C} (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d)
    (s : d ⟶ e) (t : e ⟶ f) : (p ≫ q) ≫ r ≫ s ≫ t = (p ≫ q ≫ r ≫ s) ≫ t := by
  simp

variable {J : Type*} [Category J] {F G H F' G' H' : J ⥤ SSet.{0}} {f : F ⟶ H} {g : G ⟶ H}
  {f' : F' ⟶ H'} {g' : G' ⟶ H'}

/-- The first components of operators of a levelwise fibre product. -/
theorem hoPullbackFunctor_map_fst {j j' : J} (φ : j ⟶ j') :
    (hoPullbackFunctor f g).map φ ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫ F.map φ :=
  hoPullback.map_fst _ _ _ (f.naturality φ).symm (g.naturality φ).symm

/-- The paths of operators of a levelwise fibre product. -/
theorem hoPullbackFunctor_map_path {j j' : J} (φ : j ⟶ j') :
    (hoPullbackFunctor f g).map φ ≫ hoPullback.path _ _ =
      hoPullback.path _ _ ≫ (ihom (Δ[1] : SSet.{0})).map (H.map φ) :=
  hoPullback.map_path _ _ _ (f.naturality φ).symm (g.naturality φ).symm

variable (a : F ⟶ F') (b : G ⟶ G') (c : H ⟶ H') (h₁ : f ≫ c = a ≫ f') (h₂ : g ≫ c = b ≫ g')
  (j : J)

/-- The first components of a map of levelwise fibre products. -/
theorem hoPullbackFunctor_app_fst :
    (hoPullbackFunctor.map a b c h₁ h₂).app j ≫ hoPullback.fst _ _ =
      hoPullback.fst _ _ ≫ a.app j :=
  hoPullback.map_fst _ _ _ (NatTrans.congr_app h₁ j) (NatTrans.congr_app h₂ j)

/-- The paths of a map of levelwise fibre products. -/
theorem hoPullbackFunctor_app_path :
    (hoPullbackFunctor.map a b c h₁ h₂).app j ≫ hoPullback.path _ _ =
      hoPullback.path _ _ ≫ (ihom (Δ[1] : SSet.{0})).map (c.app j) :=
  hoPullback.map_path _ _ _ (NatTrans.congr_app h₁ j) (NatTrans.congr_app h₂ j)

end HigherCat

namespace FusionFieldTheory.CosliceTwo

section Levels

variable (X : NUpleSimplicialSpace.{0} 2) {x x' : X.Obj} {W : SSet.{0}}
  (σ : W ⟶ (X.homSpace x x').obj (op (zeroIndex 1)))

/-- The edge of an arrow read as a pinned edge. -/
theorem pairPins_fst :
    (σ ≫ objLevel _ ≫ (pairPins X x x').app (op ⦋0⦌)) ≫ hoPullback.fst _ _ =
      σ ≫ hoPullback.fst _ _ ≫
        (X.curry.obj (op ⦋1⦌)).map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op ≫
          (placeInv X (op ⦋1⦌)).app (op ⦋0⦌) := by
  let θ := (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op
  have e₁ : (X.homSpace x x').map θ ≫ hoPullback.fst _ _ =
      hoPullback.fst _ _ ≫ (X.curry.obj (op ⦋1⦌)).map θ :=
    hoPullbackFunctor_map_fst θ
  have e₂ : (pairPins X x x').app (op ⦋0⦌) ≫ hoPullback.fst _ _ =
      hoPullback.fst _ _ ≫ (placeInv X (op ⦋1⦌)).app (op ⦋0⦌) :=
    hoPullbackFunctor_app_fst (placeInv X (op ⦋1⦌)) (Dualizable.pairMark X x x') (endsInv X)
      (Dualizable.ends_comp_endsInv X) (Dualizable.objPoints_comp_endsInv X x x') (op ⦋0⦌)
  refine (Category.assoc _ _ _).trans (congrArg (σ ≫ ·) ((Category.assoc _ _ _).trans ?_))
  refine (congrArg ((X.homSpace x x').map θ ≫ ·) e₂).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact (congrArg (· ≫ (placeInv X (op ⦋1⦌)).app (op ⦋0⦌)) e₁).trans (Category.assoc _ _ _)

/-- The paths of an arrow read as a pinned edge. -/
theorem pairPins_path :
    uncurry ((σ ≫ objLevel _ ≫ (pairPins X x x').app (op ⦋0⦌)) ≫ hoPullback.path _ _) =
      uncurry (σ ≫ hoPullback.path _ _) ≫
        ((X.curry.obj (op ⦋0⦌)).map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op ⊗ₘ
          (X.curry.obj (op ⦋0⦌)).map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op) ≫
          (endsInv X).app (op ⦋0⦌) := by
  let θ := (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op
  have e₁ : (X.homSpace x x').map θ ≫ hoPullback.path _ _ = hoPullback.path _ _ ≫
      (ihom (Δ[1] : SSet.{0})).map ((X.curry.obj (op ⦋0⦌) ⊗ X.curry.obj (op ⦋0⦌)).map θ) :=
    hoPullbackFunctor_map_path θ
  have e₂ : (pairPins X x x').app (op ⦋0⦌) ≫ hoPullback.path _ _ =
      hoPullback.path _ _ ≫ (ihom (Δ[1] : SSet.{0})).map ((endsInv X).app (op ⦋0⦌)) :=
    hoPullbackFunctor_app_path (placeInv X (op ⦋1⦌)) (Dualizable.pairMark X x x') (endsInv X)
      (Dualizable.ends_comp_endsInv X) (Dualizable.objPoints_comp_endsInv X x x') (op ⦋0⦌)
  have e : (σ ≫ (X.homSpace x x').map θ ≫ (pairPins X x x').app (op ⦋0⦌)) ≫
      hoPullback.path _ _ = (σ ≫ hoPullback.path _ _) ≫
        (ihom (Δ[1] : SSet.{0})).map ((X.curry.obj (op ⦋0⦌) ⊗ X.curry.obj (op ⦋0⦌)).map θ) ≫
          (ihom (Δ[1] : SSet.{0})).map ((endsInv X).app (op ⦋0⦌)) := by
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (σ ≫ ·) ((Category.assoc _ _ _).trans ?_)
    refine (congrArg ((X.homSpace x x').map θ ≫ ·) e₂).trans
      ((Category.assoc _ _ _).symm.trans ?_)
    exact (congrArg (· ≫ (ihom (Δ[1] : SSet.{0})).map ((endsInv X).app (op ⦋0⦌))) e₁).trans
      (Category.assoc _ _ _)
  exact (congrArg uncurry (e.trans (congrArg ((σ ≫ hoPullback.path _ _) ≫ ·)
    ((ihom (Δ[1] : SSet.{0})).map_comp _ _).symm))).trans (uncurry_natural_right _ _)

/-- The index of the cells over that of the levels. -/
def cellsZero (s : SimplexCategory) :
    (consFunctor 1).obj (s, zeroIndex 1) ⟶ (cellIndexFunctor 1 2).obj (s, ⦋0⦌) :=
  fun i ↦ match i with
    | 0 => 𝟙 s
    | 1 => 𝟙 ⦋0⦌

/-- The levels among the pinned cells are a retract. -/
theorem placeInv_cellsZero (s : SimplexCategory) :
    (X.curry.obj (op s)).map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op ≫
        (placeInv X (op s)).app (op ⦋0⦌) ≫ X.map (cellsZero s).op = 𝟙 _ := by
  refine ((congrArg (_ ≫ ·) (X.map_comp _ _).symm).trans (X.map_comp _ _).symm).trans
    (Eq.trans (congrArg X.map (Quiver.Hom.unop_inj (funext fun i ↦ ?_))) (X.map_id _))
  fin_cases i
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
  · exact SimplexCategory.isTerminalZero.hom_ext _ _

end Levels

section Sides

variable {X : NUpleSimplicialSpace.{0} 2} {C : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (φ : stepSpace C ⟶ X.cells 1)
  {H : HigherCat.decalage (firstLine.op ⋙ C) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ firstLine.op ⋙ C}
  (hH : IsHead H) {W : SSet.{0}} {R : RectangleMaps C W ⦋1⦌}
  {μ : (⦋0⦌ ⟶ ⦋1⦌) → levelPoint (stepSpace C) 0} (hR : R.HasVertices μ)
  {x x' : X.Obj} {σ : W ⟶ (X.homSpace x x').obj (op (zeroIndex 1))}
  (hσ : σ ≫ objLevel (X.homSpace x x') ≫ (pairPins X x x').app (op ⦋0⦌) =
    pinnedSide hH hR ≫ ((Bridge.pinnedMap φ).app (op ⦋1⦌)).app (op ⦋0⦌))

/-- A reading of the cells, read at the levels. -/
abbrev levelReading (s : SimplexCategory) :
    C.obj (op (pairIndex ⦋0⦌ s)) ⟶ (X.curry.obj (op s)).obj (op (zeroIndex 1)) :=
  (φ.app (op s)).app (op ⦋0⦌) ≫ X.map (cellsZero s).op

include hσ in
/-- **The edge**: the value over the whole interval, read at the levels. -/
theorem homSpace_fst_of_pins :
    σ ≫ hoPullback.fst _ _ =
      R.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌) (isBelow_lastVertex _) ≫
        levelReading φ ⦋1⦌ := by
  let y := R.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (SimplexCategory.mkOfLe 0 1 (by decide))
    (isBelow_vertexLe (mkOfLe_le (by decide) le_rfl))
  have q : pinnedSide hH hR ≫ hoPullback.fst _ _ = y := by
    unfold pinnedSide pinFamily
    exact hoPullback.mk_fst ..
  have e₁ : (pinnedSide hH hR ≫ ((Bridge.pinnedMap φ).app (op ⦋1⦌)).app (op ⦋0⦌)) ≫
      hoPullback.fst _ _ = y ≫ (φ.app (op ⦋1⦌)).app (op ⦋0⦌) :=
    ((Category.assoc _ _ _).trans (congrArg (pinnedSide hH hR ≫ ·)
      (NatTrans.congr_app (NatTrans.congr_app (Bridge.pinnedMap_comp_pinnedι φ)
        (op ⦋1⦌)) (op ⦋0⦌)))).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) q))
  have e₂ := congrArg (· ≫ X.map (cellsZero ⦋1⦌).op)
    ((pairPins_fst X σ).symm.trans ((congrArg (· ≫ hoPullback.fst _ _) hσ).trans e₁))
  refine ((Category.comp_id _).symm.trans (congrArg ((σ ≫ hoPullback.fst _ _) ≫ ·)
    (placeInv_cellsZero X ⦋1⦌).symm)).trans ?_
  refine (assoc_five _ _ _ _ _).trans (e₂.trans ((Category.assoc _ _ _).trans ?_))
  exact congrArg (· ≫ levelReading φ ⦋1⦌) (R.map_congr rfl
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i <;> rfl))) _ _)

include hσ in
/-- **The paths**: those of the head at the two vertices, read at the levels. -/
theorem homSpace_path_of_pins :
    σ ≫ hoPullback.path _ _ = pairPaths fun v ↦
      R.map (headRect v) (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (isBelow_headRect v) ≫
        curry ((β_ _ _).hom ≫ H.app (op ⦋0⦌) ≫ levelReading φ ⦋0⦌) := by
  let m := (X.curry.obj (op ⦋0⦌)).map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op
  let P := fun v ↦ (sideVertices hH hR).path v ≫ (φ.app (op ⦋0⦌)).app (op ⦋0⦌)
  have q : pinnedSide hH hR ≫ hoPullback.path _ _ =
      curry (vertexPower.lift (op ⦋1⦌) (sideVertices hH hR).path) := by
    unfold pinnedSide pinFamily
    exact hoPullback.mk_path ..
  have e₁ : uncurry ((pinnedSide hH hR ≫
      ((Bridge.pinnedMap φ).app (op ⦋1⦌)).app (op ⦋0⦌)) ≫ hoPullback.path _ _) =
      vertexPower.lift (op ⦋1⦌) P := by
    refine (congrArg uncurry ((Category.assoc _ _ _).trans
      ((congrArg (pinnedSide hH hR ≫ ·) (hoPullback.map_path _ _ _
        (NatTrans.congr_app (NatTrans.congr_app (vertexLeg_naturality φ) (op ⦋1⦌)) (op ⦋0⦌))
        (NatTrans.congr_app (NatTrans.congr_app (markLeg_naturality φ) (op ⦋1⦌)) (op ⦋0⦌)))).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) q))))).trans ?_
    refine (uncurry_natural_right _ _).trans ?_
    refine (congrArg (· ≫ _) (uncurry_curry _)).trans ?_
    exact vertexPower.hom_ext fun v ↦ rfl
  have e₂ : uncurry (σ ≫ hoPullback.path _ _) ≫ (m ⊗ₘ m) ≫
      (endsInv X).app (op ⦋0⦌) = vertexPower.lift (op ⦋1⦌) P :=
    (pairPins_path X σ).symm.trans
      ((congrArg (fun t ↦ uncurry (t ≫ hoPullback.path _ _)) hσ).trans e₁)
  have e₃ : ∀ v, P v ≫ X.map (cellsZero ⦋0⦌).op = (Δ[1] : SSet.{0}) ◁
      R.map (headRect v) (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (isBelow_headRect v) ≫
        (β_ _ _).hom ≫ H.app (op ⦋0⦌) ≫ levelReading φ ⦋0⦌ := by
    intro v
    refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    rw [← Category.assoc ((Δ[1] : SSet.{0}) ◁ _)]
    refine congrArg (· ≫ H.app (op ⦋0⦌) ≫ levelReading φ ⦋0⦌) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [CartesianMonoidalCategory.lift_fst]
      simp
      exact congrArg (snd _ _ ≫ ·) (R.map_congr (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun i ↦ by fin_cases i <;> fin_cases v <;> rfl))) (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i <;> fin_cases v <;> rfl))) _ _)
    · exact (CartesianMonoidalCategory.lift_snd _ _).trans
        (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (CartesianMonoidalCategory.whiskerRight_snd _ _)).trans
            (CartesianMonoidalCategory.braiding_hom_snd _ _))).symm)
  refine uncurry_injective (Eq.trans ?_ (uncurry_curry _).symm)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine Eq.trans ?_ ((e₃ 0).trans ((congrArg (_ ≫ ·) (uncurry_curry _).symm).trans
      ((uncurry_natural_left _ _).symm.trans (CartesianMonoidalCategory.lift_fst _ _).symm)))
    refine Eq.trans ?_ (congrArg (· ≫ X.map (cellsZero ⦋0⦌).op)
      (vertexPower.lift_π P (0 : Fin 2)))
    refine Eq.trans ?_ (congrArg (fun t ↦ (t ≫ vertexPower.π (op ⦋1⦌) _ (0 : Fin 2)) ≫
      X.map (cellsZero ⦋0⦌).op) e₂)
    have hE : (endsInv X).app (op ⦋0⦌) ≫ vertexPower.π (op ⦋1⦌) _ (0 : Fin 2) =
        fst _ _ ≫ (placeInv X (op ⦋0⦌)).app (op ⦋0⦌) := vertexPower.lift_π _ _
    refine Eq.trans ?_ (congrArg (· ≫ X.map (cellsZero ⦋0⦌).op)
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hE)))).symm)
    refine Eq.trans ?_ (congrArg (fun t ↦ (_ ≫ t) ≫ X.map (cellsZero ⦋0⦌).op)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (placeInv X (op ⦋0⦌)).app (op ⦋0⦌))
        (CartesianMonoidalCategory.tensorHom_fst _ _)).trans (Category.assoc _ _ _)))).symm
    refine Eq.trans ?_ (assoc_five _ _ _ _ _)
    exact ((congrArg ((uncurry (σ ≫ hoPullback.path _ _) ≫ fst _ _) ≫ ·)
      (placeInv_cellsZero X ⦋0⦌)).trans (Category.comp_id _)).symm
  · refine Eq.trans ?_ ((e₃ 1).trans ((congrArg (_ ≫ ·) (uncurry_curry _).symm).trans
      ((uncurry_natural_left _ _).symm.trans (CartesianMonoidalCategory.lift_snd _ _).symm)))
    refine Eq.trans ?_ (congrArg (· ≫ X.map (cellsZero ⦋0⦌).op)
      (vertexPower.lift_π P (1 : Fin 2)))
    refine Eq.trans ?_ (congrArg (fun t ↦ (t ≫ vertexPower.π (op ⦋1⦌) _ (1 : Fin 2)) ≫
      X.map (cellsZero ⦋0⦌).op) e₂)
    have hE : (endsInv X).app (op ⦋0⦌) ≫ vertexPower.π (op ⦋1⦌) _ (1 : Fin 2) =
        snd _ _ ≫ (placeInv X (op ⦋0⦌)).app (op ⦋0⦌) := vertexPower.lift_π _ _
    refine Eq.trans ?_ (congrArg (· ≫ X.map (cellsZero ⦋0⦌).op)
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hE)))).symm)
    refine Eq.trans ?_ (congrArg (fun t ↦ (_ ≫ t) ≫ X.map (cellsZero ⦋0⦌).op)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (placeInv X (op ⦋0⦌)).app (op ⦋0⦌))
        (CartesianMonoidalCategory.tensorHom_snd _ _)).trans (Category.assoc _ _ _)))).symm
    refine Eq.trans ?_ (assoc_five _ _ _ _ _)
    exact ((congrArg ((uncurry (σ ≫ hoPullback.path _ _) ≫ snd _ _) ≫ ·)
      (placeInv_cellsZero X ⦋0⦌)).trans (Category.comp_id _)).symm

include hσ in
/-- **An arrow on legs whose pinned edge is a side of values**: its edge and its paths. -/
theorem toLegsHom_of_pins {F : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {l : F ⟶ X.curry _⦋0⦌}
    {cx cx' : (Functor.const _).obj Δ[0] ⟶ F}
    (hx : cx ≫ l = X.objPoint x ≫ (curryMap (𝟙 X)).app (op ⦋0⦌))
    (hx' : cx' ≫ l = X.objPoint x' ≫ (curryMap (𝟙 X)).app (op ⦋0⦌)) :
    (σ ≫ (Handles.toLegsHom (𝟙 X) hx hx').app (op (zeroIndex 1))) ≫ hoPullback.fst _ _ =
        R.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌) (isBelow_lastVertex _) ≫
          levelReading φ ⦋1⦌ ∧
      (σ ≫ (Handles.toLegsHom (𝟙 X) hx hx').app (op (zeroIndex 1))) ≫ hoPullback.path _ _ =
        pairPaths fun v ↦
          R.map (headRect v) (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (isBelow_headRect v) ≫
            curry ((β_ _ _).hom ≫ H.app (op ⦋0⦌) ≫ levelReading φ ⦋0⦌) := by
  refine ⟨(Category.assoc _ _ _).trans (Eq.trans (congrArg (σ ≫ ·) ?_)
      (homSpace_fst_of_pins φ hH hR hσ)),
    (Category.assoc _ _ _).trans (Eq.trans (congrArg (σ ≫ ·) ?_)
      (homSpace_path_of_pins φ hH hR hσ))⟩
  · refine (hoPullbackFunctor_app_fst _ _ _ _ _ _).trans ?_
    exact (congrArg (_ ≫ ·) (congrArg (fun t : X.curry ⟶ X.curry ↦
      (t.app (op ⦋1⦌)).app _) (curryMap_id X))).trans (Category.comp_id _)
  · refine (hoPullbackFunctor_app_path _ _ _ _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)
    refine Eq.trans (congrArg (ihom (Δ[1] : SSet.{0})).map ?_) ((ihom _).map_id _)
    exact (congrArg (fun t : X.curry ⟶ X.curry ↦ (t.app (op ⦋0⦌) ⊗ₘ t.app (op ⦋0⦌)).app _)
      (curryMap_id X)).trans (NatTrans.congr_app (id_tensorHom_id _ _) _)

end Sides

/-- A diagram on pairs in a hub, read at the levels, is its cells. -/
theorem levelReading_hubReading {U X : NUpleSimplicialSpace.{0} 3} {u : U ⟶ X}
    {C : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (ψ : C ⟶ hubPlace.op ⋙ relHom u)
    (s : SimplexCategory) :
    levelReading (hubReading ψ) s = ψ.app (op (pairIndex ⦋0⦌ s)) ≫ hubCell u s :=
  (Category.assoc _ _ _).trans (congrArg (ψ.app (op (pairIndex ⦋0⦌ s)) ≫ ·)
    (((relHom u).map_comp _ _).symm.trans (congrArg (relHom u).map
      (Quiver.Hom.unop_inj (funext fun i ↦ by
        fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))))))

end FusionFieldTheory.CosliceTwo
