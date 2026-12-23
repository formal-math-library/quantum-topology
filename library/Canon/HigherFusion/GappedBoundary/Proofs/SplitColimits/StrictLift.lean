/-
Strict diagrams of arrows with constant ends.
-/
import Canon.Bridge.Proofs.HigherCat.Cells.Triangle
import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.GlueUnique
import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.BarDiagram
import Canon.Lemmas.HigherCat.Suspension

/-!
# Strict diagrams of arrows

A strict diagram of cells of first index `1`, or `2`, whose vertices are constant is a diagram of
arrows, or of composition witnesses, with constant paths at the ends. A natural family of edges
between two diagrams of arrows, degenerate at the ends, gives equal classes of the lifts.

## Main definitions

* `HigherFusion.SplitColimits.arrowsLift`, `HigherFusion.SplitColimits.witnessLift`

## Main results

* `HigherFusion.SplitColimits.π₀_arrowsLift_eq`
* `HigherFusion.SplitColimits.constPoint_eq_pointMap`
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open HigherCat HigherCat.NUpleSimplicialSpace
open HigherFusion.Condensation HigherFusion.BarResolution

namespace HigherFusion.SplitColimits

variable {B : NUpleSimplicialSpace.{0} 3} {W W' : NUpleSimplicialSpace.{0} 2} {x y z : B.Obj}

/-- The constant diagram of three objects. -/
def triplePoint (B : NUpleSimplicialSpace.{0} 3) (x y z : B.Obj) :
    NUpleSimplicialSpace.const 2 Δ[0] ⟶ B.curry _⦋0⦌ ⊗ (B.curry _⦋0⦌ ⊗ B.curry _⦋0⦌) :=
  lift (B.objPoint x) (lift (B.objPoint y) (B.objPoint z))

/-- The ends of a strict diagram of arrows are constant at `x` and `y`. -/
def HasEnds (F : W ⟶ B.curry _⦋1⦌) (x y : B.Obj) : Prop :=
  F ≫ endsMap B = toPointShape W ≫ pairPoint B x y

/-- A strict diagram of arrows with constant ends, among the arrows between them. -/
def arrowsLift (F : W ⟶ B.curry _⦋1⦌) (h : HasEnds F x y) : W ⟶ B.homSpace x y :=
  hoPullbackFunctor.lift h

theorem HasEnds.comp {F : W ⟶ B.curry _⦋1⦌} (h : HasEnds F x y) (φ : W' ⟶ W) :
    HasEnds (φ ≫ F) x y := by
  rw [HasEnds, Category.assoc, h, ← Category.assoc]
  exact congrArg (· ≫ pairPoint B x y)
    (NatTrans.ext (funext fun K => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- A diagram with the ends of an arrow has them. -/
theorem hasEnds_iff {F : W ⟶ B.curry _⦋1⦌} :
    HasEnds F x y ↔
      F ≫ B.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = toPointShape W ≫ B.objPoint x ∧
      F ≫ B.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = toPointShape W ≫ B.objPoint y := by
  rw [HasEnds, endsMap, BarResolution.pairPoint, comp_lift, comp_lift]
  exact ⟨fun h => ⟨by simpa using h =≫ fst _ _, by simpa using h =≫ snd _ _⟩,
    fun h => congrArg₂ (fun a b => lift a b) h.1 h.2⟩

/-- Lifts commute with restriction. -/
theorem comp_arrowsLift (φ : W' ⟶ W) (F : W ⟶ B.curry _⦋1⦌) (h : HasEnds F x y) :
    φ ≫ arrowsLift F h = arrowsLift (φ ≫ F) (h.comp φ) := by
  refine NatTrans.ext (funext fun K => ?_)
  exact (hoPullback.comp_lift (congrArg (fun a => a.app K) h) (φ.app K)).trans
    (hoPullback.lift_congr _ rfl (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- The lift lies over its diagram. -/
theorem arrowsLift_congr {F F' : W ⟶ B.curry _⦋1⦌} (e : F = F') (h : HasEnds F x y)
    (h' : HasEnds F' x y) : arrowsLift F h = arrowsLift F' h' := by
  subst e
  rfl

/-- A strict diagram of cells of first index `2` with constant vertices. -/
def HasVertices (T : W ⟶ B.curry _⦋2⦌) (x y z : B.Obj) : Prop :=
  T ≫ B.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op = toPointShape W ≫ B.objPoint x ∧
  T ≫ B.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op = toPointShape W ≫ B.objPoint y ∧
  T ≫ B.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op = toPointShape W ≫ B.objPoint z

/-- It is a diagram of composition witnesses. -/
def witnessLift (T : W ⟶ B.curry _⦋2⦌) (h : HasVertices T x y z) :
    W ⟶ B.compSpace x y z :=
  hoPullbackFunctor.lift (a := T) (b := toPointShape W)
    (g := triplePoint B x y z) (by
      rw [triplePoint, comp_lift, comp_lift, comp_lift, comp_lift, h.1, h.2.1, h.2.2])

theorem HasVertices.face {T : W ⟶ B.curry _⦋2⦌} (h : HasVertices T x y z) :
    HasEnds (T ≫ B.curry.δ 2) x y ∧ HasEnds (T ≫ B.curry.δ 0) y z ∧
      HasEnds (T ≫ B.curry.δ 1) x z := by
  have e : ∀ (i : Fin 3) (j : Fin 2), (T ≫ B.curry.δ i) ≫
      B.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op =
        T ≫ B.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ ((SimplexCategory.δ i).toOrderHom j)).op :=
    fun i j => by
      rw [Category.assoc, SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
        SimplexCategory.const_comp]
  refine ⟨hasEnds_iff.2 ⟨?_, ?_⟩, hasEnds_iff.2 ⟨?_, ?_⟩, hasEnds_iff.2 ⟨?_, ?_⟩⟩ <;> rw [e]
  exacts [h.1, h.2.1, h.2.1, h.2.2, h.1, h.2.2]

/-- The first arrow of a lifted witness. -/
theorem witnessLift_compFirst (T : W ⟶ B.curry _⦋2⦌) (h : HasVertices T x y z) :
    witnessLift T h ≫ B.compFirst x y z = arrowsLift (T ≫ B.curry.δ 2) h.face.1 :=
  (HigherCat.hoPullbackFunctor.lift_comp_map _ _ _ _ _ _ (𝟙 W) h.face.1 (Category.id_comp _).symm
    (by rw [Category.comp_id, Category.id_comp])).trans (Category.id_comp _)

/-- The second arrow of a lifted witness. -/
theorem witnessLift_compSecond (T : W ⟶ B.curry _⦋2⦌) (h : HasVertices T x y z) :
    witnessLift T h ≫ B.compSecond x y z = arrowsLift (T ≫ B.curry.δ 0) h.face.2.1 :=
  (HigherCat.hoPullbackFunctor.lift_comp_map _ _ _ _ _ _ (𝟙 W) h.face.2.1
    (Category.id_comp _).symm
    (by rw [Category.comp_id, Category.id_comp])).trans (Category.id_comp _)

/-- The composite of a lifted witness. -/
theorem witnessLift_compComposite (T : W ⟶ B.curry _⦋2⦌) (h : HasVertices T x y z) :
    witnessLift T h ≫ B.compComposite x y z = arrowsLift (T ≫ B.curry.δ 1) h.face.2.2 :=
  (HigherCat.hoPullbackFunctor.lift_comp_map _ _ _ _ _ _ (𝟙 W) h.face.2.2
    (Category.id_comp _).symm
    (by rw [Category.comp_id, Category.id_comp])).trans (Category.id_comp _)

/-- A map out of the constant point is the degenerate images of its value at zero. -/
theorem constPoint_eq_pointMap {n : ℕ} {Y : NUpleSimplicialSpace.{0} n}
    (φ : NUpleSimplicialSpace.const n Δ[0] ⟶ Y) :
    φ = pointMap Y (SSet.yonedaEquiv (φ.app (op (zeroIndex n)))) := by
  refine NatTrans.ext (funext fun K => ?_)
  refine (Category.id_comp _).symm.trans ((φ.naturality (toZero K.unop).op).trans
    (SSet.yonedaEquiv.injective ?_))
  rw [SSet.yonedaEquiv_comp]
  exact (SSet.yonedaEquiv_const _).symm

/-- **Homotopic lifts.** A diagram over the interval with constant ends joins the classes of the
lifts of its two ends. -/
theorem π₀_arrowsLift_eq {F F' : W ⟶ B.curry _⦋1⦌}
    (E : W ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ B.curry _⦋1⦌)
    (h : HasEnds F x y) (h' : HasEnds F' x y) (hE : HasEnds E x y)
    (h₀ : Functor.whiskerLeft W ((tensoringRight SSet.{0}).map
        (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)))) ≫ E =
      { app := fun K => fst (W.obj K) Δ[0] ≫ F.app K
        naturality := fun _ _ f => by simp })
    (h₁ : Functor.whiskerLeft W ((tensoringRight SSet.{0}).map
        (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)))) ≫ E =
      { app := fun K => fst (W.obj K) Δ[0] ≫ F'.app K
        naturality := fun _ _ f => by simp }) :
    SSet.π₀.mk (coherentNat.ofNatTrans (arrowsLift F h)) =
      SSet.π₀.mk (coherentNat.ofNatTrans (arrowsLift F' h')) := by
  let e : (Canon.mapSpace W (B.homSpace x y)) _⦋1⦌ := arrowsLift E hE
  have key : ∀ (i : Fin 2) (G : W ⟶ B.curry _⦋1⦌) (hG : HasEnds G x y),
      Functor.whiskerLeft W ((tensoringRight SSet.{0}).map
        (SSet.stdSimplex.map (SimplexCategory.δ i))) ≫ E =
        { app := fun K => fst (W.obj K) Δ[0] ≫ G.app K
          naturality := fun _ _ f => by simp } →
      (Canon.mapSpace W (B.homSpace x y)).map (SimplexCategory.δ i).op e =
        Canon.mapSpace.ofHom (arrowsLift G hG) := fun i G hG hi => by
    let p : W ⋙ tensorRight (Δ[0] : SSet.{0}) ⟶ W :=
      { app := fun K => fst (W.obj K) Δ[0]
        naturality := fun _ _ f => by simp }
    refine (comp_arrowsLift _ E hE).trans (Eq.trans (arrowsLift_congr hi _ (hG.comp p)) ?_)
    exact (comp_arrowsLift p G hG).symm
  have hπ : SSet.π₀.mk (Canon.mapSpace.ofHom (arrowsLift F h)) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (arrowsLift F' h')) :=
    SSet.π₀.sound (SSet.Edge.mk e (key 1 F h h₀) (key 0 F' h' h₁))
  have := congrArg (SSet.mapπ₀ (ofMapSpace W (B.homSpace x y))) hπ
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ofMapSpace_ofHom, ofMapSpace_ofHom] at this

end HigherFusion.SplitColimits
