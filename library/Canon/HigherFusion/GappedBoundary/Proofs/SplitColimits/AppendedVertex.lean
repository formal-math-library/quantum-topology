/-
The bar diagram of two adjunctions, composed with the right adjoint.
-/
import Canon.Bridge.Proofs.HigherCat.SegalSpace
import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.GlueUnique
import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.ModuleMap
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.LeftSplitBar

/-!
# A vertex appended in the adjunction

Two adjunctions with one monad give a map out of the monad with two modules at two levels: the
left module of the first, and the right module of the second with its vertices at `2` at either
end of the right adjoint. At level `0` it glues the two modules; the cells of the first index
that change level at `2` are its composition witnesses with the right adjoint; with the level `1`
exactly at `2` it is the left module against the free right module, up to homotopy relative to
the ends.

## Main definitions

* `HigherFusion.SplitColimits.levelSection`: the cells with chosen levels.
* `HigherFusion.SplitColimits.appendWitness`: the witnesses of appending a vertex.

## Main results

* `HigherFusion.SplitColimits.exists_levels`
-/

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits HigherCat
open SSet.stdSimplex (objEquiv)
open HigherFusion.BarResolution Canon Canon.MultiSimplicialSpace

attribute [local instance] CategoryTheory.Functor.functorCategoryMonoidalClosed

namespace HigherFusion

namespace MonadModulesCell

/-- A cell of the left module is unchanged by forgetting the right module. -/
theorem forgetRight_eq_self {a b : ℕ} (w : MonadModulesCell a b) (h : ∀ i, w.obj i ≠ 2) :
    w.forgetRight = w :=
  ext_of_val (funext fun i => if_neg (h i)) rfl fun r s hrs i j hij _ _ e =>
    congrArg (fun z => (w.map r s hrs i j hij z : ℕ)) (Fin.ext e)

end MonadModulesCell

namespace SplitColimits

/-- Levels chosen naturally for all cells. -/
structure LevelChoice where
  /-- The level of each vertex. -/
  level : ∀ ⦃K : Fin 3 → SimplexCategory⦄, (moduleCells Set.univ).obj (op K) → (K 0 ⟶ ⦋1⦌)
  /-- It is natural. -/
  map : ∀ ⦃K K' : Fin 3 → SimplexCategory⦄ (w : (moduleCells Set.univ).obj (op K))
    (f : K' ⟶ K), level ((moduleCells Set.univ).map f.op w) = f 0 ≫ level w

/-- All vertices at level `0`. -/
def LevelChoice.zero : LevelChoice where
  level K _ := SimplexCategory.const (K 0) ⦋1⦌ 0
  map _ _ _ _ := rfl

/-- The vertices at `2` at level `1`. -/
def LevelChoice.cut : LevelChoice where
  level _ w := moduleCut w
  map _ _ w f := moduleCut_map w f

/-- A point of the row of levels. -/
def levelPoint {K : Fin 3 → SimplexCategory} (θ : K 0 ⟶ ⦋1⦌) {m : SimplexCategoryᵒᵖ} :
    ((rowShape₀ (Δ[1] : SSet.{0})).obj (op K)).obj m :=
  (⟨fun _ => SimplexCategory.const _ _ 0⟩, objEquiv.symm θ)

/-- Points of the row of levels restrict by composition. -/
theorem map_levelPoint {K K' : Fin 3 → SimplexCategory} (f : K' ⟶ K) (θ : K 0 ⟶ ⦋1⦌)
    (m : SimplexCategoryᵒᵖ) :
    ((rowShape₀ (Δ[1] : SSet.{0})).map f.op).app m (levelPoint θ) = levelPoint (f 0 ≫ θ) := by
  refine Prod.ext (ULift.ext _ _ (funext fun _ => Subsingleton.elim _ _)) ?_
  exact objEquiv.injective (Equiv.apply_symm_apply _ _ ▸ rfl)

/-- A cell with levels. -/
def levelCell {S : Set (Fin 3)} {K : Fin 3 → SimplexCategory} (θ : K 0 ⟶ ⦋1⦌)
    {m : SimplexCategoryᵒᵖ} (w : (moduleCells S).obj (op K)) :
    ((rowShape₀ (Δ[1] : SSet.{0}) ⊗ moduleSubShape S).obj (op K)).obj m :=
  (levelPoint θ, w)

/-- The cells with chosen levels. -/
def levelSection (c : LevelChoice) :
    moduleShape ⟶ rowShape₀ (Δ[1] : SSet.{0}) ⊗ moduleShape where
  app K :=
    { app := fun _ => ↾fun (w : (moduleCells Set.univ).obj K) =>
        levelCell (K := K.unop) (c.level (K := K.unop) w) w
      naturality := fun _ _ _ => rfl }
  naturality K K' f := SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _
    fun (w : (moduleCells Set.univ).obj K) => by
      refine Prod.ext ?_ rfl
      refine Eq.trans ?_ (map_levelPoint (K := K.unop) (K' := K'.unop) f.unop
        (c.level (K := K.unop) w) m).symm
      exact congrArg (fun θ => levelPoint (K := K'.unop) θ)
        (c.map (K := K.unop) (K' := K'.unop) w f.unop)

variable {B : MultiSimplicialSpace.{0} 3} (aL aP : adjunctionShape ⟶ B)

/-- **The two modules at two levels.** -/
theorem exists_levels (hB : IsInjectivelyFibrant B) (hS : HigherCat.IsNUpleSegal (n := 3) B)
    (hμ : monadToAdjunction ≫ aL = monadToAdjunction ≫ aP) :
    ∃ H : rowShape₀ (Δ[1] : SSet.{0}) ⊗ moduleShape ⟶ B,
      (_ ◁ leftModuleIncl) ≫ H =
        CartesianMonoidalCategory.snd _ _ ≫ leftModuleIncl ≫ moduleToAdjunction ≫ aL ∧
      (_ ◁ rightModuleIncl) ≫ H = levelsToAdjunction ≫ aP := by
  have hS' : B.IsNUpleSegalSpace :=
    ⟨hB.kanComplex_obj, fun i k => HigherCat.Bridge.canon_isSegalSpace (hS i k)⟩
  let W : MultiSimplicialSpace.{0} 3 := rowShape₀ (Δ[1] : SSet.{0})
  obtain ⟨G, hl, hr⟩ := exists_glue_modules (B := diagramExp W B)
    (isInjectivelyFibrant_diagramExp W hB)
    (fun i k => HigherCat.Bridge.isSegalSpace_of_canon
      (isSegalSpace_direction_diagramExp hS' hB W i k))
    (curry (CartesianMonoidalCategory.snd W _ ≫ leftModuleIncl ≫ moduleToAdjunction ≫ aL))
    (curry (levelsToAdjunction ≫ aP)) (by
      rw [← curry_natural_left, ← curry_natural_left]
      refine congrArg curry (NatTrans.ext (funext fun K => SSet.hom_ext fun m =>
        ConcreteCategory.hom_ext _ _ fun y => ?_))
      obtain ⟨t, w⟩ := y
      refine (congrArg ((aL.app K).app m) (MonadModulesCell.glueModules_of_forall_eq_one w.1 w.2 :
        (MonadModulesCell.glueModules w.1 : adjunctionCells.obj K) =
          MonadModulesCell.ofMonad w.1 w.2)).trans ?_
      refine Eq.trans (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hμ K) m)
        (w : (moduleCells {1}).obj K)) ?_
      exact congrArg ((aP.app K).app m) (MonadModulesCell.levelGlue_monad w.1 _ w.2).symm)
  refine ⟨uncurry G, ?_, ?_⟩
  · rw [← uncurry_natural_left, hl, uncurry_curry]
  · rw [← uncurry_natural_left, hr, uncurry_curry]

variable {aL aP} {H : rowShape₀ (Δ[1] : SSet.{0}) ⊗ moduleShape ⟶ B}

/-- At level `0` the left module is that of the first adjunction. -/
theorem leftModuleIncl_levelSection (hl : (_ ◁ leftModuleIncl) ≫ H =
      CartesianMonoidalCategory.snd _ _ ≫ leftModuleIncl ≫ moduleToAdjunction ≫ aL)
    (c : LevelChoice) :
    leftModuleIncl ≫ levelSection c ≫ H = leftModuleIncl ≫ moduleToAdjunction ≫ aL :=
  discreteShape_hom_ext fun K w => by
    refine Eq.trans ?_ ((ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app hl K) (op ⦋0⦌))
      (levelCell (K := K.unop) (c.level (K := K.unop) ⟨w.1, fun _ => trivial⟩) w)).trans ?_) <;> rfl

/-- At level `0` the right module is that of the second adjunction. -/
theorem rightModuleIncl_levelSection_zero
    (hr : (_ ◁ rightModuleIncl) ≫ H = levelsToAdjunction ≫ aP) :
    rightModuleIncl ≫ levelSection LevelChoice.zero ≫ H =
      rightModuleIncl ≫ moduleToAdjunction ≫ aP :=
  discreteShape_hom_ext fun K w => (ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app hr K) (op ⦋0⦌))
      (levelCell (K := K.unop) (SimplexCategory.const (K.unop 0) ⦋1⦌ 0) w)).trans
    (congrArg ((aP.app K).app (op ⦋0⦌)) (MonadModulesCell.levelGlue_const_zero w.1 w.2
      (OrderHom.const _ 0) (fun _ => rfl) :
        ((MonadModulesCell.levelGlue w.1 (OrderHom.const _ 0)) :
          adjunctionCells.obj K) = w.1.glueModules))

/-- With the level `1` exactly at `2` it agrees with the free right module on the ends. -/
theorem levelSection_cut_eq_of_inEnds (hμ : monadToAdjunction ≫ aL = monadToAdjunction ≫ aP)
    (hl : (_ ◁ leftModuleIncl) ≫ H =
      CartesianMonoidalCategory.snd _ _ ≫ leftModuleIncl ≫ moduleToAdjunction ≫ aL)
    (hr : (_ ◁ rightModuleIncl) ≫ H = levelsToAdjunction ≫ aP)
    ⦃K : Fin 3 → SimplexCategory⦄ (w : (moduleCells Set.univ).obj (op K)) (hw : InEnds w) :
    ((levelSection LevelChoice.cut ≫ H).app (op K)).app (op ⦋0⦌) w =
      ((moduleToLeftModule ≫ leftModuleIncl ≫ moduleToAdjunction ≫ aL).app (op K)).app (op ⦋0⦌)
        w := by
  by_cases h₂ : ∀ i, w.1.obj i ≠ 2
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (NatTrans.congr_app (leftModuleIncl_levelSection hl LevelChoice.cut) (op K)) (op ⦋0⦌))
        (⟨w.1, h₂⟩ : (moduleCells {2}ᶜ).obj (op K))).trans ?_
    exact congrArg (fun v => ((leftModuleIncl ≫ moduleToAdjunction ≫ aL).app (op K)).app (op ⦋0⦌)
      v) (Subtype.ext (MonadModulesCell.forgetRight_eq_self w.1 h₂).symm :
        (⟨w.1, h₂⟩ : (moduleCells {2}ᶜ).obj (op K)) =
          ⟨w.1.forgetRight, fun _ => MonadModulesCell.forgetRightObj_ne_two _⟩)
  · have h₀ : ∀ i, w.1.obj i ≠ 0 := hw.resolve_right h₂
    have h₁ : ∀ i, w.1.forgetRight.obj i = 1 := fun i => by
      change MonadModulesCell.forgetRightObj (w.1.obj i) = 1
      have := h₀ i
      revert this
      generalize w.1.obj i = o
      fin_cases o <;> simp [MonadModulesCell.forgetRightObj]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hr (op K))
      (op ⦋0⦌)) (levelCell (moduleCut w)
        (⟨w.1, h₀⟩ : (moduleCells {0}ᶜ).obj (op K)))).trans ?_
    refine (congrArg ((aP.app (op K)).app (op ⦋0⦌))
      (MonadModulesCell.levelGlue_free w.1 _ (fun i hi => ?_) h₁ : _ =
        ((MonadModulesCell.ofMonad w.1.forgetRight h₁) :
          adjunctionCells.obj (op K)))).trans ?_
    · exact if_pos hi
    refine Eq.trans (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hμ (op K))
      (op ⦋0⦌)) (⟨w.1.forgetRight, h₁⟩ : (moduleCells {1}).obj (op K))).symm ?_
    exact congrArg ((aL.app (op K)).app (op ⦋0⦌))
      (MonadModulesCell.glueModules_of_forall_eq_one _ h₁).symm

/-- The vertices of the witnesses: `0`, then `2` at both levels. -/
def witnessLevel : ⦋2⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.σ 0

/-- The levels of the witnesses, as a constant map. -/
def witnessLevels :
    chainShape BarIndex ⟶ (NUpleSimplicialSpace.curry
      (rowShape₀ (Δ[1] : SSet.{0}) : NUpleSimplicialSpace.{0} 3)) _⦋2⦌ where
  app K :=
    { app := fun _ => ↾fun _ =>
        levelPoint (K := (consFunctor 2).obj (⦋2⦌, K.unop)) witnessLevel
      naturality := fun _ _ _ => rfl }
  naturality K K' f := SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _
    fun (_ : ((chainShape BarIndex).obj K).obj m) =>
      (map_levelPoint (K := (consFunctor 2).obj (⦋2⦌, K.unop))
        (K' := (consFunctor 2).obj (⦋2⦌, K'.unop))
        ((consFunctor 2).map ((𝟙 ⦋2⦌, f.unop) : ((⦋2⦌, K'.unop) :
          SimplexCategory × (Fin 2 → SimplexCategory)) ⟶ (⦋2⦌, K.unop))) witnessLevel m).symm

/-- The witnesses of appending a vertex, before evaluation. -/
def witnessCell : chainShape BarIndex ⟶ (NUpleSimplicialSpace.curry
      (rowShape₀ (Δ[1] : SSet.{0}) ⊗ moduleShape : NUpleSimplicialSpace.{0} 3)) _⦋2⦌ :=
  CartesianMonoidalCategory.lift witnessLevels
    (barIncl ≫ (NUpleSimplicialSpace.curry moduleShape).map (SimplexCategory.σ (1 : Fin 2)).op)

variable (H) in
/-- The witnesses of appending a vertex. -/
def appendWitness : chainShape BarIndex ⟶ (NUpleSimplicialSpace.curry B) _⦋2⦌ :=
  witnessCell ≫ (NUpleSimplicialSpace.curryMap H).app (op ⦋2⦌)

end SplitColimits

end HigherFusion
