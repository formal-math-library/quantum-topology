import Canon.CobordismLow.Powers.Proofs.Cell
import Canon.CobordismLow.Powers.Proofs.Edges
import Canon.CobordismLow.Powers.Proofs.Rows

/-!
# Fully dualizable cells are invertible in the first direction

The evaluations of a power by a walking cell along the first direction form families of edges
between rows.  A fully dualizable object of the globular power is dualizable in the row at the
zero index, so the cell it gives has invertible edges in the first direction.

## Main definitions and results

* `CobordismLow.Powers.coreEval`: the objects of a globular power by a walking cell as cells.
* `CobordismLow.Powers.coreEval_mem_invertibleSimplices`.
-/

open CategoryTheory Simplicial Opposite

namespace CobordismLow.Powers

open Canon Canon.GammaSpace HigherCat.Bridge
open Canon.MultiSimplicialSpace (directionFunctor directionMap)

attribute [local instance] Functor.functorCategoryMonoidalClosed

/-- The objects of a globular power by a walking cell as cells. -/
noncomputable def coreEval {n : ℕ} (Z : GammaSpace.{0} n) (k : MultiSimplex n) :
    (corePower Z (cellShape k)).obj (SegalGamma.mk 1, op (HigherCat.zeroIndex n)) ⟶
      Z.obj (SegalGamma.mk 1, op k) :=
  (corePowerι Z (cellShape k)).app _ ≫ cellEval Z k

variable {N : ℕ} (Z : GammaSpace.{0} (N + 1)) (k : MultiSimplex (N + 1)) (a : SimplexCategory)

/-- Moving from the row at the zero index to the row at a multi-index. -/
def rowMove : rowIndex (HigherCat.zeroIndex (N + 1)) ⟶ rowIndex k :=
  NatTrans.prod (𝟙 (𝟭 SegalGamma)) (NatTrans.op (Functor.whiskerLeft
    (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0) (directionMap 0 (HigherCat.toZero k))))

/-- The row at the zero index of a globular power, in the row of the power at a multi-index. -/
noncomputable def toPowerRow (W : MultiSimplicialSpace.{0} (N + 1)) :
    rowSpace (HigherCat.zeroIndex (N + 1)) (corePower Z W) ⟶ rowSpace k (cotensor Z W) :=
  Functor.whiskerRight (rowMove k) (corePower Z W) ≫
    Functor.whiskerLeft (rowIndex k) (corePowerι Z W)

/-- The evaluations of a cell power along a direction edge of the cell, as a family of edges. -/
noncomputable def edgeEval (e : ⦋1⦌ ⟶ a) :
    EdgeFamily (rowSpace (HigherCat.zeroIndex (N + 1))
        (corePower Z (cellShape ((directionFunctor 0 k).obj a)))) (rowSpace k Z) where
  app p θ := (toPowerRow Z k _).app p ≫ evalPow Z _ ((rowIndex k).obj p)
    (cellPoint ((directionFunctor 0 k).map (θ ≫ e)))
  map_comp_app {p p'} u θ := by
    rw [← Category.assoc, (toPowerRow Z k _).naturality, Category.assoc, Category.assoc]
    refine congrArg ((toPowerRow Z k _).app p ≫ ·)
      (map_comp_evalPow Z ((rowIndex k).map u) ?_)
    exact congrArg cellPoint (((directionFunctor 0 k).map_comp _ _).symm.trans
      (congrArg (directionFunctor 0 k).map (Category.assoc _ _ _).symm))

/-- An edge of the cell of an object is the edge of the family at it. -/
theorem coreEval_comp_map (e : ⦋1⦌ ⟶ a)
    (v : (directionFunctor 0 (HigherCat.zeroIndex (N + 1))).obj ⦋0⦌ ⟶
      HigherCat.zeroIndex (N + 1)) :
    coreEval Z ((directionFunctor 0 k).obj a) ≫
        ((Z.level 1).direction 0 k).map e.op =
      (((ofGammaSpace (corePower Z (cellShape ((directionFunctor 0 k).obj a)))).obj (1 : ℕ)).map
          v.op ≫
        DimensionOne.fromCore (rowSpace (HigherCat.zeroIndex (N + 1))
          (corePower Z (cellShape ((directionFunctor 0 k).obj a)))) (SegalGamma.mk 1) ⦋0⦌) ≫
        ((rowSpace (HigherCat.zeroIndex (N + 1))
            (corePower Z (cellShape ((directionFunctor 0 k).obj a)))).segalSpaces.obj
          (SegalGamma.mk 1)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op ≫
        (edgeEval Z k a e).simplices (SegalGamma.mk 1) ⦋1⦌ (𝟙 _) := by
  let K := (directionFunctor 0 k).obj a
  let E := corePower Z (cellShape K)
  let K₁ := (directionFunctor 0 k).obj ⦋1⦌
  let t : ((SegalGamma.mk 1, op (HigherCat.zeroIndex (N + 1))) :
      SegalGamma × (MultiSimplex (N + 1))ᵒᵖ) ⟶ (SegalGamma.mk 1, op K₁) :=
    (𝟙 _, (HigherCat.toZero K₁).op)
  trans E.map t ≫ (corePowerι Z (cellShape K)).app _ ≫
    evalPow Z (cellShape K) (SegalGamma.mk 1, op K₁) (cellPoint ((directionFunctor 0 k).map e))
  · let s : ((SegalGamma.mk 1, op K) : SegalGamma × (MultiSimplex (N + 1))ᵒᵖ) ⟶
        (SegalGamma.mk 1, op K₁) := (𝟙 _, ((directionFunctor 0 k).map e).op)
    have h₁ : (cotensor Z (cellShape K)).map s ≫ evalPow Z (cellShape K) (SegalGamma.mk 1, op K₁)
          (cellPoint ((directionFunctor 0 k).map e)) =
        evalPow Z (cellShape K) (SegalGamma.mk 1, op K) (cellPoint (𝟙 K)) ≫ Z.map s :=
      map_comp_evalPow Z s (congrArg cellPoint (Category.comp_id _))
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
      ((congrArg (fun g => _ ≫ _ ≫ g) h₁.symm).trans ?_))
    refine (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ?_
    refine (congrArg (fun g => _ ≫ g ≫ _) (((cotensor Z (cellShape K)).map_comp _ _).symm.trans
      (congrArg (cotensor Z (cellShape K)).map (show _ = t from Prod.ext rfl
        (Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _)))))).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((corePowerι Z (cellShape K)).naturality t).symm).trans (Category.assoc _ _ _))
  · let p₀ : SegalGamma × (MultiSimplex 1)ᵒᵖ := (SegalGamma.mk 1, op DimensionOne.objectIndex)
    let p : SimplexCategory → SegalGamma × (MultiSimplex 1)ᵒᵖ := fun b =>
      (SegalGamma.mk 1, op (DimensionOne.lineIndex b))
    let ρ := rowIndex (HigherCat.zeroIndex (N + 1))
    let f₁ : ((SegalGamma.mk 1, op (HigherCat.zeroIndex (N + 1))) :
        SegalGamma × (MultiSimplex (N + 1))ᵒᵖ) ⟶ ρ.obj p₀ := (𝟙 _, v.op)
    let f₂ : ρ.obj p₀ ⟶ ρ.obj (p ⦋0⦌) :=
      ρ.map (X := p₀) (Y := p ⦋0⦌) (𝟙 _, (DimensionOne.toObjectIndex ⦋0⦌).op)
    let f₃ : ρ.obj (p ⦋0⦌) ⟶ ρ.obj (p ⦋1⦌) :=
      ρ.map (X := p ⦋0⦌) (Y := p ⦋1⦌) (𝟙 _, ((directionFunctor 0 fun _ : Fin 1 => ⦋0⦌).map
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).op)
    let f₄ : ρ.obj (p ⦋1⦌) ⟶ (rowIndex k).obj (p ⦋1⦌) := (rowMove k).app (p ⦋1⦌)
    have hp : f₁ ≫ f₂ ≫ f₃ ≫ f₄ = t :=
      Prod.ext rfl (Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _))
    have key : ∀ {l : SSet.{0}} (X : E.obj ((rowIndex k).obj (p ⦋1⦌)) ⟶ l),
        E.map (f₁ ≫ f₂ ≫ f₃ ≫ f₄) ≫ X =
          (E.map f₁ ≫ E.map f₂) ≫ E.map f₃ ≫ E.map f₄ ≫ X := fun X => by
      simp only [Functor.map_comp, Category.assoc]
    refine (congrArg (fun g => E.map g ≫ _) hp.symm).trans ((key _).trans ?_)
    refine congrArg (fun g => (E.map f₁ ≫ E.map f₂) ≫ E.map f₃ ≫ g) ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg (fun g => E.map f₄ ≫ (corePowerι Z (cellShape K)).app _ ≫
      evalPow Z (cellShape K) ((rowIndex k).obj (p ⦋1⦌)) (cellPoint ((directionFunctor 0 k).map g)))
        (Category.id_comp e).symm

variable {Z}

/-- The cell of a fully dualizable object has invertible edges in the first direction. -/
theorem coreEval_mem_invertibleSimplices (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : IsInjectivelyFibrant Z)
    {y : ((ofGammaSpace (corePower Z (cellShape ((directionFunctor 0 k).obj a)))).obj (1 : ℕ)).Obj}
    (hy : HigherCat.IsFullyDualizable
      (ofGammaSpace (corePower Z (cellShape ((directionFunctor 0 k).obj a)))) y) :
    SSet.π₀.mk ((coreEval Z ((directionFunctor 0 k).obj a)).app (op ⦋0⦌) y) ∈
      ((Z.level 1).direction 0 k).invertibleSimplices a := fun e => by
  let K := (directionFunctor 0 k).obj a
  let v : (directionFunctor 0 (HigherCat.zeroIndex (N + 1))).obj ⦋0⦌ ⟶
      HigherCat.zeroIndex (N + 1) := HigherCat.toZero _
  have hE := isSymmetricMonoidalCompleteNFoldSegalSpace_corePower (cellShape K) hZ hZ'
  have hx := isDualizable_rowSpace_of_isFullyDualizable hE hy v
  have h := (edgeEval Z k a e).isInvertibleEdge_of_isDualizable
    (isSymmetricMonoidalNFoldSegalSpace_rowSpace hZ.toIsSymmetricMonoidalNFoldSegalSpace k)
    (isSymmetricMonoidalNFoldSegalSpace_rowSpace hE.toIsSymmetricMonoidalNFoldSegalSpace _) hx
  refine ⟨_, ?_, h⟩
  have key := ConcreteCategory.congr_hom
    (NatTrans.congr_app (coreEval_comp_map Z k a e v) (op ⦋0⦌)) y
  simp only [NatTrans.comp_app] at key
  exact (congrArg SSet.π₀.mk key.symm).trans (SSet.mapπ₀_mk _ _).symm

end CobordismLow.Powers
