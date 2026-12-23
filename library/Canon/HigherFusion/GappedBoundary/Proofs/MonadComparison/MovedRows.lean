import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.ModuleActionCells
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.MovedAction

/-!
# The rows of a moved module

A module and its moved one have the same letter. Their rows at the witness of a letter followed by
the module and at the action on it are named, and the action of the moved module is that of the
module whiskered by the arrow.

## Main results

* `HigherFusion.exists_movedRows`
-/

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open BraidedDualizability.Reading
open HigherFusion.SplitColimits (readIso₃)
open Canon (MultiSimplex)
open scoped Bicategory

noncomputable section

namespace HigherFusion

/-- Two modules with equal values at a cell have equal rows there. -/
theorem IsRow.eq_of_cubeValue_eq {X : NUpleSimplicialSpace.{0} 3}
    {S : (MultiSimplex 2)ᵒᵖ ⥤ Type} {μ ν : S ⋙ discrete ⟶ (truncation 2 1).obj X} {x y : X.Obj}
    {v : S.obj (op (biIndex 1 0))} (e : cubeValue μ v = cubeValue ν v)
    {A A' : (X.homSpace x y).Obj} (hA : IsRow μ (arrowsSpan x y) v A)
    (hA' : IsRow ν (arrowsSpan x y) v A') : A = A' :=
  (hA.eq_map_valueAt μ).trans ((congrArg _
    ((valueAt_arrowsSpan μ v hA.1 (cellEnd_cubeValue μ (arrowsSpan x y) v hA.1)).trans
      ((arrowAt_congr e _ _).trans
        (valueAt_arrowsSpan ν v hA'.1 (cellEnd_cubeValue ν (arrowsSpan x y) v hA'.1)).symm))).trans
    (hA'.eq_map_valueAt ν).symm)

variable {X : NUpleSimplicialSpace.{0} 3}
  {μ ν : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X}

/-- **The rows of a module and of its moved one**, at the witness of a letter followed by the
module and at the action, and the action of the moved one. -/
theorem exists_movedRows (hX : IsCompleteNFoldSegal X) {u z s : X.Obj}
    (hμ : ∀ v, IsOver μ (fun _ => objectsOf u z v) v)
    (hν : ∀ v, IsOver ν (fun _ => objectsOf u s v) v)
    {W : rightModuleCells₂.obj (op (biIndex 2 0))} {w : rightModuleCells₂.obj (op (biIndex 1 1))}
    (hW₀ : W.1.obj (0 : Fin 3) = 1) (hW₁ : W.1.obj (1 : Fin 3) = 1)
    (hW₂ : W.1.obj (2 : Fin 3) = 2) (hw₂ : HasShape w 2 1 0)
    (e₀ : rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w =
      rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 1) (𝟙 ⦋0⦌)).op W)
    (e₁ : rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w =
      rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 0) (𝟙 ⦋0⦌)).op W)
    (C : MovingCells μ ν W w z s)
    {π : (X.homSpace z s).Obj} (hπ : π = arrowAt C.arrow C.cellEnd_arrow)
    (heq : cubeValue μ (rightModuleCells₂.map
        (biHom (K := biIndex 2 0) (SimplexCategory.δ 2) (𝟙 ⦋0⦌)).op W) =
      cubeValue ν (rightModuleCells₂.map
        (biHom (K := biIndex 2 0) (SimplexCategory.δ 2) (𝟙 ⦋0⦌)).op W)) :
    ∃ (p : (X.compSpace u u z).Obj) (q : (X.compSpace u u s).Obj) (t : (X.homSpace u u).Obj)
      (l tl : (X.homSpace u z).Obj) (M A : (X.homSpace u s).Obj)
      (_ : IsRow μ (compsSpan u u z) W p) (_ : IsRow ν (compsSpan u u s) W q)
      (pa : objMap (X.compFirst u u z) p = t) (pb : objMap (X.compSecond u u z) p = l)
      (pd : objMap (X.compComposite u u z) p = tl) (qa : objMap (X.compFirst u u s) q = t)
      (qb : objMap (X.compSecond u u s) q = M) (qd : objMap (X.compComposite u u s) q = A)
      (_ : IsRow μ (arrowsSpan u u) (rightModuleCells₂.map
        (biHom (K := biIndex 2 0) (SimplexCategory.δ 2) (𝟙 ⦋0⦌)).op W) t)
      (_ : IsRow ν (arrowsSpan u u) (rightModuleCells₂.map
        (biHom (K := biIndex 2 0) (SimplexCategory.δ 2) (𝟙 ⦋0⦌)).op W) t)
      (hw : IsOver μ ![u, z] w) (hw' : IsOver ν ![u, s] w)
      (rA : IsRow μ (arrowsSpan u z) (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) tl)
      (rT : IsRow μ (arrowsSpan u z) (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) l)
      (rA' : IsRow ν (arrowsSpan u s) (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) A)
      (rT' : IsRow ν (arrowsSpan u s) (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) M)
      (θ : hoCat.mk tl ⟶ hoCat.mk l) (θ' : hoCat.mk A ⟶ hoCat.mk M)
      (_ : θ = valueArrow μ (arrowsSpan u z) w hw rA rT)
      (_ : θ' = valueArrow ν (arrowsSpan u s) w hw' rA' rT')
      (τ : (X.compSpace u z s).Obj) (τa : objMap (X.compFirst u z s) τ = l)
      (τb : objMap (X.compSecond u z s) τ = π) (τd : objMap (X.compComposite u z s) τ = M),
      readAct hX qa qb qd θ' =
        _ ◁ (readIso₃ hX τ τa τb τd).hom ≫ (Bicategory.associator _ _ _).inv ≫
          readAct hX pa pb pd θ ▷ _ ≫ (readIso₃ hX τ τa τb τd).inv := by
  -- the cells over their objects
  have ow : ∀ (x y : X.Obj) (i : Fin 2),
      ![x, y] i = if (gridOf w).obj i = 2 then y else x := fun x y i => by
    fin_cases i
    exacts [(if_neg (hw₂.1.trans_ne (by decide))).symm, (if_pos hw₂.2.1).symm]
  have oW : ∀ (x y : X.Obj) (i : Fin 3),
      ![x, x, y] i = if (gridOf W).obj i = 2 then y else x := fun x y i => by
    fin_cases i
    exacts [(if_neg (hW₀.trans_ne (by decide))).symm, (if_neg (hW₁.trans_ne (by decide))).symm,
      (if_pos hW₂).symm]
  have hw := isOver_of_objectsOf hμ w (ow u z)
  have hw' := isOver_of_objectsOf hν w (ow u s)
  have o₂ : ∀ (x y : X.Obj) (i : Fin 2), ![x, x] i = if (gridOf (rightModuleCells₂.map
      (biHom (K := biIndex 2 0) (SimplexCategory.δ 2) (𝟙 ⦋0⦌)).op W)).obj i = 2 then y else x :=
    fun x y i => by
      fin_cases i
      exacts [(if_neg (hW₀.trans_ne (by decide))).symm, (if_neg (hW₁.trans_ne (by decide))).symm]
  have o₀ : ∀ (x y : X.Obj) (i : Fin 2), ![x, y] i = if (gridOf (rightModuleCells₂.map
      (biHom (K := biIndex 2 0) (SimplexCategory.δ 0) (𝟙 ⦋0⦌)).op W)).obj i = 2 then y else x :=
    fun x y i => by
      fin_cases i
      exacts [(if_neg (hW₁.trans_ne (by decide))).symm, (if_pos hW₂).symm]
  have o₁ : ∀ (x y : X.Obj) (i : Fin 2), ![x, y] i = if (gridOf (rightModuleCells₂.map
      (biHom (K := biIndex 2 0) (SimplexCategory.δ 1) (𝟙 ⦋0⦌)).op W)).obj i = 2 then y else x :=
    fun x y i => by
      fin_cases i
      exacts [(if_neg (hW₀.trans_ne (by decide))).symm, (if_pos hW₂).symm]
  obtain ⟨p, hp⟩ := exists_isRow μ (compsSpan u u z) W (isOver_of_objectsOf hμ W (oW u z))
  obtain ⟨q, hq⟩ := exists_isRow ν (compsSpan u u s) W (isOver_of_objectsOf hν W (oW u s))
  have rt := hp.comap (compFirstMap u u z) (isOver_of_objectsOf hμ _ (o₂ u z))
  have rt' := hq.comap (compFirstMap u u s) (isOver_of_objectsOf hν _ (o₂ u s))
  have qa : objMap (X.compFirst u u s) q = objMap (X.compFirst u u z) p :=
    (rt.eq_of_cubeValue_eq heq rt').symm
  have rT := hp.comap (compSecondMap u u z) (isOver_of_objectsOf hμ _ (o₀ u z))
  have rT' := hq.comap (compSecondMap u u s) (isOver_of_objectsOf hν _ (o₀ u s))
  have rA := hp.comap (compCompositeMap u u z) (isOver_of_objectsOf hμ _ (o₁ u z))
  have rA' := hq.comap (compCompositeMap u u s) (isOver_of_objectsOf hν _ (o₁ u s))
  rw [← e₁] at rT rT'
  rw [← e₀] at rA rA'
  obtain ⟨τ, τa, τb, τd, h⟩ := exists_moved_action hX C hp hq (pa := rfl) (pb := rfl) (pd := rfl)
    (qa := qa) (qb := rfl) (qd := rfl) hw hw' rA rT rA' rT' rfl rfl hπ
  exact ⟨p, q, _, _, _, _, _, hp, hq, rfl, rfl, rfl, qa, rfl, rfl, rt, qa ▸ rt', hw, hw', rA, rT,
    rA', rT', _, _, rfl, rfl, τ, τa, τb, τd, h⟩

end HigherFusion

end
