/-
The rows of a paired module at the witness of a letter and the module.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.ActionImages
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CollapseRows

/-!
# The rows of a paired module

The pair of the module of a strict adjunction and the left adjoint of a second one, as one
strict arrow, lies over pairs of objects. Its row at the witness of a letter and the module
projects to the images of the two witnesses; its first arrow is the letter paired with a fixed
object and its second one is the pair of the two left adjoints.

## Main results

* `HigherFusion.exists_pairedWitness`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace
open HigherFusion.AdjunctionCells
open Canon (MultiSimplex)

open HigherFusion.BarResolution

noncomputable section

namespace HigherFusion

variable {X : NUpleSimplicialSpace.{0} 3}

/-- Maps with one row at a cell of one segment have one value there. -/
theorem IsRow.cubeValue_eq {S : (MultiSimplex 2)ᵒᵖ ⥤ Type}
    {μ ν : S ⋙ discrete ⟶ (truncation 2 1).obj X} {x y : X.Obj} {u : S.obj (op (biIndex 1 0))}
    {A : (X.homSpace x y).Obj} (hA : IsRow μ (arrowsSpan x y) u A)
    (hB : IsRow ν (arrowsSpan x y) u A) : cubeValue μ u = cubeValue ν u := by
  have h := cellEnd_cubeValue μ (arrowsSpan x y) u hA.1
  have h' := cellEnd_cubeValue ν (arrowsSpan x y) u hB.1
  have e := (hA.objZero_eq hA.1).trans (valueAt_arrowsSpan μ u hA.1 h)
  have e' := (hB.objZero_eq hB.1).trans (valueAt_arrowsSpan ν u hB.1 h')
  exact (SplitColimits.homCell_arrowAt _ h).symm.trans
    ((congrArg homCell (e.symm.trans e')).trans (SplitColimits.homCell_arrowAt _ h'))

variable (aL av : adjunctionShape ⟶ X)
  {wt tu : (adjunctionShape.compSpace one one two).Obj}
  (ha : objMap (adjunctionShape.compFirst one one two) wt = letter)
  (hb : objMap (adjunctionShape.compSecond one one two) wt = left)
  (hwt : witnessCell (K := op (zeroIndex 2)) wt = triCell 0 2 3 (by decide) (by decide))
  (htu : witnessCell (K := op (zeroIndex 2)) tu = rowCell unitLeft 0)

include ha hb hwt htu in
/-- **The row of the pair at a witness of a letter and the module.** -/
theorem exists_pairedWitness {W : rightModuleCells₂.obj (op (biIndex 2 0))}
    (hW₀ : W.1.obj (0 : Fin 3) = 1) (hW₁ : W.1.obj (1 : Fin 3) = 1) (hW₂ : W.1.obj (2 : Fin 3) = 2)
    (hl₀ : W.1.len 0 (0 : Fin 3) (1 : Fin 3) (Fin.zero_le _) = 1)
    (hl₁ : W.1.len 0 (1 : Fin 3) (2 : Fin 3) (by decide) = 1)
    (μ : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj (X ⊗ X))
    (hμ : μ = CornerCells.pairCells (S := rightModuleCells₂)
      ((truncation 2 1).map (rightModuleIncl ≫ moduleToAdjunction ≫ aL))
      ((truncation 2 1).map (collapseModule
        ((av.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌)
          FreeAdjunctionCell.leftAdjoint)))) :
    (∀ v, IsOver μ (fun _ => objectsOf (objMap (lift aL av) one) (objMap (lift aL av) two) v) v) ∧
      objMap (lift (𝟙 X) (toPointShape X ≫ pointMap X (objMap av one))) (objMap aL one) =
        objMap (lift aL av) one ∧
      ∃ q : ((X ⊗ X).compSpace (objMap (lift aL av) one) (objMap (lift aL av) one)
          (objMap (lift aL av) two)).Obj,
        IsRow μ (compsSpan _ _ _) W q ∧
        objMap (compSpaceMap (fst X X) _ _ _) q = objMap (compSpaceMap aL one one two) wt ∧
        objMap (compSpaceMap (snd X X) _ _ _) q = objMap (compSpaceMap av one one two) tu ∧
        objMap ((X ⊗ X).compSecond _ _ _) q = objMap (homSpaceMap (lift aL av) one two) left ∧
        ∀ (hP : objMap (lift (𝟙 X) (toPointShape X ≫ pointMap X (objMap av one))) (objMap aL one) =
            objMap (lift aL av) one),
          objMap ((X ⊗ X).compFirst _ _ _) q = objMap (homSpaceMapOfEq
            (lift (𝟙 X) (toPointShape X ≫ pointMap X (objMap av one))) hP hP)
              (objMap (homSpaceMap aL one one) letter) := by
  subst hμ
  let m : rightModuleShape ⟶ X := rightModuleIncl ≫ moduleToAdjunction ≫ aL
  let c := (av.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌)
    FreeAdjunctionCell.leftAdjoint
  let κ : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X :=
    (truncation 2 1).map (collapseModule c)
  let μ := CornerCells.pairCells (S := rightModuleCells₂) ((truncation 2 1).map m) κ
  obtain ⟨hK, hKW, M, hM, hκ⟩ := exists_collapseRows av
    κ rfl hW₀ hW₁ hW₂ htu
  have hO : ∀ v, IsOver μ
      (fun _ => objectsOf (objMap (lift aL av) one) (objMap (lift aL av) two) v) v := fun v j => by
    refine Prod.ext ((Eq.trans ?_ (isOver_objectsOf_adjunction aL v j)))
      ((Eq.trans ?_ (hK v j))) <;>
      (by_cases h : (gridOf v).obj 0 = 2 <;> simp only [objectsOf, h, if_true, if_false] <;> rfl)
  refine ⟨hO, Prod.ext rfl ?_, ?_⟩
  · refine (const_app_vertex _ _).trans ?_
    rw [show toZero (zeroIndex 3) = 𝟙 _ from hom_zeroIndex_ext _ _]
    exact congrArg (fun f => f.app (op ⦋0⦌) (objMap av one)) (X.map_id _)
  have hW : IsOver μ
      ![objMap (lift aL av) one, objMap (lift aL av) one, objMap (lift aL av) two] W :=
    isOver_of_objectsOf hO W fun i => by
      fin_cases i
      exacts [(if_neg (hW₀.trans_ne (by decide))).symm, (if_neg (hW₁.trans_ne (by decide))).symm,
        (if_pos hW₂).symm]
  obtain ⟨q, hq⟩ := exists_isRow μ (compsSpan (objMap (lift aL av) one) (objMap (lift aL av) one)
    (objMap (lift aL av) two)) W hW
  have q₁ : objMap (compSpaceMap (fst X X) _ _ _) q = objMap (compSpaceMap aL one one two) wt :=
    (hq.comp_map_witness (fst X X)).unique (isRow_moduleWitness aL hwt hW₀ hW₁ hW₂ hl₀ hl₁)
  have q₂ : objMap (compSpaceMap (snd X X) _ _ _) q = objMap (compSpaceMap av one one two) tu :=
    (hq.comp_map_witness (snd X X)).unique hKW
  refine ⟨q, hq, q₁, q₂, ?_, fun hP => ?_⟩
  · -- the module arrow is the image of the left adjoint under the pair
    let u := rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 0) (𝟙 ⦋0⦌)).op W
    have row : ∀ {Y : NUpleSimplicialSpace.{0} 3} (f : adjunctionShape ⟶ Y),
      IsRow (S := rightModuleCells₂)
        ((truncation 2 1).map (rightModuleIncl ≫ moduleToAdjunction ≫ f))
        (arrowsSpan (objMap f one) (objMap f two)) u (objMap (homSpaceMap f one two) left) :=
      fun f => by
        have h := isRow_moduleWitness f hwt hW₀ hW₁ hW₂ hl₀ hl₁
        exact objMap_eq_of_comm (compSpaceMap_comp_compSecond f one one two) hb ▸
          h.comap (compSecondMap (objMap f one) (objMap f one) (objMap f two)) h.1.faces.2.1
    have hA₀ : IsRow (S := rightModuleCells₂)
        ((truncation 2 1).map (rightModuleIncl ≫ moduleToAdjunction))
        (arrowsSpan one two) u left := by
      have h := row (𝟙 adjunctionShape)
      rw [homSpaceMap_id] at h
      exact h
    obtain ⟨t, ht, -, t₂, -⟩ := exists_witness_oneLeft
    have hB : IsRow κ
        (arrowsSpan (objMap av one) (objMap av two)) u (objMap (homSpaceMap av one two) left) := by
      obtain ⟨-, h, -⟩ := exists_collapseRows av
        κ rfl hW₀ hW₁ hW₂ ht
      exact objMap_eq_of_comm (compSpaceMap_comp_compSecond av one one two) t₂ ▸
        h.comap (compSecondMap (objMap av one) (objMap av one) (objMap av two)) h.1.faces.2.1
    refine (hq.comap (compSecondMap _ _ _) hW.faces.2.1).unique ?_
    rw [← homSpaceMapOfEq_rfl]
    exact hA₀.image_arrow (lift aL av) rfl rfl hW.faces.2.1
      (Prod.ext ((cubeValue_truncation m u).trans (congrArg
          ((aL.app (op (cubeIndex 1 0 (zeroIndex 1)))).app (op ⦋0⦌))
            (cubeValue_truncation (rightModuleIncl ≫ moduleToAdjunction) u).symm))
        ((hB.cubeValue_eq (row av)).trans ((cubeValue_truncation _ u).trans (congrArg
          ((av.app (op (cubeIndex 1 0 (zeroIndex 1)))).app (op ⦋0⦌))
            (cubeValue_truncation (rightModuleIncl ≫ moduleToAdjunction) u).symm))))
  · -- the letter is paired with a fixed object
    let u := rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 2) (𝟙 ⦋0⦌)).op W
    have h := isRow_moduleWitness aL hwt hW₀ hW₁ hW₂ hl₀ hl₁
    have hA : IsRow (S := rightModuleCells₂) ((truncation 2 1).map m)
        (arrowsSpan (objMap aL one) (objMap aL one)) u (objMap (homSpaceMap aL one one) letter) :=
      objMap_eq_of_comm (compSpaceMap_comp_compFirst aL one one two) ha ▸
        h.comap (compFirstMap (objMap aL one) (objMap aL one) (objMap aL two)) h.1.faces.1
    refine (hq.comap (compFirstMap _ _ _) hW.faces.1).unique
      (hA.image_arrow _ hP hP hW.faces.1 (Prod.ext rfl ?_))
    refine Eq.trans ?_ (const_app_vertex _ _).symm
    change cubeValue κ u =
      (X.map (toZero (cubeIndex 1 0 (zeroIndex 1))).op).app (op ⦋0⦌) (objMap av one)
    have hu : (gridOf u).obj 0 = (gridOf u).obj (Fin.last 1) :=
      ((show (gridOf u).obj 0 = W.1.obj (0 : Fin 3) from rfl).trans hW₀).trans
        ((show (gridOf u).obj (Fin.last 1) = W.1.obj (1 : Fin 3) from rfl).trans hW₁).symm
    have hr : (moduleCut₂ u).toOrderHom 0 = 0 :=
      if_neg fun hh => absurd
        (((show (gridOf u).obj 0 = W.1.obj (0 : Fin 3) from rfl).trans hW₀).symm.trans hh)
          (by decide)
    rw [cubeValue_collapseModule, moduleCut₂_eq_comp u hu, hr,
      ← Category.comp_id (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0), ← Category.comp_id (𝟙 (zeroIndex 1)),
      ← map_cubeHom_map]
    refine (congrArg ((X.map _).app (op ⦋0⦌)) (map_arrowCollapse_leftAdjoint av 0)).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ _) (op ⦋0⦌))
      _).symm.trans ?_
    exact congrArg (fun g => (X.map (Quiver.Hom.op g)).app (op ⦋0⦌) (objMap av one))
      (hom_zeroIndex_ext _ _)

end HigherFusion

end
