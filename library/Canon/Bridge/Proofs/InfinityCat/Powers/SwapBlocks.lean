import Canon.Bridge.Proofs.InfinityCat.Rectification.Diagram
import Canon.InfinityCat.DeltaRestriction
import Canon.Other.Proofs.HigherCategory.Morita.Monoidal
import Canon.Other.Proofs.HigherCategory.Morita.RelativeTensor
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.OuterDiagram
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceCalculus

/-!
# Exchanging the blocks of directions

An `E_{n+m}`-monoidal quasicategory with the last `m` directions put first is an `E_{m+n}`-monoidal
one. Its outer diagram is naturally the restriction along the concatenation of the first `n`
directions with the last `m`.

## Main definitions and results

* `Canon.EnMonoidalQuasicategory.swapBlocks`
* `InfinityCat.DeltaN.appendBase`, `InfinityCat.DeltaN.appendJoinIso`
* `Canon.EnMonoidalQuasicategory.lineJoinIso`
-/

universe u

open CategoryTheory Opposite Limits Simplicial

namespace Canon.MultiSimplex

variable {m n : ℕ}

/-- The exchange of the first `m` with the last `n` indices. -/
def swapBlocks (m n : ℕ) : MultiSimplex (m + n) ⥤ MultiSimplex (n + m) :=
  Functor.pi' fun j ↦ Pi.eval (fun _ : Fin (m + n) ↦ SimplexCategory) (finAddFlip j)

/-- The cells of an exchanged multi-simplex. -/
def swapCells (k : MultiSimplex (m + n)) : Cell k ≃ Cell ((swapBlocks m n).obj k) :=
  (Equiv.piCongrLeft _ (finAddFlip (m := n) (n := m))).symm

theorem swapBlocks_map_cellMap (k : MultiSimplex (m + n)) (c : Cell k) :
    (swapBlocks m n).map (cellMap c) = cellMap (swapCells k c) :=
  funext fun _ ↦ rfl

end Canon.MultiSimplex

namespace Canon.EnMonoidalQuasicategory

variable {m n : ℕ}

/-- An `E_{n+m}`-monoidal quasicategory with its last `m` directions put first. -/
noncomputable def swapBlocks (C : EnMonoidalQuasicategory.{u} (n + m)) :
    EnMonoidalQuasicategory.{u} (m + n) where
  diagram := (MultiSimplex.swapBlocks m n).op ⋙ C.diagram
  isQuasicategory _ := C.isQuasicategory _
  segal k := by
    let e := MultiSimplex.swapCells k
    let w := (Pi.whiskerEquiv (f := fun _ : MultiSimplex.Cell k ↦ C.underlying)
      (g := fun _ : MultiSimplex.Cell ((MultiSimplex.swapBlocks m n).obj k) ↦ C.underlying)
      e fun _ ↦ Iso.refl _).inv
    refine Eq.mp (congrArg SSet.IsCategoricalEquivalence_o ?_)
      ((C.segal ((MultiSimplex.swapBlocks m n).obj k)).comp_isIso w)
    refine Pi.hom_ext _ _ fun c ↦ ?_
    refine Eq.trans ?_ (Pi.lift_π
      (fun c ↦ C.diagram.map ((MultiSimplex.swapBlocks m n).map (MultiSimplex.cellMap c)).op)
      c).symm
    simp [w, e, MultiSimplex.swapBlocks_map_cellMap]
    rfl

end Canon.EnMonoidalQuasicategory

namespace InfinityCat.DeltaN

open Canon (MultiSimplex)

/-- Appending in `Δⁿ⁺ᵐ`, with the appended block first and as a plain family. -/
def appendBase (n m : ℕ) :
    (Fin m → SimplexCategory)ᵒᵖ × (DeltaN.{u} n)ᵒᵖ ⥤ (DeltaN.{u} (n + m))ᵒᵖ :=
  (lift.{u} m).op.prod (𝟭 _) ⋙ CategoryTheory.Prod.swap _ _ ⋙
    (prodOpEquiv (DeltaN.{u} n)).inverse ⋙ (append.{u} n m).op

theorem append_eval (n m : ℕ) (j : Fin (n + m)) :
    ((lift.{u} m).prod (lift.{u} n) ⋙ CategoryTheory.Prod.swap _ _ ⋙ append.{u} n m) ⋙ coord.{u} j =
      (MultiSimplex.joinIndex m n ⋙ MultiSimplex.swapBlocks m n ⋙ lift.{u} (n + m)) ⋙
        coord.{u} j := by
  change ((lift.{u} m).prod (lift.{u} n) ⋙ CategoryTheory.Prod.swap _ _) ⋙ appendFactor.{u} n m j =
    MultiSimplex.joinIndex m n ⋙ Pi.eval (fun _ : Fin (m + n) ↦ SimplexCategory) (finAddFlip j)
  induction j using Fin.addCases with
  | left i =>
    rw [appendFactor, Fin.addCases_left, finAddFlip_apply_castAdd,
      MultiSimplex.joinIndex_eval_natAdd]
    rfl
  | right i =>
    rw [appendFactor, Fin.addCases_right, finAddFlip_apply_natAdd,
      MultiSimplex.joinIndex_eval_castAdd]
    rfl

/-- Appending is joining the blocks and exchanging them. -/
def appendJoinIso (n m : ℕ) :
    (lift.{u} m).prod (lift.{u} n) ⋙ CategoryTheory.Prod.swap _ _ ⋙ append.{u} n m ≅
      MultiSimplex.joinIndex m n ⋙ MultiSimplex.swapBlocks m n ⋙ lift.{u} (n + m) where
  hom :=
    { app := fun X j => (eqToHom (append_eval.{u} n m j)).app X
      naturality := fun _ _ f => funext fun j => (eqToHom (append_eval.{u} n m j)).naturality f }
  inv :=
    { app := fun X j => (eqToHom (append_eval.{u} n m j).symm).app X
      naturality := fun _ _ f =>
        funext fun j => (eqToHom (append_eval.{u} n m j).symm).naturality f }
  hom_inv_id := NatTrans.ext (funext fun X => funext fun j =>
    (NatTrans.comp_app (eqToHom _) (eqToHom (append_eval.{u} n m j).symm) X).symm.trans
      (NatTrans.congr_app (eqToHom_trans _ _) X))
  inv_hom_id := NatTrans.ext (funext fun X => funext fun j =>
    (NatTrans.comp_app (eqToHom _) (eqToHom (append_eval.{u} n m j)) X).symm.trans
      (NatTrans.congr_app (eqToHom_trans _ _) X))

end InfinityCat.DeltaN

namespace Canon.MultiSimplex

variable {m n : ℕ}

theorem lineThrough_eval (i j : Fin (n + m)) :
    lineThrough i ⋙ Pi.eval (fun _ : Fin (n + m) ↦ SimplexCategory) j =
      Pi.eval (fun _ : Fin 1 ↦ SimplexCategory) 0 ⋙
        if j = i then 𝟭 SimplexCategory else (Functor.const SimplexCategory).obj ⦋1⦌ := by
  rw [lineThrough, Functor.assoc, Functor.pi'_eval]

/-- A line at the unit outer index is the line in that direction. -/
theorem lineThrough_join (i : Fin n) (j : Fin (n + m)) :
    (Functor.prod' ((Functor.const (MultiSimplex 1)).obj (one m)) (lineThrough i) ⋙
        joinIndex m n) ⋙ Pi.eval (fun _ : Fin (m + n) ↦ SimplexCategory) (finAddFlip j) =
      lineThrough (Fin.castAdd m i) ⋙ Pi.eval (fun _ : Fin (n + m) ↦ SimplexCategory) j := by
  rw [lineThrough_eval, Functor.assoc]
  induction j using Fin.addCases with
  | left l =>
    rw [finAddFlip_apply_castAdd, joinIndex_eval_natAdd]
    simp only [Fin.castAdd_inj]
    rfl
  | right l =>
    rw [finAddFlip_apply_natAdd, joinIndex_eval_castAdd,
      if_neg (fun h ↦ absurd (congrArg Fin.val h) (by simp; omega))]
    rfl

/-- A line at the unit outer index, joined and exchanged, is the line in that direction. -/
def lineJoinIso (i : Fin n) :
    Functor.prod' ((Functor.const (MultiSimplex 1)).obj (one m)) (lineThrough i) ⋙
        joinIndex m n ⋙ swapBlocks m n ≅ lineThrough (Fin.castAdd m i) :=
  NatIso.pi' fun j ↦ eqToIso (by
    rw [← lineThrough_join, Functor.assoc, Functor.assoc, swapBlocks, Functor.pi'_eval,
      Functor.assoc])

end Canon.MultiSimplex
