/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.FiveSystem

/-!
# The dual graph of a side of five cells

The coloured dual graph of a side, read on the cells: the piece of each cell of the side, and for
each pair of them the crossing of their common face, taken at the cell that the strand leaves.
Colours and coupons of a cell depend on the missed vertex only.

## Main definitions

* `DefectTQFT.MoveBall.cellColour`, `DefectTQFT.MoveBall.cellCoupon`: colours and coupons.

## Main results

* `DefectTQFT.MoveBall.FiveCells.spaceFigure_system`: the dual graph of a side.
* `DefectTQFT.MoveBall.cellColour_eq`: the two cells at a face see one colour.
-/

open CategoryTheory MonoidalCategory TensorCat RibbonGraphB Set

universe w' v u

noncomputable section

namespace DefectTQFT.MoveBall

variable {G : Type w'} [Group G] (g : Fin 5 → Fin 5 → G)
  (hg : ∀ a b d, a < b → b < d → g a d = g a b * g b d)
  {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RightRigidCategory C] {γ : Grading G C} (c : ∀ g, (γ.component g).FullSubcategory)

/-- The colour of a face of the cell that misses `l`. -/
def cellColour (l : Fin 5) (j : Fin 4) : (γ.component 1).FullSubcategory :=
  SurgeryHQFT.faceColour c (fun a b => g (l.succAbove a) (l.succAbove b))
    (fun _ _ _ hab hbd => hg _ _ _ (Fin.strictMono_succAbove _ hab)
      (Fin.strictMono_succAbove _ hbd)) j

/-- The two cells at a common face see one colour. -/
theorem cellColour_eq {l m : Fin 5} (h : m ≠ l) :
    cellColour g hg c l (TetraSystem.place l m) = cellColour g hg c m (TetraSystem.place m l) := by
  dsimp only [cellColour, SurgeryHQFT.faceColour]
  exact SurgeryHQFT.triangleColour_congr c
    (congrArg₂ g (TetraSystem.succAbove_place_comm h 0) (TetraSystem.succAbove_place_comm h 1))
    (congrArg₂ g (TetraSystem.succAbove_place_comm h 1) (TetraSystem.succAbove_place_comm h 2))
    (congrArg₂ g (TetraSystem.succAbove_place_comm h 0) (TetraSystem.succAbove_place_comm h 2))
    _ _

variable [PivotalCategoryB C] (N : NeutralBraiding C)
  (hN : ∀ {Y : C}, γ.component 1 Y → N.mem Y)

/-- The coupon of the cell that misses `l` in the orientation `p`. -/
def cellCoupon (l : Fin 5) (p : Bool) : Arrow (γ.component 1).FullSubcategory :=
  Arrow.mk (SurgeryHQFT.tetraCoupon c N hN (fun a b => g (l.succAbove a) (l.succAbove b))
    (fun _ _ _ hab hbd => hg _ _ _ (Fin.strictMono_succAbove _ hab)
      (Fin.strictMono_succAbove _ hbd)) p)

namespace FiveCells

variable {K : Set (ℝ × ℝ × ℝ)} {P : Finset (Fin 5)} (F : FiveCells K P) (σ : Bool)

/-- **The dual graph of a side, read on the cells.** -/
theorem spaceFigure_system (i : Bool) :
    ((F.labelling σ g hg i).data c N hN).spaceFigure =
      (⨆ l ∈ sideSet P i, Figure.map (cellChart (F.cell l))
          (DualModel.pieceFigure (cellSign σ i l) (cellColour g hg c l)
            (cellCoupon g hg c N hN l (cellSign σ i l)))) ⊔
        ⨆ (l ∈ sideSet P i) (m ∈ sideSet P i) (_ : l ≠ m ∧
            (cellSign σ i l == DualModel.isUpper (TetraSystem.place l m)) = true),
          Figure.map (cellSew (F.cell l) (F.cell m) (TetraSystem.place l m)
            (TetraSystem.place m l))
            (DualModel.crossFigure (cellColour g hg c l (TetraSystem.place l m))) := by
  have hpiece : ∀ t, Figure.map ((F.system σ i).spaceChart t)
      (DualModel.pieceFigure ((F.system σ i).positive t)
        (fun j => ((F.labelling σ g hg i).data c N hN).obj (t, j))
        (Arrow.mk (((F.labelling σ g hg i).data c N hN).coupon t))) =
      Figure.map (cellChart (F.cell (missed P i t)))
        (DualModel.pieceFigure (cellSign σ i (missed P i t)) (cellColour g hg c (missed P i t))
          (cellCoupon g hg c N hN (missed P i t) (cellSign σ i (missed P i t)))) := fun t => rfl
  have hcross : ∀ a b, (F.system σ i).mate a = some b →
      missed P i a.1 ≠ missed P i b.1 ∧
      a.2 = TetraSystem.place (missed P i a.1) (missed P i b.1) ∧
      Figure.map ((F.system σ i).spaceSew a b)
        (DualModel.crossFigure (((F.labelling σ g hg i).data c N hN).obj a)) =
      Figure.map (cellSew (F.cell (missed P i a.1)) (F.cell (missed P i b.1))
          (TetraSystem.place (missed P i a.1) (missed P i b.1))
          (TetraSystem.place (missed P i b.1) (missed P i a.1)))
        (DualModel.crossFigure (cellColour g hg c (missed P i a.1)
          (TetraSystem.place (missed P i a.1) (missed P i b.1)))) := by
    intro a b h
    obtain ⟨hne, ha, hb⟩ := partner_places h
    refine ⟨hne.symm, ha, ?_⟩
    rw [← ha, ← hb]
    congr 1
    funext w
    rw [TetraSystem.spaceSew, TetraSystem.sew, cellSew]
    split <;> rfl
  rw [TetraSystem.DualData.spaceFigure]
  refine le_antisymm (sup_le ?_ ?_) (sup_le ?_ ?_)
  · refine iSup_le fun t => le_sup_of_le_left ?_
    rw [hpiece]
    exact le_iSup₂_of_le (missed P i t) (missed_mem P i t) le_rfl
  · refine iSup₂_le fun a b => iSup_le fun h => le_sup_of_le_right ?_
    obtain ⟨hne, ha, e⟩ := hcross a b h.1
    rw [e]
    refine le_iSup₂_of_le (missed P i a.1) (missed_mem P i a.1) (le_iSup₂_of_le (missed P i b.1)
      (missed_mem P i b.1) (le_iSup_of_le ⟨hne, ?_⟩ le_rfl))
    rw [← ha]
    exact h.2
  · refine iSup₂_le fun l hl => le_sup_of_le_left (le_iSup_of_le (slot hl) ?_)
    have e := hpiece (slot hl)
    simp only [missed_slot] at e
    exact e.ge
  · refine iSup₂_le fun l hl => iSup₂_le fun m hm => iSup_le fun h => le_sup_of_le_right ?_
    have hmate : (F.system σ i).mate (slot hl, TetraSystem.place l m) =
        some (slot hm, TetraSystem.place m l) :=
      partner_eq_some_iff.2 ⟨by
        simp only [missed_slot, TetraSystem.succAbove_place h.1.symm], by simp only [missed_slot]⟩
    have e := (hcross _ _ hmate).2.2
    simp only [missed_slot] at e
    have hout : (F.system σ i).outgoing (slot hl, TetraSystem.place l m) = true := by
      show (cellSign σ i (missed P i (slot hl)) == _) = true
      rw [missed_slot]
      exact h.2
    exact le_iSup₂_of_le _ _ (le_iSup_of_le ⟨hmate, hout⟩ e.ge)

end FiveCells

end DefectTQFT.MoveBall

end
