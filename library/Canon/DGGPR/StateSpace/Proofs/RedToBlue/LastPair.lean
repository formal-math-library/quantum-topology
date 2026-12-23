import Canon.Lyubashenko.Proofs.Bichrome.CutArcs
import Canon.Lyubashenko.Proofs.Bichrome.LegsFactor

/-!
# A coupon that makes the last pair of a cut row

A coupon on the cut strand makes the last pair of ends of the row at the bottom of a cut graph.
Below it are the little arcs of the other pairs. They may be put above the coupon.

## Main definitions

* `DGGPR.lastPair`: the coupon beside the other pairs.

## Main results

* `DGGPR.rowsValue_closure_lastPair`: the closure as a closed up word with the coupon at the bottom.
-/

open CategoryTheory MonoidalCategory
open Canon Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory Lyubashenko Lyubashenko.Bichrome
open RibbonDiagramB.OtherBridge

noncomputable section

namespace DGGPR

universe v u

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [RightRigidCategory K]

/-- The coupon `c` on the strand of `V` makes the last pair of the bottom row. -/
def lastPair : ∀ (m : ℕ) (y : Fin (m + 1) → K) {V : K}
    (_ : V ⟶ RibbonDiagramB.obj (bottomRow 1 (fun _ => y (Fin.last m)) V)),
    RibbonDiagramB K (bottomRow m (fun j => y j.castSucc) V) (bottomRow (m + 1) y V)
  | 0, y, V, c => .coupon (.of (V, true)) (bottomRow 1 y V) c
  | m + 1, y, V, c => (RibbonDiagramB.id ((FreeMonoidalCategory.of (y 0, false)).tensor
      (.of (y 0, true)))).tensor (lastPair m (fun j => y j.succ) (V := V) c)

/-- The word of the coupon below the little arcs. -/
abbrev lastPairWord (m : ℕ) (y : Fin (m + 1) → K) {V : K}
    (c : V ⟶ RibbonDiagramB.obj (bottomRow 1 (fun _ => y (Fin.last m)) V)) :
    SlicedTangle K (BracketedColour K) [(V, true)] (redPairs (List.ofFn fun j => y j.castSucc) ++
      [(y (Fin.last m), false), (y (Fin.last m), true), (V, true)]) :=
  ⟨⟨[], .coupon (s := [(V, true)])
      (t := [(y (Fin.last m), false), (y (Fin.last m), true), (V, true)])
      ⟨.of (V, true), bottomRow 1 (fun _ => y (Fin.last m)) V, rfl, rfl, c⟩, []⟩ ::
    pairCups (List.ofFn fun j => y j.castSucc)
      [(y (Fin.last m), false), (y (Fin.last m), true), (V, true)], ⟨rfl, isPath_pairCups _ _⟩⟩

omit [Category.{v} K] [MonoidalCategory K] [RightRigidCategory K] in
/-- The ends of the bottom row, with the last pair beside the cut edge. -/
theorem ends_bottomRow_succ (m : ℕ) (y : Fin (m + 1) → K) (V : K) :
    RibbonDiagramB.ends (bottomRow (m + 1) y V) = redPairs (List.ofFn fun j => y j.castSucc) ++
      [(y (Fin.last m), false), (y (Fin.last m), true), (V, true)] := by
  rw [ends_bottomRow, List.ofFn_succ_last, redPairs_append]
  simp [redPairs]

/-- The coupon above the little arcs of the other pairs is read as the coupon below them. -/
theorem rowsValue_bottomArcs_comp_lastPair : ∀ (m : ℕ) (y : Fin (m + 1) → K) {V : K}
    (c : V ⟶ RibbonDiagramB.obj (bottomRow 1 (fun _ => y (Fin.last m)) V)),
    rowsReading.value ((bottomArcs m (fun j => y j.castSucc) V).comp (lastPair m y c)) =
      homMk (X := ⟨[(V, true)]⟩) (Y := ⟨redPairs (List.ofFn fun j => y j.castSucc) ++
        [(y (Fin.last m), false), (y (Fin.last m), true), (V, true)]⟩) (lastPairWord m y c) ≫
        eqToHom (lineRow_eq (ends_bottomRow_succ m y V)).symm
  | 0, y, V, c => by
    refine (Category.id_comp _).trans ?_
    rw [eqToHom_eq_homMk]
    erw [homMk_comp]
    refine homMk_eq_of_slices ?_
    simp [SlicedTangle.comp, pairCups, ofGenerator]
    exact ⟨rfl, rfl, HEq.rfl⟩
  | m + 1, y, V, c => by
    obtain ⟨h, hs⟩ := exists_project_eq_eqToHom (K := BracketedColour K)
      (λ_ (FreeMonoidalCategory.of (V, true))).inv
    refine Eq.trans (congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·) hs rfl) rfl) ?_
    refine (Category.assoc _ _ _).trans ((congrArg (eqToHom h ≫ ·)
      ((tensorHom_comp_tensorHom _ _ _ _).trans ((congrArg₂ (· ⊗ₘ ·)
        ((Category.comp_id _).trans (rowsValue_nestedCup_down (y 0)))
          (rowsValue_bottomArcs_comp_lastPair m (fun j => y j.succ) c)).trans
            (tensorHom_def' _ _)))).trans ?_)
    erw [eqToHom_eq_homMk, eqToHom_eq_homMk, eqToHom_eq_homMk, homMk_comp, homMk_comp]
    refine homMk_eq_of_slices ?_
    simp [SlicedTangle.comp, SlicedTangle.whiskerLeft, SlicedTangle.whiskerRight, ofGenerator,
      pairCups, List.ofFn_succ, Slice.whisker]
    exact ⟨rfl, List.map_id' _,
      (ends_lineRow (K := BracketedColour K) _).trans (ends_bottomRow_succ m (fun j => y j.succ) V)⟩

/-- **The closure of a cut word with a coupon at its last pair** has the class of the closed up word
with the coupon at the bottom. -/
theorem rowsValue_closure_lastPair (m : ℕ) (y : Fin (m + 1) → K) {V : K}
    (c : V ⟶ RibbonDiagramB.obj (bottomRow 1 (fun _ => y (Fin.last m)) V))
    (W : SlicedTangle K (BracketedColour K) (redPairs (List.ofFn y) ++ [(V, true)]) [(V, true)])
    (hW : IsPath (redPairs (List.ofFn fun j => y j.castSucc) ++
      [(y (Fin.last m), false), (y (Fin.last m), true), (V, true)]) W.slices [(V, true)]) :
    rowsReading.value (RibbonDiagramB.closure ((bottomArcs m (fun j => y j.castSucc) V).comp
        ((lastPair m y c).comp (cutExpression W)))) =
      homMk (X := 𝟙_ _) (Y := 𝟙_ _) (SlicedTangle.closeUp
        (⟨⟨[], .coupon (s := [(V, true)])
            (t := [(y (Fin.last m), false), (y (Fin.last m), true), (V, true)])
            ⟨.of (V, true), bottomRow 1 (fun _ => y (Fin.last m)) V, rfl, rfl, c⟩, []⟩ ::
          (pairCups (List.ofFn fun j => y j.castSucc)
            [(y (Fin.last m), false), (y (Fin.last m), true), (V, true)] ++ W.slices),
          ⟨rfl, (isPath_pairCups _ _).append hW⟩⟩ :
          SlicedTangle K (BracketedColour K) [(V, true)] [(V, true)])) := by
  let T : SlicedTangle K (BracketedColour K) [(V, true)] [(V, true)] :=
    ⟨(lastPairWord m y c).slices ++ W.slices, (lastPairWord m y c).isPath.append hW⟩
  have hW' : rowsReading.value (cutExpression W) =
      eqToHom (lineRow_eq (ends_bottomRow (m + 1) y V)) ≫
        homMk (X := ⟨redPairs (List.ofFn y) ++ [(V, true)]⟩) (Y := ⟨[(V, true)]⟩) W :=
    (value_conj (fun {_ _} box => box) _ _ _
      (homMk (X := ⟨redPairs (List.ofFn y) ++ [(V, true)]⟩) (Y := ⟨[(V, true)]⟩) W)
      (lineRow_eq (ends_bottomRow (m + 1) y V)) rfl
      (lineRow_eq (ends_nest _)) (lineRow_eq (ends_nest _)) (rowsValue_rowsExpression W)).trans
      (congrArg (_ ≫ ·) (Category.comp_id _))
  have hT : rowsReading.value ((bottomArcs m (fun j => y j.castSucc) V).comp
      ((lastPair m y c).comp (cutExpression W))) = rowsReading.value (endExpression T) := by
    refine Eq.trans ?_ ((value_conj (fun {_ _} box => box) _ _ _
      (homMk (X := ⟨[(V, true)]⟩) (Y := ⟨[(V, true)]⟩) T) rfl rfl
      (lineRow_eq (ends_nest _)) (lineRow_eq (ends_nest _)) (rowsValue_rowsExpression T)).trans
        ((Category.id_comp _).trans (Category.comp_id _))).symm
    refine (Category.assoc _ _ _).symm.trans ?_
    refine Eq.trans (congrArg₂ (· ≫ ·) (rowsValue_bottomArcs_comp_lastPair m y c) hW') ?_
    erw [Category.assoc, eqToHom_trans_assoc]
    rw [eqToHom_eq_homMk]
    erw [homMk_comp]
    exact homMk_eq_of_slices (by simp [SlicedTangle.comp, T])
  refine Eq.trans ?_ (rowsValue_closure T)
  unfold RibbonDiagramB.closure
  simp only [Interpretation.value]
  exact congrArg (fun f => _ ≫ ((f ≫ _) ⊗ₘ _) ≫ _) hT

end DGGPR

end
