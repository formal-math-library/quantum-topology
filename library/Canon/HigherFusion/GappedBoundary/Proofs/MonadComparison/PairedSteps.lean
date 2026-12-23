/-
The values and endomorphisms of the factors of a paired module at a step into the module.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.ActionCorner
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.PairedCornerEndo
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.WhiskerAction

/-!
# The two factors of a paired module at a step into the module

At a step into the module an arrow as a module has the value of an identity, and every endomorphism
of it is that of the cells of a 3-cell; the module of an adjunction has the action as its value.

## Main results

* `HigherFusion.homMk_pairSelf_arrow`, `HigherFusion.homMk_pairSelf_action`
* `HigherFusion.exists_ofCell_endo`
-/

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open HigherFusion.AdjunctionCells
open Canon (MultiSimplex)
open Canon.MultiSimplicialSpace (Hom)

noncomputable section

namespace HigherFusion

variable {X : NUpleSimplicialSpace.{0} 3}
  {w : rightModuleCells₂.obj (op (biIndex 1 1))}

section Arrow

variable {x y : X.Obj} {M : (Hom x y).Object}
  {κ : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X}
  (hκ : ∀ {a b : ℕ} (w : rightModuleCells₂.obj (op (biIndex a b))), cubeValue κ w =
    (X.map (cubeHom (moduleCut₂ w) (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0) (𝟙 _)).op).app (op ⦋0⦌)
      (arrowCell M))
  (hw : IsOver κ ![x, y] w) {A T : (X.homSpace x y).Obj}
  (hA : IsRow κ (arrowsSpan x y) (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) A)
  (hT : IsRow κ (arrowsSpan x y) (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) T)

include hκ hw in
/-- At a step into the module both rows of a module of one arrow are the arrow. -/
theorem isRow_arrowPoint_step (hs : HasShape w 2 1 0) (r : Fin 2) :
    IsRow κ (arrowsSpan x y) (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ r)).op w) (arrowPoint M) :=
  CornerCells.isRow_arrowPoint (hκ := hκ) (hw.map κ _)
    (CornerCells.moduleCut₂_eq_id _ (hs.1.trans_ne (by decide)) hs.2.1)

include hκ in
/-- At the step the value of the arrow is an identity. -/
theorem homMk_pairSelf_arrow (hs : HasShape w 2 1 0) (e : A = T) :
    hoCat.homMk (pairSelf κ κ (fun _ _ => rfl) (arrowsSpan x y) w hw A T hA hT) =
      eqToHom (congrArg hoCat.mk e) := by
  obtain rfl : A = arrowPoint M := hA.unique (isRow_arrowPoint_step hκ hw hs 0)
  subst e
  have h₁ := CornerCells.self_eq_arrowUnit (hκ := hκ) (κ' := κ) (fun _ _ => rfl) w hw hA hT
    (CornerCells.moduleCut₂_eq_id w (hs.1.trans_ne (by decide)) hs.2.1)
  have h₂ := CornerCells.self_eq_arrowUnit (hκ := hκ) (κ' := κ) (fun _ _ => rfl)
    (CornerCells.lastStep w) (hw.map κ (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1))
    (CornerCells.isRow_lastStep w 0 hT) (CornerCells.isRow_lastStep w 1 hT)
    (CornerCells.moduleCut₂_eq_id _ ((hasShape_lastStep hs).1.trans_ne (by decide))
      (hasShape_lastStep hs).2.1)
  rw [eqToHom_refl]
  exact (congrArg hoCat.homMk (h₁.trans (h₂.symm.trans
    (CornerCells.lastStep_self (fun _ _ => rfl) w hw hT)))).trans (hoCat.homMk_idHom _)

include hκ in
/-- **Every endomorphism at the step is that of the cells of a 3-cell.** -/
theorem exists_ofCell_endo (fX : Canon.IsInjectivelyFibrant X)
    (hS : ∀ A : (X.homSpace x y).Obj, IsSegalSpace ((X.homSpace x y).homSpace A A).zeroSlice)
    (hs : HasShape w 2 1 0)
    (e' : stepSelf (μ' := κ) hw hA hT (fun _ _ => rfl) ⟶
      stepSelf (μ' := κ) hw hA hT (fun _ _ => rfl)) :
    ∃ (ε : (X.obj (op (cubeIndex 1 1 edgeLevel))) _⦋0⦌) (hc : _) (hb : _) (ha : _),
      stepEndo hw hA hT (fun _ _ => rfl) (CornerCells.ofCell κ (arrowCell M) hκ ε hc hb ha) =
        e' := by
  obtain rfl : A = arrowPoint M := hA.unique (isRow_arrowPoint_step hκ hw hs 0)
  obtain rfl : T = arrowPoint M := hT.unique (isRow_arrowPoint_step hκ hw hs 1)
  have hcut := CornerCells.moduleCut₂_eq_id w (hs.1.trans_ne (by decide)) hs.2.1
  have h₁ := CornerCells.self_eq_arrowUnit (hκ := hκ) (κ' := κ) (fun _ _ => rfl) w hw hA hT hcut
  obtain ⟨ε, hc, hb, ha, he⟩ := exists_strict_corner fX M (hS _)
    (eqToHom (congrArg hoCat.mk h₁).symm ≫ e' ≫ eqToHom (congrArg hoCat.mk h₁))
  refine ⟨ε, hc, hb, ha, ?_⟩
  have k := CornerCells.endo_ofCell (hκ := hκ) (κ' := κ) (hc := hc) (hb := hb) (ha := ha)
    (fun _ _ => rfl) w hw hA hT hcut he h₁
  exact (cancel_epi (eqToHom (congrArg hoCat.mk h₁).symm)).1
    ((cancel_mono (eqToHom (congrArg hoCat.mk h₁))).1
      (((Category.assoc _ _ _).trans k).trans (Category.assoc _ _ _).symm))

end Arrow

/-- The value at the action is the image of the action. -/
theorem homMk_pairSelf_action (f : adjunctionShape ⟶ X)
    {μ : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X}
    (hμ : μ = (truncation 2 1).map (rightModuleIncl ≫ moduleToAdjunction ≫ f))
    (hs : HasShape w 2 1 0) (hw : IsOver μ ![objMap f one, objMap f two] w)
    {A T : (X.homSpace (objMap f one) (objMap f two)).Obj}
    (hA : IsRow μ (arrowsSpan (objMap f one) (objMap f two)) (rightModuleCells₂.map
      (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) A)
    (hT : IsRow μ (arrowsSpan (objMap f one) (objMap f two)) (rightModuleCells₂.map
      (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) T)
    (eA : objMap (homSpaceMap f one two) leftWord = A)
    (eT : objMap (homSpaceMap f one two) left = T) :
    hoCat.homMk (pairSelf μ μ (fun _ _ => rfl) (arrowsSpan (objMap f one) (objMap f two)) w hw A T
        hA hT) =
      hoCat.homMk (objMap (homSpaceMapOfEq (homSpaceMap f one two) eA eT) action) := by
  subst eA eT
  exact valueArrow_eq_readAction f μ (hμ ▸ cubeValue_moduleStep f hs) hw hA hT

end HigherFusion

end
