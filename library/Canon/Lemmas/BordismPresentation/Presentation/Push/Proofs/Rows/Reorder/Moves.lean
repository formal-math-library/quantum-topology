/-
Insertions, removals and exchanges among the pairs of a component.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Merged.SelfSwaps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.Regroup
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Reorder.LoopNatural

/-!
# The pairs of a component moved

A loop put in behind a pair and exchanged with it is one put in before it, as the pair is a
natural map of colours; so is a loop taken out.  Loops and exchanges at other places pass.

## Main definitions

* `Push.insertRun`, `Push.removeRun`, `Push.swapAt`: a loop put in or taken out after some pairs
  of a component, and two neighbouring pairs exchanged.
* `Push.loopsCell`: a cell of the pairs of a component on states.

## Main results

* `Push.insertRun_swapAt`, `Push.swapAt_removeRun`: the exchanges carry the loops.
* `Push.LoopSwap.exists_swapAt`: the exchanges of `LoopSwap` are these.
-/

universe w v u₁ u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) (q : ℕ)

/-- A loop put in after the first `k` pairs of a component, at the end if there are fewer. -/
def insertRun : (g k : ℕ) → (pairsRun D (loops q g) ⟶ pairsRun D (loops q (g + 1)))
  | _, 0 => (λ_ _).inv ≫ loopCell D 0 ▷ _
  | 0, _ + 1 => (λ_ _).inv ≫ loopCell D 0 ▷ _
  | g + 1, k + 1 => _ ◁ insertRun g k
termination_by structural _ k => k

/-- The pair after the first `k` of a component taken out, the last if there are fewer. -/
def removeRun : (g k : ℕ) → (pairsRun D (loops q (g + 1)) ⟶ pairsRun D (loops q g))
  | _, 0 => unloopCell D 0 ▷ _ ≫ (λ_ _).hom
  | 0, _ + 1 => unloopCell D 0 ▷ _ ≫ (λ_ _).hom
  | g + 1, k + 1 => _ ◁ removeRun g k
termination_by structural _ k => k

/-- The pairs `j` and `j + 1` of a component exchanged; trivial unless `j + 2 ≤ g`. -/
def swapAt : (g j : ℕ) → (pairsRun D (loops q g) ≅ pairsRun D (loops q g))
  | g + 1, j + 1 => whiskerLeftIso _ (swapAt g j)
  | g + 2, 0 => swapRun D 0 0 (loops q g)
  | 0, _ => Iso.refl _
  | 1, 0 => Iso.refl _
termination_by structural _ j => j

variable {D q}

/-- The exchanges among the pairs of the newest colour are those at a place. -/
theorem LoopSwap.exists_swapAt {g : ℕ} {lam : pairsRun D (loops q g) ≅ pairsRun D (loops q g)}
    (h : LoopSwap D g lam) : ∃ j, j + 2 ≤ g ∧ lam = swapAt D q g j := by
  induction h with
  | head g => exact ⟨0, by omega, rfl⟩
  | cons _ ih =>
    obtain ⟨j, hj, rfl⟩ := ih
    exact ⟨j + 1, by omega, rfl⟩

section Cells

variable {B : Type*} [Bicategory B] {a : B} {P L L' : a ⟶ a}

/-- A cell put in after a pair and exchanged with it. -/
theorem insert_swap (x : 𝟙 a ⟶ P) (R : P ≫ P ≅ P ≫ P)
    (h : x ▷ P ≫ R.inv = (λ_ P).hom ≫ (ρ_ P).inv ≫ P ◁ x) (L : a ⟶ a) :
    P ◁ ((λ_ L).inv ≫ x ▷ L) ≫ ((α_ P P L).symm ≪≫ whiskerRightIso R L ≪≫ α_ _ _ _).hom =
      (λ_ (P ≫ L)).inv ≫ x ▷ (P ≫ L) := by
  have h' : (ρ_ P).inv ≫ P ◁ x ≫ R.hom = (λ_ P).inv ≫ x ▷ P := by
    rw [← cancel_mono R.inv]
    simp [h]
  calc _ = 𝟙 _ ⊗≫ ((ρ_ P).inv ≫ P ◁ x ≫ R.hom) ▷ L ⊗≫ 𝟙 _ := by
        dsimp [whiskerLeftIso, whiskerRightIso]; bicategory
    _ = _ := by rw [h']; bicategory

/-- A cell taken out before a pair, after an exchange with it. -/
theorem swap_remove (y : P ⟶ 𝟙 a) (R : P ≫ P ≅ P ≫ P)
    (h : R.hom ≫ y ▷ P ≫ (λ_ P).hom = P ◁ y ≫ (ρ_ P).hom) (L : a ⟶ a) :
    ((α_ P P L).symm ≪≫ whiskerRightIso R L ≪≫ α_ _ _ _).hom ≫ y ▷ (P ≫ L) ≫ (λ_ _).hom =
      P ◁ (y ▷ L ≫ (λ_ L).hom) := by
  calc _ = 𝟙 _ ⊗≫ (R.hom ≫ y ▷ P ≫ (λ_ P).hom) ▷ L ⊗≫ 𝟙 _ := by
        dsimp [whiskerLeftIso, whiskerRightIso]; bicategory
    _ = _ := by rw [h]; bicategory

/-- A cell passes an exchange in front of it. -/
theorem cell_swap (R : P ≫ P ≅ P ≫ P) (z : L ⟶ L') :
    P ◁ P ◁ z ≫ ((α_ P P L').symm ≪≫ whiskerRightIso R L' ≪≫ α_ _ _ _).hom =
      ((α_ P P L).symm ≪≫ whiskerRightIso R L ≪≫ α_ _ _ _).hom ≫ P ◁ P ◁ z := by
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc _ = 𝟙 _ ⊗≫ ((P ≫ P) ◁ z ≫ R.hom ▷ L') ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

end Cells

variable (hnat : (ColourMap.pair D (0 : Fin (q + 1)) 0).IsNatural D.assoc D.leftUnit)

include hnat in
/-- **A loop put in behind a pair and exchanged with it** is put in before it. -/
theorem insertRun_swapAt : ∀ g j : ℕ, j + 1 ≤ g →
    insertRun D q g (j + 1) ≫ (swapAt D q (g + 1) j).hom = insertRun D q g j
  | g + 1, 0, _ =>
    insert_swap (loopCell D (0 : Fin (q + 1))) ((ColourMap.pair D 0 0).pairNat 0 0)
      (ColourMap.loopCell_natural hnat 0) _
  | g + 1, j + 1, h => (Bicategory.whiskerLeft_comp _ _ _).symm.trans
      (congrArg (fun z => _ ◁ z) (insertRun_swapAt g j (by omega)))

include hnat in
/-- **A loop exchanged with the pair before it and taken out** is taken out where it was. -/
theorem swapAt_removeRun : ∀ g j : ℕ, j + 1 ≤ g →
    (swapAt D q (g + 1) j).hom ≫ removeRun D q g j = removeRun D q g (j + 1)
  | g + 1, 0, _ =>
    swap_remove (unloopCell D (0 : Fin (q + 1))) ((ColourMap.pair D 0 0).pairNat 0 0)
      (ColourMap.unloopCell_natural hnat 0) _
  | g + 1, j + 1, h => (Bicategory.whiskerLeft_comp _ _ _).symm.trans
      (congrArg (fun z => _ ◁ z) (swapAt_removeRun g j (by omega)))

omit hnat

/-- A loop put in behind two exchanged pairs passes their exchange. -/
theorem insertRun_swapAt_before : ∀ g j : ℕ, j + 2 ≤ g →
    insertRun D q g (j + 2) ≫ (swapAt D q (g + 1) j).hom =
      (swapAt D q g j).hom ≫ insertRun D q g (j + 2)
  | g + 2, 0, _ => cell_swap _ (insertRun D q g 0)
  | g + 1, j + 1, h => (Bicategory.whiskerLeft_comp _ _ _).symm.trans
      ((congrArg (fun z => _ ◁ z) (insertRun_swapAt_before g j (by omega))).trans
        (Bicategory.whiskerLeft_comp _ _ _))

/-- A loop taken out behind two exchanged pairs passes their exchange. -/
theorem removeRun_swapAt_before : ∀ g j : ℕ, j + 2 ≤ g →
    removeRun D q g (j + 2) ≫ (swapAt D q g j).hom =
      (swapAt D q (g + 1) j).hom ≫ removeRun D q g (j + 2)
  | g + 2, 0, _ => cell_swap _ (removeRun D q g 0)
  | g + 1, j + 1, h => (Bicategory.whiskerLeft_comp _ _ _).symm.trans
      ((congrArg (fun z => _ ◁ z) (removeRun_swapAt_before g j (by omega))).trans
        (Bicategory.whiskerLeft_comp _ _ _))

/-- A cell between the pairs of a component, on states with letters of its colour and further
colours behind. -/
def loopsCell (L : List PUnit.{u + 1}) (ps : List (Fin q × Fin q)) {g g' : ℕ}
    (κ : pairsRun D (loops q g) ⟶ pairsRun D (loops q g')) :
    (⟨q + 1, constNest 0 L, loops q g ++ olderPairs ps⟩ : State L).value D ⟶
      (⟨q + 1, constNest 0 L, loops q g' ++ olderPairs ps⟩ : State L).value D :=
  Forest.openForest D.mul D.unit (q + 1) (constNest (0 : Fin (q + 1)) L) ◁
    (((pairsRunAppend D _ _).hom ≫ κ ▷ _ ≫ (pairsRunAppend D _ _).inv) ▷
      Forest.dropAll D.counit (q + 1))

variable {L : List PUnit.{u + 1}}

/-- Cells of the pairs compose on states. -/
theorem loopsCell_comp (ps : List (Fin q × Fin q)) {g g' g'' : ℕ}
    (κ : pairsRun D (loops q g) ⟶ pairsRun D (loops q g'))
    (κ' : pairsRun D (loops q g') ⟶ pairsRun D (loops q g'')) :
    loopsCell.{w, v, u₁, u} L ps (κ ≫ κ') = loopsCell L ps κ ≫ loopsCell L ps κ' := by
  refine Eq.trans ?_ (Bicategory.whiskerLeft_comp _ _ _)
  refine congrArg (fun z => _ ◁ z) (Eq.trans ?_ (comp_whiskerRight _ _ _))
  refine congrArg (fun z => z ▷ _) ?_
  simp

/-- The identity of the pairs is that of the state. -/
theorem loopsCell_id (ps : List (Fin q × Fin q)) (g : ℕ) :
    loopsCell.{w, v, u₁, u} L ps (𝟙 (pairsRun D (loops q g))) = 𝟙 _ := by
  rw [loopsCell, id_whiskerRight, Category.id_comp, Iso.hom_inv_id, id_whiskerRight,
    Bicategory.whiskerLeft_id]
  rfl

end BordismPresentation.Push
