import Canon.CobordismSingularities.Proofs.Looping.Export
import Canon.CobordismSingularities.Proofs.Looping.SuspensionTarget

/-!
# Suspended cells

The suspension of a pointed cell is the pointed cell of the extended part.  So a map out of a
pointed cell gives one out of the pointed cell at every height of the tower to the iterated
suspension, and when every target with duals sees the first as an equivalence, every target with
duals sees all of them as equivalences.

## Main definitions

* `CobordismSingularities.Looping.suspCellIso B`: the suspension of a pointed cell.
* `CobordismSingularities.Looping.iterSusp i`: the iterated suspension.
* `CobordismSingularities.Looping.suspTower g i`: the maps out of the pointed cells of a tower.

## Main results

* `CobordismSingularities.Looping.suspTower_app_top`: their values at the top elements.
* `CobordismSingularities.Looping.isEquivFor_suspTower`: the induction.
* `CobordismSingularities.Looping.isEquivFor_suspTower_coneEnd`: the instance of the point.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismLow CobordismLow.Local
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities.Looping

variable {N : ℕ} {c : Fin N → SimplexCategory} (B : UnitPart c)

/-- The zero map of the labels sends every label to the base point. -/
theorem zeroMap_app_toFun {d : ℕ} (Y : Local.Index d) (j : Fin (Nat.succ Y.1)) :
    ((zeroMap d).app Y).1.hom.toFun j = 0 := by
  show (SegalGamma.unitHom Y.1).hom.toFun ((toOrigin Y.1 0).hom.toFun j) = 0
  rw [show (toOrigin Y.1 0).hom.toFun j = 0 from Subsingleton.elim (α := Fin 1) _ _]
  exact (SegalGamma.unitHom Y.1).hom.map_point

/-- An element of a pointed cell is fixed under a constant head when it is the base point. -/
theorem fixHead_pointedCell {Y : Local.Index N} {e : SimplexCategory} (φ : e ⟶ ⦋1⦌)
    {l : SimplexCategoryᵒᵖ} (a : ((pointedCellDiagram.{0} B).obj Y).obj l) :
    fixHead (pointedCellDiagram.{0} B) φ a = a ↔ (IsConstHead φ → a.down.1.2 = 0) := by
  classical
  by_cases h : IsConstHead φ
  · rw [fixHead_of_isConstHead h]
    have e1 : (((pointedCellDiagram.{0} B).map ((zeroMap N).app Y)).app l a).down.1.2 = 0 := by
      show (if B.Mem _ then (0 : Fin (Nat.succ Y.1)) else _) = 0
      split_ifs
      · rfl
      · exact zeroMap_app_toFun Y _
    refine ⟨fun ha _ => ha ▸ e1, fun h0 => congrArg ULift.up (Subtype.ext (Prod.ext ?_ ?_))⟩
    · exact Category.id_comp _
    · exact e1.trans (h0 h).symm
  · simp [fixHead_of_not h, h]

/-- A map into the arrows over `c` from a head and a tail. -/
abbrev headTail {l : Fin (N + 1) → SimplexCategory} (h : l 0 ⟶ ⦋1⦌)
    (t : (fun d => l d.succ) ⟶ c) : l ⟶ arrowOver c :=
  fun d => Fin.cases (motive := fun d => l d ⟶ arrowOver c d) h (fun d => t d) d

/-- A map into the arrows over `c` is given by its head and its tail. -/
theorem headTail_eta {l : Fin (N + 1) → SimplexCategory} (φ : l ⟶ arrowOver c) :
    headTail (φ 0) (tailHom φ) = φ :=
  funext fun d => by induction d using Fin.cases <;> rfl

/-- The pointed cell of the extended part at an index, as pairs. -/
def suspCellEquiv (X : Local.Index (N + 1)) (l : SimplexCategoryᵒᵖ) :
    ((pointedCellDiagram.{0} (extendPart B)).obj X).obj l ≃
      HeadPair (pointedCellDiagram.{0} B) X l where
  toFun z := ⟨(z.down.1.1 0, ULift.up ⟨(tailHom z.down.1.1, z.down.1.2),
      fun h => z.down.2 (Or.inr h)⟩),
    (fixHead_pointedCell B _ _).2 fun h => z.down.2 (Or.inl h)⟩
  invFun p := ULift.up ⟨(headTail p.1.1 p.1.2.down.1.1, p.1.2.down.1.2), fun h =>
    h.elim (fun h => (fixHead_pointedCell B p.1.1 p.1.2).1 p.2 h) fun h => p.1.2.down.2 h⟩
  left_inv z := congrArg ULift.up (Subtype.ext (Prod.ext (headTail_eta z.down.1.1) rfl))
  right_inv _ := rfl

/-- **The suspension of a pointed cell is the pointed cell of the extended part.** -/
def suspCellIso : pointedCellDiagram.{0} (extendPart B) ≅
    (arrowSusp N).obj (pointedCellDiagram.{0} B) :=
  NatIso.ofComponents
    (fun X => NatIso.ofComponents (fun l => (suspCellEquiv B X l).toIso) fun _ => rfl)
    fun {X X'} f => SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _
      fun z : ((pointedCellDiagram.{0} (extendPart B)).obj X).obj l => by
      classical
      refine Subtype.ext (Prod.ext rfl ?_)
      show _ = fixHead (pointedCellDiagram.{0} B) ((f.2.unop ≫ z.down.1.1) 0) _
      by_cases h : IsConstHead ((f.2.unop ≫ z.down.1.1) 0)
      · rw [fixHead_of_isConstHead h]
        refine congrArg ULift.up (Subtype.ext (Prod.ext (Category.id_comp _).symm ?_))
        refine (if_pos (Or.inl h)).trans ?_
        symm
        show (if B.Mem _ then (0 : Fin _) else _) = 0
        split_ifs
        · rfl
        · exact zeroMap_app_toFun ((tailIndex N).obj X') _
      · rw [fixHead_of_not h]
        refine congrArg ULift.up (Subtype.ext (Prod.ext rfl ?_))
        exact if_congr ⟨fun h' => h'.resolve_left h, Or.inr⟩ rfl rfl

/-- The suspended cell: the identity head and the cell. -/
def suspCell {A : Local.Diagram N} (a : (A.obj (topIndex c)) _⦋0⦌) :
    (((arrowSusp N).obj A).obj (topIndex (arrowOver c))) _⦋0⦌ :=
  (⟨(𝟙 (⦋1⦌ : SimplexCategory), a), fixHead_of_not not_isConstHead_id a⟩ :
    HeadPair A (topIndex (arrowOver c)) _)

/-- The isomorphism takes the top element to the suspended top element. -/
theorem suspCellIso_app_top :
    ((suspCellIso B).hom.app (topIndex (arrowOver c))).app (op ⦋0⦌) (extendPart B).top =
      suspCell B.top := by
  classical
  refine Subtype.ext (Prod.ext rfl (congrArg ULift.up (Subtype.ext (Prod.ext rfl ?_))))
  show (if (extendPart B).Mem (𝟙 _) then (0 : Fin 2) else 1) = if B.Mem (𝟙 c) then 0 else 1
  refine if_congr ⟨fun h => ?_, fun h => Or.inr h⟩ rfl rfl
  exact h.resolve_left not_isConstHead_id

/-! ### Towers -/

variable {d₀ : ℕ}

/-- The iterated suspension. -/
def iterSusp (i : ℕ) : Local.Diagram d₀ ⥤ Local.Diagram (d₀ + i) :=
  match i with
  | 0 => 𝟭 _
  | i + 1 => iterSusp i ⋙ arrowSusp (d₀ + i)

variable {c₀ : Fin d₀ → SimplexCategory} {B₀ : UnitPart c₀} {A : Local.Diagram d₀}

/-- The maps out of the pointed cells of a tower given by a map out of the first. -/
def suspTower (g : pointedCellDiagram.{0} B₀ ⟶ A) (i : ℕ) :
    pointedCellDiagram.{0} (towerPart B₀ i) ⟶ (iterSusp i).obj A :=
  match i with
  | 0 => g
  | i + 1 => (suspCellIso (towerPart B₀ i)).hom ≫ (arrowSusp (d₀ + i)).map (suspTower g i)

/-- At the next height the value at the top element is the suspended one. -/
theorem suspTower_app_top (g : pointedCellDiagram.{0} B₀ ⟶ A) (i : ℕ) :
    ((suspTower g (i + 1)).app (topIndex (towerIndex c₀ (i + 1)))).app (op ⦋0⦌)
        (towerPart B₀ (i + 1)).top =
      suspCell (((suspTower g i).app (topIndex (towerIndex c₀ i))).app (op ⦋0⦌)
        (towerPart B₀ i).top) :=
  congrArg ((((arrowSusp (d₀ + i)).map (suspTower g i)).app _).app (op ⦋0⦌))
    (suspCellIso_app_top (towerPart B₀ i))

/-- **The induction**: when every symmetric monoidal complete target with duals sees a map out
of a pointed cell as an equivalence, so it sees the maps at every height of the tower. -/
theorem isEquivFor_suspTower (hd : 0 < d₀) (g : pointedCellDiagram.{0} B₀ ⟶ A)
    (base : ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} d₀,
      IsSymmetricMonoidalComplete C → HasDuals C → IsEquivFor C g) :
    ∀ (i : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d₀ + i)),
      IsSymmetricMonoidalComplete C → HasDuals C → IsEquivFor C (suspTower g i) := by
  intro i
  induction i with
  | zero => exact base
  | succ i ih =>
    intro C hC hD
    exact (IsEquivFor.of_isLocal (isLocal_of_isIso (suspCellIso (towerPart B₀ i)).hom)
      (isTarget_of_isSymmetricMonoidalComplete hC)).comp
      ((isEquivFor_arrowSusp_iff hC _).2 (ih (loopTarget C)
        (isSymmetricMonoidalComplete_loopTarget hC)
        (hasDuals_loopTarget_of_pos (hd.trans_le (Nat.le_add_right _ i)) hC hD)))

/-- **The point**: the suspensions of the end of the cone are seen as equivalences. -/
theorem isEquivFor_suspTower_coneEnd (m i : ℕ)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (m + 1 + i)}
    (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) :
    IsEquivFor C (suspTower ((UnitPart.looped 0 (zeroIndex (m + 1))).cellNat (coneEnd m)
      (isTrivialOn_looped_zero (coneEnd m))) i) :=
  isEquivFor_suspTower m.succ_pos _ (fun _ hC hD => isEquivFor_cellNat_coneEnd hC hD) i C hC hD

end CobordismSingularities.Looping

end
