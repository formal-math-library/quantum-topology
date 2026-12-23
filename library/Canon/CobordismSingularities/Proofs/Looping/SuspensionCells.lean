import Canon.CobordismSingularities.Proofs.Looping.HalfEndBase
import Canon.CobordismSingularities.Proofs.Looping.SuspensionTower

/-!
# The cells of the iterated suspensions

A map out of a pointed cell of objects gives, after `i` suspensions, one out of the pointed cell
of the objects with `i` looped directions, and a map out of one of arrows out of the unit one out
of that of the looped arrows.  They are seen as equivalences when the first are.

## Main definitions

* `CobordismSingularities.Looping.towerCell a i`: the cell suspended `i` times.
* `CobordismSingularities.Looping.loopedTowerHom g i`, `outTowerHom hd g i`: the maps.

## Main results

* `CobordismSingularities.Looping.suspTower_app_top_eq`: the values at the top elements.
* `CobordismSingularities.Looping.isEquivFor_loopedTowerHom`, `isEquivFor_outTowerHom`: the
  equivalences.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismLow CobordismLow.Local
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities.Looping

/-! ### Maps of pointed cells -/

section CellMap

variable {N : ℕ} {c c' : Fin N → SimplexCategory} {B : UnitPart c} {B' : UnitPart c'}

/-- The map of pointed cells given by a map of multi-indices. -/
abbrev cellMapHom (v : c ⟶ c')
    (h : ∀ ⦃l : Fin N → SimplexCategory⦄ (φ : l ⟶ c), B'.Mem (φ ≫ v) ↔ B.Mem φ) :
    pointedCellDiagram.{0} B ⟶ pointedCellDiagram.{0} B' :=
  Functor.whiskerRight (pointedCellMap v h) (uliftFunctor.{0, 0} ⋙ SimplicialObject.const (Type 0))

/-- Every target sees a change of name of the multi-index as an equivalence. -/
theorem isEquivFor_cellMapHom_eqToHom {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N}
    (hC : Local.IsTarget C) (e : c = c')
    (h : ∀ ⦃l : Fin N → SimplexCategory⦄ (φ : l ⟶ c), B'.Mem (φ ≫ eqToHom e) ↔ B.Mem φ) :
    IsEquivFor C (cellMapHom (eqToHom e) h) := by
  subst e
  obtain rfl : B = B' := Subtype.ext (funext fun l => funext fun φ =>
    propext ((h φ).symm.trans (iff_of_eq (congrArg (fun t => B'.Mem t) (Category.comp_id φ)))))
  have hid : cellMapHom (eqToHom rfl) h = 𝟙 (pointedCellDiagram.{0} B) := by
    refine NatTrans.ext (funext fun X => SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _
      fun z => ?_)
    exact congrArg ULift.up (Subtype.ext (Prod.ext (Category.comp_id z.down.1.1) rfl))
  rw [hid]
  exact IsEquivFor.of_isLocal (Local.isLocal_of_isIso _) hC

/-- A map of multi-indices with the identity in one more first direction. -/
abbrev arrowOverMap (v : c ⟶ c') : arrowOver c ⟶ arrowOver c' :=
  fun d => Fin.cases (motive := fun d => arrowOver c d ⟶ arrowOver c' d) (𝟙 (⦋1⦌ : SimplexCategory))
    (fun d => v d) d

end CellMap

/-! ### Towers -/

variable {d₀ : ℕ} {c₀ c₀' : Fin d₀ → SimplexCategory} {B₀ : UnitPart c₀} {A : Local.Diagram d₀}

/-- The tower of a map of multi-indices. -/
def towerHom (v : c₀ ⟶ c₀') (i : ℕ) : towerIndex c₀ i ⟶ towerIndex c₀' i :=
  match i with
  | 0 => v
  | i + 1 => arrowOverMap (towerHom v i)

/-- The cell suspended `i` times: `i` identities and the cell. -/
def towerCell (a : (A.obj (topIndex c₀)) _⦋0⦌) (i : ℕ) :
    (((iterSusp i).obj A).obj (topIndex (towerIndex c₀ i))) _⦋0⦌ :=
  match i with
  | 0 => a
  | i + 1 => suspCell (towerCell a i)

/-- The values at the top elements are the suspended cells. -/
theorem suspTower_app_top_eq (g : pointedCellDiagram.{0} B₀ ⟶ A) (i : ℕ) :
    ((suspTower g i).app (topIndex (towerIndex c₀ i))).app (op ⦋0⦌) (towerPart B₀ i).top =
      towerCell ((g.app (topIndex c₀)).app (op ⦋0⦌) B₀.top) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact (suspTower_app_top g i).trans (congrArg suspCell ih)

/-! ### Indices of looped cells -/

/-- The tower over morphisms has the indices of those with more looped directions. -/
theorem towerIndex_morphismIndex (d₀ a i : ℕ) :
    towerIndex (morphismIndex d₀ a) i = morphismIndex (d₀ + i) (a + i) := by
  induction i with
  | zero => rfl
  | succ i ih => exact (congrArg arrowOver ih).trans (morphismIndex_succ (d₀ + i) (a + i)).symm

/-- The looped objects at the height `i` have the index of the tower. -/
theorem morphismIndex_looped_eq (d₀ i : ℕ) :
    morphismIndex (d₀ + i) i = towerIndex (morphismIndex d₀ 0) i := by
  rw [towerIndex_morphismIndex, Nat.zero_add]

/-- The looped arrows at the height `i` have the index of the tower. -/
theorem morphismIndex_out_eq (d₀ i : ℕ) :
    morphismIndex (d₀ + i) (i + 1) = towerIndex (morphismIndex d₀ (0 + 1)) i := by
  rw [towerIndex_morphismIndex, Nat.zero_add, Nat.add_comm 1 i]

/-- The boundary of the looped objects is the part of the tower. -/
theorem mem_looped_rename (d₀ i : ℕ) ⦃l : Fin (d₀ + i) → SimplexCategory⦄
    (φ : l ⟶ morphismIndex (d₀ + i) i) :
    (towerPart (UnitPart.looped 0 (morphismIndex d₀ 0)) i).Mem
        (φ ≫ eqToHom (morphismIndex_looped_eq d₀ i)) ↔
      (UnitPart.looped i (morphismIndex (d₀ + i) i)).Mem φ := by
  rw [towerPart_looped]
  have key : ∀ {K} (e : morphismIndex (d₀ + i) i = K),
      (UnitPart.looped i K).Mem (φ ≫ eqToHom e) ↔
        (UnitPart.looped i (morphismIndex (d₀ + i) i)).Mem φ := by
    rintro K rfl
    rw [eqToHom_refl, Category.comp_id]
  exact key _

/-- The part of the arrows out of the unit is the part of the tower. -/
theorem mem_outOfUnit_rename (hd : 0 < d₀) (i : ℕ) ⦃l : Fin (d₀ + i) → SimplexCategory⦄
    (φ : l ⟶ morphismIndex (d₀ + i) (i + 1)) :
    (towerPart (UnitPart.outOfUnit ⟨0, hd⟩ (morphismIndex d₀ (0 + 1))) i).Mem
        (φ ≫ eqToHom (morphismIndex_out_eq d₀ i)) ↔
      (UnitPart.outOfUnit ⟨i, Nat.lt_add_of_pos_left hd⟩ (morphismIndex (d₀ + i) (i + 1))).Mem
        φ := by
  have hi : 0 + i < d₀ + i := by omega
  rw [towerPart_outOfUnit _ _ i hi]
  have key : ∀ {K} (e : morphismIndex (d₀ + i) (i + 1) = K) {j j' : Fin (d₀ + i)}, j = j' →
      ((UnitPart.outOfUnit j K).Mem (φ ≫ eqToHom e) ↔
        (UnitPart.outOfUnit j' (morphismIndex (d₀ + i) (i + 1))).Mem φ) := by
    rintro K rfl j j' rfl
    rw [eqToHom_refl, Category.comp_id]
  exact key _ (Fin.ext (Nat.zero_add i))

/-- The map out of the looped objects given by one out of the objects. -/
def loopedTowerHom (g : pointedCellDiagram.{0} (UnitPart.looped 0 (morphismIndex d₀ 0)) ⟶ A)
    (i : ℕ) :
    pointedCellDiagram.{0} (UnitPart.looped i (morphismIndex (d₀ + i) i)) ⟶ (iterSusp i).obj A :=
  cellMapHom (eqToHom (morphismIndex_looped_eq d₀ i)) (mem_looped_rename d₀ i) ≫ suspTower g i

/-- The map out of the looped arrows given by one out of the arrows. -/
def outTowerHom (hd : 0 < d₀)
    (g : pointedCellDiagram.{0} (UnitPart.outOfUnit ⟨0, hd⟩ (morphismIndex d₀ (0 + 1))) ⟶ A)
    (i : ℕ) :
    pointedCellDiagram.{0} (UnitPart.outOfUnit ⟨i, Nat.lt_add_of_pos_left hd⟩
      (morphismIndex (d₀ + i) (i + 1))) ⟶ (iterSusp i).obj A :=
  cellMapHom (eqToHom (morphismIndex_out_eq d₀ i)) (mem_outOfUnit_rename hd i) ≫ suspTower g i

/-! ### Changes of name -/

/-- A change of name keeps vertices. -/
theorem eqToHom_val {N : ℕ} {K K' : Fin N → SimplexCategory} (e : K = K') (d : Fin N)
    (x : Fin ((K d).len + 1)) :
    (((eqToHom e : K ⟶ K') d).toOrderHom x : ℕ) = x := by
  subst e
  rfl

/-! ### Equivalences -/

/-- The map out of the looped objects is seen as an equivalence when the base map is. -/
theorem isEquivFor_loopedTowerHom (hd : 0 < d₀)
    (g : pointedCellDiagram.{0} (UnitPart.looped 0 (morphismIndex d₀ 0)) ⟶ A)
    (base : ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} d₀,
      IsSymmetricMonoidalComplete C → HasDuals C → IsEquivFor C g)
    (i : ℕ) {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d₀ + i)}
    (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) :
    IsEquivFor C (loopedTowerHom g i) :=
  (isEquivFor_cellMapHom_eqToHom (isTarget_of_isSymmetricMonoidalComplete hC) _ _).comp
    (isEquivFor_suspTower hd g base i C hC hD)

/-- The map out of the looped arrows is seen as an equivalence when the base map is. -/
theorem isEquivFor_outTowerHom (hd : 0 < d₀)
    (g : pointedCellDiagram.{0} (UnitPart.outOfUnit ⟨0, hd⟩ (morphismIndex d₀ (0 + 1))) ⟶ A)
    (base : ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} d₀,
      IsSymmetricMonoidalComplete C → HasDuals C → IsEquivFor C g)
    (i : ℕ) {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d₀ + i)}
    (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) :
    IsEquivFor C (outTowerHom hd g i) :=
  (isEquivFor_cellMapHom_eqToHom (isTarget_of_isSymmetricMonoidalComplete hC) _ _).comp
    (isEquivFor_suspTower hd g base i C hC hD)

end CobordismSingularities.Looping

end
