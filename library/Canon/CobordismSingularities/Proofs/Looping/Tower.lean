import Canon.CobordismSingularities.Proofs.Looping.Shapes
import Canon.CobordismSingularities.Proofs.Looping.Step

/-!
# Towers of looped cells

Starting from a cell in `d₀` directions, a tower has in `d₀ + i` directions a cell of the index
with `i` first entries `1` which a map to the delooping takes to the cell before it.  If the maps
are equivalences and the targets at each height loop to targets of the height before, an
equivalence at the bottom gives one at every height.

## Main definitions

* `CobordismSingularities.Looping.towerIndex c₀ i`, `towerPart B₀ i`: the indices and the parts.

## Main results

* `CobordismSingularities.Looping.isEquivFor_cellNat_tower`: the induction.
* `CobordismSingularities.Looping.towerIndex_zeroIndex`, `towerPart_looped`,
  `towerPart_outOfUnit`: the indices and parts of the looped cells.
-/

open CategoryTheory Opposite HigherCat CobordismLow CobordismLow.Local
  CobordismProgram CobordismProgram.Retract

noncomputable section

namespace CobordismSingularities.Looping

variable {d₀ : ℕ}

/-- The index with `i` more first entries `⦋1⦌`. -/
def towerIndex (c₀ : Fin d₀ → SimplexCategory) : (i : ℕ) → Fin (d₀ + i) → SimplexCategory
  | .zero => c₀
  | .succ i => arrowOver (towerIndex c₀ i)

/-- The part extended by `i` looped directions. -/
def towerPart {c₀ : Fin d₀ → SimplexCategory} (B₀ : UnitPart c₀) :
    ∀ i, UnitPart (towerIndex c₀ i)
  | .zero => B₀
  | .succ i => extendPart (towerPart B₀ i)

open Simplicial

/-- **The induction on the looped directions.** -/
theorem isEquivFor_cellNat_tower {c₀ : Fin d₀ → SimplexCategory} {B₀ : UnitPart c₀}
    (P : ∀ i, (SegalGamma ⥤ NUpleSimplicialSpace.{0} (d₀ + i)) → Prop)
    (hPT : ∀ i C, P i C → IsTarget C) (hPL : ∀ i C, P (i + 1) C → P i (loopTarget C))
    (A : ∀ i, SegalGamma ⥤ NUpleSimplicialSpace.{0} (d₀ + i))
    (L : ∀ i, Functor.uncurry.obj (A (i + 1)) ⟶
      deloopIndex (d₀ + i) ⋙ Functor.uncurry.obj (A i))
    (hL : ∀ i d, HigherCat.IsWeakEquivalence ((L i).app d))
    (p : ∀ i, (((A i).obj (1 : ℕ)).obj (op (towerIndex c₀ i))) _⦋0⦌)
    (hp : ∀ i, (towerPart B₀ i).IsTrivialOn (p i))
    (hpp : ∀ i, ((L i).app (arrowAt (towerIndex c₀ i))).app (op ⦋0⦌) (p (i + 1)) =
      ((Functor.uncurry.obj (A i)).map (cellArrow (towerIndex c₀ i))).app (op ⦋0⦌) (p i))
    (base : ∀ C, P 0 C → IsEquivFor C (B₀.cellNat (p 0) (hp 0))) :
    ∀ i C, P i C → IsEquivFor C ((towerPart B₀ i).cellNat (p i) (hp i)) := by
  intro i
  induction i with
  | zero => exact base
  | succ i ih =>
    intro C hC
    have hT := hPT (i + 1) C hC
    have hT' := hPT i _ (hPL i C hC)
    exact isEquivFor_cellNat_of_looped hT hT' (shapeMap (towerPart B₀ i))
      (isEquivFor_shapeMap _ hT) (shapeMap_app_top _) (L i)
      (.of_isLocal (isLocal_of_levelwise (hL i)) hT) (p (i + 1)) (hp (i + 1)) (p i) (hp i) (hpp i)
      (ih _ (hPL i C hC))

/-- The tower over the objects has the indices of the looped morphisms. -/
theorem towerIndex_zeroIndex (d₀ : ℕ) :
    ∀ i, towerIndex (zeroIndex d₀) i = morphismIndex (d₀ + i) i := fun i => by
  induction i with
  | zero => exact funext fun d => (morphismIndex_of_le (Nat.zero_le _)).symm
  | succ i ih => exact (congrArg arrowOver ih).trans (morphismIndex_succ (d₀ + i) i).symm

/-- The tower over the arrows has the indices of the morphisms out of the unit. -/
theorem towerIndex_arrowIndex (m : ℕ) :
    ∀ i, towerIndex (arrowIndex m) i = morphismIndex (m + 1 + i) (i + 1) := fun i => by
  induction i with
  | zero => exact funext fun d => d.cases rfl fun d => (morphismIndex_of_le (by simp)).symm
  | succ i ih => exact (congrArg arrowOver ih).trans (morphismIndex_succ (m + 1 + i) (i + 1)).symm

/-- The tower over the boundary of no looped direction is the boundary of the looped ones. -/
theorem towerPart_looped (c₀ : Fin d₀ → SimplexCategory) :
    ∀ i, towerPart (UnitPart.looped 0 c₀) i = UnitPart.looped i (towerIndex c₀ i) := fun i => by
  induction i with
  | zero => rfl
  | succ i ih => exact (congrArg extendPart ih).trans (extendPart_looped i _)

/-- The tower over the start of the arrows is the boundary and start of the looped ones. -/
theorem towerPart_outOfUnit (j : Fin d₀) (c₀ : Fin d₀ → SimplexCategory) (i : ℕ) :
    ∀ h : j.val + i < d₀ + i, towerPart (UnitPart.outOfUnit j c₀) i =
      UnitPart.outOfUnit ⟨j.val + i, h⟩ (towerIndex c₀ i) := by
  induction i with
  | zero => exact fun _ => rfl
  | succ i ih =>
    exact fun _ => (congrArg extendPart (ih (by omega))).trans (extendPart_outOfUnit _ _)

end CobordismSingularities.Looping
