import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.GammaTower.CoherentPrism

/-!
# The shift of a tower

For a tower `X` the tower `m ↦ X_(m+1)` maps to `X` by the transitions and receives the homotopy
limit of `X` by restriction along the successor.  Both composites of the two maps of homotopy
limits are homotopic to the identity.

## Main results

* `HigherCat.Bridge.towerRestrict X`: restriction along the successor.
* `HigherCat.Bridge.homotopyClass_towerRestrict_postcomp`: restriction followed by the
  transitions is homotopic to the identity.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite

namespace HigherCat.Bridge

/-- The homotopy limit of a tower. -/
abbrev towerHolim (X : ℕᵒᵖ ⥤ SSet.{u}) : SSet.{u} :=
  coherentNat (𝟙_ (ℕᵒᵖ ⥤ SSet.{u})) X

/-- The successor as a functor. -/
def succFunctor : ℕ ⥤ ℕ :=
  (show Monotone Nat.succ from fun _ _ => Nat.succ_le_succ).functor

/-- The transitions of a tower, from the shifted tower to the tower. -/
def shiftToSelf : succFunctor.op ⟶ 𝟭 ℕᵒᵖ where
  app j := (homOfLE (Nat.le_succ j.unop) : j.unop ⟶ Nat.succ j.unop).op
  naturality _ _ _ := Subsingleton.elim _ _

variable (X : ℕᵒᵖ ⥤ SSet.{u})

/-- The transition map from the shifted tower to the tower. -/
def shiftMap : succFunctor.op ⋙ X ⟶ X :=
  Functor.whiskerRight shiftToSelf X

/-- Restriction of the homotopy limit along the successor. -/
def towerRestrict : towerHolim X ⟶ towerHolim (succFunctor.op ⋙ X) :=
  coherentNat.reindex succFunctor.op (𝟙_ (ℕᵒᵖ ⥤ SSet.{u})) X

/-- Restriction along the successor followed by the transitions is homotopic to the identity. -/
theorem homotopyClass_towerRestrict_postcomp :
    HomotopyClass.mk (towerRestrict X ≫ coherentNat.postcomp _ (shiftMap X)) =
      HomotopyClass.mk (𝟙 (towerHolim X)) := by
  have h := coherentNat.homotopyClass_prism (arrowFunctor shiftToSelf)
    (𝟙_ (ℕᵒᵖ ⥤ SSet.{u})) X
  refine Eq.trans ?_ (h.trans ?_)
  · refine congrArg HomotopyClass.mk ?_
    ext Δ φ
    refine Subtype.ext ?_
    funext n σ
    change φ.1 n (σ ⋙ succFunctor.op) ≫ X.map (shiftToSelf.app σ.right) = _
    refine congrArg (φ.1 n (σ ⋙ succFunctor.op) ≫ ·) (congrArg X.map ?_)
    exact Subsingleton.elim _ _
  · refine congrArg HomotopyClass.mk ?_
    ext Δ φ
    exact Subtype.ext rfl

/-- Restriction commutes with maps of towers. -/
theorem postcomp_towerRestrict {X Y : ℕᵒᵖ ⥤ SSet.{u}} (β : X ⟶ Y) :
    coherentNat.postcomp _ β ≫ towerRestrict Y =
      towerRestrict X ≫ coherentNat.postcomp _ (Functor.whiskerLeft succFunctor.op β) :=
  rfl

end HigherCat.Bridge
