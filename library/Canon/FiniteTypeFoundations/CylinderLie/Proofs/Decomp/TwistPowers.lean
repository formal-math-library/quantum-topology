/-
Powers of the twist as event families.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.TwistCaps
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.PresentedSlots
import Canon.Lemmas.Tangle.Ribbon.TwistBlock

/-!
# Powers of the twist

For the presented classes a power of the twist of a band is an event family in that band; on a
strand it is a block of curls, on the empty band it is nothing.

## Main definitions

* `FiniteTypeFoundations.twistPowApp`: a power of the twist at an object.

## Main results

* `FiniteTypeFoundations.isEventFamily_twistPowApp`.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab IsPath)
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations

variable {g : ℕ}

/-- The integer power of the twist at an object. -/
def twistPowApp (t : ℤ) (a : RibbonCat) : a ⟶ a :=
  ((show Aut a from twist.app a) ^ t).hom

/-- A power of the twist of a strand. -/
theorem twistPowApp_pt (t : ℤ) (s : Bool) : twistPowApp t (pt s) = (twistAut s ^ t).hom := by
  rw [twistPowApp, show (show Aut (pt s) from twist.app (pt s)) = twistAut s from
    Iso.ext (twistApp_pt s)]

/-- Nothing is twisted on the empty band. -/
theorem twistPowApp_unit (t : ℤ) : twistPowApp t (𝟙_ RibbonCat) = 𝟙 _ := by
  rw [twistPowApp, show (show Aut (𝟙_ RibbonCat) from twist.app _) = 1 from
    Iso.ext twistApp_unit, one_zpow]
  rfl

/-- A power of the twist of the variable is an event family for the presented classes. -/
theorem isEventFamily_twistPowApp {f : ℕ} {v u : List Bool} (t : ℤ) (X : RibbonCat) :
    IsEventFamily (fun φ : ofList v ⟶ ofList u => {x : CobordismClass g f | PresentsHom φ x})
      fun a => X ◁ twistPowApp t a := by
  have h := fun e => isEventFamily_twistSign (cup true) (cap' true)
    (fun e σ X => presentsHom_ring_true (g := g) (f := f) (v := v) (u := u) e σ X) e X
  induction t using Int.induction_on with
  | zero => exact (isEventFamily_whiskerRight (𝟙 X)).congr fun a => by simp [twistPowApp]; rfl
  | succ k ih =>
    refine ((h true).comp ih).congr fun a => ?_
    simp only [twistPowApp, twistSign, ← whiskerLeft_comp]
    rfl
  | pred k ih =>
    refine ((h false).comp ih).congr fun a => ?_
    have gen : ∀ x : Aut a, (x.inv ≫ (x ^ (-(k : ℤ))).hom) = (x ^ (-(k : ℤ) - 1)).hom := fun x => by
      rw [zpow_sub_one]; rfl
    exact (whiskerLeft_comp _ _ _).symm.trans (congrArg (X ◁ ·) (gen (twist.app a)))

end FiniteTypeFoundations

end
