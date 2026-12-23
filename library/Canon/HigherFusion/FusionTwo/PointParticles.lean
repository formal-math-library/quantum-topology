import Canon.CategoryTheory.Bicategory.Linear.KLinear
import Canon.CategoryTheory.Monoidal.Fusion.Tannakian.Symmetric
import Canon.Lemmas.Supplements.FusionTwo.EndUnitBraided

/-!
# Tannakian point particles

The point particles of a monoidal 2-category `B` form the category `ΩB` of endomorphisms of the
unit object: the tensor product is composition and the braiding is the interchange of composition
with the tensor product of `B`. All of them are bosons when this category is Tannakian.

## Main definitions

* `HigherFusion.HasTannakianPointParticles k MB`: the category `ΩB` is Tannakian.
-/

universe w w' v u

open CategoryTheory Bicategory

namespace HigherFusion

variable (k : Type w) [Field k] {B : Type u} [Bicategory.{w', v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]

/-- The monoidal 2-category `B` **has Tannakian point particles**, that is, all its point particles
are bosons, when the braided category `ΩB` of endomorphisms of its unit object, with composition as
tensor product and interchange as braiding, is equivalent, linearly and as a braided monoidal
category, to the category `Rep G` of representations of a finite group `G` with the flip.

See more: johnson-freyd-classification-topological-orders p.29
Convention: the page's case `ε = 1`, with no emergent fermions (`ΩB` is its `Ω²A`). For a braided `B` the braiding of `ΩB` is this interchange (Eckmann–Hilton), which is then symmetric, so only the monoidal structure is an argument. The interchange identifies the two unitors at the unit object by the 2-unitors; every other identification gives the same braiding. -/
def HasTannakianPointParticles (MB : MonoidalBicategory B) : Prop :=
  letI : Preadditive (EndMonoidal MB.tensorUnit.unit) :=
    inferInstanceAs (Preadditive (MB.tensorUnit.unit ⟶ MB.tensorUnit.unit))
  letI : Linear k (EndMonoidal MB.tensorUnit.unit) :=
    inferInstanceAs (Linear k (MB.tensorUnit.unit ⟶ MB.tensorUnit.unit))
  letI := Supplements.endUnitBraided MB
  IsTannakian k (EndMonoidal MB.tensorUnit.unit)

end HigherFusion
