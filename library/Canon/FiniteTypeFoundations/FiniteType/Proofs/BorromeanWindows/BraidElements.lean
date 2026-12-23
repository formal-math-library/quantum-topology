/-
Crossings of three and of four upward strands as elements of a group.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.BorromeanWindows.Insertion
import Canon.FiniteTypeFoundations.FiniteType.Proofs.BorromeanWindows.Identities
import Mathlib.Algebra.Group.Opposite
import Mathlib.CategoryTheory.Endomorphism

/-!
# Crossings of three and of four strands

The crossings of neighbouring strands among three or four strands of one sign are elements of
the automorphism group, read upwards from the lowest, and satisfy the braid relations.

## Main definitions

* `FiniteTypeFoundations.ThreeStrands.left`, `right`, `FiniteTypeFoundations.FourStrands.left`,
  `middle`, `right`.
* `FiniteTypeFoundations.upHom`: the morphism of an element.

## Main results

* The braid relations of these elements, and `upHom_mul`.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat MulOpposite

noncomputable section

namespace FiniteTypeFoundations

/-- The morphism of an automorphism read upwards. -/
abbrev upHom {T : RibbonCat} (x : (Aut T)ᵐᵒᵖ) : T ⟶ T :=
  x.unop.hom

theorem upHom_mul {T : RibbonCat} (x y : (Aut T)ᵐᵒᵖ) : upHom (x * y) = upHom x ≫ upHom y :=
  rfl

namespace ThreeStrands

/-- Three strands. -/
abbrev strands : RibbonCat :=
  pt true ⊗ (pt true ⊗ pt true)

/-- The crossing of the two strands on the left. -/
def left : (Aut strands)ᵐᵒᵖ :=
  op (whiskerRightIso (X true true) (pt true))

/-- The crossing of the two strands on the right. -/
def right : (Aut strands)ᵐᵒᵖ :=
  op (whiskerLeftIso (pt true) (X true true))

theorem braid : left * right * left = right * left * right :=
  unop_injective (Iso.ext (yang_baxter true true true))

end ThreeStrands

namespace FourStrands

/-- Four strands. -/
abbrev strands : RibbonCat :=
  pt true ⊗ (pt true ⊗ (pt true ⊗ pt true))

/-- The crossing of the two strands on the left. -/
def left : (Aut strands)ᵐᵒᵖ :=
  op (whiskerRightIso (whiskerRightIso (X true true) (pt true)) (pt true))

/-- The crossing of the two strands in the middle. -/
def middle : (Aut strands)ᵐᵒᵖ :=
  op (whiskerRightIso (whiskerLeftIso (pt true) (X true true)) (pt true))

/-- The crossing of the two strands on the right. -/
def right : (Aut strands)ᵐᵒᵖ :=
  op (whiskerLeftIso (pt true) (whiskerLeftIso (pt true) (X true true)))

theorem braid_left : left * middle * left = middle * left * middle :=
  unop_injective (Iso.ext (congrArg (fun u : ThreeStrands.strands ⟶ ThreeStrands.strands =>
    (u ▷ pt true : strands ⟶ strands)) (yang_baxter true true true)))

theorem braid_right : middle * right * middle = right * middle * right :=
  unop_injective (Iso.ext (congrArg (fun u : ThreeStrands.strands ⟶ ThreeStrands.strands =>
    (pt true ◁ u : strands ⟶ strands)) (yang_baxter true true true)))

theorem commute : Commute left right :=
  unop_injective (Iso.ext (whisker_exchange (C := RibbonCat) (X true true).hom
    (X true true).hom).symm)

end FourStrands

end FiniteTypeFoundations

end
