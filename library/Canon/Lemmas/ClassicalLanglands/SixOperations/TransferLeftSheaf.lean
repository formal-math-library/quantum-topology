import Canon.ClassicalLanglands.DModule.Transfer

/-!
# The left transfer bimodule is a sheaf

## Main results

* `ClassicalLanglands.isSheaf_transferBimoduleLeft`: the sections of `D_{Y←X}` form a sheaf.
-/

universe u

open AlgebraicGeometry CategoryTheory

namespace ClassicalLanglands

/-- The sections of `D_{Y←X}` form a sheaf. -/
theorem isSheaf_transferBimoduleLeft {k : Type u} [Field k] [CharZero k]
    {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y) :
    TopCat.Presheaf.IsSheaf (transferBimoduleLeft f).carrier.presheaf :=
  (formRelativeAction f).isSheaf

end ClassicalLanglands
