/-
The residual fields of the empty manifold.
-/
import Canon.FieldTheoryResults.BVBFV.ResidualSpace
import Canon.Lemmas.FieldTheory.BVBFV.EmptyPiece

/-!
# The residual space of the empty manifold

The empty polarised manifold has a space of residual fields without coordinates.

## Main definitions

* `FieldTheoryResults.BVBFV.EmptyModel.emptySpace`: this space.
-/

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.EmptyModel

open _root_.BVBFV _root_.BVBFV.EmptyModel

/-- The empty manifold has the space of residual fields without coordinates. -/
def emptySpace (n : ℕ) : ResidualSpace (emptyPiece n) where
  Res := Empty
  deg r := r.elim
  deg_le r := r.elim
  chi r := r.elim
  chiDual r := r.elim
  duality r := r.elim
  differential r := r.elim
  differential_eq_zero r := r.elim
  extDeriv_chi r := r.elim
  extDeriv_chiDual r := r.elim
  exists_cycle _ α := ⟨fun r => r.elim, fun r => r.elim, fun r => r.elim, α, rfl,
    fun x => (x : Empty).elim⟩
  exists_primitive _ _ _ _ _ _ := ⟨fun r => r.elim, fun r => r.elim⟩
  propagator := 0
  smooth_propagator := ⟨fun x => (x.1 : Empty).elim, fun x => (x : Empty).elim⟩
  propagator_aPart z := (z : Empty).elim
  propagator_bPart z := (z : Empty).elim
  extDeriv_propagator x := (x.1 : Empty).elim
  propagator_sphere y := (y : Empty).elim

end FieldTheoryResults.BVBFV.EmptyModel

end
