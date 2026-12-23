import Canon.Coxeter.ArtinTypes
import Canon.GarsideBaxter.IntervalComplex
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Asphericity of the dual interval complex

For an irreducible affine Coxeter system and a Coxeter element, the interval complex is connected
and has no higher homotopy.
-/

open scoped Topology

namespace GarsideBaxter

/-- **The dual interval complex is aspherical** (Paolini–Salvetti). For an irreducible affine
Coxeter system with a Coxeter element `w`, the interval complex is connected and its homotopy
groups of degree at least two vanish at every base point.

Catalogue: qt-thm-w-step-interval-complex-is-aspherical -/
theorem intervalComplex_aspherical {B W : Type*} [Finite B] [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (hM : M.IsIrreducibleAffine) {w : W}
    (hw : IsCoxeterElement cs w) :
    PathConnectedSpace (IntervalComplex cs w) ∧
      ∀ x : IntervalComplex cs w, ∀ n ≥ 2, Subsingleton (π_ n (IntervalComplex cs w) x) :=
  sorry

end GarsideBaxter
