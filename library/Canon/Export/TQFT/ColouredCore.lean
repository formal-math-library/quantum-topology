/-
The vectors of the solid torus with coloured core in the space of the torus.
-/
import Canon.Export.TQFT.CliffordSplitting
import Canon.Skein.ColoredKnot
import Canon.WRT.BHMVSpace

/-!
# The coloured cores in the space of the torus

In the theory of Blanchet, Habegger, Masbaum and Vogel the space of the torus is spanned by the
vectors `e i` of the solid torus whose core is coloured by the Jones–Wenzl idempotents.  They are
formed for the splitting of the sphere along the Clifford torus, whose first solid torus
`|z₂| < |z₁|` has the great circle `z₂ = 0` as its core.

## Main definitions

* `Export.colouredCoreVector hs R A i`: the vector `e i` for a splitting `s` of the sphere with
  `hs : Export.IsCliffordSplitting s`.
-/

noncomputable section

namespace Export

/-- The vector **`e i`** of the torus: the class `[v_i]`, in the space of the torus, of the skein
`v_i` of the first solid torus of the splitting along the Clifford torus, which is the core of the
solid torus coloured by the `i`-th Jones–Wenzl idempotent.  The framed core is taken parallel to
the great circle `z₂ = 0`, in the collar of the boundary: it is the band of the points
`(exp (2πi t), 1)` of the torus at the heights `u` with `|u| ≤ 1`, coloured `i` as in
`Skein.coloredKnot`, whose class is the Chebyshev polynomial `S_i` in the core.  This band is
isotopic in the solid torus to the band about the great circle itself.

See more: standard textbooks
See more: korinman-stated-skein-survey p.39
Convention: `e i` is the source's `[v_i]` in `V_A(Σ₁)`, the class of its skein `v_i = S_i(X)`; the splitting is along the Clifford torus (`hs`): the first circle factor is parallel to the core, the second a meridian; the band is pushed off the core into the half plane `x₃ = 0 < x₂`, framed towards `1` with linking number zero; any commutative ring and unit `A`. -/
def colouredCoreVector {s : WRT.HeegaardSplitting Surface.torusOrientation 1}
    (_hs : IsCliffordSplitting s) (R : Type*) [CommRing R] (A : Rˣ) (i : ℕ) :
    WRT.BHMVSpace s R A :=
  WRT.BHMVSpace.mk s R A (Skein.coloredKnot s.lowerOrientation A i fun p : ℝ × ℝ =>
    s.collar ((Circle.exp (2 * Real.pi * p.1), 1), p.2))

end Export

end
