/-
Thurston's complex invariant of an oriented hyperbolic 3-manifold.
-/
import Canon.Hyperbolic.ChernSimons
import Canon.Hyperbolic.Volume
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The complex volume of a hyperbolic 3-manifold

Thurston joined the volume and the Chern–Simons invariant of an oriented hyperbolic 3-manifold
`M` of finite volume, with or without cusps, into one non-zero complex number: the modulus is the
exponential of `2/π` times the volume and the angle is `4π` times the invariant of Chern and
Simons of the metric, which is a class modulo `1/2`.

## Main definitions

* `thurstonComplexVolume o`: that number for the oriented manifold `(M, o)`.
-/

open scoped Manifold Real

noncomputable section

/-- The exponential of Thurston's invariant, as a function of a volume `V` and of a value `c` of
the Chern–Simons invariant in the normalisation `c = 2π² CS`. -/
def complexVolumeExp (V c : ℝ) : ℂ :=
  Complex.exp (2 / π * (V : ℂ) + 4 * π * Complex.I * ((c / (2 * π ^ 2) : ℝ) : ℂ))

open Classical in
/-- Thurston's complex invariant `Z(M) = exp ((2/π) Vol M + 4π i CS M)` of an oriented hyperbolic
3-manifold `(M, o)` of finite volume, possibly with cusps.  Here `CS M = c / 2π²` for a value `c`
of `Hyperbolic.IsChernSimonsInvariant`; it is defined modulo `1/2`, so `Z(M)` does not depend on
the value chosen.

See more: gukov-a-polynomial p.9
See more: gukov-a-polynomial p.9
Convention: the constant left open by the source's proportionality sign is `1`; `0`, which is no value of the exponential, when `(M, o)` has no Chern–Simons invariant, in particular when `M` has no complete hyperbolic structure of finite volume. -/
def thurstonComplexVolume {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M) : ℂ :=
  if h : ∃ c : ℝ, Hyperbolic.IsChernSimonsInvariant o c then
    complexVolumeExp (Hyperbolic.volume M).toReal h.choose
  else 0

end
