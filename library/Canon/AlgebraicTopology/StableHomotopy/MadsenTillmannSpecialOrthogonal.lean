import Canon.AlgebraicTopology.StableHomotopy.MadsenTillmann
import Mathlib.Data.Real.Star

/-!
# The Madsen–Tillmann spectrum `MTSO_n`

The Madsen–Tillmann spectrum `MTSO_n` is the Thom spectrum of the negative of the universal
oriented bundle of rank `n`. Its `N`-th space is the Thom space over the Grassmannian
`Gr_n^+(ℝ^N)` of oriented `n`-planes in `ℝ^N` of the bundle whose fibre at a plane is the
quotient of `ℝ^N` by the plane, and the inclusion of `ℝ^N` in `ℝ^{N+1}`, under which the
quotient grows by a line, gives the structure maps.

## Main definitions

* `SequentialSpectrum.madsenTillmannSpecialOrthogonal n`: the spectrum `MTSO_n`.
-/

open Matrix StiefelThom

/-- The Madsen–Tillmann spectrum `MTSO_n`, the Thom spectrum of the virtual bundle `-V_n` over
`BSO_n`, where `V_n` is the universal oriented bundle of rank `n`, in the model `{Z_N}`: the
`N`-th space `Z_N` is the Thom space over the Grassmannian `Gr_n^+(ℝ^N)` of oriented `n`-planes
in `ℝ^N` of the quotient bundle `Q_{N-n}` of the trivial bundle `ℝ^N` by the tautological
bundle, and the `N`-th structure map `Σ Z_N → Z_{N+1}` is the map of Thom spaces over the
inclusion of `Gr_n^+(ℝ^N)` in `Gr_n^+(ℝ^{N+1})`, along which `Q_{N+1-n}` pulls back to the sum
of `Q_{N-n}` and a trivial line.

See more: fht-consistent-orientation-moduli p.11
See more: fht-consistent-orientation-moduli p.12
See more: schommer-pries-invertible-tft p.51
See more: fht-consistent-orientation-moduli p.11
See more: schommer-pries-invertible-tft p.51
Convention: an oriented `n`-plane of `ℝ^N` is a class of orthonormal frames `A` of `n` vectors of `ℝ^N` under the changes of frame `A ↦ A g⁻¹` for `g` in `SO(n)`, so that for `n = 0` there is one oriented plane, as `BSO_0` is a point; the quotient bundle is formed as the orthogonal complement of the plane; the Thom space is the unit disc bundle with the unit sphere bundle collapsed to the base point. -/
noncomputable def SequentialSpectrum.madsenTillmannSpecialOrthogonal (n : ℕ) :
    SequentialSpectrum.{0} :=
  spectrum (Submonoid.inclusion (specialUnitaryGroup_le_unitaryGroup :
    specialOrthogonalGroup (Fin n) ℝ ≤ orthogonalGroup (Fin n) ℝ)) Unit true 0
