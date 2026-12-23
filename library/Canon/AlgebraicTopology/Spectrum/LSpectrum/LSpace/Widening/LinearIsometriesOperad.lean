import Canon.AlgebraicTopology.Spectrum.LSpectrum.LSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Homotopy.Contractible

noncomputable section

namespace LinearIsometriesOperadWidening

open CoordinateFree WithLp

/-- The sources' standing assumption fails at this instance: `ℂ` is not a universe, its real
dimension being finite, not `ℵ₀`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, 3.1.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §1 (universe);
Notations 2.4; Mandell, Operads and operadic algebras in homotopy theory, arXiv:1912.13047, Example
3.4; May, Operadic tensor products and smash products.
Catalogue: ht-def-linear-isometries-operad. -/
theorem not_isUniverse_complex : ¬ IsUniverse ℂ := fun h => by
  have h1 := Module.rank_lt_aleph0 ℝ ℂ
  rw [h.rank_eq_aleph0] at h1
  exact lt_irrefl _ h1

end LinearIsometriesOperadWidening
