import Canon.AlgebraicTopology.Spectrum.LSpectrum.LSpace
import Mathlib.Analysis.Complex.Isometry
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section

namespace LinearIsometriesWidening

open CoordinateFree

/-- The sources' standing assumption fails at this instance: `ℂ` is not a universe, its real
dimension being finite, not `ℵ₀`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §2.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §1; May,
Operadic tensor products and smash products.
Catalogue: ht-def-space-of-linear-isometries-l-u-u. -/
theorem not_isUniverse_complex : ¬ IsUniverse ℂ := fun h => by
  have h1 := Module.rank_lt_aleph0 ℝ ℂ
  rw [h.rank_eq_aleph0] at h1
  exact lt_irrefl _ h1

end LinearIsometriesWidening
