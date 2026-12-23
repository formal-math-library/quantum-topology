import Canon.AlgebraicTopology.Spectrum.Orthogonal.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Maps of orthogonal spectra and the orthogonal groups

Maps of orthogonal spectra are determined by their maps of levels, and the orthogonal group `O(n)`
is compact.
-/

open CategoryTheory

universe u

namespace OrthogonalSpectrum

/-- Maps of orthogonal spectra with the same maps of levels are equal. -/
theorem hom_ext {X Y : OrthogonalSpectrum.{u}} {φ ψ : X ⟶ Y} (h : φ.f = ψ.f) : φ = ψ := by
  obtain ⟨f, _, _, _, _⟩ := φ
  obtain ⟨g, _, _, _, _⟩ := ψ
  cases h
  rfl

/-- `O(n)` is compact: it is closed and its entries lie in `[-1, 1]`. -/
theorem compactSpace_orthogonalGroup (n : ℕ) :
    CompactSpace (Matrix.orthogonalGroup (Fin n) ℝ) := by
  refine isCompact_iff_compactSpace.mp (IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    isClosed_unitary fun A hA i _ j _ => ?_)
  have := entry_norm_bound_of_unitary hA i j
  exact abs_le.mp (by simpa only [Real.norm_eq_abs] using this)

end OrthogonalSpectrum
