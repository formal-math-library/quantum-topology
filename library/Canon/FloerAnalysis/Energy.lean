/-
The energy of a map of a plane domain into a Riemannian manifold.
-/
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The energy of a map

The a priori bounds on holomorphic discs in Floer theory are bounds on their energy, the Dirichlet
integral of the disc for a Riemannian metric on the target.

## Main definitions

* `FloerAnalysis.energy g Ω u`: the energy of the map `u` on the subset `Ω` of the complex plane,
  for the Riemannian metric `g` on the target.
-/

open MeasureTheory

open scoped Manifold ContDiff ENNReal

namespace FloerAnalysis

/-- The *energy* of the map `u` of the subset `Ω` of the complex plane into the manifold `M` with
the Riemannian metric `g`: one half of the integral over `Ω`, for the Lebesgue measure, of the
squared norm `|du|² = g(u_x, u_x) + g(u_y, u_y)` of the derivative of `u`, where `u_x` and `u_y`
are the images of `1` and `i` under it.  It is a non-negative extended real number, infinite when
the squared norm is not integrable.

See more: ozsvath-szabo-holomorphic-disks p.22
Convention: |du| is the Hilbert-Schmidt norm for the Euclidean metric of the plane; the source's Ω is open and u smooth on it, and for other Ω or u the same integral is taken, with du the derivative in the plane, zero where u is not differentiable. -/
noncomputable def energy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E fun x : M => TangentSpace I x)
    (Ω : Set ℂ) (u : ℂ → M) : ℝ≥0∞ :=
  2⁻¹ * ∫⁻ z in Ω, ENNReal.ofReal
    (g.inner (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)) +
      g.inner (u z) (mfderiv 𝓘(ℝ, ℂ) I u z Complex.I) (mfderiv 𝓘(ℝ, ℂ) I u z Complex.I))

end FloerAnalysis
