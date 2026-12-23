/-
Every smooth link in a three-manifold carries a framing.
-/
import Canon.Export.Skein.NormalField
import Canon.Skein.Cores
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Framings of smooth links

The statement that a smooth link in a three-manifold carries a framing, given as a field of
vectors transverse to the link and, for a link in the interior, as a framed link around it.
-/

open scoped Manifold ContDiff
open Function

noncomputable section

namespace Export

/-- **Every smooth link in a three-manifold has a framing.**  Let `M` be a smooth manifold,
possibly with boundary or corners, modelled on a three-dimensional real vector space, and let
`c 1, …, c n` be smooth curves of period `1` with nowhere vanishing velocity such that
`c i s = c j t` only if `i = j` and `t - s` is an integer.  Then along every `c i` there is a
periodic smooth field of tangent vectors of `M` which is nowhere tangent to the curve, that is, a
nowhere vanishing normal vector field.  If the curves lie in the interior of `M`, some framed link
has them as the centre lines of its components, with their parametrisations.

Catalogue: qt-thm-w-export-exists-framedlink-curve
Convention: manifolds are Hausdorff; a normal field is a field nowhere tangent to the curve; framed links lie in the interior of the manifold, so the form of the conclusion as a framed link assumes this of the curves, without which it is false, while the form as a vector field keeps all curves. -/
theorem exists_framedLink_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (hE : Module.finrank ℝ E = 3) {n : ℕ} {c : Fin n → ℝ → M}
    (hc : ∀ i, ContMDiff 𝓘(ℝ) I ∞ (c i)) (hper : ∀ i, Periodic (c i) 1)
    (hvel : ∀ i t, mfderiv 𝓘(ℝ) I (c i) t (1 : ℝ) ≠ 0)
    (hinj : ∀ i j s t, c i s = c j t → i = j ∧ ∃ k : ℤ, t = s + k) :
    (∀ i, ∃ ν : ℝ → TangentBundle I M, IsNormalField I (c i) ν ∧ Periodic ν 1) ∧
    ((∀ i t, I.IsInteriorPoint (c i t)) →
      ∃ (L : Skein.FramedLink I M) (C : Fin n → C(Circle, M)),
        L.HasCores C ∧ ∀ i s, C i (Circle.exp (2 * Real.pi * s)) = c i s) :=
  sorry

end Export
