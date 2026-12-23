/-
Elliptic weights at a quasiregular Nahm pole.
-/
import Canon.Gauge.NahmPole.EdgeSobolev
import Canon.FurtherTheorems.NahmPole.EllipticWeight
import Canon.FurtherTheorems.NahmPole.QuasiregularTriple
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-!
# The Nahm pole boundary condition of a quasiregular homomorphism

The weights for which the linearised Kapustin–Witten equations are elliptic, and their Fredholm
property.
-/

open KapustinWitten
open scoped Manifold ContDiff Bundle Matrix.Norms.Frobenius

set_option maxSynthPendingDepth 3

namespace FurtherTheorems.NahmPole

universe u v w

/-- **Mazzeo–Witten, for quasiregular poles.**  Let `G` be a compact Lie group, `W` a compact
oriented Riemannian four-manifold with boundary, a product near it, and `(A, Φ)` a solution of the
Kapustin–Witten equations on `W` with the Nahm pole of a homomorphism `ϱ : su(2) → 𝔤`, given by
its triple `t`.  Then `ϱ` is quasiregular exactly when its commutant is finite.  If it is, let `L` be
the gauge-fixed linearisation at `(A, Φ)`.  Then `-1` is the largest negative and `1` the smallest
positive indicial root of `L` at every boundary point, every `λ₀` in `(-1, 1)` is an elliptic weight
of `L`, and for every elliptic weight `λ₀` the operator `L : y^(λ₀ + 1/2) H¹₀ → y^(λ₀ - 1/2) L²` is
Fredholm.

Catalogue: qt-thm-w-part-witten-fivebranes-khovanov-1
Convention: the boundary condition contains that the metric is a product near the boundary, as on p.36 of the source, and asks for the leading terms only, so polyhomogeneous solutions are among those treated; the indicial roots are meant for `ϱ ≠ 0`, as there are none for a finite group. -/
theorem isEllipticWeight_and_isFredholm_of_isQuasiregularTriple {n : Type u} [Fintype n]
    [DecidableEq n] (G : Submonoid (Matrix n n ℂ)) (hG : IsCompactUnitaryGroup G)
    (t : Fin 3 → Matrix n n ℂ)
    {W : Type v} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] [CompactSpace W] [T2Space W]
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (o : Manifold.Orientation (𝓡∂ 4) W) (P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G) (F : Fields P)
    (hF : IsSolution g o F) (hpole : IsNahmPole g o t F) :
    (IsQuasiregularTriple G t ↔ (commutant G t : Set (Matrix n n ℂ)).Finite) ∧
    (IsQuasiregularTriple G t →
      (t ≠ 0 → ∀ x ∈ (𝓡∂ 4).boundary W,
        IsGreatest {lam | lam < 0 ∧ IsIndicialRoot P o (scaledLinearization g F) x lam} (-1) ∧
          IsLeast {lam | 0 < lam ∧ IsIndicialRoot P o (scaledLinearization g F) x lam} 1) ∧
      (∀ lam ∈ Set.Ioo (-1 : ℝ) 1, IsEllipticWeight P o (scaledLinearization g F) lam) ∧
      ∀ lam, IsEllipticWeight P o (scaledLinearization g F) lam → ∀ 𝒰 : Atlas P o,
        ∃ T : EdgeSobolev 𝒰 (lam + 1 / 2) →L[ℝ] EdgeLebesgue 𝒰 (lam + 1 / 2 - 1),
          IsLinearisationOn g F T ∧ T.IsFredholm) :=
  sorry

end FurtherTheorems.NahmPole
