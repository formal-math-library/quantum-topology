/-
Ellipticity of the Nahm pole boundary problem for the Kapustin–Witten equations.
-/
import Canon.Gauge.NahmPole.EdgeSobolev
import Canon.Gauge.NahmPole.KernelElement
import Canon.Gauge.NahmPole.PolyhomogeneousFields
import Canon.Gauge.NahmPole.Knot.Condition
import Canon.Gauge.NahmPole.Knot.Model
import Canon.Gauge.NahmPole.Knot.WeightedSpaces
import Canon.Gauge.PrincipalTriple
import Canon.FurtherTheorems.NahmPole.EllipticWeight
import Canon.FurtherNotions.NahmPole.GaugeEquivalence
import Canon.FurtherNotions.NahmPole.KnotIndicialRoot
import Canon.FurtherNotions.NahmPole.KnotKernelElement
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-!
# Ellipticity of the Nahm pole boundary condition

The theorem of Mazzeo and Witten for a principal embedding: without knots, and with the condition
modified along a link in the boundary.
-/

open FurtherTheorems.NahmPole FurtherNotions.NahmPole
open scoped Manifold ContDiff Bundle Matrix.Norms.Frobenius

set_option maxSynthPendingDepth 3

namespace KapustinWitten

universe u v w

/-- **Mazzeo–Witten.**  Let `G` be a compact simple Lie group, `t` a principal `su(2)` triple in
its Lie algebra and `W` a compact oriented Riemannian four-manifold with boundary, a product near
it.  Let `L` be the gauge-fixed linearisation of the Kapustin–Witten equations at a solution
`(A, Φ)` with a Nahm pole.  Then `y · L` is elliptic uniformly degenerate.  At every boundary point
`-1` is the largest negative and `1` the smallest positive indicial root of `L`, and every `λ₀` in
`(-1, 1)` is an elliptic weight.  With an elliptic weight `λ₀` every weight in the interval around
it without indicial roots is elliptic, and `L : y^(λ₀ + 1/2) H¹₀ → y^(λ₀ - 1/2) L²` is Fredholm.
After a gauge transformation that is the identity at `y = 0`, which is not needed if `A` and `Φ` are
polyhomogeneous already, `A`, `Φ` and all solutions of `L ψ = 0` in `y^(λ₀ + 1/2) L²`, `λ₀` in
`(-1, 1)`, are polyhomogeneous at `y = 0`.  Along a link in the boundary whose components are
labelled by dominant cocharacters, at a solution asymptotic to the model solutions of the labels
`y · L` is elliptic in the iterated-edge calculus and, with `R` the distance to the link and
`s = y / R`, Fredholm `R^μ s^ν H¹_ie → R^{μ-1} s^{ν-1} L²` for all weights `(μ, ν)` in a nonempty
open set determined by the indicial roots: `ν - 1/2` lies between the neighbouring roots `-1` and
`1` at the boundary off the link, and `μ - 3/2` in one of the intervals between the roots at the
knots.  After a gauge transformation as before `A`, `Φ` and all solutions of `L ψ = 0` in
`R^μ s^ν L²`, `(μ, ν)` in this set, are polyhomogeneous at `y = 0` off the link.

Catalogue: qt-thm-w-ellipticity-of-the-nahm-pole-boundary-problem-fo
First proved or stated (we believe): Mazzeo–Witten (2013), The Nahm Pole Boundary Condition; with knots by Mazzeo–Witten (2017), The KW equations and the Nahm pole boundary condition with knots.
See more: mazzeo-witten-nahm-pole-boundary p.17
See more: mazzeo-witten-nahm-pole-boundary p.34
See more: mazzeo-witten-nahm-pole-boundary p.42
See more: mazzeo-witten-nahm-pole-boundary p.53
Convention: expansions hold in a suitable gauge, reached by a gauge transformation trivial at `y = 0`, not in every allowed gauge. With a link, `y = 0` is the boundary off it; at the link the claims are ellipticity and the Fredholm property. `λ` is `λ₀ + 1/2`; a label refers to the direction `d` of its knot. -/
theorem nahm_pole_elliptic {n : Type u} [Fintype n] [DecidableEq n]
    (G : Submonoid (Matrix n n ℂ)) (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (t : Fin 3 → Matrix n n ℂ) (ht : Gauge.IsPrincipalTriple G t) :
    (∀ {W : Type v} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
      [IsManifold (𝓡∂ 4) ∞ W] [CompactSpace W] [T2Space W]
      (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
        (fun x : W => TangentSpace (𝓡∂ 4) x))
      (o : Manifold.Orientation (𝓡∂ 4) W), IsProductNearBoundary g →
      ∀ (P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G) (F : Fields P),
      IsSolution g o F → IsNahmPole g o t F →
      IsEllipticUniformlyDegenerate P o (scaledLinearization g F) ∧
      (∀ x ∈ (𝓡∂ 4).boundary W,
        IsGreatest {r | r < 0 ∧ IsIndicialRoot P o (scaledLinearization g F) x r} (-1) ∧
          IsLeast {r | 0 < r ∧ IsIndicialRoot P o (scaledLinearization g F) x r} 1) ∧
      (∀ lam ∈ Set.Ioo (-1 : ℝ) 1, IsEllipticWeight P o (scaledLinearization g F) lam) ∧
      (∀ lam, IsEllipticWeight P o (scaledLinearization g F) lam →
        (∀ lam', (∀ x ∈ (𝓡∂ 4).boundary W, ∀ r ∈ Set.uIcc lam lam',
            ¬IsIndicialRoot P o (scaledLinearization g F) x r) →
          IsEllipticWeight P o (scaledLinearization g F) lam') ∧
        ∀ 𝒰 : Atlas P o, ∃ T : EdgeSobolev 𝒰 (lam + 1 / 2) →L[ℝ] EdgeLebesgue 𝒰 (lam + 1 / 2 - 1),
          IsLinearisationOn g F T ∧ T.IsFredholm) ∧
      ∃ F' : Fields P, IsGaugeEquivalent F F' ∧ IsNahmPole g o t F' ∧
        ((∀ (𝒰 : Atlas P o) (c : Fin 𝒰.size), F.IsPolyhomogeneousIn 𝒰 c) → F' = F) ∧
        ∀ (𝒰 : Atlas P o) (c : Fin 𝒰.size), F'.IsPolyhomogeneousIn 𝒰 c ∧
          ∀ lam ∈ Set.Ioo (-1 : ℝ) 1,
            ∀ ψ : Fin 𝒰.size → (Fin 4 → ℝ) → (Fin 4 → Matrix n n ℂ) × (Fin 4 → Matrix n n ℂ),
              IsKernelElement g F' 𝒰 (lam + 1 / 2) ψ → 𝒰.IsPolyhomogeneousIn c (ψ c)) ∧
    ∀ (k : ℕ) (H : Fin k → Matrix n n ℂ), (∀ j, IsKnotLabel G t (H j)) →
      ∃ U : Set (ℝ × ℝ), IsOpen U ∧ U.Nonempty ∧
        (∃ c, ∀ μ ν, (μ, ν) ∈ U ↔ ν - 1 / 2 ∈ Set.Ioo (-1) 1 ∧
          ∃ a b, c ∈ Set.Ioo a b ∧ μ - 3 / 2 ∈ Set.Ioo a b ∧
            ∀ (j : Fin k) (A Φ : (Fin 4 → ℝ) → Fin 4 → Matrix n n ℂ) (γ : ℂ),
              γ.re ∈ Set.Ioo a b → ¬IsKnotIndicialRoot G t (H j) A Φ γ) ∧
        ∀ {W : Type v} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
          [IsManifold (𝓡∂ 4) ∞ W] [CompactSpace W] [T2Space W]
          (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
            (fun x : W => TangentSpace (𝓡∂ 4) x))
          (o : Manifold.Orientation (𝓡∂ 4) W), IsProductNearBoundary g →
          ∀ (P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G) (F : Fields P) (K : Fin k → Set W)
          (d : Fin k → (x : W) → TangentSpace (𝓡∂ 4) x),
          IsBoundaryLink K → IsSolution g o F → IsKnotPole g o t K d H F →
          IsEllipticIteratedEdge P o (⋃ j, K j) (scaledLinearization g F) ∧
          (∀ x ∈ (𝓡∂ 4).boundary W, x ∉ ⋃ j, K j →
            IsGreatest {r | r < 0 ∧ IsIndicialRoot P o (scaledLinearization g F) x r} (-1) ∧
              IsLeast {r | 0 < r ∧ IsIndicialRoot P o (scaledLinearization g F) x r} 1) ∧
          (∀ (𝒰 : Atlas P o) (ρ : W → ℝ) (hρ : IsKnotDistance K ρ) (μ ν : ℝ),
            (μ, ν) ∈ U →
            ∃ T : IteratedEdgeSobolev 𝒰 hρ μ ν →L[ℝ] IteratedEdgeLebesgue 𝒰 hρ (μ - 1) (ν - 1),
              IsIteratedLinearisationOn g F T ∧ T.IsFredholm) ∧
          ∃ F' : Fields P, IsGaugeEquivalent F F' ∧
            ((∀ (𝒰 : Atlas P o) (c : Fin 𝒰.size), Disjoint (closure (𝒰.core c)) (⋃ j, K j) →
              F.IsPolyhomogeneousIn 𝒰 c) → F' = F) ∧
            ∀ (𝒰 : Atlas P o) (c : Fin 𝒰.size), Disjoint (closure (𝒰.core c)) (⋃ j, K j) →
              F'.IsPolyhomogeneousIn 𝒰 c ∧
                ∀ (ρ : W → ℝ) (hρ : IsKnotDistance K ρ) (μ ν : ℝ), (μ, ν) ∈ U →
                  ∀ ψ : Fin 𝒰.size → (Fin 4 → ℝ) →
                      (Fin 4 → Matrix n n ℂ) × (Fin 4 → Matrix n n ℂ),
                    IsKnotKernelElement g F' 𝒰 hρ μ ν ψ → 𝒰.IsPolyhomogeneousIn c (ψ c) :=
  sorry

end KapustinWitten
