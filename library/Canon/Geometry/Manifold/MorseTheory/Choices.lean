/-
Levels, boundary conditions and coefficients of Morse complexes of pairs of submanifolds.
-/
import Canon.Geometry.Manifold.Analytic.DefiningFunction
import Canon.Geometry.Manifold.Analytic.GeometricCategory
import Canon.Topology.Stratified.Whitney
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The choices in a Morse complex of two submanifolds

Nadler and Zaslow attach to two submanifolds of a manifold `X`, each with its defining functions, a
Morse complex that calculates the morphisms between their standard sheaves. It depends on levels of
the defining functions, on a Riemannian metric and on perturbations, and its coefficients are local
systems of orientations. This file states the conditions on these choices.

## Main definitions

* `ComplementaryLemmas.IsConormalOfStratification`: a subset of `T*X` is the conical set of a Whitney
  stratification compatible with a given subset of `X`;
* `ComplementaryLemmas.AreSmallLevels`: two levels of two functions are small for such a conical set;
* `ComplementaryLemmas.HasDirectedGradient`: a gradient points inward along one part of a boundary and
  outward along the other;
* `ComplementaryLemmas.IsRelativeOrientation`: the signs of the local system of orientations of the fibres
  of a tube around a submanifold.
-/

universe u

open Set Manifold
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- A manifold without boundary as a space modelled on `E`: its charts followed by `I`, which is
then a homeomorphism of `H` with `E`. -/
abbrev boundarylessCharts [I.Boundaryless] : ChartedSpace E M where
  atlas := (fun e => e.transHomeomorph I.toHomeomorph) '' atlas H M
  chartAt x := (chartAt H x).transHomeomorph I.toHomeomorph
  mem_chart_source := mem_chart_source H
  chart_mem_atlas x := mem_image_of_mem _ (chart_mem_atlas H x)

variable {M}

/-- The levels `η` of `m` and `κ` of `n` are *small* for a conical set `Λ ⊆ T*M`: the pair `(η, κ)`
lies in a fringed set of pairs `(r, s)` such that `r` is not a `Λ`-critical value of `m`, `s` is not
one of `n`, and `(r, s)` is not one of `m × n : M → ℝ²`. The last condition says that at a point
where `m = r` and `n = s` no combination `a dm + b dn` with `(a, b) ≠ 0` lies in `Λ`. -/
def AreSmallLevels (Λ : Set (CotangentBundle I M)) (m n : M → ℝ) (η κ : ℝ) : Prop :=
  ∃ R : Set (Fin 2 → ℝ), IsFringedSet 1 R ∧ ![η, κ] ∈ R ∧ ∀ r ∈ R,
    IsStratifiedRegularValue I Λ m (r 0) ∧ IsStratifiedRegularValue I Λ n (r 1) ∧
    ∀ x, m x = r 0 → n x = r 1 → ∀ a b : ℝ,
      IsStratifiedCriticalPoint I Λ (fun y => a * m y + b * n y) x → a = 0 ∧ b = 0

variable [IsManifold I 1 M]

/-- The gradient of `f` for the metric `g` points inward along `{h₀ = 0}` and outward along
`{h₁ = 0}`, the two parts of the boundary of the corner `{h₀ ≥ 0, h₁ ≥ 0}`. These are the boundary
conditions of a directed pair, without its other conditions. -/
def HasDirectedGradient (h₀ h₁ f : M → ℝ)
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E fun x : M => TangentSpace I x) : Prop :=
  ∃ v : (x : M) → TangentSpace I x, (∀ x w, g.inner x (v x) w = mfderiv I 𝓘(ℝ, ℝ) f x w) ∧
    (∀ x, 0 ≤ h₁ x → h₀ x = 0 → mfderiv I 𝓘(ℝ, ℝ) h₀ x (v x) ∈ Ioi (0 : ℝ)) ∧
    ∀ x, 0 ≤ h₀ x → h₁ x = 0 → mfderiv I 𝓘(ℝ, ℝ) h₁ x (v x) ∈ Iio (0 : ℝ)

/-- On the subset `V` of a tube `T` around the submanifold `Y`, covered by the sets `O i`, the `±1`
local system `ω_{T/Y}` of orientations of the fibres of the tube has the signs `s i j`.

The tube has a retraction `π` onto `T ∩ Y`. An orientation of the fibre through `x` is one of the
normal space `T_yX / T_yY` at `y = π x`. Over each `O i` it is given by a basis of this space,
represented by vectors `e i x` of `T_yX` that depend continuously on `x`, and `s i j x` is the sign
of the determinant that expresses `e i x` in terms of `e j x`. -/
def IsRelativeOrientation (Y T V : Set M) {ι : Type*} (O : ι → Set M) (s : ι → ι → M → ℝ) : Prop :=
  ∃ (π : M → M) (c : ℕ) (e : ι → M → Fin c → E),
    (ContinuousOn π T ∧ MapsTo π T (T ∩ Y) ∧ EqOn π id (T ∩ Y)) ∧
    (∀ i k, ContinuousOn (fun x => (⟨π x, e i x k⟩ : TangentBundle I M)) (V ∩ O i)) ∧
    (∀ i, ∀ x ∈ V ∩ O i, LinearIndependent ℝ (e i x) ∧
      IsCompl (Submodule.span ℝ (range (e i x))) (Submodule.span ℝ (chartTangentCone I Y (π x)))) ∧
    ∀ i j, ∀ x ∈ V ∩ O i ∩ O j, ∃ A : Matrix (Fin c) (Fin c) ℝ, s i j x = SignType.sign A.det ∧
      ∀ k, e i x k - ∑ l, A k l • e j x l ∈ Submodule.span ℝ (chartTangentCone I Y (π x))

end Model

/-- `Λ` is the conical set `Λ_S ⊆ T*M` of a Whitney stratification `S` of `M` that is compatible
with `A ⊆ M`: the strata are `C¹` submanifolds that belong to the set system, `A` is a union of
strata, and `Λ_S` is the union of the conormal spaces of the strata. -/
def IsConormalOfStratification (S : AnalyticManifoldSetSystem.{u}) {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type u}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless] {M : Type u}
    [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ω M] (A : Set M)
    (Λ : Set (CotangentBundle I M)) : Prop :=
  letI := boundarylessCharts I M
  ∃ (ι : Type u) (W : CpWhitneyStratification ℝ E 1 M ι), (∀ α, W.strat ⁻¹' {α} ∈ S I M) ∧
    (∃ T, A = W.strat ⁻¹' T) ∧ Λ = conicalLagrangian I fun α => W.strat ⁻¹' {α}

end ComplementaryLemmas
