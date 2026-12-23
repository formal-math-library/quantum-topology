import Canon.Geometry.Manifold.Transversality
import Canon.Geometry.Manifold.GenericMap.Singularity
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Geometry.Manifold.Instances.Real

open Set
open scoped Manifold ContDiff

noncomputable section

namespace LinearMap

variable (K V W : Type*) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The corank-`r` locus `L_r(V, W)`: linear maps `V → W` of rank `R - r`, where
`R = min(dim V, dim W)` is the maximal possible rank.
The scalars are any field `K`, generalising the source's real scalars, and both `V` and `W` are
assumed finite-dimensional, which excludes the case of exactly one infinite-dimensional space.
The rank condition is stated additively, `rank φ + r = R`, so no truncated subtraction occurs;
the source's version for vector bundles is not part of this declaration.
See more: Schommer-Pries, *The classification of two-dimensional extended topological field
theories* (thesis), §1.2.1, unnumbered (p. 11).
Catalogue: qt-def-corank-r-locus-of-linear-maps. -/
def corankLocus [FiniteDimensional K V] [FiniteDimensional K W] (r : ℕ) : Set (V →ₗ[K] W) :=
  {φ | Module.finrank K (range φ) + r = min (Module.finrank K V) (Module.finrank K W)}

end LinearMap

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- `x` is a regular point of `f : M → N`: `f` is differentiable at `x` and `df_x` is surjective
(for `dim M = dim N`, the corank-`0` stratum `S_0`: `f` is a local diffeomorphism near `x`).
See more: Schommer-Pries, *The classification of two-dimensional extended topological field
theories* (thesis), Table 1.2 (p. 27) and p. 32, prose.
Catalogue: qt-def-regular-point-of-a-smooth-map. -/
def IsRegularPoint (f : M → N) (x : M) : Prop :=
  MDifferentiableAt I I' f x ∧ Function.Surjective (mfderiv I I' f x)

/-- The Hessian of `f : M → ℝ` at `x`, the second derivative `T_x M → T_x M → ℝ` of `f` read in the
preferred chart at `x`; at a critical point it does not depend on the chart.
See more: Schommer-Pries, *The classification of two-dimensional extended topological field
theories* (thesis), §1.2.1, unnumbered (p. 11).
Catalogue: qt-con-hessian-of-a-function-at-a-critical-point. -/
def hessian (f : M → ℝ) (x : M) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderivWithin ℝ (fderivWithin ℝ (writtenInExtChartAt I 𝓘(ℝ) x f) (range I)) (range I)
    (extChartAt I x x)

namespace JetSpace

variable {I I'}

/-- The differential of a `k`-jet (`k ≥ 1`): `j^k f (x) ↦ df_x`, the identification of the fibre
`ₓJ^1(X, Y)_y` with `Hom(T_x X, T_y Y)`.
See more: Schommer-Pries, *The classification of two-dimensional extended topological field
theories* (thesis), §1.2.1, unnumbered (p. 11).
Catalogue: qt-con-hessian-of-a-function-at-a-critical-point. -/
def differential {k : ℕ} (hk : 1 ≤ k) : JetSpace I I' M N k → E →L[ℝ] E' :=
  Quotient.lift (fun p => (mfderiv I I' p.2 p.1 : E →L[ℝ] E')) <| by
    rintro ⟨x, f⟩ ⟨y, g⟩ ⟨rfl, -, h⟩
    have hs : extChartAt I x x ∈ range I :=
      extChartAt_target_subset_range x (mem_extChartAt_target x)
    have key : fderivWithin ℝ (writtenInExtChartAt I I' x f) (range I) (extChartAt I x x) =
        fderivWithin ℝ (writtenInExtChartAt I I' x g) (range I) (extChartAt I x x) := by
      refine ContinuousLinearMap.ext fun v => ?_
      have e1 : ∀ φ : E → E', iteratedFDerivWithin ℝ 1 φ (range I) (extChartAt I x x)
          (fun _ => v) = fderivWithin ℝ φ (range I) (extChartAt I x x) v :=
        fun φ => iteratedFDerivWithin_one_apply (I.uniqueDiffOn _ hs) _
      simpa only [e1] using congrArg (fun m => m fun _ => v) (h 1 hk)
    dsimp only
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.2 ENat.top_ne_zero
    rw [(f.contMDiff.mdifferentiableAt hn).mfderiv, (g.contMDiff.mdifferentiableAt hn).mfderiv, key]

variable (I M) in
/-- The corank stratum `S_r ⊆ J^k(X, ℝ)` (`k ≥ 1`): jets whose differential has rank `1 - r`;
`S_0` (`df ≠ 0`) and `S_1` (`df = 0`, the critical jets) cover, `S_r = ∅` for `r ≥ 2`. For
`k = 2`, `S_1` is the preliminary stratum `S_1^{(2)}`, the pullback of `S_1` along `J^2 → J^1`.
See more: Schommer-Pries, *The classification of two-dimensional extended topological field
theories* (thesis), §1.2.1, unnumbered (p. 10).
Catalogue: qt-con-corank-stratification-of-j-1-x-r. -/
def corankStratum {k : ℕ} (hk : 1 ≤ k) (r : ℕ) : Set (JetSpace I 𝓘(ℝ) M ℝ k) :=
  {σ | Module.finrank ℝ (LinearMap.range (differential hk σ : E →ₗ[ℝ] ℝ)) + r = 1}

/-- The Hessian `S_1^{(2)} → Hom(TX ⊙ TX, TR)` of a critical `2`-jet: the Hessian of any
representative `f` with `j^2 f (x) = σ`.
See more: Schommer-Pries, *The classification of two-dimensional extended topological field
theories* (thesis), §1.2.1, unnumbered (p. 11).
Catalogue: qt-con-hessian-of-a-function-at-a-critical-point. -/
def hessian (σ : corankStratum I M (k := 2) one_le_two 1) : E →L[ℝ] E →L[ℝ] ℝ :=
  Quotient.lift (fun p => Manifold.hessian I p.2 p.1) (by
    rintro ⟨x, f⟩ ⟨y, g⟩ ⟨rfl, -, h⟩
    have hs : extChartAt I x x ∈ range I :=
      extChartAt_target_subset_range x (mem_extChartAt_target x)
    have key : fderivWithin ℝ (fderivWithin ℝ (writtenInExtChartAt I 𝓘(ℝ) x f) (range I)) (range I)
        (extChartAt I x x) = fderivWithin ℝ (fderivWithin ℝ (writtenInExtChartAt I 𝓘(ℝ) x g)
          (range I)) (range I) (extChartAt I x x) := by
      refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
      have := congrArg (fun m => m ![v, w]) (h 2 le_rfl)
      simpa only [iteratedFDerivWithin_two_apply' _ I.uniqueDiffOn hs] using this
    simp only [Manifold.hessian, key]) σ.1

variable (I M) in
/-- The stratum `S_{1,r} ⊆ S_1^{(2)}` of critical `2`-jets whose Hessian has corank `r`, i.e. lies
in `L_r(T_x X, T_x^* X)`; `S_{1,0}` is the non-degenerate stratum, `S_{1,r}`, `r > 0`, degenerate.
See more: Schommer-Pries, *The classification of two-dimensional extended topological field
theories* (thesis), §1.2.1, unnumbered (p. 12).
Catalogue: qt-con-nondegenerate-critical-point. -/
def hessianStratum [FiniteDimensional ℝ E] (r : ℕ) : Set (JetSpace I 𝓘(ℝ) M ℝ 2) :=
  {σ | ∃ h : σ ∈ corankStratum I M one_le_two 1,
    (hessian ⟨σ, h⟩ : E →ₗ[ℝ] E →L[ℝ] ℝ) ∈ LinearMap.corankLocus ℝ E (E →L[ℝ] ℝ) r}

end JetSpace

/-- `x` is a nondegenerate critical point of a smooth `f : M → ℝ`: `df_x = 0` and the Hessian of
`f` at `x` is nondegenerate, i.e. `j^2 f (x) ∈ S_{1,0}`.
`IsManifold I ∞ M` is not assumed. The Hessian is read in the preferred chart at `x`, with
derivatives taken within `range I` at boundary points. When `M` is a smooth manifold, the form it
defines on `T_x M` (hence its rank) at a critical point does not depend on the chart; that is the
source's case, and it is not proved in this module. On a `0`-manifold every point
is a nondegenerate critical point (the Morse convention of the module header). Users (Morse
functions, genericity) carry `IsManifold I ∞ M`.
See more: Schommer-Pries, *The classification of two-dimensional extended topological field
theories* (thesis), §1.2.1, unnumbered (p. 12).
Catalogue: qt-con-nondegenerate-critical-point. -/
def IsNondegenerateCriticalPoint [FiniteDimensional ℝ E] (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (x : M) : Prop :=
  jet I 𝓘(ℝ) 2 f x ∈ JetSpace.hessianStratum I M 0

variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type*} [TopologicalSpace HP]
  (IP : ModelWithCorners ℝ EP HP)

/-- A stratification of a manifold `P`, such as a jet space `J^k(X, Y)`: a decomposition
`P = ⋃ S_i` of `P` into countably many pairwise disjoint strata `S_i`, each of them a
submanifold of `P`, that is, a manifold modelled on `ℝ^{d_i}` whose inclusion in `P` is a smooth
embedding. A stratum has one dimension `d_i` and no boundary. Countably many strata are what
Thom's transversality theorem takes: the partition of `ℝ` into its points is not a
stratification. Local finiteness and the frontier condition are not asked. A smooth map `X → Y`
is generic relative to a stratification of `J^k(X, Y)` when its jet prolongation is transverse
to every stratum: `Manifold.Stratification.IsGeneric`.
See more: Schommer-Pries, *Classification of 2D extended TQFTs* (thesis), §1.2, unnumbered (p. 10).
Catalogue: qt-def-generic-map-relative-to-a-stratification. -/
structure Stratification (P : Type*) [TopologicalSpace P] [ChartedSpace HP P] where
  /-- The index set of the strata. -/
  Index : Type
  /-- The stratum `S_i`. -/
  stratum : Index → Set P
  /-- The dimension `d_i` of `S_i`. -/
  dim : Index → ℕ
  /-- The manifold structure of `S_i`, with the subspace topology. -/
  [chartedSpace : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin (dim i))) (stratum i)]
  /-- Each inclusion `S_i → P` is a smooth embedding. -/
  isSmoothEmbedding : ∀ i, IsSmoothEmbedding (𝓡 (dim i)) IP ∞ (Subtype.val : stratum i → P)
  /-- Distinct strata are disjoint. -/
  pairwise_disjoint : Pairwise fun i j => Disjoint (stratum i) (stratum j)
  /-- The strata cover `P`. -/
  iUnion_eq_univ : ⋃ i, stratum i = univ
  /-- There are countably many strata. -/
  [countable : Countable Index]

attribute [instance] Stratification.chartedSpace

variable (M) in
/-- The locus `S = (S_1 × S_1) ∩ J^{(1,1)}(X, ℝ) ∩ π⁻¹(Δ_ℝ)` of pairs of critical `1`-jets at
distinct points with equal values (`π` records the two values).
See more: Schommer-Pries, *The classification of two-dimensional extended topological field
theories* (thesis), §1.2.1, unnumbered (p. 12).
Catalogue: qt-con-multijet-submanifold-detecting-equal-critical-values. -/
def MultijetSpace.equalCriticalValueLocus : Set (MultijetSpace I 𝓘(ℝ) M ℝ fun _ : Fin 2 => 1) :=
  {p | ∀ i, p.1 i ∈ JetSpace.corankStratum I M le_rfl 1} ∩
    MultijetSpace.coincidenceLocus I 𝓘(ℝ) M ℝ _

end Manifold
