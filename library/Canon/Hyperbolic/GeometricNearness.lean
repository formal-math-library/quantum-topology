/-
Geometric nearness of complete hyperbolic manifolds of finite volume, in every dimension.
-/
import Canon.Hyperbolic.ManifoldCompletion
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Geometric nearness of hyperbolic manifolds

For `ε > 0` a hyperbolic manifold splits into an `ε`-thin part, where a short loop is not
contractible, and an `ε`-thick part. Two complete hyperbolic manifolds of finite volume and of
the same dimension are `(ε, K)`-near when a diffeomorphism between open sets carries the one
`ε`-thick part onto the other and, at the points of the thick part, changes the hyperbolic length
of tangent vectors by a factor between `K⁻¹` and `K`. Nearness gives the sets `U(M; ε, K)` of
isometry classes and a topology on the set of the classes.

Dimensions are written `n + 1`, hyperbolic space being `Hyperbolic.HalfSpaceModel n`. Maps
between manifolds are read in the charts, as maps of `ℝⁿ⁺¹` near points of the upper half-space.

## Main definitions

* `Hyperbolic.ManifoldStructure.thickPart S ε`, `Hyperbolic.ManifoldStructure.thinPart S ε`:
  the thick and the thin part.
* `Hyperbolic.ManifoldStructure.IsNear ε K S T`: `(ε, K)`-nearness.
* `Hyperbolic.CompleteFiniteVolumeManifold n`: the complete hyperbolic manifolds of finite
  volume of dimension `n + 1`, and their classes up to isometry,
  `Hyperbolic.CompleteFiniteVolumeManifold.ClassUpToIsometry n`.
* `FiniteVolumeHyperbolicManifold.geometricNhd M ε₀ K`: the set `U(M; ε₀, K)`.
* `Hyperbolic.CompleteFiniteVolumeManifold.ClassUpToIsometry.geometricTopology n`: the topology
  given by these sets.
-/

open Set Topology MeasureTheory
open scoped ENNReal ContDiff

noncomputable section

namespace Hyperbolic

variable {n : ℕ}

/-- Hyperbolic space of dimension `n + 1` is the upper half-space. -/
def Space.toHalfSpaceModel (p : Space (n + 1)) : HalfSpaceModel n :=
  p

/-- The coordinates in `ℝⁿ⁺¹` of a point of hyperbolic space of dimension `n + 1`. -/
def Space.coord (p : Space (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (Space.toHalfSpaceModel p).1

/-- The length of the tangent vector `v` at the point `p` of hyperbolic space, in the metric
`(dx₀² + ⋯ + dxₙ²) / xₙ²`. -/
def Space.tangentNorm (p : Space (n + 1)) (v : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  √(HalfSpaceModel.metric (Space.toHalfSpaceModel p) v v)

namespace ManifoldStructure

variable {d : ℕ} {M : Type*} [TopologicalSpace M] {N : Type*} [TopologicalSpace N]

/-- The length of a path of a hyperbolic manifold: its total variation for the distance of the
manifold. -/
def pathLength (S : ManifoldStructure d M) {x y : M} (γ : Path x y) : ℝ≥0∞ :=
  eVariationOn (fun t => show S.Metrized from γ t) univ

/-- The `ε`-thick part of a hyperbolic manifold: the points `x` such that every loop at `x`
that is not homotopic to the constant loop has length at least `ε`. -/
def thickPart (S : ManifoldStructure d M) (ε : ℝ) : Set M :=
  {x | ∀ γ : Path x x, ¬ γ.Homotopic (Path.refl x) → ENNReal.ofReal ε ≤ S.pathLength γ}

/-- The `ε`-thin part of a hyperbolic manifold: the points `x` with a loop at `x` that is not
homotopic to the constant loop and has length at most `ε`. -/
def thinPart (S : ManifoldStructure d M) (ε : ℝ) : Set M :=
  {x | ∃ γ : Path x x, ¬ γ.Homotopic (Path.refl x) ∧ S.pathLength γ ≤ ENNReal.ofReal ε}

/-- The map `f` read in the chart `φ` at the source and the chart `ψ` at the target, as a map of
`ℝⁿ⁺¹`; it is `0` outside the upper half-space, which is open. -/
def readIn (φ : OpenPartialHomeomorph M (Space (n + 1)))
    (ψ : OpenPartialHomeomorph N (Space (n + 1))) (f : M → N) :
    EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
  Function.extend Space.coord (fun p => Space.coord (ψ (f (φ.symm p)))) 0

/-- The map `f` between hyperbolic manifolds is smooth at the point `x`: read in a chart at `x`
and a chart at `f x` it is infinitely differentiable at the coordinates of `x`. -/
def IsSmoothAt (S : ManifoldStructure (n + 1) M) (T : ManifoldStructure (n + 1) N) (f : M → N)
    (x : M) : Prop :=
  ∃ φ ∈ S.atlas, ∃ ψ ∈ T.atlas, x ∈ φ.source ∧ f x ∈ ψ.source ∧
    ContDiffAt ℝ ∞ (readIn φ ψ f) (Space.coord (φ x))

/-- The differential of `f` at `x` changes the hyperbolic length of every tangent vector `v` by
a factor between `K⁻¹` and `K`: `K⁻¹ |v| ≤ |df v| ≤ K |v|`, computed in a chart at `x` and a
chart at `f x` in which `f` is smooth at `x`. -/
def IsBilipschitzAt (S : ManifoldStructure (n + 1) M) (T : ManifoldStructure (n + 1) N) (K : ℝ)
    (f : M → N) (x : M) : Prop :=
  ∃ φ ∈ S.atlas, ∃ ψ ∈ T.atlas, x ∈ φ.source ∧ f x ∈ ψ.source ∧
    ContDiffAt ℝ ∞ (readIn φ ψ f) (Space.coord (φ x)) ∧
    ∀ v, K⁻¹ * Space.tangentNorm (φ x) v ≤
        Space.tangentNorm (ψ (f x)) (fderiv ℝ (readIn φ ψ f) (Space.coord (φ x)) v) ∧
      Space.tangentNorm (ψ (f x)) (fderiv ℝ (readIn φ ψ f) (Space.coord (φ x)) v) ≤
        K * Space.tangentNorm (φ x) v

/-- The manifold `M` with structure `S` is `(ε, K)`-near the manifold `N` with structure `T`: a
diffeomorphism `e` between an open set containing the `ε`-thick part of `M` and an open subset of
`N` carries the thick part onto the `ε`-thick part of `N`, and at every point of the thick part of
`M` its differential satisfies `K⁻¹ |v| ≤ |de v| ≤ K |v|`. -/
def IsNear (ε K : ℝ) (S : ManifoldStructure (n + 1) M) (T : ManifoldStructure (n + 1) N) :
    Prop :=
  ∃ e : OpenPartialHomeomorph M N, S.thickPart ε ⊆ e.source ∧
    e '' S.thickPart ε = T.thickPart ε ∧
    (∀ x ∈ e.source, IsSmoothAt S T e x) ∧ (∀ y ∈ e.target, IsSmoothAt T S e.symm y) ∧
    ∀ x ∈ S.thickPart ε, IsBilipschitzAt S T K e x

/-- A hyperbolic manifold has finite volume: it is covered by countably many subsets of domains
of charts whose images in hyperbolic space have volumes with a finite sum, the volume being
that of the form `dx₀ ⋯ dxₙ / xₙⁿ⁺¹`. Changes of charts preserve this volume, so such a sum
bounds the volume of the manifold from above, and disjoint pieces give the volume itself.

See more: purcell-hyperbolic-knot-theory p.106
Convention: the volume is that of the density `1 / xₙⁿ⁺¹` against Lebesgue measure in the upper half-space, read in charts; that it is finite is said through countably many pieces that may overlap and need not be measurable, the measure being the outer one. -/
def HasFiniteVolume (S : ManifoldStructure (n + 1) M) : Prop :=
  ∃ c : Set (OpenPartialHomeomorph M (Space (n + 1)) × Set M), c.Countable ∧
    (∀ p ∈ c, p.1 ∈ S.atlas ∧ p.2 ⊆ p.1.source) ∧ ⋃ p ∈ c, p.2 = univ ∧
      ∑' p : c, (volume.withDensity fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
        ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹) (Space.coord '' (p.1.1 '' p.1.2)) < ⊤

/-- A hyperbolic manifold is complete of finite volume: it is a complete space for the distance
given by the lengths of its paths, and its volume is finite.

See more: thurston-gt3m-notes p.128 ; purcell-hyperbolic-knot-theory p.106
Convention: complete means that Cauchy sequences for the infimum of the lengths of paths converge; connectedness and orientability are not asked. -/
def IsCompleteOfFiniteVolume (S : ManifoldStructure (n + 1) M) : Prop :=
  CompleteSpace S.Metrized ∧ S.HasFiniteVolume

end ManifoldStructure

/-- The complete hyperbolic manifolds of finite volume and of dimension `n + 1`: connected spaces
with a hyperbolic structure that is complete of finite volume. -/
def CompleteFiniteVolumeManifold (n : ℕ) : Type 1 :=
  {X : Σ (M : Type) (t : TopologicalSpace M), @ManifoldStructure (n + 1) M t //
    @ConnectedSpace X.1 X.2.1 ∧ @ManifoldStructure.IsCompleteOfFiniteVolume n X.1 X.2.1 X.2.2}

namespace CompleteFiniteVolumeManifold

variable {n : ℕ}

/-- The space of a finite-volume hyperbolic manifold. -/
def Carrier (M : CompleteFiniteVolumeManifold n) : Type :=
  M.1.1

/-- The topology of a finite-volume hyperbolic manifold. -/
instance instTopologicalSpaceCarrier (M : CompleteFiniteVolumeManifold n) :
    TopologicalSpace M.Carrier :=
  M.1.2.1

/-- The hyperbolic structure of a finite-volume hyperbolic manifold. -/
def hyperbolicStructure (M : CompleteFiniteVolumeManifold n) :
    ManifoldStructure (n + 1) M.Carrier :=
  M.1.2.2

/-- Two hyperbolic manifolds are isometric: a homeomorphism pulls every chart of the second back
to a chart of the first. -/
def Isometric (M N : CompleteFiniteVolumeManifold n) : Prop :=
  ∃ h : M.Carrier ≃ₜ N.Carrier, ∀ ψ ∈ N.hyperbolicStructure.atlas,
    h.transOpenPartialHomeomorph ψ ∈ M.hyperbolicStructure.atlas

/-- The set `H` of the classes up to isometry of the complete hyperbolic manifolds of finite
volume and of dimension `n + 1`. -/
def ClassUpToIsometry (n : ℕ) : Type 1 :=
  Quot (Isometric (n := n))

/-- The isometry class of a manifold. -/
def ClassUpToIsometry.mk (M : CompleteFiniteVolumeManifold n) : ClassUpToIsometry n :=
  Quot.mk _ M

end CompleteFiniteVolumeManifold

end Hyperbolic

open Hyperbolic Hyperbolic.CompleteFiniteVolumeManifold

namespace FiniteVolumeHyperbolicManifold

variable {n : ℕ}

/-- The set `U(M; ε₀, K)` of geometric nearness: the classes up to isometry of the complete
hyperbolic manifolds of finite volume `N`, of the dimension of `M`, that are `(ε, K)`-near `M`
for some `ε` with `0 < ε ≤ ε₀` for which the `ε`-thick part of `M` is not empty. For `ε` below the
Margulis constant it never is empty in dimension at least 2, and for `ε₀ ≤ 0` there is no such
`ε`, so that the set is empty; without this clause two manifolds that are thin everywhere would
be near each other with nothing to compare.

* The `ε`-thick part is the set of the points at which every loop that is not contractible has
  length at least `ε` (`Hyperbolic.ManifoldStructure.thickPart`).
* `N` is `(ε, K)`-near `M` when a diffeomorphism between open sets carries the `ε`-thick part of
  `N` onto that of `M` and satisfies `K⁻¹ |v| ≤ |df v| ≤ K |v|` for the tangent vectors `v` at
  the points of the thick part of `N` (`Hyperbolic.ManifoldStructure.IsNear`).
* No marking and no condition on the homotopy class of the diffeomorphism enters.

See more: thurston-gt3m-notes p.130; thurston-gt3m-notes p.130
Convention: ε₀, K any reals (source: 0 < ε₀ < μₙ, the Margulis constant, and K > 1); a non-empty ε-thick part is asked; dimensions n + 1 ≥ 1; manifold: hyperbolic structure on a connected space, path-distance complete, finite volume over countably many chart pieces; isometry: chart-preserving homeomorphism. -/
def geometricNhd (M : CompleteFiniteVolumeManifold n) (ε₀ K : ℝ) : Set (ClassUpToIsometry n) :=
  {x | ∃ N : CompleteFiniteVolumeManifold n, ClassUpToIsometry.mk N = x ∧
    ∃ ε, 0 < ε ∧ ε ≤ ε₀ ∧ (M.hyperbolicStructure.thickPart ε).Nonempty ∧
      ManifoldStructure.IsNear ε K N.hyperbolicStructure M.hyperbolicStructure}

/-- The sets `U(M; ε₀, K)` grow with `ε₀`. -/
theorem geometricNhd_mono_left (M : CompleteFiniteVolumeManifold n) {ε₀ ε₁ : ℝ}
    (h : ε₀ ≤ ε₁) (K : ℝ) : geometricNhd M ε₀ K ⊆ geometricNhd M ε₁ K :=
  fun _ ⟨N, hN, ε, hε, hle, hne, hnear⟩ => ⟨N, hN, ε, hε, hle.trans h, hne, hnear⟩

/-- The sets `U(M; ε₀, K)` grow with `K ≥ 0`. -/
theorem geometricNhd_mono_right (M : CompleteFiniteVolumeManifold n) (ε₀ : ℝ) {K K' : ℝ}
    (hK : 0 < K) (h : K ≤ K') : geometricNhd M ε₀ K ⊆ geometricNhd M ε₀ K' := by
  rintro x ⟨N, hN, ε, hε, hle, hne, e, h1, h2, h3, h4, h5⟩
  refine ⟨N, hN, ε, hε, hle, hne, e, h1, h2, h3, h4, fun y hy => ?_⟩
  obtain ⟨φ, hφ, ψ, hψ, hyφ, hyψ, hd, hv⟩ := h5 y hy
  exact ⟨φ, hφ, ψ, hψ, hyφ, hyψ, hd, fun v =>
    ⟨le_trans (mul_le_mul_of_nonneg_right (inv_anti₀ hK h) (Real.sqrt_nonneg _)) (hv v).1,
      (hv v).2.trans (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _))⟩⟩

end FiniteVolumeHyperbolicManifold

namespace Hyperbolic.CompleteFiniteVolumeManifold

open FiniteVolumeHyperbolicManifold

/-- The topology of the set `H` given by geometric nearness: a set `O` of classes is open exactly
when for every manifold `M` whose class is in `O` there are `ε₀ > 0` and `K > 1` with
`U(M; ε₀, K) ⊆ O`.

See more: thurston-gt3m-notes p.130; thurston-gt3m-notes p.130
Convention: ε₀ is not bounded by the Margulis constant μₙ: as the sets grow with ε₀ and μₙ is positive, a bound gives the same open sets; the sets U(M; ε₀, K) are not claimed to be open. -/
instance ClassUpToIsometry.geometricTopology (n : ℕ) : TopologicalSpace (ClassUpToIsometry n) where
  IsOpen O := ∀ M, ClassUpToIsometry.mk M ∈ O → ∃ ε₀ K : ℝ, 0 < ε₀ ∧ 1 < K ∧ geometricNhd M ε₀ K ⊆ O
  isOpen_univ := fun _ _ => ⟨1, 2, one_pos, one_lt_two, subset_univ _⟩
  isOpen_inter := fun O₁ O₂ h₁ h₂ M hM => by
    obtain ⟨ε₁, K₁, hε₁, hK₁, hO₁⟩ := h₁ M hM.1
    obtain ⟨ε₂, K₂, hε₂, hK₂, hO₂⟩ := h₂ M hM.2
    have hK : 0 < min K₁ K₂ := lt_min (by linarith) (by linarith)
    refine ⟨min ε₁ ε₂, min K₁ K₂, lt_min hε₁ hε₂, lt_min hK₁ hK₂, subset_inter ?_ ?_⟩
    · exact ((geometricNhd_mono_left M (min_le_left _ _) _).trans
        (geometricNhd_mono_right M _ hK (min_le_left _ _))).trans hO₁
    · exact ((geometricNhd_mono_left M (min_le_right _ _) _).trans
        (geometricNhd_mono_right M _ hK (min_le_right _ _))).trans hO₂
  isOpen_sUnion := fun 𝒪 h M hM => by
    obtain ⟨O, hO, hMO⟩ := hM
    obtain ⟨ε₀, K, hε₀, hK, hsub⟩ := h O hO M hMO
    exact ⟨ε₀, K, hε₀, hK, hsub.trans (subset_sUnion_of_mem hO)⟩

end Hyperbolic.CompleteFiniteVolumeManifold

end
