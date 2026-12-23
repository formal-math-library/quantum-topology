/-
The geometric topology on the set of the complete hyperbolic 3-manifolds of finite volume up to
isometry.
-/
import Canon.Hyperbolic.ManifoldSpace
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# The geometric topology on the set of finite-volume hyperbolic 3-manifolds

Two complete hyperbolic 3-manifolds are geometrically near when, for a small `ε`, the parts of
them where the injectivity radius is at least `ε` correspond by a diffeomorphism that nearly
preserves distances. This notion of nearness gives a topology to the set `H` of the classes up to
isometry of the complete hyperbolic 3-manifolds of finite volume.

## Main definitions

* `Hyperbolic.ManifoldSpace.geometricTopology`: the geometric topology on `H`.
* `Hyperbolic.ManifoldSpace.geometricTopology.SmoothAt`: a map of hyperbolic 3-space to itself is
  smooth at a point.
* `Hyperbolic.ManifoldSpace.geometricTopology.injectivityRadius`: the injectivity radius of a
  manifold at a point.
* `Hyperbolic.ManifoldSpace.geometricTopology.IsBilipschitzOn`: a map between two manifolds is
  `K`-bilipschitz on a subset.
* `Hyperbolic.ManifoldSpace.geometricTopology.thickPart`: the `ε`-thick part `M[ε,∞)`.
* `Hyperbolic.ManifoldSpace.geometricTopology.SmoothOn`: a map between two manifolds is smooth
  on a subset.
* `Hyperbolic.ManifoldSpace.geometricTopology.IsDiffeomorphOn`: a map restricts to a
  diffeomorphism of subsets.
* `Hyperbolic.ManifoldSpace.geometricTopology.IsNear`, `Hyperbolic.FiniteVolumeManifold.IsNear`:
  a manifold is `δ`-near another.
* `Hyperbolic.ManifoldSpace.nearSet`: the set `U(N, δ)` of the classes of the manifolds `δ`-near
  `N`.
-/

open scoped ENNReal ContDiff Topology

namespace Hyperbolic

namespace ManifoldSpace.geometricTopology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The map `F` of hyperbolic 3-space to itself is smooth at the point `p`: near `p` it agrees,
in the coordinates `(z, t)` of the upper half-space, with a map of `ℂ × ℝ` to itself that is
infinitely differentiable at the coordinates of `p`. -/
def SmoothAt (F : UpperHalfSpace → UpperHalfSpace) (p : UpperHalfSpace) : Prop :=
  ∃ G : ℂ × ℝ → ℂ × ℝ, ContDiffAt ℝ ∞ G (p.z, p.t) ∧
    ∀ᶠ q in 𝓝 p, ((F q).z, (F q).t) = G (q.z, q.t)

/-- The injectivity radius of the complete hyperbolic manifold with structure `S` at the point
`x`: half the infimum of the distances between two distinct points of hyperbolic 3-space that
lie over `x`. It is infinite when a single point lies over `x`. -/
noncomputable def injectivityRadius (S : CompleteStructure X) (x : X) : ℝ≥0∞ :=
  ⨅ p : {p : UpperHalfSpace × UpperHalfSpace // S.proj p.1 = x ∧ S.proj p.2 = x ∧ p.1 ≠ p.2},
    ENNReal.ofReal (dist p.1.1 p.1.2 / 2)

/-- The map `f` from the manifold with structure `S` to the manifold with structure `T` is
`K`-bilipschitz on the set `A`: for all points `x` and `y` of `A` the distance of `f x` and `f y`
is at most `K` times the distance of `x` and `y`, and the distance of `x` and `y` is at most `K`
times the distance of `f x` and `f y`, each manifold with the distance function of its
structure. -/
def IsBilipschitzOn (S : CompleteStructure X) (T : CompleteStructure Y) (K : ℝ) (f : X → Y)
    (A : Set X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, T.manifoldDist (f x) (f y) ≤ K * S.manifoldDist x y ∧
    S.manifoldDist x y ≤ K * T.manifoldDist (f x) (f y)

/-- The `ε`-thick part `M[ε,∞)` of the complete hyperbolic manifold `M` with structure `S`: the
set of the points of `M` at which the injectivity radius is at least `ε`. -/
def thickPart (S : CompleteStructure X) (ε : ℝ) : Set X :=
  {x | ENNReal.ofReal ε ≤ injectivityRadius S x}

/-- The map `f` from the manifold with structure `S` to the manifold with structure `T` is smooth
on the set `A`: around each point `p` of hyperbolic 3-space over a point of `A` there is a map
`F` of hyperbolic 3-space to itself, smooth at all points near `p`, that covers `f` at the points
near `p` that lie over `A`. When `A` is open this says that `f` is smooth at the points of `A`;
in general it says that near each point of `A` the map `f` agrees on `A` with a smooth map of a
neighbourhood of the point. -/
def SmoothOn (S : CompleteStructure X) (T : CompleteStructure Y) (f : X → Y) (A : Set X) : Prop :=
  ∀ p : UpperHalfSpace, S.proj p ∈ A → ∃ F : UpperHalfSpace → UpperHalfSpace,
    (∀ᶠ q in 𝓝 p, SmoothAt F q) ∧
      ∀ᶠ q in 𝓝 p, S.proj q ∈ A → T.proj (F q) = f (S.proj q)

/-- The map `f` restricts to a diffeomorphism from the subset `A` of the manifold with structure
`S` onto the subset `B` of the manifold with structure `T`: it maps `A` bijectively onto `B`, it
is smooth on `A`, and its inverse is smooth on `B`. -/
def IsDiffeomorphOn (S : CompleteStructure X) (T : CompleteStructure Y) (f : X → Y) (A : Set X)
    (B : Set Y) : Prop :=
  Set.BijOn f A B ∧ SmoothOn S T f A ∧ ∃ g : Y → X, Set.LeftInvOn g f A ∧ SmoothOn T S g B

/-- The complete hyperbolic manifold `M` with structure `S` is `δ`-near the complete hyperbolic
manifold `N` with structure `T`: for some `ε` with `0 < ε ≤ δ` there is a diffeomorphism from the
`ε`-thick part of `M` onto the `ε`-thick part of `N` that is `(1 + δ)`-bilipschitz. -/
def IsNear (S : CompleteStructure X) (T : CompleteStructure Y) (δ : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ ∃ f : X → Y,
    IsDiffeomorphOn S T f (thickPart S ε) (thickPart T ε) ∧
      IsBilipschitzOn S T (1 + δ) f (thickPart S ε)

/-- A manifold that is `δ`-near another is `δ'`-near it for every `δ' ≥ δ`. -/
theorem IsNear.mono {S : CompleteStructure X} {T : CompleteStructure Y} {δ δ' : ℝ}
    (h : IsNear S T δ) (hδ : δ ≤ δ') : IsNear S T δ' := by
  obtain ⟨ε, hε, hεδ, f, hf, hK⟩ := h
  refine ⟨ε, hε, hεδ.trans hδ, f, hf, fun x hx y hy => ?_⟩
  obtain ⟨h1, h2⟩ := hK x hx y hy
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right (by linarith) (S.manifoldDist_nonneg x y)),
    h2.trans (mul_le_mul_of_nonneg_right (by linarith) (T.manifoldDist_nonneg _ _))⟩

end ManifoldSpace.geometricTopology

/-- The complete hyperbolic 3-manifold `M` of finite volume is `δ`-near the complete hyperbolic
3-manifold `N` of finite volume, in the sense of Jørgensen's geometric nearness: for some `ε`
with `0 < ε ≤ δ` there is a diffeomorphism from the `ε`-thick part of `M` onto the `ε`-thick part
of `N` that is `(1 + δ)`-bilipschitz. -/
def FiniteVolumeManifold.IsNear (M N : FiniteVolumeManifold) (δ : ℝ) : Prop :=
  ManifoldSpace.geometricTopology.IsNear M.hyperbolicStructure N.hyperbolicStructure δ

namespace ManifoldSpace

/-- The set `U(N, δ)` of the classes in `H` of the manifolds that are `δ`-near the manifold
`N`. -/
def nearSet (N : FiniteVolumeManifold) (δ : ℝ) : Set ManifoldSpace :=
  {x | ∃ M : FiniteVolumeManifold, mk M = x ∧ M.IsNear N δ}

/-- The sets `U(N, δ)` grow with `δ`. -/
theorem nearSet_mono (N : FiniteVolumeManifold) {δ δ' : ℝ} (hδ : δ ≤ δ') :
    nearSet N δ ⊆ nearSet N δ' := by
  rintro x ⟨M, rfl, hM⟩
  exact ⟨M, rfl, geometricTopology.IsNear.mono hM hδ⟩

/-- The geometric topology on the set `H` of the classes up to isometry of the complete
hyperbolic 3-manifolds of finite volume, the topology that comes from Jørgensen's geometric
nearness. A manifold `M` is `δ`-near a manifold `N` when for some `ε` with `0 < ε ≤ δ` there is a
diffeomorphism from the thick part `M[ε,∞)` onto the thick part `N[ε,∞)` that is
`(1 + δ)`-bilipschitz, the thick part being the set of the points where the injectivity radius is
at least `ε`; the set `U(N, δ)` consists of the classes of the manifolds that are `δ`-near `N`; a
subset `W` of `H` is open when for every manifold `N` whose class is in `W` there is `δ > 0` with
`U(N, δ) ⊆ W`.

See more: thurston-gt3m-notes p.130; thurston-gt3m-notes p.130
Convention: dimension three, as in the chapter of the source, with the manifolds given as orbit spaces of hyperbolic 3-space; the injectivity radius at a point is half the least distance between two points of hyperbolic 3-space over it, so that the loops at a point of the ε-thick part which are not contractible have length at least 2ε; a diffeomorphism between the thick parts is a bijection that is smooth with a smooth inverse, a map on a subset being smooth when near each point of the subset it agrees there with a smooth map of a neighbourhood; bilipschitz refers to the distance functions of the two manifolds at the points of the thick parts; nearness is stated for every real δ and does not hold when δ ≤ 0. -/
instance geometricTopology : TopologicalSpace ManifoldSpace where
  IsOpen W := ∀ N : FiniteVolumeManifold, mk N ∈ W → ∃ δ : ℝ, 0 < δ ∧ nearSet N δ ⊆ W
  isOpen_univ := fun _ _ => ⟨1, one_pos, Set.subset_univ _⟩
  isOpen_inter := fun W₁ W₂ h₁ h₂ N hN => by
    obtain ⟨δ₁, hδ₁, hW₁⟩ := h₁ N hN.1
    obtain ⟨δ₂, hδ₂, hW₂⟩ := h₂ N hN.2
    exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂,
      Set.subset_inter ((nearSet_mono N (min_le_left _ _)).trans hW₁)
        ((nearSet_mono N (min_le_right _ _)).trans hW₂)⟩
  isOpen_sUnion := fun 𝒲 h𝒲 N hN => by
    obtain ⟨W, hW, hNW⟩ := hN
    obtain ⟨δ, hδ, hWδ⟩ := h𝒲 W hW N hNW
    exact ⟨δ, hδ, hWδ.trans (Set.subset_sUnion_of_mem hW)⟩

end ManifoldSpace

end Hyperbolic
