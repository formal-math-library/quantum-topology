import Canon.Geometry.Manifold.Corners
import Canon.Geometry.Manifold.Bordism.TwoBordism
import Canon.Geometry.Manifold.Jet.Transversality
import Mathlib.Geometry.Manifold.Diffeomorph

open Set
open scoped Manifold ContDiff

noncomputable section

universe u

local notation "𝓠" m:max => modelWithCornersEuclideanQuadrant m

namespace CornerAtlas

variable {X : Type*} [TopologicalSpace X] {m : ℕ}

/-- Two corner atlases `A`, `B` of `X` are *equivalent* if their union is again a smooth atlas
with corners, i.e. every chart of `A` is compatible (both transition maps smooth) with every
chart of `B`. Compatibility is the extension form: each transition map extends to a map that is
`C^∞` on an open subset of `ℝ^m` (`EuclideanQuadrant.SmoothOnSubset`).
Lauda–Pfeiffer instead ask the transition maps to be restrictions to `ℝ^m_+` of
diffeomorphisms between open subsets of `ℝ^m`; that the diffeomorphism form implies this one is
`OpenPartialHomeomorph.cornerCompatible_of_exists_diffeo`, and the two forms agree
(`cornerCompatible_iff_exists_diffeo`).
Freed–Teleman (A.3) model charts on coordinates ≤ 0; ours is the reflection x ↦ −x, to
[0,∞)^m. They print no equivalence of atlases. Schommer-Pries print the extension form and a
maximal atlas, not a class.
See more: Lauda–Pfeiffer, Open-closed strings, §3.1.1, unnumbered.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.1, unnumbered, eq. (A.3).
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis), §3.1.1,
unnumbered.
Catalogue: qt-def-manifold-with-corners. -/
def IsEquivalent (A B : CornerAtlas X m) : Prop :=
  ∀ φ ∈ A.charts, ∀ ψ ∈ B.charts, φ.CornerCompatible ψ

/-- `f : X → Y` is *smooth* for corner atlases `A` of `X` (dimension `m`) and `B` of `Y`
(dimension `p`): `f` is continuous and for all charts `φ : U → ℝ^m_+` of `A`, `ψ : V → ℝ^p_+` of
`B`, the representative `ψ ∘ f ∘ φ⁻¹` on `φ(U ∩ f⁻¹ V)` is the restriction of a map
`g : ℝ^m → ℝ^p` that is `C^∞` on an open subset of `ℝ^m` containing `φ(U ∩ f⁻¹ V)`.
`X`, `Y` are bare topological spaces; Hausdorff and second countable are not assumed. Users
stating smoothness for `ManifoldWithCorners` carry that regime.
See more: Lauda–Pfeiffer, Open-closed strings, §3.1.1, unnumbered.
Catalogue: qt-def-smooth-map-between-manifolds-with-corners. -/
def IsSmoothMap {Y : Type*} [TopologicalSpace Y] {p : ℕ} (A : CornerAtlas X m)
    (B : CornerAtlas Y p) (f : X → Y) : Prop :=
  Continuous f ∧ ∀ φ ∈ A.charts, ∀ ψ ∈ B.charts,
    ∃ (W : Set (EuclideanSpace ℝ (Fin m)))
      (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)),
      IsOpen W ∧ Subtype.val '' (φ.target ∩ φ.symm ⁻¹' (f ⁻¹' ψ.source)) ⊆ W ∧
        ContDiffOn ℝ ∞ g W ∧
        ∀ y ∈ φ.target ∩ φ.symm ⁻¹' (f ⁻¹' ψ.source), g y.1 = (ψ (f (φ.symm y))).1

end CornerAtlas

variable (X : Type*) [TopologicalSpace X] (m : ℕ) in
/-- A *smooth structure with corners* of dimension `m` on `X`: an equivalence class of smooth
atlases with corners under `CornerAtlas.IsEquivalent` (`Quot` takes the equivalence relation it
generates). `IsEquivalent` is an equivalence relation (`CornerAtlas.isEquivalent_equivalence`;
transitivity by local extensions glued with a smooth partition of unity on an open subset of
`ℝ^m`, no hypothesis on `X`), and two atlases give one structure exactly when they are
equivalent (`CornerAtlas.smoothStructure_eq_iff`). That the atlas `{x ↦ x²}` of `ℝ^1_+` and the
identity atlas give different structures is
`CriticalPointFurtherChecks.sqAtlas_smoothStructure_ne`.
Transitions are smooth in the extension form (see `CornerAtlas.IsEquivalent`).
`X` is arbitrary; Hausdorff and second countable sit in `ManifoldWithCorners`. Compatibility in
Lauda–Pfeiffer's diffeomorphism form (a diffeomorphism `G` between open subsets of `ℝ^m` whose
restriction is the transition) implies ours
(`OpenPartialHomeomorph.cornerCompatible_of_exists_diffeo`); the two forms agree
(`cornerCompatible_iff_exists_diffeo`).
Freed–Teleman (A.3) model charts on coordinates ≤ 0; ours is the reflection x ↦ −x to
[0,∞)^m, coordinates ≥ 0. They print no equivalence of atlases. Schommer-Pries print the
extension form and a maximal atlas, not a class.
See more: Lauda–Pfeiffer, Open-closed strings, §3.1.1, unnumbered.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.1, unnumbered, eq. (A.3).
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis), §3.1.1,
unnumbered.
Catalogue: qt-def-manifold-with-corners. -/
def SmoothCornerStructure : Type _ :=
  Quot (CornerAtlas.IsEquivalent (X := X) (m := m))

/-- The smooth structure with corners of an atlas: its equivalence class.
Freed–Teleman (A.3) model charts on coordinates ≤ 0; ours is the reflection x ↦ −x to
[0,∞)^m, coordinates ≥ 0. They print no equivalence of atlases. Schommer-Pries print the
extension form and a maximal atlas, not a class.
See more: Lauda–Pfeiffer, Open-closed strings, §3.1.1, unnumbered.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.1, unnumbered, eq. (A.3).
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis), §3.1.1,
unnumbered.
Catalogue: qt-def-manifold-with-corners. -/
def CornerAtlas.smoothStructure {X : Type*} [TopologicalSpace X] {m : ℕ} (A : CornerAtlas X m) :
    SmoothCornerStructure X m :=
  Quot.mk _ A

/-- An `m`-dimensional *manifold with corners*: a Hausdorff, second countable space (a topological
manifold with boundary: the charts of the structure are local homeomorphisms onto open subsets of
`ℝ^m_+`) with a smooth structure with corners. The empty space is one, in every dimension.
Hausdorff and second countable are our reading of the hypotheses on the underlying space in the
source.
Lauda–Pfeiffer's diffeomorphism form of chart compatibility implies ours (the extension form;
`OpenPartialHomeomorph.cornerCompatible_of_exists_diffeo`);
the two forms agree (`cornerCompatible_iff_exists_diffeo`).
Freed–Teleman (A.3) model charts on coordinates ≤ 0; ours is the reflection x ↦ −x to
[0,∞)^m, coordinates ≥ 0. They print no equivalence of atlases. Schommer-Pries print the
extension form and a maximal atlas, not a class.
See more: Lauda–Pfeiffer, Open-closed strings, §3.1.1, unnumbered.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §A.1, unnumbered, eq. (A.3).
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis), §3.1.1,
unnumbered.
Catalogue: qt-def-manifold-with-corners. -/
structure ManifoldWithCorners (m : ℕ) where
  /-- The underlying space. -/
  carrier : Type u
  /-- The topology of the underlying space. -/
  [topologicalSpace : TopologicalSpace carrier]
  /-- The underlying space is Hausdorff. -/
  [t2Space : T2Space carrier]
  /-- The underlying space is second countable. -/
  [secondCountableTopology : SecondCountableTopology carrier]
  /-- The smooth structure with corners. -/
  smoothStructure : SmoothCornerStructure carrier m

attribute [instance] ManifoldWithCorners.topologicalSpace ManifoldWithCorners.t2Space
  ManifoldWithCorners.secondCountableTopology

namespace ChartedSpace.JanichStructure

variable {m n : ℕ} {X Y : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanQuadrant m) X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanQuadrant m) Y]

/-- A *diffeomorphism of `⟨n⟩`-manifolds* `f : X → Y`: a diffeomorphism of the underlying manifolds
with corners with `f(∂ⱼX) = ∂ⱼY` for every `j = 0, …, n - 1`.
Smoothness is Mathlib's, within the quadrant. Smoothness in the extension form
(`CornerAtlas.IsSmoothMap`) implies it when the atlases are the charted spaces' own
(`CornerAtlas.contMDiff_of_isSmoothMap`, beside this file); the converse needs Seeley extension
(iterated over the quadrant), which Mathlib lacks, and is not proved. Since `X`
and `Y` each bear one, `IsManifold (𝓠 m) ∞` holds for both: a space with a nonempty type of
`⟨n⟩`-manifold structures satisfies it (`ChartedSpace.JanichStructure.isManifold_of_nonempty`,
beside this file); `T2Space` and
`SecondCountableTopology` are not bound here; users carry them.
See more: Lauda–Pfeiffer, Open-closed strings, §3.1.3, unnumbered.
Catalogue: qt-def-diffeomorphism-of-n-manifolds. -/
structure Diffeomorph (SX : JanichStructure (m := m) X n) (SY : JanichStructure (m := m) Y n)
    extends _root_.Diffeomorph (𝓠 m) (𝓠 m) X Y ∞ where
  /-- `f(∂ⱼX) = ∂ⱼY` for every `j`. -/
  image_face : ∀ j, toDiffeomorph '' SX.face j = SY.face j

end ChartedSpace.JanichStructure

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The *inwards pointing tangential cone* `C_p M ⊆ T_p M`: the one-sided derivatives at `0` of
the paths `γ : [0, ε] → M` (`ε > 0`) with `γ(0) = p` that are smooth on `[0, ε]`.
See more: Lauda–Pfeiffer, Open-closed strings, Definition 3.5(1).
Catalogue: qt-def-tangent-cone. -/
def inwardTangentCone (p : M) : Set (TangentSpace I p) :=
  {v | ∃ ε > (0 : ℝ), ∃ γ : ℝ → M, γ 0 = p ∧ ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc 0 ε) ∧
    mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 ε) 0 (1 : ℝ) = v}

/-- `p` is a *critical point* of `f : M → ℝ` (and `f p` a critical value) if `df_p` restricted to
the inward tangent cone `C_p M` is not surjective onto `ℝ`.
`f` smooth and `IsManifold I ∞ M` are not carried; users carry them. Where `f` is not
differentiable at `p`, `mfderiv` is 0, so `p` is critical, (+)- and (−)-critical at once.
See more: Lauda–Pfeiffer, Open-closed strings, Definition 3.5(2).
Catalogue: qt-def-critical-point-of-a-smooth-function. -/
def IsConeCriticalPoint (f : M → ℝ) (p : M) : Prop :=
  ¬∀ r : ℝ, ∃ v ∈ inwardTangentCone I p, mfderiv I 𝓘(ℝ, ℝ) f p v = r

/-- `p` is a *`(+)`-critical point* of `f`: `df_p(C_p M) ⊆ ℝ₊ = [0, ∞)` (such a `p` is critical).
`f` smooth and `IsManifold I ∞ M` are not carried; users carry them. Where `f` is not
differentiable at `p`, `mfderiv` is 0, so `p` is critical, (+)- and (−)-critical at once.
See more: Lauda–Pfeiffer, Open-closed strings, Definition 3.5(2).
Catalogue: qt-def-critical-point-of-a-smooth-function. -/
def IsPlusCriticalPoint (f : M → ℝ) (p : M) : Prop :=
  ∀ v ∈ inwardTangentCone I p, LE.le (α := ℝ) 0 (mfderiv I 𝓘(ℝ, ℝ) f p v)

/-- `p` is a *`(-)`-critical point* of `f`: `df_p(C_p M) ⊆ ℝ₋ = (-∞, 0]` (such a `p` is critical).
`f` smooth and `IsManifold I ∞ M` are not carried; users carry them. Where `f` is not
differentiable at `p`, `mfderiv` is 0, so `p` is critical, (+)- and (−)-critical at once.
See more: Lauda–Pfeiffer, Open-closed strings, Definition 3.5(2).
Catalogue: qt-def-critical-point-of-a-smooth-function. -/
def IsMinusCriticalPoint (f : M → ℝ) (p : M) : Prop :=
  ∀ v ∈ inwardTangentCone I p, LE.le (α := ℝ) (mfderiv I 𝓘(ℝ, ℝ) f p v) 0

/-- The point `p` is critical for `f` and the Hessian of `f`, read in the preferred chart
`extChartAt I p` and restricted to all of `ker df_p`, has no non-zero vector pairing to zero with
the whole kernel. At a corner where `df_p` is non-zero in several boundary directions this depends
on the preferred chart; the chart-independent notion of a non-degenerate critical point on a
manifold with corners is `Manifold.IsNondegenerateCornerCriticalPoint`, which restricts the Hessian
to a subspace of the kernel and agrees with this one when at most one such direction occurs. -/
def HasNondegenerateKernelHessianAt (f : M → ℝ) (p : M) : Prop :=
  IsConeCriticalPoint I f p ∧ ∀ v : E, mfderiv I 𝓘(ℝ, ℝ) f p v = (0 : ℝ) →
    (∀ w : E, mfderiv I 𝓘(ℝ, ℝ) f p w = (0 : ℝ) → hessian I f p v w = 0) → v = 0

/-- The *critical values* of `f : M → ℝ`: the values `f b` at the critical points `b`, the points
where every first derivative of `f` vanishes (`df_b = 0`, i.e. `b ∈ Manifold.criticalSet`).
See more: Lurie, On the classification of topological field theories, p. 71, prose.
See more: Lurie, On the classification of topological field theories, p. 71, prose.
Catalogue: qt-def-critical-value-of-a-smooth-function. -/
def criticalValues (f : M → ℝ) : Set ℝ :=
  f '' criticalSet I 𝓘(ℝ, ℝ) f

end Manifold
