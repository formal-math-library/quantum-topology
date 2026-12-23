import Canon.AlgebraicTopology.HQFT.XManifold
import Canon.AlgebraicTopology.InstantonFloer.Cobordism.Map
import Canon.AlgebraicTopology.InstantonFloer.PGroup
import Canon.Lemmas.InstantonFloer.CylinderSign
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
/-!
# Cobordisms of 3-manifolds with `SO(3)` bundles

The file defines two kinds of cobordisms on which instanton Floer homology is a functor: those of
closed oriented 3-manifolds with an `SO(3)` bundle, and those of 3-manifolds with an embedded curve,
which stands for the dual of the second Stiefel–Whitney class of a bundle. Morphisms are classes of
cobordisms under diffeomorphisms that respect the ends. Composition and identities are relations: a
cobordism is glued from two others, or it is a cylinder.
-/

open Set Topology MulOpposite CategoryTheory
open scoped Manifold ContDiff

namespace InstantonFloer

variable (n : ℕ) (Y₁ Y₀ : Type) [TopologicalSpace Y₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y₁]
  [IsManifold (𝓡 n) ∞ Y₁] [TopologicalSpace Y₀] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y₀]
  [IsManifold (𝓡 n) ∞ Y₀]

/-- A cobordism from the closed `n`-manifold `Y₁` to `Y₀` (`n = 3` in the source): a compact
Hausdorff smooth `(n+1)`-manifold `W` with `incl : Y₁ ⊔ Y₀ → W`, the inverse of the diffeomorphism
`φ : ∂W → Y₁ ⊔ Y₀`: a smooth closed embedding with injective differential and image `∂W`.
Compactness of `W` is the library's reading, not printed (it excludes `Y × [0, 1)`); the two
boundary pieces are unoriented and `n` is any; `OrientedCobordism`, `BundledCobordism` and
`CurveCobordism` carry orientation.
At each `y : Y₁ ⊔ Y₀` the differential of `incl` has zeroth coordinate zero on every tangent
vector `v` (`InstantonFloer.Cobordism.mfderiv_incl_apply_zero`, for any `c`, `y`, `v`).
Its range is the boundary hyperplane `{v | v 0 = 0}`
(`InstantonFloer.Cobordism.range_mfderiv_incl`, for any `c`, `y`).
The type does not ask `IsManifold (𝓡 n) ∞` of `Y₁`, `Y₀`: no field uses it, so the ends are any
charted spaces, wider than the source's smooth manifolds; users supply smoothness.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §4.1, unnumbered (prose).
Catalogue: qt-def-cobordism-between-manifolds. -/
structure Cobordism where
  /-- The `(n+1)`-manifold `W`. -/
  W : Type
  [topologicalSpace : TopologicalSpace W]
  [t2Space : T2Space W]
  [compactSpace : CompactSpace W]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [isManifold : IsManifold (𝓡∂ (n + 1)) ∞ W]
  /-- `φ⁻¹ : Y₁ ⊔ Y₀ → ∂W`. -/
  incl : Y₁ ⊕ Y₀ → W
  isClosedEmbedding : IsClosedEmbedding incl
  contMDiff : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ incl
  injective_mfderiv : ∀ y, Function.Injective (mfderiv (𝓡 n) (𝓡∂ (n + 1)) incl y)
  range_incl : range incl = (𝓡∂ (n + 1)).boundary W

attribute [instance] Cobordism.topologicalSpace Cobordism.t2Space Cobordism.compactSpace
  Cobordism.chartedSpace Cobordism.isManifold

variable {n Y₁ Y₀}

/-- `(W, φ)` is oriented by the chart signs `s` of `W`, `s₁` of `Y₁`, `s₀` of `Y₀`: `φ` reverses
orientation over `Y₁` and preserves it over `Y₀` (boundary oriented outward normal first).
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §4.1, unnumbered (prose).
Catalogue: qt-def-oriented-cobordism. -/
def Cobordism.IsOrientedBy (c : Cobordism n Y₁ Y₀) (s : c.W → ℤˣ) (s₁ : Y₁ → ℤˣ) (s₀ : Y₀ → ℤˣ) :
    Prop :=
  (∀ y, (((s (c.incl (.inl y)) * s₁ y : ℤˣ) : ℤ) : ℝ) *
      HQFT.boundaryOrientationDet (mfderiv (𝓡 n) (𝓡∂ (n + 1)) c.incl (.inl y)) < 0) ∧
    ∀ y, 0 < (((s (c.incl (.inr y)) * s₀ y : ℤˣ) : ℤ) : ℝ) *
      HQFT.boundaryOrientationDet (mfderiv (𝓡 n) (𝓡∂ (n + 1)) c.incl (.inr y))

variable (n) in
/-- An oriented cobordism from `(Y₁, o₁)` to `(Y₀, o₀)`: a cobordism with an orientation of `W`
for which `φ` reverses orientation over `Y₁` and preserves it over `Y₀`.
`∂W` is oriented outward normal first (`HQFT.boundaryOrientationDet`); p. 48 prints no
convention for it, and the convention is a reading. p. 49 prints ⸢−Y₀ ∪ Y₁⸣ for `∂W`; this
differs from that print: we follow p. 48 (`φ` reversing orientation over `Y₁`, preserving it
over `Y₀`), so `∂W = -Y₁ ⊔ Y₀`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §4.1, unnumbered (prose).
Catalogue: qt-def-oriented-cobordism. -/
structure OrientedCobordism (o₁ : HQFT.ManifoldOrientation (𝓡 n) Y₁)
    (o₀ : HQFT.ManifoldOrientation (𝓡 n) Y₀) extends Cobordism n Y₁ Y₀ where
  /-- The orientation of `W`. -/
  orientation : HQFT.ManifoldOrientation (𝓡∂ (n + 1)) W
  isOriented : toCobordism.IsOrientedBy orientation.sign o₁.sign o₀.sign

variable {o₁ : HQFT.ManifoldOrientation (𝓡 n) Y₁} {o₀ : HQFT.ManifoldOrientation (𝓡 n) Y₀}

/-- An isomorphism `(W, φ) ≅ (W', φ')` of oriented cobordisms: an orientation-preserving
diffeomorphism `ψ : W → W'` intertwining `φ` with `φ'` (`ψ ∘ incl = incl'`).
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §4.1, unnumbered (prose).
Catalogue: qt-def-isomorphism-of-oriented-cobordisms. -/
structure OrientedCobordism.Iso (c c' : OrientedCobordism n o₁ o₀) where
  /-- The diffeomorphism `ψ`. -/
  toDiffeomorph : c.W ≃ₘ⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ c'.W
  isPreserving : c.orientation.IsPreserving c'.orientation toDiffeomorph
  comp_incl : ∀ y, toDiffeomorph (c.incl y) = c'.incl y

variable (n o₁ o₀) in
/-- A morphism `Y₁ → Y₀` of the category of closed oriented manifolds: an isomorphism class of
oriented cobordisms.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §4.1, unnumbered (prose).
Catalogue: qt-def-isomorphism-of-oriented-cobordisms. -/
def OrientedCobordismClass : Type 1 :=
  Quot fun c c' : OrientedCobordism n o₁ o₀ => Nonempty (c.Iso c')

/-- Composition: `c : Y₂ → Y₀` is glued from `c₁ : Y₂ → Y₁` and `c₂ : Y₁ → Y₀` by `j₁`, `j₂`:
orientation-preserving smooth closed embeddings with injective differentials, covering `W`, meeting
exactly in the common end `Y₁`, and restricting to the ends of `c`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §4.1, unnumbered (prose).
Catalogue: qt-def-isomorphism-of-oriented-cobordisms. -/
def OrientedCobordism.IsGluing {Y₂ : Type} [TopologicalSpace Y₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y₂] [IsManifold (𝓡 n) ∞ Y₂]
    {o₂ : HQFT.ManifoldOrientation (𝓡 n) Y₂} (c₁ : OrientedCobordism n o₂ o₁)
    (c₂ : OrientedCobordism n o₁ o₀) (c : OrientedCobordism n o₂ o₀) (j₁ : c₁.W → c.W)
    (j₂ : c₂.W → c.W) : Prop :=
  IsClosedEmbedding j₁ ∧ ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ j₁ ∧
    (∀ x, Function.Injective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) j₁ x)) ∧
    c₁.orientation.IsPreserving c.orientation j₁ ∧
    IsClosedEmbedding j₂ ∧ ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ j₂ ∧
    (∀ x, Function.Injective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) j₂ x)) ∧
    c₂.orientation.IsPreserving c.orientation j₂ ∧ range j₁ ∪ range j₂ = univ ∧
    range j₁ ∩ range j₂ = range (fun y => j₁ (c₁.incl (.inr y))) ∧
    (∀ y, j₁ (c₁.incl (.inr y)) = j₂ (c₂.incl (.inl y))) ∧
    (∀ y, j₁ (c₁.incl (.inl y)) = c.incl (.inl y)) ∧ ∀ y, j₂ (c₂.incl (.inr y)) = c.incl (.inr y)

/-- An oriented cobordism `c` from a closed oriented manifold `(Y, o)` to itself is the cylinder on
`Y` by way of `ψ`, a diffeomorphism of the manifold of `c` onto the product `Y × [0, 1]`. Two
things are asked of `ψ`: it preserves orientation, the product being read as `[0, 1] × Y` over the
half-space with the orientation `OrientedCylinder.orientation o`, and it restricts on the incoming
end to `y ↦ (y, 0)` and on the outgoing end to `y ↦ (y, 1)`. So the class of `c` under
isomorphisms of oriented cobordisms is the identity of `(Y, o)`.

See more: standard; kronheimer-mrowka-unknot-detector p.48; standard
Convention: the product is oriented as `I × Y`, `I` the closed unit interval, the segment first, so that its bottom end reverses and its top end preserves the orientation of `Y` with the boundary oriented outward normal first; `ψ` is written into `Y × I`. -/
def Cobordism.IsCylinder {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
    [IsManifold (𝓡 n) ∞ Y] {o : HQFT.ManifoldOrientation (𝓡 n) Y} (c : OrientedCobordism n o o)
    (ψ : c.W ≃ₘ⟮𝓡∂ (n + 1), (𝓡 n).prod (𝓡∂ 1)⟯ Y × Icc (0 : ℝ) 1) : Prop :=
  c.orientation.IsPreserving (OrientedCylinder.orientation o)
      (fun w => (Manifold.ProdOverHalfSpace.ofProd (Prod.swap (ψ w)) : OrientedCylinder.Space n Y)) ∧
    ∀ y, ψ (c.incl (.inl y)) = (y, ⊥) ∧ ψ (c.incl (.inr y)) = (y, ⊤)

/-- The non-integral condition for an `SO(3)` bundle `P → Y` (Definition 3.1, `K = ∅`): on some
closed two-sided surface `S`, `⟨w₂(P), [S]⟩ ≠ 0`: an odd number of components carry no section.

Regime: this is the printed condition for a closed, connected, oriented 3-manifold `Y` (p. 48). The
predicate is typed over any topological space; over a space that is not a closed oriented 3-manifold
it is not the non-integral condition (over a 4-manifold no surface with a collar `S × ℝ → Y` exists,
and the predicate is false for every bundle). The negative facts about it (a product bundle, or a
bundle with a section, is not non-integral) hold on every space, because a bundle with a section has
no component without one. The absence of a section encodes `w₂ ≠ 0` there (Dold–Whitney, for an
`SO(3)` bundle over a closed oriented surface), and the bicollar `S × ℝ → Y` encodes ⸢oriented⸣
(Thom, embedded representatives of `H₂(Y; ℤ)`); the equivalence is cited, not proved here.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §4.1, unnumbered (prose).
Catalogue: qt-def-the-category-b-of-3-manifolds-with-so-3-bundles. -/
def SO3Bundle.IsNonIntegral {Y : Type} [TopologicalSpace Y] (P : SO3Bundle Y) : Prop :=
  ∃ S, IsTransverseSurface (∅ : Set Y) S ∅ ∧ Odd {c : ConnectedComponents S |
    ¬ ∃ σ : ConnectedComponents.mk ⁻¹' {c} → P.E, Continuous σ ∧
      ∀ x, P.proj (σ x) = (x.1 : Y)}.ncard

/-- A closed, connected, oriented smooth 3-manifold: a compact Hausdorff connected manifold
modelled on `ℝ³` with smooth changes of charts, and an orientation, given by the signs of its
charts. It is the base of the objects of the category of bundled 3-manifolds; the bundle and its
non-integrality belong to `InstantonFloer.BundledThreeManifold`.

See more: standard textbooks -/
structure OrientedThreeManifold where
  /-- The 3-manifold. -/
  Y : Type
  [topologicalSpace : TopologicalSpace Y]
  [t2Space : T2Space Y]
  [compactSpace : CompactSpace Y]
  [connectedSpace : ConnectedSpace Y]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [isManifold : IsManifold (𝓡 3) ∞ Y]
  /-- The orientation. -/
  orientation : HQFT.ManifoldOrientation (𝓡 3) Y

attribute [instance] OrientedThreeManifold.topologicalSpace OrientedThreeManifold.t2Space
  OrientedThreeManifold.compactSpace OrientedThreeManifold.connectedSpace
  OrientedThreeManifold.chartedSpace OrientedThreeManifold.isManifold

/-- An object `(Y, P)` of `b`: a closed connected oriented 3-manifold with a non-integral `SO(3)`
bundle. `P` is a continuous principal bundle, no smooth structure carried; non-integrality is
stated through sections (see `SO3Bundle.IsNonIntegral`, Definition 3.1); the morphisms of `b` are
`BundledCobordism`, `BundledCobordism.Equiv` and `BundledCobordismClass`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §4.1, unnumbered (prose).
Catalogue: qt-def-the-category-b-of-3-manifolds-with-so-3-bundles. -/
structure BundledThreeManifold extends OrientedThreeManifold where
  /-- The bundle `P → Y`. -/
  P : SO3Bundle Y
  isNonIntegral : P.IsNonIntegral

/-- Morphism data of `b` from `(Y₁, P₁)` to `(Y₀, P₀)`: an oriented cobordism `W`, a bundle `P`
on `W`, and `Φ : P₁ ⊔ P₀ → P|∂W` covering `φ⁻¹` (a continuous equivariant map: an isomorphism).
`Φ` is the inverse of the printed isomorphism `P|∂W → P₁ ∪ P₀`, as `incl` is the inverse of the
printed `φ`. The printed morphism is the class `BundledCobordismClass`, not this structure.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §4.1, unnumbered (prose).
Catalogue: qt-def-the-category-b-of-3-manifolds-with-so-3-bundles. -/
structure BundledCobordism (X₁ X₀ : BundledThreeManifold) extends
    OrientedCobordism 3 X₁.orientation X₀.orientation where
  /-- The bundle `P → W`. -/
  P : SO3Bundle W
  /-- The bundle isomorphism over the boundary. -/
  Φ : X₁.P.E ⊕ X₀.P.E → P.E
  continuous_Φ : Continuous Φ
  proj_Φ : ∀ q, P.proj (Φ q) = incl (Sum.map X₁.P.proj X₀.P.proj q)
  Φ_smul : ∀ (g : SO3) q, Φ (Sum.map (op g • ·) (op g • ·) q) = op g • Φ q

variable {X₂ X₁ X₀ X : BundledThreeManifold}

/-- Equivalent data (the same morphism of `b`): an isomorphism `ψ` of oriented cobordisms and a
bundle isomorphism `Ψ : P|_{W∖x} → P'|_{W'∖ψ(x)}` off a finite interior set `x`, covering `ψ`
and intertwining the boundary maps.
ψ orientation-preserving and x off ∂W are readings, not printed.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §4.1, unnumbered (prose).
Catalogue: qt-def-the-category-b-of-3-manifolds-with-so-3-bundles. -/
def BundledCobordism.Equiv (c c' : BundledCobordism X₁ X₀) : Prop :=
  ∃ ψ : c.toOrientedCobordism.Iso c'.toOrientedCobordism, ∃ x : Set c.W, x.Finite ∧
    Disjoint x ((𝓡∂ (3 + 1)).boundary c.W) ∧ ∃ Ψ : c.P.E → c'.P.E,
      ContinuousOn Ψ (c.P.proj ⁻¹' xᶜ) ∧
      (∀ p, c.P.proj p ∉ x → c'.P.proj (Ψ p) = ψ.toDiffeomorph (c.P.proj p)) ∧
      (∀ (g : SO3) p, c.P.proj p ∉ x → Ψ (op g • p) = op g • Ψ p) ∧ ∀ q, Ψ (c.Φ q) = c'.Φ q

variable (X₁ X₀) in
/-- A morphism of `b`: an equivalence class of bundled oriented cobordisms.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §4.1, unnumbered (prose).
Catalogue: qt-def-the-category-b-of-3-manifolds-with-so-3-bundles. -/
def BundledCobordismClass : Type 1 := Quot fun c c' : BundledCobordism X₁ X₀ => c.Equiv c'

/-- Composition in `b`: `(W, P)` is glued from `(W₁, P₁)`, `(W₂, P₂)` along `j₁`, `j₂` with bundle
isomorphisms `J₁`, `J₂` over them, agreeing with the boundary maps and along the common end.
The source prints no composition or identities for b (pp. 48–49); the remark on composites (p. 50)
is said of cobordisms of pairs (W, ω), and p. 40's cylinder is of (W, S, P) with singular bundle
data. Where this definition goes beyond those pages it follows the library's reading.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §4.1, unnumbered (prose).
Catalogue: qt-def-the-category-b-of-3-manifolds-with-so-3-bundles. -/
def BundledCobordism.IsGluing (c₁ : BundledCobordism X₂ X₁) (c₂ : BundledCobordism X₁ X₀)
    (c : BundledCobordism X₂ X₀) : Prop :=
  ∃ j₁ j₂, c₁.toOrientedCobordism.IsGluing c₂.toOrientedCobordism c.toOrientedCobordism j₁ j₂ ∧
    ∃ (J₁ : c₁.P.E → c.P.E) (J₂ : c₂.P.E → c.P.E), Continuous J₁ ∧ Continuous J₂ ∧
      (∀ p, c.P.proj (J₁ p) = j₁ (c₁.P.proj p)) ∧ (∀ p, c.P.proj (J₂ p) = j₂ (c₂.P.proj p)) ∧
      (∀ (g : SO3) p, J₁ (op g • p) = op g • J₁ p) ∧ (∀ (g : SO3) p, J₂ (op g • p) = op g • J₂ p) ∧
      (∀ q, J₁ (c₁.Φ (.inl q)) = c.Φ (.inl q)) ∧ (∀ q, J₂ (c₂.Φ (.inr q)) = c.Φ (.inr q)) ∧
      ∀ q, J₁ (c₁.Φ (.inr q)) = J₂ (c₂.Φ (.inl q))

/-- Identities of `b`: `(W, P)` is the cylinder `Y × [0, 1]` with the pulled-back bundle.
The source prints no composition or identities for b (pp. 48–49); the remark on composites (p. 50)
is said of cobordisms of pairs (W, ω), and p. 40's cylinder is of (W, S, P) with singular bundle
data. Where this definition goes beyond those pages it follows the library's reading.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §4.1, unnumbered (prose).
Catalogue: qt-def-the-category-b-of-3-manifolds-with-so-3-bundles. -/
def BundledCobordism.IsCylinder (c : BundledCobordism X X) : Prop :=
  ∃ ψ, Cobordism.IsCylinder c.toOrientedCobordism ψ ∧ ∃ Ψ : c.P.E → X.P.E, Continuous Ψ ∧
    (∀ p, X.P.proj (Ψ p) = (ψ (c.P.proj p)).1) ∧ (∀ (g : SO3) p, Ψ (op g • p) = op g • Ψ p) ∧
    ∀ q, Ψ (c.Φ q) = Sum.elim id id q

/-- A subset `L` of a smooth `n`-manifold `X`, possibly with boundary, is a smooth, properly
embedded submanifold of codimension `k`: it is closed, and around each of its points some chart
of the smooth structure turns it into the slice on which the last `k` coordinates vanish. When
`X` has a boundary and the model is the half-space `0 ≤ x₀`, the slice of a `k < n` is again a
half-space at a boundary point, so `L` crosses the boundary transversally there and has no
boundary elsewhere. No orientation of `L` is recorded, and `L` may be empty. The codimension is
two where none is given, as for curves in 3-manifolds and surfaces in 4-manifolds.

See more: standard textbooks
Convention: `k` is the codimension, with default `2`, and only `k < n` is meant; for `k ≥ n` all coordinates are asked to vanish, so the value there is a default outside this domain, a closed set of isolated points. -/
def IsSmoothSubmanifold {n : ℕ} {H : Type} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) {X : Type} [TopologicalSpace X]
    [ChartedSpace H X] (L : Set X) (k : ℕ := 2) : Prop :=
  IsClosed L ∧ ∀ x ∈ L, ∃ φ ∈ IsManifold.maximalAtlas I ∞ X, x ∈ φ.source ∧
    ∀ y ∈ φ.source, y ∈ L ↔ ∀ i : Fin n, n ≤ i.val + k → I (φ y) i = 0

/-- An object `(Y, ω)` of the category `w`: a closed, connected, oriented smooth 3-manifold with
an unoriented 1-manifold smoothly embedded in it as a closed subset. The 1-manifold may be empty
and need not be connected; it stands for a dual of the second Stiefel–Whitney class of a bundle.

See more: kronheimer-mrowka-unknot-detector p.50
See more: kronheimer-mrowka-unknot-detector p.49; kronheimer-mrowka-unknot-detector p.49; kronheimer-mrowka-unknot-detector p.50 -/
structure ThreeManifoldWithCurve extends OrientedThreeManifold where
  /-- The 1-manifold `ω`. -/
  curve : Set Y
  isSmoothSubmanifold : IsSmoothSubmanifold (𝓡 3) curve

/-- The pair `(Y, ω)` is non-integral: some closed two-sided surface in `Y` meets `ω`
transversally in an odd number of points. This is the condition under which a bundle dual to `ω`
gives an object of `b`; it is no part of being an object of `w`. -/
def ThreeManifoldWithCurve.IsNonIntegral (X : ThreeManifoldWithCurve) : Prop :=
  ∃ S F, IsTransverseSurface X.curve S F ∧ Odd F.card

/-- A cobordism of pairs `(W, ω)` from `(Y₁, ω₁)` to `(Y₀, ω₀)`: a compact oriented cobordism
from `Y₁` to `Y₀` containing an unoriented, possibly non-orientable, smoothly and properly
embedded surface that meets the boundary in the two end curves. Only its equivalence class is a
morphism of `w`.

See more: kronheimer-mrowka-unknot-detector p.50
See more: kronheimer-mrowka-unknot-detector p.49; kronheimer-mrowka-unknot-detector p.50 -/
structure CurveCobordism (X₁ X₀ : ThreeManifoldWithCurve) extends
    OrientedCobordism 3 X₁.orientation X₀.orientation where
  /-- The surface `ω`. -/
  surface : Set W
  isSmoothSubmanifold : IsSmoothSubmanifold (𝓡∂ (3 + 1)) surface
  preimage_incl : incl ⁻¹' surface = Sum.inl '' X₁.curve ∪ Sum.inr '' X₀.curve

/-- Two cobordisms of pairs are equivalent: an orientation-preserving diffeomorphism respecting
the identifications of the boundary carries one surface onto the other. -/
def CurveCobordism.Equiv {X₁ X₀ : ThreeManifoldWithCurve} (c c' : CurveCobordism X₁ X₀) : Prop :=
  ∃ ψ : c.toOrientedCobordism.Iso c'.toOrientedCobordism,
    ψ.toDiffeomorph '' c.surface = c'.surface

/-- A morphism of `w` from `X₁` to `X₀`: a class of cobordisms of pairs up to orientation-preserving
diffeomorphism that respects the ends and the surface.

See more: kronheimer-mrowka-unknot-detector p.50
Convention: morphisms are classes under diffeomorphisms fixing the boundary identifications, as for the other cobordism categories of the section. -/
def CurveCobordismClass (X₁ X₀ : ThreeManifoldWithCurve) : Type 1 :=
  Quot fun c c' : CurveCobordism X₁ X₀ => c.Equiv c'

/-- Composition in `w`: `c` is glued from `c₁` and `c₂` along their common end, and its surface
restricts to the two given surfaces on the two pieces.

See more: kronheimer-mrowka-unknot-detector p.50
See more: kronheimer-mrowka-unknot-detector p.49; kronheimer-mrowka-unknot-detector p.50 -/
def CurveCobordism.IsGluing {X₂ X₁ X₀ : ThreeManifoldWithCurve} (c₁ : CurveCobordism X₂ X₁)
    (c₂ : CurveCobordism X₁ X₀) (c : CurveCobordism X₂ X₀) : Prop :=
  ∃ j₁ j₂, c₁.toOrientedCobordism.IsGluing c₂.toOrientedCobordism c.toOrientedCobordism j₁ j₂ ∧
    j₁ ⁻¹' c.surface = c₁.surface ∧ j₂ ⁻¹' c.surface = c₂.surface

/-- An identity of `w`: `c` is the cylinder `Y × [0, 1]` and its surface is `ω × [0, 1]`.

See more: kronheimer-mrowka-unknot-detector p.50
See more: kronheimer-mrowka-unknot-detector p.49; kronheimer-mrowka-unknot-detector p.50 -/
def CurveCobordism.IsCylinder {X : ThreeManifoldWithCurve} (c : CurveCobordism X X) : Prop :=
  ∃ ψ, Cobordism.IsCylinder c.toOrientedCobordism ψ ∧ ψ '' c.surface = X.curve ×ˢ univ

/-- The map `δ`, on the closed unit disc of `ℂ`, is a *normal disc* of the subset `L` of `X`: the
disc over a point of `L` in a local product of `L` with `ℂ` in which `L` is the zero slice.  So
`L` is locally flat of codimension two at the centre of `δ`. -/
def IsNormalDisc {X : Type} [TopologicalSpace X] (L : Set X) (δ : ℂ → X) : Prop :=
  ∃ e : OpenPartialHomeomorph (L × ℂ) X, (∀ q ∈ e.source, e q ∈ L ↔ q.2 = 0) ∧
    ∃ t, ∀ z, ‖z‖ ≤ 1 → (t, z) ∈ e.source ∧ e (t, z) = δ z

/-- The section `σ` of the `SO(3)` bundle `P` off the codimension-two locus `L` *twists once
around* `L`: the second Stiefel–Whitney class of `P` relative to the trivialisation `σ` is the
Thom class of the disc bundle normal to `L`.

The Thom class is the class that is non-zero on every fibre.  So the condition is that over no
normal disc of `L` is there a section of `P` with the values of `σ` on the boundary circle.  The
locus may have singular points without normal discs, such as the crossings of two surfaces in a
4-manifold, but the centres of normal discs are dense in it.

See more: kronheimer-mrowka-unknot-detector p.51; kronheimer-mrowka-unknot-detector p.49; kronheimer-mrowka-unknot-detector p.50
Convention: `σ` is given on the whole complement of `L`; a trivialisation outside a regular neighbourhood extends to it. -/
def IsW2DualSection {X : Type} [TopologicalSpace X] (P : SO3Bundle X) (L : Set X)
    (σ : X → P.E) : Prop :=
  ContinuousOn σ Lᶜ ∧ (∀ x ∉ L, P.proj (σ x) = x) ∧
    L ⊆ closure {x | ∃ δ, IsNormalDisc L δ ∧ δ 0 = x} ∧
    ∀ δ, IsNormalDisc L δ → ¬ ∃ s : ℂ → P.E, ContinuousOn s (Metric.closedBall 0 1) ∧
      (∀ z, ‖z‖ ≤ 1 → P.proj (s z) = δ z) ∧ ∀ z, ‖z‖ = 1 → s z = σ (δ z)

/-- The second Stiefel–Whitney class of the `SO(3)` bundle `P` is *dual to* the codimension-two
locus `L`: off `L` there is a trivialisation of `P` relative to which this class is the Thom class
of the disc bundle normal to `L`.

See more: kronheimer-mrowka-unknot-detector p.51; kronheimer-mrowka-unknot-detector p.49; kronheimer-mrowka-unknot-detector p.50 -/
def IsW2Dual {X : Type} [TopologicalSpace X] (P : SO3Bundle X) (L : Set X) : Prop :=
  ∃ σ : X → P.E, IsW2DualSection P L σ

/-- A carrier for Floer's `I : b → p-group`: Floer data for each `(Y, P)`, `I(Y, P)` its homology;
for each `(W, P)` a chain map `m`, `I(W, P)` its homology map up to sign, constant on classes,
multiplicative under gluing, the identity on cylinders, up to sign.

Shape only: this is the type of all Floer-type data on `b` obeying the three sign laws, not
Floer's functor. The source has one functor, Floer's instanton homology (p. 49). Nothing in the
fields ties the data to connections; the term with no critical points, every group zero, satisfies
the laws.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §4.1, unnumbered (prose).
Catalogue: qt-con-floer-s-instanton-homology-functor. -/
structure InstantonFunctor where
  /-- Critical points, orientation sets, trajectories, configuration space of `(Y, P)`. -/
  Cr : BundledThreeManifold → Type
  [decEq : ∀ X, DecidableEq (Cr X)]
  /-- The orientation sets. -/
  Λ : ∀ X, Cr X → Type
  [neg : ∀ X β, InvolutiveNeg (Λ X β)]
  /-- The trajectories. -/
  M : BundledThreeManifold → Type
  [fintype : ∀ X, Fintype (M X)]
  /-- The configuration spaces. -/
  B : BundledThreeManifold → Type
  [top : ∀ X, TopologicalSpace (B X)]
  /-- The Floer data of `(Y, P)`. -/
  floer : ∀ X, FloerData (Λ X) (M X) (B X)
  /-- The points of the zero-dimensional moduli spaces of `(W, P)`. -/
  Pts : ∀ {X₁ X₀}, BundledCobordism X₁ X₀ → Type
  [ptsFintype : ∀ {X₁ X₀} (c : BundledCobordism X₁ X₀), Fintype (Pts c)]
  /-- The chain map `m(W, P)`. -/
  m : ∀ {X₁ X₀} (c : BundledCobordism X₁ X₀), Cobordism.CobordismMap (floer X₁) (floer X₀) (Pts c)
  map_equiv : ∀ {X₁ X₀} (c c' : BundledCobordism X₁ X₀), c.Equiv c' →
    signRel (AddCommGrpCat.ofHom (m c).homologyMap) (AddCommGrpCat.ofHom (m c').homologyMap)
  map_gluing : ∀ {X₂ X₁ X₀} (c₁ : BundledCobordism X₂ X₁) (c₂ : BundledCobordism X₁ X₀)
    (c : BundledCobordism X₂ X₀), c₁.IsGluing c₂ c → signRel (AddCommGrpCat.ofHom (m c).homologyMap)
      (AddCommGrpCat.ofHom (m c₁).homologyMap ≫ AddCommGrpCat.ofHom (m c₂).homologyMap)
  map_cylinder : ∀ {X} (c : BundledCobordism X X), c.IsCylinder →
    signRel (AddCommGrpCat.ofHom (m c).homologyMap) (𝟙 _)

attribute [instance] InstantonFunctor.decEq InstantonFunctor.neg InstantonFunctor.fintype
  InstantonFunctor.top InstantonFunctor.ptsFintype

/-- `I(Y, P) ∈ p-group`, Floer's instanton homology.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §4.1, unnumbered (prose).
Catalogue: qt-con-floer-s-instanton-homology-functor. -/
def InstantonFunctor.obj (I : InstantonFunctor) (X : BundledThreeManifold) : PGroup :=
  ⟨AddCommGrpCat.of (InstantonFloerHomology (I.floer X))⟩

/-- `I(W, P)` on a morphism of `b`, up to sign.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §4.1, unnumbered (prose).
Catalogue: qt-con-floer-s-instanton-homology-functor. -/
def InstantonFunctor.map (I : InstantonFunctor) :
    BundledCobordismClass X₁ X₀ → (I.obj X₁ ⟶ I.obj X₀) :=
  Quot.lift (fun c => (Quotient.functor signRel).map (AddCommGrpCat.ofHom (I.m c).homologyMap))
    fun c c' h => CategoryTheory.Quotient.sound _ (I.map_equiv c c' h)

/-- `I : w → p-group` on the non-integral objects, `I^ω(Y) = I(Y, P)` for a chosen `P` with
`w₂(P)` dual to `ω`, with its twisting section `σ` (the trivialisation off `ω`) recorded; on
`(W, ω)`, `I(W, P)` for any `P` on `W` with a twisting section `σ_W` around `ω` that `Φ` matches
with the chosen end sections, up to sign; multiplicative under gluing and the identity on
cylinders of `w`, up to sign.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §4.1, unnumbered (prose).
Catalogue: qt-con-the-projective-functor-i-w-p-group-and-instanton-homology-i. -/
structure InstantonFunctorW (I : InstantonFunctor) where
  /-- The bundle `P` with `w₂(P)` dual to `ω`. -/
  bundle : ∀ X : {X : ThreeManifoldWithCurve // X.IsNonIntegral}, SO3Bundle X.1.Y
  /-- The twisting section of `P` off `ω`. -/
  twistingSection : ∀ X : {X : ThreeManifoldWithCurve // X.IsNonIntegral}, X.1.Y → (bundle X).E
  isW2DualSection : ∀ X, IsW2DualSection (bundle X) X.1.curve (twistingSection X)
  isNonIntegral : ∀ X, (bundle X).IsNonIntegral
  /-- `I^ω(W, ω)`. -/
  map : ∀ {X₁ X₀ : {X : ThreeManifoldWithCurve // X.IsNonIntegral}}
    (_ : CurveCobordism X₁.1 X₀.1),
    InstantonFloerHomology (I.floer ⟨X₁.1.1, bundle X₁, isNonIntegral X₁⟩) →+
      InstantonFloerHomology (I.floer ⟨X₀.1.1, bundle X₀, isNonIntegral X₀⟩)
  map_eq : ∀ {X₁ X₀ : {X : ThreeManifoldWithCurve // X.IsNonIntegral}}
    (c : CurveCobordism X₁.1 X₀.1) (P : SO3Bundle c.W) (σ : c.W → P.E)
    (Φ : (bundle X₁).E ⊕ (bundle X₀).E → P.E) (h₁ : Continuous Φ)
    (h₂ : ∀ q, P.proj (Φ q) = c.incl (Sum.map (bundle X₁).proj (bundle X₀).proj q))
    (h₃ : ∀ (g : SO3) q, Φ (Sum.map (op g • ·) (op g • ·) q) = op g • Φ q),
    IsW2DualSection P c.surface σ →
    (∀ y ∉ X₁.1.curve, Φ (.inl (twistingSection X₁ y)) = σ (c.incl (.inl y))) →
    (∀ y ∉ X₀.1.curve, Φ (.inr (twistingSection X₀ y)) = σ (c.incl (.inr y))) →
    signRel (AddCommGrpCat.ofHom (map c))
      (AddCommGrpCat.ofHom (I.m (X₁ := ⟨X₁.1.1, bundle X₁, isNonIntegral X₁⟩)
        (X₀ := ⟨X₀.1.1, bundle X₀, isNonIntegral X₀⟩)
        ⟨c.toOrientedCobordism, P, Φ, h₁, h₂, h₃⟩).homologyMap)
  map_gluing : ∀ {X₂ X₁ X₀ : {X : ThreeManifoldWithCurve // X.IsNonIntegral}}
    (c₁ : CurveCobordism X₂.1 X₁.1) (c₂ : CurveCobordism X₁.1 X₀.1)
    (c : CurveCobordism X₂.1 X₀.1), c₁.IsGluing c₂ c →
    signRel (AddCommGrpCat.ofHom (map c))
      (AddCommGrpCat.ofHom (map c₁) ≫ AddCommGrpCat.ofHom (map c₂))
  map_cylinder : ∀ {X : {X : ThreeManifoldWithCurve // X.IsNonIntegral}}
    (c : CurveCobordism X.1 X.1), c.IsCylinder → signRel (AddCommGrpCat.ofHom (map c)) (𝟙 _)

end InstantonFloer
