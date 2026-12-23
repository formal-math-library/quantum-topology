import Canon.AlgebraicTopology.InstantonFloer.Functor

/-!
# Categories of links for instanton homology

Closed oriented 3-manifolds with links, together with singular bundle data, with a curve, with a
base point or with a marking; the cobordisms between them with their composition and their
identities; and the functor that instanton homology gives on them.
-/

open Set Topology MulOpposite CategoryTheory
open scoped Manifold ContDiff

namespace InstantonFloer

/-- The subset `K` of a 3-manifold is a link: a union of finitely many disjoint, smoothly embedded
circles.  It carries no orientation and may be empty.  These subsets are the images of the
parametrized links `Knot.Link`: `InstantonFloer.isSmoothLink_iff_exists_link`. -/
def IsSmoothLink {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    (K : Set Y) : Prop :=
  ∃ n, ∃ e : Fin n → Circle → Y, (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (e i)) ∧
    (Pairwise fun i j => Disjoint (range (e i)) (range (e j))) ∧ ⋃ i, range (e i) = K

/-- A manifold pair `(Y, K)`: a closed, connected, oriented 3-manifold `Y` and an unoriented
link `K ⊆ Y`, possibly empty.  Singular bundle data (`SingularLink`), a curve (`LinkWithCurve`),
a base point (`BasedLink`) and a marked point (`MarkedLink`) are further structure on such a pair.

See more: kronheimer-mrowka-unknot-detector p.50
Convention: this is the pair `(Y, K)` alone; the bundle data `P` that makes it an object of blink is added by `SingularLink`. -/
structure ThreeManifoldWithLink extends OrientedThreeManifold where
  link : Set Y
  isSmoothLink : IsSmoothLink link

/-- A cobordism of pairs `(W, S)` from `(Y₁, K₁)` to `(Y₀, K₀)`: an oriented cobordism `W` from
`Y₁` to `Y₀` and an unoriented surface `S`, properly embedded in `W` as a smooth submanifold, that
meets the incoming end in `K₁` and the outgoing end in `K₀`.  Singular bundle data
(`SingularLinkCobordism`), a curve (`CurveLinkCobordism`) and an arc with a normal field
(`BasedLinkCobordism`) are further structure on such a pair.

See more: kronheimer-mrowka-unknot-detector p.50
Convention: this is the pair `(W, S)` alone; the bundle data that makes it a morphism of blink is added by `SingularLinkCobordism`, and the equivalence of morphisms by `SingularLinkCobordismClass`. -/
structure LinkCobordism (X₁ X₀ : ThreeManifoldWithLink) extends
    OrientedCobordism 3 X₁.orientation X₀.orientation where
  surface : Set W
  isSmoothSubmanifold : IsSmoothSubmanifold (𝓡∂ (3 + 1)) surface
  preimage_incl : incl ⁻¹' surface = Sum.inl '' X₁.link ∪ Sum.inr '' X₀.link

/-- The `SO(3)` bundle `Q` on the doubled space of a subset `S` of codimension two of the manifold
`X`, with a set `R` of frames as reduction near the cover of `S`, is in *standard form* along `S`.
Near each point of `S` there is a smooth normal coordinate `z`, a complex function that vanishes on
`S` only and has differentials onto `ℂ` there.  Over the two sheets of the doubled space there are
frames adapted to the reduction which differ off `S` by the clutching `clutchingMap z`.

The normal coordinate has to be smooth: the clutching sees the angle of `z`, and a map that is only
continuous can turn the normal planes more and more often towards `S`. -/
def _root_.AdditionalLemmas.IsStandardAlong {E H X D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace D]
    (I : ModelWithCorners ℝ E H) {S : Set X} {p : D → S} (Q : SO3Bundle (NonHausdorffDouble S p))
    (R : Set Q.E) : Prop :=
  ∀ x ∈ S, ∃ (V : Set X) (z : X → ℂ), IsOpen V ∧ x ∈ V ∧ ContMDiffOn I 𝓘(ℝ, ℂ) ∞ z V ∧
    (∀ y ∈ V, y ∈ S ↔ z y = 0) ∧ (∀ y ∈ V ∩ S, Function.Surjective (mfderiv I 𝓘(ℝ, ℂ) z y)) ∧
      ∃ τ : Bool → V × SO3 → Q.E, (∀ b, IsOpenEmbedding (τ b)) ∧
        (∀ b y g, (Q.proj (τ b (y, g))).proj = y) ∧
        (∀ y : V, (y : X) ∈ S → Q.proj (τ true (y, 1)) ≠ Q.proj (τ false (y, 1))) ∧
        (∀ b y g k, τ b (y, g * k) = op k • τ b (y, g)) ∧
        (∀ b y g, τ b (y, g) ∈ R ↔ g ∈ lineStabilizer) ∧
        ∀ (y : V) g, (y : X) ∉ S → τ false (y, g) = τ true (y, clutchingMap (z y) * g)

/-- A link `(Y, K, P)` with singular bundle data: a closed oriented 3-manifold with a link and
singular bundle data `P` on the pair that are in standard form for smooth normal coordinates of the
link and satisfy the non-integral condition. -/
structure SingularLink extends ThreeManifoldWithLink where
  bundleData : SingularBundleData Y link
  isStandard : AdditionalLemmas.IsStandardAlong (𝓡 3) bundleData.bundle bundleData.reduction
  nonIntegral : NonIntegralCondition bundleData

/-- The map `Ψ` *identifies bundle data* over the map `f : X → X'`, off the subset `x` of `X`.
The data are an `SO(3)` bundle `Q` on the doubled space of `S ⊆ X`, with a set `R` of frames as
reduction near the cover of `S`, and likewise `Q'` and `R'` for `S' ⊆ X'`.  Off `x` the map `Ψ` is
continuous, injective and equivariant and lies over `f`, and it matches the two reductions near the
frames over `S`.

The double covers are identified as well: as `Ψ` is injective, it carries the fibres over the two
sheets at a point of `S` to fibres over different sheets. -/
def _root_.AdditionalLemmas.IsBundleIdentification {X X' E E' : Type} [TopologicalSpace X]
    [TopologicalSpace X'] [TopologicalSpace E] [TopologicalSpace E'] {S : Set X} {S' : Set X'}
    {p : E → S} {p' : E' → S'} (Q : SO3Bundle (NonHausdorffDouble S p))
    (Q' : SO3Bundle (NonHausdorffDouble S' p')) (R : Set Q.E) (R' : Set Q'.E) (f : X → X')
    (x : Set X) (Ψ : Q.E → Q'.E) : Prop :=
  ContinuousOn Ψ {r | (Q.proj r).proj ∉ x} ∧ InjOn Ψ {r | (Q.proj r).proj ∉ x} ∧
    ∀ r, (Q.proj r).proj ∉ x → (Q'.proj (Ψ r)).proj = f (Q.proj r).proj ∧
      (∀ g : SO3, Ψ (op g • r) = op g • Ψ r) ∧
      ((Q.proj r).proj ∈ S → ∀ᶠ r' in 𝓝 r, Ψ r' ∈ R' ↔ r' ∈ R)

/-- Singular bundle data on a cobordism of pairs `(W, S)`, with an identification of their
restriction to the two ends with the given data `P₁` and `P₀`.

The data are those of `SingularBundleData` with a surface in place of the link: a double cover of
`S`, an `SO(3)` bundle on the doubled space of `(W, S)` that it determines, and a reduction of this
bundle to `O(2)` near the cover, of the standard form for smooth normal coordinates of `S`
(`AdditionalLemmas.IsStandardAlong`).  For a surface in a 4-manifold without boundary,
`SurfaceBundleData` states such data with the normal bundle of the surface.

The identification is a single map `Φ`.  It lies over the inclusion of the ends and is injective on
each, so the sheets over the end links are matched by the same map as the bundles.

See more: kronheimer-mrowka-unknot-detector p.50
See more: kronheimer-mrowka-unknot-detector p.51
See more: kronheimer-mrowka-unknot-detector p.49; kronheimer-mrowka-unknot-detector p.50
Convention: The bundles are topological, and reductions are compared only near the covers of the links and of the surface. -/
structure CobordismBundleData {X₁ X₀ : ThreeManifoldWithLink} (c : LinkCobordism X₁ X₀)
    (P₁ : SingularBundleData X₁.Y X₁.link) (P₀ : SingularBundleData X₀.Y X₀.link) where
  /-- The double cover of the surface. -/
  Δ : Type
  [topΔ : TopologicalSpace Δ]
  /-- The covering map. -/
  cover : Δ → c.surface
  isDoubleCover : IsDoubleCover cover
  /-- The `SO(3)` bundle on the doubled space. -/
  bundle : SO3Bundle (NonHausdorffDouble c.surface cover)
  /-- The reduction to `O(2)`, as a set of frames over an open set. -/
  reduction : Set bundle.E
  locallyTrivial_reduction : ∀ r ∈ reduction, ∃ V ∈ 𝓝 (bundle.proj r), ∃ σ : V → bundle.E,
    Continuous σ ∧ ∀ v, bundle.proj (σ v) = v ∧
      ∀ g : SO3, op g • σ v ∈ reduction ↔ g ∈ lineStabilizer
  isStandard : AdditionalLemmas.IsStandardAlong (𝓡∂ (3 + 1)) bundle reduction
  /-- The identification of the data at the two ends. -/
  Φ : P₁.bundle.E ⊕ P₀.bundle.E → bundle.E
  isIdentification_inl : AdditionalLemmas.IsBundleIdentification P₁.bundle bundle P₁.reduction reduction
    (fun y => c.incl (.inl y)) ∅ fun r => Φ (.inl r)
  isIdentification_inr : AdditionalLemmas.IsBundleIdentification P₀.bundle bundle P₀.reduction reduction
    (fun y => c.incl (.inr y)) ∅ fun r => Φ (.inr r)

attribute [instance] CobordismBundleData.topΔ

/-- A cobordism `(W, S, P)` of links with singular bundle data: a cobordism of pairs with singular
bundle data that are identified with the given data at the two ends.  It represents a morphism
`SingularLinkCobordismClass`.

See more: kronheimer-mrowka-unknot-detector p.50
See more: kronheimer-mrowka-unknot-detector p.51
See more: kronheimer-mrowka-unknot-detector p.49; kronheimer-mrowka-unknot-detector p.50 -/
structure SingularLinkCobordism (X₁ X₀ : SingularLink) extends
    LinkCobordism X₁.toThreeManifoldWithLink X₀.toThreeManifoldWithLink where
  bundleData : CobordismBundleData toLinkCobordism X₁.bundleData X₀.bundleData

section SingularLinkCobordism

variable {Z₂ Z₁ Z₀ : SingularLink}

/-- Two cobordisms with singular bundle data are *equivalent*: an orientation-preserving
diffeomorphism that respects the ends carries one surface onto the other, and off finitely many
interior points, which may lie on the surface, the bundle data are identified over it, in agreement
with the identifications at the ends. -/
def SingularLinkCobordism.Equiv (c c' : SingularLinkCobordism Z₁ Z₀) : Prop :=
  ∃ ψ : c.toOrientedCobordism.Iso c'.toOrientedCobordism,
    ψ.toDiffeomorph '' c.surface = c'.surface ∧
    ∃ x : Set c.W, x.Finite ∧ Disjoint x ((𝓡∂ (3 + 1)).boundary c.W) ∧
      ∃ Ψ, AdditionalLemmas.IsBundleIdentification c.bundleData.bundle c'.bundleData.bundle
          c.bundleData.reduction c'.bundleData.reduction ψ.toDiffeomorph x Ψ ∧
        ∀ q, Ψ (c.bundleData.Φ q) = c'.bundleData.Φ q

variable (Z₁ Z₀) in
/-- A morphism of links with singular bundle data: a cobordism with singular bundle data, up to
equivalence.

See more: kronheimer-mrowka-unknot-detector p.50
See more: kronheimer-mrowka-unknot-detector p.51
See more: kronheimer-mrowka-unknot-detector p.49; kronheimer-mrowka-unknot-detector p.50 ; kronheimer-mrowka-unknot-detector p.51 -/
def SingularLinkCobordismClass : Type 1 :=
  Quot fun c c' : SingularLinkCobordism Z₁ Z₀ => c.Equiv c'

/-- Composition: `c` is glued from `c₁` and `c₂` along their common end.  The surface of `c`
restricts to the two surfaces, and its bundle data are identified with theirs over the two pieces,
in agreement with the identifications at all the ends.

See more: kronheimer-mrowka-unknot-detector p.50
See more: kronheimer-mrowka-unknot-detector p.51
See more: kronheimer-mrowka-unknot-detector p.49 -/
def SingularLinkCobordism.IsGluing (c₁ : SingularLinkCobordism Z₂ Z₁)
    (c₂ : SingularLinkCobordism Z₁ Z₀) (c : SingularLinkCobordism Z₂ Z₀) : Prop :=
  ∃ j₁ j₂, c₁.toOrientedCobordism.IsGluing c₂.toOrientedCobordism c.toOrientedCobordism j₁ j₂ ∧
    j₁ ⁻¹' c.surface = c₁.surface ∧ j₂ ⁻¹' c.surface = c₂.surface ∧
    ∃ J₁ J₂, AdditionalLemmas.IsBundleIdentification c₁.bundleData.bundle c.bundleData.bundle
        c₁.bundleData.reduction c.bundleData.reduction j₁ ∅ J₁ ∧
      AdditionalLemmas.IsBundleIdentification c₂.bundleData.bundle c.bundleData.bundle
        c₂.bundleData.reduction c.bundleData.reduction j₂ ∅ J₂ ∧
      (∀ q, J₁ (c₁.bundleData.Φ (.inl q)) = c.bundleData.Φ (.inl q)) ∧
      (∀ q, J₂ (c₂.bundleData.Φ (.inr q)) = c.bundleData.Φ (.inr q)) ∧
      ∀ q, J₁ (c₁.bundleData.Φ (.inr q)) = J₂ (c₂.bundleData.Φ (.inl q))

/-- Identities: `c` is the product of `(Y, K, P)` with the unit interval.  Its manifold and surface
are the products, by way of `ψ`, and its bundle with the reduction is the product of that of `P`
with the interval, by way of an equivariant map `Ψ` over `ψ` that restricts to the identifications
at the two ends.

See more: kronheimer-mrowka-unknot-detector p.50
See more: kronheimer-mrowka-unknot-detector p.51
See more: kronheimer-mrowka-unknot-detector p.49 -/
def SingularLinkCobordism.IsCylinder {Z : SingularLink} (c : SingularLinkCobordism Z Z) : Prop :=
  ∃ ψ, Cobordism.IsCylinder c.toOrientedCobordism ψ ∧ ψ '' c.surface = Z.link ×ˢ univ ∧
    ∃ Ψ : c.bundleData.bundle.E → Z.bundleData.bundle.E × Icc (0 : ℝ) 1,
      Continuous Ψ ∧ Function.Injective Ψ ∧
      (∀ r, ((Z.bundleData.bundle.proj (Ψ r).1).proj, (Ψ r).2) =
        ψ (c.bundleData.bundle.proj r).proj) ∧
      (∀ (g : SO3) r, Ψ (op g • r) = (op g • (Ψ r).1, (Ψ r).2)) ∧
      (∀ r, (c.bundleData.bundle.proj r).proj ∈ c.surface →
        ∀ᶠ r' in 𝓝 r, (Ψ r').1 ∈ Z.bundleData.reduction ↔ r' ∈ c.bundleData.reduction) ∧
      (∀ q, Ψ (c.bundleData.Φ (.inl q)) = (q, ⊥)) ∧ ∀ q, Ψ (c.bundleData.Φ (.inr q)) = (q, ⊤)

end SingularLinkCobordism

/-- The subset `C` of a 3-manifold is a smooth curve whose ends lie on the link `K`: it is closed,
it is a one-manifold without ends off `K`, and each of its points on `K` is an end, where `C` leaves
`K` transversally. -/
def IsLinkLocus {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    (K C : Set Y) : Prop :=
  IsClosed C ∧
    (∀ x ∈ C \ K, ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ Y, x ∈ φ.source ∧
      ∀ y ∈ φ.source, y ∈ C ↔ φ y 1 = 0 ∧ φ y 2 = 0) ∧
    ∀ k ∈ C ∩ K, ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ Y, k ∈ φ.source ∧
      ∀ y ∈ φ.source, (y ∈ K ↔ φ y 1 = 0 ∧ φ y 2 = 0) ∧
        (y ∈ C ↔ φ y 0 = 0 ∧ φ y 2 = 0 ∧ 0 ≤ φ y 1)

/-- `C` is a curve with ends on the link `K`, and the two satisfy the non-integral condition: some
closed surface meets `K` in an odd number of points, or misses `K` and meets `C` in an odd number of
points. -/
def IsLinkCurve {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    (K C : Set Y) : Prop :=
  IsLinkLocus K C ∧
    ∃ S F, IsTransverseSurface K S F ∧
      (Odd F.card ∨ F = ∅ ∧ ∃ G, IsTransverseSurface C S G ∧ Odd G.card)

/-- A link with a curve `(Y, K, ω)`: a closed oriented 3-manifold with a link and a curve `ω` whose
ends lie on the link, subject to the non-integral condition. -/
structure LinkWithCurve extends ThreeManifoldWithLink where
  curve : Set Y
  isLinkCurve : IsLinkCurve link curve

/-- The subset `C` of a cobordism is a smooth surface between the curves `C₁` and `C₀` of the two
ends.  At finitely many points it crosses the surface `S` transversally, and its other points on `S`
form edges of `C`, along which it leaves `S` transversally. -/
def IsCobordismCurve {Y₁ Y₀ W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (3 + 1)) W] (incl : Y₁ ⊕ Y₀ → W) (S : Set W)
    (C₁ : Set Y₁) (C₀ : Set Y₀) (C : Set W) : Prop :=
  IsClosed C ∧
    (∀ x ∈ C \ S, ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ W, x ∈ φ.source ∧
      ∀ y ∈ φ.source, y ∈ C ↔ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0) ∧
    incl ⁻¹' C = Sum.inl '' C₁ ∪ Sum.inr '' C₀ ∧
    ∃ F : Finset W, ∀ x ∈ C ∩ S,
      (x ∈ F ∧ ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ W, x ∈ φ.source ∧
        ∀ y ∈ φ.source, (y ∈ S ↔ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0) ∧
          (y ∈ C ↔ (φ y).1 0 = (φ x).1 0 ∧ (φ y).1 1 = (φ x).1 1)) ∨
      (x ∉ F ∧ ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ W, x ∈ φ.source ∧
        ∀ y ∈ φ.source, (y ∈ S ↔ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0) ∧
          (y ∈ C ↔ (φ y).1 1 = 0 ∧ (φ y).1 3 = 0 ∧ 0 ≤ (φ y).1 2))

/-- A cobordism `(W, S, ω)` of links with a curve: a cobordism of pairs `(W, S)` with a surface `ω`
between the curves of the two ends. -/
structure CurveLinkCobordism (X₁ X₀ : LinkWithCurve) extends
    LinkCobordism X₁.toThreeManifoldWithLink X₀.toThreeManifoldWithLink where
  curve : Set W
  isCobordismCurve : IsCobordismCurve incl surface X₁.curve X₀.curve curve

variable {X₂ X₁ X₀ : LinkWithCurve}

/-- Two cobordisms `(W, S, ω)` are isomorphic: an isomorphism of oriented cobordisms, which respects
the ends, carries one surface `S` to the other and one `ω` to the other. -/
def CurveLinkCobordism.Equiv (c c' : CurveLinkCobordism X₁ X₀) : Prop :=
  ∃ ψ : c.toOrientedCobordism.Iso c'.toOrientedCobordism,
    ψ.toDiffeomorph '' c.surface = c'.surface ∧ ψ.toDiffeomorph '' c.curve = c'.curve

variable (X₁ X₀) in
/-- A morphism of links with a curve: a cobordism `(W, S, ω)`, up to isomorphism. -/
def CurveLinkCobordismClass : Type 1 := Quot fun c c' : CurveLinkCobordism X₁ X₀ => c.Equiv c'

/-- Composition: `c` is glued from `c₁` and `c₂` along their common end, and its surfaces `S` and
`ω` restrict to theirs. -/
def CurveLinkCobordism.IsGluing (c₁ : CurveLinkCobordism X₂ X₁) (c₂ : CurveLinkCobordism X₁ X₀)
    (c : CurveLinkCobordism X₂ X₀) : Prop :=
  ∃ j₁ j₂, c₁.toOrientedCobordism.IsGluing c₂.toOrientedCobordism c.toOrientedCobordism j₁ j₂ ∧
    j₁ ⁻¹' c.surface = c₁.surface ∧ j₂ ⁻¹' c.surface = c₂.surface ∧
    j₁ ⁻¹' c.curve = c₁.curve ∧ j₂ ⁻¹' c.curve = c₂.curve

/-- Identities: `c` is the product of `(Y, K, ω)` with the unit interval. -/
def CurveLinkCobordism.IsCylinder {X : LinkWithCurve} (c : CurveLinkCobordism X X) : Prop :=
  ∃ ψ, Cobordism.IsCylinder c.toOrientedCobordism ψ ∧ ψ '' c.surface = X.link ×ˢ univ ∧
    ψ '' c.curve = X.curve ×ˢ univ

/-- The tangent vector `v` at the point `x` is normal to the subset `L`: it does not lie in the span
of the velocities at `x` of the curves that start there and stay in `L`.  No metric is used, so for
a submanifold this says that `v` is not tangent to it. -/
def IsNormalVector {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ E H) (L : Set M) (x : M)
    (v : TangentSpace I x) : Prop :=
  v ∉ Submodule.span ℝ {w : TangentSpace I x | ∃ γ : ℝ → M, γ 0 = x ∧ γ '' Ici 0 ⊆ L ∧
    HasMFDerivWithinAt 𝓘(ℝ) I γ (Ici 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w)}

/-- A based link `(Y, K, x, v)`: a closed oriented 3-manifold with a link, a point `x` on the link
and a vector `v` normal to the link at `x`. -/
structure BasedLink extends ThreeManifoldWithLink where
  basepoint : Y
  basepoint_mem : basepoint ∈ link
  normal : TangentSpace (𝓡 3) basepoint
  isNormal : IsNormalVector (𝓡 3) link basepoint normal

/-- A morphism of based links, before passing to isomorphism classes: an oriented cobordism with
an unoriented surface cobordism between the links, a compact curve on the surface that is a
smooth one-manifold bounded by the two base points, and a smooth field of vectors normal to the
surface along the curve which restricts to the given normal vectors at the base points.

The curve is stored in two parts: `arc`, the component through the base points, and `circles`,
the union of the closed components, a closed subset of the surface that avoids the arc and the
boundary and is cut out in an adapted chart around each of its points.

See more: kronheimer-mrowka-unknot-detector p.53 -/
structure BasedLinkCobordism (X₁ X₀ : BasedLink) extends
    LinkCobordism X₁.toThreeManifoldWithLink X₀.toThreeManifoldWithLink where
  arc : Path (incl (.inl X₁.basepoint)) (incl (.inr X₀.basepoint))
  isEmbedding_arc : IsEmbedding arc
  range_arc : range arc ⊆ surface
  arc_not_mem_range_incl : ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 → arc t ∉ range incl
  normal : ∀ t, TangentSpace (𝓡∂ (3 + 1)) (arc t)
  continuous_normal : Continuous fun t => (⟨arc t, normal t⟩ : TangentBundle (𝓡∂ (3 + 1)) W)
  isNormal : ∀ t, IsNormalVector (𝓡∂ (3 + 1)) surface (arc t) (normal t)
  normal_zero : normal 0 = mfderiv (𝓡 3) (𝓡∂ (3 + 1)) incl (.inl X₁.basepoint) X₁.normal
  normal_one : normal 1 = mfderiv (𝓡 3) (𝓡∂ (3 + 1)) incl (.inr X₀.basepoint) X₀.normal
  isSmooth_arc : ∀ t, ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ W, arc t ∈ φ.source ∧
    ∀ y ∈ φ.source, (y ∈ surface ↔ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0) ∧
      (y ∈ range arc ↔ (φ y).1 1 = 0 ∧ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0)
  smooth_normal : ∃ (U : Set W) (V : ∀ x : W, TangentSpace (𝓡∂ (3 + 1)) x), IsOpen U ∧
    range arc ⊆ U ∧
    ContMDiffOn (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)).tangent ∞
      (fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ (3 + 1)) W)) U ∧
    ∀ t, V (arc t) = normal t
  circles : Set W
  isClosed_circles : IsClosed circles
  circles_subset : circles ⊆ surface
  disjoint_circles : Disjoint circles (range arc ∪ range incl)
  isSmooth_circles : ∀ x ∈ circles, ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ W,
    x ∈ φ.source ∧
    ∀ y ∈ φ.source, (y ∈ surface ↔ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0) ∧
      (y ∈ circles ↔ (φ y).1 1 = 0 ∧ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0)
  circleNormal : ∀ x : circles, TangentSpace (𝓡∂ (3 + 1)) (x : W)
  isNormal_circleNormal : ∀ x : circles,
    IsNormalVector (𝓡∂ (3 + 1)) surface (x : W) (circleNormal x)
  smooth_circleNormal : ∃ (U : Set W) (V : ∀ x : W, TangentSpace (𝓡∂ (3 + 1)) x), IsOpen U ∧
    circles ⊆ U ∧
    ContMDiffOn (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)).tangent ∞
      (fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ (3 + 1)) W)) U ∧
    ∀ x : circles, V x = circleNormal x

section BasedLinkCobordism

variable {B₂ B₁ B₀ : BasedLink}

/-- Composition: `c` is glued from `c₁` and `c₂` along their common end.  Its surface restricts to
theirs, its curve is the union of theirs, and its normal vectors are theirs. -/
def BasedLinkCobordism.IsGluing (c₁ : BasedLinkCobordism B₂ B₁) (c₂ : BasedLinkCobordism B₁ B₀)
    (c : BasedLinkCobordism B₂ B₀) : Prop :=
  ∃ j₁ j₂, c₁.toOrientedCobordism.IsGluing c₂.toOrientedCobordism c.toOrientedCobordism j₁ j₂ ∧
    j₁ ⁻¹' c.surface = c₁.surface ∧ j₂ ⁻¹' c.surface = c₂.surface ∧
    range c.arc = j₁ '' range c₁.arc ∪ j₂ '' range c₂.arc ∧
    c.circles = j₁ '' c₁.circles ∪ j₂ '' c₂.circles ∧
    (∀ (x : c₁.circles) (y : c.circles), (y : c.W) = j₁ x →
      c.circleNormal y = mfderiv (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j₁ x (c₁.circleNormal x)) ∧
    (∀ (x : c₂.circles) (y : c.circles), (y : c.W) = j₂ x →
      c.circleNormal y = mfderiv (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j₂ x (c₂.circleNormal x)) ∧
    (∀ s t, c.arc t = j₁ (c₁.arc s) →
      c.normal t = mfderiv (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j₁ (c₁.arc s) (c₁.normal s)) ∧
    ∀ s t, c.arc t = j₂ (c₂.arc s) →
      c.normal t = mfderiv (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j₂ (c₂.arc s) (c₂.normal s)

/-- Identities: `c` is the product of `(Y, K, x, v)` with the unit interval. -/
def BasedLinkCobordism.IsCylinder {B : BasedLink} (c : BasedLinkCobordism B B) : Prop :=
  ∃ ψ, Cobordism.IsCylinder c.toOrientedCobordism ψ ∧ ψ '' c.surface = B.link ×ˢ univ ∧
    ψ '' range c.arc = {B.basepoint} ×ˢ univ ∧ c.circles = ∅ ∧
    ∀ t, mfderiv (𝓡∂ (3 + 1)) ((𝓡 3).prod (𝓡∂ 1)) ψ (c.arc t) (c.normal t) =
      ((B.normal, 0) : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1))

end BasedLinkCobordism

/-- The map `d` embeds the plane in `Y` as a disc through the base point that meets the link there
only, transversally, and whose real axis starts in the direction of the given normal vector. -/
def IsNaturalDisc (X : BasedLink) (d : ℂ → X.Y) : Prop :=
  Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ d ∧ d 0 = X.basepoint ∧ d ⁻¹' X.link = {0} ∧
    mfderiv 𝓘(ℝ, ℂ) (𝓡 3) d 0 (1 : ℂ) = X.normal ∧
    ∀ z : ℂ, z ≠ 0 → IsNormalVector (𝓡 3) X.link X.basepoint (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) d 0 z)

/-- The map `D : C × ℂ → W` embeds in `W` a bundle of planes over `C`, with the plane over `x`
parametrised by `D (x, ·)`: distinct planes are disjoint, the point of `C` under a point of the
image depends continuously on it, and near each point of `C` the map is an embedding once some of
the planes are reflected in their real axes.  So the real axes form a product, while a plane may
come back reflected after it has run round a closed curve in `C`. -/
def IsPlaneBundle {C W : Type} [TopologicalSpace C] [TopologicalSpace W] (D : C × ℂ → W) : Prop :=
  (∃ π : range D → C, Continuous π ∧ ∀ p, π ⟨D p, mem_range_self p⟩ = p.1) ∧
    ∀ x : C, ∃ U ∈ 𝓝 x, ∃ E : U × ℂ → W, IsEmbedding E ∧ ∀ y : U,
      (∀ z, E (y, z) = D (y, z)) ∨ ∀ z, E (y, z) = D (y, starRingEnd ℂ z)

/-- The choices behind the functor `♮` from based links to links with a curve: for each based link
a disc `disc X` normal to the link at the base point, whose real axis starts in the direction of
the given normal vector, and for each cobordism of based links a tube of discs normal to the
surface along the curve, whose real axes start in the direction of the normal field and which ends
in the discs chosen for the two links.  The unit circles of the discs form what `♮` adds to the
link and to the surface, and the radii `[0, 1]` of the discs form the new curve `ω`.

Along the component `c.arc` of the curve the tube is a product.  Along the closed components
`c.circles` it is a bundle of discs that need not be a product (`IsPlaneBundle`), as the surface
may be a Möbius band near them.

Such choices exist (`AdditionalLemmas.exists_naturalData`), and only they are recorded.
That `♮` does not depend on them up to isomorphism, and that it
respects identities and composition, is not part of the structure.

See more: kronheimer-mrowka-unknot-detector p.53
See more: kronheimer-mrowka-unknot-detector p.54 -/
structure NaturalData where
  disc : ∀ X : BasedLink, ℂ → X.Y
  isNaturalDisc : ∀ X, IsNaturalDisc X (disc X)
  isSmoothLink : ∀ X, IsSmoothLink (X.link ∪ disc X '' Metric.sphere 0 1)
  isLinkCurve : ∀ X, IsLinkCurve (X.link ∪ disc X '' Metric.sphere 0 1)
    (disc X '' (Complex.ofReal '' Icc 0 1))
  tube : ∀ {X₁ X₀} (c : BasedLinkCobordism X₁ X₀), unitInterval × ℂ → c.W
  isTube : ∀ {X₁ X₀} (c : BasedLinkCobordism X₁ X₀), IsEmbedding (tube c) ∧
    (∀ t, tube c (t, 0) = c.arc t) ∧ (∀ t, (fun z => tube c (t, z)) ⁻¹' c.surface = {0}) ∧
    (∀ t, mfderiv 𝓘(ℝ, ℂ) (𝓡∂ (3 + 1)) (fun z => tube c (t, z)) 0 (1 : ℂ) = c.normal t) ∧
    (∀ t, ∀ z : ℂ, z ≠ 0 → IsNormalVector (𝓡∂ (3 + 1)) c.surface (c.arc t)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ (3 + 1)) (fun z => tube c (t, z)) 0 z)) ∧
    tube c '' ({0} ×ˢ Metric.sphere 0 1) = c.incl '' (Sum.inl '' (disc X₁ '' Metric.sphere 0 1)) ∧
    tube c '' ({0} ×ˢ (Complex.ofReal '' Icc 0 1)) =
      c.incl '' (Sum.inl '' (disc X₁ '' (Complex.ofReal '' Icc 0 1))) ∧
    tube c '' ({1} ×ˢ Metric.sphere 0 1) = c.incl '' (Sum.inr '' (disc X₀ '' Metric.sphere 0 1)) ∧
    tube c '' ({1} ×ˢ (Complex.ofReal '' Icc 0 1)) =
      c.incl '' (Sum.inr '' (disc X₀ '' (Complex.ofReal '' Icc 0 1)))
  circleTube : ∀ {X₁ X₀} (c : BasedLinkCobordism X₁ X₀), c.circles × ℂ → c.W
  isCircleTube : ∀ {X₁ X₀} (c : BasedLinkCobordism X₁ X₀), IsPlaneBundle (circleTube c) ∧
    (∀ x : c.circles, circleTube c (x, 0) = x) ∧
    (∀ x, (fun z => circleTube c (x, z)) ⁻¹' c.surface = {0}) ∧
    (∀ x, mfderiv 𝓘(ℝ, ℂ) (𝓡∂ (3 + 1)) (fun z => circleTube c (x, z)) 0 (1 : ℂ) =
      c.circleNormal x) ∧
    (∀ x : c.circles, ∀ z : ℂ, z ≠ 0 → IsNormalVector (𝓡∂ (3 + 1)) c.surface (x : c.W)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ (3 + 1)) (fun z => circleTube c (x, z)) 0 z)) ∧
    Disjoint (range (circleTube c)) (range (tube c) ∪ range c.incl)
  isSmoothSubmanifold : ∀ {X₁ X₀} (c : BasedLinkCobordism X₁ X₀),
    IsSmoothSubmanifold (𝓡∂ (3 + 1)) (c.surface ∪ (tube c '' (univ ×ˢ Metric.sphere 0 1) ∪
      circleTube c '' (univ ×ˢ Metric.sphere 0 1)))
  preimage_incl : ∀ {X₁ X₀} (c : BasedLinkCobordism X₁ X₀),
    c.incl ⁻¹' (c.surface ∪ (tube c '' (univ ×ˢ Metric.sphere 0 1) ∪
      circleTube c '' (univ ×ˢ Metric.sphere 0 1))) =
      Sum.inl '' (X₁.link ∪ disc X₁ '' Metric.sphere 0 1) ∪
        Sum.inr '' (X₀.link ∪ disc X₀ '' Metric.sphere 0 1)
  isCobordismCurve : ∀ {X₁ X₀} (c : BasedLinkCobordism X₁ X₀),
    IsCobordismCurve c.incl (c.surface ∪ (tube c '' (univ ×ˢ Metric.sphere 0 1) ∪
        circleTube c '' (univ ×ˢ Metric.sphere 0 1)))
      (disc X₁ '' (Complex.ofReal '' Icc 0 1)) (disc X₀ '' (Complex.ofReal '' Icc 0 1))
      (tube c '' (univ ×ˢ (Complex.ofReal '' Icc 0 1)) ∪
        circleTube c '' (univ ×ˢ (Complex.ofReal '' Icc 0 1)))

/-- The functor `♮` on objects: the unit circle of the chosen disc is added to the link, and the
radius `[0, 1]` of the disc is the curve `ω`. -/
def NaturalData.obj (F : NaturalData) (X : BasedLink) : LinkWithCurve :=
  ⟨⟨X.toOrientedThreeManifold, _, F.isSmoothLink X⟩, _, F.isLinkCurve X⟩

/-- The functor `♮` on cobordisms: the unit circles of the chosen tubes are added to the surface,
and the radii `[0, 1]` of the tubes form the surface `ω`. -/
def NaturalData.map (F : NaturalData) {X₁ X₀ : BasedLink} (c : BasedLinkCobordism X₁ X₀) :
    CurveLinkCobordism (F.obj X₁) (F.obj X₀) :=
  ⟨⟨c.toOrientedCobordism, _, F.isSmoothSubmanifold c, F.preimage_incl c⟩, _, F.isCobordismCurve c⟩

/-- Instanton homology of links with singular bundle data, as a list of given data: for each link
the critical points, their orientations and the trajectories from which a Floer complex is made, and
for each cobordism the points from which a chain map is made.  On homology the map of a cobordism
depends on its equivalence class only and respects composition and identities, always up to sign.

In the source the critical points are those of the Chern–Simons functional, and the trajectories and
points are instantons.  Here nothing ties the data to connections. -/
structure SingularFloerData where
  Cr : SingularLink → Type
  [decEq : ∀ X, DecidableEq (Cr X)]
  Λ : ∀ X, Cr X → Type
  [neg : ∀ X β, InvolutiveNeg (Λ X β)]
  M : SingularLink → Type
  [fintype : ∀ X, Fintype (M X)]
  B : SingularLink → Type
  [top : ∀ X, TopologicalSpace (B X)]
  floer : ∀ X, FloerData (Λ X) (M X) (B X)
  Pts : ∀ {X₁ X₀}, SingularLinkCobordism X₁ X₀ → Type
  [ptsFintype : ∀ {X₁ X₀} (c : SingularLinkCobordism X₁ X₀), Fintype (Pts c)]
  m : ∀ {X₁ X₀} (c : SingularLinkCobordism X₁ X₀),
    Cobordism.CobordismMap (floer X₁) (floer X₀) (Pts c)
  /-- Equivalent cobordisms induce the same map on homology up to sign. -/
  map_equiv : ∀ {X₁ X₀} (c c' : SingularLinkCobordism X₁ X₀), c.Equiv c' →
    signRel (AddCommGrpCat.ofHom (m c).homologyMap) (AddCommGrpCat.ofHom (m c').homologyMap)
  /-- A glued cobordism induces the composite up to sign. -/
  map_gluing : ∀ {X₂ X₁ X₀} (c₁ : SingularLinkCobordism X₂ X₁)
    (c₂ : SingularLinkCobordism X₁ X₀) (c : SingularLinkCobordism X₂ X₀), c₁.IsGluing c₂ c →
    signRel (AddCommGrpCat.ofHom (m c).homologyMap)
      (AddCommGrpCat.ofHom (m c₁).homologyMap ≫ AddCommGrpCat.ofHom (m c₂).homologyMap)
  /-- A cylinder induces the identity up to sign. -/
  map_cylinder : ∀ {X} (c : SingularLinkCobordism X X), c.IsCylinder →
    signRel (AddCommGrpCat.ofHom (m c).homologyMap) (𝟙 _)

attribute [instance] SingularFloerData.decEq SingularFloerData.neg SingularFloerData.fintype
  SingularFloerData.top SingularFloerData.ptsFintype

/-- The section `σ` of the `SO(3)` bundle `Q`, defined off the curve `C` and the link `A`, twists
round `C`: on no small circle round `C` does it extend to a section over the disc that the circle
bounds. -/
def IsTwistingSection {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] (D : Type)
    [TopologicalSpace D] (π : Z → X) (Q : SO3Bundle Z) (C A : Set X) (σ : X → Q.E) : Prop :=
  ContinuousOn σ (C ∪ A)ᶜ ∧ (∀ x ∉ C ∪ A, π (Q.proj (σ x)) = x) ∧
    ∀ e : OpenPartialHomeomorph (D × ℂ) X, (∀ q ∈ e.source, e q ∈ C ↔ q.2 = 0) →
      Disjoint e.target A → ∀ t, (∀ z : ℂ, ‖z‖ ≤ 1 → (t, z) ∈ e.source) → ¬ ∃ s : ℂ → Q.E,
        ContinuousOn s (Metric.closedBall 0 1) ∧ (∀ z, ‖z‖ ≤ 1 → π (Q.proj (s z)) = e (t, z)) ∧
          ∀ z, ‖z‖ = 1 → s z = σ (e (t, z))

/-- The functor that instanton homology `I` gives on links with a curve `(Y, K, ω)`.  Each of them
has singular bundle data with a section that twists round `ω`, and the value is the homology of `I`
for these data.  The map of a cobordism `(W, S, ω)` is, up to sign, the one that `I` gives for every
choice of bundle data on `(W, S)` with a section that twists round `ω` and agrees with those at the
ends.  Up to sign the maps depend on isomorphism classes only and respect composition and
identities. -/
structure SingularInstantonFunctorW (I : SingularFloerData) where
  bundleData : ∀ X : LinkWithCurve, SingularBundleData X.Y X.link
  isStandard : ∀ X, AdditionalLemmas.IsStandardAlong (𝓡 3) (bundleData X).bundle (bundleData X).reduction
  nonIntegral : ∀ X, NonIntegralCondition (bundleData X)
  twistingSection : ∀ X : LinkWithCurve, X.Y → (bundleData X).bundle.E
  isTwisting : ∀ X, IsTwistingSection ℝ NonHausdorffDouble.proj (bundleData X).bundle X.curve
    X.link (twistingSection X)
  map : ∀ {X₁ X₀} (_ : CurveLinkCobordism X₁ X₀),
    InstantonFloerHomology (I.floer ⟨X₁.1, bundleData X₁, isStandard X₁, nonIntegral X₁⟩) →+
      InstantonFloerHomology (I.floer ⟨X₀.1, bundleData X₀, isStandard X₀, nonIntegral X₀⟩)
  map_eq : ∀ {X₁ X₀} (c : CurveLinkCobordism X₁ X₀)
    (P : CobordismBundleData c.toLinkCobordism (bundleData X₁) (bundleData X₀))
    (σ : c.W → P.bundle.E),
    IsTwistingSection (EuclideanHalfSpace 2) NonHausdorffDouble.proj P.bundle c.curve c.surface σ →
    (∀ y, y ∉ X₁.curve ∪ X₁.link →
      P.Φ (.inl (twistingSection X₁ y)) = σ (c.incl (.inl y))) →
    (∀ y, y ∉ X₀.curve ∪ X₀.link →
      P.Φ (.inr (twistingSection X₀ y)) = σ (c.incl (.inr y))) →
    signRel (AddCommGrpCat.ofHom (map c))
      (AddCommGrpCat.ofHom (I.m ⟨c.toLinkCobordism, P⟩).homologyMap)
  map_equiv : ∀ {X₁ X₀} (c c' : CurveLinkCobordism X₁ X₀), c.Equiv c' →
    signRel (AddCommGrpCat.ofHom (map c)) (AddCommGrpCat.ofHom (map c'))
  map_gluing : ∀ {X₂ X₁ X₀} (c₁ : CurveLinkCobordism X₂ X₁) (c₂ : CurveLinkCobordism X₁ X₀)
    (c : CurveLinkCobordism X₂ X₀), c₁.IsGluing c₂ c → signRel (AddCommGrpCat.ofHom (map c))
      (AddCommGrpCat.ofHom (map c₁) ≫ AddCommGrpCat.ofHom (map c₂))
  map_cylinder : ∀ {X} (c : CurveLinkCobordism X X), c.IsCylinder →
    signRel (AddCommGrpCat.ofHom (map c)) (𝟙 _)

variable {I : SingularFloerData}

/-- The value at `(Y, K, ω)`, as a group in which homomorphisms are taken up to sign. -/
def SingularInstantonFunctorW.obj (J : SingularInstantonFunctorW I) (X : LinkWithCurve) : PGroup :=
  ⟨AddCommGrpCat.of (InstantonFloerHomology
    (I.floer ⟨X.1, J.bundleData X, J.isStandard X, J.nonIntegral X⟩))⟩

/-- The map of an isomorphism class of cobordisms `(W, S, ω)`, up to sign. -/
def SingularInstantonFunctorW.classMap (J : SingularInstantonFunctorW I) :
    CurveLinkCobordismClass X₁ X₀ → (J.obj X₁ ⟶ J.obj X₀) :=
  Quot.lift (fun c => (Quotient.functor signRel).map (AddCommGrpCat.ofHom (J.map c)))
    fun c c' h => CategoryTheory.Quotient.sound _ (J.map_equiv c c' h)

/-- The reduced instanton homology `I♮` of a based link: the value at the link with a curve that the
functor `♮` makes of it. -/
def SingularInstantonFunctorW.naturalObj (J : SingularInstantonFunctorW I) (F : NaturalData)
    (X : BasedLink) : PGroup :=
  J.obj (F.obj X)

/-- The map that a cobordism of based links induces on the reduced groups `I♮`, up to sign. -/
def SingularInstantonFunctorW.naturalMap (J : SingularInstantonFunctorW I) (F : NaturalData)
    {X₁ X₀ : BasedLink} (c : BasedLinkCobordism X₁ X₀) :
    J.naturalObj F X₁ ⟶ J.naturalObj F X₀ :=
  (Quotient.functor signRel).map (AddCommGrpCat.ofHom (J.map (F.map c)))

/-- A marked link: a closed oriented 3-manifold with a link, a point off the link, a two-plane in
the tangent space at this point and a vector in the plane other than zero. -/
structure MarkedLink extends ThreeManifoldWithLink where
  point : Y
  point_not_mem : point ∉ link
  plane : Submodule ℝ (TangentSpace (𝓡 3) point)
  finrank_plane : Module.finrank ℝ plane = 2
  vector : TangentSpace (𝓡 3) point
  vector_mem : vector ∈ plane
  vector_ne_zero : vector ≠ 0

/-- A morphism of marked links, before passing to isomorphism classes, patterned on
`BasedLinkCobordism`: an oriented cobordism with an unoriented surface cobordism between the links,
a compact smooth one-manifold off the surface that is bounded by the two marked points, and along
it a smooth field of two-planes with a smooth field of vectors in them.  The planes are transverse
to the one-manifold, the vectors are not zero, and at the marked points both restrict to the given
plane and vector.

See more: standard textbooks -/
structure MarkedLinkCobordism (X₁ X₀ : MarkedLink) extends
    LinkCobordism X₁.toThreeManifoldWithLink X₀.toThreeManifoldWithLink where
  /-- The arc that joins the marked points, and any closed curves. -/
  curve : Set W
  isClosed_curve : IsClosed curve
  disjoint_curve : Disjoint curve surface
  preimage_curve : incl ⁻¹' curve = {Sum.inl X₁.point, Sum.inr X₀.point}
  isSmooth_curve : ∀ x ∈ curve, ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ W, x ∈ φ.source ∧
    ∀ y ∈ φ.source, y ∈ curve ↔ (φ y).1 1 = 0 ∧ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0
  plane : ∀ x : curve, Submodule ℝ (TangentSpace (𝓡∂ (3 + 1)) (x : W))
  finrank_plane : ∀ x, Module.finrank ℝ (plane x) = 2
  isTransverse : ∀ x, ∀ w ∈ plane x, w ≠ 0 → IsNormalVector (𝓡∂ (3 + 1)) curve (x : W) w
  vector : ∀ x : curve, TangentSpace (𝓡∂ (3 + 1)) (x : W)
  vector_ne_zero : ∀ x, vector x ≠ 0
  isSmooth_plane : ∀ x : curve, ∃ (U : Set W) (V : Fin 2 → ∀ y : W, TangentSpace (𝓡∂ (3 + 1)) y),
    IsOpen U ∧ (x : W) ∈ U ∧
    (∀ i, ContMDiffOn (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)).tangent ∞
      (fun y => (⟨y, V i y⟩ : TangentBundle (𝓡∂ (3 + 1)) W)) U) ∧
    ∀ y : curve, (y : W) ∈ U →
      V 0 y = vector y ∧ Submodule.span ℝ (range fun i => V i (y : W)) = plane y
  plane_inl : ∀ h w, w ∈ plane ⟨incl (.inl X₁.point), h⟩ ↔
    ∃ u ∈ X₁.plane, mfderiv (𝓡 3) (𝓡∂ (3 + 1)) incl (.inl X₁.point) u = w
  plane_inr : ∀ h w, w ∈ plane ⟨incl (.inr X₀.point), h⟩ ↔
    ∃ u ∈ X₀.plane, mfderiv (𝓡 3) (𝓡∂ (3 + 1)) incl (.inr X₀.point) u = w
  vector_inl : ∀ h, vector ⟨incl (.inl X₁.point), h⟩ =
    mfderiv (𝓡 3) (𝓡∂ (3 + 1)) incl (.inl X₁.point) X₁.vector
  vector_inr : ∀ h, vector ⟨incl (.inr X₀.point), h⟩ =
    mfderiv (𝓡 3) (𝓡∂ (3 + 1)) incl (.inr X₀.point) X₀.vector

section MarkedLinkCobordism

variable {M₂ M₁ M₀ : MarkedLink}

/-- Composition: `c` is glued from `c₁` and `c₂` along their common end.  Its surface and its
one-manifold restrict to theirs, and its planes and vectors are theirs. -/
def MarkedLinkCobordism.IsGluing (c₁ : MarkedLinkCobordism M₂ M₁)
    (c₂ : MarkedLinkCobordism M₁ M₀) (c : MarkedLinkCobordism M₂ M₀) : Prop :=
  ∃ j₁ j₂, c₁.toOrientedCobordism.IsGluing c₂.toOrientedCobordism c.toOrientedCobordism j₁ j₂ ∧
    j₁ ⁻¹' c.surface = c₁.surface ∧ j₂ ⁻¹' c.surface = c₂.surface ∧
    j₁ ⁻¹' c.curve = c₁.curve ∧ j₂ ⁻¹' c.curve = c₂.curve ∧
    (∀ (x : c₁.curve) (y : c.curve), (y : c.W) = j₁ x →
      c.vector y = mfderiv (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j₁ x (c₁.vector x) ∧
        ∀ w, w ∈ c.plane y ↔ ∃ u ∈ c₁.plane x, mfderiv (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j₁ x u = w) ∧
    ∀ (x : c₂.curve) (y : c.curve), (y : c.W) = j₂ x →
      c.vector y = mfderiv (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j₂ x (c₂.vector x) ∧
        ∀ w, w ∈ c.plane y ↔ ∃ u ∈ c₂.plane x, mfderiv (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) j₂ x u = w

/-- Identities: `c` is the product of the marked link `M` with the unit interval. -/
def MarkedLinkCobordism.IsCylinder {M : MarkedLink} (c : MarkedLinkCobordism M M) : Prop :=
  ∃ ψ, Cobordism.IsCylinder c.toOrientedCobordism ψ ∧ ψ '' c.surface = M.link ×ˢ univ ∧
    ψ '' c.curve = {M.point} ×ˢ univ ∧
    ∀ x : c.curve, mfderiv (𝓡∂ (3 + 1)) ((𝓡 3).prod (𝓡∂ 1)) ψ x (c.vector x) =
        ((M.vector, 0) : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)) ∧
      ∀ w, w ∈ c.plane x ↔ ∃ u ∈ M.plane, mfderiv (𝓡∂ (3 + 1)) ((𝓡 3).prod (𝓡∂ 1)) ψ x w =
        ((u, 0) : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1))

end MarkedLinkCobordism

/-- An oriented link in `ℝ³`: a link with a continuous field of unit tangent vectors, which point in
the direction of the orientation. -/
structure OrientedClassicalLink where
  link : Set (EuclideanSpace ℝ (Fin 3))
  isSmoothLink : IsSmoothLink link
  tangent : link → EuclideanSpace ℝ (Fin 3)
  continuous_tangent : Continuous tangent
  norm_tangent : ∀ x, ‖tangent x‖ = 1
  isTangent : ∀ x : link, ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3), γ 0 = x ∧ range γ ⊆ link ∧
    HasDerivAt γ (tangent x) 0

/-- A subset `S` of `[0, 1] × ℝ³` is a smooth cobordism from `K₁` to `K₀`: a compact surface,
smoothly and properly embedded, that is the product with `K₁` near the bottom and the product with
`K₀` near the top.  It need not be orientable or connected. -/
def IsSmoothSurfaceCobordism (K₁ K₀ : Set (EuclideanSpace ℝ (Fin 3)))
    (S : Set (unitInterval × EuclideanSpace ℝ (Fin 3))) : Prop :=
  IsCompact S ∧ IsSmoothSubmanifold (𝓡∂ (3 + 1)) (Manifold.ProdOverHalfSpace.toProd ⁻¹' S :
      Set (OrientedCylinder.Space 3 (EuclideanSpace ℝ (Fin 3)))) ∧
    (∀ᶠ t in 𝓝 (0 : unitInterval), {y | (t, y) ∈ S} = K₁) ∧
    ∀ᶠ t in 𝓝 (1 : unitInterval), {y | (t, y) ∈ S} = K₀

/-- The surface `S` is the cobordism `S₁` from `K₂` to `K₁` followed by the cobordism `S₂` from `K₁`
to `K₀`: smooth changes `f₁` and `f₂` of the time, with positive derivatives, carry them to the
parts of `S` before and after some time `a = f₁ 1 = f₂ 0`. -/
def IsSurfaceGluing (K₂ K₁ K₀ : Set (EuclideanSpace ℝ (Fin 3)))
    (S₁ S₂ S : Set (unitInterval × EuclideanSpace ℝ (Fin 3))) : Prop :=
  IsSmoothSurfaceCobordism K₂ K₁ S₁ ∧ IsSmoothSurfaceCobordism K₁ K₀ S₂ ∧ ∃ f₁ f₂ : ℝ → ℝ,
    ContDiff ℝ ∞ f₁ ∧ ContDiff ℝ ∞ f₂ ∧ (∀ t, 0 < deriv f₁ t ∧ 0 < deriv f₂ t) ∧
      f₁ 0 = 0 ∧ f₁ 1 = f₂ 0 ∧ f₂ 1 = 1 ∧ ∀ p, p ∈ S ↔ ∃ q, q.2 = p.2 ∧
        (q ∈ S₁ ∧ f₁ q.1 = p.1 ∨ q ∈ S₂ ∧ f₂ q.1 = p.1)

/-- A regluing along two tori.  The maps `c` and `c'` are collars of two tori in `Y` and of two in
`Y'`.  Off the tori `Φ` is a homeomorphism; near them it keeps the negative side of each collar and
exchanges the two positive sides.  The link `K` misses the collars and is carried to `K'`.  The
curve `C` crosses both tori over the same odd number of points and is carried to `C'`.

Orientations do not enter, and `Φ` need not be smooth.  So a part of `Y` may be glued back by a
reflection, which Floer's excision does not allow.  The excision of oriented three-manifolds is
`FarTopology.Excision.TorusExcision`, and each such excision is a regluing of the present kind. -/
def IsFloerExcision {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
    (K C : Set Y) (K' C' : Set Y') (c : Fin 2 → (Circle × Circle) × ℝ → Y)
    (c' : Fin 2 → (Circle × Circle) × ℝ → Y') (Φ : Y → Y') : Prop :=
  IsLinkLocus K C ∧ IsLinkLocus K' C' ∧
    (∀ i, IsOpenEmbedding (c i) ∧ IsOpenEmbedding (c' i) ∧ c i ⁻¹' K = ∅) ∧
    Disjoint (range (c 0)) (range (c 1)) ∧ Disjoint (range (c' 0)) (range (c' 1)) ∧
    IsOpenEmbedding ((⋃ i, range fun p => c i (p, 0))ᶜ.domRestrict Φ) ∧
    Φ '' (⋃ i, range fun p => c i (p, 0))ᶜ = (⋃ i, range fun p => c' i (p, 0))ᶜ ∧
    (∀ i p s, s < 0 → Φ (c i (p, s)) = c' i (p, s)) ∧
    (∀ i p s, 0 < s → Φ (c i (p, s)) = c' i.rev (p, s)) ∧ K' = Φ '' K ∧
    (∀ y ∉ ⋃ i, range fun p => c i (p, 0), Φ y ∈ C' ↔ y ∈ C) ∧
    ∃ F : Finset (Circle × Circle), Odd F.card ∧
      ∀ i, c i ⁻¹' C = (F : Set _) ×ˢ univ ∧ c' i ⁻¹' C' = (F : Set _) ×ˢ univ

end InstantonFloer
