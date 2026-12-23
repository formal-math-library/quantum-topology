import Canon.AlgebraicTopology.InstantonFloer.Singular.Category
import Canon.InstantonFloer.Meridian

open Set Topology CategoryTheory
open scoped Manifold ContDiff

namespace InstantonFloer

/-- The meridian `L = d(S¹)` of `K` at the basepoint, for a meridional disc `d` (`IsNaturalDisc`).
The source takes `L` to be the boundary circle of a small meridional disc at the basepoint
(p. 53); `d` is not bound here, so `L` is that circle only for a disc with
`IsNaturalDisc X d`, as `NaturalData.disc X` (the disc that `NaturalData.obj` uses); every
statement about `L` as a meridian carries that hypothesis.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §4.3, unnumbered, prose.
Catalogue: qt-con-k-k-l-the-meridional-circle-construction-at-a-basepoint. -/
def BasedLink.meridian (X : BasedLink) (d : ℂ → X.Y) : Set X.Y := d '' Metric.sphere 0 1

/-- `K♮ = K ⊔ L`, the link with the meridian added.
The union is disjoint and a smooth link, as the source requires (p. 53), only for a meridional
disc: `d` is not bound here; with `IsNaturalDisc X d` the meridian misses `K`, and for
`d = NaturalData.disc X` the union is a smooth link (the field `NaturalData.isSmoothLink`).
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §4.3, unnumbered, prose.
Catalogue: qt-con-k-k-l-the-meridional-circle-construction-at-a-basepoint. -/
def BasedLink.naturalLink (X : BasedLink) (d : ℂ → X.Y) : Set X.Y := X.link ∪ X.meridian d

/-- The arc `ω = d([0, 1])`, a radius of the disc from `x ∈ K` to `L`, with tangent `v` at `x`.
The source's description of this arc (p. 53) is read through `IsNaturalDisc X d`
(`d 0 = x`, `∂_{Re} d(0) = v`), as for `NaturalData.disc X`; `d` is not bound here.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §4.3, unnumbered, prose.
Catalogue: qt-con-k-k-l-the-meridional-circle-construction-at-a-basepoint. -/
def BasedLink.naturalArc (X : BasedLink) (d : ℂ → X.Y) : Set X.Y :=
  d '' (Complex.ofReal '' Icc 0 1)

/-- A based link `(Y, K, x, v)`, an object of `link*`, with an orientation of `K`.  The orientation
is the choice of the *positive* tangent vectors at each point of `K`: the positive multiples of one
nonzero tangent vector, which can be chosen at all points so as to depend continuously on them.

See more: kronheimer-mrowka-unknot-detector p.59
See more: kronheimer-mrowka-unknot-detector p.56
See more: kronheimer-mrowka-unknot-detector p.59 -/
structure OrientedBasedLink extends BasedLink where
  /-- The positive tangent vectors of `K`. -/
  positive : ∀ y : link, Set (TangentSpace (𝓡 3) (y : Y))
  exists_tangent : ∃ τ : ∀ y : link, TangentSpace (𝓡 3) (y : Y),
    (Continuous fun y : link => (⟨y, τ y⟩ : TangentBundle (𝓡 3) Y)) ∧
      (∀ y, τ y ≠ 0 ∧ ∃ γ : ℝ → Y, γ 0 = y ∧ range γ ⊆ link ∧
        HasMFDerivAt 𝓘(ℝ) (𝓡 3) γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (τ y))) ∧
      ∀ y, positive y = (fun c : ℝ => c • τ y) '' Ioi 0

variable {I : SingularFloerData}

/-- `I^♮(Y, K, x, v) = I^ω(Y, K♮)`, the group (`naturalObj` is its image in `p-group`).
The group is relative to the free inputs I, J, F. The source fixes I, J as the §3 singular
instanton Floer data of (Y, K♮, P). Any value stated for it (Proposition 4.1) carries a
hypothesis tying I, J to that.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §4.3, unnumbered, prose.
Catalogue: qt-def-i-y-k-x-v-the-reduced-singular-instanton-invariant-of-a-base. -/
def reducedInstantonHomology (J : SingularInstantonFunctorW I) (F : NaturalData)
    (X : BasedLink) : AddCommGrpCat :=
  AddCommGrpCat.of (InstantonFloerHomology
    (I.floer ⟨(F.obj X).1, J.bundleData (F.obj X), J.isStandard (F.obj X),
      J.nonIntegral (F.obj X)⟩))

/-- `I♯(Y, K) = I♮(Y, K ⊔ U)` for a ball `B` away from the parametrised link `K`: `U` is the
unknotted circle of the ball, with its basepoint `B (1/4, 0, 0)` and normal vector `B.normal`.
The link `K♯` with its arc is `SingularInstanton.HopfBall.arcLink B` when `F` takes the standard
meridian disc of `U`.  The group is relative to the inputs `I`, `J` and `F`.
These inputs are abstract data that need not come from metrics and connections, so this is not yet
the singular instanton homology of `(Y, K♯)`; for links in the 3-sphere that group is
`SingularInstanton.unreducedHomology`.  That `K ⊔ U` is a smooth link (`hL`) and that `B.normal` is
normal to it (`hv`) are hypotheses, though both are facts about the ball.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §4.3, unnumbered, prose.
Catalogue: qt-def-i-y-k-the-unreduced-singular-instanton-invariant. -/
noncomputable def unreducedInstantonHomology (J : SingularInstantonFunctorW I) (F : NaturalData)
    (Y : OrientedThreeManifold) {n : ℕ} {K : Knot.Link (𝓡 3) Y.Y n}
    (B : SingularInstanton.HopfBall K) (hL : IsSmoothLink B.link.carrier)
    (hv : IsNormalVector (𝓡 3) B.link.carrier (B.link (Fin.last n) 0) B.normal) : AddCommGrpCat :=
  reducedInstantonHomology J F
    ⟨⟨Y, _, hL⟩, _, Set.mem_iUnion_of_mem (Fin.last n) ⟨0, rfl⟩, _, hv⟩

/-- The standard cobordism `(Z, F) : (Y, K) → (Y, K♮)`: `Z ≅ Y × [0, 1]`, `F` the product surface
off a 4-ball `B` in which it is an annulus (the 1-handle), and an embedded disc `ω_Z` whose
boundary circle lies in `ω ∪ F` and contains `ω`; `(Z, F, ω_Z)` is a `wink` triple from `∅` to `ω`
(`IsCobordismCurve`: `ω_Z ∩ ∂Z = ω`, and `ω_Z` meets `F` only along boundary arcs or transversely).
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §4.4, unnumbered, prose.
Catalogue: qt-con-standard-cobordism-z-f-y-k-y-k. -/
structure StandardCobordism (F : NaturalData) (X : BasedLink) extends
    LinkCobordism X.toThreeManifoldWithLink (F.obj X).toThreeManifoldWithLink where
  /-- The product structure `Z ≅ Y × [0, 1]`. -/
  cyl : W ≃ₘ⟮𝓡∂ (3 + 1), (𝓡 3).prod (𝓡∂ 1)⟯ X.Y × Icc (0 : ℝ) 1
  isCylinder : Cobordism.IsCylinder toOrientedCobordism cyl
  /-- The 4-ball `B` of the 1-handle. -/
  handle : Set W
  isBall : Nonempty (handle ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
  image_surface_diff : cyl '' (surface \ handle) = X.link ×ˢ univ \ cyl '' handle
  isAnnulus : Nonempty ((surface ∩ handle : Set W) ≃ₜ Circle × unitInterval)
  /-- The disc `ω_Z`. -/
  disc : Metric.closedBall (0 : ℂ) 1 → W
  isEmbedding_disc : IsEmbedding disc
  disc_boundary : disc '' {z | ‖(z : ℂ)‖ = 1} ⊆ incl '' (Sum.inr '' (F.obj X).curve) ∪ surface
  curve_subset : incl '' (Sum.inr '' (F.obj X).curve) ⊆ disc '' {z | ‖(z : ℂ)‖ = 1}
  isCobordismCurve : IsCobordismCurve incl surface ∅ (F.obj X).curve (range disc)

/-- A system of auxiliary data and I-orientations from which `blink^` is formed: for each object
of `blink` nonempty types of metrics, perturbations and basepoints, so that every object of `blink`
underlies one of `blink^`, and for each morphism the two I-orientations `±o` between given
basepoints, with their composition along gluings and the orientations of cylinders.

The system is axiomatised: it is not built from Riemannian metrics, holonomy perturbations,
connections or determinant lines.  Any nonempty types will do, with the signs `±1` for the
I-orientations; these do not depend on the metrics and perturbations, and no equivalence of
morphisms of `blink` acts on them.  For a link with an arc in the 3-sphere the auxiliary data are
`SingularInstanton.AuxData`, and the two I-orientations of a cobordism of such links are
`SingularInstanton.CobordismData.orientations`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §4.4, unnumbered, prose.
Catalogue: qt-con-category-blink-hat-sign-rigidified-bundle-data-category. -/
structure AuxiliaryData where
  /-- The Riemannian metrics `ǧ` on `(Y, K)`. -/
  Metrics : SingularLink → Type
  /-- The holonomy perturbations `π`. -/
  Perturbations : SingularLink → Type
  /-- The basepoint connections `θ`. -/
  Basepoints : SingularLink → Type
  nonempty_metrics : ∀ X, Nonempty (Metrics X)
  nonempty_perturbations : ∀ X, Nonempty (Perturbations X)
  nonempty_basepoints : ∀ X, Nonempty (Basepoints X)
  /-- The I-orientations. -/
  IOr : ∀ {X₁ X₀}, SingularLinkCobordism X₁ X₀ → Basepoints X₁ → Basepoints X₀ → Type
  [neg : ∀ {X₁ X₀} (c : SingularLinkCobordism X₁ X₀) θ₁ θ₀, InvolutiveNeg (IOr c θ₁ θ₀)]
  ne_neg : ∀ {X₁ X₀} (c : SingularLinkCobordism X₁ X₀) θ₁ θ₀ (o : IOr c θ₁ θ₀), o ≠ -o
  eq_or_eq_neg : ∀ {X₁ X₀} (c : SingularLinkCobordism X₁ X₀) θ₁ θ₀ (o o' : IOr c θ₁ θ₀),
    o' = o ∨ o' = -o
  /-- The I-orientations are the two orientations of a determinant line. -/
  card_eq_two : ∀ {X₁ X₀} (c : SingularLinkCobordism X₁ X₀) θ₁ θ₀, Nat.card (IOr c θ₁ θ₀) = 2
  /-- The composition of I-orientations along a gluing to `c`. -/
  compose : ∀ {X₂ X₁ X₀} {c₁ : SingularLinkCobordism X₂ X₁} {c₂ : SingularLinkCobordism X₁ X₀}
    (c : SingularLinkCobordism X₂ X₀) {θ₂ θ₁ θ₀}, IOr c₁ θ₂ θ₁ → IOr c₂ θ₁ θ₀ → IOr c θ₂ θ₀
  /-- The unit I-orientation of a cylinder. -/
  unit : ∀ {X} (c : SingularLinkCobordism X X) θ, IOr c θ θ
  compose_neg_left : ∀ {X₂ X₁ X₀} {c₁ : SingularLinkCobordism X₂ X₁}
    {c₂ : SingularLinkCobordism X₁ X₀} (c : SingularLinkCobordism X₂ X₀) {θ₂ θ₁ θ₀}
    (o₁ : IOr c₁ θ₂ θ₁) (o₂ : IOr c₂ θ₁ θ₀), compose c (-o₁) o₂ = -compose c o₁ o₂
  compose_neg_right : ∀ {X₂ X₁ X₀} {c₁ : SingularLinkCobordism X₂ X₁}
    {c₂ : SingularLinkCobordism X₁ X₀} (c : SingularLinkCobordism X₂ X₀) {θ₂ θ₁ θ₀}
    (o₁ : IOr c₁ θ₂ θ₁) (o₂ : IOr c₂ θ₁ θ₀), compose c o₁ (-o₂) = -compose c o₁ o₂
  compose_assoc : ∀ {X₃ X₂ X₁ X₀} {c₁ : SingularLinkCobordism X₃ X₂}
    {c₂ : SingularLinkCobordism X₂ X₁} {c₃ : SingularLinkCobordism X₁ X₀}
    {c₁₂ : SingularLinkCobordism X₃ X₁} {c₂₃ : SingularLinkCobordism X₂ X₀}
    {c : SingularLinkCobordism X₃ X₀}, c₁.IsGluing c₂ c₁₂ → c₁₂.IsGluing c₃ c →
    c₂.IsGluing c₃ c₂₃ → c₁.IsGluing c₂₃ c → ∀ {θ₃ θ₂ θ₁ θ₀} (o₁ : IOr c₁ θ₃ θ₂)
    (o₂ : IOr c₂ θ₂ θ₁) (o₃ : IOr c₃ θ₁ θ₀),
    compose c (compose c₁₂ o₁ o₂) o₃ = compose c o₁ (compose c₂₃ o₂ o₃)
  compose_unit : ∀ {X} {c₁ c₂ c : SingularLinkCobordism X X}, c₁.IsCylinder → c₂.IsCylinder →
    c.IsCylinder → c₁.IsGluing c₂ c → ∀ θ, compose c (unit c₁ θ) (unit c₂ θ) = unit c θ

attribute [instance] AuxiliaryData.neg

/-- An object `(Y, K, P, a)` of `blink^`, `a = (ǧ, π, θ)`.
Here `ǧ`, `π` and `θ` are elements of the types that the system `A` gives, which need not be
metrics, perturbations and connections (see `AuxiliaryData`).
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §4.4, unnumbered, prose.
Catalogue: qt-con-category-blink-hat-sign-rigidified-bundle-data-category. -/
structure SingularLinkHat (A : AuxiliaryData) extends SingularLink where
  /-- The metric `ǧ`. -/
  metric : A.Metrics toSingularLink
  /-- The perturbation `π`. -/
  perturbation : A.Perturbations toSingularLink
  /-- The basepoint connection `θ`. -/
  basepointConn : A.Basepoints toSingularLink

/-- A morphism of `blink^`: a morphism `(W, S, P)` of `blink` with an I-orientation from `θ₁` to
`θ₀`.
The I-orientation is one of the two elements that the system `A` gives, not an orientation of a
determinant line.  This is a representative of a morphism: two of them are not identified when an
equivalence of the triples `(W, S, P)` carries one I-orientation to the other.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §4.4, unnumbered, prose.
Catalogue: qt-con-category-blink-hat-sign-rigidified-bundle-data-category. -/
structure SingularLinkHatCobordism {A : AuxiliaryData} (X₁ X₀ : SingularLinkHat A) extends
    SingularLinkCobordism X₁.1 X₀.1 where
  /-- The I-orientation of `(W, S, P)` from `θ₁` to `θ₀`. -/
  iOrientation : A.IOr toSingularLinkCobordism X₁.basepointConn X₀.basepointConn

/-- Composition in `blink^`: the underlying morphisms `(W, S, P)` of `blink` glue
(`SingularLinkCobordism.IsGluing`: the pairs, the double covers and the bundles `Q`) and the
I-orientations compose.
They compose by the rule of the system `A`, which is tied to no gluing of determinant lines.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §4.4, unnumbered, prose.
Catalogue: qt-con-category-blink-hat-sign-rigidified-bundle-data-category. -/
def SingularLinkHatCobordism.IsGluing {A : AuxiliaryData} {X₂ X₁ X₀ : SingularLinkHat A}
    (h₁ : SingularLinkHatCobordism X₂ X₁) (h₂ : SingularLinkHatCobordism X₁ X₀)
    (h : SingularLinkHatCobordism X₂ X₀) : Prop :=
  h₁.1.IsGluing h₂.1 h.1 ∧ h.iOrientation = A.compose h.1 h₁.iOrientation h₂.iOrientation

/-- `I : blink^ → group`, an honest functor: `I(W, S, P, o) = ± I(W, S, P)`, negated with `o`,
strictly multiplicative, the identity on cylinders of `blink` (`SingularLinkCobordism.IsCylinder`:
`(W, S)` and the bundle data a product) with the unit I-orientation.
The groups `I.floer X.1` are one complex per object of `blink`: they do not depend on
`(ǧ, π, θ)`, and the functor is relative to the system `A` and to `I`.
So the functor is postulated over abstract data and not constructed, and nothing makes it that of
singular instantons.  For links with an arc in the 3-sphere the map of an orientable cobordism, with
its sign, is `SingularInstanton.cobordismMap`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §4.4, unnumbered, prose.
Catalogue: qt-con-functor-i-blink-hat-group-honest-functor-not-merely-projecti. -/
structure SingularInstantonFunctorHat (A : AuxiliaryData) (I : SingularFloerData) where
  /-- The map `I(W, S, P, o)` on Floer homology. -/
  map : ∀ {X₁ X₀ : SingularLinkHat A}, SingularLinkHatCobordism X₁ X₀ →
    InstantonFloerHomology (I.floer X₁.1) →+ InstantonFloerHomology (I.floer X₀.1)
  map_neg : ∀ {X₁ X₀} (h : SingularLinkHatCobordism X₁ X₀),
    map { h with iOrientation := -h.iOrientation } = -map h
  map_eq : ∀ {X₁ X₀} (h : SingularLinkHatCobordism X₁ X₀),
    signRel (AddCommGrpCat.ofHom (map h)) (AddCommGrpCat.ofHom (I.m h.1).homologyMap)
  map_gluing : ∀ {X₂ X₁ X₀} (h₁ : SingularLinkHatCobordism X₂ X₁)
    (h₂ : SingularLinkHatCobordism X₁ X₀) (h : SingularLinkHatCobordism X₂ X₀),
    h₁.IsGluing h₂ h → map h = (map h₂).comp (map h₁)
  map_cylinder : ∀ {X} (h : SingularLinkHatCobordism X X), h.1.IsCylinder →
    h.iOrientation = A.unit h.1 X.basepointConn → map h = AddMonoidHom.id _

/-- The `I^♮`-orientations (Definition 4.3) of morphisms of `link*`: an input set of exactly two
elements `±o` (`card_eq_two`, `ne_neg`, `eq_or_eq_neg`), their composition, and the canonical
orientation of a cylinder, with the laws of gluing orientations: composition is odd in each
argument, associative over `BasedLinkCobordism.IsGluing`, and the canonical orientations of two
cylinders glued to a cylinder compose to its canonical orientation.
`Λ` is an input, not Definition 4.3: the set `{±1}` of units satisfies every field (the unit
is asked on cylinders only), and the independence of `γ`, `v` and the invariance under
diffeomorphisms are not asked. The printed carrier, the orientations of `det D_A` between the
preferred reducibles of the two ends, is not constructed here.  So a functor over such data
(`ReducedInstantonFunctorHat`) need not have the signs of the source's.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §4.4, unnumbered, prose.
Catalogue: qt-con-category-link-hat-and-functor-i-link-hat-group. -/
structure INatOrientationData where
  /-- The `I^♮`-orientations of a morphism of `link*`. -/
  Λ : ∀ {X₁ X₀ : OrientedBasedLink}, BasedLinkCobordism X₁.1 X₀.1 → Type
  [neg : ∀ {X₁ X₀ : OrientedBasedLink} (c : BasedLinkCobordism X₁.1 X₀.1), InvolutiveNeg (Λ c)]
  ne_neg : ∀ {X₁ X₀ : OrientedBasedLink} (c : BasedLinkCobordism X₁.1 X₀.1) (o : Λ c), o ≠ -o
  eq_or_eq_neg : ∀ {X₁ X₀ : OrientedBasedLink} (c : BasedLinkCobordism X₁.1 X₀.1) (o o' : Λ c),
    o' = o ∨ o' = -o
  /-- The `I^♮`-orientations are the two orientations of a determinant line. -/
  card_eq_two : ∀ {X₁ X₀ : OrientedBasedLink} (c : BasedLinkCobordism X₁.1 X₀.1), Nat.card (Λ c) = 2
  /-- The composition of `I^♮`-orientations along a gluing to `c`. -/
  compose : ∀ {X₂ X₁ X₀ : OrientedBasedLink} {c₁ : BasedLinkCobordism X₂.1 X₁.1}
    {c₂ : BasedLinkCobordism X₁.1 X₀.1} (c : BasedLinkCobordism X₂.1 X₀.1), Λ c₁ → Λ c₂ → Λ c
  /-- The canonical `I^♮`-orientation of a cylinder. -/
  unit : ∀ {X : OrientedBasedLink} (c : BasedLinkCobordism X.1 X.1), c.IsCylinder → Λ c
  compose_neg_left : ∀ {X₂ X₁ X₀ : OrientedBasedLink} {c₁ : BasedLinkCobordism X₂.1 X₁.1}
    {c₂ : BasedLinkCobordism X₁.1 X₀.1} (c : BasedLinkCobordism X₂.1 X₀.1) (o₁ : Λ c₁)
    (o₂ : Λ c₂), compose c (-o₁) o₂ = -compose c o₁ o₂
  compose_neg_right : ∀ {X₂ X₁ X₀ : OrientedBasedLink} {c₁ : BasedLinkCobordism X₂.1 X₁.1}
    {c₂ : BasedLinkCobordism X₁.1 X₀.1} (c : BasedLinkCobordism X₂.1 X₀.1) (o₁ : Λ c₁)
    (o₂ : Λ c₂), compose c o₁ (-o₂) = -compose c o₁ o₂
  compose_assoc : ∀ {X₃ X₂ X₁ X₀ : OrientedBasedLink} {c₁ : BasedLinkCobordism X₃.1 X₂.1}
    {c₂ : BasedLinkCobordism X₂.1 X₁.1} {c₃ : BasedLinkCobordism X₁.1 X₀.1}
    {c₁₂ : BasedLinkCobordism X₃.1 X₁.1} {c₂₃ : BasedLinkCobordism X₂.1 X₀.1}
    {c : BasedLinkCobordism X₃.1 X₀.1}, c₁.IsGluing c₂ c₁₂ → c₁₂.IsGluing c₃ c →
    c₂.IsGluing c₃ c₂₃ → c₁.IsGluing c₂₃ c → ∀ (o₁ : Λ c₁) (o₂ : Λ c₂) (o₃ : Λ c₃),
    compose c (compose c₁₂ o₁ o₂) o₃ = compose c o₁ (compose c₂₃ o₂ o₃)
  compose_unit : ∀ {X : OrientedBasedLink} {c₁ c₂ c : BasedLinkCobordism X.1 X.1}
    (h₁ : c₁.IsCylinder) (h₂ : c₂.IsCylinder) (h : c.IsCylinder), c₁.IsGluing c₂ c →
    compose c (unit c₁ h₁) (unit c₂ h₂) = unit c h

attribute [instance] INatOrientationData.neg

/-- A morphism `(W, S, γ, v, λ)` of `link*^`: `S` is oriented along `γ` (a property: there is a
continuous tangent field to `S` along `γ`, the orientations of `K₁`, `K₀` at the ends, linearly
independent of the continuous velocity of `γ`, so that (velocity, tangent) is a frame of `TS`
along `γ`) and an `I^♮`-orientation `λ`.
This `λ` is one of the two elements that `L` gives, which need not be orientations of a determinant
line (see `INatOrientationData`).  Besides the path `γ` there may be closed curves on `S`, the field
`circles` of `BasedLinkCobordism`, which the source does not have in `link*^`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §4.4, unnumbered, prose.
Catalogue: qt-con-category-link-hat-and-functor-i-link-hat-group. -/
structure OrientedBasedLinkCobordism (L : INatOrientationData) (X₁ X₀ : OrientedBasedLink) extends
    BasedLinkCobordism X₁.1 X₀.1 where
  /-- The velocity of `γ` (one-sided at the ends). -/
  velocity : ∀ t, TangentSpace (𝓡∂ (3 + 1)) (arc t)
  continuous_velocity : Continuous fun t => (⟨arc t, velocity t⟩ : TangentBundle (𝓡∂ (3 + 1)) W)
  hasMFDerivWithinAt_arc : ∀ t : unitInterval, HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ (3 + 1)) arc.extend
    (Icc 0 1) t ((1 : ℝ →L[ℝ] ℝ).smulRight (velocity t))
  /-- `S` is oriented along `γ`. -/
  isOrientedAlong : ∃ τ : ∀ t, TangentSpace (𝓡∂ (3 + 1)) (arc t),
    (Continuous fun t => (⟨arc t, τ t⟩ : TangentBundle (𝓡∂ (3 + 1)) W)) ∧
    (∀ t, τ t ≠ 0 ∧ ∃ γ : ℝ → W, γ 0 = arc t ∧ range γ ⊆ surface ∧
      HasMFDerivAt 𝓘(ℝ) (𝓡∂ (3 + 1)) γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (τ t))) ∧
    (∃ u ∈ X₁.positive ⟨_, X₁.basepoint_mem⟩,
      τ 0 = mfderiv (𝓡 3) (𝓡∂ (3 + 1)) incl (.inl X₁.basepoint) u) ∧
    (∃ u ∈ X₀.positive ⟨_, X₀.basepoint_mem⟩,
      τ 1 = mfderiv (𝓡 3) (𝓡∂ (3 + 1)) incl (.inr X₀.basepoint) u) ∧
    ∀ t, LinearIndependent ℝ ![velocity t, τ t]
  /-- The `I^♮`-orientation `λ`. -/
  iOrientation : L.Λ toBasedLinkCobordism

/-- `I^♮ : link*^ → group`, lifting the projective `I^♮`, negated with `λ`, strictly multiplicative
on composition in `link*^` (`BasedLinkCobordism.IsGluing` of `(W, S, γ, v)` with composed
`I^♮`-orientations), the identity on cylinders with the canonical `I^♮`-orientation.
The functor is postulated, not constructed: it is relative to `J`, `F` and `L`, which need not come
from singular instantons.  For links in the 3-sphere the group itself is
`SingularInstanton.reducedHomology`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §4.4, unnumbered, prose.
Catalogue: qt-con-category-link-hat-and-functor-i-link-hat-group. -/
structure ReducedInstantonFunctorHat (J : SingularInstantonFunctorW I) (F : NaturalData)
    (L : INatOrientationData) where
  /-- The map `I^♮(W, S, γ, v, λ)` of reduced groups. -/
  map : ∀ {X₁ X₀ : OrientedBasedLink}, OrientedBasedLinkCobordism L X₁ X₀ →
    ((J.naturalObj F X₁.1).as ⟶ (J.naturalObj F X₀.1).as)
  map_neg : ∀ {X₁ X₀} (h : OrientedBasedLinkCobordism L X₁ X₀),
    map { h with iOrientation := -h.iOrientation } = -map h
  map_lift : ∀ {X₁ X₀} (h : OrientedBasedLinkCobordism L X₁ X₀),
    (Quotient.functor signRel).map (map h) = J.naturalMap F h.toBasedLinkCobordism
  map_gluing : ∀ {X₂ X₁ X₀} (h₁ : OrientedBasedLinkCobordism L X₂ X₁)
    (h₂ : OrientedBasedLinkCobordism L X₁ X₀) (h : OrientedBasedLinkCobordism L X₂ X₀),
    h₁.1.IsGluing h₂.1 h.1 →
      h.iOrientation = L.compose h.1 h₁.iOrientation h₂.iOrientation → map h = map h₁ ≫ map h₂
  map_cylinder : ∀ {X} (h : OrientedBasedLinkCobordism L X X) (hc : h.1.IsCylinder),
    h.iOrientation = L.unit h.1 hc → map h = 𝟙 _

end InstantonFloer
