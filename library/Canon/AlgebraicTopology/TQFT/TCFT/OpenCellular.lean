import Canon.AlgebraicTopology.TQFT.TCFT.ModuliSpace
import Canon.AlgebraicTopology.TQFT.TCFT.Chains

open Set Topology CategoryTheory Limits
open scoped Manifold ContDiff

universe u v

noncomputable section

namespace BorderedNodalSurface

variable {Λ : Type u}

/-- Gluing data for `N^open` (Lemma 6.1.4): Costello's open gluing maps, associative, with an
identity surface on every `β` with `C(β) = 0`.
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 32, prose.
Catalogue: qt-con-the-category-n-open. -/
structure OpenCategoryData (Λ : Type u) extends OpenGluing Λ where
  glue_assoc {α β γ δ : OpenClosedBoundary Λ} (x : Moduli α β) (y : Moduli β γ)
    (z : Moduli γ δ) : glue (glue x y) z = glue x (glue y z)
  exists_identity (β : OpenClosedBoundary Λ) :
    β.numClosed = 0 → ∃ T : BorderedNodalSurface β β, T.IsIdentity

/-- An object of `N^open`: a boundary `α` of `M_Λ` with `C(α) = 0`.
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 32, prose.
Catalogue: qt-con-the-category-n-open. -/
structure OpenCategory (𝒩 : OpenCategoryData Λ) where
  /-- The boundary `α`. -/
  boundary : OpenClosedBoundary Λ
  mem_openObjects : boundary ∈ OpenClosedBoundary.openObjects

/-- `N^open`: morphisms `α → β` the classes `N(α, β)`, composition the gluing, identities the
classes of the identity surfaces.
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 32, prose.
Catalogue: qt-con-the-category-n-open. -/
instance (𝒩 : OpenCategoryData Λ) : Category (OpenCategory 𝒩) where
  Hom X Y := Moduli X.boundary Y.boundary
  id X := Moduli.mk (𝒩.exists_identity X.boundary X.mem_openObjects).choose
  comp x y := 𝒩.glue x y
  id_comp {X _} y := 𝒩.glue_identity_left _ y (𝒩.exists_identity _ X.mem_openObjects).choose_spec
  comp_id {_ Y} x := 𝒩.glue_identity_right x _ (𝒩.exists_identity _ Y.mem_openObjects).choose_spec
  assoc x y z := 𝒩.glue_assoc x y z

/-- The morphisms of `G^open`: the classes in `G(α, β) ⊆ N(α, β)`.
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 32, prose.
Catalogue: qt-con-the-subcategory-g-open. -/
def cellularMorphisms (𝒩 : OpenCategoryData Λ) : MorphismProperty (OpenCategory 𝒩) :=
  fun X Y x => x ∈ cellularModel X.boundary Y.boundary

/-- `G^open ⊆ N^open`: same objects, morphisms `G(α, β)`. Closure under gluing is the hypothesis
`IsMultiplicative` (that identities are cellular is proved in the sanity module).
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 32, prose.
Catalogue: qt-con-the-subcategory-g-open. -/
abbrev CellularOpenCategory (𝒩 : OpenCategoryData Λ) [(cellularMorphisms 𝒩).IsMultiplicative] :=
  WideSubcategory (cellularMorphisms 𝒩)

/-- Gluing a morphism of `G^open` onto `y ∈ G(β, γ)`, `γ` any object of `M_Λ`, stays in `G`.
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 32, prose.
Catalogue: qt-con-the-functor-g-ob-m-op-g-open-top. -/
class OpenCategoryData.PreservesCellular (𝒩 : OpenCategoryData Λ) : Prop where
  glue_mem {X Y : OpenCategory 𝒩} {x : X ⟶ Y} {γ : OpenClosedBoundary Λ}
    {y : Moduli Y.boundary γ} : cellularMorphisms 𝒩 x → y ∈ cellularModel Y.boundary γ →
      𝒩.glue x y ∈ cellularModel X.boundary γ

/-- The functor `N`, `(β, α) ↦ N(α, β)`, at a fixed `β` of `M_Λ`: contravariant in `α ∈ N^open`,
`x : α' → α` acting by gluing `x` on the incoming side. Sets, not spaces (no topology upstream).
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 32, prose.
Catalogue: qt-con-the-functor-n-ob-m-op-n-open-top. -/
def moduliFunctor (𝒩 : OpenCategoryData Λ) (β : OpenClosedBoundary Λ) :
    (OpenCategory 𝒩)ᵒᵖ ⥤ Type (max 1 u) where
  obj X := Moduli X.unop.boundary β
  map x := TypeCat.ofHom fun y => 𝒩.glue x.unop y
  map_id X := by
    ext y
    exact 𝒩.glue_identity_left _ y (𝒩.exists_identity _ X.unop.mem_openObjects).choose_spec
  map_comp x x' := by
    ext y
    exact 𝒩.glue_assoc x'.unop x.unop y

/-- The functor `G`, `(β, α) ↦ G(α, β)`, at a fixed `β` of `M_Λ`, on `G^open`.
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 32, prose.
Catalogue: qt-con-the-functor-g-ob-m-op-g-open-top. -/
def cellularModuliFunctor (𝒩 : OpenCategoryData Λ) [(cellularMorphisms 𝒩).IsMultiplicative]
    [𝒩.PreservesCellular] (β : OpenClosedBoundary Λ) :
    (CellularOpenCategory 𝒩)ᵒᵖ ⥤ Type (max 1 u) where
  obj X := cellularModel X.unop.obj.boundary β
  map x := TypeCat.ofHom fun y =>
    ⟨𝒩.glue x.unop.hom y.1, OpenCategoryData.PreservesCellular.glue_mem x.unop.property y.2⟩
  map_id X := by
    ext y
    exact 𝒩.glue_identity_left _ y.1 (𝒩.exists_identity _ X.unop.obj.mem_openObjects).choose_spec
  map_comp x x' := by
    ext y
    exact 𝒩.glue_assoc x'.unop.hom x.unop.hom y.1

/-- The point at time `t ∈ [0, 1]` of the interval of angle `ℓ o` of the open boundary `o`
(incoming `inl`, outgoing `inr`) from its marked point, along `∂Σ` if incoming, against it if not.
See more: Costello, TCFTs and Calabi–Yau categories, p. 32, prose (in the proof of Proposition 6.1.5).
Catalogue: qt-con-the-topological-category-m-open-interpolating-m-open-and-n-o. -/
def intervalPoint {h a b : ℕ} (pIn : Fin a → Fin h × Circle) (pOut : Fin b → Fin h × Circle)
    (ℓ : Fin a ⊕ Fin b → ℝ) (p : (Fin a ⊕ Fin b) × unitInterval) : Fin h × Circle :=
  ((Sum.elim pIn pOut p.1).1, circleArc (Sum.elim pIn pOut p.1).2
    (Sum.elim (fun _ => 1) (fun _ => -1) p.1) (ℓ p.1) p.2)

end BorderedNodalSurface

open BorderedNodalSurface (intervalPoint specialPoints) in
/-- A point of `M̃^open(α, β)`: a surface as in `N(α, β)` whose open boundaries are parametrised
intervals (from the marked points), embedded, disjoint, missing the nodes, each outgoing one
carrying a number `t ∈ [0, 1/2]`. The interval `o` is the arc of angle `length o`; at time `r` it
has run through the share `time o r` of that angle. As `time o` may be any diffeomorphism of
`[0, 1]` that fixes `0`, the interval may have any smooth parametrisation of positive speed; by
default its speed is constant. The source does not say how regular the parametrisations are; smooth
ones, as in `OpenClosedRiemannSurface`, are again smooth on a sewn surface (`IsSewing`).
See more: Costello, TCFTs and Calabi–Yau categories, p. 32, prose (in the proof of Proposition 6.1.5).
Catalogue: qt-con-the-topological-category-m-open-interpolating-m-open-and-n-o. -/
structure IntervalNodalSurface {Λ : Type u} (α β : OpenClosedBoundary Λ)
    extends BorderedNodalSurface α β where
  /-- The angle of each interval. -/
  length : Fin α.numOpen ⊕ Fin β.numOpen → ℝ
  length_pos : ∀ o, 0 < length o
  injective_interval : Function.Injective (intervalPoint openIn openOut length)
  interval_not_node : ∀ p k, intervalPoint openIn openOut length p ≠ (node k).1 ∧
    intervalPoint openIn openOut length p ≠ (node k).2
  /-- The parametrisation of each interval: the share of its angle run through at every time. -/
  time : Fin α.numOpen ⊕ Fin β.numOpen → unitInterval ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ unitInterval :=
    fun _ => Diffeomorph.refl (𝓡∂ 1) unitInterval ∞
  time_zero : ∀ o, time o 0 = 0 := by exact fun _ => rfl
  /-- The number `t` of each outgoing open boundary. -/
  weight : Fin β.numOpen → Icc (0 : ℝ) (1 / 2)

namespace IntervalNodalSurface

open BorderedNodalSurface (intervalPoint specialPoints)

variable {Λ : Type u} {α β : OpenClosedBoundary Λ}

/-- Isomorphism in `M̃^open(α, β)`: as in `N(α, β)`, the boundary map carrying each interval onto
the corresponding one pointwise, and equal numbers `t`.
See more: Costello, TCFTs and Calabi–Yau categories, p. 32, prose (in the proof of Proposition 6.1.5).
Catalogue: qt-con-the-topological-category-m-open-interpolating-m-open-and-n-o. -/
def Iso (S T : IntervalNodalSurface α β) : Prop :=
  S.weight = T.weight ∧ ∃ (Φ : S.carrier → T.carrier) (Ψ : T.carrier → S.carrier)
    (σ : Fin S.holes ≃ Fin T.holes) (ψ : Fin S.holes → Circle ≃ₜ Circle)
    (τ : Fin S.nodes ≃ Fin T.nodes),
    let f : Fin S.holes × Circle → Fin T.holes × Circle := fun p => (σ p.1, ψ p.1 p.2)
    BijOn Φ S.coords.surface T.coords.surface ∧ InvOn Ψ Φ S.coords.surface T.coords.surface ∧
    ContinuousOn Φ S.coords.surface ∧ ContinuousOn Ψ T.coords.surface ∧
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Φ (interior S.coords.surface \
      ⋃ i ∈ {i | S.toBorderedNodalSurface.IsExceptionalAnnulus i},
        connectedComponent (S.coords.point i)) ∧
    (∀ i ζ, Φ (S.coords.boundaryParam i ζ) = T.coords.boundaryParam (σ i) (ψ i ζ)) ∧
    (∀ k, T.node (τ k) = (f (S.node k).1, f (S.node k).2) ∨
      T.node (τ k) = (f (S.node k).2, f (S.node k).1)) ∧
    (∀ c, T.closedOut c = σ (S.closedOut c) ∧ T.closedMark c = ψ (S.closedOut c) (S.closedMark c)) ∧
    (∀ o r, intervalPoint T.openIn T.openOut T.length (o, T.time o r) =
      f (intervalPoint S.openIn S.openOut S.length (o, S.time o r))) ∧
    ∀ p, p.1 ∉ range S.closedOut → p ∉ range (specialPoints S.openIn S.openOut S.node) →
      T.label (f p) = S.label p

/-- `M̃^open(α, β)`: interval surfaces up to isomorphism (a set; no topology).
See more: Costello, TCFTs and Calabi–Yau categories, p. 32, prose (in the proof of Proposition 6.1.5).
Catalogue: qt-con-the-topological-category-m-open-interpolating-m-open-and-n-o. -/
def Moduli (α β : OpenClosedBoundary Λ) : Type _ := Quot (Iso (α := α) (β := β))

/-- The numbers `t` of a class.
See more: Costello, TCFTs and Calabi–Yau categories, p. 32, prose (in the proof of Proposition 6.1.5).
Catalogue: qt-con-the-topological-category-m-open-interpolating-m-open-and-n-o. -/
def Moduli.weight : Moduli α β → Fin β.numOpen → Icc (0 : ℝ) (1 / 2) :=
  Quot.lift (fun S => S.weight) fun _ _ h => h.1

/-- The number of nodes of a class.
See more: Costello, TCFTs and Calabi–Yau categories, p. 32, prose (in the proof of Proposition 6.1.5).
Catalogue: qt-con-the-topological-category-m-open-interpolating-m-open-and-n-o. -/
def Moduli.nodes : Moduli α β → ℕ :=
  Quot.lift (fun S => S.nodes) fun _ _ ⟨_, _, _, _, _, τ, _⟩ => by
    simpa only [Fintype.card_fin] using Fintype.card_congr τ

/-- The class map: an interval surface as a point of `M̃^open(α, β)`.
See more: Costello, TCFTs and Calabi–Yau categories, p. 32, prose (in the proof of Proposition 6.1.5).
Catalogue: qt-con-the-topological-category-m-open-interpolating-m-open-and-n-o. -/
def Moduli.mk (S : IntervalNodalSurface α β) : Moduli α β :=
  Quot.mk _ S

/-- `U` sews `S ∈ M̃^open(α, β)` to `T ∈ M̃^open(β, γ)`: maps `jS`, `jT` of the bordered surfaces
into `U`, injective, continuous, holomorphic inside, jointly onto, meeting exactly along the arcs
`[t, 1 - t]` (`t` the number of `o` in `S`) of the outgoing interval `o` of `S` and the incoming
interval `o` of `T` for each `o` with `t < 1/2`, identified pointwise (time `r` to time `r`, both
running from the source brane to the target brane). For each `o` with `t = 1/2`, `U` has a node
joining the midpoints of the two intervals; the nodes of `S` and `T` are carried. The incoming
intervals of `U` are those of `S`; its outgoing intervals, closed boundaries and numbers are those
of `T`; the labels of `S` and `T` are kept on their free boundary off the sewn intervals.
See more: Costello, TCFTs and Calabi–Yau categories, p. 32, prose (in the proof of Proposition 6.1.5).
Catalogue: qt-con-the-topological-category-m-open-interpolating-m-open-and-n-o. -/
def IsSewing {γ : OpenClosedBoundary Λ} (S : IntervalNodalSurface α β)
    (T : IntervalNodalSurface β γ) (U : IntervalNodalSurface α γ) : Prop :=
  let bS : Fin S.holes × Circle → S.carrier := fun p => S.coords.boundaryParam p.1 p.2
  let bT : Fin T.holes × Circle → T.carrier := fun p => T.coords.boundaryParam p.1 p.2
  let bU : Fin U.holes × Circle → U.carrier := fun p => U.coords.boundaryParam p.1 p.2
  let iS := fun o r => bS (intervalPoint S.openIn S.openOut S.length (o, S.time o r))
  let iT := fun o r => bT (intervalPoint T.openIn T.openOut T.length (o, T.time o r))
  let iU := fun o r => bU (intervalPoint U.openIn U.openOut U.length (o, U.time o r))
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  ∃ (jS : S.carrier → U.carrier) (jT : T.carrier → U.carrier)
    (τ : Fin U.nodes ≃ Fin S.nodes ⊕ Fin T.nodes ⊕ {o // (S.weight o : ℝ) = 1 / 2}),
    ContinuousOn jS S.coords.surface ∧ ContinuousOn jT T.coords.surface ∧
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) jS (interior S.coords.surface) ∧
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) jT (interior T.coords.surface) ∧
    InjOn jS S.coords.surface ∧ InjOn jT T.coords.surface ∧
    jS '' S.coords.surface ∪ jT '' T.coords.surface = U.coords.surface ∧
    jS '' S.coords.surface ∩ jT '' T.coords.surface =
      {x | ∃ (o : Fin β.numOpen) (r : unitInterval), (S.weight o : ℝ) < 1 / 2 ∧
        (S.weight o : ℝ) ≤ r ∧ (r : ℝ) ≤ 1 - S.weight o ∧ x = jS (iS (.inr o) r)} ∧
    (∀ o (r : unitInterval), (S.weight o : ℝ) < 1 / 2 → (S.weight o : ℝ) ≤ r →
      (r : ℝ) ≤ 1 - S.weight o →
        jS (iS (.inr o) r) = jT (iT (.inl o) r)) ∧
    (∀ k, s(bU (U.node k).1, bU (U.node k).2) =
      Sum.elim (fun a => s(jS (bS (S.node a).1), jS (bS (S.node a).2)))
      (Sum.elim (fun b => s(jT (bT (T.node b).1), jT (bT (T.node b).2)))
        fun o => s(jS (iS (.inr o.1) half), jT (iT (.inl o.1) half))) (τ k)) ∧
    (∀ a r, iU (.inl a) r = jS (iS (.inl a) r)) ∧ (∀ c r, iU (.inr c) r = jT (iT (.inr c) r)) ∧
    (∀ c, (∀ ζ, bU (U.closedOut c, ζ) = jT (bT (T.closedOut c, ζ))) ∧
      U.closedMark c = T.closedMark c) ∧
    U.weight = T.weight ∧
    (∀ p q, p.1 ∉ range S.closedOut → p ∉ range (specialPoints S.openIn S.openOut S.node) →
      (∀ o r, p ≠ intervalPoint S.openIn S.openOut S.length (.inr o, r)) → bU q = jS (bS p) →
        U.label q = S.label p) ∧
    ∀ p q, p.1 ∉ range T.closedOut → p ∉ range (specialPoints T.openIn T.openOut T.node) →
      (∀ o r, p ≠ intervalPoint T.openIn T.openOut T.length (.inl o, r)) → bU q = jT (bT p) →
        U.label q = T.label p

/-- `M̃^open` (a category without identities, like `M`): associative gluing maps sending `(S, T)`
to any sewing `U` of them (`IsSewing`: `[t, 1 - t]` of the `o`-th outgoing interval of `S`, `t` its
number, sewn to that of `T` when `t < 1/2`, a node joining the midpoints when `t = 1/2`). The
composite carries the numbers of the second factor, and when every `t < 1/2` it has at most the
nodes of the factors (arcs of positive length are sewn, creating no node, and stabilising a
component left unstable, e.g. one capped by a disc with a single interval, can only remove nodes).
By conformal welding, which is not proved here, surfaces whose composite is stable have a sewing,
unique up to isomorphism; so `glue` is free only on exceptional (unstable) composites, where no sewn
surface is a point of `M̃^open` and the source stabilises (Definition 6.1.1; e.g. the identity disc
at `t = 1/2` glues as the identity, the functor `N^open → M̃^open`).
See more: Costello, TCFTs and Calabi–Yau categories, p. 32, prose (in the proof of Proposition 6.1.5).
Catalogue: qt-con-the-topological-category-m-open-interpolating-m-open-and-n-o. -/
structure OpenGluing (Λ : Type u) where
  glue {α β γ : OpenClosedBoundary Λ} : Moduli α β → Moduli β γ → Moduli α γ
  glue_mk {α β γ : OpenClosedBoundary Λ} (S : IntervalNodalSurface α β)
    (T : IntervalNodalSurface β γ) (U : IntervalNodalSurface α γ) :
    S.IsSewing T U → glue (Moduli.mk S) (Moduli.mk T) = Moduli.mk U
  glue_assoc {α β γ δ : OpenClosedBoundary Λ} (x : Moduli α β) (y : Moduli β γ)
    (z : Moduli γ δ) : glue (glue x y) z = glue x (glue y z)
  weight_glue {α β γ : OpenClosedBoundary Λ} (x : Moduli α β) (y : Moduli β γ) :
    (glue x y).weight = y.weight
  nodes_glue {α β γ : OpenClosedBoundary Λ} (x : Moduli α β) (y : Moduli β γ) :
    (∀ o, (x.weight o : ℝ) < 1 / 2) → (glue x y).nodes ≤ x.nodes + y.nodes

end IntervalNodalSurface

/-- The cellular chain complex of `Y` filtered by `X₀ = ∅ ⊆ X₁ ⊆ ⋯` (`Xₙ` the cells of dimension
`< n`) with coefficients in `E`: `Cₙ = Hₙ(Xₙ₊₁, Xₙ; E)`, `d` the connecting map of the triple.
See more: Costello, TCFTs and Calabi–Yau categories, p. 33, prose.
Catalogue: qt-def-the-cellular-chain-complex-d. -/
def TopCat.Sheaf.skeletalChainComplex {K : Type v} [Field K] {Y : TopCat.{v}}
    (E : Y.Sheaf (ModuleCat.{v} K)) (X : ℕ → Set Y) (hX : Monotone X) :
    ChainComplex (ModuleCat.{v} K) ℕ :=
  ChainComplex.of (fun n => E.relHomology (𝟙 Y) (X (n + 1)) (X n) (hX n.le_succ) n)
    (fun n => E.relHomologyδ (𝟙 Y) (hX (n + 1).le_succ) n ≫ E.relHomologyπ (𝟙 Y) (hX n.le_succ) n)
    fun n => by
      have h0 : E.relHomologyπ (𝟙 Y) (hX (n + 1).le_succ) (n + 1) ≫
          E.relHomologyδ (𝟙 Y) (hX (n + 1).le_succ) n = 0 := by
        delta TopCat.Sheaf.relHomologyπ TopCat.Sheaf.relHomologyδ
        exact ShortComplex.ShortExact.comp_δ
          (S := E.pairShortComplex (𝟙 Y) (hX (n + 1).le_succ)) _ _ _ _
      simp only [Category.assoc, reassoc_of% h0, zero_comp, comp_zero]

namespace BorderedNodalSurface

variable {Λ : Type u}

/-- The inputs of §6.1 the library lacks: a topology on each `N(α, β)`, the graded local system
`det^d` on it (degree-`k` part `det α β k`), and a filtration `G_{<n}` of `G(α, β)` standing in
for the skeleta of the orbi-cell decomposition (Lemma 6.1.6): `G_{<0} = ∅`, increasing,
exhausting `G(α, β)`. These inputs are not characterised: the laws admit any increasing
exhausting filtration with `G_{<0} = ∅` (e.g. `G_{<n} = G(α, β)` for `n ≥ 1`, which makes
`D(α, β)` concentrated in degree 0), and the topology and `det` are free.
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 32, prose.
Catalogue: qt-con-chain-complexes-c-n-open-det-d-and-the-bimodule-c-n-det-d. -/
structure ChainInput (K : Type (max 1 u)) [Field K] (Λ : Type u) where
  /-- The topology of `N(α, β)`. -/
  topology (α β : OpenClosedBoundary Λ) : TopologicalSpace (Moduli α β)
  /-- `det^d`, degree by degree. -/
  det (α β : OpenClosedBoundary Λ) :
    ℤ → TopCat.LocallyConstantSheaf K (@TopCat.of (Moduli α β) (topology α β))
  /-- All degrees of `det^d` are constant on a common neighbourhood of each point. -/
  det_isConstant (α β : OpenClosedBoundary Λ) :
    letI := topology α β
    ∀ x : Moduli α β, ∃ U : TopologicalSpace.Opens (Moduli α β), x ∈ U ∧ ∀ k,
      (U.sheafRestrict.obj (det α β k).sheaf).IsConstant (Opens.grothendieckTopology U)
  /-- A filtration of `G(α, β)` (input), standing in for its skeleta; not characterised. -/
  skeleton (α β : OpenClosedBoundary Λ) : ℕ → Set (Moduli α β)
  skeleton_zero (α β : OpenClosedBoundary Λ) : skeleton α β 0 = ∅
  skeleton_mono (α β : OpenClosedBoundary Λ) : Monotone (skeleton α β)
  iUnion_skeleton (α β : OpenClosedBoundary Λ) : ⋃ n, skeleton α β n = cellularModel α β

namespace ChainInput

variable {K : Type (max 1 u)} [Field K] (𝒞 : ChainInput K Λ) (α β : OpenClosedBoundary Λ)

/-- `N(α, β)` as a space.
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 32, prose.
Catalogue: qt-con-chain-complexes-c-n-open-det-d-and-the-bimodule-c-n-det-d. -/
def space : TopCat.{max 1 u} := @TopCat.of (Moduli α β) (𝒞.topology α β)

/-- `C_*(N(α, β), det^d) = ⊕_k C_*(N(α, β); det^d_k)[k]`: hom complexes of `C_*(N^open, det^d)`
(`β` open) and the bimodule `C_*(N, det^d)` (`β` any); dg composition not constructed.
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, p. 32, prose.
Catalogue: qt-con-chain-complexes-c-n-open-det-d-and-the-bimodule-c-n-det-d. -/
def nodalChains : CochainComplex (ModuleCat.{max 1 u} K) ℤ :=
  GradedSpaceWithLocalSystem.totalChainFunctor.obj ⟨𝒞.space α β, 𝒞.det α β, 𝒞.det_isConstant α β⟩

/-- `D(α, β) = C_*^cell(G(α, β)) ⊗ K`: cellular chains of the input filtration of `G(α, β)`,
coefficients the constant sheaf `K`. The filtration is not characterised by the laws (e.g.
`G_{<n} = G(α, β)` for `n ≥ 1` gives a complex concentrated in degree 0), and the topology is
free; this is Costello's `D(α, β)` only for the skeleta of his orbi-cell decomposition, which
is not constructed upstream.
See more: Costello, TCFTs and Calabi–Yau categories, p. 33, prose.
Catalogue: qt-def-the-cellular-chain-complex-d. -/
def cellularChains : ChainComplex (ModuleCat.{max 1 u} K) ℕ :=
  TopCat.Sheaf.skeletalChainComplex ((constantSheaf (Opens.grothendieckTopology (𝒞.space α β))
    (ModuleCat.{max 1 u} K)).obj (ModuleCat.of K K)) (𝒞.skeleton α β) (𝒞.skeleton_mono α β)

/-- `D^d(α, β) = C_*^cell(G(α, β), det^d) ⊗ K = ⊕_k C_*^cell(G(α, β); det^d_k)[k]`, graded as
`C_*(N(α, β), det^d)`. Built from the input filtration, topology and `det`, none of which the
laws characterise (any increasing exhausting filtration with `G_{<0} = ∅` is admitted); this is
Costello's `D^d(α, β)` only for the skeleta of his orbi-cell decomposition, which is not
constructed upstream.
See more: Costello, TCFTs and Calabi–Yau categories, p. 33, prose.
Catalogue: qt-def-the-twisted-cellular-chain-complex-d-d. -/
def twistedCellularChains : CochainComplex (ModuleCat.{max 1 u} K) ℤ :=
  ∐ fun k : ℤ => (ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{max 1 u} K) ⋙
    shiftFunctor (CochainComplex (ModuleCat.{max 1 u} K) ℤ) k).obj
      ((𝒞.det α β k).sheaf.skeletalChainComplex (𝒞.skeleton α β) (𝒞.skeleton_mono α β))

end ChainInput

end BorderedNodalSurface
