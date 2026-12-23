import Canon.Geometry.Orbifold.Geometric
import Canon.Lemmas.ComplementaryLemmas.Orbifold.GlobalQuotient
import Canon.Lemmas.ComplementaryLemmas.Orbifold.TranslationAtlas
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Tests for Thurston's covering of a (G,H)-orbifold and its developing maps

* `isDevelopingMapOnCover_dev`: every (G,H)-orbifold has a developing map on its covering, by which
  the point `x̃` of the sheet `(ϕ, ϕŨ)` goes to `ϕ x̃`.
* `connectedSpace_developingCover`: the covering is connected.
* `isDevelopingMapOnCover_quotient`: when an element of `G` is determined by its restriction to any
  nonempty open set, the covering of a (G,H)-structure on a quotient `H/Γ`, for a countable subgroup
  `Γ` of `G`, is the projection `H → H/Γ`, on which the identity of `H` is a developing map.  The
  open sets of the charts need not be connected, and on the pieces of one chart different elements
  of `G` may occur.
* The line with its full translation structure is its own covering.  The covering of the circle is
  the line, and not the circle; this is so too for the atlas of two arcs and their intersection,
  which has two pieces.  The covering of the half-line `[0, ∞)` with a mirror at the origin is the
  line.

Tests for fibrations over an orbifold:

* `exists_fibration_quotient`: for a finite group `G` that acts on `M` and on `F`, the quotient of
  `M × F` by the diagonal action is fibred over `M/G` with generic fibre `F`.
* `exists_injOn_of_fibration`: the total space of a fibration over a manifold is a manifold.  So the
  plane with a cone point is not fibred over the line (`isEmpty_fibration_cone`).
-/

namespace ComplementaryLemmas.OrbifoldDeveloping

open Set Topology Filter TopologicalSpace NNReal ComplementaryLemmas.TranslationAtlas
  ComplementaryLemmas.GlobalQuotient

universe u w

section Sigma

variable {ι : Type*} {S : ι → Type*} [∀ i, TopologicalSpace (S i)]

/-- The connected component of a point of a disjoint union is the connected component in its
piece. -/
theorem connectedComponent_sigma (u : Σ i, S i) :
    connectedComponent u = Sigma.mk u.1 '' connectedComponent u.2 := by
  apply Subset.antisymm
  · obtain ⟨i, t, ht, h⟩ := Sigma.isConnected_iff.1 (isConnected_connectedComponent (x := u))
    have hu : u ∈ Sigma.mk i '' t := h ▸ mem_connectedComponent
    obtain ⟨x, hx, rfl⟩ := hu
    rw [h]
    exact image_mono (ht.isPreconnected.subset_connectedComponent hx)
  · have h := (isConnected_connectedComponent (x := u.2)).image (Sigma.mk u.1)
      continuous_sigmaMk.continuousOn
    exact h.isPreconnected.subset_connectedComponent ⟨u.2, mem_connectedComponent, rfl⟩

end Sigma

variable {H : Type w} [TopologicalSpace H] {P : StructureGroupoid H} {X : Type u}
  [TopologicalSpace X]

/-- A chart embedding is an open embedding. -/
theorem isOpenEmbedding_hom {Y : Type*} [TopologicalSpace Y] {p : Y → X} {c : OrbifoldChart P Y}
    {d : OrbifoldChart P X} (f : c.Hom p d) : IsOpenEmbedding f.toFun := by
  obtain ⟨e, -, hsource, he⟩ := f.mem
  have h1 : IsOpenEmbedding (fun x : c.source => (f.toFun x : H)) := by
    have h2 : (fun x : c.source => (f.toFun x : H)) =
        e.source.domRestrict e ∘ (Homeomorph.setCongr hsource.symm) := by
      ext x
      exact (he x).symm
    rw [h2]
    exact e.isOpenEmbedding_restrict.comp (Homeomorph.isOpenEmbedding _)
  exact (IsOpenEmbedding.of_comp_iff _ d.source.2.isOpenEmbedding_subtypeVal).1 h1

section Developing

variable {G : Type*} [Group G] [MulAction G H] {A : OrbifoldAtlas P X}

variable (G A) in
/-- The disjoint union of the sheets `(ϕ, ϕŨ)` from which the covering is glued. -/
abbrev Sheets : Type _ := Σ a : A.atlas × G, a.1.1.source

/-- The point `ϕ x̃` of the model for which the point `x̃` of the sheet `(ϕ, ϕŨ)` stands. -/
def value (u : Sheets G A) : H := u.1.2 • (u.2 : H)

/-- Points that are glued stand for the same point of the model. -/
theorem value_eq_of_glue {u v : Sheets G A} (h : A.developingGlue G u v) :
    value u = value v := by
  obtain ⟨f, γ, -, hz, hx⟩ := h
  have h1 := hz u.2 mem_connectedComponent
  rw [hx, mul_smul, inv_smul_eq_iff] at h1
  exact h1

/-- The inclusion of a sheet in another joins all points of a connected piece of the first to
points of the second. -/
theorem glue_of_mem {u v : Sheets G A} (f : u.1.1.1.Hom id v.1.1.1)
    (γ : v.1.1.1.source ≃ₜ v.1.1.1.source) (hγ : γ ∈ v.1.1.1.group)
    (h : ∀ z ∈ connectedComponent u.2, (v.1.2⁻¹ * u.1.2) • (z : H) = (γ (f.toFun z) : H))
    {x : u.1.1.1.source} (hx : x ∈ connectedComponent u.2) :
    A.developingGlue G ⟨u.1, x⟩ ⟨v.1, γ (f.toFun x)⟩ :=
  ⟨f, γ, hγ, fun z hz => h z (by rwa [connectedComponent_eq hx]), rfl⟩

variable (c₀ : A.atlas) (x₀ : c₀.1.source)

variable (G) in
/-- The points of the sheets that a chain of charts reaches from the base point. -/
abbrev Reached : Type _ :=
  {u : Sheets G A // Relation.ReflTransGen (A.developingStep G) ⟨(c₀, 1), x₀⟩ u}

variable (G) in
/-- The class of a reached point in the covering. -/
abbrev mk (u : Reached G c₀ x₀) : A.DevelopingCover G c₀ x₀ := Quot.mk _ u

variable {c₀ x₀}

/-- The points of the connected piece of a reached point are reached. -/
theorem reached_of_mem {u : Sheets G A}
    (hu : Relation.ReflTransGen (A.developingStep G) ⟨(c₀, 1), x₀⟩ u) {x : u.1.1.1.source}
    (hx : x ∈ connectedComponent u.2) :
    Relation.ReflTransGen (A.developingStep G) ⟨(c₀, 1), x₀⟩ ⟨u.1, x⟩ :=
  hu.tail (Or.inl (by rw [connectedComponent_sigma]; exact ⟨x, hx, rfl⟩))

/-- A point to which a reached point is glued is reached. -/
theorem reached_of_glue {u v : Sheets G A}
    (hu : Relation.ReflTransGen (A.developingStep G) ⟨(c₀, 1), x₀⟩ u)
    (h : A.developingGlue G u v) :
    Relation.ReflTransGen (A.developingStep G) ⟨(c₀, 1), x₀⟩ v :=
  hu.tail (Or.inr (Or.inl h))

/-- A point that is glued to a reached point is reached. -/
theorem reached_of_glue_symm {u v : Sheets G A}
    (hv : Relation.ReflTransGen (A.developingStep G) ⟨(c₀, 1), x₀⟩ v)
    (h : A.developingGlue G u v) :
    Relation.ReflTransGen (A.developingStep G) ⟨(c₀, 1), x₀⟩ u :=
  hv.tail (Or.inr (Or.inr h))

/-- Points that are glued have the same class. -/
theorem mk_eq_of_glue {u v : Reached G c₀ x₀} (h : A.developingGlue G u.1 v.1) :
    mk G c₀ x₀ u = mk G c₀ x₀ v :=
  Quot.sound h

/-- Near a reached point the reached points are the points of its sheet that are reached. -/
theorem eventually_reached (v : Reached G c₀ x₀) {Q : Reached G c₀ x₀ → Prop} :
    (∀ᶠ v' in 𝓝 v, Q v') ↔ ∀ᶠ y in 𝓝 v.1.2, ∀ h, Q ⟨⟨v.1.1, y⟩, h⟩ := by
  rw [nhds_subtype_eq_comap, eventually_comap, Sigma.nhds_eq, eventually_map]
  exact eventually_congr (Eventually.of_forall fun y => ⟨fun h hy => h _ rfl, fun h a ha => by
    obtain ⟨a, ha'⟩ := a
    obtain rfl : a = ⟨v.1.1, y⟩ := ha
    exact h ha'⟩)

/-- Every element of `G` embeds the open set of a chart in the model. -/
theorem isOpenEmbedding_smul [ContinuousConstSMul G H] (c : OrbifoldChart P X) (g : G) :
    IsOpenEmbedding (fun x : c.source => g • (x : H)) :=
  (Homeomorph.smul g).isOpenEmbedding.comp c.source.2.isOpenEmbedding_subtypeVal

variable (G c₀ x₀) in
/-- The covering is connected. -/
theorem connectedSpace_developingCover : ConnectedSpace (A.DevelopingCover G c₀ x₀) := by
  refine connectedSpace_iff_connectedComponent.2 ⟨mk G c₀ x₀ ⟨_, .refl⟩, ?_⟩
  refine eq_univ_of_forall (Quot.ind ?_)
  rintro ⟨u, hu⟩
  change mk G c₀ x₀ ⟨u, hu⟩ ∈ _
  induction hu with
  | refl => exact mem_connectedComponent
  | @tail u v hu h ih =>
    rcases h with h | h | h
    · rw [connectedComponent_sigma] at h
      obtain ⟨x, hx, rfl⟩ := h
      have : PreconnectedSpace (connectedComponent u.2) :=
        Subtype.preconnectedSpace isPreconnected_connectedComponent
      have hc : Continuous fun y : connectedComponent u.2 =>
          (⟨⟨u.1, y⟩, reached_of_mem hu y.2⟩ : Reached G c₀ x₀) :=
        Continuous.subtype_mk (continuous_sigmaMk.comp continuous_subtype_val :
          Continuous fun y : connectedComponent u.2 => (⟨u.1, y⟩ : Sheets G A)) _
      rw [connectedComponent_eq ih]
      exact (isPreconnected_range (continuous_quot_mk.comp hc)).subset_connectedComponent
        ⟨⟨u.2, mem_connectedComponent⟩, rfl⟩ ⟨⟨x, hx⟩, rfl⟩
    · rwa [← mk_eq_of_glue (u := ⟨u, hu⟩) (v := ⟨v, reached_of_glue hu h⟩) h]
    · rwa [mk_eq_of_glue (u := ⟨v, reached_of_glue_symm hu h⟩) (v := ⟨u, hu⟩) h]

variable [LocallyConnectedSpace H]

/-- The connected piece of a point of a chart is a neighbourhood of the point. -/
theorem component_mem_nhds (c : OrbifoldChart P X) (x : c.source) :
    connectedComponent x ∈ 𝓝 x := by
  have : LocallyConnectedSpace c.source := c.source.2.locallyConnectedSpace
  exact isOpen_connectedComponent.mem_nhds mem_connectedComponent

/-- The reached points form an open set of the sheets. -/
theorem isOpen_reached : IsOpen {u : Sheets G A |
    Relation.ReflTransGen (A.developingStep G) ⟨(c₀, 1), x₀⟩ u} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨a, x⟩ hu
  rw [Sigma.nhds_mk, mem_map]
  filter_upwards [component_mem_nhds _ x] with y hy
  exact reached_of_mem (u := ⟨a, x⟩) hu hy

/-- Points near `v` are glued to points near `u`. -/
theorem eventually_exists_mk_eq {u v : Reached G c₀ x₀}
    (h : Relation.EqvGen (fun u v : Reached G c₀ x₀ => A.developingGlue G u.1 v.1) u v) :
    (∀ N ∈ 𝓝 u, ∀ᶠ v' in 𝓝 v, ∃ u' ∈ N, mk G c₀ x₀ u' = mk G c₀ x₀ v') ∧
      ∀ N ∈ 𝓝 v, ∀ᶠ u' in 𝓝 u, ∃ v' ∈ N, mk G c₀ x₀ v' = mk G c₀ x₀ u' := by
  induction h with
  | rel u v h =>
    obtain ⟨⟨a, x⟩, hu⟩ := u
    obtain ⟨⟨b, y⟩, hv⟩ := v
    obtain ⟨f, γ, hγ, hz, hx⟩ := h
    have hg : IsOpenEmbedding (fun z => γ (f.toFun z)) :=
      γ.isOpenEmbedding.comp (isOpenEmbedding_hom f)
    have hxy : map (fun z => γ (f.toFun z)) (𝓝 x) = 𝓝 y :=
      (hg.map_nhds_eq x).trans (congrArg 𝓝 hx)
    refine ⟨fun N hN => ?_, fun N hN => ?_⟩
    · rw [eventually_reached]
      change ∀ᶠ y' in 𝓝 y, _
      rw [← hxy, eventually_map]
      filter_upwards [(eventually_reached _).1 hN, component_mem_nhds _ x] with z hz1 hz2 h
      exact ⟨⟨⟨a, z⟩, reached_of_mem (u := ⟨a, x⟩) hu hz2⟩, hz1 _,
        mk_eq_of_glue (glue_of_mem (u := ⟨a, x⟩) (v := ⟨b, y⟩) f γ hγ hz hz2)⟩
    · rw [eventually_reached]
      have h1 := (eventually_reached _).1 hN
      change ∀ᶠ y' in 𝓝 y, _ at h1
      rw [← hxy, eventually_map] at h1
      filter_upwards [h1, component_mem_nhds _ x] with z hz1 hz2 h
      have h2 := glue_of_mem (u := ⟨a, x⟩) (v := ⟨b, y⟩) f γ hγ hz hz2
      exact ⟨⟨⟨b, γ (f.toFun z)⟩, reached_of_glue h h2⟩, hz1 _, (mk_eq_of_glue h2).symm⟩
  | refl u =>
    exact ⟨fun N hN => Filter.mem_of_superset hN fun v hv => ⟨v, hv, rfl⟩,
      fun N hN => Filter.mem_of_superset hN fun v hv => ⟨v, hv, rfl⟩⟩
  | symm u v _ ih => exact ih.symm
  | trans u v w _ _ ih₁ ih₂ =>
    refine ⟨fun N hN => ?_, fun N hN => ?_⟩
    · filter_upwards [ih₂.1 _ (ih₁.1 N hN)] with w' ⟨v', ⟨u', hu', h1⟩, h2⟩
      exact ⟨u', hu', h1.trans h2⟩
    · filter_upwards [ih₁.2 _ (ih₂.2 N hN)] with w' ⟨v', ⟨u', hu', h1⟩, h2⟩
      exact ⟨u', hu', h1.trans h2⟩

/-- The quotient map onto the covering is open. -/
theorem isOpenMap_mk : IsOpenMap (mk G c₀ x₀) := by
  intro W hW
  refine isQuotientMap_quot_mk.isOpen_preimage.1 (isOpen_iff_mem_nhds.2 ?_)
  rintro v ⟨u, hu, huv⟩
  exact (eventually_exists_mk_eq (Quot.eqvGen_exact huv)).1 W (hW.mem_nhds hu)

variable (G c₀ x₀) in
/-- The developing map of the covering: the point `x̃` of the sheet `(ϕ, ϕŨ)` goes to `ϕ x̃`. -/
def dev : A.DevelopingCover G c₀ x₀ → H :=
  Quot.lift (fun u => value u.1) fun _ _ h => value_eq_of_glue h

/-- The developing map of the covering is a local homeomorphism. -/
theorem isLocalHomeomorph_dev [ContinuousConstSMul G H] : IsLocalHomeomorph (dev G c₀ x₀) := by
  have hval : IsOpenMap (value : Sheets G A → H) :=
    isOpenMap_sigma.2 fun a => (isOpenEmbedding_smul a.1.1 a.2).isOpenMap
  have hvalc : Continuous (value : Sheets G A → H) :=
    continuous_sigma fun a => (isOpenEmbedding_smul a.1.1 a.2).continuous
  have hcont : Continuous (dev G c₀ x₀) :=
    continuous_quot_lift _ (hvalc.comp continuous_subtype_val)
  have hopen : IsOpenMap (dev G c₀ x₀) :=
    IsOpenMap.of_comp (f := mk G c₀ x₀) continuous_quot_mk Quot.mk_surjective
      (hval.comp isOpen_reached.isOpenMap_subtype_val)
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  refine Quot.ind fun u => ?_
  obtain ⟨⟨a, x⟩, hu⟩ := u
  have : LocallyConnectedSpace a.1.1.source := a.1.1.source.2.locallyConnectedSpace
  have hW : IsOpen (Subtype.val ⁻¹' (Sigma.mk a '' connectedComponent x) : Set (Reached G c₀ x₀)) :=
    (isOpenMap_sigmaMk _ isOpen_connectedComponent).preimage continuous_subtype_val
  have hU := isOpenMap_mk _ hW
  refine ⟨_, hU.mem_nhds ⟨_, ⟨x, mem_connectedComponent, rfl⟩, rfl⟩, ?_⟩
  refine .of_continuous_injective_isOpenMap (hcont.comp continuous_subtype_val) ?_
    (hopen.comp hU.isOpenMap_subtype_val)
  rintro ⟨_, u, ⟨y, hy, hu⟩, rfl⟩ ⟨_, v, ⟨z, hz, hv⟩, rfl⟩ h
  refine Subtype.ext (congrArg (Quot.mk _) (Subtype.ext ?_))
  have h1 : value u.1 = value v.1 := h
  rw [← hu, ← hv] at h1 ⊢
  rw [show y = z from Subtype.ext (smul_left_cancel a.2 h1)]

/-- Every (G,H)-orbifold has a developing map on Thurston's covering. -/
theorem isDevelopingMap_dev (hA : A.IsGX G) :
    A.IsDevelopingMap G (OrbifoldAtlas.DevelopingCover.proj G A c₀ x₀) (dev G c₀ x₀) := by
  have : ContinuousConstSMul G H := ⟨hA.1⟩
  refine ⟨hA, isLocalHomeomorph_dev, Quot.ind ?_⟩
  rintro ⟨⟨⟨d, φ⟩, y⟩, hu⟩ c hc hy
  obtain ⟨e, he, ⟨z, hz⟩, ⟨f₁⟩, ⟨f₂⟩⟩ := A.compatible c hc d.1 d.2 (d.1.proj y) ⟨hy, y, rfl⟩
  obtain ⟨γ, hγ, hγy⟩ := (d.1.proj_eq_proj_iff (f₂.toFun z) y).1 ((f₂.proj_apply z).trans hz)
  obtain ⟨g₁, h₁⟩ := hA.2.1 d.1 d.2 γ hγ (f₂.toFun z)
  obtain ⟨g₂, h₂⟩ := hA.2.2 e he d.1 d.2 f₂ z
  obtain ⟨g₃, h₃⟩ := hA.2.2 e he c hc f₁ z
  refine ⟨φ * g₁ * g₂ * g₃⁻¹, ?_⟩
  have hg : IsOpenEmbedding (fun z => γ (f₂.toFun z)) :=
    γ.isOpenEmbedding.comp (isOpenEmbedding_hom f₂)
  rw [← (isOpenMap_mk (G := G) (c₀ := c₀) (x₀ := x₀)).map_nhds_eq
    continuous_quot_mk.continuousAt, eventually_map, eventually_reached]
  change ∀ᶠ y' in 𝓝 y, _
  rw [← (hg.map_nhds_eq z).trans (congrArg 𝓝 hγy), eventually_map]
  filter_upwards [h₂, h₃, (isOpenEmbedding_hom f₂).continuous.continuousAt.eventually h₁]
    with z' h₂ h₃ h₁ _
  refine ⟨f₁.toFun z', ?_, ?_⟩
  · exact (f₁.proj_apply z').trans ((f₂.proj_apply z').symm.trans
      ((d.1.proj_eq_proj_iff _ _).2 ⟨γ, hγ, rfl⟩))
  · change φ • (γ (f₂.toFun z') : H) = _
    rw [h₁, h₂, h₃]
    simp only [mul_smul, inv_smul_smul]

/-- **Existence.**  On Thurston's covering of any (G,H)-orbifold, with its projection, there is a
developing map. -/
theorem isDevelopingMapOnCover_dev (hA : A.IsGX G) :
    A.IsDevelopingMapOnCover G c₀ x₀ (OrbifoldAtlas.DevelopingCover.proj G A c₀ x₀)
      (dev G c₀ x₀) :=
  ⟨⟨Homeomorph.refl _, fun _ => rfl⟩, isDevelopingMap_dev hA⟩

/-! ### Quotients of the model -/

section Quotient

/-- An element of `G` that fixes the points of a nonempty open set of `H` fixes every point, as for
a group of real-analytic maps of a connected manifold. -/
def ActsRigidly (G H : Type*) [Group G] [TopologicalSpace H] [MulAction G H] : Prop :=
  ∀ g : G, ∀ U : Set H, IsOpen U → U.Nonempty → (∀ x ∈ U, g • x = x) → ∀ x : H, g • x = x

variable (G A) in
/-- The charts of the atlas are given near every point by `q` and an element of `G`. -/
def ChartsFactor (q : H → X) : Prop :=
  ∀ c ∈ A.atlas, ∀ x : c.source, ∃ g : G, ∀ᶠ y : c.source in 𝓝 x, c.proj y = q (g • (y : H))

omit [LocallyConnectedSpace H] in
/-- Near a point a transition between charts, followed by an element of the local group, is one
element of `G`; when elements of `G` are determined by their restriction to a nonempty open set, it
is one element of `G` on the whole connected piece. -/
theorem exists_forall_component (hA : A.IsGX G) (hG : ActsRigidly G H)
    {c d : OrbifoldChart P X} (hc : c ∈ A.atlas) (hd : d ∈ A.atlas) (f : c.Hom id d)
    {γ : d.source ≃ₜ d.source} (hγ : γ ∈ d.group) (x : c.source) :
    ∃ g : G, ∀ z ∈ connectedComponent x, g • (z : H) = γ (f.toFun z) := by
  have hloc : ∀ x : c.source, ∃ g : G, ∀ᶠ z : c.source in 𝓝 x, g • (z : H) = γ (f.toFun z) := by
    intro x
    obtain ⟨g₁, h₁⟩ := hA.2.1 d hd γ hγ (f.toFun x)
    obtain ⟨g₂, h₂⟩ := hA.2.2 c hc d hd f x
    refine ⟨g₁ * g₂, ?_⟩
    filter_upwards [h₂, (isOpenEmbedding_hom f).continuous.continuousAt.eventually h₁] with z h₂ h₁
    rw [h₁, h₂, mul_smul]
  obtain ⟨g, hg⟩ := hloc x
  refine ⟨g, fun z hz => ?_⟩
  have hS : IsClopen {z : c.source | ∀ᶠ w : c.source in 𝓝 z, g • (w : H) = γ (f.toFun w)} := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_),
      isOpen_iff_mem_nhds.2 fun z hz => eventually_eventually_nhds.2 hz⟩
    obtain ⟨g', hg'⟩ := hloc z
    filter_upwards [eventually_eventually_nhds.2 hg'] with w hw hw'
    obtain ⟨U, hU, hUo, hwU⟩ := eventually_nhds_iff.1 (hw.and hw')
    have h1 := hG (g⁻¹ * g') (Subtype.val '' U) (c.source.2.isOpenMap_subtype_val U hUo)
      ⟨w, w, hwU, rfl⟩ (by
        rintro _ ⟨v, hv, rfl⟩
        rw [mul_smul, (hU v hv).1, ← (hU v hv).2, inv_smul_smul])
    refine hz ?_
    filter_upwards [hg'] with v hv
    have h2 := h1 v
    rw [mul_smul, inv_smul_eq_iff] at h2
    rw [← h2, hv]
  exact (hS.connectedComponent_subset hg hz).self_of_nhds

/-- If on a nonempty open set of a Baire space a map agrees at each point with one of countably
many maps, then it agrees with one of them on a nonempty open set. -/
theorem exists_isOpen_eqOn {ι Y Z : Type*} [Countable ι] [TopologicalSpace Y] [BaireSpace Y]
    [TopologicalSpace Z] [T2Space Z] {N : Set Y} (hN : IsOpen N) (hne : N.Nonempty)
    {α : ι → Y → Z} {β : Y → Z} (hα : ∀ i, Continuous (α i)) (hβ : Continuous β)
    (h : ∀ y ∈ N, ∃ i, α i y = β y) :
    ∃ i, ∃ U ⊆ N, IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U, α i y = β y := by
  have : BaireSpace N := hN.baireSpace
  have : Nonempty N := hne.to_subtype
  obtain ⟨i, hi⟩ := nonempty_interior_of_iUnion_of_closed (X := N)
    (f := fun i => {y : N | α i y = β y})
    (fun i => isClosed_eq ((hα i).comp continuous_subtype_val) (hβ.comp continuous_subtype_val))
    (iUnion_eq_univ_iff.2 fun y => h y y.2)
  refine ⟨i, Subtype.val '' interior {y : N | α i y = β y}, ?_,
    hN.isOpenMap_subtype_val _ isOpen_interior, hi.image _, ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact y.2
  · rintro _ ⟨y, hy, rfl⟩
    exact interior_subset (s := {y : N | α i y = β y}) hy

/-- The chart map of the sheet `(ϕ, ϕŨ)` near the point `x̃` is the map `q ∘ g₀` on the model, read
through `ϕ`. -/
def Fits (q : H → X) (g₀ : G) (u : Sheets G A) : Prop :=
  ∀ᶠ z : u.1.1.1.source in 𝓝 u.2, u.1.1.1.proj z = q (g₀ • u.1.2 • (z : H))

variable [T2Space H] [BaireSpace H] {q : H → X} {Γ : Subgroup G} [Countable Γ]

omit [LocallyConnectedSpace H] in
/-- Two elements of `G` that agree over `X` on a nonempty open set agree over `X`. -/
theorem quotient_rigid (hA : A.IsGX G) (hG : ActsRigidly G H)
    (hq : ∀ a b, q a = q b ↔ ∃ k ∈ Γ, k • a = b) {g g' : G} {N : Set H} (hN : IsOpen N)
    (hne : N.Nonempty) (h : ∀ y ∈ N, q (g • y) = q (g' • y)) (y : H) : q (g • y) = q (g' • y) := by
  obtain ⟨k, U, -, hUo, hUne, hU⟩ := exists_isOpen_eqOn (ι := Γ) hN hne
    (α := fun k y => ((k : G) * g) • y) (β := fun y => g' • y) (fun k => hA.1 _) (hA.1 g')
    (fun y hy => by
      obtain ⟨k, hk, hk'⟩ := (hq _ _).1 (h y hy)
      exact ⟨⟨k, hk⟩, by rw [mul_smul]; exact hk'⟩)
  have h1 := hG (g'⁻¹ * (k * g)) U hUo hUne (fun x hx => by rw [mul_smul, hU x hx, inv_smul_smul]) y
  rw [mul_smul, inv_smul_eq_iff, mul_smul] at h1
  exact (hq _ _).2 ⟨k, k.2, h1⟩

omit [T2Space H] [BaireSpace H] in
/-- Sheets that are glued at a point are read through the same map on the model there. -/
theorem fits_iff_of_glue {g₀ : G} {u v : Sheets G A} (h : A.developingGlue G u v) :
    Fits q g₀ u ↔ Fits q g₀ v := by
  obtain ⟨f, γ, hγ, hz, hx⟩ := h
  have hg : IsOpenEmbedding (fun z => γ (f.toFun z)) :=
    γ.isOpenEmbedding.comp (isOpenEmbedding_hom f)
  rw [Fits, Fits, ← (hg.map_nhds_eq u.2).trans (congrArg 𝓝 hx), eventually_map]
  refine eventually_congr ?_
  filter_upwards [component_mem_nhds _ u.2] with z hz'
  have h1 := hz z hz'
  rw [mul_smul, inv_smul_eq_iff] at h1
  rw [← h1, ← (v.1.1.1.proj_eq_proj_iff _ _).2 ⟨γ, hγ, rfl⟩, f.proj_apply]
  rfl

omit [LocallyConnectedSpace H] in
/-- A connected piece of a sheet is read through the same map on the model at all its points. -/
theorem fits_of_mem_component (hA : A.IsGX G) (hG : ActsRigidly G H)
    (hq : ∀ a b, q a = q b ↔ ∃ k ∈ Γ, k • a = b)
    (hc : ChartsFactor G A q)
    {g₀ : G} {u : Sheets G A} (h : Fits q g₀ u) {x : u.1.1.1.source}
    (hx : x ∈ connectedComponent u.2) : Fits q g₀ ⟨u.1, x⟩ := by
  have hS : IsClopen {z : u.1.1.1.source | Fits q g₀ ⟨u.1, z⟩} := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_),
      isOpen_iff_mem_nhds.2 fun z hz => eventually_eventually_nhds.2 hz⟩
    obtain ⟨g', hg'⟩ := hc _ u.1.1.2 z
    filter_upwards [eventually_eventually_nhds.2 hg'] with w hw hw'
    obtain ⟨U, hU, hUo, hwU⟩ := eventually_nhds_iff.1 (hw.and hw')
    have h1 := quotient_rigid hA hG hq (g := g') (g' := g₀ * u.1.2)
      (u.1.1.1.source.2.isOpenMap_subtype_val U hUo) ⟨w, w, hwU, rfl⟩ (by
        rintro _ ⟨v, hv, rfl⟩
        rw [← (hU v hv).1, (hU v hv).2, mul_smul])
    refine hz ?_
    filter_upwards [hg'] with v hv
    rw [hv, h1, mul_smul]
  exact hS.connectedComponent_subset h hx

/-- The reached points are all read through one map on the model. -/
theorem fits_of_reached (hA : A.IsGX G) (hG : ActsRigidly G H)
    (hq : ∀ a b, q a = q b ↔ ∃ k ∈ Γ, k • a = b)
    (hc : ChartsFactor G A q)
    {g₀ : G} (h₀ : Fits q g₀ (⟨(c₀, 1), x₀⟩ : Sheets G A)) {u : Sheets G A}
    (hu : Relation.ReflTransGen (A.developingStep G) ⟨(c₀, 1), x₀⟩ u) : Fits q g₀ u := by
  induction hu with
  | refl => exact h₀
  | tail _ h ih =>
    rcases h with h | h | h
    · rw [connectedComponent_sigma] at h
      obtain ⟨x, hx, rfl⟩ := h
      exact fits_of_mem_component hA hG hq hc ih hx
    · exact (fits_iff_of_glue h).1 ih
    · exact (fits_iff_of_glue h).2 ih

/-- Two points of sheets over the same point of the model are joined by inclusions of sheets. -/
theorem exists_glue_of_value_eq (hA : A.IsGX G) (hG : ActsRigidly G H)
    {g₀ : G} {u v : Sheets G A} (hu : Fits q g₀ u) (hv : Fits q g₀ v)
    (huv : value u = value v) :
    ∃ w w', A.developingGlue G w u ∧ A.developingGlue G w w' ∧ A.developingGlue G w' v := by
  obtain ⟨⟨d, φ⟩, y⟩ := u
  obtain ⟨⟨c, χ⟩, x⟩ := v
  have huv : φ • (y : H) = χ • (x : H) := huv
  have h1 : d.1.proj y = c.1.proj x := by
    have h1 : d.1.proj y = q (g₀ • φ • (y : H)) := hu.self_of_nhds
    have h2 : c.1.proj x = q (g₀ • χ • (x : H)) := hv.self_of_nhds
    rw [h1, h2, huv]
  obtain ⟨e, he, ⟨z, hz⟩, ⟨f₁⟩, ⟨f₂⟩⟩ :=
    A.compatible d.1 d.2 c.1 c.2 (d.1.proj y) ⟨⟨y, rfl⟩, x, h1.symm⟩
  obtain ⟨γ₁, hγ₁, hy⟩ := (d.1.proj_eq_proj_iff (f₁.toFun z) y).1 ((f₁.proj_apply z).trans hz)
  obtain ⟨γ₂, hγ₂, hx⟩ :=
    (c.1.proj_eq_proj_iff (f₂.toFun z) x).1 ((f₂.proj_apply z).trans (hz.trans h1))
  obtain ⟨g₁, hg₁⟩ := exists_forall_component hA hG he d.2 f₁ hγ₁ z
  obtain ⟨g₂, hg₂⟩ := exists_forall_component hA hG he c.2 f₂ hγ₂ z
  have hw : A.developingGlue G ⟨(⟨e, he⟩, φ * g₁), z⟩ ⟨(d, φ), y⟩ :=
    ⟨f₁, γ₁, hγ₁, fun w hw => by rw [inv_mul_cancel_left]; exact hg₁ w hw, hy⟩
  have hw' : A.developingGlue G ⟨(⟨e, he⟩, χ * g₂), z⟩ ⟨(c, χ), x⟩ :=
    ⟨f₂, γ₂, hγ₂, fun w hw => by rw [inv_mul_cancel_left]; exact hg₂ w hw, hx⟩
  refine ⟨_, _, hw, ?_, hw'⟩
  have h2 : (φ * g₁) • (z : H) = (χ * g₂) • (z : H) :=
    (value_eq_of_glue hw).trans (huv.trans (value_eq_of_glue hw').symm)
  set ψ := φ * g₁
  set ψ' := χ * g₂
  have hδ : (ψ'⁻¹ * ψ) • (z : H) = z := by rw [mul_smul, h2, inv_smul_smul]
  have hfu : ∀ᶠ p : e.source in 𝓝 z, e.proj p = q (g₀ • ψ • (p : H)) := (fits_iff_of_glue hw).2 hu
  have hfv : ∀ᶠ p : e.source in 𝓝 z, e.proj p = q (g₀ • ψ' • (p : H)) :=
    (fits_iff_of_glue hw').2 hv
  -- near `z` the map `ψ'⁻¹ ψ` is at each point given by an element of the local group
  have hloc : ∀ᶠ p : e.source in 𝓝 z, ∃ γ : e.group,
      ((γ : e.source ≃ₜ e.source) p : H) = (ψ'⁻¹ * ψ) • (p : H) := by
    have hcont : Tendsto (fun p : e.source => (ψ'⁻¹ * ψ) • (p : H)) (𝓝 z) (𝓝 (z : H)) := by
      have h := ((hA.1 (ψ'⁻¹ * ψ)).comp continuous_subtype_val).tendsto z
      rwa [Function.comp_apply, hδ] at h
    have h3 : ∀ᶠ p : H in 𝓝 (z : H), ∀ hp : p ∈ e.source, e.proj ⟨p, hp⟩ = q (g₀ • ψ' • p) := by
      rw [nhds_subtype_eq_comap, eventually_comap] at hfv
      exact hfv.mono fun p hp hp' => hp ⟨p, hp'⟩ rfl
    filter_upwards [hfu, hcont.eventually h3, hcont.eventually (e.source.2.mem_nhds z.2)]
      with p hp hp' hmem
    obtain ⟨γ, hγ, h⟩ := (e.proj_eq_proj_iff p ⟨(ψ'⁻¹ * ψ) • (p : H), hmem⟩).1 (by
      rw [hp, hp' hmem, mul_smul ψ'⁻¹ ψ, smul_inv_smul])
    exact ⟨⟨γ, hγ⟩, congrArg Subtype.val h⟩
  obtain ⟨N, hN, hNo, hzN⟩ := eventually_nhds_iff.1 (hloc.and (component_mem_nhds e z))
  have : BaireSpace e.source := e.source.2.baireSpace
  have := e.finite_group
  obtain ⟨γ, U, hUN, hUo, ⟨p₀, hp₀⟩, hU⟩ := exists_isOpen_eqOn (ι := e.group) hNo ⟨z, hzN⟩
    (α := fun γ p => ((γ : e.source ≃ₜ e.source) p : H)) (β := fun p => (ψ'⁻¹ * ψ) • (p : H))
    (fun γ => continuous_subtype_val.comp (γ : e.source ≃ₜ e.source).continuous)
    ((hA.1 _).comp continuous_subtype_val) (fun p hp => (hN p hp).1)
  obtain ⟨g, hg⟩ := exists_forall_component hA hG he he (idHom e) γ.2 z
  have hgδ : ∀ p : H, (ψ'⁻¹ * ψ) • p = g • p := by
    intro p
    have h := hG (g⁻¹ * (ψ'⁻¹ * ψ)) (Subtype.val '' U) (e.source.2.isOpenMap_subtype_val U hUo)
      ⟨p₀, p₀, hp₀, rfl⟩ (by
        rintro _ ⟨v, hv, rfl⟩
        rw [mul_smul, ← hU v hv, inv_smul_eq_iff]
        exact (hg v (hN v (hUN hv)).2).symm) p
    rwa [mul_smul, inv_smul_eq_iff] at h
  exact ⟨idHom e, γ, γ.2, fun p hp => (hgδ p).trans (hg p hp),
    Subtype.ext ((hg z mem_connectedComponent).symm.trans ((hgδ z).symm.trans hδ))⟩

/-- The developing map of a quotient of the model is one-to-one and onto. -/
theorem bijective_dev [ConnectedSpace H] (hA : A.IsGX G) (hG : ActsRigidly G H)
    (hq : ∀ a b, q a = q b ↔ ∃ k ∈ Γ, k • a = b)
    (hc : ChartsFactor G A q)
    {g₀ : G} (h₀ : Fits q g₀ (⟨(c₀, 1), x₀⟩ : Sheets G A)) :
    Function.Bijective (dev G c₀ x₀) := by
  have : ContinuousConstSMul G H := ⟨hA.1⟩
  have hfits := fun u (hu : Relation.ReflTransGen (A.developingStep G) ⟨(c₀, 1), x₀⟩ u) =>
    fits_of_reached hA hG hq hc h₀ hu
  constructor
  · refine Quot.ind fun u => Quot.ind fun v h => ?_
    obtain ⟨w, w', h1, h2, h3⟩ := exists_glue_of_value_eq hA hG (hfits _ u.2) (hfits _ v.2) h
    have hw := reached_of_glue_symm u.2 h1
    have hw' := reached_of_glue_symm v.2 h3
    exact (mk_eq_of_glue (u := ⟨w, hw⟩) h1).symm.trans
      ((mk_eq_of_glue (u := ⟨w, hw⟩) (v := ⟨w', hw'⟩) h2).trans (mk_eq_of_glue h3))
  · refine range_eq_univ.1 (IsClopen.eq_univ ⟨?_, (isLocalHomeomorph_dev).isOpenMap.isOpen_range⟩
      ⟨_, mk G c₀ x₀ ⟨_, .refl⟩, rfl⟩)
    refine isClosed_of_closure_subset fun h hh => ?_
    obtain ⟨c, hcA, x, hx⟩ := A.covers (q (g₀ • h))
    obtain ⟨g, hg⟩ := hc c hcA x
    obtain ⟨k, hk, hkg⟩ := (hq _ _).1 (hg.self_of_nhds.symm.trans hx)
    have hv : Fits q g₀ (⟨(⟨c, hcA⟩, g₀⁻¹ * (k * g)), x⟩ : Sheets G A) := by
      filter_upwards [hg] with y hy
      rw [hy, mul_smul g₀⁻¹, smul_inv_smul, mul_smul]
      exact (hq _ _).2 ⟨k, hk, rfl⟩
    have hval : (g₀⁻¹ * (k * g)) • (x : H) = h := by
      rw [mul_smul, mul_smul, hkg, inv_smul_smul]
    have hopen :
        (fun y : c.source => (g₀⁻¹ * (k * g)) • (y : H)) '' connectedComponent x ∈ 𝓝 h := by
      rw [← hval]
      exact (isOpenEmbedding_smul c (g₀⁻¹ * (k * g))).isOpenMap.image_mem_nhds
        (component_mem_nhds c x)
    obtain ⟨_, ⟨y, hy, rfl⟩, q', hu⟩ := mem_closure_iff_nhds.1 hh _ hopen
    obtain ⟨u, rfl⟩ := Quot.exists_rep q'
    obtain ⟨w, w', h1, h2, h3⟩ := exists_glue_of_value_eq hA hG (hfits _ u.2)
      (fits_of_mem_component hA hG hq hc hv hy) hu
    have hr := reached_of_glue (reached_of_glue (reached_of_glue_symm u.2 h1) h2) h3
    exact ⟨mk G c₀ x₀ ⟨_, reached_of_mem hr (x := x) (by
      rw [← connectedComponent_eq hy]; exact mem_connectedComponent)⟩, hval⟩

/-- **Quotients of the model.**  Let `G` act rigidly on the connected space `H`, let `Γ` be a
countable subgroup of `G`, and let `A` be a (G,H)-structure on the quotient `q : H → H/Γ` whose
charts are given near every point by `q` and an element of `G`.  Then Thurston's covering is `q`
itself, and the identity of `H` is a developing map on it. -/
theorem isDevelopingMapOnCover_quotient [ConnectedSpace H] (hA : A.IsGX G) (hG : ActsRigidly G H)
    (hq : ∀ a b, q a = q b ↔ ∃ k ∈ Γ, k • a = b)
    (hc : ChartsFactor G A q)
    (c₀ : A.atlas) (x₀ : c₀.1.source) : A.IsDevelopingMapOnCover G c₀ x₀ q id := by
  have : ContinuousConstSMul G H := ⟨hA.1⟩
  obtain ⟨g₀, hg₀⟩ := hc c₀ c₀.2 x₀
  have h₀ : Fits q g₀ (⟨(c₀, 1), x₀⟩ : Sheets G A) := by
    filter_upwards [hg₀] with y hy
    rw [hy, one_smul]
  let e := (isLocalHomeomorph_dev (G := G) (c₀ := c₀) (x₀ := x₀)).toHomeomorphOfBijective
    (bijective_dev hA hG hq hc h₀)
  refine ⟨⟨(e.trans (Homeomorph.smul g₀)).symm, fun m => ?_⟩, hA,
    (Homeomorph.refl H).isLocalHomeomorph, ?_⟩
  · obtain ⟨u, rfl⟩ := (e.trans (Homeomorph.smul g₀)).surjective m
    rw [Homeomorph.symm_apply_apply]
    revert u
    exact Quot.ind fun u => (fits_of_reached hA hG hq hc h₀ u.2).self_of_nhds
  · rintro m c hcA ⟨x, hx⟩
    obtain ⟨g, hg⟩ := hc c hcA x
    obtain ⟨k, hk, hkg⟩ := (hq _ _).1 (hg.self_of_nhds.symm.trans hx)
    refine ⟨k * g, ?_⟩
    rw [← hkg, ← mul_smul]
    change ∀ᶠ m' in 𝓝 ((fun y : c.source => (k * g) • (y : H)) x), _
    rw [← (isOpenEmbedding_smul c (k * g)).map_nhds_eq, eventually_map]
    filter_upwards [hg] with y hy
    exact ⟨y, by rw [hy, mul_smul]; exact (hq _ _).2 ⟨k, hk, rfl⟩, rfl⟩

end Quotient

end Developing

section Translation

variable {X : Type u} [TopologicalSpace X] {q : ℝ → X}

/-- A continuous map between translation charts over `X` is a translation near every point. -/
theorem eventually_eq_translation (hq : IsLocalHomeomorph q)
    (hper : ∀ a b t, q a = q b → q (t + a) = q (t + b))
    {c d : OrbifoldChart (continuousGroupoid ℝ) X} (hc : IsTranslationChart q c)
    (hd : IsTranslationChart q d) {θ : c.source → d.source} (hθ : Continuous θ)
    (h : ∀ y, d.proj (θ y) = c.proj y) (x : c.source) :
    ∀ᶠ y : c.source in 𝓝 x, (θ y : ℝ) = θ x - x + y := by
  obtain ⟨t, ht⟩ := hc x
  obtain ⟨s, hs⟩ := hd (θ x)
  obtain ⟨U, hU, hinj⟩ := exists_injOn hq (s + θ x)
  have h0 : q (t + x) = q (s + θ x) := ht.self_of_nhds.symm.trans ((h x).symm.trans hs.self_of_nhds)
  have h1 : ∀ᶠ y : c.source in 𝓝 x, s + (θ y : ℝ) ∈ U :=
    ((continuous_const_add s).comp (continuous_subtype_val.comp hθ)).continuousAt.eventually hU
  have h2 : ∀ᶠ y : c.source in 𝓝 x, s + (θ x - x + y : ℝ) ∈ U := by
    have hcont : Tendsto (fun y : c.source => s + (θ x - x + y : ℝ)) (𝓝 x) (𝓝 (s + θ x)) := by
      have h := ((continuous_const_add s).comp
        ((continuous_const_add (θ x - x : ℝ)).comp continuous_subtype_val)).tendsto x
      simp only [Function.comp_apply, sub_add_cancel] at h
      exact h
    exact hcont.eventually hU
  filter_upwards [ht, hθ.continuousAt.eventually hs, h1, h2] with y hy hy' hy1 hy2
  refine add_left_cancel (hinj hy1 hy2 ?_)
  rw [← hy', h, hy]
  have h3 := hper _ _ (y - x) h0
  rwa [show (y : ℝ) - x + (t + x) = t + y by ring,
    show (y : ℝ) - x + (s + θ x) = s + (θ x - x + y) by ring] at h3

/-- An orbifold whose charts are all translation charts is a (G,H)-orbifold for the group of
translations. -/
theorem isGX_of_isTranslationChart (hq : IsLocalHomeomorph q)
    (hper : ∀ a b t, q a = q b → q (t + a) = q (t + b))
    {A : OrbifoldAtlas (continuousGroupoid ℝ) X} (hA : ∀ c ∈ A.atlas, IsTranslationChart q c) :
    A.IsGX (Multiplicative ℝ) := by
  refine ⟨fun g => continuous_const_add g.toAdd, fun c hc γ hγ x => ?_, fun c hc d hd f x => ?_⟩
  · exact ⟨.ofAdd (γ x - x), eventually_eq_translation hq hper (hA c hc) (hA c hc) γ.continuous
      (fun y => ((c.proj_eq_proj_iff y (γ y)).2 ⟨γ, hγ, rfl⟩).symm) x⟩
  · exact ⟨.ofAdd (f.toFun x - x), eventually_eq_translation hq hper (hA c hc) (hA d hd)
      (isOpenEmbedding_hom f).continuous f.proj_apply x⟩

/-- The full translation structure is a (G,H)-structure for the group of translations. -/
theorem isGX_translationAtlas [T2Space X] (hq : IsLocalHomeomorph q) (hsurj : Function.Surjective q)
    (hper : ∀ a b t, q a = q b → q (t + a) = q (t + b)) :
    (translationAtlas hq hsurj hper).IsGX (Multiplicative ℝ) :=
  isGX_of_isTranslationChart hq hper fun _ hc => hc

end Translation

section Mirror

/-- The reflection of the line, as a homeomorphism of the open set of all its points. -/
def reflection : (⊤ : Opens ℝ) ≃ₜ (⊤ : Opens ℝ) where
  toFun y := ⟨-y, trivial⟩
  invFun y := ⟨-y, trivial⟩
  left_inv y := Subtype.ext (neg_neg (y : ℝ))
  right_inv y := Subtype.ext (neg_neg (y : ℝ))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The reflection is its own inverse. -/
theorem reflection_mul_self : reflection * reflection = 1 :=
  Homeomorph.ext fun y => Subtype.ext (neg_neg (y : ℝ))

/-- The chart of the half-line `[0, ∞)` with its mirror at the origin: the line with the group of
the reflection, and the absolute value as the projection. -/
def mirrorChart : OrbifoldChart (continuousGroupoid ℝ) ℝ≥0 where
  source := ⊤
  group :=
    { carrier := {1, reflection}
      one_mem' := Or.inl rfl
      mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> simp [reflection_mul_self]
      inv_mem' := by
        rintro a (rfl | rfl) <;> simp [inv_eq_of_mul_eq_one_right reflection_mul_self] }
  finite_group := ((Set.finite_singleton reflection).insert 1).to_subtype
  group_mem g _ := ⟨((Homeomorph.Set.univ ℝ).symm.trans
    (g.trans (Homeomorph.Set.univ ℝ))).toOpenPartialHomeomorph,
    mem_groupoid_of_pregroupoid.2 ⟨trivial, trivial⟩, by simp, fun _ => rfl⟩
  interior_fixedPoints := by
    rintro g (rfl | rfl) hne
    · exact absurd rfl hne
    · have h1 : Subtype.val '' interior {y : (⊤ : Opens ℝ) | reflection y = y} ⊆ interior {0} := by
        refine interior_maximal ?_ (isOpen_univ.isOpenMap_subtype_val _ isOpen_interior)
        rintro _ ⟨y, hy, rfl⟩
        have h2 : y ∈ {y : (⊤ : Opens ℝ) | reflection y = y} := interior_subset hy
        exact self_eq_neg.1 (congrArg Subtype.val h2).symm
      rwa [interior_singleton, subset_empty_iff, image_eq_empty] at h1
  proj y := ‖(y : ℝ)‖₊
  continuous_proj := continuous_nnnorm.comp continuous_subtype_val
  isOpenMap_proj U hU := by
    have h1 : IsOpen (Subtype.val '' U : Set ℝ) := isOpen_univ.isOpenMap_subtype_val _ hU
    convert (h1.union (h1.preimage continuous_neg)).preimage continuous_coe using 1
    ext r
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases le_total 0 (y : ℝ) with h | h
      · exact Or.inl ⟨y, hy, (Real.norm_of_nonneg h).symm⟩
      · exact Or.inr ⟨y, hy, by simp [abs_of_nonpos h]⟩
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, hy, NNReal.eq (by simp [h])⟩
      · exact ⟨y, hy, NNReal.eq (by simp [h])⟩
  proj_eq_proj_iff x y := by
    rw [← NNReal.coe_inj, coe_nnnorm, coe_nnnorm, Real.norm_eq_abs, Real.norm_eq_abs, abs_eq_abs]
    constructor
    · rintro (h | h)
      · exact ⟨1, Or.inl rfl, Subtype.ext h⟩
      · exact ⟨reflection, Or.inr rfl, Subtype.ext (neg_eq_iff_eq_neg.2 h)⟩
    · rintro ⟨g, rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (neg_neg (x : ℝ)).symm

/-- The half-line with its mirror, as an orbifold with a single chart. -/
def mirrorAtlas : OrbifoldAtlas (continuousGroupoid ℝ) ℝ≥0 where
  atlas := {mirrorChart}
  t2Space := inferInstance
  covers r := ⟨mirrorChart, rfl, (⟨r, trivial⟩ : (⊤ : Opens ℝ)),
    NNReal.eq (Real.norm_of_nonneg r.2)⟩
  compatible := by
    rintro c rfl d rfl x hx
    exact ⟨mirrorChart, rfl, hx.1, ⟨idHom _⟩, ⟨idHom _⟩⟩

/-- An embedding of the mirror chart in itself is the identity or the reflection. -/
theorem mirrorHom_eq (f : mirrorChart.Hom id mirrorChart) :
    ∃ g : ℤˣ, ∀ y : mirrorChart.source, (f.toFun y : ℝ) = g • (y : ℝ) := by
  set F : ℝ → ℝ := fun y => f.toFun (⟨y, trivial⟩ : (⊤ : Opens ℝ)) with hF
  have hcont : Continuous F := continuous_subtype_val.comp ((isOpenEmbedding_hom f).continuous.comp
    (continuous_id.subtype_mk _))
  have hinj : Function.Injective F := fun y z h =>
    congrArg Subtype.val ((isOpenEmbedding_hom f).injective (Subtype.ext h))
  have habs : ∀ y, |F y| = |y| := fun y =>
    congrArg NNReal.toReal (f.proj_apply (⟨y, trivial⟩ : (⊤ : Opens ℝ)))
  -- on each side of the origin the sign of `F y / y` is constant
  have hsign : ∀ S : Set ℝ, IsPreconnected S → 0 ∉ S → ∀ y ∈ S, ∀ z ∈ S, F y / y = F z / z := by
    intro S hS h0 y hy z hz
    have hT : (({1, -1} : Set ℝ)).Finite := by simp
    refine hS.constant_of_mapsTo hT.isDiscrete (f := fun y => F y / y)
      (hcont.continuousOn.div continuousOn_id fun y hy h => h0 (h ▸ hy)) (fun y hy => ?_) hy hz
    have hy0 : y ≠ 0 := fun h => h0 (h ▸ hy)
    rcases abs_eq_abs.1 (habs y) with h | h
    · exact Or.inl (by simp [h, hy0])
    · exact Or.inr (by simp [h, hy0])
  have hpos := hsign (Ioi 0) isPreconnected_Ioi self_notMem_Ioi
  have hneg := hsign (Iio 0) isPreconnected_Iio self_notMem_Iio
  have h0 : F 0 = 0 := abs_eq_zero.1 ((habs 0).trans abs_zero)
  have h1 : F 1 ≠ F (-1) := fun h => by
    have := hinj h
    norm_num at this
  have key : ∀ ε : ℝ, F 1 = ε → F (-1) = -ε → ∀ y, F y = ε * y := by
    intro ε hp hn y
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · have h := hneg y hy (-1) (by simp)
      rw [hn, div_eq_iff hy.ne] at h
      rw [h]
      ring
    · rw [h0, mul_zero]
    · have h := hpos y hy 1 (by simp)
      rwa [hp, div_one, div_eq_iff hy.ne'] at h
  have ha1 := habs 1
  have hb1 := habs (-1)
  rw [abs_neg, abs_one] at hb1
  rw [abs_one] at ha1
  rcases eq_or_eq_neg_of_abs_eq ha1 with ha | ha <;>
    rcases eq_or_eq_neg_of_abs_eq hb1 with hb | hb
  · exact absurd (ha.trans hb.symm) h1
  · exact ⟨1, fun y => (key 1 ha hb y).trans (by simp)⟩
  · exact ⟨-1, fun y => (key (-1) ha (by rw [hb, neg_neg]) y).trans (by simp [Units.smul_def])⟩
  · exact absurd (ha.trans hb.symm) h1

/-- The half-line with its mirror is a (G,H)-orbifold for the group of the reflection. -/
theorem isGX_mirrorAtlas : mirrorAtlas.IsGX ℤˣ := by
  refine ⟨fun g => ?_, ?_, ?_⟩
  · exact continuous_const_smul g
  · rintro c rfl γ (rfl | rfl) x
    · exact ⟨1, Eventually.of_forall fun y => (one_smul _ _).symm⟩
    · exact ⟨-1, Eventually.of_forall fun y => by
        change -(y : ℝ) = _
        simp [Units.smul_def]⟩
  · rintro c rfl d rfl f x
    obtain ⟨g, hg⟩ := mirrorHom_eq f
    exact ⟨g, Eventually.of_forall hg⟩

/-- The covering of the half-line with its mirror is the line, on which the identity is a developing
map. -/
theorem isDevelopingMapOnCover_mirrorAtlas (c₀ : mirrorAtlas.atlas) (x₀ : c₀.1.source) :
    mirrorAtlas.IsDevelopingMapOnCover ℤˣ c₀ x₀ (fun y : ℝ => ‖y‖₊) id := by
  refine isDevelopingMapOnCover_quotient (Γ := ⊤) isGX_mirrorAtlas ?_ ?_ ?_ c₀ x₀
  · intro g U hU hne h x
    rcases Int.units_eq_one_or g with rfl | rfl
    · exact one_smul _ x
    · have h1 : U ⊆ {0} := fun y hy => by
        have := h y hy
        simp only [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul] at this
        exact self_eq_neg.1 this.symm
      have h2 := hU.subset_interior_iff.2 h1
      rw [interior_singleton, subset_empty_iff] at h2
      exact absurd h2 hne.ne_empty
  · intro a b
    rw [← NNReal.coe_inj, coe_nnnorm, coe_nnnorm, Real.norm_eq_abs, Real.norm_eq_abs, abs_eq_abs]
    constructor
    · rintro (h | h)
      · exact ⟨1, trivial, by rw [one_smul, h]⟩
      · exact ⟨-1, trivial, by simp [Units.smul_def, h]⟩
    · rintro ⟨k, -, rfl⟩
      rcases Int.units_eq_one_or k with rfl | rfl
      · exact Or.inl (one_smul _ a).symm
      · exact Or.inr (by simp [Units.smul_def])
  · rintro c rfl x
    exact ⟨1, Eventually.of_forall fun y => by rw [one_smul]; rfl⟩

end Mirror

section Examples

/-- A translation of the line that fixes a point is the identity. -/
theorem translation_rigid (g : Multiplicative ℝ) (U : Set ℝ) (_ : IsOpen U) (hne : U.Nonempty)
    (h : ∀ x ∈ U, g • x = x) (x : ℝ) : g • x = x := by
  obtain ⟨y, hy⟩ := hne
  have h1 : g.toAdd + y = y := h y hy
  have h2 : g.toAdd = 0 := by linarith
  change g.toAdd + x = x
  rw [h2, zero_add]

/-- The line with its full translation structure, the charts of which need not be connected, is its
own covering, and the identity is a developing map. -/
theorem isDevelopingMapOnCover_line (c₀ : lineAtlas.atlas) (x₀ : c₀.1.source) :
    lineAtlas.IsDevelopingMapOnCover (Multiplicative ℝ) c₀ x₀ (id : ℝ → ℝ) id := by
  refine isDevelopingMapOnCover_quotient (Γ := ⊥) (isGX_translationAtlas _ _ _) translation_rigid
    (fun a b => ⟨fun h => ⟨1, Subgroup.one_mem _, by rw [one_smul]; exact h⟩, ?_⟩) ?_ c₀ x₀
  · rintro ⟨k, hk, rfl⟩
    rw [Subgroup.mem_bot.1 hk, one_smul]
  · intro c hc x
    obtain ⟨t, ht⟩ := hc x
    exact ⟨.ofAdd t, ht⟩

/-- The covering of the circle with any atlas of translation charts is the line, on which the
identity is a developing map. -/
theorem isDevelopingMapOnCover_of_isTranslationChart
    {A : OrbifoldAtlas (continuousGroupoid ℝ) (AddCircle (1 : ℝ))}
    (hA : ∀ c ∈ A.atlas, IsTranslationChart ((↑) : ℝ → AddCircle (1 : ℝ)) c) (c₀ : A.atlas)
    (x₀ : c₀.1.source) :
    A.IsDevelopingMapOnCover (Multiplicative ℝ) c₀ x₀ ((↑) : ℝ → AddCircle (1 : ℝ)) id := by
  have : Countable (AddSubgroup.toSubgroup (AddSubgroup.zmultiples (1 : ℝ))) :=
    inferInstanceAs (Countable (AddSubgroup.zmultiples (1 : ℝ)))
  refine isDevelopingMapOnCover_quotient
    (Γ := AddSubgroup.toSubgroup (AddSubgroup.zmultiples (1 : ℝ)))
    (isGX_of_isTranslationChart (AddCircle.isLocalHomeomorph_coe 1)
      (fun a b t h => by rw [AddCircle.coe_add, AddCircle.coe_add, h]) hA)
    translation_rigid (fun a b => ?_) ?_ c₀ x₀
  · rw [QuotientAddGroup.eq]
    constructor
    · intro h
      exact ⟨.ofAdd (-a + b), h, show -a + b + a = b by ring⟩
    · rintro ⟨k, hk, rfl⟩
      have h1 : -a + (k.toAdd + a) = k.toAdd := by ring
      exact h1.symm ▸ hk
  · intro c hc x
    obtain ⟨t, ht⟩ := hA c hc x
    exact ⟨.ofAdd t, ht⟩

/-- The covering of the circle with its full translation structure is the line, on which the
identity is a developing map. -/
theorem isDevelopingMapOnCover_circle (c₀ : circleAtlas.atlas) (x₀ : c₀.1.source) :
    circleAtlas.IsDevelopingMapOnCover (Multiplicative ℝ) c₀ x₀
      ((↑) : ℝ → AddCircle (1 : ℝ)) id :=
  isDevelopingMapOnCover_of_isTranslationChart (A := circleAtlas) (fun _ hc => hc) c₀ x₀

/-- The circle is not its own covering: no map on it is a developing map over the identity. -/
theorem not_isDevelopingMapOnCover_circle (c₀ : circleAtlas.atlas) (x₀ : c₀.1.source)
    (D : AddCircle (1 : ℝ) → ℝ) :
    ¬ circleAtlas.IsDevelopingMapOnCover (Multiplicative ℝ) c₀ x₀ id D := by
  rintro ⟨⟨e, -⟩, -⟩
  obtain ⟨⟨e', -⟩, -⟩ := isDevelopingMapOnCover_circle c₀ x₀
  have := (e.trans e'.symm).compactSpace
  exact not_compactSpace_iff.2 inferInstance this

end Examples

section Arcs

/-- Between charts with trivial local groups an inclusion of their images comes from an embedding of
charts. -/
theorem nonempty_hom {X : Type*} [TopologicalSpace X] {c d : OrbifoldChart (continuousGroupoid ℝ) X}
    (hc : c.group = ⊥) (hd : d.group = ⊥) (h : range c.proj ⊆ range d.proj) [Nonempty c.source] :
    Nonempty (c.Hom id d) := by
  have key : ∀ {e : OrbifoldChart (continuousGroupoid ℝ) X}, e.group = ⊥ →
      IsOpenEmbedding e.proj := fun {e} he =>
    .of_continuous_injective_isOpenMap e.continuous_proj (fun y z h => by
      obtain ⟨g, hg, rfl⟩ := (e.proj_eq_proj_iff y z).1 h
      rw [he, Subgroup.mem_bot] at hg
      rw [hg]
      rfl) e.isOpenMap_proj
  choose θ hθ using fun y : c.source => h ⟨y, rfl⟩
  have h1 : IsOpenEmbedding θ := by
    rw [← IsOpenEmbedding.of_comp_iff θ (key hd), show d.proj ∘ θ = c.proj from funext hθ]
    exact key hc
  refine ⟨⟨θ, ⟨(c.source.openPartialHomeomorphSubtypeCoe inferInstance).symm.trans
    ((d.source.2.isOpenEmbedding_subtypeVal.comp h1).toOpenPartialHomeomorph _),
    mem_continuousGroupoid _, by simp, fun y => ?_⟩, 1, fun g y => ?_, hθ⟩⟩
  · have h2 := (c.source.openPartialHomeomorphSubtypeCoe inferInstance).left_inv (x := y) trivial
    exact congrArg (fun y => (θ y : ℝ)) h2
  · obtain rfl : g = 1 := Subtype.ext (Subgroup.mem_bot.1 (hc.le g.2))
    rfl

/-- The projection of the line onto the circle is one-to-one on an interval of length one. -/
theorem injOn_arc (a : ℝ) {V : Opens ℝ} (hV : ∀ y ∈ V, y ∈ Ioo a (a + 1)) :
    ∀ y ∈ V, ∀ z ∈ V, ((0 + y : ℝ) : AddCircle (1 : ℝ)) = ((0 + z : ℝ) : AddCircle (1 : ℝ)) →
      y = z := fun y hy z hz h => by
  rw [zero_add, zero_add] at h
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (Ioo_subset_Ico_self (hV y hy))
    (Ioo_subset_Ico_self (hV z hz))).1 h

/-- The first arc of the circle, all its points but one. -/
noncomputable def arc₁ : OrbifoldChart (continuousGroupoid ℝ) (AddCircle (1 : ℝ)) :=
  pieceChart (AddCircle.isLocalHomeomorph_coe 1) 0 ⟨Ioo 0 1, isOpen_Ioo⟩
    (injOn_arc 0 fun _ hy => by rwa [zero_add])

/-- The second arc of the circle, all its points but one. -/
noncomputable def arc₂ : OrbifoldChart (continuousGroupoid ℝ) (AddCircle (1 : ℝ)) :=
  pieceChart (AddCircle.isLocalHomeomorph_coe 1) 0 ⟨Ioo (1 / 2) (3 / 2), isOpen_Ioo⟩
    (injOn_arc (1 / 2) fun _ hy => by norm_num; exact hy)

/-- The intersection of the two arcs, in the coordinate of the first.  It has two pieces. -/
noncomputable def arcs : OrbifoldChart (continuousGroupoid ℝ) (AddCircle (1 : ℝ)) :=
  pieceChart (AddCircle.isLocalHomeomorph_coe 1) 0
    ⟨Ioo 0 (1 / 2) ∪ Ioo (1 / 2) 1, isOpen_Ioo.union isOpen_Ioo⟩
    (injOn_arc 0 fun _ hy => by
      rcases hy with hy | hy <;> constructor <;> linarith [hy.1, hy.2])

/-- The third chart is the intersection of the two arcs. -/
theorem range_arcs : range arcs.proj = range arc₁.proj ∩ range arc₂.proj := by
  have hcoe : ∀ y : ℝ, ((1 + y : ℝ) : AddCircle (1 : ℝ)) = y := fun y => by
    rw [add_comm, AddCircle.coe_add_period]
  ext x
  constructor
  · rintro ⟨⟨y, hy | hy⟩, rfl⟩
    · exact ⟨⟨⟨y, hy.1, by linarith [hy.2]⟩, rfl⟩, ⟨1 + y, by linarith [hy.1], by linarith [hy.2]⟩,
        (congrArg _ (zero_add _)).trans ((hcoe y).trans (congrArg _ (zero_add y).symm))⟩
    · exact ⟨⟨⟨y, by linarith [hy.1], hy.2⟩, rfl⟩, ⟨y, hy.1, by linarith [hy.2]⟩, rfl⟩
  · rintro ⟨⟨⟨y, hy⟩, rfl⟩, ⟨z, hz⟩, h⟩
    refine ⟨⟨y, ?_⟩, rfl⟩
    rcases lt_trichotomy y (1 / 2) with h1 | rfl | h1
    · exact Or.inl ⟨hy.1, h1⟩
    · have h2 : ((0 + z : ℝ) : AddCircle (1 : ℝ)) = ((0 + 1 / 2 : ℝ) : AddCircle (1 : ℝ)) := h
      rw [zero_add, zero_add, AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 1 / 2)
        ⟨hz.1.le, by norm_num; exact hz.2⟩ ⟨le_rfl, by norm_num⟩] at h2
      exact absurd h2 hz.1.ne'
    · exact Or.inr ⟨h1, hy.2⟩

/-- The circle with the atlas of two arcs and their intersection. -/
noncomputable def arcsAtlas : OrbifoldAtlas (continuousGroupoid ℝ) (AddCircle (1 : ℝ)) where
  atlas := {arc₁, arc₂, arcs}
  t2Space := inferInstance
  covers x := by
    obtain ⟨y, hy, rfl⟩ : x ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ico 0 (0 + 1) := by
      rw [AddCircle.coe_image_Ico_eq]
      trivial
    rcases hy.1.eq_or_lt with rfl | h
    · refine ⟨arc₂, by simp, ⟨1, by norm_num, by norm_num⟩, ?_⟩
      exact (congrArg _ (zero_add 1)).trans (AddCircle.coe_period 1)
    · exact ⟨arc₁, by simp, ⟨y, h, by linarith [hy.2]⟩, congrArg _ (zero_add y)⟩
  compatible := by
    have : Nonempty arc₁.source := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
    have : Nonempty arc₂.source := ⟨⟨1, by norm_num, by norm_num⟩⟩
    have : Nonempty arcs.source := ⟨⟨1 / 4, Or.inl ⟨by norm_num, by norm_num⟩⟩⟩
    have h := range_arcs
    have h₁ : range arcs.proj ⊆ range arc₁.proj := h.subset.trans inter_subset_left
    have h₂ : range arcs.proj ⊆ range arc₂.proj := h.subset.trans inter_subset_right
    rintro c (rfl | rfl | rfl) d (rfl | rfl | rfl) x ⟨hc, hd⟩
    · exact ⟨arc₁, by simp, hc, nonempty_hom rfl rfl le_rfl, nonempty_hom rfl rfl le_rfl⟩
    · exact ⟨arcs, by simp, h ▸ ⟨hc, hd⟩, nonempty_hom rfl rfl h₁, nonempty_hom rfl rfl h₂⟩
    · exact ⟨arcs, by simp, hd, nonempty_hom rfl rfl h₁, nonempty_hom rfl rfl le_rfl⟩
    · exact ⟨arcs, by simp, h ▸ ⟨hd, hc⟩, nonempty_hom rfl rfl h₂, nonempty_hom rfl rfl h₁⟩
    · exact ⟨arc₂, by simp, hc, nonempty_hom rfl rfl le_rfl, nonempty_hom rfl rfl le_rfl⟩
    · exact ⟨arcs, by simp, hd, nonempty_hom rfl rfl h₂, nonempty_hom rfl rfl le_rfl⟩
    · exact ⟨arcs, by simp, hc, nonempty_hom rfl rfl le_rfl, nonempty_hom rfl rfl h₁⟩
    · exact ⟨arcs, by simp, hc, nonempty_hom rfl rfl le_rfl, nonempty_hom rfl rfl h₂⟩
    · exact ⟨arcs, by simp, hc, nonempty_hom rfl rfl le_rfl, nonempty_hom rfl rfl le_rfl⟩

/-- The covering of the circle with the atlas of two arcs and their intersection is the line, on
which the identity is a developing map.  The two pieces of the intersection are included in the
second arc by different translations. -/
theorem isDevelopingMapOnCover_arcsAtlas (c₀ : arcsAtlas.atlas) (x₀ : c₀.1.source) :
    arcsAtlas.IsDevelopingMapOnCover (Multiplicative ℝ) c₀ x₀
      ((↑) : ℝ → AddCircle (1 : ℝ)) id :=
  isDevelopingMapOnCover_of_isTranslationChart (by
    rintro c (rfl | rfl | rfl) x <;> exact ⟨0, Eventually.of_forall fun _ => rfl⟩) c₀ x₀

end Arcs

end ComplementaryLemmas.OrbifoldDeveloping

namespace ComplementaryLemmas.OrbifoldFibration

open Set Topology Filter TopologicalSpace ComplementaryLemmas.GlobalQuotient
  ComplementaryLemmas.OrbifoldDeveloping

universe u w

section Quotient

variable {G : Type*} [Group G] {M : Type w} [TopologicalSpace M] [MulAction G M]
  [ContinuousConstSMul G M] {X : Type u} [TopologicalSpace X] {q : M → X}

variable (G) in
/-- The action of `G` by homeomorphisms. -/
def smulHom (F : Type*) [TopologicalSpace F] [MulAction G F] [ContinuousConstSMul G F] :
    G →* (F ≃ₜ F) where
  toFun g := Homeomorph.smul g
  map_one' := Homeomorph.ext fun x => one_smul G x
  map_mul' g h := Homeomorph.ext fun x => mul_smul g h x

/-- A group that fixes no nonempty open set acts effectively. -/
theorem actionHom_injective [Nonempty M]
    (hfix : ∀ g : G, g ≠ 1 → interior {x : M | g • x = x} = ∅) :
    Function.Injective (actionHom G M) := by
  refine (injective_iff_map_eq_one _).2 fun g hg => by_contra fun hne => ?_
  have h1 : {x : M | g • x = x} = univ := eq_univ_of_forall fun x =>
    congrArg Subtype.val (congrArg (fun e : (⊤ : Opens M) ≃ₜ (⊤ : Opens M) => e ⟨x, trivial⟩) hg)
  have h2 := hfix g hne
  rw [h1, interior_univ] at h2
  exact univ_nonempty.ne_empty h2

/-- Every point of `M × F` with its first coordinate in `s` is in the product chart of `s × F`. -/
theorem mem_target_chartAt {F : Type*} [TopologicalSpace F] (s : Opens M) (a : s × F)
    (z : ModelProd M F) (hz : z.1 ∈ s) : z ∈ (chartAt (ModelProd M F) a).target :=
  (chartAt (ModelProd M F) a).map_source (x := (⟨z.1, hz⟩, z.2)) ⟨⟨trivial, trivial⟩, trivial⟩

/-- When a finite group `G` acts on `M` and on `F`, the quotient of `M × F` by the diagonal action
is fibred over the quotient of `M`, with generic fibre `F`. -/
theorem exists_fibration_quotient [Finite G] [T2Space X] {F : Type*} [TopologicalSpace F]
    [MulAction G F] [ContinuousConstSMul G F] {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {r : M × F → Y} (hq : IsOpenQuotientMap q) (hr : IsOpenQuotientMap r)
    (hqG : ∀ x y, q x = q y ↔ ∃ g : G, g • x = y) (hrG : ∀ x y, r x = r y ↔ ∃ g : G, g • x = y)
    (hfix : ∀ g : G, g ≠ 1 → interior {x : M | g • x = x} = ∅)
    (hfix' : ∀ g : G, g ≠ 1 → interior {x : M × F | g • x = x} = ∅) :
    ∃ f : (quotientAtlas hq hqG hfix).Fibration F (quotientAtlas (M := M × F) hr hrG hfix'),
      ∀ a, f.proj (r a) = q a.1 := by
  have hp : ∀ a b : M × F, r a = r b → q a.1 = q b.1 := fun a b h => by
    obtain ⟨g, rfl⟩ := (hrG a b).1 h
    exact (hqG _ _).2 ⟨g, rfl⟩
  choose s hs using hr.surjective
  have hproj : ∀ a, q (s (r a)).1 = q a.1 := fun a => hp _ _ (hs _)
  refine ⟨⟨fun y => q (s y).1, ?_, fun x => ?_⟩, hproj⟩
  · refine hr.isQuotientMap.continuous_iff.2 ?_
    rw [show (fun y => q (s y).1) ∘ r = fun a => q a.1 from funext hproj]
    exact hq.continuous.comp continuous_fst
  obtain ⟨x, rfl⟩ := hq.surjective x
  have : Nonempty M := ⟨x⟩
  let c := quotientChart hq hqG hfix
  let e : G ≃* c.group := MonoidHom.ofInjective (actionHom_injective hfix)
  let ι : (⊤ : Opens M) × F → M × F := Prod.map Subtype.val id
  have hι : IsOpenEmbedding ι := isOpen_univ.isOpenEmbedding_subtypeVal.prodMap .id
  let m : c.source × F → (fun y => q (s y).1) ⁻¹' range c.proj :=
    fun a => ⟨r (ι a), ⟨a.1, (hproj (ι a)).symm⟩⟩
  have hm : IsOpenQuotientMap m := by
    refine ⟨?_, (hr.continuous.comp hι.continuous).subtype_mk _, fun U hU => ?_⟩
    · rintro ⟨y, -⟩
      obtain ⟨a, rfl⟩ := hr.surjective y
      exact ⟨((⟨a.1, trivial⟩ : (⊤ : Opens M)), a.2), rfl⟩
    · have h1 : IsOpen ((Subtype.val : (fun y => q (s y).1) ⁻¹' range c.proj → Y) ⁻¹'
          (r '' (ι '' U))) :=
        (hr.isOpenMap _ (hι.isOpenMap U hU)).preimage continuous_subtype_val
      convert h1 using 1
      ext y
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨ι a, ⟨a, ha, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, h⟩
        exact ⟨a, ha, Subtype.ext h⟩
  obtain ⟨h, hh⟩ := exists_homeomorph_quot hm (r := fun a b : c.source × F =>
      ∃ g : c.group, ((g : c.source ≃ₜ c.source) a.1,
        (smulHom G F).comp e.symm.toMonoidHom g a.2) = b) fun a b => by
    refine Subtype.ext_iff.trans ((hrG _ _).trans ⟨?_, ?_⟩)
    · rintro ⟨g, hg⟩
      refine ⟨e g, Prod.ext (Subtype.ext (congrArg Prod.fst hg)) ?_⟩
      simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
        MulEquiv.symm_apply_apply]
      exact congrArg Prod.snd hg
    · rintro ⟨g, rfl⟩
      obtain ⟨g, rfl⟩ := e.surjective g
      refine ⟨g, Prod.ext rfl ?_⟩
      simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
        MulEquiv.symm_apply_apply]
      rfl
  refine ⟨c, isChart_quotientChart _ _ _, ⟨(⟨x, trivial⟩ : (⊤ : Opens M)), rfl⟩,
    (smulHom G F).comp e.symm.toMonoidHom, h, fun a => ?_, fun a => ?_⟩
  · rw [hh]
    exact hproj (ι a)
  · refine ⟨quotientChart (M := M × F) hr hrG hfix',
      isChart_quotientChart (M := M × F) hr hrG hfix', trivial,
      fun z => ⟨mem_target_chartAt _ a z trivial, ?_⟩⟩
    rw [hh]
    exact congrArg r ((chartAt (ModelProd M F) a).right_inv
      (mem_target_chartAt (⊤ : Opens M) a z trivial)).symm

end Quotient

section Manifold

variable {H : Type w} [TopologicalSpace H] {P : StructureGroupoid H} {X : Type u}
  [TopologicalSpace X]

/-- Compatibility of charts is symmetric. -/
theorem compatible_symm {S : Set (OrbifoldChart P X)} {c d : OrbifoldChart P X}
    (h : c.Compatible S d) : d.Compatible S c := fun x hx =>
  let ⟨e, he, hxe, hi, hj⟩ := h x hx.symm
  ⟨e, he, hxe, hj, hi⟩

/-- Whether the projection of a chart is one-to-one near a point is the same for all charts of an
orbifold. -/
theorem exists_injOn_of_compatible {S : Set (OrbifoldChart P X)} {c d : OrbifoldChart P X}
    (h : c.Compatible S d) {u : c.source} {v : d.source} (huv : c.proj u = d.proj v)
    (hu : ∃ N ∈ 𝓝 u, InjOn c.proj N) : ∃ N ∈ 𝓝 v, InjOn d.proj N := by
  obtain ⟨N, hN, hinj⟩ := hu
  obtain ⟨e, -, ⟨w, hw⟩, ⟨i⟩, ⟨j⟩⟩ := h _ ⟨⟨u, rfl⟩, ⟨v, huv.symm⟩⟩
  obtain ⟨g, hg, hgu⟩ := (c.proj_eq_proj_iff (i.toFun w) u).1 ((i.proj_apply w).trans hw)
  obtain ⟨k, hk, hkv⟩ := (d.proj_eq_proj_iff (j.toFun w) v).1
    ((j.proj_apply w).trans (hw.trans huv))
  have hi : ∀ w', c.proj (g (i.toFun w')) = e.proj w' := fun w' =>
    ((c.proj_eq_proj_iff _ _).2 ⟨g, hg, rfl⟩).symm.trans (i.proj_apply w')
  have hj : ∀ w', d.proj (k (j.toFun w')) = e.proj w' := fun w' =>
    ((d.proj_eq_proj_iff _ _).2 ⟨k, hk, rfl⟩).symm.trans (j.proj_apply w')
  have hgi := g.isOpenEmbedding.comp (isOpenEmbedding_hom i)
  have hkj := k.isOpenEmbedding.comp (isOpenEmbedding_hom j)
  refine ⟨(k ∘ j.toFun) '' ((g ∘ i.toFun) ⁻¹' N), ?_, ?_⟩
  · rw [← hkv]
    refine hkj.isOpenMap.image_mem_nhds (hgi.continuous.continuousAt ?_)
    rw [Function.comp_apply, hgu]
    exact hN
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    have h1 : e.proj a = e.proj b := (hj a).symm.trans (hab.trans (hj b))
    rw [hgi.injective (hinj ha hb ((hi a).trans (h1.trans (hi b).symm)))]

/-- The total space of a fibration over a manifold is a manifold: when the charts of the base are
one-to-one near every point, so are the charts of the total space. -/
theorem exists_injOn_of_fibration {H' : Type*} [TopologicalSpace H']
    {Q : StructureGroupoid (ModelProd H H')} {Y : Type*} [TopologicalSpace Y]
    {B : OrbifoldAtlas P X} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]
    {A : OrbifoldAtlas Q Y} (hB : ∀ c ∈ B.atlas, ∀ u, ∃ N ∈ 𝓝 u, InjOn c.proj N)
    (f : B.Fibration F A) {d : OrbifoldChart Q Y} (hd : d ∈ A.atlas) (v : d.source) :
    ∃ N ∈ 𝓝 v, InjOn d.proj N := by
  obtain ⟨c, hc, hx, ρ, h, -, hcharts⟩ := f.localTriv (f.proj (d.proj v))
  obtain ⟨⟨a⟩, ha⟩ := h.surjective ⟨d.proj v, hx⟩
  obtain ⟨d', hd', hz₀, hz⟩ := hcharts a
  set e := chartAt (ModelProd H H') a
  -- the projection of `c` is one-to-one near the first coordinate of `a`
  obtain ⟨N, hN, hinj⟩ : ∃ N ∈ 𝓝 a.1, InjOn c.proj N := by
    obtain ⟨c', hc', u, hu⟩ := B.covers (c.proj a.1)
    exact exists_injOn_of_compatible (compatible_symm (hc c' hc')) hu (hB c' hc' u)
  -- two points with the same image in the quotient differ by an element of the group
  have hrel : ∀ b b' : c.source × F, Quot.mk (fun a b : c.source × F =>
      ∃ g : c.group, ((g : c.source ≃ₜ c.source) a.1, ρ g a.2) = b) b = Quot.mk _ b' →
      ∃ g : c.group, ((g : c.source ≃ₜ c.source) b.1, ρ g b.2) = b' := fun b b' hbb' => by
    refine (Equivalence.eqvGen_iff { refl := ?_, symm := ?_, trans := ?_ }).1
      (Quot.eqvGen_exact hbb')
    · intro b
      refine ⟨1, ?_⟩
      rw [map_one]
      rfl
    · rintro b _ ⟨g, rfl⟩
      refine ⟨g⁻¹, ?_⟩
      rw [map_inv]
      exact Prod.ext ((g : c.source ≃ₜ c.source).symm_apply_apply b.1) ((ρ g).symm_apply_apply b.2)
    · rintro b _ _ ⟨g, rfl⟩ ⟨k, rfl⟩
      refine ⟨k * g, ?_⟩
      rw [map_mul]
      rfl
  refine exists_injOn_of_compatible (hd' d hd) (u := ⟨e a, hz₀⟩) ?_
    ⟨(fun z : d'.source => (e.symm z).1) ⁻¹' interior N, ?_, fun z hzN z' hzN' hzz' => ?_⟩
  · rw [(hz _).2]
    change (h (Quot.mk _ (e.symm (e a))) : Y) = _
    rw [e.left_inv (mem_chart_source _ a), ha]
  · refine ContinuousAt.preimage_mem_nhds (continuousAt_fst.comp
      ((e.symm.continuousAt (hz _).1).comp continuousAt_subtype_val)) ?_
    change interior N ∈ 𝓝 (e.symm (e a)).1
    rw [e.left_inv (mem_chart_source _ a)]
    exact interior_mem_nhds.2 hN
  · rw [(hz z).2, (hz z').2, Subtype.coe_inj, h.injective.eq_iff] at hzz'
    obtain ⟨g, hg⟩ := hrel _ _ hzz'
    have h1 : (g : c.source ≃ₜ c.source) (e.symm z).1 = (e.symm z').1 := congrArg Prod.fst hg
    have h2 : g = 1 := by
      by_contra hne
      have h3 := c.interior_fixedPoints g g.2 fun h => hne (Subtype.ext h)
      refine (h3 ▸ mem_interior_iff_mem_nhds.2 ?_ : (e.symm z).1 ∈ (∅ : Set c.source))
      have h4 : ∀ᶠ u in 𝓝 (e.symm z).1, (g : c.source ≃ₜ c.source) u ∈ interior N :=
        (g : c.source ≃ₜ c.source).continuous.continuousAt.eventually
          (isOpen_interior.mem_nhds (h1 ▸ hzN'))
      filter_upwards [h4, isOpen_interior.mem_nhds hzN] with u hu hu'
      exact hinj (interior_subset hu) (interior_subset hu')
        ((c.proj_eq_proj_iff _ _).2 ⟨g⁻¹, inv_mem g.2,
          (g : c.source ≃ₜ c.source).symm_apply_apply u⟩)
    rw [h2, map_one] at hg
    exact Subtype.ext (e.symm.injOn (hz z).1 (hz z').1 hg)

end Manifold

/-- The plane with a cone point is not fibred over the line, although the plane is. -/
theorem isEmpty_fibration_cone : IsEmpty (lineOrbifold.Fibration ℝ coneOrbifold) := by
  refine ⟨fun f => ?_⟩
  have hB : ∀ c ∈ lineOrbifold.atlas, ∀ u, ∃ N ∈ 𝓝 u, InjOn c.proj N := by
    rintro c rfl u
    exact ⟨univ, univ_mem, fun a _ b _ h => Subtype.ext h⟩
  obtain ⟨N, hN, hinj⟩ := exists_injOn_of_fibration hB f (d := quotientChart (M := ℝ × ℝ)
    isOpenQuotientMap_square square_eq_square_iff interior_fixedPoints_plane) rfl
    (⟨0, trivial⟩ : (⊤ : Opens (ℝ × ℝ)))
  obtain ⟨V, hV, hVN⟩ := (mem_nhds_subtype _ _ _).1 hN
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, (t, (0 : ℝ)) ∈ V ∧ (-t, (0 : ℝ)) ∈ V :=
    (((continuous_id.prodMk continuous_const).tendsto' (0 : ℝ) (0 : ℝ × ℝ) rfl).eventually hV).and
      (((continuous_neg.prodMk continuous_const).tendsto' (0 : ℝ) (0 : ℝ × ℝ)
        (by simp)).eventually hV)
  obtain ⟨t, ⟨ht1, ht2⟩, ht0⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
  have h2 := hinj (hVN (show (⟨(t, 0), trivial⟩ : (⊤ : Opens (ℝ × ℝ))) ∈ _ from ht1))
    (hVN (show (⟨(-t, 0), trivial⟩ : (⊤ : Opens (ℝ × ℝ))) ∈ _ from ht2))
    ((square_eq_square_iff _ _).2 ⟨-1, by simp [Units.smul_def]⟩)
  exact ht0 (self_eq_neg.1 (congrArg (fun z : (⊤ : Opens (ℝ × ℝ)) => z.1.1) h2))

end ComplementaryLemmas.OrbifoldFibration
