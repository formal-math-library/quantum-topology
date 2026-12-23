import Canon.Geometry.Orbifold.Basic

/-!
# Charts of an orbifold whose local group acts freely

An orbifold is a manifold (`OrbifoldAtlas.IsManifold`) when its isotropy groups are trivial.  Then
the local groups of all its charts act freely, every chart with a local group that acts freely is a
chart of it, and the orbifold is good, since it covers itself.

* `isotropy_eq_bot_of_compatible`: whether the isotropy group is trivial does not depend on the
  chart.
* `isChart_iff`: the charts of a manifold are those with free local groups.
* `isGood_of_isManifold`.
-/

open Set Topology TopologicalSpace Filter

universe u v w

namespace ComplementaryLemmas.FreeChart

section Groupoid

variable {H : Type w} [TopologicalSpace H] {P : StructureGroupoid H} {X : Type u}
  [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

/-- A chart embedding is an open embedding. -/
theorem isOpenEmbedding_hom {p : Y → X} {c : OrbifoldChart P Y} {d : OrbifoldChart P X}
    (f : c.Hom p d) : IsOpenEmbedding f.toFun := by
  obtain ⟨e, -, hsource, he⟩ := f.mem
  have h1 : IsOpenEmbedding (fun x : c.source => (f.toFun x : H)) := by
    have h2 : (fun x : c.source => (f.toFun x : H)) =
        e.source.domRestrict e ∘ (Homeomorph.setCongr hsource.symm) := by
      ext x
      exact (he x).symm
    rw [h2]
    exact e.isOpenEmbedding_restrict.comp (Homeomorph.isOpenEmbedding _)
  exact (IsOpenEmbedding.of_comp_iff _ d.source.2.isOpenEmbedding_subtypeVal).1 h1

/-- A chart of the atlas of an orbifold is a chart of the orbifold. -/
theorem isChart_of_mem {A : OrbifoldAtlas P X} {c : OrbifoldChart P X} (hc : c ∈ A.atlas) :
    A.IsChart c := fun d hd p hp =>
  let ⟨e, _, he⟩ := A.compatible c hc d hd p hp
  ⟨e, mem_univ e, he⟩

/-- The isotropy group at `x` is trivial when only the identity fixes `x`. -/
theorem isotropy_eq_bot_iff {c : OrbifoldChart P X} {x : c.source} :
    c.isotropy x = ⊥ ↔ ∀ g ∈ c.group, g x = x → g = 1 := by
  rw [Subgroup.eq_bot_iff_forall]
  exact ⟨fun h g hg hx => h g ⟨hg, hx⟩, fun h g hg => h g hg.1 hg.2⟩

/-- Points of a chart over the same point have trivial isotropy groups together. -/
theorem isotropy_eq_bot_of_proj_eq {c : OrbifoldChart P X} {x y : c.source}
    (h : c.proj x = c.proj y) (hx : c.isotropy x = ⊥) : c.isotropy y = ⊥ := by
  obtain ⟨γ, hγ, rfl⟩ := (c.proj_eq_proj_iff x y).1 h
  rw [isotropy_eq_bot_iff] at hx ⊢
  intro g hg hgx
  have h1 := hx (γ⁻¹ * g * γ) (c.group.mul_mem (c.group.mul_mem (c.group.inv_mem hγ) hg) hγ) (by
    rw [Homeomorph.mul_apply, Homeomorph.mul_apply, hgx]
    exact γ.symm_apply_apply x)
  rw [mul_assoc, inv_mul_eq_one] at h1
  exact (mul_eq_right.1 h1.symm)

variable [T2Space H]

/-- Near a point with trivial isotropy group the projection of a chart is one-to-one. -/
theorem exists_injOn_proj {c : OrbifoldChart P X} {x : c.source} (hx : c.isotropy x = ⊥) :
    ∃ U ∈ 𝓝 x, InjOn c.proj U := by
  have := c.finite_group
  have h1 : ∀ g : c.group, ∃ U ∈ 𝓝 x, (g : c.source ≃ₜ c.source) ≠ 1 →
      ∀ y ∈ U, (g : c.source ≃ₜ c.source) y ∉ U := by
    rintro ⟨g, hg⟩
    by_cases h : g = 1
    · exact ⟨univ, univ_mem, fun h' => absurd h h'⟩
    · obtain ⟨U, V, hU, hV, hxU, hxV, hd⟩ :=
        t2_separation fun h' => h (isotropy_eq_bot_iff.1 hx g hg h')
      exact ⟨V ∩ g ⁻¹' U, inter_mem (hV.mem_nhds hxV)
        (g.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU)),
        fun _ y hy hgy => hd.ne_of_mem hy.2 hgy.1 rfl⟩
  choose U hU hUg using h1
  refine ⟨⋂ g, U g, iInter_mem.2 hU, fun y hy z hz h => ?_⟩
  obtain ⟨g, hg, rfl⟩ := (c.proj_eq_proj_iff y z).1 h
  by_contra hne
  refine hUg ⟨g, hg⟩ ?_ y (mem_iInter.1 hy _) (mem_iInter.1 hz _)
  rintro rfl
  exact hne rfl

/-- A point with trivial isotropy group has arbitrarily small neighbourhoods that the projection of
the chart embeds. -/
theorem exists_isOpenEmbedding_proj {c : OrbifoldChart P X} {x : c.source}
    (hx : c.isotropy x = ⊥) {N : Set c.source} (hN : N ∈ 𝓝 x) :
    ∃ (V : Opens H) (i : V → c.source), IsOpenEmbedding i ∧ (∀ v, (i v : H) = v) ∧ x ∈ range i ∧
      range i ⊆ N ∧ IsOpenEmbedding (c.proj ∘ i) := by
  obtain ⟨U, hU, hinj⟩ := exists_injOn_proj hx
  obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.1 (inter_mem hU hN)
  have hmem : ∀ v : H, v ∈ Subtype.val '' V → ∃ h : v ∈ c.source, (⟨v, h⟩ : c.source) ∈ V := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v.2, hv⟩
  let i : (⟨Subtype.val '' V, c.source.2.isOpenMap_subtype_val _ hVo⟩ : Opens H) → c.source :=
    fun v => ⟨v, (hmem v v.2).1⟩
  have hi : IsOpenEmbedding i := (IsOpenEmbedding.of_comp_iff _
    c.source.2.isOpenEmbedding_subtypeVal).1 (Opens.isOpen _).isOpenEmbedding_subtypeVal
  have hiV : ∀ v, i v ∈ V := fun v => (hmem v v.2).2
  exact ⟨_, i, hi, fun _ => rfl, ⟨⟨x, x, hxV, rfl⟩, rfl⟩,
    range_subset_iff.2 fun v => (hV (hiV v)).2,
    .of_continuous_injective_isOpenMap (c.continuous_proj.comp hi.continuous)
      (fun a b h => hi.injective (hinj (hV (hiV a)).1 (hV (hiV b)).1 h))
      (c.isOpenMap_proj.comp hi.isOpenMap)⟩

/-- If two charts are compatible and the first has trivial isotropy group at a point, so has the
second. -/
theorem isotropy_eq_bot_of_compatible {c d : OrbifoldChart P X} {S : Set (OrbifoldChart P X)}
    (h : c.Compatible S d) {x : c.source} {y : d.source} (hxy : c.proj x = d.proj y)
    (hx : c.isotropy x = ⊥) : d.isotropy y = ⊥ := by
  obtain ⟨e, -, ⟨z, hz⟩, ⟨f₁⟩, ⟨f₂⟩⟩ := h _ ⟨⟨x, rfl⟩, y, hxy.symm⟩
  have h1 := isotropy_eq_bot_iff.1 (isotropy_eq_bot_of_proj_eq
    (hz.symm.trans (f₁.proj_apply z).symm) hx)
  -- the small chart has trivial isotropy group
  have h2 : e.isotropy z = ⊥ := isotropy_eq_bot_iff.2 fun k hk hkz => by
    have h3 := h1 _ (f₁.hom ⟨k, hk⟩).2 ((f₁.map_apply ⟨k, hk⟩ z).symm.trans (congrArg _ hkz))
    refine Homeomorph.ext fun w => (isOpenEmbedding_hom f₁).injective ?_
    exact (f₁.map_apply ⟨k, hk⟩ w).trans (by rw [h3]; rfl)
  refine isotropy_eq_bot_of_proj_eq (x := f₂.toFun z) ((f₂.proj_apply z).trans (hz.trans hxy)) ?_
  refine isotropy_eq_bot_iff.2 fun g hg hgz => ?_
  -- an element that fixes the image of `z` is the identity near it
  obtain ⟨U, hU, hinj⟩ := exists_injOn_proj h2
  have hf := isOpenEmbedding_hom f₂
  by_contra hne
  have h3 : ∀ᶠ w in 𝓝 (f₂.toFun z), g w = w := by
    have h4 : f₂.toFun '' U ∈ 𝓝 (f₂.toFun z) := hf.isOpenMap.image_mem_nhds hU
    have h5 : Tendsto g (𝓝 (f₂.toFun z)) (𝓝 (f₂.toFun z)) := by
      have h := g.continuous.tendsto (f₂.toFun z)
      rwa [hgz] at h
    filter_upwards [h4, h5.eventually h4]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    rw [← hab, hinj ha hb]
    exact (f₂.proj_apply a).symm.trans (((d.proj_eq_proj_iff _ _).2 ⟨g, hg, rfl⟩).trans
      ((congrArg d.proj hab.symm).trans (f₂.proj_apply b)))
  have h6 := mem_interior_iff_mem_nhds.2 h3
  rw [d.interior_fixedPoints g hg hne] at h6
  exact h6

/-- All charts of a manifold have trivial isotropy groups. -/
theorem isotropy_eq_bot {A : OrbifoldAtlas P X} (hA : A.IsManifold) {c : OrbifoldChart P X}
    (hc : A.IsChart c) (x : c.source) : c.isotropy x = ⊥ := by
  have h1 : A.isotropyGroup (c.proj x) = ⊥ := by
    by_contra h
    have h2 : c.proj x ∈ A.singularLocus := h
    rw [show A.singularLocus = ∅ from hA] at h2
    exact h2
  have h2 := (A.covers (c.proj x)).choose_spec
  have h3 : OrbifoldChart.Compatible univ (A.covers (c.proj x)).choose c := fun p hp =>
    let ⟨e, he, hpe, h1, h2⟩ := hc _ h2.1 p ⟨hp.2, hp.1⟩
    ⟨e, he, hpe, h2, h1⟩
  exact isotropy_eq_bot_of_compatible h3 h2.2.choose_spec h1

/-- An orbifold with, at each point, some chart with trivial isotropy group is a manifold. -/
theorem isManifold_of_forall_exists {A : OrbifoldAtlas P X}
    (h : ∀ p, ∃ c, A.IsChart c ∧ ∃ x : c.source, c.proj x = p ∧ c.isotropy x = ⊥) :
    A.IsManifold := by
  refine eq_empty_of_forall_notMem fun p hp => hp ?_
  obtain ⟨c, hc, x, hx, h1⟩ := h p
  exact isotropy_eq_bot_of_compatible (hc _ (A.covers p).choose_spec.1)
    (hx.trans (A.covers p).choose_spec.2.choose_spec.symm) h1

end Groupoid

variable {H : Type w} [TopologicalSpace H] {X : Type u} [TopologicalSpace X]

/-- Every homeomorphism between open sets is in the groupoid of all such homeomorphisms. -/
theorem mem_continuousGroupoid (e : OpenPartialHomeomorph H H) : e ∈ continuousGroupoid H :=
  mem_groupoid_of_pregroupoid.2 ⟨trivial, trivial⟩

/-- An open embedding of an open set of the model is given by a homeomorphism between open sets. -/
theorem exists_eq_of_isOpenEmbedding {V : Opens H} {f : V → H} (hf : IsOpenEmbedding f) :
    ∃ e ∈ continuousGroupoid H, e.source = V ∧ ∀ x : V, e x = f x := by
  cases isEmpty_or_nonempty V with
  | inl h => exact ⟨.ofSet V V.isOpen, mem_continuousGroupoid _, rfl, fun x => (h.false x).elim⟩
  | inr h =>
    refine ⟨(V.openPartialHomeomorphSubtypeCoe h).symm.trans (hf.toOpenPartialHomeomorph f),
      mem_continuousGroupoid _, by simp, fun x => ?_⟩
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
    exact congrArg f ((V.openPartialHomeomorphSubtypeCoe h).left_inv (mem_univ x))

/-- The chart with trivial local group given by an open embedding of an open set of the model. -/
def freeChart (V : Opens H) (f : V → X) (hf : IsOpenEmbedding f) :
    OrbifoldChart (continuousGroupoid H) X where
  source := V
  group := ⊥
  finite_group := inferInstance
  group_mem g hg := ⟨.ofSet V V.isOpen, mem_continuousGroupoid _, rfl,
    fun x => by rw [Subgroup.mem_bot.1 hg]; rfl⟩
  interior_fixedPoints g hg hne := absurd (Subgroup.mem_bot.1 hg) hne
  proj := f
  continuous_proj := hf.continuous
  isOpenMap_proj := hf.isOpenMap
  proj_eq_proj_iff x y := ⟨fun h => ⟨1, Subgroup.one_mem _, hf.injective h⟩,
    fun ⟨g, hg, h⟩ => by rw [← h, Subgroup.mem_bot.1 hg]; rfl⟩

/-- An open embedding over `X` of a chart with trivial local group in a chart is a chart
embedding. -/
def freeHom {V : Opens H} {f : V → X} {hf : IsOpenEmbedding f}
    {d : OrbifoldChart (continuousGroupoid H) X} (φ : V → d.source) (hφ : IsOpenEmbedding φ)
    (h : ∀ x, d.proj (φ x) = f x) : (freeChart V f hf).Hom id d where
  toFun := φ
  mem := exists_eq_of_isOpenEmbedding (d.source.2.isOpenEmbedding_subtypeVal.comp hφ)
  hom := 1
  map_apply g x := by rw [Subgroup.mem_bot.1 g.2]; rfl
  proj_apply := h

/-- The isotropy groups of a chart with trivial local group are trivial. -/
theorem isotropy_freeChart {V : Opens H} {f : V → X} {hf : IsOpenEmbedding f} (x : V) :
    (freeChart V f hf).isotropy x = ⊥ :=
  isotropy_eq_bot_iff.2 fun _ hg _ => Subgroup.mem_bot.1 hg

variable [T2Space H]

/-- Two charts with trivial isotropy groups over a point are compatible there: both contain the
chart given by a small neighbourhood of the point. -/
theorem exists_hom_hom {c d : OrbifoldChart (continuousGroupoid H) X} {x : c.source}
    {y : d.source} (hxy : c.proj x = d.proj y) (hx : c.isotropy x = ⊥) (hy : d.isotropy y = ⊥) :
    ∃ e : OrbifoldChart (continuousGroupoid H) X, (∀ z, e.isotropy z = ⊥) ∧
      c.proj x ∈ range e.proj ∧ Nonempty (e.Hom id c) ∧ Nonempty (e.Hom id d) := by
  obtain ⟨W, j, hj, -, ⟨w, rfl⟩, -, hdj⟩ := exists_isOpenEmbedding_proj hy univ_mem
  have hN : c.proj ⁻¹' range (d.proj ∘ j) ∈ 𝓝 x :=
    c.continuous_proj.continuousAt.preimage_mem_nhds (hdj.isOpen_range.mem_nhds ⟨w, hxy.symm⟩)
  obtain ⟨V, i, hi, -, ⟨v, rfl⟩, hiN, hci⟩ := exists_isOpenEmbedding_proj hx hN
  choose φ hφ using fun v => hiN (mem_range_self v)
  have hφe : IsOpenEmbedding φ := by
    refine (IsOpenEmbedding.of_comp_iff _ hdj).1 ?_
    rwa [show (d.proj ∘ j) ∘ φ = c.proj ∘ i from funext hφ]
  exact ⟨freeChart V _ hci, isotropy_freeChart, ⟨v, rfl⟩, ⟨freeHom i hi fun _ => rfl⟩,
    ⟨freeHom (j ∘ φ) (hj.comp hφe) hφ⟩⟩

variable {A : OrbifoldAtlas (continuousGroupoid H) X}

/-- The charts of a manifold are those with trivial isotropy groups. -/
theorem isChart_iff (hA : A.IsManifold) {c : OrbifoldChart (continuousGroupoid H) X} :
    A.IsChart c ↔ ∀ x, c.isotropy x = ⊥ := by
  refine ⟨isotropy_eq_bot hA, fun h d hd => ?_⟩
  rintro _ ⟨⟨x, rfl⟩, y, hy⟩
  obtain ⟨e, -, he⟩ := exists_hom_hom hy.symm (h x) (isotropy_eq_bot hA (isChart_of_mem hd) y)
  exact ⟨e, mem_univ e, he⟩

/-- The space of a manifold is locally homeomorphic to the model. -/
theorem exists_openPartialHomeomorph (hA : A.IsManifold) (p : X) :
    ∃ e : OpenPartialHomeomorph X H, p ∈ e.source := by
  obtain ⟨c, hc, x, rfl⟩ := A.covers p
  obtain ⟨V, i, -, -, ⟨v, rfl⟩, -, hci⟩ :=
    exists_isOpenEmbedding_proj (isotropy_eq_bot hA (isChart_of_mem hc) x) univ_mem
  have : Nonempty V := ⟨v⟩
  exact ⟨(hci.toOpenPartialHomeomorph _).symm.trans (V.openPartialHomeomorphSubtypeCoe this),
    by simp⟩

/-- A manifold is a good orbifold: it covers itself. -/
theorem isGood_of_isManifold [LocallyConnectedSpace H] (hA : A.IsManifold) : A.IsGood := by
  refine ⟨X, inferInstance, A, id, ⟨Function.surjective_id, fun p => ?_⟩, hA⟩
  obtain ⟨c, hc, x, rfl⟩ := A.covers p
  have hx := isotropy_eq_bot hA (isChart_of_mem hc) x
  obtain ⟨W, j, hj, -, ⟨w, rfl⟩, -, hcj⟩ := exists_isOpenEmbedding_proj hx univ_mem
  -- the connected component of a small neighbourhood
  have : LocallyConnectedSpace W := W.2.locallyConnectedSpace
  let V : Opens H := ⟨Subtype.val '' connectedComponent w,
    W.2.isOpenMap_subtype_val _ isOpen_connectedComponent⟩
  let i : V → W := fun v => ⟨v, by obtain ⟨_, u, -, rfl⟩ := v; exact u.2⟩
  have hi : IsOpenEmbedding i := (IsOpenEmbedding.of_comp_iff _ W.2.isOpenEmbedding_subtypeVal).1
    V.2.isOpenEmbedding_subtypeVal
  have hrange : range i = connectedComponent w := by
    ext u
    constructor
    · rintro ⟨⟨_, u, hu, rfl⟩, rfl⟩
      exact hu
    · exact fun hu => ⟨⟨u, u, hu, rfl⟩, rfl⟩
  have hchart : A.IsChart (freeChart V _ (hcj.comp hi)) := (isChart_iff hA).2 isotropy_freeChart
  have hconn : IsPreconnected (range (freeChart V _ (hcj.comp hi)).proj) := by
    change IsPreconnected (range ((c.proj ∘ j) ∘ i))
    rw [range_comp, hrange]
    exact isPreconnected_connectedComponent.image _ hcj.continuous.continuousOn
  refine ⟨_, hchart, ⟨⟨w, w, mem_connectedComponent, rfl⟩, rfl⟩, fun y hy => ⟨_, hchart, ?_,
    freeHom id .id fun _ => rfl, Function.surjective_id⟩⟩
  rw [preimage_id] at hy ⊢
  exact (hconn.connectedComponentIn hy).symm

variable (X) in
/-- A Hausdorff manifold as an orbifold, whose charts are all those with trivial isotropy groups. -/
def manifoldAtlas [T2Space X] [ChartedSpace H X] : OrbifoldAtlas (continuousGroupoid H) X where
  atlas := {c | ∀ x, c.isotropy x = ⊥}
  t2Space := inferInstance
  covers p := ⟨freeChart ⟨_, (chartAt H p).symm.open_source⟩ _
      (chartAt H p).symm.isOpenEmbedding_restrict, isotropy_freeChart,
    ⟨chartAt H p p, mem_chart_target H p⟩, (chartAt H p).left_inv (mem_chart_source H p)⟩
  compatible := by
    rintro c hc d hd _ ⟨⟨x, rfl⟩, y, hy⟩
    exact exists_hom_hom hy.symm (hc x) (hd y)

/-- A Hausdorff manifold is a manifold as an orbifold. -/
theorem isManifold_manifoldAtlas [T2Space X] [ChartedSpace H X] :
    (manifoldAtlas X (H := H)).IsManifold := by
  refine isManifold_of_forall_exists fun p => ?_
  obtain ⟨c, hc, x, hx⟩ := (manifoldAtlas X (H := H)).covers p
  exact ⟨c, isChart_of_mem hc, x, hx, hc x⟩

end ComplementaryLemmas.FreeChart
