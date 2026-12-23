/-
Cutting a compact space open along a closed subset with finitely many sides.
-/
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.ExtendFrom

/-!
# Cutting a compact space open

Let `A` be a closed subset of a compact space `X`.  The sides of `A` are described by maps from a
model `H` with a closed wall `D`, a half space with its boundary for example, that carry the wall to
`A` and embed the rest as an open set; one point of `A` may be the image of several points of the
wall, and one piece of `A` may have the same side twice.  Then there is a compact space that is `X`
off `A` and near the points over `A` the model.

## Main definition

* `CutOpen.IsSideFamily A D q`: the maps `q k` describe the sides of `A`.

## Main result

* `CutOpen.IsSideFamily.exists_cutOpen`: the space `X` cut open along `A`.
-/

open Set Filter Topology OnePoint

noncomputable section

namespace CutOpen

variable {X H κ : Type*} [TopologicalSpace X] [TopologicalSpace H]

/-- The maps `q k` describe the sides of `A`: they send the wall `D`, and no more, to `A`, with
finite fibres, embed the rest as open sets, and near each point of `A` the images of a compact set
cover what is not in `A`. -/
structure IsSideFamily (A : Set X) (D : Set H) (q : κ → H → X) : Prop where
  continuous : ∀ k, Continuous (q k)
  mem_iff : ∀ k h, q k h ∈ A ↔ h ∈ D
  isOpenEmbedding : ∀ k, IsOpenEmbedding (Dᶜ.domRestrict (q k))
  finite_fibre : ∀ k, ∀ x ∈ A, (q k ⁻¹' {x}).Finite
  exists_compact : ∀ x ∈ A, ∃ K : Set H, IsCompact K ∧
    ∀ᶠ y in 𝓝 x, y ∉ A → ∃ k, ∃ h ∈ K, q k h = y

open Classical in
/-- The point off the wall `D` that `q` sends to `x`, and `∞` if there is none. -/
def coord (D : Set H) (q : H → X) (x : X) : OnePoint H :=
  if h : ∃ y ∉ D, q y = x then ((h.choose : H) : OnePoint H) else ∞

omit [TopologicalSpace X] [TopologicalSpace H] in
theorem apply_of_coord_eq {D : Set H} {q : H → X} {x : X} {h : H} (hx : coord D q x = h) :
    h ∉ D ∧ q h = x := by
  by_cases hex : ∃ y ∉ D, q y = x
  · rw [coord, dif_pos hex] at hx
    rw [← OnePoint.coe_injective hx]
    exact hex.choose_spec
  · rw [coord, dif_neg hex] at hx
    exact absurd hx (infty_ne_coe h)

namespace IsSideFamily

variable {A : Set X} {D : Set H} {q : κ → H → X} (hq : IsSideFamily A D q)

include hq

theorem coord_apply (k : κ) {h : H} (hh : h ∉ D) : coord D (q k) (q k h) = h := by
  have hex : ∃ y ∉ D, q k y = q k h := ⟨h, hh, rfl⟩
  rw [coord, dif_pos hex]
  exact congrArg _ (injOn_iff_injective.2 (hq.isOpenEmbedding k).injective hex.choose_spec.1 hh
    hex.choose_spec.2)

theorem continuousAt_coord [T2Space X] (k : κ) {x : X} (hx : x ∉ A) :
    ContinuousAt (coord D (q k)) x := by
  by_cases hex : ∃ y ∉ D, q k y = x
  · obtain ⟨y, hy, rfl⟩ := hex
    refine ((hq.isOpenEmbedding k).continuousAt_iff (x := ⟨y, hy⟩)).1 ?_
    have he : coord D (q k) ∘ Dᶜ.domRestrict (q k) = fun z : ↥Dᶜ => ((z : H) : OnePoint H) :=
      funext fun z => hq.coord_apply k z.2
    rw [he]
    exact (continuous_coe.comp continuous_subtype_val).continuousAt
  · have hc : coord D (q k) x = ∞ := dif_neg hex
    rw [ContinuousAt, hc, Tendsto, OnePoint.le_nhds_infty]
    intro K _ hK
    have hmem : (q k '' K)ᶜ ∈ 𝓝 x := (hK.image (hq.continuous k)).isClosed.isOpen_compl.mem_nhds
      fun ⟨h, _, hhx⟩ => hex ⟨h, fun hD => hx (hhx ▸ (hq.mem_iff k h).2 hD), hhx⟩
    refine mem_map.2 (mem_of_superset hmem fun y hy => ?_)
    rcases hz : coord D (q k) y with _ | h
    · exact Or.inr hz
    · exact Or.inl ⟨h, fun hhK => hy ⟨h, hhK, (apply_of_coord_eq hz).2⟩, hz.symm⟩

/-- The coordinates of one side have limits along another. -/
theorem exists_tendsto [T2Space X] [T2Space H] [LocallyCompactSpace H] (hd : Dense Dᶜ)
    (hc : ∀ h ∈ D, ∀ U ∈ 𝓝 h, ∃ V ∈ 𝓝 h, V ⊆ U ∧ IsPreconnected (V \ D)) (k k' : κ) (h : H) :
    ∃ z, Tendsto (fun y => coord D (q k') (q k y)) (𝓝[Dᶜ] h) (𝓝 z) := by
  by_cases hh : h ∉ D
  · exact ⟨_, ((hq.continuousAt_coord k' fun hA => hh ((hq.mem_iff k h).1 hA)).comp
      (f := q k) (hq.continuous k).continuousAt).tendsto.mono_left nhdsWithin_le_nhds⟩
  rw [not_not] at hh
  set φ : H → OnePoint H := fun y => coord D (q k') (q k y)
  have hne : (𝓝[Dᶜ] h).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hd h)
  -- the cluster points lie over the same point
  set F : Set (OnePoint H) := insert ∞ ((↑) '' (q k' ⁻¹' {q k h}))
  have hF : F.Finite := ((hq.finite_fibre k' _ ((hq.mem_iff k h).2 hh)).image _).insert _
  have hclus : ∀ z, MapClusterPt z (𝓝[Dᶜ] h) φ → z ∈ F := by
    intro z hz
    rcases z with _ | g
    · exact Or.inl rfl
    refine Or.inr ⟨g, ?_, rfl⟩
    by_contra hg
    obtain ⟨P, Q, hP, hQ, hgP, hhQ, hPQ⟩ := t2_separation (show q k' g ≠ q k h from hg)
    have h1 : ∃ᶠ y in 𝓝[Dᶜ] h, φ y ∈ ((↑) : H → OnePoint H) '' (q k' ⁻¹' P) :=
      hz.frequently (OnePoint.isOpenEmbedding_coe.isOpenMap.image_mem_nhds
        ((hP.preimage (hq.continuous k')).mem_nhds hgP))
    have h2 : ∀ᶠ y in 𝓝[Dᶜ] h, q k y ∈ Q :=
      nhdsWithin_le_nhds ((hq.continuous k).continuousAt (hQ.mem_nhds hhQ))
    obtain ⟨y, ⟨g', hg', hy⟩, hyQ⟩ := (h1.and_eventually h2).exists
    exact disjoint_left.1 hPQ hg' ((apply_of_coord_eq hy.symm).2 ▸ hyQ)
  obtain ⟨z, hz⟩ := exists_clusterPt_of_compactSpace (map φ (𝓝[Dᶜ] h))
  refine ⟨z, fun N hN => ?_⟩
  obtain ⟨U, W, hU, hW, hzU, hFW, hUW⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_singleton (x := z)) (hF.subset (sdiff_subset (t := {z}))).isCompact
    disjoint_sdiff_right
  have hev : ∀ᶠ y in 𝓝[Dᶜ] h, φ y ∈ U ∩ interior N ∪ W := by
    by_contra hf
    obtain ⟨w, hw, hwc⟩ := ((hU.inter isOpen_interior).union hW).isClosed_compl.isCompact
      |>.exists_mapClusterPt_of_frequently (not_eventually.1 hf)
    by_cases hwz : w = z
    · exact hw (Or.inl ⟨hwz ▸ hzU rfl, hwz ▸ mem_interior_iff_mem_nhds.2 hN⟩)
    · exact hw (Or.inr (hFW ⟨hclus w hwc, hwz⟩))
  obtain ⟨U₀, hU₀, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hev
  obtain ⟨V, hV, hVU, hVc⟩ := hc h hh U₀ hU₀
  have hVD : V \ D ∈ 𝓝[Dᶜ] h := inter_mem (mem_nhdsWithin_of_mem_nhds hV) self_mem_nhdsWithin
  have himg : φ '' (V \ D) ⊆ U ∩ interior N := by
    refine IsPreconnected.subset_left_of_subset_union (hU.inter isOpen_interior) hW
      (hUW.mono_left inter_subset_left) ?_ ?_ (hVc.image φ fun y hy => ?_)
    · rintro _ ⟨y, hy, rfl⟩
      exact hsub ⟨hVU hy.1, hy.2⟩
    · have hfr : ∃ᶠ y in 𝓝[Dᶜ] h, φ y ∈ U ∩ interior N :=
        MapClusterPt.frequently hz (inter_mem (hU.mem_nhds (hzU rfl)) (interior_mem_nhds.2 hN))
      obtain ⟨y, hy, hyV⟩ := (hfr.and_eventually hVD).exists
      exact ⟨_, ⟨y, hyV, rfl⟩, hy⟩
    · exact ((hq.continuousAt_coord k' fun hA => hy.2 ((hq.mem_iff k y).1 hA)).comp
        (f := q k) (hq.continuous k).continuousAt).continuousWithinAt
  exact mem_map.2 (mem_of_superset hVD fun y hy =>
    (interior_subset : interior N ⊆ N) (himg (mem_image_of_mem φ hy)).2)

/-- **Cutting open.**  There is a compact space `R` with a map `π` onto the closure of the
complement of `A` that is one to one off `A`, and with the sides as charts around the points over
`A`. -/
theorem exists_cutOpen [CompactSpace X] [T2Space X] [T2Space H] [LocallyCompactSpace H] [Finite κ]
    (hA : IsClosed A) (hd : Dense Dᶜ)
    (hc : ∀ h ∈ D, ∀ U ∈ 𝓝 h, ∃ V ∈ 𝓝 h, V ⊆ U ∧ IsPreconnected (V \ D)) :
    ∃ (R : Set (X × (κ → OnePoint H))) (σ : ↥Aᶜ → R) (ι : κ → H → R), IsCompact R ∧
      (∀ x ∈ closure Aᶜ, ∃ r : R, r.1.1 = x) ∧ IsOpenEmbedding σ ∧ (∀ x, (σ x).1.1 = x) ∧
      (∀ r : R, r.1.1 ∉ A → r ∈ range σ) ∧ (∀ k, IsOpenEmbedding (ι k)) ∧
      (∀ k h, (ι k h).1.1 = q k h) ∧ ∀ r : R, r.1.1 ∈ A → ∃ k, r ∈ range (ι k) := by
  let G : X → X × (κ → OnePoint H) := fun x => (x, fun k => coord D (q k) x)
  let E : κ → κ → H → OnePoint H := fun k k' => extendFrom Dᶜ fun y => coord D (q k') (q k y)
  have hE : ∀ k k', Continuous (E k k') := fun k k' =>
    continuous_extendFrom hd fun h => hq.exists_tendsto hd hc k k' h
  have hEq : ∀ k k' h, h ∉ D → E k k' h = coord D (q k') (q k h) := fun k k' h hh =>
    extendFrom_eq (hd h) ((((hq.continuousAt_coord k' fun hA => hh ((hq.mem_iff k h).1 hA)).comp
      (f := q k) (hq.continuous k).continuousAt).tendsto).mono_left nhdsWithin_le_nhds)
  have hEk : ∀ k h, E k k h = h := fun k => congrFun ((hE k k).ext_on hd continuous_coe
    fun h hh => (hEq k k h hh).trans (hq.coord_apply k hh))
  let J : κ → H → X × (κ → OnePoint H) := fun k h => (q k h, fun k' => E k k' h)
  have hJ : ∀ k, Continuous (J k) := fun k =>
    (hq.continuous k).prodMk (continuous_pi fun k' => hE k k')
  have hJG : ∀ k h, h ∉ D → J k h = G (q k h) := fun k h hh =>
    Prod.ext rfl (funext fun k' => hEq k k' h hh)
  let S := G '' Aᶜ
  have hmem : ∀ k h, J k h ∈ closure S := fun k h =>
    map_mem_closure (hJ k) (hd h) fun y hy =>
      ⟨_, fun hA => hy ((hq.mem_iff k y).1 hA), (hJG k y hy).symm⟩
  have hG : ∀ x ∉ A, ContinuousAt G x := fun x hx => continuousAt_id.prodMk
    (continuousAt_pi.2 fun k => hq.continuousAt_coord k hx)
  -- a point with a coordinate on a side is on that side
  have hval : ∀ k, ∀ r ∈ closure S, ∀ h : H, r.2 k = h → r = J k h := by
    intro k r hr h hrh
    obtain ⟨K, hK, hKh⟩ := exists_compact_mem_nhds h
    have hO : IsOpen {s : X × (κ → OnePoint H) | s.2 k ∈ ((↑) : H → OnePoint H) '' interior K} :=
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_interior).preimage
        ((continuous_apply k).comp continuous_snd)
    have hcl := hO.inter_closure ⟨⟨h, mem_interior_iff_mem_nhds.2 hKh, hrh.symm⟩, hr⟩
    have hsub : {s : X × (κ → OnePoint H) | s.2 k ∈ ((↑) : H → OnePoint H) '' interior K} ∩ S ⊆
        J k '' K := by
      rintro _ ⟨⟨g, hg, hgs⟩, x, -, rfl⟩
      obtain ⟨hgD, rfl⟩ := apply_of_coord_eq hgs.symm
      exact ⟨g, interior_subset hg, hJG k g hgD⟩
    obtain ⟨g, -, rfl⟩ := closure_minimal hsub (hK.image (hJ k)).isClosed hcl
    rw [OnePoint.coe_injective ((hEk k g).symm.trans hrh)]
  have hoff : ∀ r ∈ closure S, r.1 ∉ A → r = G r.1 := by
    intro r hr hrA
    have hne : (𝓝[S] r).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hr
    have h1 : Tendsto (fun s : X × (κ → OnePoint H) => s.2) (𝓝[S] r) (𝓝 r.2) :=
      continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun s : X × (κ → OnePoint H) => (G s.1).2) (𝓝[S] r) (𝓝 (G r.1).2) :=
      ((continuous_snd.continuousAt.comp (hG _ hrA)).comp
        (f := Prod.fst) continuous_fst.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    refine Prod.ext rfl (tendsto_nhds_unique h1 (h2.congr' ?_))
    filter_upwards [self_mem_nhdsWithin] with s ⟨x, _, hx⟩
    rw [← hx]
  refine ⟨closure S, fun x => ⟨G x, subset_closure ⟨x, x.2, rfl⟩⟩, fun k h => ⟨J k h, hmem k h⟩,
    isClosed_closure.isCompact, fun x hx => ?_, ?_, fun _ => rfl, fun r hr => ?_, fun k => ?_,
    fun _ _ => rfl, fun r hr => ?_⟩
  · have hsub : Aᶜ ⊆ Prod.fst '' closure S := fun y hy => ⟨G y, subset_closure ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨r, hr, hrx⟩ := closure_minimal hsub
      (isClosed_closure.isCompact.image continuous_fst).isClosed hx
    exact ⟨⟨r, hr⟩, hrx⟩
  · have hGc : Continuous fun x : ↥Aᶜ => G x := continuous_iff_continuousAt.2 fun x =>
      (hG x x.2).comp (f := Subtype.val) continuous_subtype_val.continuousAt
    refine .of_continuous_injective_isOpenMap (hGc.subtype_mk _)
      (fun x y hxy => Subtype.ext (congrArg (fun r => r.1.1) hxy)) fun U hU => ?_
    have himg : (fun x : ↥Aᶜ => (⟨G x, subset_closure ⟨x, x.2, rfl⟩⟩ : closure S)) '' U =
        (fun r : closure S => r.1.1) ⁻¹' (Subtype.val '' U) := by
      ext r
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, hxr⟩
        have hxr' : (x : X) = r.1.1 := hxr
        exact ⟨x, hx, Subtype.ext ((congrArg G hxr').trans (hoff r r.2 (hxr' ▸ x.2)).symm)⟩
    rw [himg]
    exact (hA.isOpen_compl.isOpenMap_subtype_val U hU).preimage
      (continuous_fst.comp continuous_subtype_val)
  · exact ⟨⟨r.1.1, hr⟩, Subtype.ext (hoff r r.2 hr).symm⟩
  · refine .of_continuous_injective_isOpenMap ((hJ k).subtype_mk _) (fun g h hgh =>
      OnePoint.coe_injective ?_) fun U hU => ?_
    · rw [← hEk k g, ← hEk k h]
      exact congrArg (fun r : closure S => r.1.2 k) hgh
    · have himg : (fun h => (⟨J k h, hmem k h⟩ : closure S)) '' U =
          (fun r : closure S => r.1.2 k) ⁻¹' (((↑) : H → OnePoint H) '' U) := by
        ext r
        constructor
        · rintro ⟨h, hh, rfl⟩
          exact ⟨h, hh, (hEk k h).symm⟩
        · rintro ⟨h, hh, hhr⟩
          exact ⟨h, hh, Subtype.ext (hval k r r.2 h hhr.symm).symm⟩
      rw [himg]
      exact (OnePoint.isOpenEmbedding_coe.isOpenMap U hU).preimage
        ((continuous_apply k).comp (continuous_snd.comp continuous_subtype_val))
  · obtain ⟨K, hK, hKr⟩ := hq.exists_compact _ hr
    obtain ⟨O, hOsub, hO, hrO⟩ := eventually_nhds_iff.1 hKr
    have hcl := (hO.preimage continuous_fst).inter_closure (t := S) ⟨hrO, r.2⟩
    have hsub : Prod.fst ⁻¹' O ∩ S ⊆ ⋃ k, J k '' K := by
      rintro _ ⟨hxO, x, hx, rfl⟩
      obtain ⟨k, h, hhK, hkh⟩ := hOsub x hxO hx
      exact mem_iUnion.2 ⟨k, h, hhK, hkh ▸ hJG k h fun hhD => hx (hkh ▸ (hq.mem_iff k h).2 hhD)⟩
    obtain ⟨k, h, -, hkh⟩ := mem_iUnion.1 (closure_minimal hsub
      (isClosed_iUnion_of_finite fun k => (hK.image (hJ k)).isClosed) hcl)
    exact ⟨k, h, Subtype.ext hkh⟩

end IsSideFamily

end CutOpen

end
