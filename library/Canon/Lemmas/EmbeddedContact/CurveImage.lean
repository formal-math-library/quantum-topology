/-
A holomorphic curve in a symplectisation is determined by its image.
-/
import Canon.Lemmas.EmbeddedContact.CurveLocal
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.Extension

/-!
# Curves with one image

In the symplectisation of a closed contact manifold two somewhere injective curves with the same
image differ by a holomorphic change of parameter.  The points where a curve takes a value twice
contain no open set, since they would fill the connected set of points where the curve is immersed.
So near a point a curve with the image of another one is the other one after exactly one holomorphic
map, off isolated points, which are removable.

## Main results

* `EmbeddedContact.interior_doublePoints`: the double points contain no open set.
* `EmbeddedContact.exists_isPuncturedReparametrisation`: curves with one image are reparametrisations of each
  other.
-/

open scoped Manifold ContDiff Topology
open Set Filter FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {u v : Parametrisation M} {a : u.Domain} {b : v.Domain}

/-- The points off the punctures that a curve maps to a compact set. -/
theorem isCompact_interior_inter_preimage [T2Space M] [CompactSpace M] (hu : u.IsCurve α J)
    {K : Set (ℝ × M)} (hK : IsCompact K) : IsCompact (u.interior ∩ u.map ⁻¹' K) := by
  obtain ⟨hc, hT, -, -, hs, -, he, -⟩ := hu
  have h1 := (Parametrisation.isProperMap_restrict hs.continuousOn he).isCompact_preimage hK
  have h2 := h1.image continuous_subtype_val
  exact (Subtype.image_preimage_coe u.interior (u.map ⁻¹' K)) ▸ h2

/-- Points with convergent images converge along an ultrafilter. -/
theorem exists_tendsto_of_tendsto_map [T2Space M] [CompactSpace M] (hu : u.IsCurve α J) {ι : Type*}
    {𝒰 : Ultrafilter ι} {z : ι → u.Domain} {p : ℝ × M} (hz : ∀ᶠ i in 𝒰, z i ∈ u.interior)
    (h : Tendsto (fun i => u.map (z i)) 𝒰 (𝓝 p)) :
    ∃ a ∈ u.interior, Tendsto z 𝒰 (𝓝 a) ∧ u.map a = p := by
  obtain ⟨K, hK, hpK⟩ := exists_compact_mem_nhds p
  have h1 := isCompact_interior_inter_preimage hu hK
  obtain ⟨a, ha, hza⟩ := h1.ultrafilter_le_nhds (𝒰.map z) (le_principal_iff.2
    ((hz.and (h.eventually_mem hpK))))
  obtain ⟨-, hT, -, -, hs, -⟩ := hu
  exact ⟨a, ha.1, hza, tendsto_nhds_unique
    ((hs.continuousOn.continuousAt (u.isOpen_compl_punctures.mem_nhds ha.1)).tendsto.comp hza) h⟩

variable (u) in
/-- The points off the punctures whose image is also that of another point. -/
def doublePoints : Set u.Domain := {z ∈ u.interior | ∃ w ∈ u.interior, w ≠ z ∧ u.map w = u.map z}

/-- The points of a curve where it is immersed form a connected set. -/
theorem isPreconnected_regular [T2Space M] [CompactSpace M] (hα : Manifold3.IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hu : u.IsCurve α J) :
    IsPreconnected (u.interior \ {z | curveDeriv u z = 0}) := by
  have hc := isPreconnected_interior hu
  obtain ⟨-, hT, -⟩ := id hu
  refine hc.sdiff_of_forall_exists_nhds fun z hz U hU => ?_
  have h1 := eventually_nhdsWithin_iff.1 (eventually_curveDeriv_ne_zero hα hJ hu hz.1)
  obtain ⟨N, hN, hzN, hNO, hN'⟩ := Manifold.exists_isOpen_isPreconnected_diff_singleton
    (I := 𝓘(ℝ, ℂ)) (by rw [Complex.rank_real_complex]; norm_num)
    (BoundarylessManifold.isInteriorPoint (x := z))
    (inter_mem (inter_mem hU (u.isOpen_compl_punctures.mem_nhds hz.1)) h1)
  have h2 : (N ∩ u.interior) \ {z | curveDeriv u z = 0} = N \ {z} := by
    ext y
    refine ⟨fun hy => ⟨hy.1.1, fun h => hy.2 (h ▸ hz.2)⟩, fun hy =>
      ⟨⟨hy.1, (hNO hy.1).1.2⟩, (hNO hy.1).2 hy.2⟩⟩
  refine ⟨N, hN.mem_nhds hzN, fun y hy => (hNO hy).1.1, h2 ▸ hN', h2 ▸ ?_⟩
  have := neBot_nhdsNE z
  exact nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds (hN.mem_nhds hzN))
    (self_mem_nhdsWithin (a := z) (s := {z}ᶜ)))

/-- **The double points of a curve contain no open set.** -/
theorem interior_doublePoints [T2Space M] [CompactSpace M] (hα : Manifold3.IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hu : u.IsCurve α J) : interior (doublePoints u) = ∅ := by
  by_contra hne
  have hreg := isPreconnected_regular hα hJ hu
  have ⟨_, hT, _, _, hs, _, _, z₀, hz₀, hone, himm⟩ := hu
  have hS := u.isOpen_compl_punctures
  have hcont : ∀ a ∈ u.interior, ContinuousAt u.map a := fun a ha =>
    hs.continuousOn.continuousAt (hS.mem_nhds ha)
  have h1 : u.interior \ {z | curveDeriv u z = 0} ⊆ interior (doublePoints u) := by
    refine hreg.subset_of_closure_inter_subset isOpen_interior ?_ fun a ⟨hcl, ha, hda⟩ => ?_
    · obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.2 hne
      have := neBot_nhdsNE z
      have hz' := (interior_subset hz).1
      obtain ⟨y, hy, hy'⟩ := ((isOpen_interior.eventually_mem hz).filter_mono
        nhdsWithin_le_nhds |>.and (eventually_curveDeriv_ne_zero hα hJ hu hz')).exists
      exact ⟨y, ⟨(interior_subset hy).1, hy'⟩, hy⟩
    by_contra haO
    obtain ⟨𝒰, hO, h𝒰⟩ := mem_closure_iff_ultrafilter.1 hcl
    have hD : ∀ᶠ z in 𝒰, z ∈ doublePoints u := mem_of_superset hO interior_subset
    choose! w hwS hwne hw using fun (z : u.Domain) (hz : z ∈ doublePoints u) => hz.2
    have hlim : Tendsto (fun z => u.map (w z)) 𝒰 (𝓝 (u.map a)) :=
      ((hcont a ha).tendsto.mono_left h𝒰).congr' (hD.mono fun z hz => (hw z hz).symm)
    obtain ⟨b, hb, hwb, hba⟩ := exists_tendsto_of_tendsto_map hu (hD.mono hwS) hlim
    obtain ⟨U, hU, hinj⟩ := exists_nhds_injOn_map hα hJ hu ha hda
    have hUe : ∀ᶠ z in 𝒰, z ∈ U := h𝒰 hU
    have hbane : b ≠ a := by
      rintro rfl
      obtain ⟨z, ⟨hz, hzU⟩, hwU⟩ := ((hD.and hUe).and (hwb.eventually_mem hU)).exists
      exact hwne z hz (hinj hwU hzU (hw z hz))
    rcases exists_factor hα hJ hu hu ha hb hba hda with ⟨N, hN, N', hN', h⟩ | ⟨ρ, hρb, hρ, hopen, h⟩
    · obtain ⟨z, ⟨⟨hzO, hzU⟩, hwN⟩, hzN⟩ := (((show ∀ᶠ z in 𝒰, z ∈ interior (doublePoints u) from
        hO).and hUe |>.and (hwb.eventually_mem hN)).and (h𝒰 hN')).exists
      have hz := interior_subset hzO
      have h2 := h _ hwN _ hzN (hw z hz)
      refine haO ((hinj (mem_of_mem_nhds hU) hzU ?_) ▸ hzO)
      rw [← hw z hz, h2, hba]
    · refine haO (mem_interior_iff_mem_nhds.2 ?_)
      have h2 := hopen.self_of_nhds
      rw [hρb] at h2
      refine h2 (mem_map.2 ?_)
      have h3 := hρ.self_of_nhds.continuousAt
      filter_upwards [h, hS.mem_nhds hb, h3.eventually (hS.mem_nhds (hρb.symm ▸ ha)),
        (continuousAt_id.ne_iff_eventually_ne h3).1 (hρb.symm ▸ hbane)] with z hz hzS hzS' hne
      exact ⟨hzS', z, hzS, hne, hz⟩
  obtain ⟨w, hw, hne, h2⟩ := (interior_subset (h1 ⟨hz₀, fun h0 => one_ne_zero (himm 1
    (congrArg (fun T : ℂ →L[ℝ] ℝ × Space => (T 1).1) h0)
    (congrArg (fun T : ℂ →L[ℝ] ℝ × Space => (T 1).2) h0))⟩)).2
  exact hne (hone w hw h2)

/-- Near `b` the curve `v` is the curve `u` after the open holomorphic map `ρ`. -/
structure IsFactorAt (u v : Parametrisation M) (b : v.Domain) (ρ : v.Domain → u.Domain) : Prop where
  /-- The value is no puncture. -/
  mem : ρ b ∈ u.interior
  /-- The map is holomorphic. -/
  mdifferentiableAt : ∀ᶠ z in 𝓝 b, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ρ z
  /-- The map is open. -/
  isOpen : ∀ᶠ z in 𝓝 b, 𝓝 (ρ z) ≤ map ρ (𝓝 z)
  /-- The curves agree. -/
  eq : ∀ᶠ z in 𝓝 b, v.map z = u.map (ρ z)

namespace IsFactorAt

variable {ρ ρ' : v.Domain → u.Domain}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- Such a map is continuous. -/
theorem continuousAt (h : IsFactorAt u v b ρ) : ContinuousAt ρ b :=
  h.mdifferentiableAt.self_of_nhds.continuousAt

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- Such a map is one at the points nearby. -/
theorem eventually [T1Space u.Domain] (h : IsFactorAt u v b ρ) :
    ∀ᶠ z in 𝓝 b, IsFactorAt u v z ρ := by
  filter_upwards [h.continuousAt.eventually (u.isOpen_compl_punctures.mem_nhds h.mem),
    h.mdifferentiableAt.eventually_nhds, h.isOpen.eventually_nhds, h.eq.eventually_nhds]
    with z h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩

/-- The value of such a map is determined. -/
theorem apply_eq [T2Space M] [CompactSpace M] (hα : Manifold3.IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hu : u.IsCurve α J) (h : IsFactorAt u v b ρ)
    (h' : IsFactorAt u v b ρ') : ρ b = ρ' b := by
  obtain ⟨-, hT, -⟩ := id hu
  by_contra hne
  have h1 : doublePoints u ∈ 𝓝 (ρ b) := by
    refine h.isOpen.self_of_nhds (mem_map.2 ?_)
    filter_upwards [h.eventually, h'.eventually,
      (h.continuousAt.ne_iff_eventually_ne h'.continuousAt).1 hne] with z hz hz' hne'
    exact ⟨hz.mem, ρ' z, hz'.mem, hne'.symm, hz'.eq.self_of_nhds.symm.trans hz.eq.self_of_nhds⟩
  have h2 := mem_interior_iff_mem_nhds.2 h1
  rw [interior_doublePoints hα hJ hu] at h2
  exact h2

end IsFactorAt

/-- A curve with the image of another one is, off isolated points, locally that one after a
holomorphic map. -/
theorem eventually_exists_isFactorAt [T2Space M] [CompactSpace M]
    (hα : Manifold3.IsContactForm o α) (hJ : IsCompatibleStructure α J) (hu : u.IsCurve α J)
    (hv : v.IsCurve α J) (him : v.image ⊆ u.image) (hb : b ∈ v.interior) :
    ∀ᶠ z in 𝓝[≠] b, ∃ ρ, IsFactorAt u v z ρ := by
  have ⟨_, hT, _, _, hs, _⟩ := hv
  have hS := v.isOpen_compl_punctures
  have hcont : ∀ b ∈ v.interior, ContinuousAt v.map b := fun b hb =>
    hs.continuousOn.continuousAt (hS.mem_nhds hb)
  have him' : ∀ z ∈ v.interior, ∃ w ∈ u.interior, u.map w = v.map z := fun z hz =>
    him (mem_image_of_mem _ hz)
  have : Nonempty u.Domain := by
    obtain ⟨-, -, hc, -⟩ := hu
    infer_instance
  choose! w hwS hw using him'
  have h1 : ∀ᶠ z in 𝓝[≠] b, ∀ a ∈ u.interior, u.map a = v.map z → curveDeriv u a ≠ 0 := by
    by_contra hf
    have hf' := frequently_iff_neBot.1 (not_eventually.1 hf)
    obtain ⟨h𝒰, h𝒰'⟩ := le_inf_iff.1 (Ultrafilter.of_le (𝓝[≠] b ⊓
      𝓟 {z | ¬∀ a ∈ u.interior, u.map a = v.map z → curveDeriv u a ≠ 0}))
    set 𝒰 := Ultrafilter.of (𝓝[≠] b ⊓
      𝓟 {z | ¬∀ a ∈ u.interior, u.map a = v.map z → curveDeriv u a ≠ 0})
    have hbad : ∀ᶠ z in 𝒰, ∃ a ∈ u.interior, u.map a = v.map z ∧ curveDeriv u a = 0 := by
      filter_upwards [h𝒰' (mem_principal_self _)] with z hz
      simpa only [mem_ofPred_eq, not_forall, exists_prop, not_not] using hz
    choose! c hcS hc hc0 using fun (z : v.Domain)
      (hz : ∃ a ∈ u.interior, u.map a = v.map z ∧ curveDeriv u a = 0) => hz
    obtain ⟨a, ha, hca, hav⟩ := exists_tendsto_of_tendsto_map hu (hbad.mono hcS)
      (((hcont b hb).tendsto.mono_left (h𝒰.trans nhdsWithin_le_nhds)).congr'
        (hbad.mono fun z hz => (hc z hz).symm))
    obtain ⟨z, ⟨hz, hzb⟩, hza⟩ := ((hbad.and (h𝒰 (eventually_map_ne hα hJ hv hb))).and
      (hca.eventually (eventually_nhdsWithin_iff.1
        (eventually_curveDeriv_ne_zero hα hJ hu ha)))).exists
    have h2 : c z = a := by_contra fun h => hza h (hc0 z hz)
    exact hzb ((hc z hz).symm.trans ((congrArg u.map h2).trans hav))
  filter_upwards [h1, mem_nhdsWithin_of_mem_nhds (hS.mem_nhds hb)] with z hz hzS
  have hne := neBot_nhdsNE z
  have h𝒰 := Ultrafilter.of_le (𝓝[≠] z)
  set 𝒰 := Ultrafilter.of (𝓝[≠] z)
  have hlim : Tendsto v.map 𝒰 (𝓝 (v.map z)) :=
    (hcont z hzS).tendsto.mono_left (h𝒰.trans nhdsWithin_le_nhds)
  have hev : ∀ᶠ y in 𝒰, y ∈ v.interior := h𝒰 (mem_nhdsWithin_of_mem_nhds (hS.mem_nhds hzS))
  obtain ⟨a, ha, hwa, hav⟩ := exists_tendsto_of_tendsto_map hu (hev.mono hwS)
    (hlim.congr' (hev.mono fun y hy => (hw y hy).symm))
  rcases exists_factor hα hJ hu hv ha hzS hav.symm (hz a ha hav) with
    ⟨N, hN, N', hN', h⟩ | ⟨ρ, hρb, hρ, hopen, h⟩
  · exfalso
    obtain ⟨y, ⟨⟨hy, hyN⟩, hwN⟩, hyz⟩ := (((hev.and (h𝒰 (mem_nhdsWithin_of_mem_nhds hN))).and
      (hwa.eventually_mem hN')).and (h𝒰 self_mem_nhdsWithin)).exists
    exact hyz (h y hyN _ hwN (hw y hy).symm)
  · exact ⟨ρ, hρb.symm ▸ ha, hρ, hopen, h⟩

/-- A map near a puncture of a surface whose values come near a finite set converges. -/
theorem exists_tendsto_of_finite {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [T2Space Y] {T : Set Y} (hT : T.Finite) {F : X → Y} {x : X}
    (hF : ∀ᶠ z in 𝓝[≠] x, ContinuousAt F z)
    (hev : ∀ W, IsOpen W → T ⊆ W → ∀ᶠ z in 𝓝[≠] x, F z ∈ W) :
    ∃ y ∈ T, Tendsto F (𝓝[≠] x) (𝓝 y) := by
  obtain ⟨W, hW, hWd⟩ := hT.t2_separation
  obtain ⟨N, hN, hxN, hNO, hN'⟩ := Manifold.exists_isOpen_isPreconnected_diff_singleton
    (I := 𝓘(ℝ, ℂ)) (by rw [Complex.rank_real_complex]; norm_num)
    (BoundarylessManifold.isInteriorPoint (x := x)) (eventually_nhdsWithin_iff.1
      (hF.and (hev _ (isOpen_biUnion fun y _ => (hW y).2) fun y hy => mem_biUnion hy (hW y).1)))
  have hNx : N \ {x} ∈ 𝓝[≠] x := inter_mem (mem_nhdsWithin_of_mem_nhds (hN.mem_nhds hxN))
    self_mem_nhdsWithin
  have := neBot_nhdsNE x
  obtain ⟨z₀, hz₀⟩ := Filter.nonempty_of_mem hNx
  obtain ⟨y, hy, hyW⟩ := mem_iUnion₂.1 (hNO hz₀.1 hz₀.2).2
  have hsub : F '' (N \ {x}) ⊆ W y := by
    refine IsPreconnected.subset_left_of_subset_union (hW y).2
      (isOpen_biUnion (s := T \ {y}) fun t _ => (hW t).2) ?_ ?_ ⟨F z₀, mem_image_of_mem F hz₀, hyW⟩
      (hN'.image _ fun z hz => (hNO hz.1 hz.2).1.continuousWithinAt)
    · exact disjoint_iUnion₂_right.2 fun t ht => hWd hy ht.1 (Ne.symm ht.2)
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨t, ht, htz⟩ := mem_iUnion₂.1 (hNO hz.1 hz.2).2
      by_cases hty : t = y
      exacts [Or.inl (hty ▸ htz), Or.inr (mem_biUnion ⟨ht, hty⟩ htz)]
  refine ⟨y, hy, tendsto_def.2 fun V hV => ?_⟩
  obtain ⟨V', hV', hV'o, hyV'⟩ := mem_nhds_iff.1 hV
  filter_upwards [hNx, hev ((V' ∩ W y) ∪ ⋃ t ∈ T \ {y}, W t)
    ((hV'o.inter (hW y).2).union (isOpen_biUnion fun t _ => (hW t).2)) fun t ht => by
      by_cases hty : t = y
      exacts [Or.inl ⟨hty ▸ hyV', hty ▸ (hW t).1⟩, Or.inr (mem_biUnion ⟨ht, hty⟩ (hW t).1)]]
    with z hz hz'
  rcases hz' with h | h
  · exact hV' h.1
  · obtain ⟨t, ht, htz⟩ := mem_iUnion₂.1 h
    exact absurd htz (disjoint_left.1 (hWd hy ht.1 (Ne.symm ht.2)) (hsub (mem_image_of_mem F hz)))

/-- A curve whose image is contained in that of another one is the other one after a holomorphic
map. -/
theorem exists_holomorphic_lift [T2Space M] [CompactSpace M] (hα : Manifold3.IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hu : u.IsCurve α J) (hv : v.IsCurve α J)
    (him : v.image ⊆ u.image) : ∃ Φ : v.Domain → u.Domain, ∀ b ∈ v.interior,
      Φ b ∈ u.interior ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) Φ b ∧ u.map (Φ b) = v.map b := by
  classical
  have ⟨_, hT, hc, hD, hs, _⟩ := hu
  have ⟨_, hT', _, hD', hs', _⟩ := hv
  have : RiemannSurface u.Domain := { toIsManifold := hD, toT2Space := hT }
  have : RiemannSurface v.Domain := { toIsManifold := hD', toT2Space := hT' }
  have hne := fun b : v.Domain => neBot_nhdsNE b
  let φ : v.Domain → u.Domain := fun b =>
    if h : ∃ ρ, IsFactorAt u v b ρ then h.choose b else Classical.arbitrary _
  have hφ : ∀ {b ρ}, IsFactorAt u v b ρ → φ b = ρ b := fun {b ρ} h => by
    have h1 : ∃ ρ, IsFactorAt u v b ρ := ⟨ρ, h⟩
    exact (dif_pos h1).trans (h1.choose_spec.apply_eq hα hJ hu h)
  have hφρ : ∀ {b ρ}, IsFactorAt u v b ρ → φ =ᶠ[𝓝 b] ρ := fun h => h.eventually.mono fun z => hφ
  have hev := fun b (hb : b ∈ v.interior) => eventually_exists_isFactorAt hα hJ hu hv him hb
  have hlim : ∀ b ∈ v.interior, ∃ a, (a ∈ u.interior ∧ u.map a = v.map b) ∧
      Tendsto φ (𝓝[≠] b) (𝓝 a) := fun b hb => by
    refine exists_tendsto_of_finite (T := {a | a ∈ u.interior ∧ u.map a = v.map b}) ?_
      ((hev b hb).mono fun z ⟨ρ, h⟩ => h.continuousAt.congr (hφρ h).symm) fun W hW hTW => ?_
    · refine ((isCompact_interior_inter_preimage hu (isCompact_singleton (x := v.map b))).finite
        (isDiscrete_iff_nhdsNE.2 fun a ha => inf_principal_eq_bot.2 ?_))
      filter_upwards [eventually_map_ne hα hJ hu ha.1] with z hz hz'
      exact hz (hz'.2.trans ha.2.symm)
    · by_contra hf
      have hf' := frequently_iff_neBot.1 (not_eventually.1 hf)
      obtain ⟨h𝒰, h𝒰'⟩ := le_inf_iff.1 (Ultrafilter.of_le (𝓝[≠] b ⊓ 𝓟 {z | φ z ∉ W}))
      set 𝒰 := Ultrafilter.of (𝓝[≠] b ⊓ 𝓟 {z | φ z ∉ W})
      have h1 : ∀ᶠ z in 𝒰, φ z ∈ u.interior ∧ u.map (φ z) = v.map z := by
        filter_upwards [h𝒰 (hev b hb)] with z ⟨ρ, h⟩
        rw [hφ h]
        exact ⟨h.mem, h.eq.self_of_nhds.symm⟩
      have h2 : Tendsto v.map 𝒰 (𝓝 (v.map b)) := (hs'.continuousOn.continuousAt
        (v.isOpen_compl_punctures.mem_nhds hb)).tendsto.mono_left (h𝒰.trans nhdsWithin_le_nhds)
      obtain ⟨a, ha, hφa, hab⟩ := exists_tendsto_of_tendsto_map hu (h1.mono fun z hz => hz.1)
        (h2.congr' (h1.mono fun z hz => hz.2.symm))
      obtain ⟨z, hz, hz'⟩ := ((hφa.eventually_mem (hW.mem_nhds (hTW ⟨ha, hab⟩))).and
        (h𝒰' (mem_principal_self _))).exists
      exact hz' hz
  choose! Φ hΦ hΦlim using hlim
  have hΦρ : ∀ {b ρ}, b ∈ v.interior → IsFactorAt u v b ρ → Φ b = ρ b := fun {b ρ} hb h =>
    tendsto_nhds_unique (hΦlim b hb) ((h.continuousAt.tendsto.congr' (hφρ h).symm).mono_left
      nhdsWithin_le_nhds)
  refine ⟨Φ, fun b hb => ⟨(hΦ b hb).1, ?_, (hΦ b hb).2⟩⟩
  have hS := v.isOpen_compl_punctures.mem_nhds hb
  have h1 : ∀ᶠ z in 𝓝[≠] b, ∃ ρ, IsFactorAt u v z ρ ∧ z ∈ v.interior := by
    filter_upwards [hev b hb, mem_nhdsWithin_of_mem_nhds hS] with z ⟨ρ, h⟩ hz using ⟨ρ, h, hz⟩
  refine StableMappingClass.Moduli.mdifferentiableAt_of_eventually ?_
    (h1.mono fun z ⟨ρ, h, hz⟩ => ?_)
  · refine continuousAt_iff_punctured_nhds.2 ((hΦlim b hb).congr' (h1.mono fun z ⟨ρ, h, hz⟩ => ?_))
    rw [hφ h, hΦρ hz h]
  · refine h.mdifferentiableAt.self_of_nhds.congr_of_eventuallyEq ?_
    filter_upwards [h.eventually, v.isOpen_compl_punctures.mem_nhds hz] with y hy hy' using hΦρ hy' hy

/-- The maps `Φ` and `Ψ` are inverse holomorphic maps of the punctured surfaces of `u` and `v` that
carry the curves to each other. -/
structure IsPuncturedReparametrisation (u v : Parametrisation M) (Φ : v.Domain → u.Domain)
    (Ψ : u.Domain → v.Domain) : Prop where
  /-- No point goes to a puncture. -/
  mem : ∀ b ∈ v.interior, Φ b ∈ u.interior
  /-- No point goes back to a puncture. -/
  mem' : ∀ a ∈ u.interior, Ψ a ∈ v.interior
  /-- The maps are inverse. -/
  left_inv : ∀ b ∈ v.interior, Ψ (Φ b) = b
  /-- The maps are inverse. -/
  right_inv : ∀ a ∈ u.interior, Φ (Ψ a) = a
  /-- The first map is holomorphic. -/
  mdifferentiableAt : ∀ b ∈ v.interior, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) Φ b
  /-- The second map is holomorphic. -/
  mdifferentiableAt' : ∀ a ∈ u.interior, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) Ψ a
  /-- The first map carries `v` to `u`. -/
  map_eq : ∀ b ∈ v.interior, u.map (Φ b) = v.map b

/-- A holomorphic map of a curve to itself that keeps its values is the identity. -/
theorem eq_of_map_eq [T2Space M] [CompactSpace M] (hα : Manifold3.IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hu : u.IsCurve α J) {F : u.Domain → u.Domain}
    (hF : ∀ a ∈ u.interior, F a ∈ u.interior ∧ ContinuousAt F a ∧ u.map (F a) = u.map a)
    (ha : a ∈ u.interior) : F a = a := by
  obtain ⟨-, hT, -⟩ := id hu
  by_contra hne
  have h1 : a ∈ interior (doublePoints u) := by
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [u.isOpen_compl_punctures.mem_nhds ha,
      ((hF a ha).2.1.ne_iff_eventually_ne continuousAt_id).1 hne] with z hz hz'
    exact ⟨hz, F z, (hF z hz).1, hz', (hF z hz).2.2⟩
  rw [interior_doublePoints hα hJ hu] at h1
  exact h1

/-- **A curve is determined by its image**: two curves with the same image differ by a holomorphic
change of parameter. -/
theorem exists_isPuncturedReparametrisation [T2Space M] [CompactSpace M] (hα : Manifold3.IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hu : u.IsCurve α J) (hv : v.IsCurve α J)
    (him : u.image = v.image) : ∃ Φ Ψ, IsPuncturedReparametrisation u v Φ Ψ := by
  obtain ⟨Φ, hΦ⟩ := exists_holomorphic_lift hα hJ hu hv him.ge
  obtain ⟨Ψ, hΨ⟩ := exists_holomorphic_lift hα hJ hv hu him.le
  refine ⟨Φ, Ψ, fun b hb => (hΦ b hb).1, fun a ha => (hΨ a ha).1, fun b hb => ?_, fun a ha => ?_,
    fun b hb => (hΦ b hb).2.1, fun a ha => (hΨ a ha).2.1, fun b hb => (hΦ b hb).2.2⟩
  · refine eq_of_map_eq hα hJ hv (F := fun b => Ψ (Φ b)) (fun b hb => ?_) hb
    obtain ⟨h1, h2, h3⟩ := hΦ b hb
    obtain ⟨h4, h5, h6⟩ := hΨ _ h1
    exact ⟨h4, h5.continuousAt.comp h2.continuousAt, h6.trans h3⟩
  · refine eq_of_map_eq hα hJ hu (F := fun a => Φ (Ψ a)) (fun a ha => ?_) ha
    obtain ⟨h1, h2, h3⟩ := hΨ a ha
    obtain ⟨h4, h5, h6⟩ := hΦ _ h1
    exact ⟨h4, h5.continuousAt.comp h2.continuousAt, h6.trans h3⟩

end EmbeddedContact
