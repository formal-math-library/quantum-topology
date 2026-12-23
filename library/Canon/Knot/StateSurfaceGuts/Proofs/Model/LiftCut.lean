/-
Lifting maps to a manifold cut along a surface.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.CutAlong

/-!
# Lifts to a cut manifold

A map into a manifold that sends a dense set off a closed surface and stays on one side of the
surface near each other point lifts continuously to the manifold cut along the
surface.  It stays on one side at a point that has small neighbourhoods meeting the dense set in
connected sets.

## Main results

* `SkeinStructure.StateSurface.exists_lift_cut`.
* `SkeinStructure.StateSurface.exists_lift_cut_of_preconnected`.
-/

open Set Filter Topology Manifold3 Manifold3.SideSpace

noncomputable section

namespace SkeinStructure.StateSurface

variable {M : Type*} [TopologicalSpace M] [T2Space M] {S : Set M} {X : Type*} [TopologicalSpace X]
  {π : X → M} {K : Type*} [TopologicalSpace K] {Φ : K → M} {K₀ : Set K}

/-- **Lifting.**  A continuous map that sends a dense set off the surface and the points of that
set near each other point to one side there lifts continuously to the cut manifold. -/
theorem exists_lift_cut [CompactSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    (hS : IsClosed S) (hflat : ∀ x ∈ S, ∃ e, IsSideChart S e ∧ x ∈ e.source)
    (hπ : IsCutAlongSurface S π) (hΦ : Continuous Φ) (hd : Dense K₀)
    (hoff : ∀ x ∈ K₀, Φ x ∉ S)
    (hone : ∀ x ∉ K₀, ∃ e, IsSideChart S e ∧ Φ x ∈ e.source ∧
      ∀ᶠ y in 𝓝[K₀] x, Φ y ∈ chartAbove e) :
    ∃ L : C(K, X), ∀ x, π (L x) = Φ x := by
  have hch := exists_sideChart hM hS hflat
  obtain ⟨h, hh⟩ := exists_homeomorph_sideSpace hM hS hflat hπ
  -- at the points of the dense set one of the sides of any chart serves
  have hall : ∀ x, ∃ e, IsSideChart S e ∧ Φ x ∈ e.source ∧
      ∀ᶠ y in 𝓝[K₀] x, Φ y ∈ chartAbove e := by
    intro x
    by_cases hx : x ∈ K₀
    · obtain ⟨e, he, hye⟩ := hch (Φ x)
      have hne : (e (Φ x)).1 2 ≠ 0 := fun h0 => hoff x hx ((he _ hye).2 h0)
      have key : ∀ f : OpenPartialHomeomorph M (EuclideanHalfSpace 3), Φ x ∈ chartAbove f →
          ∀ᶠ y in 𝓝[K₀] x, Φ y ∈ chartAbove f := fun f hf =>
        mem_nhdsWithin_of_mem_nhds (hΦ.continuousAt.preimage_mem_nhds
          (isOpen_chartAbove.mem_nhds hf))
      rcases hne.lt_or_gt with hlt | hgt
      · exact ⟨chartFlip e, he.flip, hye, key _ ⟨hye, by simpa using hlt⟩⟩
      · exact ⟨e, he, hye, key _ ⟨hye, hgt⟩⟩
    · exact hone x hx
  choose e he hsrc hev using hall
  have hne : ∀ x, (𝓝[K₀] x).NeBot := fun x => mem_closure_iff_nhdsWithin_neBot.1 (hd x)
  -- near a point the whole map is above in its chart
  have hnear : ∀ x, ∃ U, IsOpen U ∧ x ∈ U ∧ (∀ y ∈ U, Φ y ∈ chartUpper (e x)) ∧
      ∀ y ∈ U ∩ K₀, Φ y ∈ chartAbove (e x) := by
    intro x
    obtain ⟨V, hV, hxV, hVK⟩ := mem_nhdsWithin.1 (hev x)
    refine ⟨V ∩ Φ ⁻¹' (e x).source, hV.inter ((e x).open_source.preimage hΦ), ⟨hxV, hsrc x⟩,
      fun y hy => mem_chartUpper_of_neBot hy.2 ?_, fun y hy => hVK ⟨hy.1.1, hy.2⟩⟩
    refine mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_iff_nhds.2 fun O hO => ?_)
    obtain ⟨v, hvK, hvV, hvO⟩ := hd.inter_nhds_nonempty
      (inter_mem (hV.mem_nhds hy.1) (hΦ.continuousAt.preimage_mem_nhds hO))
    exact ⟨Φ v, hvO, hVK ⟨hvV, hvK⟩⟩
  choose U hU hxU hup habove using hnear
  let G : K → SideSpace S := fun x => side (he x) (Φ x) (hup x x (hxU x))
  have hproj : ∀ x, proj (G x) = Φ x := fun x => proj_side _ _
  have hchart : ∀ x, ∀ w ∈ U x, ∃ hw, G w = side (he x) (Φ w) hw := fun x w hw => by
    have hmem : G w ∈ ofChart S (e x) := by
      have hps : proj (G w) ∈ (e x).source := by rw [hproj]; exact (hup x w hw).1
      refine (mem_ofChart_or_flip (he x) hps).resolve_right fun hf => ?_
      have hf' : chartAbove (chartFlip (e x)) ∈ 𝓝[chartAbove (e w)] Φ w := hf.1
      have h1 : ∀ᶠ v in 𝓝[K₀] w, Φ v ∈ chartAbove (chartFlip (e x)) :=
        (tendsto_nhdsWithin_iff.2
          ⟨(hΦ.tendsto w).mono_left nhdsWithin_le_nhds, hev w⟩).eventually_mem hf'
      have h2 : ∀ᶠ v in 𝓝[K₀] w, Φ v ∈ chartAbove (e x) := by
        filter_upwards [nhdsWithin_le_nhds ((hU x).mem_nhds hw), self_mem_nhdsWithin] with v hv hvK
        exact habove x v ⟨hv, hvK⟩
      have := hne w
      obtain ⟨v, hv, hv'⟩ := (h2.and h1).exists
      exact disjoint_left.1 disjoint_chartAbove_flip hv hv'
    obtain ⟨hy, heq⟩ := exists_eq_side_of_mem_ofChart (he x) hmem
    simp only [hproj] at hy heq
    exact ⟨hy, heq⟩
  have hG : Continuous G := continuous_iff_continuousAt.2 fun x => by
    have hcw : Continuous fun w : U x => G w :=
      ((continuous_side (he x)).comp
        ((hΦ.comp continuous_subtype_val).subtype_mk fun w => (hchart x w w.2).choose)).congr
        fun w => (hchart x w w.2).choose_spec.symm
    exact (continuousOn_iff_continuous_domRestrict.2 hcw).continuousAt
      ((hU x).mem_nhds (hxU x))
  refine ⟨⟨fun x => h.symm (G x), h.symm.continuous.comp hG⟩, fun x => ?_⟩
  rw [ContinuousMap.coe_mk, ← hh, h.apply_symm_apply, hproj]

/-- Lifting when each point outside the dense set has small neighbourhoods that meet it in
connected sets. -/
theorem exists_lift_cut_of_preconnected [CompactSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M)
    (hS : IsClosed S) (hflat : ∀ x ∈ S, ∃ e, IsSideChart S e ∧ x ∈ e.source)
    (hπ : IsCutAlongSurface S π) (hΦ : Continuous Φ) (hd : Dense K₀)
    (hoff : ∀ x ∈ K₀, Φ x ∉ S)
    (hcon : ∀ x ∉ K₀, ∀ W ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ W ∧ IsPreconnected (V ∩ K₀)) :
    ∃ L : C(K, X), ∀ x, π (L x) = Φ x := by
  refine exists_lift_cut hM hS hflat hπ hΦ hd hoff fun x hx => ?_
  obtain ⟨e, he, hye⟩ := exists_sideChart hM hS hflat (Φ x)
  obtain ⟨V, hV, hVW, hVc⟩ := hcon x hx _
    (hΦ.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hye))
  have hsub : Φ '' (V ∩ K₀) ⊆ chartAbove e ∪ chartAbove (chartFlip e) := by
    rintro _ ⟨v, ⟨hvV, hvK⟩, rfl⟩
    have hne : (e (Φ v)).1 2 ≠ 0 := fun h0 => hoff v hvK ((he _ (hVW hvV)).2 h0)
    rcases hne.lt_or_gt with h | h
    · exact Or.inr ⟨hVW hvV, by simpa using h⟩
    · exact Or.inl ⟨hVW hvV, h⟩
  have key : ∀ f, Φ '' (V ∩ K₀) ⊆ chartAbove f → ∀ᶠ y in 𝓝[K₀] x, Φ y ∈ chartAbove f :=
    fun f hf => mem_of_superset (inter_mem_nhdsWithin K₀ hV)
      fun y hy => hf ⟨y, ⟨hy.2, hy.1⟩, rfl⟩
  rcases (hVc.image Φ hΦ.continuousOn).subset_or_subset isOpen_chartAbove isOpen_chartAbove
    disjoint_chartAbove_flip hsub with h | h
  · exact ⟨e, he, hye, key _ h⟩
  · exact ⟨chartFlip e, he.flip, hye, key _ h⟩

end SkeinStructure.StateSurface

end
