/-
Ambient isotopy of diagrams on a marked surface is isotopy of the surface without its marked
points.
-/
import Canon.Lemmas.MarkedSurface.OpenArcCover
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Separation.Connected

/-!
# Ambient isotopy of diagrams on a marked surface

Thurston (*A positive basis for surface skein algebras*, Definitions 2.1 and 2.4) calls two
diagrams on a marked surface `Σ = (S, M)` ambient isotopic if an isotopy of `Σ` relates them, where
`Σ` as a topological space is `S` without the marked points.  `MarkedSurface.AmbientIsotopic` asks
for an isotopy of `S` that fixes every marked point.  On a compact surface the two agree: an
isotopy of the complement of the marked points extends, by the identity, over the marked points.

## Main results

* `Checks.MarkedSurface.continuous_symm_of_locallyConnected`: on a locally compact, locally
  connected Hausdorff space, the inverses of a continuous family of homeomorphisms form a continuous
  family.
* `Checks.MarkedSurface.ambientIsotopic_iff_exists_isotopy_compl`: the form of the source.
-/

open Set Topology Filter MarkedSurface

namespace Checks.MarkedSurface

/-- **The inverses of a continuous family of homeomorphisms** of a locally compact, locally
connected Hausdorff space form a continuous family (Arens). -/
theorem continuous_symm_of_locallyConnected {T X : Type*} [TopologicalSpace T]
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [LocallyConnectedSpace X]
    {F : T → X ≃ₜ X} (hF : Continuous fun p : T × X => F p.1 p.2) :
    Continuous fun p : T × X => (F p.1).symm p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩ W hW
  set y₀ := (F t₀).symm x₀ with hy₀
  have hFy₀ : F t₀ y₀ = x₀ := (F t₀).apply_symm_apply x₀
  -- a relatively compact open neighbourhood `U` of the inverse image
  obtain ⟨K, hK, hKW, hKc⟩ := local_compact_nhds hW
  have hfr : IsCompact (frontier (interior K)) :=
    hKc.of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans (closure_minimal interior_subset hKc.isClosed))
  have hy₀K : y₀ ∈ interior K := mem_interior_iff_mem_nhds.2 hK
  -- the image of its frontier stays away from a connected neighbourhood `C` of `x₀`
  have hx₀ : x₀ ∉ F t₀ '' frontier (interior K) := by
    rintro ⟨y, hy, hyx⟩
    rw [(F t₀).injective (hyx.trans hFy₀.symm), isOpen_interior.frontier_eq] at hy
    exact hy.2 hy₀K
  obtain ⟨O, V, hO, hV, hKO, hxV, hOV⟩ :=
    (hfr.image (F t₀).continuous).separation_of_notMem hx₀
  obtain ⟨C, hCV, hCo, hxC, hC⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
    ‹LocallyConnectedSpace X› x₀ V (hV.mem_nhds hxV)
  obtain ⟨A, B, hA, -, hA₀, hB, hAB⟩ := generalized_tube_lemma (isCompact_singleton (x := t₀)) hfr
    (hO.preimage hF) (by
      rintro ⟨t, y⟩ ⟨rfl, hy⟩
      exact hKO (mem_image_of_mem _ hy))
  have hA' : {t | F t y₀ ∈ C} ∈ 𝓝 t₀ :=
    ((hF.comp (Continuous.prodMk_left y₀)).continuousAt (x := t₀)).preimage_mem_nhds
      (hCo.mem_nhds (by rwa [← hFy₀] at hxC))
  refine mem_map.2 (mem_of_superset (prod_mem_nhds (inter_mem (hA.mem_nhds (hA₀ rfl)) hA')
    (hCo.mem_nhds hxC)) ?_)
  rintro ⟨t, x⟩ ⟨⟨htA, htC⟩, hxC'⟩
  -- so the inverse image of `C` stays in `U`
  have hpre : IsPreconnected ((F t).symm '' C) :=
    hC.isPreconnected.image _ (F t).symm.continuous.continuousOn
  have hsub : (F t).symm '' C ⊆ interior K ∪ (closure (interior K))ᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    by_contra hcon
    rw [mem_union, not_or, mem_compl_iff, not_not] at hcon
    have hzf : (F t).symm z ∈ frontier (interior K) := by
      rw [isOpen_interior.frontier_eq]
      exact ⟨hcon.2, hcon.1⟩
    have hzO : F t ((F t).symm z) ∈ O := hAB (⟨htA, hB hzf⟩ : (t, (F t).symm z) ∈ A ×ˢ B)
    rw [(F t).apply_symm_apply] at hzO
    exact hOV.le_bot ⟨hzO, hCV hz⟩
  have hin := hpre.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) hsub
    ⟨y₀, ⟨F t y₀, htC, (F t).symm_apply_apply y₀⟩, hy₀K⟩
  exact hKW (interior_subset (hin (mem_image_of_mem _ hxC')))

section Extend

variable {S : Type*} {M : Set S}

open Classical in
/-- A map of the complement of `M` to itself, extended by the identity on `M`. -/
noncomputable def extendCompl (M : Set S) (g : ↥Mᶜ → ↥Mᶜ) (x : S) : S :=
  if h : x ∈ M then x else g ⟨x, h⟩

/-- The extended map fixes the points of `M`. -/
theorem extendCompl_of_mem (g : ↥Mᶜ → ↥Mᶜ) {x : S} (h : x ∈ M) : extendCompl M g x = x :=
  dif_pos h

/-- On the complement of `M` the extended map is the given one. -/
theorem extendCompl_coe (g : ↥Mᶜ → ↥Mᶜ) (x : ↥Mᶜ) : extendCompl M g x = g x :=
  dif_neg x.2

/-- The extension of a left inverse is a left inverse of the extension. -/
theorem extendCompl_extendCompl {f g : ↥Mᶜ → ↥Mᶜ} (h : Function.LeftInverse f g) (x : S) :
    extendCompl M f (extendCompl M g x) = x := by
  by_cases hx : x ∈ M
  · rw [extendCompl_of_mem g hx, extendCompl_of_mem f hx]
  · have h1 := extendCompl_coe g ⟨x, hx⟩
    have h2 := extendCompl_coe f (g ⟨x, hx⟩)
    rw [h] at h2
    exact (congrArg _ h1).trans h2

end Extend

variable {S : Type*} [TopologicalSpace S] [T2Space S] {M : Set S}

section Compact

variable [CompactSpace S] [LocallyConnectedSpace S]

/-- An isotopy of the complement of a finite set `M` in a compact, locally connected Hausdorff
space extends continuously by the identity on `M`. -/
theorem continuous_extendCompl (hM : M.Finite) {g : unitInterval → ↥Mᶜ ≃ₜ ↥Mᶜ}
    (hg : Continuous fun x : unitInterval × ↥Mᶜ => g x.1 x.2) (h0 : g 0 = Homeomorph.refl _) :
    Continuous fun x : unitInterval × S => extendCompl M (g x.1) x.2 := by
  have hMo : IsOpen Mᶜ := hM.isClosed.isOpen_compl
  have : LocallyConnectedSpace ↥Mᶜ := hMo.locallyConnectedSpace
  have : LocallyCompactSpace ↥Mᶜ := hMo.locallyCompactSpace
  have hG := continuous_symm_of_locallyConnected hg
  rw [continuous_iff_continuousAt]
  rintro ⟨t, m⟩
  by_cases hm : m ∈ M
  swap
  · have hemb : IsOpenEmbedding (Prod.map id Subtype.val : unitInterval × ↥Mᶜ → unitInterval × S) :=
      IsOpenEmbedding.id.prodMap hMo.isOpenEmbedding_subtypeVal
    refine (hemb.continuousAt_iff (x := (t, (⟨m, hm⟩ : ↥Mᶜ)))).1 ?_
    refine (continuous_subtype_val.comp hg).continuousAt.congr (Eventually.of_forall fun x => ?_)
    exact (extendCompl_coe (g x.1) x.2).symm
  intro V hV
  have hV' : V ∈ 𝓝 m := by
    have h := extendCompl_of_mem (g t) hm
    exact h ▸ hV
  -- disjoint neighbourhoods of `m` and of the rest of `M`
  obtain ⟨U, hU, hd⟩ := hM.t2_separation
  have hO : IsOpen (U m ∩ interior V) := (hU m).2.inter isOpen_interior
  have hO' : IsOpen (⋃ p ∈ M \ {m}, U p) := isOpen_biUnion fun p _ => (hU p).2
  have hOO' : Disjoint (U m ∩ interior V) (⋃ p ∈ M \ {m}, U p) := by
    rw [disjoint_iUnion₂_right]
    exact fun p hp => (hd hm hp.1 fun h => hp.2 h.symm).mono_left inter_subset_left
  have hmO : m ∈ U m ∩ interior V := ⟨(hU m).1, mem_interior_iff_mem_nhds.2 hV'⟩
  -- the isotopy moves points close to `m` outside their complement `K`
  set K : Set S := (U m ∩ interior V ∪ ⋃ p ∈ M \ {m}, U p)ᶜ with hK
  have hKM : K ⊆ Mᶜ := by
    refine compl_subset_compl.2 fun p hp => ?_
    by_cases hpm : p = m
    · exact Or.inl (hpm ▸ hmO)
    · exact Or.inr (mem_biUnion (⟨hp, hpm⟩ : p ∈ M \ {m}) (hU p).1)
  have hKc : IsCompact (Subtype.val ⁻¹' K : Set ↥Mᶜ) := by
    rw [IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hKM]
    exact (hO.union hO').isClosed_compl.isCompact
  set L : Set S := Subtype.val '' ((fun p : unitInterval × ↥Mᶜ => (g p.1).symm p.2) ''
    (univ ×ˢ (Subtype.val ⁻¹' K))) with hL
  have hLc : IsClosed L :=
    (((isCompact_univ.prod hKc).image hG).image continuous_subtype_val).isClosed
  have hmL : m ∉ L := by
    rintro ⟨x, -, hx⟩
    exact x.2 (hx ▸ hm)
  refine mem_map.2 (mem_of_superset (prod_mem_nhds univ_mem
    (inter_mem (hLc.isOpen_compl.mem_nhds hmL) (hO.mem_nhds hmO))) ?_)
  rintro ⟨s, x⟩ ⟨-, hxL, hxO⟩
  by_cases hx : x ∈ M
  · rw [mem_preimage, extendCompl_of_mem _ hx]
    exact interior_subset hxO.2
  · have hpre : IsPreconnected (range fun s : unitInterval => (g s ⟨x, hx⟩ : S)) :=
      isPreconnected_range (continuous_subtype_val.comp (hg.comp (Continuous.prodMk_left _)))
    have hsub : range (fun s : unitInterval => (g s ⟨x, hx⟩ : S)) ⊆
        U m ∩ interior V ∪ ⋃ p ∈ M \ {m}, U p := by
      rintro _ ⟨s, rfl⟩
      by_contra hcon
      exact hxL ⟨⟨x, hx⟩, ⟨(s, g s ⟨x, hx⟩), ⟨mem_univ _, hcon⟩, (g s).symm_apply_apply _⟩, rfl⟩
    have hin := hpre.subset_left_of_subset_union hO hO' hOO' hsub
      ⟨x, ⟨0, congrArg (fun e : ↥Mᶜ ≃ₜ ↥Mᶜ => (e ⟨x, hx⟩ : S)) h0⟩, hxO⟩
    exact interior_subset (s := V) (hin ⟨s, (extendCompl_coe (g s) ⟨x, hx⟩).symm⟩).2

/-- **An isotopy of the complement of the marked points extends to the surface**, by the identity
on the marked points. -/
theorem exists_isotopy_of_compl (hM : M.Finite) {g : unitInterval → ↥Mᶜ ≃ₜ ↥Mᶜ}
    (hg : Continuous fun x : unitInterval × ↥Mᶜ => g x.1 x.2) (h0 : g 0 = Homeomorph.refl _) :
    ∃ h : unitInterval → S ≃ₜ S, Continuous (fun x : unitInterval × S => h x.1 x.2) ∧
      h 0 = Homeomorph.refl S ∧ (∀ t, ∀ x ∈ M, h t x = x) ∧ ∀ t (x : ↥Mᶜ), h t x = g t x := by
  have hc := continuous_extendCompl hM hg h0
  refine ⟨fun t => Continuous.homeoOfEquivCompactToT2
    (f := { toFun := extendCompl M (g t)
            invFun := extendCompl M (g t).symm
            left_inv := extendCompl_extendCompl (g t).symm_apply_apply
            right_inv := extendCompl_extendCompl (g t).apply_symm_apply })
    (hc.comp (Continuous.prodMk_right t)), hc, ?_, fun t x hx => extendCompl_of_mem (g t) hx,
    fun t x => extendCompl_coe (g t) x⟩
  ext x
  change extendCompl M (g 0) x = x
  by_cases hx : x ∈ M
  · exact extendCompl_of_mem _ hx
  · rw [h0]
    exact extendCompl_coe (Homeomorph.refl _) ⟨x, hx⟩

/-- **Ambient isotopy in the form of the source.**  On a compact surface with finitely many marked
points, two diagrams are ambient isotopic exactly when an isotopy of the surface without its marked
points carries the one onto the other there. -/
theorem ambientIsotopic_iff_exists_isotopy_compl (hM : M.Finite) {K K' : Set S}
    (hK : IsCurveDiagram M K) (hK' : IsCurveDiagram M K') :
    AmbientIsotopic M K K' ↔ ∃ g : unitInterval → ↥Mᶜ ≃ₜ ↥Mᶜ,
      Continuous (fun x : unitInterval × ↥Mᶜ => g x.1 x.2) ∧ g 0 = Homeomorph.refl _ ∧
        g 1 '' (Subtype.val ⁻¹' K) = Subtype.val ⁻¹' K' := by
  constructor
  · rintro ⟨h, hc, h0, hfix, h1⟩
    have hmaps : ∀ t x, x ∈ Mᶜ ↔ h t x ∈ Mᶜ := fun t x =>
      not_congr ⟨fun hx => by rwa [hfix t x hx], fun hx => by
        rwa [(h t).injective (hfix t _ hx)] at hx⟩
    refine ⟨fun t => (h t).subtype (hmaps t), ?_, ?_, ?_⟩
    · exact (hc.comp (continuous_id.prodMap continuous_subtype_val)).subtype_mk _
    · ext x
      exact congrArg (fun e : S ≃ₜ S => e x) h0
    · ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact h1 ▸ mem_image_of_mem (h 1) hy
      · intro hx
        obtain ⟨y, hy, hyx⟩ : (x : S) ∈ h 1 '' K := h1 ▸ hx
        exact ⟨⟨y, (hmaps 1 y).2 (hyx ▸ x.2)⟩, hy, Subtype.ext hyx⟩
  · rintro ⟨g, hg, h0, h1⟩
    obtain ⟨h, hc, hh0, hfix, hh⟩ := exists_isotopy_of_compl hM hg h0
    refine ⟨h, hc, hh0, hfix, ?_⟩
    -- a diagram is the closure of its part off the marked points
    have hcl : ∀ L, IsCurveDiagram M L → closure (L \ M) = L := fun L hL => by
      refine (closure_minimal sdiff_subset hL.isCompact.isClosed).antisymm fun x hx => ?_
      by_cases hxM : x ∈ M
      · exact hL.mem_closure_diff ⟨hx, hxM⟩
      · exact subset_closure ⟨hx, hxM⟩
    have himg : h 1 '' (K \ M) = K' \ M := by
      have h2 : ∀ L : Set S, L \ M = Subtype.val '' (Subtype.val ⁻¹' L : Set ↥Mᶜ) := fun L => by
        rw [Subtype.image_preimage_coe, inter_comm]
        rfl
      rw [h2 K, h2 K', ← h1, image_image, image_image]
      exact image_congr fun x _ => hh 1 x
    rw [← hcl K hK, ← hcl K' hK', (h 1).image_closure, himg]

end Compact

end Checks.MarkedSurface
