/-
Cylinders in the limit of connected curves.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Cylinder
import Canon.Lemmas.EmbeddedContact.Index.ReparametrisedEnds
import Canon.Lemmas.EmbeddedContact.Nearby.LargeHeights
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Action
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CurrentPoints

/-!
# Cylinders in the limit of connected curves

If holomorphic curves tend to a current that consists of one curve and of cylinders over closed
orbits, then this curve has ends at these orbits: otherwise a neighbourhood of the cylinders would
separate the curves in the sequence.

## Main result

* `EmbeddedContact.TendstoCurrent.exists_isEnd`
-/

open Filter Manifold3 Metric Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {u : Parametrisation M} {P N : Set M →₀ ℕ}
  {𝒟 : Set (ℝ × M) →₀ ℕ} {C : Set M}
  {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} {v : ℕ → Parametrisation M}

/-- A curve that has no end at a closed orbit and does not meet the cylinder over it stays away from
the orbit. -/
theorem Parametrisation.IsCurve.exists_mem_nhdsSet (hα : IsContactForm o α) (hu : u.IsCurve α J)
    (hC : C ∈ reebOrbits α) (hd : ∀ z ∈ u.interior, (u.map z).2 ∉ C)
    (he : ∀ z ∈ u.punctures, ∀ σ k, ¬ u.IsEnd α z σ C k) :
    ∃ V ∈ 𝓝ˢ C, ∀ z ∈ u.interior, (u.map z).2 ∉ V := by
  have := hu.1
  have hCc := (isCompact_of_mem_reebOrbits hα hC).isClosed
  have h1 (w : u.Domain) : ∃ V ∈ 𝓝ˢ C, ∀ᶠ z in 𝓝 w, z ∈ u.interior → (u.map z).2 ∉ V := by
    by_cases hw : w ∈ u.interior
    · obtain ⟨V, hV, V', hV', h1⟩ := Filter.disjoint_iff.1
        (disjoint_nhds_nhdsSet.2 (hCc.closure_eq.symm ▸ hd w hw))
      exact ⟨V', hV', ((continuous_snd.continuousAt.comp (hu.continuousAt hw)).eventually_mem
        hV).mono fun z hz _ => disjoint_left.1 h1 hz⟩
    · obtain ⟨σ, C', k, h2⟩ := hu.2.2.2.2.2.2.1 w (not_not.1 hw)
      obtain ⟨-, γ, T, -, hγ, hC', -⟩ := id h2
      have h3 : Disjoint C' C := disjoint_left.2 fun x hx hx' =>
        he w (not_not.1 hw) σ k (eq_of_mem_reebOrbits hα ⟨γ, T, hγ, hC'⟩ hC hx hx' ▸ h2)
      obtain ⟨V, hV, V', hV', h1⟩ := Filter.disjoint_iff.1 (disjoint_nhdsSet_nhdsSet
        (isCompact_of_mem_reebOrbits hα ⟨γ, T, hγ, hC'⟩).isClosed hCc h3)
      refine ⟨V', hV', (eventually_nhdsWithin_iff.1 ((h2.tendsToEnd hα).near hV)).mono
        fun z hz hzi => disjoint_left.1 h1 (hz ?_ 0 (by simp))⟩
      rintro rfl
      exact hw hzi
  choose V hV h1 using h1
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover _ fun w _ => h1 w
  refine ⟨⋂ w ∈ t, V w, (biInter_finset_mem t).2 fun w _ => hV w, fun z hz hzV => ?_⟩
  obtain ⟨w, hw, h2⟩ := mem_iUnion₂.1 (ht.2 (mem_univ z))
  exact h2 hz (mem_iInter₂.1 hzV w hw)

omit [CompactSpace M] in
/-- A curve whose image is the cylinder over a closed orbit has an end there. -/
theorem Parametrisation.IsCurve.exists_isEnd_of_image_eq (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hu : u.IsCurve α J) (hC : C ∈ reebOrbits α)
    (h : u.image = univ ×ˢ C) : ∃ z ∈ u.punctures, ∃ σ k, u.IsEnd α z σ C k := by
  obtain ⟨γ, T, hγ, rfl⟩ := hC
  obtain ⟨hw, hwi, hwe⟩ := isCurve_orbitCylinder hα hJ hγ
  obtain ⟨φ, hφ⟩ := exists_isReparametrisation hα hJ hw hu (hwi.trans h.symm)
  obtain ⟨σ, C, k, he, h1, -⟩ := hφ.hasEnds hwe
  classical
  have h2 : range γ ∈ (Finsupp.single (range γ) 1 : Set M →₀ ℕ).support := by simp
  rw [h1] at h2
  obtain ⟨z, hz, h3⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h2)
  have hz := (Finset.mem_filter.1 hz).1
  exact ⟨z, hz, σ z, k z, Finset.mem_singleton.1 (Finsupp.support_single_subset h3) ▸ he z hz⟩

/-- **Cylinders in the limit** of curves lie over the ends of the other component. -/
theorem TendstoCurrent.exists_isEnd (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (h : TendstoCurrent α J α' X' v P N 𝒟) (hu : u.IsCurve α J) (hu𝒟 : 𝒟 u.image ≠ 0)
    (hd : ∀ S ∈ 𝒟.support, S = u.image ∨ ∃ C ∈ reebOrbits α, S = univ ×ˢ C ∧ Disjoint S u.image)
    (hC : C ∈ reebOrbits α) (hC0 : 𝒟 (univ ×ˢ C) ≠ 0) :
    ∃ z ∈ u.punctures, ∃ σ k, u.IsEnd α z σ C k := by
  classical
  by_contra! hne
  obtain ⟨c, hc, hlim⟩ := h.exists_isBrokenLimit
  have hX := isTamedStructure_complexStructure hα hJ
  have hPN := (hlim.isTamedCurrent 0).isOrbitSet
  have hCc := (isCompact_of_mem_reebOrbits hα hC).isClosed
  have hCd : Disjoint (univ ×ˢ C) u.image := by
    rcases hd _ (Finsupp.mem_support_iff.2 hC0) with h1 | ⟨C', hC', h1, h2⟩
    · obtain ⟨z, hz, σ, k, h2⟩ := hu.exists_isEnd_of_image_eq hα hJ hC h1.symm
      exact absurd h2 (hne z hz σ k)
    · exact h2
  obtain ⟨V, hV, hVu⟩ := hu.exists_mem_nhdsSet hα hC (fun z hz hzC =>
    disjoint_left.1 hCd ⟨trivial, hzC⟩ (mem_image_of_mem _ hz)) hne
  -- a neighbourhood of the orbit away from the other orbits
  let F : Finset (Set M) := (P.support ∪ N.support ∪
    𝒟.support.image fun S => Prod.mk 0 ⁻¹' S).filter fun C' => C' ∈ reebOrbits α ∧ C' ≠ C
  have hF : {x | x ∈ V ∧ ∀ C' ∈ F, x ∉ C'} ∈ 𝓝ˢ C :=
    inter_mem hV ((Filter.eventually_all_finset F).2 fun C' hC' => by
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hC'
      exact (isCompact_of_mem_reebOrbits hα h1).isClosed.isOpen_compl.mem_nhdsSet.2
        fun x hx hx' => h2 (eq_of_mem_reebOrbits hα h1 hC hx' hx))
  obtain ⟨O, hO, hCO, hOV⟩ := normal_exists_closure_subset hCc isOpen_interior
    (subset_interior_iff_mem_nhdsSet.2 hF)
  have hfr {x : M} (hx : x ∈ frontier O) {C' : Set M} (hC' : C' ∈ reebOrbits α)
      (h1 : C' ∈ P.support ∪ N.support ∪ 𝒟.support.image fun S => Prod.mk 0 ⁻¹' S) : x ∉ C' := by
    rw [hO.frontier_eq] at hx
    by_cases h2 : C' = C
    · exact fun h3 => hx.2 (hCO (h2 ▸ h3))
    · exact (interior_subset (hOV hx.1)).2 C' (Finset.mem_filter.2 ⟨h1, hC', h2⟩)
  -- far up and far down the curves do not meet the frontier
  have hσ (σ : ℤˣ) : ∀ C' ∈ (if σ = 1 then P else N).support, (frontier O)ᶜ ∈ 𝓝ˢ C' := by
    intro C' hC'
    refine isClosed_frontier.isOpen_compl.mem_nhdsSet.2 fun x hx hxO => ?_
    split_ifs at hC'
    · exact hfr hxO (hPN.1 C' hC') (Finset.mem_union_left _ (Finset.mem_union_left _ hC')) hx
    · exact hfr hxO (hPN.2 C' hC') (Finset.mem_union_left _ (Finset.mem_union_right _ hC')) hx
  obtain ⟨S₁, h1⟩ := h.exists_forall_mem (hσ 1)
  obtain ⟨S₂, h2⟩ := h.exists_forall_mem (hσ (-1))
  have h3 := (hlim.tendstoCurve 0).eventually_notMem (Icc (-S₂) S₁ ×ˢ frontier O)
    (isCompact_Icc.prod isClosed_frontier.isCompact) (subset_univ _) fun q hq => by
      by_contra h3
      obtain ⟨S, hS, hqS⟩ := currentWeight_ne_zero_iff.1 h3
      rcases hd S hS with rfl | ⟨C', hC', rfl, -⟩
      · obtain ⟨z, hz, rfl⟩ := hqS
        exact hVu z hz (interior_subset (hOV (frontier_subset_closure hq.2))).1
      · refine hfr hq.2 hC' (Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, hS, ?_⟩)) hqS.2
        ext x
        simp
  -- they have points on both sides
  obtain ⟨x, hx⟩ : C.Nonempty := by
    obtain ⟨γ, T, -, rfl⟩ := hC
    exact range_nonempty γ
  obtain ⟨z, hz, -⟩ := hu.2.2.2.2.2.2.2
  have hc' := fun n => (hc n).2
  have h4 := (hlim.isTamedCurrent 0).eventually_exists_mem hα hX he hc' (hlim.tendstoCurve 0)
    (x := (0, x))
    (currentWeight_ne_zero_iff.2 ⟨_, Finsupp.mem_support_iff.2 hC0, trivial, hx⟩)
    (prod_mem_nhds univ_mem (hO.mem_nhds (hCO hx)))
  have h5 := (hlim.isTamedCurrent 0).eventually_exists_mem hα hX he hc' (hlim.tendstoCurve 0)
    (x := u.map z)
    (currentWeight_ne_zero_iff.2 ⟨_, Finsupp.mem_support_iff.2 hu𝒟, mem_image_of_mem _ hz⟩)
    (W := univ ×ˢ (closure O)ᶜ) (prod_mem_nhds univ_mem (isClosed_closure.isOpen_compl.mem_nhds
      fun h6 => hVu z hz (interior_subset (hOV h6)).1))
  obtain ⟨n, h1, h2, h3, ⟨y, hy, hyn⟩, y', hy', hyn'⟩ :=
    (h1.and (h2.and (h3.and (h4.and h5)))).exists
  have h6 : IsPreconnected (Prod.snd '' (v n).image) :=
    ((h.isTamedCurve n).isPreconnected_interior.image _
      (h.isTamedCurve n).2.2.2.2.1.continuousOn).image _ continuous_snd.continuousOn
  obtain ⟨x, -, hx, hx'⟩ := h6 O (closure O)ᶜ hO isClosed_closure.isOpen_compl (by
    rintro _ ⟨q, hq, rfl⟩
    by_contra h7
    rw [mem_union, not_or, notMem_compl_iff] at h7
    have h8 : q.2 ∈ frontier O := hO.frontier_eq ▸ ⟨h7.2, h7.1⟩
    refine h3 q ⟨⟨?_, ?_⟩, h8⟩ (by simpa [raise] using hq)
    · by_contra h9
      exact h2 q hq (by simp; linarith) h8
    · by_contra h9
      exact h1 q hq (by simp; linarith) h8) ⟨y.2, ⟨_, hyn, rfl⟩, hy.2⟩ ⟨y'.2, ⟨_, hyn', rfl⟩, hy'.2⟩
  exact hx' (subset_closure hx)

end EmbeddedContact
