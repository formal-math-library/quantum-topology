/-
The disks of a conically smooth stratified space satisfy the axioms of disks.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Conical.DiskExchange
import Canon.Lemmas.Topology.Conical.DiskOpens

/-!
# The disks of a conically smooth stratified space

The finite disjoint unions of ranges of minimal charts form a class of disks, and along the
filtration by the ranks of the links they satisfy the axioms of a step: the charts of a step are
the minimal charts of that rank, and their boxes are products of open boxes of the cone-locus
with bounds on the radius.

## Main results

* `FactorizationHomology.Conical.isDiskClass_diskOpens`.
* `FactorizationHomology.Conical.exists_isDiskStep`.
-/

open Set Topology TopologicalSpace
open Topology.ConicallySmoothStratifiedSpace

noncomputable section

namespace FactorizationHomology.Conical

variable (X : ConicallySmoothStratifiedSpace)

/-- The disks of a conically smooth stratified space form a class of disks. -/
theorem isDiskClass_diskOpens : IsDiskClass X.diskOpens := by
  classical
  refine ⟨⟨∅, by simp, by simp, by simp⟩, ?_, ?_⟩
  · rintro _ ⟨s, hs, hsd, rfl⟩ _ ⟨t, ht, htd, rfl⟩ hst
    refine ⟨s ∪ t, fun c hc => (Finset.mem_union.1 hc).elim (hs c) (ht c), ?_, Finset.sup_union⟩
    rw [Finset.coe_union, pairwiseDisjoint_union]
    exact ⟨hsd, htd, fun a ha b hb _ => hst.mono (Finset.le_sup (f := id) ha)
      (Finset.le_sup (f := id) hb)⟩
  · rintro _ ⟨s, hs, hsd, rfl⟩ U R hUR hle
    refine ⟨s.filter (· ≤ R), fun c hc => hs c (Finset.mem_filter.1 hc).1,
      hsd.subset (Finset.coe_subset.2 (Finset.filter_subset _ _)), le_antisymm ?_ ?_⟩
    · exact Finset.sup_le fun c hc => le_inf (Finset.le_sup (f := id) (Finset.mem_filter.1 hc).1)
        (Finset.mem_filter.1 hc).2
    · rintro x ⟨hx, hxR⟩
      obtain ⟨c, hc, hxc⟩ : ∃ c ∈ s, x ∈ c := by
        simpa [Finset.sup_eq_iSup] using hx
      refine (Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨hc, ?_⟩) : c ≤ _) hxc
      obtain ⟨φ, hφ, hcφ⟩ := hs c hc
      exact IsPreconnected.subset_right_of_subset_union U.isOpen R.isOpen
        (Opens.coe_disjoint.2 hUR)
        (show (c : Set X.carrier) ⊆ U ∪ R from (Finset.le_sup (f := id) hc).trans hle)
        ⟨x, hxc, hxR⟩ (hcφ ▸ isPreconnected_range_chart hφ.1)

/-- The boxes of a chart: images of products of open boxes of the cone-locus with bounds on the
radius. -/
def boxesOf (φ : BasicChart ConicallySmoothStructure X.toStratifiedSpace) :
    Set (Opens X.carrier) :=
  {b | ∃ (u v : Fin φ.dim → ℝ) (ε : ℝ), 0 < ε ∧ (∀ i, u i < v i) ∧ (b : Set X.carrier) =
    φ.map '' (EuclideanSpace.openBox u v ×ˢ {c | (OpenCone.radius c : ℝ) < ε})}

/-- The disks satisfy the axioms of each step of the filtration by the ranks of the links. -/
theorem exists_isDiskStep (r : ℕ) : ∃ charts boxes,
    IsDiskStep X.diskOpens (X.rankPart r) (X.rankPart (r + 1 : ℕ)) charts boxes := by
  classical
  have htop := ENat.natCast_ne_top r
  rw [Nat.cast_succ]
  let charts : Set (Opens X.carrier) :=
    {c | ∃ φ, X.IsMinimalChart φ ∧ φ.str.1 = r ∧ (c : Set X.carrier) = range φ.map}
  choose ch hch using fun c (hc : c ∈ charts) => hc
  let boxes : Opens X.carrier → Set (Opens X.carrier) :=
    fun c => if hc : c ∈ charts then boxesOf X (ch c hc) else ∅
  have hb : ∀ {c : Opens X.carrier} (hc : c ∈ charts), boxes c = boxesOf X (ch c hc) :=
    fun hc => dif_pos hc
  refine ⟨charts, boxes, fun c hc b hb' x hx => ?_, fun c hc b hb' => ?_,
    fun c hc b hb' b' hb'' => ?_, fun c hc x hx hx₀ N hN => ?_, fun x hx hx₀ N hN => ?_,
    fun d hd hle => ?_⟩
  · rw [hb hc] at hb'
    obtain ⟨u, v, ε, -, -, he⟩ := hb'
    rw [SetLike.mem_coe.symm, he] at hx
    obtain ⟨z, -, rfl⟩ := hx
    rw [SetLike.mem_coe.symm, (hch c hc).2.2]
    exact mem_range_self z
  · rw [hb hc] at hb'
    obtain ⟨u, v, ε, hε, huv, he⟩ := hb'
    obtain ⟨τ, hτ, hτr⟩ := (hch c hc).1.exists_box huv hε
    refine ⟨{b}, fun d hd => ⟨τ, hτ, ?_⟩, ?_, Finset.sup_singleton⟩
    · rw [Finset.mem_singleton.1 hd, he, hτr]
    · rw [Finset.coe_singleton]
      exact pairwiseDisjoint_singleton _ _
  · rw [hb hc] at hb' hb'' ⊢
    obtain ⟨u, v, ε, hε, -, he⟩ := hb'
    obtain ⟨u', v', ε', hε', -, he'⟩ := hb''
    have hinter : ((b ⊓ b' : Opens X.carrier) : Set X.carrier) = (ch c hc).map ''
        (EuclideanSpace.openBox (u ⊔ u') (v ⊓ v') ×ˢ
          {c | (OpenCone.radius c : ℝ) < min ε ε'}) := by
      rw [Opens.coe_inf, he, he', ← image_inter (X.str.isOpenEmbedding_map (hch c hc).1.1).injective,
        prod_inter_prod, EuclideanSpace.openBox_inter]
      simp only [lt_min_iff]
      rfl
    by_cases h : ∀ i, (u ⊔ u') i < (v ⊓ v') i
    · exact Or.inl ⟨_, _, _, lt_min hε hε', h, hinter⟩
    · refine Or.inr ?_
      push Not at h
      obtain ⟨i, hi⟩ := h
      intro x hx
      rw [SetLike.mem_coe.symm, hinter] at hx
      obtain ⟨z, ⟨hz, -⟩, -⟩ := hx
      exact absurd ((hz i trivial).1.trans (hz i trivial).2) (not_lt.2 hi)
  · obtain ⟨hmin, hr, hcr⟩ := hch c hc
    rw [SetLike.mem_coe.symm, hcr] at hx
    obtain ⟨⟨p, s⟩, rfl⟩ := hx
    obtain rfl : s = OpenCone.apex := snd_eq_apex_of_notMem_rankPart hmin.1 hr.le hx₀
    have := X.str.compactSpace_link hmin.1
    have hpre : (ch c hc).map ⁻¹' N ∈ 𝓝 (p, OpenCone.apex) :=
      (N.isOpen.preimage (X.str.isOpenEmbedding_map hmin.1).continuous).mem_nhds hN
    obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.1 hpre
    obtain ⟨u, v, hp, huv⟩ := EuclideanSpace.exists_openBox_subset hV
    have hle : (𝓝 (0 : NNReal)).comap OpenCone.radius ≤
        𝓝 (OpenCone.apex : OpenCone (ch c hc).link.carrier) :=
      OpenCone.tendsto_nhds_apex (f := id) Filter.tendsto_comap
    obtain ⟨w, hw, hwW⟩ := hle hW
    obtain ⟨ε, hε, hεw⟩ := Metric.mem_nhds_iff.1 hw
    obtain ⟨τ, hτ, hτr⟩ := hmin.exists_box (fun i => (hp i trivial).1.trans (hp i trivial).2) hε
    refine ⟨⟨range τ.map, (X.str.isOpenEmbedding_map hτ.1).isOpen_range⟩, ?_, ?_, ?_⟩
    · rw [hb hc]
      exact ⟨u, v, ε, hε, fun i => (hp i trivial).1.trans (hp i trivial).2, hτr⟩
    · show _ ∈ range τ.map
      rw [hτr]
      exact ⟨_, ⟨hp, by simp [hε]⟩, rfl⟩
    · intro y hy
      obtain ⟨z, ⟨hz₁, hz₂⟩, rfl⟩ := (hτr.le (hy : y ∈ range τ.map) :)
      exact hVW ⟨huv hz₁, hwW (hεw (by simpa [Metric.mem_ball, NNReal.dist_eq] using hz₂))⟩
  · obtain ⟨φ, hφ, hr, hx', hsub⟩ := exists_isMinimalChart htop hx hx₀ N.isOpen hN
    exact ⟨⟨range φ.map, (X.str.isOpenEmbedding_map hφ.1).isOpen_range⟩, ⟨φ, hφ, hr, rfl⟩,
      hx', hsub⟩
  · obtain ⟨s, hs, hsd, rfl⟩ := hd
    refine ⟨s.filter (· ∈ charts), fun c hc => (Finset.mem_filter.1 hc).2,
      hsd.subset (Finset.coe_subset.2 (Finset.filter_subset _ _)), Finset.sup_le fun c hc => ?_⟩
    by_cases h : c ∈ charts
    · exact le_sup_of_le_left (Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨hc, h⟩))
    refine le_sup_of_le_right fun x hx => ?_
    obtain ⟨φ, hφ, hcφ⟩ := hs c hc
    have hlt : φ.str.1 < (r : ℕ∞) + 1 := by
      by_contra hge
      have h0 : φ.map (0, OpenCone.apex) ∈ c :=
        show _ ∈ (c : Set X.carrier) from hcφ ▸ mem_range_self _
      obtain ⟨ψ, hψ, hψr, hm⟩ := X.mem_rankPart.1 (hle (Finset.le_sup (f := id) hc h0))
      exact hφ.2 0 (X.mem_rankPart.2 ⟨ψ, hψ, hψr.trans_le (not_lt.1 hge), hm⟩)
    exact X.mem_rankPart.2 ⟨φ, hφ.1,
      lt_of_le_of_ne ((ENat.lt_add_one_iff htop).1 hlt) fun e => h ⟨φ, hφ, e, hcφ⟩, hcφ ▸ hx⟩

end FactorizationHomology.Conical

end
