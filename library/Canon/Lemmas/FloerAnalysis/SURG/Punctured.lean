/-
Admissibility for a family of circles two of which cross, by puncturing the surface at the crossing.
-/
import Canon.Lemmas.FloerAnalysis.ISO.PeriodicBridge
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Admissibility next to a crossing of the second family

In the surgery triangle the second family consists of the circles `β` and of the circle `δ_g`,
which meets `β_g` in one point `q`.  On the surface without `q` it is a family of disjoint cuts,
and a periodic domain of the surface restricts to one there.  So paths from the basepoints across
the circles of `α`, missing the second family, prove admissibility as they do for two families.

## Main results

* `FloerAnalysis.Surgery.isCutFunction_restrict`: cuts restrict to open subspaces.
* `FloerAnalysis.Surgery.eq_zero_of_crossing_punctured`: admissibility from crossing numbers.
-/

open Set Filter Topology Metric Manifold3 HeegaardFloer FloerAnalysis.Isotopy

namespace FloerAnalysis.Surgery

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : Y → X}

/-- A cut function restricts to an open subspace. -/
theorem isCutFunction_restrict {C : Set X} {c : X → ℝ} (h : IsCutFunction C c)
    (hf : IsOpenEmbedding f) : IsCutFunction (f ⁻¹' C) (c ∘ f) where
  isClosed := h.isClosed.preimage hf.continuous
  continuousOn := h.continuousOn.comp hf.continuous.continuousOn fun _ hx => hx
  sides p hp N hN := by
    obtain ⟨U, Up, Um, g, hU, hpU, hUN, hUp, hUm, hcp, hcm, hd, hun, hclp, hclm, hg, hgp, hgm⟩ :=
      h.sides (f p) hp _ (hf.isOpenMap.image_mem_nhds hN)
    have hrange : U ⊆ range f := hUN.trans (image_subset_range _ _)
    have hsp : Up ⊆ range f := fun x hx => hrange (hun.subset (Or.inl hx)).1
    have hsm : Um ⊆ range f := fun x hx => hrange (hun.subset (Or.inr hx)).1
    refine ⟨f ⁻¹' U, f ⁻¹' Up, f ⁻¹' Um, g ∘ f, hU.preimage hf.continuous, hpU, ?_,
      hUp.preimage hf.continuous, hUm.preimage hf.continuous,
      hcp.preimage_of_isOpenMap hf.injective hf.isOpenMap hsp,
      hcm.preimage_of_isOpenMap hf.injective hf.isOpenMap hsm, hd.preimage f, ?_, ?_, ?_,
      hg.comp hf.continuous.continuousOn fun _ hx => hx, fun x hx => hgp _ hx,
      fun x hx => hgm _ hx⟩
    · intro x hx
      obtain ⟨y, hy, hyx⟩ := hUN hx
      exact hf.injective hyx ▸ hy
    · rw [← preimage_union, hun, preimage_sdiff]
    · rw [← hf.isOpenMap.preimage_closure_eq_closure_preimage hf.continuous]
      exact hclp
    · rw [← hf.isOpenMap.preimage_closure_eq_closure_preimage hf.continuous]
      exact hclm

/-- A crossing chart of the surface gives one of an open subspace that contains the crossing. -/
theorem exists_crossingChart_restrict (hf : IsOpenEmbedding f) {A B : Set X} {p : Y}
    {c : OpenPartialHomeomorph (univ : Set X) ℂ} (hc : IsCrossingChart univ A B (f p) c) :
    ∃ c' : OpenPartialHomeomorph (univ : Set Y) ℂ,
      IsCrossingChart univ (f ⁻¹' A) (f ⁻¹' B) p c' := by
  have : Nonempty Y := ⟨p⟩
  obtain ⟨r, hr, hr1, hmap⟩ := exists_ball_subset hc (hf.isOpen_range.mem_nhds (mem_range_self p))
  set e := (Homeomorph.Set.univ Y).toOpenPartialHomeomorph.trans
    (hf.toOpenPartialHomeomorph.trans ((Homeomorph.Set.univ X).symm.toOpenPartialHomeomorph.trans c))
  have hball : ball (0 : ℂ) r ⊆ e.target := fun z hz => by
    have h1 : z ∈ c.target := hc.1 ▸ ball_subset_ball hr1 hz
    simpa [e, h1, chartPoint] using hmap hz
  have he : ∀ z ∈ ball (0 : ℂ) r, f (e.symm z) = ((c.symm z : (univ : Set X)) : X) := fun z hz => by
    have h1 : ((c.symm z : (univ : Set X)) : X) ∈ range f := hmap hz
    simpa [e] using hf.toOpenPartialHomeomorph.right_inv (x := ((c.symm z : (univ : Set X)) : X))
      (by simpa using h1)
  let s : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ ((r : ℂ)⁻¹) (by simp [hr.ne'])
  refine ⟨(e.trans s.toOpenPartialHomeomorph).trans
    (OpenPartialHomeomorph.ofSet (ball (0 : ℂ) 1) isOpen_ball), ?_, ?_, fun z hz => ?_⟩
  · ext z
    simp only [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.ofSet_target,
      OpenPartialHomeomorph.ofSet_symm, OpenPartialHomeomorph.ofSet_apply, mem_inter_iff,
      mem_preimage, id_eq, Homeomorph.toOpenPartialHomeomorph_target, mem_univ, true_and]
    refine ⟨fun h => h.1, fun h => ⟨h, hball ?_⟩⟩
    simpa [s, abs_of_pos hr] using (mul_lt_iff_lt_one_right hr).2 (mem_ball_zero_iff.1 h)
  · apply hf.injective
    have := he 0 (mem_ball_self hr)
    simp only [OpenPartialHomeomorph.coe_trans_symm, OpenPartialHomeomorph.ofSet_symm,
      OpenPartialHomeomorph.ofSet_apply, Function.comp_apply, id_eq,
      Homeomorph.toOpenPartialHomeomorph_symm_apply]
    rw [show s.symm 0 = 0 by simp [s], this, hc.2.1]
  · have hz' : (r : ℂ) * z ∈ ball (0 : ℂ) r := by
      simpa [abs_of_pos hr] using (mul_lt_iff_lt_one_right hr).2 (mem_ball_zero_iff.1 hz)
    have hs : s.symm z = (r : ℂ) * z := by simp [s]
    simp only [OpenPartialHomeomorph.coe_trans_symm, OpenPartialHomeomorph.ofSet_symm,
      OpenPartialHomeomorph.ofSet_apply, Function.comp_apply, id_eq,
      Homeomorph.toOpenPartialHomeomorph_symm_apply, mem_preimage, hs, he _ hz']
    have := hc.2.2 _ (ball_subset_ball hr1 hz')
    simpa [hr.ne'] using this

/-- The restriction of a periodic domain to an open subspace is periodic there. -/
theorem isPeriodicDomain_restrict (hf : IsOpenEmbedding f) {A B b : Set X} {φ : X → ℤ}
    (h : IsPeriodicDomain univ A B b φ) :
    IsPeriodicDomain univ (f ⁻¹' A) (f ⁻¹' B) (f ⁻¹' b) (φ ∘ f) := by
  refine ⟨fun x hx y hy => ?_, fun y hy => h.2.1 _ hy, fun p hp c hc q hq => ?_⟩
  · refine eq_of_isPeriodicDomain h
      (isPreconnected_connectedComponentIn.image f hf.continuous.continuousOn) ?_
      (mem_image_of_mem f (mem_connectedComponentIn hx)) (mem_image_of_mem f hy)
    rintro _ ⟨z, hz, rfl⟩
    exact (connectedComponentIn_subset _ _ hz).2
  · have : Nonempty Y := ⟨p⟩
    refine h.2.2 (f p) hp ((Homeomorph.Set.univ X).toOpenPartialHomeomorph.trans
      (hf.toOpenPartialHomeomorph.symm.trans
        ((Homeomorph.Set.univ Y).symm.toOpenPartialHomeomorph.trans c))) ⟨?_, ?_, fun z hz => ?_⟩
      (fun j => f (q j)) fun j => ?_
    · rw [← hc.1]
      ext z
      simp
    · rw [← hc.2.1]
      rfl
    · exact hc.2.2 z hz
    · obtain ⟨z, hz, hzq⟩ := hq j
      exact ⟨z, hz, by rw [← hzq]; rfl⟩

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Admissibility next to a crossing.**  The second family consists of cuts `K` that meet one
another at most in `q`, a point off the first family, and are connected without `q`.  If for every
cut of the first family two paths from basepoints, missing the second family, cross it once
positively and once negatively and the others zero times, and every point off the second family
is joined to a basepoint off it, a periodic domain without negative multiplicity is zero. -/
theorem eq_zero_of_crossing_punctured [T1Space X] [LocallyConnectedSpace X] (F : CutFamily X ι)
    {q : X} (hqF : q ∉ F.union) {K : κ → Set X} {k : κ → X → ℝ}
    (hK : ∀ j, IsCutFunction (K j) (k j)) (hqK : q ∈ ⋃ j, K j)
    (hKd : Pairwise fun i j => K i ∩ K j ⊆ {q}) (hKc : ∀ j, IsConnected (K j \ {q}))
    (hX : IsPreconnected ({q}ᶜ : Set X))
    (hchart : ∀ p ∈ F.union ∩ ⋃ j, K j, ∃ c, IsCrossingChart univ F.union (⋃ j, K j) p c)
    {b : Set X} (hb : b ⊆ (F.union ∪ ⋃ j, K j)ᶜ) (hb0 : b.Nonempty)
    (hF : ∀ i, ∀ e : ℝ, e = 1 ∨ e = -1 → ∃ x ∈ b, ∃ y, y ∉ F.union ∧ ∃ γ : Path x y,
      (∀ t, γ t ∉ ⋃ j, K j) ∧ crossing (F.isCut i) γ = e ∧
        ∀ j, j ≠ i → crossing (F.isCut j) γ = 0)
    (hG : ∀ x ∉ ⋃ j, K j, ∃ y ∈ b, JoinedIn (⋃ j, K j)ᶜ y x)
    {φ : X → ℤ} (hφ : IsPeriodicDomain univ F.union (⋃ j, K j) b φ)
    (hpos : ∀ v ∈ univ \ (F.union ∪ ⋃ j, K j), 0 ≤ φ v) :
    ∀ v ∈ univ \ (F.union ∪ ⋃ j, K j), φ v = 0 := by
  have hf : IsOpenEmbedding (Subtype.val : ({q}ᶜ : Set X) → X) :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal
  have : PreconnectedSpace ({q}ᶜ : Set X) := isPreconnected_iff_preconnectedSpace.1 hX
  have : LocallyConnectedSpace ({q}ᶜ : Set X) := hf.locallyConnectedSpace
  have hne : ∀ {p : X}, p ∉ ⋃ j, K j → p ≠ q := fun h e => h (e ▸ hqK)
  let F' : CutFamily ({q}ᶜ : Set X) ι :=
    { curve := fun i => Subtype.val ⁻¹' F.curve i
      cut := fun i => F.cut i ∘ Subtype.val
      isCut := fun i => isCutFunction_restrict (F.isCut i) hf
      disjoint := fun i j hij => (F.disjoint hij).preimage _
      isConnected := fun i => ⟨by
          obtain ⟨x, hx⟩ := (F.isConnected i).nonempty
          exact ⟨⟨x, fun h => hqF (h ▸ F.mem_union.2 ⟨i, hx⟩)⟩, hx⟩,
        (F.isConnected i).isPreconnected.preimage_of_isOpenMap Subtype.val_injective hf.isOpenMap
          fun x hx => ⟨⟨x, fun h => hqF (h ▸ F.mem_union.2 ⟨i, hx⟩)⟩, rfl⟩⟩ }
  let G' : CutFamily ({q}ᶜ : Set X) κ :=
    { curve := fun j => Subtype.val ⁻¹' K j
      cut := fun j => k j ∘ Subtype.val
      isCut := fun j => isCutFunction_restrict (hK j) hf
      disjoint := fun i j hij => disjoint_left.2 fun x hi hj => x.2 (hKd hij ⟨hi, hj⟩)
      isConnected := fun j => ⟨by
          obtain ⟨x, hx, hxq⟩ := (hKc j).nonempty
          exact ⟨⟨x, hxq⟩, hx⟩, by
        have h := (hKc j).isPreconnected.preimage_of_isOpenMap Subtype.val_injective hf.isOpenMap
          fun x hx => ⟨⟨x, hx.2⟩, rfl⟩
        rwa [preimage_sdiff, show (Subtype.val : ({q}ᶜ : Set X) → X) ⁻¹' {q} = ∅ from
          eq_empty_of_forall_notMem fun x hx => x.2 hx, sdiff_empty] at h⟩ }
  have hFu : F'.union = Subtype.val ⁻¹' F.union := by simp [CutFamily.union, F', preimage_iUnion]
  have hGu : G'.union = Subtype.val ⁻¹' ⋃ j, K j := by simp [CutFamily.union, G', preimage_iUnion]
  have hw : IsWitness F' G' (Subtype.val ⁻¹' b) (F'.union ∪ G'.union)ᶜ := by
    refine isWitness_of_crossing (fun i e he => ?_) fun x hx => ?_
    · obtain ⟨x, hx, y, hy, γ, hγ, hγi, hγj⟩ := hF i e he
      let γ' : Path (⟨x, hne (by simpa using hγ 0)⟩ : ({q}ᶜ : Set X))
          ⟨y, hne (by simpa using hγ 1)⟩ :=
        { toFun := fun t => ⟨γ t, hne (hγ t)⟩
          continuous_toFun := by fun_prop
          source' := Subtype.ext γ.source
          target' := Subtype.ext γ.target }
      have key : ∀ j, crossing (F'.isCut j) γ' = crossing (F.isCut j) γ := fun j => rfl
      refine ⟨_, hx, _, ?_, γ', fun t h => hγ t (hGu.subset h), (key i).trans hγi,
        fun j hj => (key j).trans (hγj j hj)⟩
      rintro (h | h)
      · exact hy (hFu.subset h)
      · exact hγ 1 (by simpa using hGu.subset h)
    · obtain ⟨y, hy, hj⟩ := hG x fun h => hx (hGu.symm.subset h)
      refine ⟨⟨y, hne hj.source_mem⟩, hy, ?_⟩
      refine ⟨{ toFun := fun t => ⟨hj.somePath t, hne (hj.somePath_mem t)⟩
                continuous_toFun := by fun_prop
                source' := Subtype.ext hj.somePath.source
                target' := Subtype.ext hj.somePath.target }, fun t h => ?_⟩
      exact hj.somePath_mem t (hGu.subset h)
  intro v hv
  have hvq : v ≠ q := hne fun h => hv.2 (Or.inr h)
  have hφ' := isPeriodicDomain_restrict hf hφ
  rw [← hFu, ← hGu] at hφ'
  refine hw.periodicDomain_eq_zero (fun x hx h => ?_) ?_ Subset.rfl (fun p hp => ?_) hφ'
    (fun x hx => hpos x ⟨mem_univ _, fun h => hx ?_⟩) (x := ⟨v, hvq⟩) fun h => hv.2 ?_
  · rw [hFu, hGu] at h
    exact hb hx h
  · obtain ⟨x, hx⟩ := hb0
    exact ⟨⟨x, hne fun h => hb hx (Or.inr h)⟩, hx⟩
  · rw [hFu, hGu] at hp ⊢
    obtain ⟨c, hc⟩ := hchart p hp
    exact exists_crossingChart_restrict hf hc
  · rw [hFu, hGu]
    exact h
  · rw [hFu, hGu] at h
    exact h

end FloerAnalysis.Surgery
