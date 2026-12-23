/-
The closing piece of a presentation, carried along the orbits.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.ColumnRegion
import Canon.Lemmas.Manifold.FlowShift

/-!
# The closing piece

A hollow ball of a low region of the reversed flow is carried along the orbits onto the closed
complement of the open region of the hollow ball with columns, its sphere onto the part of the
region off the open one.  The hollow ball lies in this complement, and the flow carries both
into their interiors and the complement into the hollow ball: this is a smooth copy of it up to
the rounding of corners.

## Main results

* `Kirby.IsColumns.exists_closingPiece`.
-/

open Set Filter Metric Topology Function Canon
open scoped Manifold ContDiff

noncomputable section

namespace Kirby

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {k : ℕ} {c : Fin k → ℂ} {ε : ℝ}

/-- The boundary of the hollow ball is its part off the open hollow ball. -/
theorem mem_hollowSphere_iff {p : E4} : p ∈ hollowSphere (range c) ε ↔
    p ∈ squeezedHollow c ε 1 ∧ p ∉ openSqueezedHollow c ε 1 := by
  have hs : stretchSq 1 p = ‖p‖ ^ 2 := by simp [stretchSq, ← norm_sq_eq_add]
  show p ∈ hollowBall (range c) ε ∧ _ ↔ _
  rw [← squeezedHollow_one]
  refine and_congr_right fun hp => ⟨fun h ho => ?_, fun h => ?_⟩
  · rcases h with h | ⟨_, ⟨i, rfl⟩, hi⟩
    · have := ho.1
      rw [hs, h] at this
      norm_num at this
    · exact (ho.2 i).ne' hi
  · by_contra hno
    rw [not_or, not_exists] at hno
    refine h ⟨hp.1.lt_of_ne fun he => hno.1 ?_, fun i => (hp.2 i).lt_of_ne fun he => hno.2 (c i)
      ⟨⟨i, rfl⟩, he.symm⟩⟩
    rw [hs] at he
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg p) two_ne_zero).1 he

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W] [T2Space W]
  [CompactSpace W] {o o' : Manifold.Orientation (𝓡 4) W} {f : W → ℝ} {φ : ℝ → W → W}
  {X : W → E4} {a b : ℝ} {m : ℕ} {δ ρ r : ℝ} {Φ : E4 → W} {U : Set E4}
  {B : Fin m → ℂ × ℂ → W} {k' : ℕ} {c' : Fin k' → ℂ} {ε' : ℝ} {Φ' : E4 → W} {U' : Set E4}

/-- The hollow ball of a region at the upper end is carried along the orbits onto the closed
complement of the open region of the hollow ball with columns, which is a smooth copy of it. -/
theorem IsColumns.exists_closingPiece (hC : IsColumns f φ b Φ c ε B δ ρ)
    (h : IsHandleOrder f X φ a b) (hR : IsLowRegion o f φ a c ε Φ U)
    (hB : IsBoxSystem f X φ a B) (hr : 0 < r) (hrδ : r ≤ δ)
    (hR' : IsLowRegion o' (fun x => -f x) (fun t => φ (-t)) (-b) c' ε' Φ' U') {eA eB : W → ℝ}
    (hA : Manifold.IsShiftRegion (𝓡 4) φ (Φ' '' openSqueezedHollow c' ε' 1) eA)
    (hB' : Manifold.IsShiftRegion (𝓡 4) φ (columnRegion φ Φ c ε B r ρ)ᶜ eB) :
    ∃ ψ : hollowBall (range c') ε' → W, IsClosedEmbedding ψ ∧
      columnRegion φ Φ c ε B r ρ ∪ range ψ = univ ∧
      columnRegion φ Φ c ε B r ρ ∩ range ψ =
        columnRegion φ Φ c ε B r ρ \ openColumnRegion φ Φ c ε B r ρ ∧
      ψ '' {p | (p : E4) ∈ hollowSphere (range c') ε'} =
        columnRegion φ Φ c ε B r ρ \ openColumnRegion φ Φ c ε B r ρ ∧
      IsSmoothCopy (𝓡 4) (range ψ) (hollowBall (range c') ε') := by
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  set A := Φ' '' openSqueezedHollow c' ε' 1
  set P' := Φ' '' squeezedHollow c' ε' 1
  set R := columnRegion φ Φ c ε B r ρ
  set Ri := openColumnRegion φ Φ c ε B r ρ
  have hclB : closure Rᶜ = Riᶜ := hC.closure_compl_columnRegion h hR hB hr hrδ
  have hclA : closure A = P' := by
    refine subset_antisymm
      (closure_minimal (image_mono openSqueezedHollow_subset) (hR'.isCompact_image h1).isClosed)
      fun x hx => ?_
    have hlim : Tendsto (fun t : ℝ => φ t x) (𝓝[>] 0) (𝓝 x) := by
      simpa [h.isFlow.map_zero] using ((show Continuous fun t : ℝ => φ t x from
        h.isFlow.continuous.comp (continuous_id.prodMk continuous_const)).tendsto 0).mono_left
          nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simpa [A] using hR'.flow_mem_open h.neg.isFlow.continuous h.neg.isFlow.map_zero
      h.neg.isFlow.map_add h1 hx (neg_lt_zero.2 ht)
  have hhigh : ∀ x ∈ P', b < f x := by
    rintro _ ⟨p, hp, rfl⟩
    exact neg_lt_neg_iff.1 (hR'.below p (hR'.hollow_subset hp))
  have hhighR : ∀ x ∈ P', x ∉ R := fun x hx hxR =>
    (hhigh x hx).not_gt (hC.height_lt h hR hrδ hxR)
  have hAB : ∀ x ∈ closure A, ∃ t, φ t x ∈ Rᶜ := fun x hx =>
    ⟨0, by rw [h.isFlow.map_zero]; exact hhighR x (hclA ▸ hx)⟩
  have hBA : ∀ x ∈ closure Rᶜ, ∃ t, φ t x ∈ A := by
    intro x hx
    rw [hclB] at hx
    obtain ⟨q, hq, hlim⟩ := h.isGradientLike.exists_tendsto_atTop h.isFlow h.isMorse x
    have hqb : b < f q := by
      rcases lt_trichotomy (f q) b with hlt | heq | hgt
      · exact absurd (hC.mem_openColumnRegion_of_tendsto h hR hB hr hrδ hq hlt hlim) hx
      · exact absurd heq (h.ne_high hq)
      · exact hgt
    obtain ⟨T, hT⟩ := (((h.isMorse.1.continuous.tendsto q).comp hlim).eventually
      (eventually_gt_nhds hqb)).exists
    obtain ⟨s, -, hs⟩ := hR'.backward 1 h1 (φ T x) (neg_le_neg (le_of_lt hT))
    exact ⟨-s + T, by rw [h.isFlow.map_add]; exact hs⟩
  have hAout : ∀ x ∈ closure A, x ∉ A → ∃ t, φ t x ∉ closure Rᶜ := by
    intro x hx hxA
    rw [hclA] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨t, ht⟩ := hR'.mem_levelReach h.neg h1 hp fun ho => hxA ⟨p, ho, rfl⟩
    have hreach : Φ' p ∈ levelReach f φ b := ⟨-t, by simpa using ht⟩
    obtain ⟨q, hq, hbot⟩ := h.isGradientLike.exists_tendsto_atBot h.isFlow h.isMorse (Φ' p)
    obtain ⟨q', -, htop⟩ := h.isGradientLike.exists_tendsto_atTop h.isFlow h.isMorse (Φ' p)
    obtain ⟨s, hs⟩ := (hC.eventually_mem_openColumnRegion h hR hB hr hrδ hq
      (h.limits_of_mem_levelReach (Or.inr rfl) hreach hbot htop).1 hbot).exists
    exact ⟨s, by rw [hclB]; exact fun h' => h' hs⟩
  have hBout : ∀ x ∈ closure Rᶜ, x ∉ Rᶜ → ∃ t, φ t x ∉ closure A := fun x _ hx' => ⟨0, by
    rw [h.isFlow.map_zero, hclA]
    exact fun hP => hhighR x hP (notMem_compl_iff.1 hx')⟩
  obtain ⟨S, -, -, hSc, hSi, hSim, hSiff⟩ :=
    hA.exists_shift h.isFlow.contMDiff h.isFlow.map_zero h.isFlow.map_add hB' hAB hBA hAout hBout
  have hball : hollowBall (range c') ε' = squeezedHollow c' ε' 1 := squeezedHollow_one.symm
  have hmem : ∀ p : hollowBall (range c') ε', (p : E4) ∈ squeezedHollow c' ε' 1 := fun p =>
    hball ▸ p.2
  have hcl : ∀ p : hollowBall (range c') ε', Φ' p ∈ closure A := fun p =>
    hclA.symm ▸ ⟨p, hmem p, rfl⟩
  have : CompactSpace (hollowBall (range c') ε') :=
    isCompact_iff_compactSpace.1 (isCompact_hollowBall _ _)
  set ψ : hollowBall (range c') ε' → W := fun p => S (Φ' p)
  have hrange : range ψ = Riᶜ := by
    rw [← hclB, ← hSim, hclA]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨p, rfl⟩
      exact mem_image_of_mem S ⟨p, hmem p, rfl⟩
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨⟨p, hball.symm ▸ hp⟩, rfl⟩
  refine ⟨ψ, ?_, ?_, by rw [hrange]; rfl, ?_, ?_⟩
  · refine Continuous.isClosedEmbedding ?_ fun p q he =>
      Subtype.ext (hR'.injOn (hR'.hollow_subset (hmem p)) (hR'.hollow_subset (hmem q))
        (hSi (hcl p) (hcl q) he))
    refine hSc.comp_continuous ?_ hcl
    exact hR'.continuousOn.comp_continuous continuous_subtype_val fun p =>
      hR'.hollow_subset (hmem p)
  · rw [hrange, eq_univ_iff_forall]
    exact fun x => (em (x ∈ Ri)).imp (fun hx => openColumnRegion_subset hx) id
  · refine subset_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨notMem_compl_iff.1 fun hB'' => ?_, fun hx => ?_⟩
      · obtain ⟨y, hy, hye⟩ := (hSiff _ (hcl p)).1 hB''
        exact (mem_hollowSphere_iff.1 hp).2 (hR'.injOn
          (hR'.hollow_subset (openSqueezedHollow_subset hy)) (hR'.hollow_subset (hmem p)) hye ▸ hy)
      · exact (hrange ▸ mem_range_self p : ψ p ∈ Riᶜ) hx
    · obtain ⟨p, rfl⟩ : x ∈ range ψ := hrange.symm ▸ hx.2
      refine ⟨p, mem_hollowSphere_iff.2 ⟨hmem p, fun ho => ?_⟩, rfl⟩
      exact (hSiff _ (hcl p)).2 ⟨p, ho, rfl⟩ hx.1
  · have hforward : ∀ x ∈ P', ∀ t : ℝ, 0 < t → φ t x ∈ A := fun x hx t ht => by
      simpa [A] using hR'.flow_mem_open h.neg.isFlow.continuous h.neg.isFlow.map_zero
        h.neg.isFlow.map_add h1 hx (neg_lt_zero.2 ht)
    have hk : Φ' '' hollowBall (range c') ε' = P' := by rw [hball]
    have hsub : P' ⊆ range ψ := fun x hx => by
      rw [hrange, ← hclB]
      exact subset_closure (hhighR x hx)
    refine ⟨Φ', φ, fun p hp => (hR'.localDiffeo p (hR'.hollow_subset (hball ▸ hp))).contMDiffAt,
      fun p hp => ((hR'.localDiffeo p (hR'.hollow_subset (hball ▸ hp))).mfderivToContinuousLinearEquiv
        (by simp)).bijective,
      hR'.injOn.mono (hball ▸ hR'.hollow_subset), h.isFlow.contMDiff, h.isFlow.map_zero,
      h.isFlow.map_add, fun t ht x hx => ?_, fun t ht x hx => ?_, hk ▸ hsub, ?_⟩
    · rw [hrange, ← hclB] at hx ⊢
      exact interior_maximal subset_closure hB'.isOpen (hB'.flow_mem x hx t ht)
    · rw [hk] at hx ⊢
      exact interior_maximal (image_mono openSqueezedHollow_subset) hA.isOpen (hforward x hx t ht)
    · have hAmono : ∀ {x : W} {t t' : ℝ}, t ≤ t' → φ t x ∈ A → φ t' x ∈ A :=
        fun {x t t'} htt hx => by
          rcases htt.eq_or_lt with rfl | hlt
          · exact hx
          · rw [← sub_add_cancel t' t, h.isFlow.map_add]
            exact hforward _ (image_mono openSqueezedHollow_subset hx) _ (sub_pos.2 hlt)
      have hcpt : IsCompact (range ψ) := isCompact_range <| hSc.comp_continuous
        (hR'.continuousOn.comp_continuous continuous_subtype_val fun p =>
          hR'.hollow_subset (hmem p)) hcl
      obtain ⟨s, hs⟩ := hcpt.elim_finite_subcover (fun t : ℝ => φ t ⁻¹' A)
        (fun t => hA.isOpen.preimage (h.isFlow.continuous.comp (continuous_const.prodMk
          continuous_id)))
        fun x hx => mem_iUnion.2 (hBA x (by rwa [hclB, ← hrange]))
      obtain ⟨T, hT⟩ := s.bddAbove
      refine ⟨T, fun x hx => ?_⟩
      obtain ⟨t, hts, ht⟩ := mem_iUnion₂.1 (hs hx)
      rw [hk]
      exact image_mono openSqueezedHollow_subset (hAmono (hT hts) ht)

end Kirby

end
