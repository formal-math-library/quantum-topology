/-
The points at which a cusp label weighs one half, for a developed complex.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.ConedCombination
import Canon.Lemmas.LowDimensionalTopology.Tower.CuspRescale
import Canon.Lemmas.LowDimensionalTopology.Tower.StarChart

/-!
# The levels of a cusp label

The points at which an infinite label of a developed complex weighs one half are the translates
of a compact set of them under the stabiliser of the label, and they develop onto the points of
the orbit complex at which the orbit of the label weighs one half.

## Main results

* `LowDimensionalTopology.Tower.IsDeveloped.exists_isCompact_level`: a compact fundamental set of a level.
* `LowDimensionalTopology.Tower.IsDeveloped.exists_mem_level`: the level develops onto the link.
-/

open Set Filter Topology Pointwise Hyperbolic Hyperbolic.UpperHalfSpace Manifold3.Straighten
open scoped MatrixGroups Classical

noncomputable section

namespace LowDimensionalTopology.Tower

section Label

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : G →* (V ≃L[ℝ] V)} {B : G → V →L[ℝ] ℝ} {τ : V →L[ℝ] ℝ} {future C : Set V} {q : Set G → V}
  {A : Set G} {x : V}

namespace IsDeveloped

variable (h : IsDeveloped ρ B τ future C q)
include h

/-- The weight at the orbit of a bare label that weighs is its weight. -/
theorem developedPoint_orbit (hx : x ∈ C) (hb : 0 < starWeight B τ C q A x)
    {c : LabelChain (labels B '' C)} (hc : c.1 = {A}) :
    developedPoint B τ C q x c.orbit = starWeight B τ C q A x := by
  obtain ⟨hw, -⟩ := h.markWeight_spec hx
  obtain ⟨D, hnest, hD, hfull, hval, -⟩ := hw.exists_nested
  obtain ⟨d, hd, hdA⟩ :=
    hfull {A} (Finset.singleton_subset_iff.2 (mem_support_of_starWeight_pos hb)) hb
  rw [show c = d from Subtype.ext (hc.trans hdA.symm), developedPoint, hval d hd, hdA, starWeight]

variable [Fintype (ChainOrbit (labels B '' C))]

/-- A positive weight at the orbit of a bare cusp label is that of one of its translates. -/
theorem exists_smul_starWeight (hAi : A.Infinite) (hx : x ∈ C)
    {c : LabelChain (labels B '' C)} (hc : c.1 = {A})
    (hpos : 0 < developedPoint B τ C q x c.orbit) :
    ∃ g : G, developedPoint B τ C q x c.orbit = starWeight B τ C q (g • A) x := by
  have hv : IsCuspVertex c.orbit := ⟨c, rfl, fun A' hA' => by
    rw [hc, Finset.mem_singleton] at hA'
    exact hA' ▸ hAi⟩
  obtain ⟨A', hA', hAi', he⟩ := h.exists_starWeight_of_developedPoint hx hv hpos.ne'
  let d : LabelChain (labels B '' C) :=
    ⟨{A'}, Finset.singleton_nonempty A', by simpa using hA', by simp⟩
  have hdv : IsCuspVertex d.orbit := ⟨d, rfl, fun D hD => by
    rw [Finset.mem_singleton.1 hD]
    exact hAi'⟩
  have hd : 0 < developedPoint B τ C q x d.orbit := by
    rw [h.developedPoint_orbit hx (he ▸ hpos) (c := d) rfl, ← he]
    exact hpos
  obtain ⟨s, hs, -, hzero⟩ := mem_iUnion₂.1 (h.markWeight_spec hx).1.modelPoint_mem
  have hmem : ∀ v, 0 < developedPoint B τ C q x v → v ∈ s :=
    fun v hv => by_contra fun hn => hv.ne' (hzero v hn)
  obtain ⟨g, hg⟩ := LabelChain.orbit_eq_iff.1
    (h.family.eq_of_isCuspVertex hs (hmem _ hpos) (hmem _ hd) hv hdv)
  refine ⟨g, he.trans ?_⟩
  have hgA : g • A ∈ d.1 := by
    rw [hg, mem_translateChain, inv_smul_smul, hc]
    exact Finset.mem_singleton_self A
  rw [Finset.mem_singleton.1 hgA]

omit [Fintype (ChainOrbit (labels B '' C))] in
/-- The weight of a cusp label is one at its mark, so positive somewhere in the cone. -/
theorem exists_starWeight_pos (hA : A ∈ labels B '' C) (hAi : A.Infinite) :
    ∃ y, (y ∈ C ∧ y ∈ future) ∧ 0 < starWeight B τ C q A y := by
  obtain ⟨hnC, hnf⟩ := h.mark_mem hA hAi
  set n := (τ (q A))⁻¹ • q A with hn
  have hT := h.mark_pos A hA
  have hnA : labels B n = A := by
    obtain ⟨y, hy, rfl⟩ := hA
    exact OrderDual.toDual.injective (h.labelling.mark y hy).2
  obtain ⟨o, ho⟩ : future.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty] at he
    have := h.subset_closure hnC
    simp [he] at this
  obtain ⟨b, hb⟩ := (h.labelSpace.finite_labels ho).2
  obtain ⟨a, ha⟩ := hAi.nonempty
  set o' := ρ (a * b⁻¹) o
  have ho' : o' ∈ future := h.labelSpace.map_future _ o ho
  have hao : a ∈ labels B o' := by
    rw [h.labelSpace.labels_map, mem_smul_set_iff_inv_smul_mem, smul_eq_mul]
    simpa using hb
  have han : a ∈ labels B n := hnA.symm ▸ ha
  -- the weight at the mark
  have hwn : IsLabelWeight (labels B '' C) (Finsupp.single A (1 : ℝ)) := by
    have hs : (Finsupp.single A (1 : ℝ)).support = {A} := Finsupp.support_single _ one_ne_zero
    refine ⟨fun A' => ?_, ?_, ?_, ?_⟩
    · rw [Finsupp.single_apply]
      split_ifs <;> norm_num
    · simpa [hs] using hA
    · simp
    · simp
  have hsum : markSum q (Finsupp.single A (1 : ℝ)) = q A := by simp [markSum]
  have hwA : markWeight B τ C q n = Finsupp.single A (1 : ℝ) := by
    have := h.markWeight_eq hwn
    rwa [hsum, ← hn] at this
  have hone : starWeight B τ C q A n = 1 := by
    rw [starWeight_eq, hwA, Finsupp.support_single _ one_ne_zero, outerBound,
      Finset.sdiff_self, Finset.fold_empty, Finsupp.single_eq_same]
    norm_num
  -- the points between the mark and an orbit point
  let f : ℝ → V := fun c => (τ (c • o' + n))⁻¹ • (c • o' + n)
  have hτn : τ n = 1 := h.time_eq n hnC
  have hf0 : f 0 = n := by simp [f, hτn]
  have hfc : ∀ c : ℝ, 0 < c →
      (f c ∈ C ∧ f c ∈ future) ∧ a ∈ labels B (f c) := by
    intro c hc
    have hmem : c • o' + n ∈ future :=
      h.labelSpace.add_mem _ (h.labelSpace.smul_mem o' ho' c hc) n (h.subset_closure hnC)
    have hne : c • o' + n ≠ 0 := by
      intro h0
      have hzero : (0 : V) ∈ future := h0 ▸ hmem
      exact hnf (by simpa using h.labelSpace.add_mem _ hzero n (h.subset_closure hnC))
    have hpos := h.labelSpace.time_pos _ (_root_.subset_closure hmem) hne
    have hf : f c ∈ future := h.labelSpace.smul_mem _ hmem _ (inv_pos.2 hpos)
    refine ⟨⟨h.mem_of_future _ hf (by
      show τ ((τ (c • o' + n))⁻¹ • (c • o' + n)) = 1
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hpos.ne']), hf⟩, ?_⟩
    rw [labels_smul (inv_pos.2 hpos), mem_labels]
    intro d
    simp only [map_add, map_smul, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (mem_labels.1 hao d) hc.le) (mem_labels.1 han d)
  have hfcont : ContinuousAt f 0 := by
    have hl : Continuous fun c : ℝ => c • o' + n :=
      (continuous_id.smul continuous_const).add continuous_const
    exact ((τ.continuous.comp hl).continuousAt.inv₀ (by simp [hτn])).smul hl.continuousAt
  have hlim : Tendsto f (𝓝[>] 0) (𝓝[{y ∈ C | a ∈ labels B y}] n) :=
    tendsto_nhdsWithin_iff.2 ⟨hf0 ▸ hfcont.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun c hc => ⟨(hfc c hc).1.1, (hfc c hc).2⟩⟩
  have hev := hlim.eventually (((h.continuousOn_starWeight_cell (A := A) a) n ⟨hnC, han⟩).eventually
    (lt_mem_nhds (by rw [hone]; exact one_pos)))
  obtain ⟨c, hcpos, hc⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨f c, (hfc c hc).1, hcpos⟩

/-- The points where a cusp label weighs one half are the translates of a compact set of them
under its stabiliser. -/
theorem exists_isCompact_level (hAi : A.Infinite) (hA : A ∈ labels B '' C) :
    ∃ K : Set V, IsCompact K ∧
      K ⊆ {y | (y ∈ C ∧ y ∈ future) ∧ starWeight B τ C q A y = 1 / 2} ∧
      ∀ y, (y ∈ C ∧ y ∈ future) → starWeight B τ C q A y = 1 / 2 →
        ∃ k ∈ K, ∃ g : G, g • A = A ∧ actOnSlice ρ τ g k = y := by
  set F : Set (Set G) := {A' | (A' ∈ labels B '' C ∧ (1 : G) ∈ A') ∧ ∃ g : G, g • A = A'}
  have hF : F.Finite := (h.finite_labels_mem 1).subset fun _ hA' => hA'.1
  have : Finite F := hF.to_subtype
  choose γ hγ using fun A' : F => A'.2.2
  have hcell := h.isCompact_cell_inter.1
  let piece : F → Set V := fun A' =>
    ({y ∈ C | (1 : G) ∈ labels B y} ∩ truncatedRegion B τ C q) ∩
      starWeight B τ C q A'.1 ⁻¹' {1 / 2}
  have hpiece : ∀ A', IsCompact (piece A') := fun A' =>
    hcell.of_isClosed_subset
      (((h.continuousOn_starWeight_cell 1).mono inter_subset_left).preimage_isClosed_of_isClosed
        hcell.isClosed isClosed_singleton) inter_subset_left
  have hact : ∀ g, ContinuousOn (actOnSlice ρ τ g) C := fun g => by
    refine ((τ.continuous.comp (ρ g).continuous).continuousOn.inv₀ fun y hy h0 => ?_).smul
      (ρ g).continuous.continuousOn
    have := h.time_eq _ (h.act_mem g y hy)
    simp only [Function.comp_apply] at h0
    simp [h0] at this
  refine ⟨⋃ A' : F, actOnSlice ρ τ (γ A')⁻¹ '' piece A', isCompact_iUnion fun A' =>
    (hpiece A').image_of_continuousOn ((hact _).mono fun y hy => hy.1.1.1), ?_, ?_⟩
  · simp only [iUnion_subset_iff, image_subset_iff]
    rintro A' y ⟨⟨⟨hyC, -⟩, hyR⟩, hy⟩
    have hR := h.act_mem_truncatedRegion (γ A')⁻¹ hyR
    refine ⟨⟨hR.1, h.mem_future_of_mem_truncatedRegion hR⟩, ?_⟩
    have := h.starWeight_act (A := A'.1) (γ A')⁻¹ hyC
    rw [inv_smul_eq_iff.2 (hγ A').symm] at this
    exact this.trans hy
  · rintro y ⟨hyC, hyf⟩ hy
    have hpos : 0 < starWeight B τ C q A y := by rw [hy]; norm_num
    have hyR : y ∈ truncatedRegion B τ C q :=
      (h.mem_truncatedRegion_iff hyC).2 fun A' hA' hAi' => by
        rcases (starWeight_nonneg A' y).eq_or_lt with h0 | h0
        · rw [← h0]; norm_num
        · rw [← h.eq_of_starWeight_pos hyC hA hAi hAi' hpos h0, hy]
    obtain ⟨k, hk, hky⟩ := h.isCompact_cell_inter.2.symm.subset (h.mapsTo_developedPoint hyR)
    obtain ⟨g, hg⟩ := (h.developedPoint_eq_iff hyC hk.1.1).1 hky.symm
    have hkw : starWeight B τ C q (g • A) k = 1 / 2 := by
      rw [← hg, h.starWeight_act g hyC, hy]
    have hmem : g • A ∈ (markWeight B τ C q k).support :=
      mem_support_of_starWeight_pos (by rw [hkw]; norm_num)
    let A' : F := ⟨g • A, (h.finite_labels_mem 1).mem_toFinset.1
      (h.support_subset_of_mem_labels hk.1.1 hk.1.2 hmem), g, rfl⟩
    refine ⟨_, mem_iUnion.2 ⟨A', mem_image_of_mem _ ⟨hk, hkw⟩⟩, g⁻¹ * γ A', ?_, ?_⟩
    · rw [mul_smul, hγ A', inv_smul_smul]
    · rw [← h.act_mul hk.1.1, mul_inv_cancel_right, ← hg, ← h.act_mul hyC,
        inv_mul_cancel, h.act_one hyC]

/-- A point of the link of a cusp vertex is developed from a point where its label weighs one
half. -/
theorem exists_mem_level (hAi : A.Infinite) {c : LabelChain (labels B '' C)} (hc : c.1 = {A})
    {y : ChainOrbit (labels B '' C) → ℝ}
    (hy : y ∈ cuspLink (chainComplex (labels B '' C)) c.orbit (1 / 2)) :
    ∃ x, (x ∈ C ∧ x ∈ future) ∧ starWeight B τ C q A x = 1 / 2 ∧
      developedPoint B τ C q x = y := by
  obtain ⟨hyK, hy⟩ := hy
  obtain ⟨x, hx, hxy⟩ := h.exists_developedPoint_eq hyK
  have hxv : developedPoint B τ C q x c.orbit = 1 / 2 := hxy ▸ hy
  obtain ⟨γ, hγ⟩ := h.exists_smul_starWeight hAi hx hc (by rw [hxv]; norm_num)
  have hxR : x ∈ truncatedRegion B τ C q := by
    refine ⟨hx, fun v hv => ?_⟩
    rcases eq_or_ne (developedPoint B τ C q x v) 0 with h0 | h0
    · rw [h0]; norm_num
    · obtain ⟨s, hs, ⟨-, -⟩, hzero⟩ := mem_iUnion₂.1 (h.markWeight_spec hx).1.modelPoint_mem
      have hmem : ∀ u, developedPoint B τ C q x u ≠ 0 → u ∈ s :=
        fun u hu => by_contra fun hn => hu (hzero u hn)
      rw [h.family.eq_of_isCuspVertex hs (hmem v h0) (hmem c.orbit (by rw [hxv]; norm_num)) hv
        ⟨c, rfl, fun D hD => by rw [hc, Finset.mem_singleton] at hD; exact hD ▸ hAi⟩, hxv]
  have hR := h.act_mem_truncatedRegion γ⁻¹ hxR
  refine ⟨actOnSlice ρ τ γ⁻¹ x, ⟨hR.1, h.mem_future_of_mem_truncatedRegion hR⟩, ?_,
    (h.developedPoint_act hx _).trans hxy⟩
  have := h.starWeight_act (A := γ • A) γ⁻¹ hx
  rwa [inv_smul_smul, ← hγ, hxv] at this

end IsDeveloped

end Label

end LowDimensionalTopology.Tower
