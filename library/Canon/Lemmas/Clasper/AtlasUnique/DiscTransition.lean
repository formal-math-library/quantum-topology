/-
The transition between two atlases on the piece of a constituent.
-/
import Canon.Lemmas.Clasper.AtlasUnique.Coords
import Canon.Lemmas.Clasper.AtlasUnique.Transition
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The transition on the piece of a constituent

Two atlases of the same decomposed surface differ on each piece by a diffeomorphism of its
standard model, which carries the chords onto the chords and the outer rim onto the outer rim.
Its Jacobian has a constant sign; if this sign is positive and one chord goes to itself, all six
corners are fixed.

## Main results

* `Clasper.IsAtlas.exists_discTransition`, `Clasper.exists_slot_map_chord`,
  `Clasper.exists_fixed_caps`.
-/

open Set Function Filter Metric Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

variable {nl nd nn : ℕ}

/-- The interior of a piece of the plane is dense in it. -/
theorem piecePlane_subset_closure_interior (c : Fin nl ⊕ Fin nd ⊕ Fin nn) :
    piecePlane c ⊆ closure (interior (piecePlane c)) := by
  have hne : (interior discPlane).Nonempty := ⟨0, discShape.zero_mem⟩
  have hcl : closure (interior discPlane) = discPlane := by
    rw [convex_discPlane.closure_interior_eq_closure_of_nonempty_interior hne,
      isCompact_discPlane.isClosed.closure_eq]
  rcases c with l | d | v
  · intro z hz
    rw [interior_piecePlane]
    obtain ⟨hzd, hzb⟩ := hz
    rw [mem_ball_zero_iff, not_lt] at hzb
    rcases eq_or_lt_of_le hzb with he | hlt
    · have hc : Continuous fun s : ℝ => s • z := by fun_prop
      have ht : Tendsto (fun s : ℝ => s • z) (𝓝[>] 1) (𝓝 z) := by
        have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
        rwa [one_smul] at this
      refine mem_closure_of_tendsto ht ?_
      filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with s hs
      have hn : ‖s • z‖ = s * (1 / 2) := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [hs.1]), he]
      refine ⟨interior_maximal (ball_subset_closedBall.trans closedBall_two_subset_discPlane)
        isOpen_ball (mem_ball_zero_iff.2 (by rw [hn]; linarith [hs.2])), ?_⟩
      simp only [holePlane, Sum.elim_inl, mem_closedBall_zero_iff, hn, not_le]
      linarith [hs.1]
    · rw [← hcl] at hzd
      have := (isClosed_closedBall.isOpen_compl (s := closedBall (0 : ℂ) (1 / 2))).inter_closure
        (t := interior discPlane) ⟨by simpa using hlt, hzd⟩
      rwa [inter_comm, ← Set.sdiff_eq] at this
  all_goals exact hcl.ge

/-- A piece of the plane is connected. -/
theorem isPreconnected_piecePlane (c : Fin nl ⊕ Fin nd ⊕ Fin nn) :
    IsPreconnected (piecePlane c) := by
  rcases c with l | d | v
  · have hcirc : sphere (0 : ℂ) 1 ⊆ piecePlane (Sum.inl l : Fin nl ⊕ Fin nd ⊕ Fin nn) := by
      intro z hz
      rw [mem_sphere_zero_iff_norm] at hz
      exact ⟨closedBall_two_subset_discPlane (by simp [hz]), by simp [hz]; norm_num⟩
    have hrank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
    have hpc : IsPreconnected (sphere (0 : ℂ) 1) :=
      (isConnected_sphere hrank 0 zero_le_one).isPreconnected
    refine isPreconnected_of_forall (1 : ℂ) fun z hz => ?_
    obtain ⟨hzd, hzb⟩ := id hz
    rw [mem_ball_zero_iff, not_lt] at hzb
    have hn : 0 < ‖z‖ := by linarith
    refine ⟨sphere 0 1 ∪ segment ℝ (‖z‖⁻¹ • z) z, union_subset hcirc ?_, Or.inl (by simp),
      Or.inr (right_mem_segment ℝ _ _), ?_⟩
    · intro y hy
      have hmem : ‖z‖⁻¹ • z ∈ piecePlane (Sum.inl l : Fin nl ⊕ Fin nd ⊕ Fin nn) :=
        hcirc (by simp [inv_mul_cancel₀ hn.ne'])
      refine ⟨convex_discPlane.segment_subset hmem.1 hzd hy, ?_⟩
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
      rw [mem_ball_zero_iff, not_lt, smul_smul, ← add_smul, norm_smul,
        Real.norm_of_nonneg (by positivity), add_mul, mul_assoc, inv_mul_cancel₀ hn.ne', mul_one]
      nlinarith [mul_le_mul_of_nonneg_left hzb hb]
    · exact IsPreconnected.union (‖z‖⁻¹ • z)
        (by simp [inv_mul_cancel₀ hn.ne']) (left_mem_segment ℝ _ _) hpc
        (convex_segment _ _).isPreconnected
  all_goals exact convex_discPlane.isPreconnected

/-- The rim of the disc lies in every piece. -/
theorem frontier_discPlane_subset_piecePlane (c : Fin nl ⊕ Fin nd ⊕ Fin nn) :
    frontier discPlane ⊆ piecePlane c := by
  intro z hz
  have hzd := isCompact_discPlane.isClosed.frontier_subset hz
  rcases c with l | d | v
  · refine ⟨hzd, fun hb => hz.2 ?_⟩
    exact interior_maximal (((ball_subset_ball (by norm_num)).trans ball_subset_closedBall).trans
      closedBall_two_subset_discPlane) isOpen_ball hb
  all_goals exact hzd

/-- The chord at a slot is a cap of the disc. -/
theorem discShape_mem_cap_iff {i : Fin 6} (hi : discIsArc i = false) (z : ℂ) :
    z ∈ discShape.cap i ↔ z ∈ discPlane ∧ slotCoord (discSlot i) z = 2 := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    change discPoint i t ∈ discPlane ∧ slotCoord (discSlot i) (discPoint i t) = 2
    refine ⟨isCompact_discPlane.isClosed.frontier_subset ?_, ?_⟩
    · rw [frontier_discPlane]
      exact mem_iUnion.2 ⟨i, t, ht, rfl⟩
    · rw [discPoint_chord hi]
      simp [slotCoord_mul_self]
  · rintro ⟨hz, hk⟩
    exact mem_discCap_chord hi hz hk

/-- Different chords of the disc are disjoint. -/
theorem eq_of_slotCoord_eq_two {z : ℂ} (hz : z ∈ discPlane) {k k' : Fin 3}
    (hk : slotCoord k z = 2) (hk' : slotCoord k' z = 2) : k = k' := by
  obtain ⟨i, rfl, hi⟩ := exists_discCap k false
  obtain ⟨t, ht, rfl⟩ := mem_discCap_chord hi hz hk
  by_contra hne
  simp only [discEnd, hi, Bool.false_eq_true, if_false] at ht
  have h := ((chordPoint_coords (k := discSlot i) (abs_le.2 ht)).2.2.2 k' (Ne.symm hne)).2
  rw [← discPoint_chord hi] at h
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {γ γ' : Set M}
  {ne : ℕ} {leaf : Fin nl → Set M}
  {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends ends' : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist twist' : Fin ne → Bool}
  {χ χ' : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

omit [FiniteDimensional ℝ E] in
/-- The points of a piece on edges are the points of the chords at its places. -/
theorem IsAtlas.chart_mem_iUnion_edge_iff
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {z : ℂ}
    (hz : z ∈ piecePlane c) :
    (χ c (0, z) ∈ ⋃ e, edge e) ↔ ∃ x, endConstituent x = c ∧ slotCoord (endSlot x) z = 2 := by
  rw [mem_iUnion]
  simp only [h.chart_mem_edge_iff (coreDomain_subset c (mk_zero_mem_coreDomain hz))]
  constructor
  · rintro ⟨e, x, hx, -, w, hw, hp⟩
    refine ⟨x, hx, le_antisymm ((piecePlane_subset c hz).2 _) ?_⟩
    have h1 : slotCoord (endSlot x) z = w.re + 13 / 5 := by
      rw [show z = (slotRot (endSlot x) (bandShift (0, w))).2 from congrArg Prod.snd hp,
        slotCoord_slotRot_bandShift]
    linarith [(abs_le.1 hw.1).1]
  · rintro ⟨x, hx, hk⟩
    obtain ⟨i, hik, hi⟩ := exists_discCap (endSlot x) false
    obtain ⟨t, ht, hte⟩ := mem_discCap_chord hi (piecePlane_subset c hz) (hik ▸ hk)
    simp only [discEnd, hi, Bool.false_eq_true, if_false] at ht
    rw [discPoint_chord hi, hik] at hte
    refine ⟨(ends x).1, x, hx, rfl, ⟨-(3 / 5), t⟩, ⟨by norm_num, abs_le.2 ht⟩, ?_⟩
    refine Prod.ext rfl ?_
    rw [← hte]
    show slotDir (endSlot x) * _ = slotDir (endSlot x) * _
    congr 1
    apply Complex.ext <;> simp [bandShift]
    norm_num

/-- **The transition on a piece.** -/
theorem IsAtlas.exists_discTransition (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (h' : IsAtlas o γ' leaf diskLeaf node edge ends' twist' χ')
    (c : Fin nl ⊕ Fin nd ⊕ Fin nn) :
    ∃ (U : Set ℂ) (φ : ℂ → ℂ), IsOpen U ∧ piecePlane c ⊆ U ∧ ContDiffOn ℝ ∞ φ U ∧ InjOn φ U ∧
      (∀ z ∈ U, (fderiv ℝ φ z).det ≠ 0) ∧ φ '' piecePlane c = piecePlane c ∧
      φ '' (interior discPlane \ holePlane c) = interior discPlane \ holePlane c ∧
      MapsTo φ (frontier discPlane) (frontier discPlane) ∧
      (∀ z ∈ piecePlane c, χ c (0, φ z) = χ' c (0, z)) ∧
      (∀ z ∈ U, ∀ p ∈ coreDomain c, χ c p = χ' c (0, z) → φ z = p.2) ∧
      ∀ z ∈ piecePlane c, (∃ x, endConstituent x = c ∧ slotCoord (endSlot x) (φ z) = 2) ↔
        ∃ x, endConstituent x = c ∧ slotCoord (endSlot x) z = 2 := by
  have hstd : {p : ℝ × ℂ | p.1 = 0 ∧ p.2 ∈ piecePlane c} = stdPiece c := by
    ext p
    exact (mem_stdPiece_iff c p).symm
  obtain ⟨U, φ, hU, hAU, hφ, hinj, hdet, hA, hint, hfr, heq, huniq⟩ := exists_planeTransition
    (isOpen_coreDomain c) ((h.1 c).mono (coreDomain_subset c)) (fun p hp => (h.2.1 c p hp.1).2)
    (h.injOn_coreDomain c) (isOpen_coreDomain c) ((h'.1 c).mono (coreDomain_subset c))
    (fun p hp => (h'.2.1 c p hp.1).2) (h'.injOn_coreDomain c) (isCompact_piecePlane c)
    (piecePlane_subset_closure_interior c)
    (fun z hz => ⟨mk_zero_mem_coreDomain hz, mk_zero_mem_coreDomain hz⟩)
    (by rw [hstd, ← h.piece_eq, ← h'.piece_eq])
  have hmem : ∀ z ∈ piecePlane c, φ z ∈ piecePlane c := fun z hz =>
    hA.le (mem_image_of_mem φ hz)
  have hchord : ∀ z ∈ piecePlane c, (∃ x, endConstituent x = c ∧ slotCoord (endSlot x) (φ z) = 2) ↔
      ∃ x, endConstituent x = c ∧ slotCoord (endSlot x) z = 2 := fun z hz => by
    rw [← h.chart_mem_iUnion_edge_iff (hmem z hz), ← h'.chart_mem_iUnion_edge_iff hz, heq z hz]
  refine ⟨U, φ, hU, hAU, hφ, hinj, hdet, hA, by rwa [← interior_piecePlane], ?_, heq, huniq, hchord⟩
  -- the rim goes to the rim, one cap after the other
  have hfrA : ∀ z ∈ frontier discPlane, φ z ∈ frontier discPlane ∪ sphere 0 (1 / 2) := by
    intro z hz
    have hzA := frontier_discPlane_subset_piecePlane c hz
    have hzf : z ∈ frontier (piecePlane c) := by
      rw [(isCompact_piecePlane c).isClosed.frontier_eq, interior_piecePlane]
      exact ⟨hzA, fun hi => hz.2 hi.1⟩
    have h1 := hfr.le (mem_image_of_mem φ hzf)
    rw [(isCompact_piecePlane c).isClosed.frontier_eq, interior_piecePlane] at h1
    obtain ⟨h1, h2⟩ := h1
    by_cases hi : φ z ∈ interior discPlane
    · refine Or.inr ?_
      rcases c with l | d | v
      · have h3 : φ z ∈ closedBall (0 : ℂ) (1 / 2) := by
          by_contra h3
          exact h2 ⟨hi, h3⟩
        obtain ⟨-, h4⟩ := h1
        rw [mem_ball_zero_iff, not_lt] at h4
        exact mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 h3) h4)
      all_goals exact absurd ⟨hi, notMem_empty _⟩ h2
    · exact Or.inl ⟨subset_closure (piecePlane_subset c h1), hi⟩
  have hsep : Disjoint (frontier discPlane) (sphere (0 : ℂ) (1 / 2)) := by
    rw [Set.disjoint_left]
    intro z hz hs
    exact hz.2 (interior_maximal (ball_subset_closedBall.trans closedBall_two_subset_discPlane)
      isOpen_ball (mem_ball_zero_iff.2 (by rw [mem_sphere_zero_iff_norm.1 hs]; norm_num)))
  obtain ⟨x, hx⟩ : ∃ x, endConstituent x = c := by
    rcases c with l | d | v
    exacts [⟨Sum.inl l, rfl⟩, ⟨Sum.inr (Sum.inl d), rfl⟩, ⟨Sum.inr (Sum.inr (v, 0)), rfl⟩]
  obtain ⟨i₀, hi₀k, hi₀⟩ := exists_discCap (endSlot x) false
  have hstep : ∀ i : Fin 6, ∀ z₀ ∈ discShape.cap i, φ z₀ ∈ frontier discPlane →
      ∀ z ∈ discShape.cap i, φ z ∈ frontier discPlane := by
    intro i z₀ hz₀ hφz₀
    have hcapfr : discShape.cap i ⊆ frontier discPlane := by
      rintro _ ⟨t, ht, rfl⟩
      exact discShape.pt_mem_frontier i ht
    have hpre : IsPreconnected (φ '' discShape.cap i) :=
      (isPreconnected_Icc.image _ (discShape.continuousOn_pt i)).image _
        (hφ.continuousOn.mono (hcapfr.trans ((frontier_discPlane_subset_piecePlane c).trans hAU)))
    have hsub : φ '' discShape.cap i ⊆ frontier discPlane := by
      refine (isPreconnected_iff_subset_of_disjoint_closed.1 hpre _ (sphere (0 : ℂ) (1 / 2))
        isClosed_frontier isClosed_sphere ?_ ?_).resolve_right ?_
      · rintro _ ⟨z, hz, rfl⟩
        exact hfrA z (hcapfr hz)
      · rw [hsep.inter_eq, inter_empty]
      · exact fun hs => disjoint_left.1 hsep hφz₀ (hs (mem_image_of_mem φ hz₀))
    exact fun z hz => hsub (mem_image_of_mem φ hz)
  have hbase : ∀ z ∈ discShape.cap i₀, φ z ∈ frontier discPlane := by
    intro z hz
    obtain ⟨hzd, hk⟩ := (discShape_mem_cap_iff hi₀ z).1 hz
    have hzA : z ∈ piecePlane c := frontier_discPlane_subset_piecePlane c (by
      rcases hz with ⟨t, ht, rfl⟩
      exact discShape.pt_mem_frontier i₀ ht)
    obtain ⟨y, -, hy⟩ := (hchord z hzA).2 ⟨x, hx, hi₀k ▸ hk⟩
    refine ⟨subset_closure (piecePlane_subset c (hmem z hzA)), fun hi => ?_⟩
    rw [interior_discPlane] at hi
    exact (hi.2 (endSlot y)).ne hy
  have hall : ∀ k : ℕ, ∀ z ∈ discShape.cap (discShape.next^[k] i₀), φ z ∈ frontier discPlane := by
    intro k
    induction k with
    | zero => exact hbase
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      set i := discShape.next^[k] i₀
      refine hstep _ _ ⟨_, left_mem_Icc.2 (discShape.lo_lt_hi _).le, rfl⟩ ?_
      rw [← discShape.pt_hi]
      exact ih _ ⟨_, right_mem_Icc.2 (discShape.lo_lt_hi i).le, rfl⟩
  intro z hz
  obtain ⟨i, t, ht, rfl⟩ := discShape.mem_frontier_iff.1
    (show z ∈ frontier discShape.carrier from hz)
  obtain ⟨k, rfl⟩ := discShape.next_transitive i₀ i
  exact hall k _ ⟨t, ht, rfl⟩

/-- A chord goes into a single chord. -/
theorem exists_slot_map_chord {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {U : Set ℂ} {φ : ℂ → ℂ}
    (hAU : piecePlane c ⊆ U) (hφ : ContDiffOn ℝ ∞ φ U) (hA : φ '' piecePlane c = piecePlane c)
    (hchord : ∀ z ∈ piecePlane c, (∃ x, endConstituent x = c ∧ slotCoord (endSlot x) (φ z) = 2) ↔
        ∃ x, endConstituent x = c ∧ slotCoord (endSlot x) z = 2)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (hx : endConstituent x = c) :
    ∃ y, endConstituent y = c ∧ ∀ z ∈ discPlane, slotCoord (endSlot x) z = 2 →
      φ z ∈ discPlane ∧ slotCoord (endSlot y) (φ z) = 2 := by
  obtain ⟨i, hik, hi⟩ := exists_discCap (endSlot x) false
  have hcap : ∀ z ∈ discShape.cap i, z ∈ piecePlane c ∧
      ∃ y, endConstituent y = c ∧ slotCoord (endSlot y) (φ z) = 2 := fun z hz => by
    have hzA : z ∈ piecePlane c := frontier_discPlane_subset_piecePlane c (by
      rcases hz with ⟨t, ht, rfl⟩
      exact discShape.pt_mem_frontier i ht)
    exact ⟨hzA, (hchord z hzA).2 ⟨x, hx, hik ▸ ((discShape_mem_cap_iff hi z).1 hz).2⟩⟩
  have hdisc : ∀ z ∈ discShape.cap i, φ z ∈ discPlane := fun z hz =>
    piecePlane_subset c (hA.le (mem_image_of_mem φ (hcap z hz).1))
  have hz₀ : discShape.pt i (discShape.lo i) ∈ discShape.cap i :=
    ⟨_, left_mem_Icc.2 (discShape.lo_lt_hi i).le, rfl⟩
  obtain ⟨-, y, hy, hy2⟩ := hcap _ hz₀
  refine ⟨y, hy, fun z hz hk => ?_⟩
  have hzc : z ∈ discShape.cap i := (discShape_mem_cap_iff hi z).2 ⟨hz, hik.symm ▸ hk⟩
  refine ⟨hdisc z hzc, ?_⟩
  have hpre : IsPreconnected (φ '' discShape.cap i) :=
    (isPreconnected_Icc.image _ (discShape.continuousOn_pt i)).image _
      (hφ.continuousOn.mono fun z hz => hAU (hcap z hz).1)
  let B : Set ℂ := ⋃ k ∈ {k : Fin 3 | k ≠ endSlot y}, {w | slotCoord k w = 2} ∩ discPlane
  have hB : IsClosed B := (Set.toFinite _).isClosed_biUnion fun k _ =>
    (isClosed_eq (slotCoord k).continuous continuous_const).inter isCompact_discPlane.isClosed
  have hsub : φ '' discShape.cap i ⊆ {w | slotCoord (endSlot y) w = 2} := by
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 hpre _ _
      (isClosed_eq (slotCoord _).continuous continuous_const) hB ?_ ?_).resolve_right ?_
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨-, y', -, hy'⟩ := hcap w hw
      by_cases hk' : endSlot y' = endSlot y
      · exact Or.inl (hk' ▸ hy')
      · exact Or.inr (mem_biUnion hk' ⟨hy', hdisc w hw⟩)
    · refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨-, hw2, hwB⟩
      obtain ⟨k, hk', hwk, hwd⟩ := mem_iUnion₂.1 hwB
      exact hk' (eq_of_slotCoord_eq_two hwd hwk hw2)
    · intro hs
      obtain ⟨k, hk', hwk, hwd⟩ := mem_iUnion₂.1 (hs (mem_image_of_mem φ hz₀))
      exact hk' (eq_of_slotCoord_eq_two hwd hwk hy2)
  exact hsub (mem_image_of_mem φ hzc)

/-- **All caps are fixed** if the Jacobian is positive somewhere and one chord goes to itself. -/
theorem exists_fixed_caps {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {U : Set ℂ} {φ : ℂ → ℂ} (hU : IsOpen U)
    (hAU : piecePlane c ⊆ U) (hφ : ContDiffOn ℝ ∞ φ U) (hinj : InjOn φ U)
    (hdet : ∀ z ∈ U, (fderiv ℝ φ z).det ≠ 0) (hA : φ '' piecePlane c = piecePlane c)
    (hfr : MapsTo φ (frontier discPlane) (frontier discPlane)) {z₁ : ℂ}
    (hz₁ : z₁ ∈ piecePlane c) (hpos : 0 < (fderiv ℝ φ z₁).det) {k : Fin 3}
    (hk : ∀ z ∈ discPlane, slotCoord k z = 2 → φ z ∈ discPlane ∧ slotCoord k (φ z) = 2) :
    ∃ U' ⊆ U, IsOpen U' ∧ piecePlane c ⊆ U' ∧ (∀ z ∈ U', 0 < (fderiv ℝ φ z).det) ∧
      ∀ i, φ (discShape.pt i (discShape.lo i)) = discShape.pt i (discShape.lo i) ∧
        φ (discShape.pt i (discShape.hi i)) = discShape.pt i (discShape.hi i) := by
  have hc : ContinuousOn (fun z => (fderiv ℝ φ z).det) U :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hφ.continuousOn_fderiv_of_isOpen hU (by simp))
  have hAp : ∀ z ∈ piecePlane c, 0 < (fderiv ℝ φ z).det := fun z hz => by
    by_contra hle
    obtain ⟨w, hw, hw0⟩ := (isPreconnected_piecePlane c).intermediate_value hz hz₁
      (hc.mono hAU) ⟨not_lt.1 hle, hpos.le⟩
    exact hdet w (hAU hw) hw0
  let U' : Set ℂ := U ∩ (fun z => (fderiv ℝ φ z).det) ⁻¹' Ioi 0
  have hU' : IsOpen U' := hc.isOpen_inter_preimage hU isOpen_Ioi
  have hAU' : piecePlane c ⊆ U' := fun z hz => ⟨hAU hz, hAp z hz⟩
  have hQU : frontier discShape.carrier ⊆ U' :=
    (frontier_discPlane_subset_piecePlane c).trans hAU'
  obtain ⟨i₀, hi₀k, hi₀⟩ := exists_discCap k false
  have hfix := discShape.fix_flat hU' hQU (hφ.mono inter_subset_left) (fun z hz => hz.2) hfr
    (i := i₀) (g := 2) two_pos (fun t _ => by simp [discShape, discHeight, hi₀])
    (fun t ht => by
      obtain ⟨hd, h2⟩ := (discShape_mem_cap_iff hi₀ _).1 (mem_image_of_mem _ ht)
      obtain ⟨hd', h2'⟩ := hk _ hd (hi₀k ▸ h2)
      exact (discShape_mem_cap_iff hi₀ _).2 ⟨hd', hi₀k.symm ▸ h2'⟩)
    (fun t ht => by
      have hpt := isCompact_discPlane.isClosed.frontier_subset
        (discShape.pt_mem_frontier i₀ (Ioo_subset_Icc_self ht))
      have hn : 1 / 2 < ‖discShape.pt i₀ t‖ := by
        by_contra hle
        exact (discShape.pt_mem_frontier i₀ (Ioo_subset_Icc_self ht)).2 (interior_maximal
          (ball_subset_closedBall.trans closedBall_two_subset_discPlane) isOpen_ball
          (mem_ball_zero_iff.2 (by linarith)))
      have hev : ∀ᶠ s in 𝓝 (1 : ℝ), 1 / 2 < ‖s • discShape.pt i₀ t‖ :=
        (isOpen_lt continuous_const (continuous_id.smul continuous_const).norm).mem_nhds
          (by simpa using hn)
      filter_upwards [nhdsWithin_le_nhds hev, Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)]
        with s hs hs'
      have hmem : s • discShape.pt i₀ t ∈ piecePlane c := by
        have h1 : s • discShape.pt i₀ t ∈ discPlane :=
          convex_discPlane.smul_mem_of_zero_mem (interior_subset discShape.zero_mem) hpt
            ⟨hs'.1.le, hs'.2.le⟩
        rcases c with l | d | v
        · exact ⟨h1, fun hb => (mem_ball_zero_iff.1 hb).not_gt hs⟩
        all_goals exact h1
      have h3 := (piecePlane_subset c (hA.le (mem_image_of_mem φ hmem))).2 (discSlot i₀)
      have e : ∀ y : ℂ, discShape.across i₀ y = slotCoord (discSlot i₀) y := fun y => by
        simp [CapDomain.across, slotCoord, discShape, discDir, hi₀]
      rw [e]
      exact h3)
  refine ⟨U', inter_subset_left, hU', hAU', fun z hz => hz.2, fun i => ?_⟩
  obtain ⟨u, u', -, hlo, hhi, hu⟩ := discShape.exists_param hU' hQU (hφ.mono inter_subset_left)
    (hinj.mono inter_subset_left) (fun z hz => hz.2) hfr hfix.1 hfix.2 i
  refine ⟨?_, ?_⟩
  · rw [(hu _ (left_mem_Icc.2 (discShape.lo_lt_hi i).le)).2.1, hlo]
  · rw [(hu _ (right_mem_Icc.2 (discShape.lo_lt_hi i).le)).2.1, hhi]

end Clasper
