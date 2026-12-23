/-
The points of a level on the line straightened to a row of vertical strands.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Twist.LevelMove
import Canon.Lemmas.Tangle.Ribbon.SpunCable

/-!
# Rows of vertical strands

A tangle whose points at a regular level lie on the line of the diagram is straightened near the
level to vertical lines, staying off a circle that misses these points, and its framing is turned
to the blackboard framing there.

## Main results

* `FiniteTypeFoundations.RelativeKirby.exists_row_family`
* `FiniteTypeFoundations.RelativeKirby.exists_reframe_family`
-/

open Set Filter Topology Function Real
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

open StatementNotions.BlowDown

open TangleB (Curve.graphRays Curve.graphFrames)

/-- The coordinate space of three real numbers. -/
private abbrev P3 : Type := ℝ × ℝ × ℝ

variable {a k : ℕ} {x₀ r z₁ d : ℝ}

/-- Between two points on one side of the circle, the segment stays off it. -/
theorem segment_off_ring {x : ℝ} {p : ℝ × ℝ} (hr : 0 < r) (hx : |x - x₀| < r ∨ x₀ + r < x)
    (hin : |x - x₀| < r → (p.1 - x₀) ^ 2 + p.2 ^ 2 < r ^ 2) (hout : x₀ + r < x → x₀ + r < p.1)
    {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    ((1 - u) * p.1 + u * x - x₀) ^ 2 + ((1 - u) * p.2) ^ 2 ≠ r ^ 2 := by
  rcases hx with hx | hx
  · refine ne_of_lt ?_
    have h2 := hin hx
    have h3 : (x - x₀) ^ 2 < r ^ 2 := sq_lt_sq' (abs_lt.1 hx).1 (abs_lt.1 hx).2
    rcases h0.eq_or_lt with rfl | h0'
    · simpa using h2
    nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (p.1 - x)),
      mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg p.2)]
  · refine ne_of_gt ?_
    have h2 : x₀ + r < (1 - u) * p.1 + u * x := by
      rcases h0.eq_or_lt with rfl | h0'
      · simpa using hout hx
      · nlinarith [hout hx]
    nlinarith [sq_nonneg ((1 - u) * p.2)]

/-- The oriented points of a tangle are its jets up to a positive factor. -/
theorem mem_orientedCarrier_iff_jets (R : TangleB a k) {q : P3 × P3} :
    q ∈ R.orientedCarrier ↔ ∃ j ∈ R.jets, ∃ c : ℝ, 0 < c ∧ q = (j.1, c • j.2) := by
  constructor
  · rintro (⟨i, t, ht, c, hc, rfl⟩ | ⟨j, t, c, hc, rfl⟩)
    · exact ⟨_, Or.inl ⟨i, t, ht, rfl⟩, c, hc, rfl⟩
    · exact ⟨_, Or.inr ⟨j, t, rfl⟩, c, hc, rfl⟩
  · rintro ⟨_, ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩, c, hc, rfl⟩
    · exact Or.inl ⟨i, t, ht, c, hc, rfl⟩
    · exact Or.inr ⟨j, t, c, hc, rfl⟩

/-- A point of a tangle carries a jet. -/
theorem exists_mem_jets_fst (R : TangleB a k) {p : P3} (hp : p ∈ R.carrier) :
    ∃ j ∈ R.jets, j.1 = p := by
  rw [R.carrier_eq_image_jets] at hp
  exact hp

/-- **Straightening to a row.**  A tangle off the circle near a level, whose points at the level
are regular and lie on the line to the right of the left end of the disc, moves off the circle to
one that near the level consists of vertical lines over increasing abscissas. -/
theorem exists_row_family (R : FramedTangleB a k) (hr : 0 < r) (hd : 0 < d) (hdz : d < z₁)
    (hzH : z₁ + d < R.height) (hoff : OffRing R.toTangleB x₀ r z₁ d)
    (hrow : ∀ j ∈ R.jets, j.1.2.2 = z₁ → j.2.2.2 ≠ 0 ∧ j.1.2.1 = 0 ∧ x₀ - r < j.1.1) :
    ∃ (F : ℝ → FramedTangleB a k) (η : ℝ) (full : List (ℝ × Bool)),
      FramedTangleB.IsSmoothFamily F ∧ TangleB.HasFixedEnds (fun s => (F s).toTangleB) ∧
      IsImageUnder id R (F 0) ∧ (∀ u, OffRing (F u).toTangleB x₀ r z₁ d) ∧
      (0 < η ∧ η ≤ d) ∧ full.Pairwise (fun q q' => q.1 < q'.1) ∧
      (∀ b ∈ full, |b.1 - x₀| < r ∨ x₀ + r < b.1 ∧ b.1 < R.width) ∧
      ∀ q : P3 × P3, |q.1.2.2 - z₁| ≤ η → (q ∈ (F 1).toTangleB.orientedCarrier ↔
        q ∈ ⋃ b ∈ full, Curve.graphRays R.height (fun _ => (b.1, 0)) b.2) := by
  classical
  have hmemc : ∀ j ∈ R.jets, j.1 ∈ R.carrier := fun j hj => by
    rw [R.toTangleB.carrier_eq_image_jets]
    exact ⟨j, hj, rfl⟩
  have hfin : (R.toTangleB.levelJets 0 R.width z₁).Finite :=
    TangleB.finite_levelJets_of_snd_ne_zero (R.toTangleB.isClearLevel_zero_width z₁)
      fun j hj => (hrow j hj.1 hj.2.1).1
  obtain ⟨l, hl⟩ := R.toTangleB.exists_isStrandWord (z := z₁) hfin
    (fun j hj => (hrow j hj.1 hj.2.1).1) fun j hj j' hj' e => R.toTangleB.jets_ext hj.1 hj'.1
      (Prod.ext e (Prod.ext ((hrow j hj.1 hj.2.1).2.1.trans (hrow j' hj'.1 hj'.2.1).2.1.symm)
        (hj.2.1.trans hj'.2.1.symm)))
  obtain ⟨js, hmem, hpw, -, hsign⟩ := hl
  have hlw : R.toTangleB.IsLevelWord 0 R.width z₁ l :=
    ⟨R.toTangleB.isClearLevel_zero_width z₁, js, hmem, hpw,
      fun j hj => (hrow j ((hmem j).1 hj).1 ((hmem j).1 hj).2.1).1, hsign⟩
  have hz01 : 0 < z₁ ∧ z₁ < R.height := ⟨by linarith, by linarith⟩
  obtain ⟨δ₀, ξ₀, hB₀, hword⟩ := hlw.exists_isLevelBand hz01
  -- the sides of the circle
  have hside : ∀ j ∈ js, |j.1.1 - x₀| < r ∨ x₀ + r < j.1.1 ∧ j.1.1 < R.width := fun j hj => by
    obtain ⟨hjj, hjz, -, hjw⟩ := (hmem j).1 hj
    obtain ⟨-, hy, hx⟩ := hrow j hjj hjz
    have hne := hoff j.1 (hmemc j hjj) (by rw [hjz, sub_self, abs_zero]; exact hd.le)
    rw [hy] at hne
    rcases lt_trichotomy j.1.1 (x₀ + r) with h | h | h
    · exact Or.inl (abs_lt.2 ⟨by linarith, by linarith⟩)
    · exact absurd (by rw [h]; ring) hne
    · exact Or.inr ⟨h, hjw⟩
  obtain ⟨r', hr', hsep⟩ := TangleB.exists_pos_forall_three_mul_le (js.map fun j => j.1.1)
  have hinjx : ∀ j ∈ js, ∀ j' ∈ js, j.1.1 = j'.1.1 → j = j' := fun j hj j' hj' e =>
    List.inj_on_of_nodup_map ((List.pairwise_map.2 hpw).imp fun h => h.ne) hj hj' e
  obtain ⟨ξ, hξ, hξeq⟩ := TangleB.exists_contDiff_eq_near _ hr' hsep id
  -- neighbourhoods of the points of the level
  have hU : ∀ j ∈ js, ∃ U : Set P3, IsOpen U ∧ j.1 ∈ U ∧ (∀ p ∈ U, |p.1 - j.1.1| < r' ∧
      (|j.1.1 - x₀| < r → (p.1 - x₀) ^ 2 + p.2.1 ^ 2 < r ^ 2) ∧
      (x₀ + r < j.1.1 → x₀ + r < p.1)) ∧
      ∀ p ∈ R.carrier, ∀ q ∈ R.carrier, p ∈ U → q ∈ U → p.2.2 = q.2.2 → p = q := by
    intro j hj
    obtain ⟨hjj, hjz, -⟩ := (hmem j).1 hj
    obtain ⟨V, hV, hVinj⟩ := R.toTangleB.exists_nhds_forall_height_eq hjj (hrow j hjj hjz).1
    obtain ⟨V', hV'V, hV'o, hjV'⟩ := mem_nhds_iff.1 hV
    have ho : IsOpen {p : P3 | |p.1 - j.1.1| < r'} :=
      isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const
    have hcr : Continuous fun p : P3 => (p.1 - x₀) ^ 2 + p.2.1 ^ 2 := by fun_prop
    rcases hside j hj with hin | ⟨hout, -⟩
    · refine ⟨V' ∩ ({p | |p.1 - j.1.1| < r'} ∩ {p | (p.1 - x₀) ^ 2 + p.2.1 ^ 2 < r ^ 2}),
        hV'o.inter (ho.inter (isOpen_lt hcr continuous_const)), ⟨hjV', by simpa using hr', ?_⟩,
        fun p hp => ⟨hp.2.1, fun _ => hp.2.2, fun h => ?_⟩,
        fun p hp q hq hpU hqU => hVinj p hp q hq (hV'V hpU.1) (hV'V hqU.1)⟩
      · show (j.1.1 - x₀) ^ 2 + j.1.2.1 ^ 2 < r ^ 2
        rw [(hrow j hjj hjz).2.1]
        simpa using sq_lt_sq' (abs_lt.1 hin).1 (abs_lt.1 hin).2
      · exact absurd h (by linarith [(abs_lt.1 hin).2])
    · refine ⟨V' ∩ ({p | |p.1 - j.1.1| < r'} ∩ {p | x₀ + r < p.1}),
        hV'o.inter (ho.inter (isOpen_lt continuous_const continuous_fst)),
        ⟨hjV', by simpa using hr', hout⟩, fun p hp => ⟨hp.2.1, fun h => ?_, fun _ => hp.2.2⟩,
        fun p hp q hq hpU hqU => hVinj p hp q hq (hV'V hpU.1) (hV'V hqU.1)⟩
      exact absurd hout (by linarith [(abs_lt.1 h).2])
  choose! U hUo hUmem hUp hUinj using hU
  have hK : IsCompact (R.carrier \ ⋃ j ∈ js, U j) :=
    R.toTangleB.isCompact_carrier.diff (isOpen_biUnion fun j hj => hUo j hj)
  obtain ⟨δ₁, hδ₁, hfar⟩ := TangleB.exists_pos_forall_le_abs_sub hK
    (f := fun q : P3 => q.2.2) continuous_snd.snd.continuousOn (ζ := z₁) (by
      rintro q ⟨hq, hnot⟩ hz
      obtain ⟨j, hj, rfl⟩ := exists_mem_jets_fst _ hq
      have hjs : j ∈ js := (hmem j).2 ⟨hj, hz, R.toTangleB.fst_mem_Ioo_of_mem_jets hj⟩
      exact hnot (mem_biUnion hjs (hUmem j hjs)))
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min hB₀.pos (lt_min hδ₁ hd))
  rw [lt_min_iff, lt_min_iff] at hδ'
  obtain ⟨hδ0, hδ1, hδd⟩ := hδ'
  have hnear : ∀ p ∈ R.carrier, |p.2.2 - z₁| < δ → ∃ j ∈ js, p ∈ U j := by
    intro p hp hz
    by_contra hcon
    have := hfar p ⟨hp, fun h => hcon (by
      obtain ⟨j, hj, hpU⟩ := mem_iUnion₂.1 h
      exact ⟨j, hj, hpU⟩)⟩
    linarith
  have hξp : ∀ j ∈ js, ∀ p ∈ U j, ξ p.1 = j.1.1 := fun j hj p hp =>
    hξeq _ (List.mem_map_of_mem hj) _ (hUp j hj p hp).1
  have hB : R.toTangleB.IsLevelBand z₁ δ ξ := by
    refine ⟨hδ, by linarith, by linarith, hξ,
      fun j hj hz => hB₀.vert_ne_zero j hj (hz.trans hδ0), fun p hp hz => ?_, fun p hp hz => ?_,
      fun p hp q hq hz => hB₀.fst_ne p hp q hq (hz.trans hδ0), fun p hp q hq hz hqz hlt => ?_⟩
    · obtain ⟨j, hj, hpU⟩ := hnear p hp hz
      have h : ξ =ᶠ[𝓝 p.1] fun _ => j.1.1 := by
        filter_upwards [(isOpen_lt (continuous_id.sub continuous_const).abs
          continuous_const).mem_nhds (show |p.1 - j.1.1| < r' from (hUp j hj p hpU).1)] with x hx
        exact hξeq _ (List.mem_map_of_mem hj) x hx
      rw [h.deriv_eq, deriv_const]
    · obtain ⟨j, hj, hpU⟩ := hnear p hp hz
      rw [hξp j hj p hpU]
      exact R.toTangleB.fst_mem_Ioo_of_mem_jets ((hmem j).1 hj).1
    · obtain ⟨j, hj, hpU⟩ := hnear p hp hz
      obtain ⟨j', hj', hqU⟩ := hnear q hq (by rwa [hqz])
      rw [hξp j hj p hpU, hξp j' hj' q hqU]
      have hne : j ≠ j' := fun e => hlt.ne (congrArg Prod.fst
        (hUinj j hj p hp q hq hpU (e ▸ hqU) hqz.symm))
      have h3 : 3 * r' ≤ |j.1.1 - j'.1.1| :=
        hsep _ (List.mem_map_of_mem hj) _ (List.mem_map_of_mem hj')
          fun e => hne (hinjx j hj j' hj' e)
      have h1 := abs_lt.1 (hUp j hj p hpU).1
      have h2 := abs_lt.1 (hUp j' hj' q hqU).1
      rcases le_abs'.1 h3 with h | h <;> linarith
  have hI : ∀ u, smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  refine ⟨fun u => R.levelStraighten hB (smoothTransition u) (hI u), δ / 3,
    js.map (fun j => (j.1.1, decide (j.2.2.2 < 0))),
    ⟨TangleB.IsSmoothFamily.of_forall (fun _ => rfl) (fun _ => rfl) (fun i => ?_) fun j => ?_,
      fun i => ?_, fun j => ?_⟩,
    TangleB.HasFixedEnds.of_forall (fun u i => ?_) (fun u i => ?_),
    ⟨⟨rfl, rfl⟩, fun i t _ => ?_, fun j t => ?_⟩, fun u p hp hz => ?_,
    ⟨by positivity, by linarith⟩, List.pairwise_map.2 hpw, ?_, fun q hq => ?_⟩
  · exact ((R.arc_contDiff i).comp contDiff_snd).add
      ((smoothTransition.contDiff.comp contDiff_fst).smul
        (TangleB.contDiff_levelShift z₁ δ hB.contDiff ((R.arc_contDiff i).comp contDiff_snd)))
  · exact ((R.circle_contDiff j).comp contDiff_snd).add
      ((smoothTransition.contDiff.comp contDiff_fst).smul
        (TangleB.contDiff_levelShift z₁ δ hB.contDiff ((R.circle_contDiff j).comp contDiff_snd)))
  · exact ((R.arcFrame_contDiff i).comp contDiff_snd).add
      ((smoothTransition.contDiff.comp contDiff_fst).smul
        ((hB.contDiff_levelFrameShift (R.arc_contDiff i) (R.arcFrame_contDiff i)
          (TangleB.contDiff_arcCutoff _) (hB.mem_jets_or_eventually i)).comp contDiff_snd))
  · exact ((R.circleFrame_contDiff j).comp contDiff_snd).add
      ((smoothTransition.contDiff.comp contDiff_fst).smul
        ((hB.contDiff_levelFrameShift (R.circle_contDiff j) (R.circleFrame_contDiff j)
          contDiff_const fun t => Or.inl (Or.inr ⟨j, t, rfl⟩)).comp contDiff_snd))
  · exact (TangleB.levelStraighten_arc_zero hB (hI u) i).trans
      (TangleB.levelStraighten_arc_zero hB (hI 0) i).symm
  · exact (TangleB.levelStraighten_arc_one hB (hI u) i).trans
      (TangleB.levelStraighten_arc_one hB (hI 0) i).symm
  · simp [FramedTangleB.levelStraighten, TangleB.levelStraighten, smoothTransition.zero]
  · simp [FramedTangleB.levelStraighten, TangleB.levelStraighten, smoothTransition.zero]
  · -- off the circle
    obtain ⟨j', hj', rfl⟩ := exists_mem_jets_fst _ hp
    obtain ⟨j, hj, rfl⟩ := (TangleB.mem_jets_levelStraighten hB (hI u)).1 hj'
    rw [(TangleB.levelJet_snd_snd z₁ δ ξ _ j).1] at hz
    by_cases hlt : |j.1.2.2 - z₁| < δ
    · obtain ⟨i, hi, hiU⟩ := hnear j.1 (hmemc j hj) hlt
      obtain ⟨-, h2, h3⟩ := hUp i hi _ hiU
      have hw : 0 ≤ smoothTransition u * TangleB.levelBump z₁ δ j.1.2.2 :=
        mul_nonneg (hI u).1 (TangleB.levelBump_nonneg _ _ _)
      have key := segment_off_ring (p := (j.1.1, j.1.2.1)) hr ((hside i hi).imp id And.left) h2 h3
        hw (mul_le_one₀ (hI u).2 (TangleB.levelBump_nonneg _ _ _) (TangleB.levelBump_le_one _ _ _))
      convert key using 3
      · simp only [TangleB.levelJet, TangleB.levelShift, Prod.fst_add, Prod.smul_fst,
          smul_eq_mul, hξp i hi _ hiU]
        ring
      · simp only [TangleB.levelJet, TangleB.levelShift, Prod.snd_add, Prod.fst_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
    · rw [TangleB.levelJet_of_not_lt hδ _ hlt]
      exact hoff j.1 (hmemc j hj) hz
  · intro b hb
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb
    exact hside j hj
  · -- the lines
    set z := q.1.2.2 with hz
    have hzδ : |z - z₁| < δ := by linarith
    obtain ⟨-, js', hmem', hpw', hne', hsign'⟩ := hword z (hzδ.trans hδ0)
    have hzmem : ∀ j ∈ js', |j.1.2.2 - z₁| < δ := fun j hj => by
      rw [((hmem' j).1 hj).2.1]; exact hzδ
    have hfst : js'.map (fun j => ξ j.1.1) = js.map (fun j => j.1.1) := by
      have hp1 : (js'.map (fun j => ξ j.1.1)).Pairwise (· < ·) := by
        refine List.pairwise_map.2 (hpw'.imp_of_mem fun {j j'} hj hj' h => ?_)
        exact hB.apply_lt j.1 (hmemc j ((hmem' j).1 hj).1) j'.1 (hmemc j' ((hmem' j').1 hj').1)
          (hzmem j hj) (((hmem' j').1 hj').2.1.trans ((hmem' j).1 hj).2.1.symm) h
      have hp2 : (js.map (fun j => j.1.1)).Pairwise (· < ·) := List.pairwise_map.2 hpw
      have hlen : js'.length = js.length := by
        have e := congrArg List.length (hsign'.symm.trans hsign)
        simpa [TangleB.jetSigns] using e
      refine List.Perm.eq_of_pairwise (fun x y _ _ h h' => absurd h' h.asymm) hp1 hp2
        (List.Subperm.perm_of_length_le ((List.subperm_of_subset (hp1.imp fun h => h.ne) ?_))
          (by simp [hlen]))
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      obtain ⟨i, hi, hiU⟩ := hnear j.1 (hmemc j ((hmem' j).1 hj).1) (hzmem j hj)
      exact List.mem_map.2 ⟨i, hi, (hξp i hi _ hiU).symm⟩
    have hfull : js'.map (fun j => (ξ j.1.1, decide (j.2.2.2 < 0))) =
        js.map (fun j => (j.1.1, decide (j.2.2.2 < 0))) := by
      rw [← List.zip_map' (f := fun j : P3 × P3 => ξ j.1.1),
        ← List.zip_map' (f := fun j : P3 × P3 => j.1.1), hfst]
      rw [show js'.map (fun j => decide (j.2.2.2 < 0)) = js.map (fun j => decide (j.2.2.2 < 0))
        from hsign'.symm.trans hsign]
    rw [← hfull]
    have hj3 : ∀ j ∈ R.jets, j.1.2.2 = z → j ∈ js' := fun j hj hjz =>
      (hmem' j).2 ⟨hj, hjz, R.toTangleB.fst_mem_Ioo_of_mem_jets hj⟩
    have hzI : z ∈ Icc (0 : ℝ) R.height := by
      rw [abs_lt] at hzδ
      exact ⟨by linarith, by linarith⟩
    rw [mem_orientedCarrier_iff_jets]
    simp only [mem_iUnion, exists_prop, List.mem_map]
    constructor
    · rintro ⟨j', hj', c, hc, rfl⟩
      obtain ⟨j, hj, rfl⟩ := (TangleB.mem_jets_levelStraighten hB (hI 1)).1 hj'
      have hjz : j.1.2.2 = z := by rw [hz, (TangleB.levelJet_snd_snd z₁ δ ξ _ j).1]
      have hjs : j ∈ js' := hj3 j hj hjz
      refine ⟨_, ⟨j, hjs, rfl⟩, z, hzI, c * |j.2.2.2|, mul_pos hc (abs_pos.2 (hne' j hjs)), ?_⟩
      simp only [smoothTransition.one]
      rw [hB.levelJet_one hj (by rw [hjz]; exact hq), hjz, deriv_const]
      rcases (hne' j hjs).lt_or_gt with h | h
      · simp [h, abs_of_neg h]
      · simp [not_lt.2 h.le, abs_of_pos h]
    · rintro ⟨b, ⟨j, hjs, rfl⟩, z', -, c, hc, hqe⟩
      have hz' : z' = z := by rw [hz, hqe]
      subst z'
      obtain ⟨hj, hjz, -⟩ := (hmem' j).1 hjs
      refine ⟨_, (TangleB.mem_jets_levelStraighten hB (hI 1)).2 ⟨j, hj, rfl⟩,
        c / |j.2.2.2|, div_pos hc (abs_pos.2 (hne' j hjs)), ?_⟩
      simp only [smoothTransition.one]
      rw [hB.levelJet_one hj (by rw [hjz]; exact hq), hjz, hqe, deriv_const]
      rcases (hne' j hjs).lt_or_gt with h | h
      · simp [h, abs_of_neg h, div_neg, h.ne]
      · simp [not_lt.2 h.le, abs_of_pos h, h.ne']

/-- **Moving the framing.**  Under the conditions of `FramedTangleB.exists_reframe` there is a
family of framings of the same tangle from the given one to the moved one. -/
theorem exists_reframe_family (T : FramedTangleB a k) {B : P3 → ℝ} {C : P3 → P3}
    (hB : ContDiff ℝ ∞ B) (hC : ContDiff ℝ ∞ C) (hB01 : ∀ p, B p ∈ Icc (0 : ℝ) 1)
    (hend : ∀ p ∈ TangleB.endLines T.width T.height, B p = 0)
    (hseg : ∀ q ∈ T.framing, ∀ j ∈ T.jets, j.1 = q.1 → B q.1 ≠ 0 → ∀ u ∈ Icc (0 : ℝ) 1,
      ∀ c : ℝ, (1 - u) • q.2 + u • C q.1 ≠ c • j.2) :
    ∃ F : ℝ → FramedTangleB a k, FramedTangleB.IsSmoothFamily F ∧
      TangleB.HasFixedEnds (fun s => (F s).toTangleB) ∧ IsImageUnder id T (F 0) ∧
      (∀ u, (F u).toTangleB = T.toTangleB) ∧
      ∀ q' ∈ (F 1).framing, ∃ q ∈ T.framing, q'.1 = q.1 ∧
        q'.2 = (1 - B q.1) • q.2 + B q.1 • C q.1 := by
  have hex := fun u : ℝ => T.exists_reframe (B := fun p => smoothTransition u * B p)
    (contDiff_const.mul hB) hC
    (fun p => ⟨mul_nonneg (smoothTransition.nonneg u) (hB01 p).1,
      mul_le_one₀ (smoothTransition.le_one u) (hB01 p).1 (hB01 p).2⟩)
    (fun p hp => by simp [hend p hp])
    (fun i t ht hne => hseg (T.arc i t, T.arcFrame i t) (T.mem_framing_arc i ht) _
      (Or.inl ⟨i, t, ht, rfl⟩) rfl (right_ne_zero_of_mul hne))
    (fun j t hne => hseg (T.circle j t, T.circleFrame j t) (T.mem_framing_circle j t) _
      (Or.inr ⟨j, t, rfl⟩) rfl (right_ne_zero_of_mul hne))
  choose F hF hA hC' hiso using hex
  have harc : ∀ u i t, (F u).arc i t = T.arc i t := fun u i t => by
    show (F u).toTangleB.arc i t = _
    rw [hF]
  have hcirc : ∀ u j t, (F u).circle j t = T.circle j t := fun u j t => by
    show (F u).toTangleB.circle j t = _
    rw [hF]
  refine ⟨F, ⟨TangleB.IsSmoothFamily.of_forall (fun u => by rw [hF, hF]) (fun u => by rw [hF, hF])
      (fun i => ?_) (fun j => ?_), fun i => ?_, fun j => ?_⟩,
    TangleB.HasFixedEnds.of_forall (fun u i => by rw [hF, hF]) (fun u i => by rw [hF, hF]),
    ⟨⟨congrArg TangleB.width (hF 0), congrArg TangleB.height (hF 0)⟩, fun i t _ => ?_,
      fun j t => ?_⟩, hF, ?_⟩
  · simp only [harc]
    exact (T.arc_contDiff i).comp contDiff_snd
  · simp only [hcirc]
    exact (T.circle_contDiff j).comp contDiff_snd
  · simp only [hA]
    have hb : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 * B (T.arc i p.2) :=
      (smoothTransition.contDiff.comp contDiff_fst).mul
        (hB.comp ((T.arc_contDiff i).comp contDiff_snd))
    exact ((contDiff_const.sub hb).smul ((T.arcFrame_contDiff i).comp contDiff_snd)).add
      (hb.smul (hC.comp ((T.arc_contDiff i).comp contDiff_snd)))
  · simp only [hC']
    have hb : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 * B (T.circle j p.2) :=
      (smoothTransition.contDiff.comp contDiff_fst).mul
        (hB.comp ((T.circle_contDiff j).comp contDiff_snd))
    exact ((contDiff_const.sub hb).smul ((T.circleFrame_contDiff j).comp contDiff_snd)).add
      (hb.smul (hC.comp ((T.circle_contDiff j).comp contDiff_snd)))
  · exact ⟨harc 0 i t, by simp [hA, smoothTransition.zero]⟩
  · exact ⟨hcirc 0 j t, by simp [hC', smoothTransition.zero]⟩
  · rintro q' (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
    · exact ⟨_, T.mem_framing_arc i ht, harc 1 i t, by simp [hA, smoothTransition.one]⟩
    · exact ⟨_, T.mem_framing_circle j t, hcirc 1 j t, by simp [hC', smoothTransition.one]⟩

end FiniteTypeFoundations.RelativeKirby

end
