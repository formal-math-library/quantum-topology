import Canon.Lemmas.DefectTQFT.RTDefect.Topology.BicollarRamp
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UnitInterval

/-!
# The motion from one bicollar of a wall to another

Two bicollars `c`, `c'` of one wall with the same positive side differ by an isotopy of the ambient
space that fixes the wall: squeeze the band of `c` onto the wall and reopen it along `c'`.  The
half-width of the band may vary along the wall and may vanish, so bicollars that agree somewhere
can be joined without moving those points.

## Main results

* `DefectTQFT.RTDefect.Bicollar.sameSide_of_eventually`: near the wall the sides of both agree.
* `DefectTQFT.RTDefect.exists_bicollar_motion`: the isotopy.
-/

open Set Filter Function Topology
open scoped unitInterval

noncomputable section

namespace DefectTQFT.RTDefect

namespace Bicollar

variable {W M : Type*} {c c' : W × ℝ → M} {u : W → ℝ}

/-- The band of `c` of half-width `u` carried to the band of `c'` of that half-width, and the rest
by squeezing the first band onto the wall and reopening the second. -/
def move (c c' : W × ℝ → M) (u : W → ℝ) : M → M :=
  Function.extend c (fun p => if |p.2| ≤ u p.1 then c' p else reopen c' u (collapse c u (c p)))
    (reopen c' u)

theorem move_band (hc : Injective c) {p : W × ℝ} (hp : |p.2| ≤ u p.1) :
    move c c' u (c p) = c' p :=
  (hc.extend_apply _ _ p).trans (if_pos hp)

theorem move_of_notMem_band (hc : Injective c) {y : M}
    (hy : ∀ p : W × ℝ, c p = y → u p.1 < |p.2|) :
    move c c' u y = reopen c' u (collapse c u y) := by
  by_cases h : ∃ p, c p = y
  · obtain ⟨p, rfl⟩ := h
    exact (hc.extend_apply _ _ p).trans (if_neg (hy p rfl).not_ge)
  · rw [move, extend_apply' _ _ _ h, show collapse c u y = y from extend_apply' _ _ _ h]

/-- The move is the reopening where the band over the point is empty. -/
theorem move_of_forall (hc : Injective c) (hc' : Injective c')
    (h0 : ∀ w, c' (w, 0) = c (w, 0)) (hu : ∀ w, u w ∈ Icc 0 (1 / 2)) {y : M}
    (hy : ∀ p : W × ℝ, c p = y → 1 ≤ |p.2| ∨ u p.1 = 0) : move c c' u y = reopen c' u y := by
  by_cases h : ∃ p : W × ℝ, c p = y ∧ |p.2| ≤ u p.1
  · obtain ⟨⟨w, r⟩, rfl, hp⟩ := h
    have hw : u w = 0 := (hy _ rfl).resolve_left fun h1 => by
      linarith [h1.trans hp, (hu w).2]
    obtain rfl : r = 0 := abs_nonpos_iff.1 (hp.trans hw.le)
    rw [move_band hc hp, ← h0 w, reopen_apply hc', hw, unramp_zero_left]
  · rw [move_of_notMem_band hc fun p hp => not_le.1 fun hle => h ⟨p, hp, hle⟩,
      collapse_of_forall hc hu hy]

/-- The moves between two bicollars in the two directions are inverse. -/
theorem move_move (hc : Injective c) (hc' : Injective c') (h0 : ∀ w, c' (w, 0) = c (w, 0))
    (hu : ∀ w, u w ∈ Icc 0 (1 / 2)) (y : M) : move c' c u (move c c' u y) = y := by
  by_cases h : ∃ p : W × ℝ, c p = y ∧ |p.2| ≤ u p.1
  · obtain ⟨p, rfl, hp⟩ := h
    rw [move_band hc hp, move_band hc' hp]
  · have hy : ∀ p : W × ℝ, c p = y → u p.1 < |p.2| := fun p hp =>
      not_le.1 fun hle => h ⟨p, hp, hle⟩
    obtain ⟨hne, he⟩ := reopen_collapse hc hu hy
    obtain ⟨hne', he'⟩ := collapse_reopen hc' hu fun w hw => hne w (hw.trans (h0 w))
    rw [move_of_notMem_band hc hy, move_of_notMem_band hc' hne', he', he]

/-- Points of the two wall neighbourhoods that coincide near the wall lie on the same sides. -/
def SameSide [TopologicalSpace M] (c c' : W × ℝ → M) : Prop :=
  ∀ w, ∀ᶠ z in 𝓝 (c (w, 0)), ∀ p q, c p = z → c' q = z →
    (0 < p.2 ↔ 0 < q.2) ∧ (p.2 < 0 ↔ q.2 < 0)

theorem SameSide.symm [TopologicalSpace M] (h : SameSide c c')
    (h0 : ∀ w, c' (w, 0) = c (w, 0)) : SameSide c' c := fun w => by
  rw [h0 w]
  exact (h w).mono fun z hz q p hq hp => ⟨(hz p q hp hq).1.symm, (hz p q hp hq).2.symm⟩

variable [TopologicalSpace W] [TopologicalSpace M]

/-- If the second bicollar leaves every point of the wall to the positive side of the first, the
sides agree near the wall. -/
theorem sameSide_of_eventually (hc : IsOpenEmbedding c) (hc' : IsOpenEmbedding c')
    (h0 : ∀ w, c' (w, 0) = c (w, 0))
    (hside : ∀ w, ∀ᶠ r in 𝓝[>] (0 : ℝ), c' (w, r) ∈ c '' {p | 0 < p.2}) : SameSide c c' := by
  intro w
  have : Nonempty (W × ℝ) := ⟨(w, 0)⟩
  set f := hc.toOpenPartialHomeomorph c with hf
  have hfc : ∀ p, f.symm (c p) = p := fun p =>
    (congrArg f.symm rfl).trans (f.left_inv (mem_univ p))
  -- the second bicollar read in the coordinates of the first
  let h : W × ℝ → W × ℝ := fun q => f.symm (c' q)
  obtain ⟨O, hO, a, ha, hsub⟩ : ∃ O ∈ 𝓝 w, ∃ a > (0 : ℝ), ∀ v ∈ O, ∀ r, |r| < a →
      c' (v, r) ∈ range c := by
    have hn : c' ⁻¹' range c ∈ 𝓝 ((w, 0) : W × ℝ) :=
      (hc.isOpen_range.preimage hc'.continuous).mem_nhds (by simp [h0])
    obtain ⟨O, hO, B, hB, hOB⟩ := mem_nhds_prod_iff.1 hn
    obtain ⟨a, ha, hB'⟩ := Metric.mem_nhds_iff.1 hB
    exact ⟨O, hO, a, ha, fun v hv r hr =>
      hOB ⟨hv, hB' (by simpa [Real.dist_eq] using hr)⟩⟩
  have hch : ∀ v ∈ O, ∀ r, |r| < a → c (h (v, r)) = c' (v, r) := fun v hv r hr => by
    obtain ⟨p, hp⟩ := hsub v hv r hr
    rw [← hp]
    simp only [h, ← hp, hfc]
  have hne : ∀ v ∈ O, ∀ r, |r| < a → r ≠ 0 → (h (v, r)).2 ≠ 0 := fun v hv r hr hr0 e => by
    have : c' (v, r) = c' ((h (v, r)).1, 0) := by
      rw [h0, ← hch v hv r hr]
      exact congrArg c (Prod.ext rfl e)
    exact hr0 (congrArg Prod.snd (hc'.injective this) :)
  have hcont : ∀ v ∈ O, ∀ r, |r| < a → ContinuousAt h (v, r) := fun v hv r hr =>
    (f.continuousAt_symm (by simpa [hf] using hsub v hv r hr)).comp hc'.continuous.continuousAt
  have hpath : ∀ v ∈ O, ∀ s : Set ℝ, IsPreconnected s → (∀ r ∈ s, |r| < a ∧ r ≠ 0) →
      ∀ r₁ ∈ s, ∀ r₂ ∈ s, 0 < (h (v, r₁)).2 → 0 < (h (v, r₂)).2 := by
    intro v hv s hs hsa r₁ h₁ r₂ h₂ hpos
    by_contra hneg
    have hco : ContinuousOn (fun r => (h (v, r)).2) s := fun r hr =>
      (continuousAt_snd.comp
        ((hcont v hv r (hsa r hr).1).comp (Continuous.prodMk_right v).continuousAt))
          |>.continuousWithinAt
    obtain ⟨r, hr, he⟩ := hs.intermediate_value h₂ h₁ hco ⟨not_lt.1 hneg, hpos.le⟩
    exact hne v hv r (hsa r hr).1 (hsa r hr).2 he
  have hplus : ∀ v ∈ O, ∀ r ∈ Ioo 0 a, 0 < (h (v, r)).2 := fun v hv r hr => by
    obtain ⟨r₁, ⟨p, hp, hp'⟩, h₁⟩ := ((hside v).and (Ioo_mem_nhdsGT ha)).exists
    refine hpath v hv (Ioo 0 a) isPreconnected_Ioo
      (fun s hs => ⟨by rw [abs_of_pos hs.1]; exact hs.2, hs.1.ne'⟩) r₁ h₁ r hr ?_
    have e : h (v, r₁) = p := (congrArg f.symm hp'.symm).trans (hfc p)
    rwa [e]
  have hminus : ∀ v ∈ interior O, ∀ r ∈ Ioo (-a) 0, (h (v, r)).2 < 0 := by
    intro v hv r hr
    have hvO : v ∈ O := interior_subset hv
    have hra : |r| < a := by rw [abs_of_neg hr.2]; linarith [hr.1]
    refine lt_of_le_of_ne (not_lt.1 fun hpos => ?_) (hne v hvO r hra hr.2.ne)
    have hev : ∀ᶠ v' in 𝓝 v, 0 < (h (v', r)).2 :=
      (continuousAt_snd.comp_of_eq ((hcont v hvO r hra).comp_of_eq
        (Continuous.prodMk_left r).continuousAt rfl) rfl).eventually (lt_mem_nhds hpos)
    obtain ⟨N, hNsub, hN, hvN⟩ := eventually_nhds_iff.1
      (hev.and (isOpen_interior.eventually_mem hv))
    have himg : c' '' (N ×ˢ Ioo (-a) a) ∈ 𝓝 (c (v, 0)) :=
      (hc'.isOpenMap _ (hN.prod isOpen_Ioo)).mem_nhds
        ⟨(v, 0), ⟨hvN, neg_neg_of_pos ha, ha⟩, h0 v⟩
    have htend : Tendsto (fun e : ℝ => c (v, e)) (𝓝[<] 0) (𝓝 (c (v, 0))) :=
      ((hc.continuous.comp (Continuous.prodMk_right v)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    obtain ⟨e, ⟨⟨v', r'⟩, ⟨hv', hr'⟩, he⟩, hneg⟩ :=
      ((htend.eventually_mem himg).and self_mem_nhdsWithin).exists
    obtain ⟨hpos', hv'O⟩ := hNsub v' hv'
    have hhe : h (v', r') = (v, e) := (congrArg f.symm he).trans (hfc _)
    have hle : 0 ≤ (h (v', r')).2 := by
      rcases lt_trichotomy r' 0 with hlt | heq | hgt
      · exact (hpath v' (interior_subset hv'O) (Ioo (-a) 0) isPreconnected_Ioo
          (fun s hs => ⟨by rw [abs_of_neg hs.2]; linarith [hs.1], hs.2.ne⟩) r hr r'
          ⟨hr'.1, hlt⟩ hpos').le
      · subst heq
        have e0 : h (v', 0) = (v', 0) := (congrArg f.symm (h0 v')).trans (hfc _)
        rw [e0]
      · exact (hplus v' (interior_subset hv'O) r' ⟨hgt, hr'.2⟩).le
    rw [hhe] at hle
    exact absurd hle (not_le.2 hneg)
  have hN : c' '' (interior O ×ˢ Ioo (-a) a) ∈ 𝓝 (c (w, 0)) :=
    (hc'.isOpenMap _ (isOpen_interior.prod isOpen_Ioo)).mem_nhds
      ⟨(w, 0), ⟨mem_interior_iff_mem_nhds.2 hO, neg_neg_of_pos ha, ha⟩, h0 w⟩
  filter_upwards [hN] with z hz p q hp hq
  obtain ⟨⟨v, r⟩, ⟨hv, hr⟩, rfl⟩ := hz
  obtain rfl := hc'.injective hq
  have e : h (v, r) = p := (congrArg f.symm hp.symm).trans (hfc p)
  rw [← e]
  rcases lt_trichotomy r 0 with hlt | heq | hgt
  · exact ⟨iff_of_false (hminus v hv r ⟨hr.1, hlt⟩).not_gt hlt.not_gt,
      iff_of_true (hminus v hv r ⟨hr.1, hlt⟩) hlt⟩
  · subst heq
    have e0 : h (v, 0) = (v, 0) := (congrArg f.symm (h0 v)).trans (hfc _)
    rw [e0]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · have hp' := hplus v (interior_subset hv) r ⟨hgt, hr.2⟩
    exact ⟨iff_of_true hp' hgt, iff_of_false hp'.not_gt hgt.not_gt⟩

variable {S : Type*} [TopologicalSpace S] {v : S → W → ℝ} {L : Set W} [T2Space M]

omit [T2Space M] in
/-- At the band, on either side, the move is continuous. -/
theorem continuousWithinAt_move (hc : IsOpenEmbedding c) (hc' : IsOpenEmbedding c')
    (h0 : ∀ w, c' (w, 0) = c (w, 0)) (hs : SameSide c c')
    (hv : ∀ s w, v s w ∈ Icc 0 (1 / 2)) (hvc : Continuous fun q : S × W => v q.1 q.2)
    {e : ℝ} (he : e = 1 ∨ e = -1) {s₀ : S} {w₀ : W} {r₀ : ℝ} (h₀ : |r₀| ≤ v s₀ w₀) :
    ContinuousWithinAt (fun x : S × W × ℝ => move c c' (v x.1) (c x.2))
      {x | v x.1 x.2.1 < e * x.2.2} (s₀, w₀, r₀) := by
  have he2 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have habs : ∀ x : ℝ, e * x ≤ |x| := fun x => by
    rcases he with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
  have hvx : Continuous fun x : S × W × ℝ => v x.1 x.2.1 :=
    hvc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  by_cases hr : e * r₀ = v s₀ w₀
  · have : Nonempty (W × ℝ) := ⟨(w₀, r₀)⟩
    set f := hc'.toOpenPartialHomeomorph c' with hf
    let F : S × W × ℝ → M := fun x =>
      c (x.2.1, ramp (v x.1 x.2.1) x.2.2)
    let G : S × W × ℝ → M := fun x =>
      c' ((f.symm (F x)).1, e * unrampPos (v x.1 (f.symm (F x)).1) (e * (f.symm (F x)).2))
    have hu1 : v s₀ w₀ < 1 := by linarith [(hv s₀ w₀).2]
    have hF0 : F (s₀, w₀, r₀) = c' (w₀, 0) := by
      change c (w₀, ramp (v s₀ w₀) r₀) = _
      rw [(ramp_eq_zero_iff (hv s₀ w₀).1 hu1).2 h₀, h0]
    have hFc : ContinuousAt F (s₀, w₀, r₀) := by
      have h2 : ContinuousAt (fun x : S × W × ℝ => ramp (v x.1 x.2.1) x.2.2) (s₀, w₀, r₀) :=
        ContinuousAt.comp_of_eq (g := fun p : ℝ × ℝ => ramp p.1 p.2) (continuousAt_ramp hu1)
          (hvx.prodMk (continuous_snd.comp continuous_snd)).continuousAt rfl
      exact ContinuousAt.comp' (g := c) hc.continuous.continuousAt
        ((continuous_fst.comp continuous_snd).continuousAt.prodMk h2)
    have hfp : ∀ p, f.symm (c' p) = p := fun p =>
      (congrArg f.symm rfl).trans (f.left_inv (mem_univ p))
    have hfF : ContinuousAt (fun x => f.symm (F x)) (s₀, w₀, r₀) := by
      refine ContinuousAt.comp' (g := f.symm) (f.continuousAt_symm ?_) hFc
      simp [hf, hF0]
    have hG : ContinuousAt G (s₀, w₀, r₀) := by
      have h1 : ContinuousAt (fun x : S × W × ℝ => v x.1 (f.symm (F x)).1) (s₀, w₀, r₀) :=
        hvc.continuousAt.comp_of_eq (continuousAt_fst.prodMk hfF.fst) rfl
      have h2 : ContinuousAt (fun x : S × W × ℝ =>
          unrampPos (v x.1 (f.symm (F x)).1) (e * (f.symm (F x)).2)) (s₀, w₀, r₀) :=
        continuous_unrampPos.continuousAt.comp_of_eq
          (h1.prodMk (continuousAt_const.mul hfF.snd)) rfl
      exact ContinuousAt.comp' (g := c') hc'.continuous.continuousAt
        (hfF.fst.prodMk (continuousAt_const.mul h2))
    refine hG.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
    · have hnear : ∀ᶠ x in 𝓝 (s₀, w₀, r₀), F x ∈ range c' ∧ ∀ p q, c p = F x → c' q = F x →
          (0 < p.2 ↔ 0 < q.2) ∧ (p.2 < 0 ↔ q.2 < 0) := by
        refine hFc.eventually (p := fun z => z ∈ range c' ∧ ∀ p q, c p = z → c' q = z →
          (0 < p.2 ↔ 0 < q.2) ∧ (p.2 < 0 ↔ q.2 < 0)) ?_
        rw [hF0]
        exact (hc'.isOpen_range.eventually_mem (mem_range_self _)).and ((h0 w₀).symm ▸ hs w₀)
      filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with
        ⟨s, w, r⟩ ⟨⟨q, hq⟩, hsign⟩ (hx : v s w < e * r)
      have hvs : v s w < 1 := by linarith [(hv s w).2]
      have hband : ∀ p : W × ℝ, c p = c (w, r) → v s p.1 < |p.2| := fun p hp => by
        obtain rfl := hc.injective hp
        exact hx.trans_le (habs r)
      have hpos : 0 < e * q.2 := by
        obtain ⟨h₁, h₂⟩ := hsign (w, ramp (v s w) r) q rfl hq
        rcases he with rfl | rfl
        · rw [one_mul] at hx ⊢
          refine h₁.1 ?_
          change 0 < ramp (v s w) r
          rw [ramp_of_lt (hv s w).1 hvs hx]
          exact rampPos_pos (hv s w).1 hvs hx
        · rw [neg_one_mul] at hx
          rw [neg_one_mul, neg_pos]
          refine h₂.1 ?_
          change ramp (v s w) r < 0
          rw [← neg_neg r, ramp_neg, ramp_of_lt (hv s w).1 hvs hx, neg_lt_zero]
          exact rampPos_pos (hv s w).1 hvs hx
      rw [move_of_notMem_band hc.injective hband, collapse_apply hc.injective]
      change reopen c' (v s) (F (s, w, r)) = G (s, w, r)
      have hfq : f.symm (F (s, w, r)) = q := (congrArg f.symm hq.symm).trans (hfp q)
      change _ = c' ((f.symm (F (s, w, r))).1,
        e * unrampPos (v s (f.symm (F (s, w, r))).1) (e * (f.symm (F (s, w, r))).2))
      rw [hfq, ← hq, reopen_apply hc'.injective]
      refine congrArg c' (Prod.ext rfl ?_)
      change unramp (v s q.1) q.2 = e * unrampPos (v s q.1) (e * q.2)
      rcases he with rfl | rfl
      · rw [one_mul] at hpos ⊢
        rw [one_mul, unramp, if_pos hpos.le]
      · rw [neg_one_mul] at hpos ⊢
        rw [neg_one_mul, unramp, if_neg (neg_pos.1 hpos).not_ge]
    · rw [move_band hc.injective h₀]
      change c' (w₀, r₀) = c' ((f.symm (F (s₀, w₀, r₀))).1,
        e * unrampPos (v s₀ (f.symm (F (s₀, w₀, r₀))).1) (e * (f.symm (F (s₀, w₀, r₀))).2))
      rw [hF0, hfp]
      have : unrampPos (v s₀ w₀) 0 = e * r₀ := by simp [unrampPos, (hv s₀ w₀).1, hr]
      simp [this, ← mul_assoc, he2]
  · have hlt : e * r₀ < v s₀ w₀ := lt_of_le_of_ne ((habs r₀).trans h₀) hr
    have hbot : 𝓝[{x : S × W × ℝ | v x.1 x.2.1 < e * x.2.2}] (s₀, w₀, r₀) = ⊥ := by
      rw [← not_neBot, ← mem_closure_iff_nhdsWithin_neBot]
      exact fun h => absurd (closure_lt_subset_le hvx
        (continuous_const.mul (continuous_snd.comp continuous_snd)) h) (not_le.2 hlt)
    simp only [ContinuousWithinAt, hbot, tendsto_bot]

/-- The move is continuous, also in families. -/
theorem continuous_move (hc : IsOpenEmbedding c) (hc' : IsOpenEmbedding c')
    (h0 : ∀ w, c' (w, 0) = c (w, 0)) (hs : SameSide c c')
    (hv : ∀ s w, v s w ∈ Icc 0 (1 / 2)) (hL : IsCompact L) (hL0 : ∀ s, ∀ w ∉ L, v s w = 0)
    (hvc : Continuous fun q : S × W => v q.1 q.2) :
    Continuous fun z : S × M => move c c' (v z.1) z.2 := by
  have hrest : ∀ s₀ y₀, (∀ p : W × ℝ, c p = y₀ → v s₀ p.1 < |p.2|) →
      ContinuousAt (fun z : S × M => reopen c' (v z.1) (collapse c (v z.1) z.2)) (s₀, y₀) := by
    intro s₀ y₀ hy
    have hne := (reopen_collapse hc.injective (hv s₀) hy).1
    exact ContinuousAt.comp_of_eq (g := fun z : S × M => reopen c' (v z.1) z.2)
      (continuousAt_reopen hc' hv hL hL0 hvc fun w hw => hne w (hw.trans (h0 w)))
      (continuousAt_fst.prodMk (continuous_collapse hc hv hL hL0 hvc).continuousAt) rfl
  refine continuous_iff_continuousAt.2 fun ⟨s₀, y₀⟩ => ?_
  by_cases hy : y₀ ∈ range c
  · obtain ⟨⟨w₀, r₀⟩, rfl⟩ := hy
    refine ((IsOpenEmbedding.id.prodMap hc).continuousAt_iff (x := (s₀, w₀, r₀))).1 ?_
    change ContinuousAt (fun x : S × W × ℝ => move c c' (v x.1) (c x.2)) (s₀, w₀, r₀)
    have hvx : Continuous fun x : S × W × ℝ => v x.1 x.2.1 :=
      hvc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    by_cases hb : |r₀| ≤ v s₀ w₀
    · rw [← continuousWithinAt_univ]
      have hA : ContinuousWithinAt (fun x : S × W × ℝ => move c c' (v x.1) (c x.2))
          {x | |x.2.2| ≤ v x.1 x.2.1} (s₀, w₀, r₀) :=
        ((hc'.continuous.comp continuous_snd).continuousAt.continuousWithinAt).congr
          (fun x hx => move_band hc.injective hx) (move_band hc.injective hb)
      refine ((hA.union (continuousWithinAt_move hc hc' h0 hs hv hvc (.inl rfl) hb)).union
        (continuousWithinAt_move hc hc' h0 hs hv hvc (.inr rfl) hb)).mono fun x _ => ?_
      rcases le_or_gt |x.2.2| (v x.1 x.2.1) with h | h
      · exact .inl (.inl h)
      · rcases lt_abs.1 h with h' | h'
        · exact .inl (.inr (by simpa using h'))
        · exact .inr (by simpa using h')
    · rw [not_le] at hb
      refine (ContinuousAt.comp_of_eq
        (hrest s₀ (c (w₀, r₀)) fun p hp => by rw [hc.injective hp]; exact hb)
        (continuous_fst.prodMk (hc.continuous.comp continuous_snd)).continuousAt rfl).congr ?_
      filter_upwards [(isOpen_lt hvx (continuous_abs.comp
        (continuous_snd.comp continuous_snd))).mem_nhds hb] with x hx
      exact (move_of_notMem_band hc.injective fun p hp => by rw [hc.injective hp]; exact hx).symm
  · have hne : ∀ w, y₀ ≠ c' (w, 0) := fun w hw => hy ⟨(w, 0), (h0 w).symm.trans hw.symm⟩
    refine (continuousAt_reopen hc' hv hL hL0 hvc hne (s₀ := s₀)).congr ?_
    exact (eventually_band_eq_zero hc hL hL0 hy s₀).mono fun z hz =>
      (move_of_forall hc.injective hc'.injective h0 (hv z.1) hz).symm

end Bicollar

open Bicollar

/-- **The motion between two bicollars**: two bicollars of a wall with the same positive side
differ near a compact part of the wall by an isotopy of the ambient space which fixes the wall,
moves nothing outside their bands over the support of `t` and keeps the points where they agree
and the function `t` vanishes. -/
theorem exists_bicollar_motion {W M : Type*} [TopologicalSpace W]
    [TopologicalSpace M] [T2Space M] (c c' : W × ℝ → M) (hc : IsOpenEmbedding c)
    (hc' : IsOpenEmbedding c') (h0 : ∀ w, c' (w, 0) = c (w, 0))
    (hside : ∀ w, ∀ᶠ r in 𝓝[>] (0 : ℝ), c' (w, r) ∈ c '' {p | 0 < p.2}) (t : C(W, I))
    (hcs : HasCompactSupport fun w => (t w : ℝ)) :
    ∃ (δ : ℝ) (g : I → M ≃ₜ M), 0 < δ ∧ Continuous (fun p : I × M => g p.1 p.2) ∧
      (∀ y, g 0 y = y) ∧ (∀ s w, g s (c (w, 0)) = c (w, 0)) ∧
      (∀ s y, y ∉ c '' (tsupport (fun w => (t w : ℝ)) ×ˢ Icc (-1) 1) ∪
          c' '' (tsupport (fun w => (t w : ℝ)) ×ˢ Icc (-1) 1) → g s y = y) ∧
      (∀ s w r, (t w : ℝ) = 0 → c (w, r) = c' (w, r) → g s (c (w, r)) = c (w, r)) ∧
      ∀ w r, |r| ≤ δ * (t w : ℝ) → g 1 (c (w, r)) = c' (w, r) := by
  let v : I → W → ℝ := fun s w => 1 / 2 * ((s : ℝ) * t w)
  have hv : ∀ s w, v s w ∈ Icc 0 (1 / 2) := fun s w =>
    ⟨mul_nonneg (by norm_num) (mul_nonneg s.2.1 (t w).2.1),
      mul_le_of_le_one_right (by norm_num) (mul_le_one₀ s.2.2 (t w).2.1 (t w).2.2)⟩
  have hvc : Continuous fun q : I × W => v q.1 q.2 := by fun_prop
  have hs : SameSide c c' := sameSide_of_eventually hc hc' h0 hside
  have hL0 : ∀ s, ∀ w ∉ tsupport (fun w => (t w : ℝ)), v s w = 0 := fun s w hw => by
    simp only [v, image_eq_zero_of_notMem_tsupport (f := fun w => (t w : ℝ)) hw, mul_zero]
  have hg := continuous_move hc hc' h0 hs hv hcs.isCompact hL0 hvc
  have hg' := continuous_move hc' hc (fun w => (h0 w).symm) (hs.symm h0) hv hcs.isCompact hL0 hvc
  let g : I → M ≃ₜ M := fun s =>
    { toFun := move c c' (v s)
      invFun := move c' c (v s)
      left_inv := move_move hc.injective hc'.injective h0 (hv s)
      right_inv := move_move hc'.injective hc.injective (fun w => (h0 w).symm) (hv s)
      continuous_toFun := hg.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := hg'.comp (continuous_const.prodMk continuous_id) }
  refine ⟨1 / 2, g, by norm_num, hg, fun y => ?_, fun s w => ?_, fun s y hy => ?_,
    fun s w r ht hr => ?_, fun w r hr => ?_⟩
  · by_cases hy : ∃ w, c (w, 0) = y
    · obtain ⟨w, rfl⟩ := hy
      exact (move_band hc.injective (by simp [v])).trans (h0 w)
    · refine (move_of_notMem_band hc.injective fun p hp => ?_).trans ?_
      · simpa [v] using fun h : p.2 = 0 => hy ⟨p.1, by rw [← hp, ← h]⟩
      · rw [collapse_of_forall hc.injective (hv 0) fun p _ => .inr (by simp [v]),
          reopen_of_forall hc'.injective (hv 0) fun p _ => .inr (by simp [v])]
  · exact (move_band hc.injective (by simpa using (hv s w).1)).trans (h0 w)
  · have hout : ∀ d : W × ℝ → M, y ∉ d '' (tsupport (fun w => (t w : ℝ)) ×ˢ Icc (-1) 1) →
        ∀ p, d p = y → 1 ≤ |p.2| ∨ v s p.1 = 0 := fun d hd p hp => by
      by_cases hw : p.1 ∈ tsupport fun w => (t w : ℝ)
      · exact .inl (not_le.1 fun hle => hd ⟨p, ⟨hw, abs_le.1 hle⟩, hp⟩).le
      · exact .inr (hL0 s p.1 hw)
    exact (move_of_forall hc.injective hc'.injective h0 (hv s)
      (hout c fun h => hy (.inl h))).trans
      (reopen_of_forall hc'.injective (hv s) (hout c' fun h => hy (.inr h)))
  · have hv0 : v s w = 0 := by simp [v, ht]
    by_cases h : r = 0
    · subst h
      exact (move_band hc.injective (by simp [hv0])).trans (h0 w)
    · refine (move_of_notMem_band hc.injective fun p hp => ?_).trans ?_
      · rw [hc.injective hp, hv0]
        exact abs_pos.2 h
      · rw [collapse_of_forall hc.injective (hv s) fun p hp => .inr (by rw [hc.injective hp, hv0]),
          reopen_of_forall hc'.injective (hv s) fun p hp =>
            .inr (by rw [hc'.injective (hp.trans hr), hv0])]
  · exact move_band hc.injective (by simpa [v] using hr)

end DefectTQFT.RTDefect

end
