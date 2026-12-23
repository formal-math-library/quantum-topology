/-
The rounded motions between the regions, height by height.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.PlaneMove

/-!
# The rounded motion of the reference

Over an open bounded set of points and heights above the inside of the reference the two moves
are rounded: the composite is smooth there with positive Jacobian and injective at every height
and time, has the slices of the piecewise linear motion as its slices, and agrees with that
motion off the set and about the middles of the triangles.

## Main results

* `FieldTheoryResults.Orbifold.exists_regionMoves`: the rounded motion.
-/

open Set Filter Topology
open scoped ContDiff
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model

noncomputable section

namespace FieldTheoryResults.Orbifold

open FieldTheoryResults.Orbifold.Fan (IsFan hat move side)

variable {g : ℕ} {T T' T₁ T₂ : ℂ}

/-- The fans over the corners are convex in the apex, and open. -/
theorem exists_isFan_segment (hT : IsFan T corner (2 * g + 1))
    (hT' : IsFan T' corner (2 * g + 1)) :
    ∃ e > (0 : ℝ), ∀ s ∈ Icc (-e) (1 + e), IsFan ((1 - s) • T + s • T') corner (2 * g + 1) := by
  set O : Set ℝ := ⋂ j ∈ Finset.range (2 * g + 1 + 1),
    {s | |(corner j).re - ((1 - s) • T + s • T').re| < ((1 - s) • T + s • T').im - (corner j).im}
  have hO : IsOpen O :=
    isOpen_biInter_finset fun j _ => isOpen_lt (by fun_prop) (by fun_prop)
  have hsub : Icc (0 : ℝ) 1 ⊆ O := fun s hs => mem_iInter₂.2 fun j hj => by
    have hj' : j ≤ 2 * g + 1 := by simpa [Nat.lt_succ_iff] using hj
    have h := hT.below j hj'
    have h' := hT'.below j hj'
    rw [abs_lt] at h h'
    simp only [mem_ofPred_eq, abs_lt, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, smul_eq_mul]
    rcases hs.1.eq_or_lt with rfl | h0
    · constructor <;> linarith
    · have h1 : 0 ≤ 1 - s := by linarith [hs.2]
      constructor <;> nlinarith [mul_lt_mul_of_pos_left h'.1 h0, mul_lt_mul_of_pos_left h'.2 h0,
        mul_le_mul_of_nonneg_left h.1.le h1, mul_le_mul_of_nonneg_left h.2.le h1]
  obtain ⟨e, he, hsub'⟩ := isCompact_Icc.exists_cthickening_subset_open hO hsub
  refine ⟨e, he, fun s hs => ⟨hT.next, fun j hj => ?_⟩⟩
  have hmem : s ∈ O := hsub' (Metric.mem_cthickening_of_dist_le s (max 0 (min 1 s)) e _
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ (by
      rw [Real.dist_eq, abs_le]
      obtain ⟨h₁, h₂⟩ := hs
      rcases max_cases 0 (min 1 s) with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e'] <;>
        rcases min_cases 1 s with ⟨e'', _⟩ | ⟨e'', _⟩ <;>
        constructor <;> linarith))
  exact mem_iInter₂.1 hmem j (Finset.mem_range.2 (by omega))

/-- At the middle of a triangle of the reference: off the kinks on its own side, and strictly
under the fan on the other, whatever the apex of the first move. -/
theorem eventually_middle (h₀ : 1 + g ≤ g + 2) {J : Set ℝ} (hJ : IsCompact J) {P : ℝ → ℂ}
    (hP : Continuous P) (hF : ∀ s ∈ J, IsFan (P s) corner (2 * g + 1)) (x : RegionIndex g) :
    ∀ᶠ w in 𝓝 (regionPoint h₀ x stdSimplex.barycenter),
      if triUp x then
        ((∀ j ≤ 2 * g + 1, side (refTop g) corner j w ≠ 0) ∧
          hat (refTop g) corner (2 * g + 1) 0 w ≠ 0) ∧
        ∀ s ∈ J, hat (refTop g) corner (2 * g + 1) 0
          (refl g (move (refTop g) corner (2 * g + 1) (P s) 0 0 w)) < 0
      else hat (refTop g) corner (2 * g + 1) 0 w < 0 ∧
        (∀ j ≤ 2 * g + 1, side (refTop g) corner j (refl g w) ≠ 0) ∧
          hat (refTop g) corner (2 * g + 1) 0 (refl g w) ≠ 0 := by
  set q : stdSimplex ℝ (Fin 3) := stdSimplex.barycenter with hq
  set c := regionPoint h₀ x q with hc
  have hsum := sum_triOrder x q
  have hpos : ∀ l, 0 < q l := fun l => by
    show 0 < q.1 l
    simp [hq, stdSimplex.barycenter_apply]
  have hα := hpos (triOrder x 0)
  have hβ := hpos (triOrder x 1)
  have hγ := hpos (triOrder x 2)
  have ec : c = q (triOrder x 0) • (if triUp x then refTop g else refl g (refTop g)) +
      q (triOrder x 1) • corner (triPiece x) + q (triOrder x 2) • corner (triPiece x + 1) := by
    rw [hc, regionPoint_eq h₀ le_rfl (by omega), shift_one, zero_add, apexAt_ref_eq]
  have hS : IsFan (refTop g) corner (2 * g + 1) := isFan_refTop
  have hhat : Continuous fun w => hat (refTop g) corner (2 * g + 1) 0 w :=
    Fan.continuous_hat.comp (continuous_const.prodMk continuous_id)
  have hr : Continuous (refl g) := continuous_const.sub continuous_id
  -- off the kinks is an open condition
  have hkink : ∀ (f : ℂ → ℂ), Continuous f → (∀ j ≤ 2 * g + 1, side (refTop g) corner j (f c) ≠ 0) →
      hat (refTop g) corner (2 * g + 1) 0 (f c) ≠ 0 →
      ∀ᶠ w in 𝓝 c, (∀ j ≤ 2 * g + 1, side (refTop g) corner j (f w) ≠ 0) ∧
        hat (refTop g) corner (2 * g + 1) 0 (f w) ≠ 0 := fun f hf h1 h2 => by
    refine Eventually.and ((eventually_all_finite (finite_Iic (2 * g + 1))).2 fun j hj => ?_)
      ((hhat.comp hf).continuousAt.eventually_ne h2)
    exact ((Fan.continuous_side j).comp hf).continuousAt.eventually_ne (h1 j hj)
  have hi := triPiece_lt x
  cases hb : triUp x with
  | false =>
    simp only [hb, Bool.false_eq_true, if_false] at ec ⊢
    set j := 2 * g + 1 - (triPiece x + 1) with hj
    have hj' : j < 2 * g + 1 := by omega
    have e : refl g c = q (triOrder x 0) • refTop g + q (triOrder x 2) • corner j +
        q (triOrder x 1) • corner (j + 1) := by
      rw [ec, refl_triangle _ hi hsum, refl_refl]
    obtain ⟨k₁, k₂⟩ := hS.hat_triangle hj' (a := q (triOrder x 0)) hγ.le hβ.le (by linarith)
    have hlt : hat (refTop g) corner (2 * g + 1) 0 c < 0 := by
      rw [← refl_refl (g := g) c, e]
      exact (hat_refl_triangle hS hS hj' hα.le hγ.le hβ.le (by linarith)).2 hα
    exact (hhat.continuousAt.eventually_lt continuousAt_const hlt).and
      (hkink _ hr (fun l hl => e ▸ k₂ hγ hβ l hl) (by rw [e, k₁]; exact hα.ne'))
  | true =>
    simp only [hb, if_true] at ec ⊢
    obtain ⟨k₁, k₂⟩ := hS.hat_triangle hi (a := q (triOrder x 0)) hβ.le hγ.le hsum
    refine (hkink id continuous_id (fun l hl => ec ▸ k₂ hβ hγ l hl)
      (by rw [id, ec, k₁]; exact hα.ne')).and ?_
    refine hJ.eventually_forall_of_forall_eventually fun s hs => ?_
    refine ContinuousAt.eventually_lt (Continuous.continuousAt ?_) continuousAt_const ?_
    · exact hhat.comp (hr.comp (Fan.continuous_move continuous_const continuous_const
        continuous_fst (hP.comp continuous_snd)))
    · show hat (refTop g) corner (2 * g + 1) 0
        (refl g (move (refTop g) corner (2 * g + 1) (P s) 0 0 c)) < 0
      rw [ec, hS.move_triangle _ hi hα.le hβ.le hγ.le hsum]
      exact (hat_refl_triangle hS (hF s hs) hi hα.le hβ.le hγ.le hsum).2 hα

/-- **The first move of an inside point stays above the turned apex.** -/
theorem lt_im_move (h₀ : 1 + g ≤ g + 2) (hT : IsFan T corner (2 * g + 1)) {w : ℂ}
    (hw : w ∈ interior (regionSet h₀)) :
    w.im < (refTop g).im ∧ -(refTop g).im < (move (refTop g) corner (2 * g + 1) T 0 0 w).im := by
  have hb : ∀ z ∈ regionSet h₀, -(refTop g).im ≤ z.im ∧ z.im ≤ (refTop g).im := fun z hz => by
    obtain ⟨y, r, rfl⟩ := mem_iUnion.1 hz
    exact abs_le.1 (abs_im_regionPoint_le h₀ y r)
  have hlo : -(refTop g).im < w.im := by
    have h := interior_mono (t := {z : ℂ | -(refTop g).im ≤ z.im}) (fun z hz => (hb z hz).1) hw
    rwa [Complex.interior_setOfPred_le_im] at h
  refine ⟨?_, ?_⟩
  · have h := interior_mono (t := {z : ℂ | z.im ≤ (refTop g).im}) (fun z hz => (hb z hz).2) hw
    rwa [Complex.interior_setOfPred_im_le] at h
  obtain ⟨x, q, rfl⟩ := mem_iUnion.1 (interior_subset hw)
  obtain ⟨hα, hβ, hγ⟩ := triWeight_mem x q
  have hsum := sum_triOrder x q
  have hi := triPiece_lt x
  have hS : IsFan (refTop g) corner (2 * g + 1) := isFan_refTop
  have ec : regionPoint h₀ x q = q (triOrder x 0) • (if triUp x then refTop g else
      refl g (refTop g)) + q (triOrder x 1) • corner (triPiece x) +
      q (triOrder x 2) • corner (triPiece x + 1) := by
    rw [regionPoint_eq h₀ le_rfl (by omega), shift_one, zero_add, apexAt_ref_eq]
  cases hb' : triUp x with
  | false =>
    simp only [hb', Bool.false_eq_true, if_false] at ec
    have hnp : hat (refTop g) corner (2 * g + 1) 0 (regionPoint h₀ x q) ≤ 0 := by
      set j := 2 * g + 1 - (triPiece x + 1) with hj
      have hj' : j < 2 * g + 1 := by omega
      rw [← refl_refl (g := g) (regionPoint h₀ x q), ec, refl_triangle _ hi hsum, refl_refl]
      exact (hat_refl_triangle hS hS hj' hα hγ hβ (by linarith)).1
    rwa [move_of_hat_nonpos hnp]
  | true =>
    simp only [hb', if_true] at ec
    rw [ec, hS.move_triangle _ hi hα hβ hγ hsum]
    have h1 := (abs_le.1 (corner_bounds hi.le).2.2).1
    have h2 := (abs_le.1 (corner_bounds hi).2.2).1
    have h3 : -(1 / 100) ≤ T.im := by
      linarith [hT.depth_pos (j := 0) (Nat.zero_le _),
        (abs_le.1 (corner_bounds (g := g) (j := 0) (Nat.zero_le _)).2.2).1]
    have h4 : 1 / 100 < (refTop g).im := by
      simp only [refTop, apexAt, if_true]
      linarith [one_lt_peak (g + 2)]
    simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left h3 hα, mul_le_mul_of_nonneg_left h1 hβ,
      mul_le_mul_of_nonneg_left h2 hγ]

/-- **The rounded motion of the reference.** -/
theorem exists_regionMoves (h₀ : 1 + g ≤ g + 2) (h₁ : IsFan T₁ corner (2 * g + 1))
    (h₂ : IsFan T₂ corner (2 * g + 1)) {I : Set (ℂ × ℝ)} (hI : IsOpen I)
    (hIb : Bornology.IsBounded I) (hIin : ∀ r ∈ I, r.1 ∈ interior (regionSet h₀)) :
    ∃ H : ℂ × ℝ × ℝ → ℂ, Continuous H ∧ (∀ w z, H (w, z, 0) = w) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ w z, w ∈ regionSet h₀ → (w, z) ∉ I →
        H (w, z, s) = planeMap g (refTop g) ((1 - s) • refTop g + s • T₁) (refTop g)
          ((1 - s) • refTop g + s • T₂) w) ∧
      (∀ x, ∀ᶠ w in 𝓝 (regionPoint h₀ x stdSimplex.barycenter), ∀ z, ∀ s ∈ Icc (0 : ℝ) 1,
        H (w, z, s) = planeMap g (refTop g) ((1 - s) • refTop g + s • T₁) (refTop g)
          ((1 - s) • refTop g + s • T₂) w) ∧
      (∃ e > (0 : ℝ), ContDiffOn ℝ ∞ H {q | (q.1, q.2.1) ∈ I ∧ q.2.2 ∈ Ioo (-e) (1 + e)}) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ z,
        InjOn (fun w => H (w, z, s)) {w | (w, z) ∈ I} ∧
        (fun w => H (w, z, s)) '' {w | (w, z) ∈ I} =
          planeMap g (refTop g) ((1 - s) • refTop g + s • T₁) (refTop g)
            ((1 - s) • refTop g + s • T₂) '' {w | (w, z) ∈ I} ∧
        ∀ w, (w, z) ∈ I → 0 < (fderiv ℝ (fun w => H (w, z, s)) w).det := by
  have hS : IsFan (refTop g) corner (2 * g + 1) := isFan_refTop
  set P₁ : ℝ → ℂ := fun s => (1 - s) • refTop g + s • T₁ with hP₁
  set P₂ : ℝ → ℂ := fun s => (1 - s) • refTop g + s • T₂ with hP₂
  have hP₁' : ContDiff ℝ ∞ P₁ := by fun_prop
  have hP₂' : ContDiff ℝ ∞ P₂ := by fun_prop
  obtain ⟨e₁, he₁, hfan₁⟩ := exists_isFan_segment hS h₁
  obtain ⟨e₂, he₂, hfan₂⟩ := exists_isFan_segment hS h₂
  set e := min e₁ e₂
  have he : 0 < e := lt_min he₁ he₂
  set J := Icc (-e) (1 + e)
  have hJ : IsCompact J := isCompact_Icc
  have hJ₁ : ∀ s ∈ J, IsFan (P₁ s) corner (2 * g + 1) := fun s hs => hfan₁ s
    ⟨by linarith [hs.1, min_le_left e₁ e₂], by linarith [hs.2, min_le_left e₁ e₂]⟩
  have hJ₂ : ∀ s ∈ J, IsFan (P₂ s) corner (2 * g + 1) := fun s hs => hfan₂ s
    ⟨by linarith [hs.1, min_le_right e₁ e₂], by linarith [hs.2, min_le_right e₁ e₂]⟩
  have h01 : Icc (0 : ℝ) 1 ⊆ Ioo (-e) (1 + e) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hr : Continuous (refl g) := continuous_const.sub continuous_id
  -- closed discs about the middles
  choose r hr0 hball using fun x => Metric.nhds_basis_closedBall.eventually_iff.1
    (eventually_middle h₀ hJ hP₁'.continuous hJ₁ x)
  set M : Bool → Set ℂ := fun b => ⋃ x ∈ {x | triUp x = b},
    Metric.closedBall (regionPoint h₀ x stdSimplex.barycenter) (r x)
  have hM : ∀ b, IsCompact (M b) := fun b =>
    (toFinite _).isCompact_biUnion fun x _ => isCompact_closedBall _ _
  have hup : ∀ w ∈ M true, ((∀ j ≤ 2 * g + 1, side (refTop g) corner j w ≠ 0) ∧
      hat (refTop g) corner (2 * g + 1) 0 w ≠ 0) ∧ ∀ s ∈ J, hat (refTop g) corner (2 * g + 1) 0
        (refl g (move (refTop g) corner (2 * g + 1) (P₁ s) 0 0 w)) < 0 := fun w hw => by
    obtain ⟨x, hx, hwx⟩ := mem_iUnion₂.1 hw
    simpa [show triUp x = true from hx] using hball x hwx
  have hlow : ∀ w ∈ M false, hat (refTop g) corner (2 * g + 1) 0 w < 0 ∧
      (∀ j ≤ 2 * g + 1, side (refTop g) corner j (refl g w) ≠ 0) ∧
        hat (refTop g) corner (2 * g + 1) 0 (refl g w) ≠ 0 := fun w hw => by
    obtain ⟨x, hx, hwx⟩ := mem_iUnion₂.1 hw
    simpa [show triUp x = false from hx] using hball x hwx
  -- the first stage
  set U₁ : Set (ℂ × ℝ × ℝ) := {q | (q.1, q.2.1) ∈ I ∧ q.2.2 ∈ Ioo (-e) (1 + e)}
  have hU₁ : IsOpen U₁ :=
    (hI.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop))
  have hU₁b : Bornology.IsBounded U₁ :=
    (hIb.image_fst.prod (hIb.image_snd.prod (Metric.isBounded_Ioo (-e) (1 + e)))).subset
      fun q hq => ⟨⟨_, hq.1, rfl⟩, ⟨_, hq.1, rfl⟩, hq.2⟩
  obtain ⟨G₁, hG₁c, hG₁, hG₁id, hG₁s, hG₁J⟩ := hS.exists_smoothMove hP₁' hJ hJ₁ hU₁ hU₁b
    (fun q hq => (lt_im_move h₀ hS (hIin _ hq.1)).1) (hM true).isClosed
    (fun w hw => (hup w hw).1) ((hM false).prod hJ) (fun p hp => (hlow p.1 hp.1).1)
  -- the second stage
  set Φ : ℂ × ℝ × ℝ → ℂ × ℝ × ℝ := fun q => (refl g (G₁ q), q.2)
  have hΦc : Continuous Φ := (hr.comp hG₁c).prodMk continuous_snd
  have hinj₁ : InjOn Φ U₁ := fun q hq q' hq' e => by
    obtain ⟨e', e''⟩ := Prod.mk.inj e
    obtain ⟨w, z, s⟩ := q
    obtain ⟨w', z', s'⟩ := q'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e''
    have hw := (lt_im_move h₀ hS (hIin _ hq.1)).1.le
    have hw' := (lt_im_move h₀ hS (hIin _ hq'.1)).1.le
    have := (hG₁J s (Ioo_subset_Icc_self hq.2) z).1 hw hw' (by
      simpa [refl_refl] using congrArg (refl g) e')
    obtain rfl : w = w' := this
    rfl
  have hU₂ : IsOpen (Φ '' U₁) :=
    Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hU₁ hΦc.continuousOn hinj₁
  have hU₂b : Bornology.IsBounded (Φ '' U₁) :=
    (hU₁b.isCompact_closure.image hΦc).isBounded.subset (image_mono subset_closure)
  have hmove : ∀ s, Continuous (move (refTop g) corner (2 * g + 1) (P₁ s) 0 0) := fun s =>
    Fan.continuous_move continuous_const continuous_const continuous_id continuous_const
  obtain ⟨G₂, hG₂c, hG₂, hG₂id, hG₂s, hG₂J⟩ := hS.exists_smoothMove hP₂' hJ hJ₂ hU₂ hU₂b
    (fun q hq => by
      obtain ⟨⟨w, z, s⟩, hq', rfl⟩ := hq
      obtain ⟨w', hw', e'⟩ : G₁ (w, z, s) ∈
          move (refTop g) corner (2 * g + 1) (P₁ s) 0 0 '' {w | (w, z, s) ∈ U₁} :=
        (hG₁J s (Ioo_subset_Icc_self hq'.2) z).2.1 ▸ mem_image_of_mem _ hq'
      show (refl g (G₁ (w, z, s))).im < _
      rw [refl_im, ← e']
      linarith [(lt_im_move h₀ (hJ₁ s (Ioo_subset_Icc_self hq'.2)) (hIin _ hw'.1)).2])
    ((hM false).isClosed.preimage hr)
    (fun w hw => by simpa [refl_refl] using (hlow _ hw).2)
    (((hM true).prod hJ).image (f := fun p : ℂ × ℝ =>
      (refl g (move (refTop g) corner (2 * g + 1) (P₁ p.2) 0 0 p.1), p.2))
      ((hr.comp (Fan.continuous_move continuous_const continuous_const continuous_fst
        (hP₁'.continuous.comp continuous_snd))).prodMk continuous_snd))
    (fun p hp => by
      obtain ⟨⟨w, s⟩, ⟨hw, hs⟩, rfl⟩ := hp
      exact (hup w hw).2 s hs)
  refine ⟨fun q => refl g (G₂ (Φ q)), hr.comp (hG₂c.comp hΦc), fun w z => ?_,
    fun s hs w z hw hwI => ?_, fun x => ?_, ⟨e, he, ?_⟩, fun s hs z => ?_⟩
  · have h₁' : P₁ 0 = refTop g := by simp [hP₁]
    have h₂' : P₂ 0 = refTop g := by simp [hP₂]
    show refl g (G₂ (refl g (G₁ (w, z, 0)), z, 0)) = w
    rw [hG₂id _ h₂', hG₁id _ h₁', refl_refl]
  · have hsJ := Ioo_subset_Icc_self (h01 hs)
    have hn : ((w, z, s) : ℂ × ℝ × ℝ) ∉ U₁ := fun h => hwI h.1
    have hwT : w.im ≤ (refTop g).im := by
      obtain ⟨y, r, rfl⟩ := mem_iUnion.1 hw
      exact (abs_le.1 (abs_im_regionPoint_le h₀ y r)).2
    have e₁' := hG₁ (w, z, s) (Or.inl hn)
    have hn₂ : Φ (w, z, s) ∉ Φ '' U₁ := by
      rintro ⟨⟨w', z', s'⟩, hq', e'⟩
      obtain ⟨e', e''⟩ := Prod.mk.inj e'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e''
      have := (hG₁J s' hsJ z').1 (lt_im_move h₀ hS (hIin _ hq'.1)).1.le hwT
        (by simpa [refl_refl] using congrArg (refl g) e')
      exact hn (this ▸ hq')
    show refl g (G₂ (Φ (w, z, s))) = _
    rw [hG₂ _ (Or.inl hn₂)]
    simp only [Φ, e₁']
    rfl
  · filter_upwards [Metric.closedBall_mem_nhds (regionPoint h₀ x stdSimplex.barycenter) (hr0 x)]
      with w hw z s hs
    have hsJ := Ioo_subset_Icc_self (h01 hs)
    have hwM : w ∈ M (triUp x) := mem_iUnion₂.2 ⟨x, rfl, hw⟩
    show refl g (G₂ (refl g (G₁ (w, z, s)), z, s)) = _
    cases hb : triUp x with
    | false =>
      rw [hb] at hwM
      rw [hG₁ _ (Or.inr (Or.inr ⟨hwM, hsJ⟩))]
      have e' := move_of_hat_nonpos (T := P₁ s) (hlow w hwM).1.le
      rw [e', hG₂ _ (Or.inr (Or.inl (by simpa [refl_refl] using hwM)))]
      show refl g (move _ _ _ (P₂ s) 0 0 (refl g w)) =
        refl g (move _ _ _ (P₂ s) 0 0 (refl g (move _ _ _ (P₁ s) 0 0 w)))
      rw [e']
    | true =>
      rw [hb] at hwM
      rw [hG₁ _ (Or.inr (Or.inl hwM)), hG₂ _ (Or.inr (Or.inr ⟨(w, s), ⟨hwM, hsJ⟩, rfl⟩))]
      rfl
  · exact ((contDiff_const.sub contDiff_id).comp_contDiffOn
      (hG₂s.comp (((contDiff_const.sub contDiff_id).comp_contDiffOn hG₁s).prodMk
        contDiff_snd.contDiffOn) fun q hq => mem_image_of_mem Φ hq))
  have hsJ := Ioo_subset_Icc_self (h01 hs)
  have hslice₁ : {w | ((w, z, s) : ℂ × ℝ × ℝ) ∈ U₁} = {w | (w, z) ∈ I} := by
    ext w
    simp only [U₁, mem_ofPred_eq, and_iff_left (h01 hs)]
  have hslice₂ : {w | ((w, z, s) : ℂ × ℝ × ℝ) ∈ Φ '' U₁} =
      refl g '' ((fun w => G₁ (w, z, s)) '' {w | (w, z, s) ∈ U₁}) := by
    rw [image_image]
    ext y
    constructor
    · rintro ⟨⟨w, z', s'⟩, hq, e'⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg Prod.snd e')
      exact ⟨w, hq, congrArg Prod.fst e'⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(w, z, s), hw, rfl⟩
  obtain ⟨hi₁, him₁, hdet₁⟩ := hG₁J s hsJ z
  obtain ⟨hi₂, him₂, hdet₂⟩ := hG₂J s hsJ z
  have hU₂T : ∀ w, (w, z) ∈ I → (refl g (G₁ (w, z, s))).im ≤ (refTop g).im := fun w hw => by
    obtain ⟨w', hw', e'⟩ : G₁ (w, z, s) ∈
        move (refTop g) corner (2 * g + 1) (P₁ s) 0 0 '' {w | (w, z, s) ∈ U₁} :=
      him₁ ▸ mem_image_of_mem _ (show (w, z, s) ∈ U₁ from ⟨hw, h01 hs⟩)
    rw [refl_im, ← e']
    linarith [(lt_im_move h₀ (hJ₁ s hsJ) (hIin _ hw'.1)).2]
  refine ⟨fun w hw w' hw' e' => ?_, ?_, fun w hw => ?_⟩
  · refine hi₁ (lt_im_move h₀ hS (hIin _ hw)).1.le (lt_im_move h₀ hS (hIin _ hw')).1.le ?_
    have := hi₂ (hU₂T w hw) (hU₂T w' hw') (by simpa [refl_refl, Φ] using congrArg (refl g) e')
    simpa [refl_refl] using congrArg (refl g) this
  · calc (fun w => refl g (G₂ (Φ (w, z, s)))) '' {w | (w, z) ∈ I}
        = refl g '' ((fun y => G₂ (y, z, s)) '' {w | (w, z, s) ∈ Φ '' U₁}) := by
          rw [hslice₂, hslice₁, image_image, image_image, image_image]
      _ = _ := by
          rw [him₂, hslice₂, him₁, hslice₁, image_image, image_image, image_image]
          rfl
  · have hw₁ : ((w, z, s) : ℂ × ℝ × ℝ) ∈ U₁ := ⟨hw, h01 hs⟩
    have hw₂ := mem_image_of_mem Φ hw₁
    have hd₁ : DifferentiableAt ℝ (fun w => G₁ (w, z, s)) w :=
      DifferentiableAt.comp (f := fun w : ℂ => (w, z, s)) w
        ((hG₁s.contDiffAt (hU₁.mem_nhds hw₁)).differentiableAt (by simp)) (by fun_prop)
    have hd₂ : DifferentiableAt ℝ (fun y => G₂ (y, z, s)) (refl g (G₁ (w, z, s))) :=
      DifferentiableAt.comp (f := fun y : ℂ => (y, z, s)) (refl g (G₁ (w, z, s)))
        ((hG₂s.contDiffAt (hU₂.mem_nhds hw₂)).differentiableAt (by simp)) (by fun_prop)
    have hd : HasFDerivAt (fun w => refl g (G₂ (Φ (w, z, s))))
        ((fderiv ℝ (fun y => G₂ (y, z, s)) (refl g (G₁ (w, z, s)))).comp
          (fderiv ℝ (fun w => G₁ (w, z, s)) w)) w := by
      refine ((hd₂.hasFDerivAt.comp w (hd₁.hasFDerivAt.const_sub ((g : ℂ) + 1))).const_sub
        ((g : ℂ) + 1)).congr_fderiv ?_
      ext v
      simp
    rw [hd.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp]
    exact mul_pos (hdet₂ _ hw₂) (hdet₁ w hw₁)

end FieldTheoryResults.Orbifold

end
