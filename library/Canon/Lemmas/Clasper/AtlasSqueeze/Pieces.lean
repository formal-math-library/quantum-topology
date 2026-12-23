/-
The squeeze of a chart domain onto a small neighbourhood of the standard pieces.
-/
import Canon.Lemmas.Clasper.AtlasSqueeze.Planar
import Canon.Lemmas.Clasper.AtlasSqueeze.Radial

/-!
# The squeeze and the standard pieces

`Clasper.squeezePlane` combines the moves at the slots with the radial squeeze.  It fixes the
standard pieces, preserves the chart domains and carries them to within `4 η` of the standard
pieces, except beyond the far end of a band, where the chart of the constituent at the other end
takes over.
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace Clasper

/-- The squeeze of a chart domain: the moves at the slots, followed, away from the regions
`8/5 < x` of all slots, by the radial squeeze. -/
def squeezePlane (η : ℝ) (inner : Bool) (band : Fin 3 → Bool) (p : ℝ × ℂ) : ℝ × ℂ := by
  classical
  exact if ∃ k, 8 / 5 < (slotRotInv k p).2.re then squeezeSlots η band p
    else radialMove η inner (squeezeSlots η band p)

variable {η : ℝ} {inner : Bool} {band : Fin 3 → Bool}

/-- Beyond the abscissa `8/5` of a slot the squeeze is the move at that slot. -/
theorem squeezePlane_of_lt (hη : 0 < η) (hη' : η ≤ 1 / 200) {p : ℝ × ℂ} (hp : p ∈ nodeDomain)
    {k : Fin 3} (hk : 8 / 5 < (slotRotInv k p).2.re) :
    squeezePlane η inner band p = squeezeAt η band k p := by
  rw [squeezePlane, if_pos ⟨k, hk⟩, squeezeSlots_eq (k := k) hη hη' hp (by linarith)]

/-- Where all abscissas are at most `8/5` the squeeze ends with the radial squeeze. -/
theorem squeezePlane_of_le {p : ℝ × ℂ} (h : ∀ k, (slotRotInv k p).2.re ≤ 8 / 5) :
    squeezePlane η inner band p = radialMove η inner (squeezeSlots η band p) := by
  rw [squeezePlane, if_neg (by simpa using h)]

/-- The height is not changed. -/
theorem squeezePlane_fst (p : ℝ × ℂ) : (squeezePlane η inner band p).1 = p.1 := by
  have h : ∀ k q, (squeezeAt η band k q).1 = q.1 := fun k q => by
    show (slotMove η (band k) (slotRotInv k q)).1 = q.1
    rw [(slotMove_coords _ _).1]
    rfl
  unfold squeezePlane
  split <;> simp [radialMove, squeezeSlots, h]

/-- The square of the distance from the centre in the frame of a slot. -/
theorem normSq_eq_slot (k : Fin 3) (p : ℝ × ℂ) :
    Complex.normSq p.2 = (slotRotInv k p).2.re ^ 2 + (slotRotInv k p).2.im ^ 2 := by
  rw [Complex.normSq_eq_norm_sq, ← norm_slotRotInv_snd k p, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  ring

/-- A bound of the half width of the disc beyond the abscissa `3/2`. -/
theorem halfChord_le {x : ℝ} (hx : 3 / 2 ≤ x) : halfChord x ≤ 5 / 2 := by
  rw [halfChord, Real.sqrt_le_left (by norm_num)]
  nlinarith

/-- The square of the half width of the disc. -/
theorem halfChord_sq {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) :
    halfChord x ^ 2 = 841 / 100 - x ^ 2 ∧ 0 ≤ halfChord x :=
  ⟨Real.sq_sqrt (by nlinarith), Real.sqrt_nonneg _⟩

/-- After the move at a slot, at abscissas in `(31/20, 2]` the radial squeeze does nothing. -/
theorem radialMove_squeezeAt (hη : 0 < η) (hη' : η ≤ 1 / 200) {p : ℝ × ℂ} {k : Fin 3}
    (h1 : 31 / 20 < (slotRotInv k p).2.re) (h2 : (slotRotInv k p).2.re ≤ 2) :
    radialMove η inner (squeezeAt η band k p) = squeezeAt η band k p := by
  set x := (slotRotInv k p).2.re with hx
  obtain ⟨-, him, hre⟩ := slotMove_coords (η := η) (band k) (slotRotInv k p)
  have hre' : (slotMove η (band k) (slotRotInv k p)).2.re = x := by
    rw [hre, capAbove_of_le hη h2]
    simp [hx]
  have hb : |(slotMove η (band k) (slotRotInv k p)).2.im| ≤ halfChord x + 2 * η := by
    rw [him]
    refine (abs_sideMove_le_bound hη hη' h1.le _).trans ?_
    rw [sideBound_of_mem_disc hη hη' (by linarith) h2]
    linarith
  obtain ⟨hc, hc0⟩ := halfChord_sq (x := x) (by linarith) h2
  have hc1 := halfChord_le (x := x) (by linarith)
  refine radialMove_of_mem hη ?_ fun _ => ?_
  · rw [normSq_eq_slot k, slotRotInv_squeezeAt, hre', radialBound]
    nlinarith [abs_nonneg (slotMove η (band k) (slotRotInv k p)).2.im,
      sq_abs (slotMove η (band k) (slotRotInv k p)).2.im]
  · rw [normSq_eq_slot k, slotRotInv_squeezeAt, hre']
    nlinarith [sq_nonneg (slotMove η (band k) (slotRotInv k p)).2.im]

/-- Where all abscissas are at most `8/5`, they are after the squeeze. -/
theorem re_squeezePlane_le (hη : 0 < η) (hη' : η ≤ 1 / 200) {p : ℝ × ℂ} (hp : p ∈ nodeDomain)
    (h : ∀ k, (slotRotInv k p).2.re ≤ 8 / 5) (k : Fin 3) :
    (slotRotInv k (squeezePlane η inner band p)).2.re ≤ 8 / 5 := by
  rw [squeezePlane_of_le h]
  set w := squeezeSlots η band p
  have hw : (slotRotInv k w).2.re ≤ 8 / 5 :=
    re_squeezeSlots_le hη hη' hp (by norm_num) (by norm_num) h k
  rcases eq_or_ne w.2 0 with h0 | h0
  · simp [radialMove, slotRotInv, h0]
    norm_num
  obtain ⟨hR, -, hR', -⟩ := radialProfile_bounds hη hη' inner (Complex.normSq_pos.2 h0)
  rcases hR' with hR' | hR'
  · have hs : Real.sqrt (radialProfile η inner (Complex.normSq w.2) / Complex.normSq w.2) ≤ 1 :=
      Real.sqrt_le_one.2 ((div_le_one (Complex.normSq_pos.2 h0)).2 hR')
    have e : (slotRotInv k (radialMove η inner w)).2.re =
        Real.sqrt (radialProfile η inner (Complex.normSq w.2) / Complex.normSq w.2) *
          (slotRotInv k w).2.re := by
      simp [radialMove, slotRotInv]
      ring
    rw [e]
    nlinarith [Real.sqrt_nonneg (radialProfile η inner (Complex.normSq w.2) / Complex.normSq w.2)]
  · have h1 := normSq_radialMove (inner := inner) hη hη' h0
    rw [normSq_eq_slot k] at h1
    nlinarith [sq_nonneg (slotRotInv k (radialMove η inner w)).2.im]

/-- The squeeze is injective on the domain of a node. -/
theorem injOn_squeezePlane (hη : 0 < η) (hη' : η ≤ 1 / 200) :
    InjOn (squeezePlane η inner band) nodeDomain := by
  have hlow : ∀ p ∈ nodeDomain, (∀ k, (slotRotInv k p).2.re ≤ 8 / 5) →
      ∀ k, (slotRotInv k (squeezePlane η inner band p)).2.re ≤ 8 / 5 :=
    fun p hp h k => re_squeezePlane_le hη hη' hp h k
  intro p hp q hq h
  have hiff : ∀ {p : ℝ × ℂ}, p ∈ nodeDomain → ∀ {k : Fin 3}, 8 / 5 < (slotRotInv k p).2.re →
      8 / 5 < (slotRotInv k (squeezePlane η inner band p)).2.re := fun {p} hp {k} hk => by
    rw [squeezePlane_of_lt hη hη' hp hk, slotRotInv_squeezeAt]
    exact (lt_re_slotMove_iff hη _ _ (by norm_num)).2 hk
  by_cases hp1 : ∃ k, 8 / 5 < (slotRotInv k p).2.re
  · by_cases hq1 : ∃ k, 8 / 5 < (slotRotInv k q).2.re
    · rw [squeezePlane, squeezePlane, if_pos hp1, if_pos hq1] at h
      exact squeezeSlots_injective hη hη' h
    · obtain ⟨k, hk⟩ := hp1
      have h1 := hiff hp hk
      rw [h] at h1
      exact absurd h1 (not_lt.2 (hlow q hq (by simpa using hq1) k))
  · by_cases hq1 : ∃ k, 8 / 5 < (slotRotInv k q).2.re
    · obtain ⟨k, hk⟩ := hq1
      have h1 := hiff hq hk
      rw [← h] at h1
      exact absurd h1 (not_lt.2 (hlow p hp (by simpa using hp1) k))
    · rw [squeezePlane, squeezePlane, if_neg hp1, if_neg hq1] at h
      exact squeezeSlots_injective hη hη' (radialMove_injective hη hη' h)

/-- The squeeze is smooth with positive Jacobian on the domain of a node, off the axis if the
inner threshold is present. -/
theorem smoothPosAt_squeezePlane (hη : 0 < η) (hη' : η ≤ 1 / 200) {p : ℝ × ℂ}
    (hp : p ∈ nodeDomain) (h0 : inner = true → p.2 ≠ 0) :
    SmoothPosAt (squeezePlane η inner band) p := by
  have hc : ∀ k, Continuous fun q => (slotRotInv k q).2.re := fun k =>
    Complex.continuous_re.comp (continuous_const.mul continuous_snd)
  by_cases hz : ∃ k, 8 / 5 < (slotRotInv k p).2.re
  · obtain ⟨k, hk⟩ := hz
    refine (smoothPosAt_squeezeSlots (band := band) hη hη' p).congr ?_
    filter_upwards [(hc k).continuousAt.eventually_mem (Ioi_mem_nhds hk)] with q hq
    rw [squeezePlane, if_pos ⟨k, hq⟩]
  · simp only [not_exists, not_lt] at hz
    have h1 : (inner = true → (squeezeSlots η band p).2 ≠ 0) := fun hi => by
      by_cases hj : ∃ j, 3 / 2 < (slotRotInv j p).2.re
      · obtain ⟨j, hj⟩ := hj
        rw [squeezeSlots_eq hη hη' hp hj]
        intro e
        have h2 : 3 / 2 < (slotRotInv j (squeezeAt η band j p)).2.re := by
          rw [slotRotInv_squeezeAt]
          exact (lt_re_slotMove_iff hη _ _ (by norm_num)).2 hj
        simp [slotRotInv, e] at h2
        linarith
      · rw [squeezeSlots_of_re_le hη (by simpa using hj)]
        exact h0 hi
    refine (SmoothPosAt.comp (G := radialMove η inner) (smoothPosAt_radialMove hη hη' h1)
      (smoothPosAt_squeezeSlots (band := band) hη hη' p)).congr ?_
    have hall : ∀ᶠ q in 𝓝 p, ∀ k, (slotRotInv k q).2.re < 2 :=
      Filter.eventually_all.2 fun k =>
        (hc k).continuousAt.eventually_mem (Iio_mem_nhds ((hz k).trans_lt (by norm_num)))
    filter_upwards [hall, isOpen_nodeDomain.mem_nhds hp] with q hq hqn
    by_cases h : ∃ k, 8 / 5 < (slotRotInv k q).2.re
    · obtain ⟨k, hk⟩ := h
      rw [squeezePlane, if_pos ⟨k, hk⟩, Function.comp_apply,
        squeezeSlots_eq (k := k) hη hη' hqn (by linarith),
        radialMove_squeezeAt hη hη' (by linarith) (hq k).le]
    · rw [squeezePlane, if_neg h, Function.comp_apply]

/-- The squeeze fixes the standard disc, off the open disc of radius `1/2` if the inner threshold
is present, and the bands at the marked slots. -/
theorem squeezePlane_of_mem_piece (hη : 0 < η) (hη' : η ≤ 1 / 200) {p : ℝ × ℂ}
    (hp : (p ∈ stdDisc ∧ (inner = true → 1 / 2 ≤ ‖p.2‖)) ∨
      ∃ k, band k = true ∧ slotRotInv k p ∈ stdBand) :
    squeezePlane η inner band p = p := by
  rcases hp with ⟨⟨h1, h2, h3⟩, hi⟩ | ⟨k, hb, h1, h2, h3, h4⟩
  · have hn : p ∈ nodeDomain := Or.inl ⟨by rw [h1]; simp, lt_of_le_of_lt h2 (by norm_num)⟩
    have hW : squeezeSlots η band p = p := by
      by_cases hj : ∃ j, 3 / 2 < (slotRotInv j p).2.re
      · obtain ⟨j, hj⟩ := hj
        have hx : (slotRotInv j p).2.re ≤ 2 := h3 j
        obtain ⟨a1, a2, a3⟩ := slotMove_coords (η := η) (band j) (slotRotInv j p)
        rw [squeezeSlots_eq hη hη' hn hj, squeezeAt, slotRot_eq_iff]
        refine prod_complex_ext a1 ?_ ?_
        · rw [a3, capAbove_of_le hη hx]
          simp
        · rw [a2, sideMove_of_abs_le hη]
          rw [sideBound_of_mem_disc hη hη' (by linarith) hx]
          have h5 : |(slotRotInv j p).2.im| ≤ halfChord (slotRotInv j p).2.re := by
            refine Real.abs_le_sqrt ?_
            have h6 : Complex.normSq p.2 ≤ (29 / 10) ^ 2 := by
              rw [Complex.normSq_eq_norm_sq]
              exact pow_le_pow_left₀ (norm_nonneg _) h2 2
            rw [normSq_eq_slot j] at h6
            linarith
          linarith
      · exact squeezeSlots_of_re_le hη (by simpa using hj)
    have h6 : Complex.normSq p.2 ≤ (29 / 10) ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) h2 2
    have hR : radialMove η inner p = p := by
      refine radialMove_of_mem hη (by rw [radialBound]; linarith) fun hin => ?_
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [hi hin]
    unfold squeezePlane
    split <;> simp [hW, hR]
  · have hn : p ∈ nodeDomain := Or.inr (mem_iUnion.2 ⟨k, (mem_slotRot_image k).2
      ⟨by rw [h1]; simp, by linarith, by linarith, lt_of_le_of_lt h4 (by norm_num)⟩⟩)
    obtain ⟨a1, a2, a3⟩ := slotMove_coords (η := η) (band k) (slotRotInv k p)
    rw [squeezePlane_of_lt hη hη' hn (k := k) (by linarith), squeezeAt, slotRot_eq_iff]
    refine prod_complex_ext a1 ?_ ?_
    · rw [a3, hb]
      simp
    · rw [a2, sideMove_of_abs_le hη (h4.trans (sideBound_of_mem_band hη hη' h2 h3).1.le)]

/-- Without the inner threshold the squeeze fixes the points over the open disc of radius
`1/2`. -/
theorem squeezePlane_of_norm_lt (hη : 0 < η) (hη' : η ≤ 1 / 200) (hi : inner = false)
    {p : ℝ × ℂ} (h : ‖p.2‖ < 1 / 2) : squeezePlane η inner band p = p := by
  have h1 : ∀ k, (slotRotInv k p).2.re ≤ 1 / 2 := fun k =>
    (Complex.re_le_norm _).trans ((norm_slotRotInv_snd k p).le.trans h.le)
  rw [squeezePlane_of_le fun k => (h1 k).trans (by norm_num),
    squeezeSlots_of_re_le hη fun k => (h1 k).trans (by norm_num)]
  refine radialMove_of_mem hη ?_ (by simp [hi])
  rw [Complex.normSq_eq_norm_sq, radialBound]
  nlinarith [norm_nonneg p.2]

/-- The squeeze preserves the chart domains. -/
theorem squeezePlane_mem (hη : 0 < η) (hη' : η ≤ 1 / 200) {p : ℝ × ℂ} (hp : p ∈ nodeDomain) :
    squeezePlane η inner band p ∈ nodeDomain ∧
      (p ∈ diskLeafDomain → squeezePlane η inner band p ∈ diskLeafDomain) ∧
      (inner = true → 2 / 5 < ‖p.2‖ → 2 / 5 < ‖(squeezePlane η inner band p).2‖) := by
  by_cases hz : ∃ k, 8 / 5 < (slotRotInv k p).2.re
  · obtain ⟨k, hk⟩ := hz
    rw [squeezePlane_of_lt hη hη' hp hk]
    obtain ⟨hn, hle⟩ := squeezeAt_mem (band := band) (k := k) hη hη' hp
    refine ⟨hn, fun hd => ?_, fun _ _ => ?_⟩
    · rcases hd with hd | hd
      · refine Or.inl ⟨?_, hle.trans_lt hd.2⟩
        show |(slotMove η (band k) (slotRotInv k p)).1| < 1
        rw [(slotMove_coords _ _).1]
        exact hd.1
      · have h0 : slotRotInv 0 p = p := by simp [slotRotInv, slotDir_zero]
        rcases eq_or_ne k 0 with rfl | hne
        · refine Or.inr ?_
          rw [squeezeAt, slotRot_zero, h0]
          exact (slotMove_shrink hη hη' _ _).2 hd
        · have h1 := re_slotRotInv_le hne p
          rw [h0] at h1
          obtain ⟨ht, h2, -, h4⟩ := hd
          have h5 : Real.sqrt 3 ≤ 7 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          have h6 : p.2.re < 13 / 20 := by nlinarith [abs_nonneg p.2.im]
          have h7 : ‖p.2‖ < 3 := by
            have h8 : Complex.normSq p.2 < 9 := by
              rw [Complex.normSq_apply]
              nlinarith [abs_nonneg p.2.im, sq_abs p.2.im]
            rw [Complex.normSq_eq_norm_sq] at h8
            nlinarith [norm_nonneg p.2]
          refine Or.inl ⟨?_, hle.trans_lt h7⟩
          show |(slotMove η (band k) (slotRotInv k p)).1| < 1
          rw [(slotMove_coords _ _).1]
          exact ht
    · have h2 : 8 / 5 < (slotRotInv k (squeezeAt η band k p)).2.re := by
        rw [slotRotInv_squeezeAt]
        exact (lt_re_slotMove_iff hη _ _ (by norm_num)).2 hk
      have h3 := (Complex.re_le_norm _).trans (norm_slotRotInv_snd k (squeezeAt η band k p)).le
      linarith
  · simp only [not_exists, not_lt] at hz
    have hlt : ‖p.2‖ < 3 := by
      rcases hp with hp | hp
      · exact hp.2
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
        obtain ⟨-, h2, -, h4⟩ := (mem_slotRot_image i).1 hi
        have h5 : Complex.normSq p.2 < 9 := by
          rw [normSq_eq_slot i]
          nlinarith [hz i, abs_nonneg (slotRotInv i p).2.im, sq_abs (slotRotInv i p).2.im]
        rw [Complex.normSq_eq_norm_sq] at h5
        nlinarith [norm_nonneg p.2]
    have hh : |p.1| < 1 := by
      rcases hp with hp | hp
      · exact hp.1
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
        exact ((mem_slotRot_image i).1 hi).1
    have hfst : (squeezePlane η inner band p).1 = p.1 := squeezePlane_fst p
    have key : ‖(squeezePlane η inner band p).2‖ < 3 := by
      rw [squeezePlane_of_le hz]
      rcases eq_or_ne (squeezeSlots η band p).2 0 with h0 | h0
      · simp [radialMove, h0]
      · obtain ⟨-, hb, -, -⟩ := radialProfile_bounds hη hη' inner (Complex.normSq_pos.2 h0)
        have h1 := normSq_radialMove (inner := inner) hη hη' h0
        rw [Complex.normSq_eq_norm_sq] at h1
        rw [radialBound] at hb
        nlinarith [norm_nonneg (radialMove η inner (squeezeSlots η band p)).2]
    refine ⟨Or.inl ⟨by rwa [hfst], key⟩, fun _ => Or.inl ⟨by rwa [hfst], key⟩, fun hi hne => ?_⟩
    rw [squeezePlane_of_le hz]
    have h0 : (squeezeSlots η band p).2 ≠ 0 := by
      by_cases hj : ∃ j, 3 / 2 < (slotRotInv j p).2.re
      · obtain ⟨j, hj⟩ := hj
        rw [squeezeSlots_eq hη hη' hp hj]
        intro e
        have h2 : 3 / 2 < (slotRotInv j (squeezeAt η band j p)).2.re := by
          rw [slotRotInv_squeezeAt]
          exact (lt_re_slotMove_iff hη _ _ (by norm_num)).2 hj
        simp [slotRotInv, e] at h2
        linarith
      · rw [squeezeSlots_of_re_le hη (by simpa using hj)]
        intro e
        simp [e] at hne
        linarith
    obtain ⟨-, -, -, hlow⟩ := radialProfile_bounds hη hη' inner (Complex.normSq_pos.2 h0)
    have h1 := normSq_radialMove (inner := inner) hη hη' h0
    rw [Complex.normSq_eq_norm_sq] at h1
    have h7 := hlow hi
    nlinarith [norm_nonneg (radialMove η inner (squeezeSlots η band p)).2]

/-- A point near the part `3/2 ≤ x ≤ 2` of the disc at a slot. -/
theorem exists_mem_stdDisc_near (hη : 0 < η) (k : Fin 3) {u : ℂ} (h1 : 3 / 2 ≤ u.re)
    (h2 : u.re ≤ 2) (h3 : |u.im| ≤ halfChord u.re + 2 * η) :
    ∃ z ∈ stdDisc, 1 / 2 ≤ ‖z.2‖ ∧ ‖slotDir k * u - z.2‖ ≤ 2 * η := by
  obtain ⟨hc, hc0⟩ := halfChord_sq (x := u.re) (by linarith) h2
  set y : ℝ := max (-halfChord u.re) (min (halfChord u.re) u.im) with hy
  have hy1 : |y| ≤ halfChord u.re :=
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hy2 : |u.im - y| ≤ 2 * η := by
    rw [abs_le] at h3 ⊢
    rcases le_total (halfChord u.re) u.im with h | h
    · rw [hy, min_eq_left h, max_eq_right (by linarith)]
      constructor <;> linarith
    · rw [hy, min_eq_right h]
      rcases le_total (-halfChord u.re) u.im with h' | h'
      · rw [max_eq_right h', sub_self]
        constructor <;> linarith
      · rw [max_eq_left h']
        constructor <;> linarith
  let v : ℂ := ⟨u.re, y⟩
  have hv : ‖v‖ ^ 2 ≤ (29 / 10) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    show u.re * u.re + y * y ≤ _
    nlinarith [sq_abs y, abs_nonneg y]
  refine ⟨slotRot k ((0 : ℝ), v), ⟨rfl, ?_, fun j => ?_⟩, ?_, ?_⟩
  · show ‖slotDir k * v‖ ≤ 29 / 10
    rw [norm_mul, norm_slotDir, one_mul]
    exact (abs_le_of_sq_le_sq' hv (by norm_num)).2
  · show (slotRotInv j (slotRot k ((0 : ℝ), v))).2.re ≤ 2
    rcases eq_or_ne j k with rfl | hne
    · rw [slotRotInv_slotRot]
      exact h2
    · have h4 := re_slotRotInv_le hne (slotRot k ((0 : ℝ), v))
      rw [slotRotInv_slotRot] at h4
      have h5 := sqrt_three_mul_lt (z := v) (by nlinarith [norm_nonneg v]) h1
      show _ ≤ _
      simp only at h4
      linarith
  · show 1 / 2 ≤ ‖slotDir k * v‖
    rw [norm_mul, norm_slotDir, one_mul]
    exact le_trans (by linarith) (Complex.re_le_norm v)
  · show ‖slotDir k * u - slotDir k * v‖ ≤ 2 * η
    rw [← mul_sub, norm_mul, norm_slotDir, one_mul]
    have e : u - v = ((u.im - y : ℝ) : ℂ) * Complex.I := Complex.ext (by simp [v]) (by simp [v])
    rwa [e, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]

/-- The squeezed domain lies near the standard pieces, or beyond the far end of a band, near
the disc of the constituent at the other end. -/
theorem squeezePlane_near (hη : 0 < η) (hη' : η ≤ 1 / 200) {p : ℝ × ℂ} (hp : p ∈ nodeDomain)
    (hband : ‖p.2‖ < 3 ∨ ∃ k, band k = true ∧ slotRotInv k p ∈ stdStrip)
    (hne : inner = true → p.2 ≠ 0) :
    (∃ z : ℝ × ℂ, z.1 = 0 ∧ ((z ∈ stdDisc ∧ (inner = true → 1 / 2 ≤ ‖z.2‖)) ∨
        ∃ k, band k = true ∧ slotRotInv k z ∈ stdBand) ∧
        ‖(squeezePlane η inner band p).2 - z.2‖ ≤ 4 * η) ∨
      ∃ k, band k = true ∧ slotRotInv k (squeezePlane η inner band p) ∈ stdOverlap ∧
        16 / 5 < (slotRotInv k (squeezePlane η inner band p)).2.re ∧
        |(slotRotInv k (squeezePlane η inner band p)).2.im| ≤
          halfChord (26 / 5 - (slotRotInv k (squeezePlane η inner band p)).2.re) + 2 * η := by
  by_cases hz : ∃ k, 8 / 5 < (slotRotInv k p).2.re
  · obtain ⟨k, hk⟩ := hz
    rw [squeezePlane_of_lt hη hη' hp hk]
    obtain ⟨a1, a2, a3⟩ := slotMove_coords (η := η) (band k) (slotRotInv k p)
    set x := (slotRotInv k p).2.re with hx
    set u := (slotMove η (band k) (slotRotInv k p)).2 with hu
    have him : |u.im| ≤ sideBound η x + η := by
      rw [a2]
      exact abs_sideMove_le_bound hη hη' (by linarith) _
    have heq : (squeezeAt η band k p).2 = slotDir k * u := rfl
    rcases le_or_gt x 2 with hx2 | hx2
    · left
      have hre : u.re = x := by
        rw [a3, capAbove_of_le hη hx2]
        simp [hx]
      obtain ⟨z, hz1, hz2, hz3⟩ := exists_mem_stdDisc_near hη k (u := u) (by linarith)
        (by linarith) (by
          rw [hre]
          rw [sideBound_of_mem_disc hη hη' (by linarith) hx2] at him
          linarith)
      exact ⟨z, hz1.1, Or.inl ⟨hz1, fun _ => hz2⟩, by rw [heq]; linarith⟩
    · cases hb : band k
      · left
        have hx3 : x < 3 := by
          have hd : ‖p.2‖ < 3 := by
            rcases hband with h | ⟨j, hj, hjs⟩
            · exact h
            · rcases eq_or_ne j k with rfl | hne
              · rw [hj] at hb
                exact absurd hb (by simp)
              · exfalso
                have h1 := re_slotRotInv_le hne.symm p
                have h5 : Real.sqrt 3 ≤ 7 / 4 := by
                  rw [Real.sqrt_le_left (by norm_num)]; norm_num
                nlinarith [abs_nonneg (slotRotInv j p).2.im, hjs.2.1, hjs.2.2.2]
          exact lt_of_le_of_lt ((Complex.re_le_norm _).trans (norm_slotRotInv_snd k p).le) hd
        have hre : 2 ≤ u.re ∧ u.re ≤ 2 + η := by
          rw [a3, hb]
          simp only [Bool.false_eq_true, if_false]
          exact ⟨(lt_capAbove hη hx2).le, capAbove_le hη⟩
        have hg := (sideBound_of_mem_band hη hη' hx2.le (by linarith)).2
        obtain ⟨z, hz1, hz2, hz3⟩ := exists_mem_stdDisc_near hη k (u := ⟨2, u.im⟩)
          (show (3 / 2 : ℝ) ≤ 2 by norm_num) le_rfl (by
            show |u.im| ≤ halfChord 2 + 2 * η
            have h6 : halfChord 2 = 21 / 10 := by
              rw [halfChord, show (841 / 100 - 2 ^ 2 : ℝ) = (21 / 10) ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num)]
            linarith)
        refine ⟨z, hz1.1, Or.inl ⟨hz1, fun _ => hz2⟩, ?_⟩
        rw [heq]
        calc ‖slotDir k * u - z.2‖ ≤
              ‖slotDir k * u - slotDir k * (⟨2, u.im⟩ : ℂ)‖ +
                ‖slotDir k * (⟨2, u.im⟩ : ℂ) - z.2‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ η + 2 * η := by
            refine add_le_add ?_ hz3
            rw [← mul_sub, norm_mul, norm_slotDir, one_mul]
            have e : u - (⟨2, u.im⟩ : ℂ) = ((u.re - 2 : ℝ) : ℂ) :=
              Complex.ext (by simp) (by simp)
            rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
            exact ⟨by linarith, by linarith⟩
          _ ≤ 4 * η := by linarith
      · rcases le_or_gt x (16 / 5) with hx3 | hx3
        · left
          have hre : u.re = x := by rw [a3, hb]; simp [hx]
          have hg := (sideBound_of_mem_band hη hη' hx2.le hx3).2
          set y : ℝ := max (-(21 / 10)) (min (21 / 10) u.im) with hy
          have hy1 : |y| ≤ 21 / 10 :=
            abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
          refine ⟨slotRot k ((0 : ℝ), ⟨x, y⟩), rfl, Or.inr ⟨k, hb, ?_⟩, ?_⟩
          · rw [slotRotInv_slotRot]
            exact ⟨rfl, hx2.le, hx3, hy1⟩
          · rw [heq]
            show ‖slotDir k * u - slotDir k * (⟨x, y⟩ : ℂ)‖ ≤ 4 * η
            rw [← mul_sub, norm_mul, norm_slotDir, one_mul]
            have e : u - (⟨x, y⟩ : ℂ) = ((u.im - y : ℝ) : ℂ) * Complex.I :=
              Complex.ext (by simp [hre]) (by simp)
            rw [e, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
            rw [abs_le] at him ⊢
            rcases le_total (21 / 10) u.im with h | h
            · rw [hy, min_eq_left h, max_eq_right (by norm_num)]
              constructor <;> linarith
            · rw [hy, min_eq_right h]
              rcases le_total (-(21 / 10)) u.im with h' | h'
              · rw [max_eq_right h', sub_self]
                constructor <;> linarith
              · rw [max_eq_left h']
                constructor <;> linarith
        · right
          refine ⟨k, hb, ?_⟩
          rw [slotRotInv_squeezeAt]
          have hre : u.re = x := by rw [a3, hb]; simp [hx]
          rw [← hu, hre]
          have hs : slotRotInv k p ∈ stdStrip := by
            rcases mem_disc_or_strip_of_lt_re hp (show 3 / 2 < (slotRotInv k p).2.re by
              linarith) with h | h
            · exfalso
              have := (Complex.re_le_norm _).trans (norm_slotRotInv_snd k p).le
              linarith
            · exact h
          obtain ⟨t1, t2, t3, t4⟩ := hs
          have hg : sideBound η x = halfChord (26 / 5 - x) + η := by
            rw [← sideBound_flip, sideBound_of_mem_disc hη hη' (by linarith) (by linarith)]
          refine ⟨⟨by rw [a1]; exact t1, ?_, ?_, ?_⟩, hx3, by linarith⟩
          · show 17 / 10 < u.re
            linarith
          · show u.re < 7 / 2
            linarith
          · show |u.im| < 11 / 5
            rw [a2]
            exact (abs_sideMove_le hη hη' _ _).trans_lt t4
  · left
    simp only [not_exists, not_lt] at hz
    rw [squeezePlane_of_le hz]
    set w := squeezeSlots η band p with hw
    have hwk : ∀ k, (slotRotInv k w).2.re ≤ 8 / 5 :=
      re_squeezeSlots_le hη hη' hp (by norm_num) (by norm_num) hz
    rcases eq_or_ne w.2 0 with h0 | h0
    · refine ⟨((0 : ℝ), (0 : ℂ)), rfl, Or.inl ⟨zero_mem_stdDisc, fun hi => ?_⟩, ?_⟩
      · exfalso
        refine hne hi ?_
        by_cases hj : ∃ j, 3 / 2 < (slotRotInv j p).2.re
        · obtain ⟨j, hj⟩ := hj
          rw [hw, squeezeSlots_eq hη hη' hp hj] at h0
          have h2 : 3 / 2 < (slotRotInv j (squeezeAt η band j p)).2.re := by
            rw [slotRotInv_squeezeAt]
            exact (lt_re_slotMove_iff hη _ _ (by norm_num)).2 hj
          simp [slotRotInv, h0] at h2
          linarith
        · rwa [hw, squeezeSlots_of_re_le hη (by simpa using hj)] at h0
      · simp [radialMove, h0]
        linarith
    obtain ⟨hR0, hR1, hR2, hR3⟩ := radialProfile_bounds hη hη' inner (Complex.normSq_pos.2 h0)
    have h1 := normSq_radialMove (inner := inner) hη hη' h0
    set v := (radialMove η inner w).2 with hv
    rw [Complex.normSq_eq_norm_sq] at h1
    have hvpos : 0 < ‖v‖ := by nlinarith [norm_nonneg v]
    have hvk : ∀ k, (slotRotInv k (radialMove η inner w)).2.re ≤ 2 := fun k => by
      rcases hR2 with h | h
      · have hs : Real.sqrt (radialProfile η inner (Complex.normSq w.2) / Complex.normSq w.2) ≤ 1 :=
          Real.sqrt_le_one.2 ((div_le_one (Complex.normSq_pos.2 h0)).2 h)
        have e : (slotRotInv k (radialMove η inner w)).2.re =
            Real.sqrt (radialProfile η inner (Complex.normSq w.2) / Complex.normSq w.2) *
              (slotRotInv k w).2.re := by
          simp [radialMove, slotRotInv]
          ring
        rw [e]
        nlinarith [hwk k,
          Real.sqrt_nonneg (radialProfile η inner (Complex.normSq w.2) / Complex.normSq w.2)]
      · have h2 := (Complex.re_le_norm _).trans
          (norm_slotRotInv_snd k (radialMove η inner w)).le
        rw [← hv] at h2
        nlinarith
    set r : ℝ := max (if inner then 1 / 2 else 0) (min (29 / 10) ‖v‖) with hr
    have hr0 : 0 ≤ r ∧ r ≤ 29 / 10 ∧ (inner = true → 1 / 2 ≤ r) ∧ |‖v‖ - r| ≤ 4 * η ∧
        (r ≤ ‖v‖ ∨ r ≤ 1 / 2) := by
      rw [radialBound] at hR1
      cases inner <;> simp only [Bool.false_eq_true, if_false, if_true] at hr hR3 ⊢
      · have : r = min (29 / 10) ‖v‖ := by rw [hr, max_eq_right (le_min (by norm_num) hvpos.le)]
        rcases le_total (29 / 10) ‖v‖ with h | h
        · rw [this, min_eq_left h]
          refine ⟨by norm_num, le_rfl, by simp, ?_, Or.inl h⟩
          rw [abs_le]
          constructor <;> nlinarith
        · rw [this, min_eq_right h, sub_self, abs_zero]
          exact ⟨hvpos.le, h, by simp, by linarith, Or.inl le_rfl⟩
      · rcases le_total (29 / 10) ‖v‖ with h | h
        · rw [hr, min_eq_left h, max_eq_right (by norm_num)]
          refine ⟨by norm_num, le_rfl, fun _ => by norm_num, ?_, Or.inl h⟩
          rw [abs_le]
          constructor <;> nlinarith
        · rw [hr, min_eq_right h]
          rcases le_total (1 / 2) ‖v‖ with h' | h'
          · rw [max_eq_right h', sub_self, abs_zero]
            exact ⟨hvpos.le, h, fun _ => h', by linarith, Or.inl le_rfl⟩
          · rw [max_eq_left h']
            refine ⟨by norm_num, by norm_num, fun _ => le_rfl, ?_, Or.inr le_rfl⟩
            have := hR3 trivial
            rw [abs_le]
            constructor <;> nlinarith
    obtain ⟨r0, r1, r2, r3, r4⟩ := hr0
    refine ⟨((0 : ℝ), (r / ‖v‖) • v), rfl, Or.inl ⟨⟨rfl, ?_, fun k => ?_⟩, fun hi => ?_⟩, ?_⟩
    · show ‖(r / ‖v‖) • v‖ ≤ 29 / 10
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg r0 hvpos.le), div_mul_cancel₀ _ hvpos.ne']
      exact r1
    · rcases r4 with h | h
      · have e : ((starRingEnd ℂ) (slotDir k) * ((r / ‖v‖) • v)).re =
            r / ‖v‖ * (slotRotInv k (radialMove η inner w)).2.re := by
          simp [hv, slotRotInv, mul_left_comm]
        rw [e]
        have h5 : r / ‖v‖ ≤ 1 := (div_le_one hvpos).2 h
        nlinarith [hvk k, div_nonneg r0 hvpos.le]
      · refine ((Complex.re_le_norm _).trans ?_).trans (by norm_num : (1 / 2 : ℝ) ≤ 2)
        rw [norm_mul, RCLike.norm_conj, norm_slotDir, one_mul, norm_smul,
          Real.norm_of_nonneg (div_nonneg r0 hvpos.le), div_mul_cancel₀ _ hvpos.ne']
        exact h
    · show 1 / 2 ≤ ‖(r / ‖v‖) • v‖
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg r0 hvpos.le), div_mul_cancel₀ _ hvpos.ne']
      exact r2 hi
    · show ‖v - (r / ‖v‖) • v‖ ≤ 4 * η
      rw [← one_smul ℝ v, smul_smul, ← sub_smul, one_smul, mul_one, norm_smul, Real.norm_eq_abs]
      calc |1 - r / ‖v‖| * ‖v‖ = |(1 - r / ‖v‖) * ‖v‖| := by
            rw [abs_mul, abs_of_pos hvpos]
        _ = |‖v‖ - r| := by rw [sub_mul, one_mul, div_mul_cancel₀ _ hvpos.ne']
        _ ≤ 4 * η := r3

end Clasper
