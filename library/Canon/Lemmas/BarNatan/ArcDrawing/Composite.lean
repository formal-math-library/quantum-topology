/-
Pictures placed into the holes of a picture.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.Placing

/-!
# Pictures in the holes of a picture

If pictures `Q i` are placed into the holes of a picture `P`, then a picture arises, whose holes are
those of all the `Q i`. For its holes to be round, the holes of the `Q i` have to lie in the disc of
radius `1 / 2`: there the placing into the holes of `P` does not change the form. Then curves and
surfaces may be placed into the holes of the `Q i` first, or into the holes of the new picture at
once.

## Main definitions and results

* `RefinedNotions.ArcPicture.comp`: the new picture.
* `RefinedNotions.ArcPicture.curve_comp`, `RefinedNotions.ArcPicture.surface_comp`: curves and surfaces in
  its holes.
-/

open Set Metric BarNatan CylinderCobordism Underlying

noncomputable section

namespace RefinedNotions.ArcPicture

/-- The holes of a picture lie in the disc of radius `1 / 2`. -/
def IsSmall {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ} (P : ArcPicture ks p) : Prop :=
  ∀ i w, ‖w‖ ≤ 3 → ‖P.hole i w‖ < 1 / 2

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ} (P : ArcPicture ks p) {e : Fin d → ℕ}
  {ls : ∀ i, Fin (e i) → ℕ} (Q : ∀ i, ArcPicture (ls i) (markedPoint (ks i)))

theorem norm_two_mul_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : ‖2 * z‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_ofNat]
  linarith

/-- The collapse `shrink` halves the points of the unit disc. -/
theorem shrink_two_mul {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : shrink (2 * z) = z := by
  rw [shrink_of_le (norm_two_mul_le hz), Complex.real_smul]
  push_cast
  ring

theorem eq_two_mul_of_shrink_eq {w z : ℂ} (hw : ‖w‖ ≤ 2) (hz : ‖z‖ ≤ 1 / 2) (h : shrink w = z) :
    w = 2 * z :=
  shrink_injOn (mem_closedBall_zero_iff.2 hw)
    (mem_closedBall_zero_iff.2 ((norm_two_mul_le hz).trans (by norm_num)))
    (h.trans (shrink_two_mul hz).symm)

/-- Points of the disc of radius `1 / 2` about a hole are placed by a similarity. -/
theorem hole_two_mul_mem_curve_iff {T : Fin d → Set ℂ} (i : Fin d) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    P.hole i (2 * z) ∈ P.curve T ↔ z ∈ T i := by
  have h2 := norm_two_mul_le hz
  have hs := shrink_two_mul hz
  constructor
  · rintro (h | h)
    · have := two_le_norm_of_mem_spokes ((P.hole_mem_strands_iff i (h2.trans (by norm_num))).1 h)
      linarith
    · obtain ⟨j, v, ⟨hv, hv'⟩, h⟩ := mem_iUnion.1 h
      rw [mem_closedBall_zero_iff] at hv
      obtain rfl := P.eq_of_hole_eq (h2.trans (by norm_num)) (hv.trans (by norm_num)) h.symm
      rwa [P.hole_injective i h, mem_preimage, hs] at hv'
  · exact fun h => Or.inr (mem_iUnion.2 ⟨i, 2 * z,
      ⟨mem_closedBall_zero_iff.2 (h2.trans (by norm_num)), by rwa [mem_preimage, hs]⟩, rfl⟩)

/-- Points of a round disc in terms of a coordinate. -/
theorem mem_closedBall_iff_exists {c a : ℂ} (ha : a ≠ 0) {r : ℝ} {z : ℂ} :
    z ∈ closedBall c (r * ‖a‖) ↔ ∃ w, ‖w‖ ≤ r ∧ c + a * w = z := by
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  constructor
  · intro h
    refine ⟨(z - c) / a, ?_, by rw [mul_div_cancel₀ _ ha, add_sub_cancel]⟩
    rw [norm_div, div_le_iff₀ ha', ← dist_eq_norm]
    exact mem_closedBall.1 h
  · rintro ⟨w, hw, rfl⟩
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hw ha'.le

/-- A hole of a picture in the hole `i`. -/
theorem hole_two_mul (i : Fin d) (j : Fin (e i)) (w : ℂ) :
    P.hole i (2 * (Q i).center j) + 2 * P.axis i * (Q i).axis j * w =
      P.hole i (2 * (Q i).hole j w) := by
  simp only [hole]
  ring

/-- **A picture with pictures in its holes.** -/
def comp (hQ : ∀ i, (Q i).IsSmall) : ArcPicture (fun c : Fin (∑ i, e i) =>
    ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) p where
  center c := P.hole (finSigmaFinEquiv.symm c).1
    (2 * (Q (finSigmaFinEquiv.symm c).1).center (finSigmaFinEquiv.symm c).2)
  axis c := 2 * P.axis (finSigmaFinEquiv.symm c).1 *
    (Q (finSigmaFinEquiv.symm c).1).axis (finSigmaFinEquiv.symm c).2
  strands := P.curve fun i => (Q i).strands
  strictMono_arg := P.strictMono_arg
  axis_ne_zero c := mul_ne_zero (mul_ne_zero two_ne_zero (P.axis_ne_zero _)) ((Q _).axis_ne_zero _)
  closedBall_subset c := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := (mem_closedBall_iff_exists (mul_ne_zero (mul_ne_zero two_ne_zero
      (P.axis_ne_zero _)) ((Q _).axis_ne_zero _))).1 hz
    rw [hole_two_mul]
    exact mem_ball_zero_iff.2 (P.norm_hole_lt_one _ ((norm_two_mul_le (hQ _ _ w hw).le).trans
      (by norm_num)))
  disjoint c c' hc := by
    refine disjoint_left.2 fun z hz hz' => hc ?_
    obtain ⟨w, hw, rfl⟩ := (mem_closedBall_iff_exists (mul_ne_zero (mul_ne_zero two_ne_zero
      (P.axis_ne_zero _)) ((Q _).axis_ne_zero _))).1 hz
    obtain ⟨w', hw', h⟩ := (mem_closedBall_iff_exists (mul_ne_zero (mul_ne_zero two_ne_zero
      (P.axis_ne_zero _)) ((Q _).axis_ne_zero _))).1 hz'
    rw [hole_two_mul, hole_two_mul] at h
    have h1 := norm_two_mul_le (hQ (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2 w hw).le
    have h1' := norm_two_mul_le
      (hQ (finSigmaFinEquiv.symm c').1 (finSigmaFinEquiv.symm c').2 w' hw').le
    refine finSigmaFinEquiv.symm.injective ?_
    generalize finSigmaFinEquiv.symm c = x at *
    generalize finSigmaFinEquiv.symm c' = x' at *
    obtain ⟨i, j⟩ := x
    obtain ⟨i', j'⟩ := x'
    obtain rfl : i' = i := P.eq_of_hole_eq (h1'.trans (by norm_num)) (h1.trans (by norm_num)) h
    have h2 : j' = j := (Q i').eq_of_hole_eq hw' hw
      (mul_left_cancel₀ two_ne_zero (P.hole_injective i' h))
    rw [h2]
  mem_strands_iff c w hw := by
    rw [hole_two_mul, P.hole_two_mul_mem_curve_iff _ (hQ _ _ w hw).le]
    exact (Q _).hole_mem_strands_iff _ hw
  isClosed_strands := (P.isCompact_curve fun i => (Q i).isClosed_strands).isClosed
  isNeatCurve := by
    have h := P.isNeatCurve_curve (fun i => (Q i).isNeatCurve) fun i z hz => by
      rw [← (Q i).strands_inter_sphere]
      refine ⟨fun h => ⟨h.1, mem_sphere_zero_iff_norm.2 hz⟩, fun h => ⟨h.1, fun h' => ?_⟩⟩
      obtain ⟨j, hj⟩ := (Q i).mem_iUnion_closedBall_iff.1 h'
      have := (Q i).norm_hole_lt_one j (hj.trans (by norm_num))
      rw [hole_coord, hz] at this
      exact lt_irrefl _ this
    convert h using 1
    have hsmall : ∀ (i : Fin d) (j : Fin (e i)) {u : ℂ}, ‖u‖ ≤ 2 → ‖(Q i).hole j u‖ ≤ 1 / 2 :=
      fun i j u hu => (hQ i j u (hu.trans (by norm_num))).le
    have hR : ∀ z, z ∈ ⋃ c, closedBall (P.hole (finSigmaFinEquiv.symm c).1
        (2 * (Q (finSigmaFinEquiv.symm c).1).center (finSigmaFinEquiv.symm c).2))
        (2 * ‖2 * P.axis (finSigmaFinEquiv.symm c).1 *
          (Q (finSigmaFinEquiv.symm c).1).axis (finSigmaFinEquiv.symm c).2‖) ↔
        ∃ i j u, ‖u‖ ≤ 2 ∧ P.hole i (2 * (Q i).hole j u) = z := fun z => by
      rw [mem_iUnion]
      constructor
      · rintro ⟨c, hc⟩
        obtain ⟨w, hw, rfl⟩ := (mem_closedBall_iff_exists (mul_ne_zero (mul_ne_zero two_ne_zero
          (P.axis_ne_zero _)) ((Q _).axis_ne_zero _))).1 hc
        exact ⟨_, _, w, hw, (hole_two_mul P Q _ _ w).symm⟩
      · rintro ⟨i, j, u, hu, rfl⟩
        refine ⟨finSigmaFinEquiv ⟨i, j⟩, ?_⟩
        rw [Equiv.symm_apply_apply]
        exact (mem_closedBall_iff_exists (mul_ne_zero (mul_ne_zero two_ne_zero
          (P.axis_ne_zero _)) ((Q _).axis_ne_zero _))).2 ⟨u, hu, hole_two_mul P Q i j u⟩
    ext z
    rw [mem_sdiff, hR]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact Or.inl h1
      · obtain ⟨i, w, ⟨hw, hw'⟩, rfl⟩ := mem_iUnion.1 h1
        refine Or.inr (mem_iUnion.2 ⟨i, w, ⟨hw, hw', fun h3 => h2 ?_⟩, rfl⟩)
        obtain ⟨j, hj⟩ := (Q i).mem_iUnion_closedBall_iff.1 h3
        refine ⟨i, j, _, hj, ?_⟩
        rw [hole_coord, ← eq_two_mul_of_shrink_eq (mem_closedBall_zero_iff.1 hw) ?_ rfl]
        have := hsmall i j hj
        rwa [hole_coord] at this
    · rintro (h1 | h1)
      · refine ⟨Or.inl h1, ?_⟩
        rintro ⟨i, j, u, hu, rfl⟩
        have h3 := norm_two_mul_le (hsmall i j hu)
        have := two_le_norm_of_mem_spokes ((P.hole_mem_strands_iff i (h3.trans (by norm_num))).1 h1)
        linarith
      · obtain ⟨i, w, ⟨hw, hw', hw''⟩, rfl⟩ := mem_iUnion.1 h1
        refine ⟨Or.inr (mem_iUnion.2 ⟨i, w, ⟨hw, hw'⟩, rfl⟩), ?_⟩
        rintro ⟨i', j, u, hu, h2⟩
        have h3 := hsmall i' j hu
        have h4 := norm_two_mul_le h3
        obtain rfl : i' = i := P.eq_of_hole_eq (h4.trans (by norm_num))
          ((mem_closedBall_zero_iff.1 hw).trans (by norm_num)) h2
        refine hw'' ((Q i').mem_iUnion_closedBall_iff.2 ⟨j, ?_⟩)
        rw [← P.hole_injective i' h2, shrink_two_mul h3, coord_hole]
        exact hu
  strands_inter_sphere := P.curve_inter_sphere

variable (hQ : ∀ i, (Q i).IsSmall)

theorem hole_comp (i : Fin d) (j : Fin (e i)) (w : ℂ) :
    (P.comp Q hQ).hole (finSigmaFinEquiv ⟨i, j⟩) w = P.hole i (2 * (Q i).hole j w) := by
  have h : ∀ c, (P.comp Q hQ).hole c w = P.hole (finSigmaFinEquiv.symm c).1
      (2 * (Q (finSigmaFinEquiv.symm c).1).hole (finSigmaFinEquiv.symm c).2 w) := fun c =>
    hole_two_mul P Q _ _ w
  rw [h, Equiv.symm_apply_apply]

/-- **Curves placed into the holes one after the other** or at once. -/
theorem curve_comp (T : ∀ i, Fin (e i) → Set ℂ) :
    (P.comp Q hQ).curve (fun c => T (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) =
      P.curve fun i => (Q i).curve (T i) := by
  ext z
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · obtain ⟨i, w, ⟨hw, hw'⟩, rfl⟩ := mem_iUnion.1 h
      exact Or.inr (mem_iUnion.2 ⟨i, w, ⟨hw, Or.inl hw'⟩, rfl⟩)
    · obtain ⟨c, w, ⟨hw, hw'⟩, rfl⟩ := mem_iUnion.1 h
      obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective c
      beta_reduce at hw'
      rw [Equiv.symm_apply_apply] at hw'
      rw [hole_comp, P.hole_two_mul_mem_curve_iff i (hQ i j w
        ((mem_closedBall_zero_iff.1 hw).trans (by norm_num))).le]
      exact Or.inr (mem_iUnion.2 ⟨j, w, ⟨hw, hw'⟩, rfl⟩)
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · obtain ⟨i, w, ⟨hw, hw' | hw'⟩, rfl⟩ := mem_iUnion.1 h
      · exact Or.inl (Or.inr (mem_iUnion.2 ⟨i, w, ⟨hw, hw'⟩, rfl⟩))
      · obtain ⟨j, v, ⟨hv, hv'⟩, h⟩ := mem_iUnion.1 hw'
        refine Or.inr (mem_iUnion.2 ⟨finSigmaFinEquiv ⟨i, j⟩, v, ⟨hv, ?_⟩, ?_⟩)
        · beta_reduce
          rwa [Equiv.symm_apply_apply]
        · rw [hole_comp, eq_two_mul_of_shrink_eq (mem_closedBall_zero_iff.1 hw) (hQ i j v
            ((mem_closedBall_zero_iff.1 hv).trans (by norm_num))).le h.symm]

/-- **Surfaces placed into the holes one after the other** or at once. -/
theorem surface_comp {C : ∀ i, Fin (e i) → Set (ℂ × ℝ)} (hC : ∀ i j, C i j ⊆ solidCylinder) :
    (P.comp Q hQ).surface (fun c => C (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) =
      P.surface fun i => (Q i).surface (C i) := by
  ext ⟨z, t⟩
  rw [mem_surface_iff _ fun c => hC _ _, mem_surface_iff _ fun i => (Q i).surface_subset (hC i),
    P.curve_comp Q hQ fun i j => {w | (w, t) ∈ C i j}]
  refine and_congr_right fun ht => ?_
  have h : ∀ i, {w | (w, t) ∈ (Q i).surface (C i)} = (Q i).curve fun j => {w | (w, t) ∈ C i j} :=
    fun i => Set.ext fun w => ((Q i).mem_surface_iff (hC i)).trans (and_iff_right ht)
  simp only [h]

end RefinedNotions.ArcPicture
