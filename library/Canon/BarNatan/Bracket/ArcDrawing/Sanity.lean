/-
Tests of the pictures of planar arc diagrams.
-/
import Canon.BarNatan.Bracket.ArcDrawing
import Canon.Lemmas.BarNatan.ArcDrawing.DrawnCube
import Canon.Lemmas.BarNatan.ArcDrawing.Exists
import Canon.Lemmas.BarNatan.ArcDrawing.RecordUnique
import Canon.Lemmas.BarNatan.ArcDrawing.TwoRays

/-!
# Tests of the pictures of planar arc diagrams

Example: two opposite radial strands in an annulus show the radial diagram with two arcs. If the
diameter is placed into the hole, then a diameter arises.

Things that fail: arcs that would cross have no picture.

Properties: every planar arc diagram has a picture; a picture shows one planar arc diagram only;
the marked points lie on the strands and on their circles, symmetrically to the base points, and the
base points of the holes lie off the strands; the two smoothings of a crossing are quarter turns of
each other, they join the marked points as the abstract smoothings do, and the surface between them
has one saddle point and is the same upside down.
-/

namespace RefinedNotions.ArcPicture

open Set Metric BarNatan CylinderCobordism Underlying
open scoped Topology

/-! ### Marked points -/

/-- The marked points are roots of unity, or of `-1`. -/
theorem markedPoint_pow {k : ℕ} (j : Fin k) : markedPoint k j ^ k = (-1) ^ (k + 1) := by
  have hk : (k : ℂ) ≠ 0 := by
    exact_mod_cast (Fin.pos j).ne'
  have h : (k : ℂ) * ((((2 * j + 1) / k - 1) * Real.pi : ℝ) * Complex.I) =
      ((2 * j + 1 : ℤ) - (k : ℤ) : ℤ) * (Real.pi * Complex.I) := by
    push_cast
    field_simp
  rw [markedPoint, ← Complex.exp_nat_mul, h, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have h2 : ((2 * j + 1 : ℤ) - (k : ℤ) : ℤ) = 2 * (j - k) + (k + 1 : ℕ) := by
    push_cast
    ring
  rw [h2, zpow_add₀ (by norm_num), zpow_mul, zpow_natCast]
  simp

/-- The marked points lie symmetrically to the base point. -/
theorem markedPoint_rev {k : ℕ} (j : Fin k) :
    markedPoint k j.rev = starRingEnd ℂ (markedPoint k j) := by
  have hk : (k : ℂ) ≠ 0 := by
    exact_mod_cast (Fin.pos j).ne'
  have h : (((j.rev : ℕ) : ℝ)) = k - 1 - j := by
    rw [Fin.val_rev, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [markedPoint, markedPoint, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, h]
  congr 1
  push_cast
  field_simp
  ring

/-- Two marked points on a circle. -/
theorem markedPoint_two : markedPoint 2 0 = -Complex.I ∧ markedPoint 2 1 = Complex.I := by
  have h1 : markedPoint 2 0 = Complex.exp (-(Real.pi / 2) * Complex.I) := by
    rw [markedPoint]
    congr 2
    push_cast
    norm_num
    ring
  have h2 : markedPoint 2 1 = Complex.exp (Real.pi / 2 * Complex.I) := by
    rw [markedPoint]
    congr 2
    push_cast
    norm_num
    ring
  rw [h1, h2, neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
  simp

/-! ### The points of a picture -/

section Points

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ} (P : ArcPicture ks p)

/-- The marked points of a hole lie on its circle. -/
theorem dist_point_center (i : Fin d) (j : Fin (ks i)) :
    dist (P.point (Sum.inr ⟨i, j⟩)) (P.center i) = 2 * ‖P.axis i‖ := by
  simp [point, hole, dist_eq_norm, norm_markedPoint, mul_comm]

/-- The marked points lie on the strands. -/
theorem point_mem_strands (x : ArcEnd (Fin d) ks k) : P.point x ∈ P.strands := by
  rcases x with j | ⟨i, j⟩
  · exact (P.strands_inter_sphere.symm.subset (mem_range_self j)).1
  · have h : ‖(2 * markedPoint (ks i) j : ℂ)‖ = 2 := by
      simp [norm_markedPoint]
    exact (P.hole_mem_strands_iff i (by rw [h]; norm_num)).2 ⟨j, 2, le_rfl, by norm_num⟩

/-- The base point of a hole lies on its circle and off the strands. -/
theorem hole_neg_two_mem_field (i : Fin d) : P.hole i (-2) ∈ P.field := by
  have h : ‖(-2 : ℂ)‖ = 2 := by
    simp
  refine ⟨mem_closedBall_zero_iff.2 (P.norm_hole_lt_one i (by rw [h]; norm_num)).le, ?_⟩
  rintro (h' | h')
  · obtain ⟨j, r, hr, h'⟩ := (P.hole_mem_strands_iff i (by rw [h]; norm_num)).1 h'
    have hr' : r = 2 := by
      have := congrArg norm h'
      rw [h, norm_mul, norm_markedPoint, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)] at this
      exact this.symm
    have hj : markedPoint (ks i) j = -1 := by
      rw [hr'] at h'
      push_cast at h'
      linear_combination -h' / 2
    have h2 := arg_markedPoint j
    rw [hj, Complex.arg_neg_one] at h2
    have hk : (0 : ℝ) < ks i := by
      exact_mod_cast Fin.pos j
    have h3 : (2 * j + 1 : ℝ) / ks i = 2 := by
      have := mul_right_cancel₀ Real.pi_ne_zero ((one_mul Real.pi).trans h2)
      linarith
    rw [div_eq_iff hk.ne'] at h3
    have h4 : 2 * (j : ℕ) + 1 = 2 * ks i := by
      exact_mod_cast h3
    omega
  · obtain ⟨j, w, hw, hw'⟩ := mem_iUnion.1 h'
    rw [mem_ball_zero_iff] at hw
    obtain rfl := P.eq_of_hole_eq (by linarith) (by rw [h]; norm_num) hw'
    rw [P.hole_injective j hw', h] at hw
    exact lt_irrefl _ hw

end Points

/-! ### Example -/

/-- The radial diagram with two arcs. -/
def radialTwo : PlanarArcCode (Fin 1) (fun _ => 2) 2 :=
  .mk (.radial 2) 2 (Sum.elim id fun x => x.2.rev) (fun _ => 1) Fin.elim0

/-- The annulus with two opposite radial strands. -/
noncomputable def annulus : ArcPicture (fun _ : Fin 1 => 2) (markedPoint 2) where
  center _ := 0
  axis _ := 1 / 4
  strands := twoRays
  strictMono_arg := strictMono_arg_markedPoint 2
  axis_ne_zero _ := by norm_num
  closedBall_subset _ := closedBall_subset_ball (by norm_num)
  disjoint i j h := absurd (Subsingleton.elim i j) h
  mem_strands_iff i w hw := by
    have h4 : ‖(0 + 1 / 4 * w : ℂ)‖ = ‖w‖ / 4 := by
      rw [zero_add, norm_mul]
      norm_num
      ring
    have h5 : (0 + 1 / 4 * w : ℂ).re = w.re / 4 := by
      simp [Complex.mul_re]
      ring
    change _ ∧ _ ↔ _
    rw [h4, h5]
    constructor
    · rintro ⟨h1, h2, -⟩
      have hw2 : 2 ≤ ‖w‖ := by linarith
      rcases eq_norm_mul_I_or (by linarith : w.re = 0) with h | h
      · exact ⟨1, ‖w‖, hw2, by rw [markedPoint_two.2]; exact h⟩
      · exact ⟨0, ‖w‖, hw2, by rw [markedPoint_two.1]; exact h⟩
    · rintro ⟨j, r, hr, rfl⟩
      have hn : ‖(r * markedPoint 2 j : ℂ)‖ = r := by
        rw [norm_mul, norm_markedPoint, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
      rw [hn] at hw ⊢
      refine ⟨?_, by linarith, by linarith⟩
      fin_cases j
      · simp [markedPoint_two.1]
      · simp [markedPoint_two.2]
  isClosed_strands := isClosed_twoRays
  isNeatCurve := by
    have : ⋃ _ : Fin 1, closedBall (0 : ℂ) (2 * ‖(1 / 4 : ℂ)‖) = closedBall 0 (1 / 2) := by
      rw [iUnion_const]
      norm_num
    rw [this]
    exact isNeatCurve_twoRays
  strands_inter_sphere := by
    ext z
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      rw [mem_sphere_zero_iff_norm] at h2
      rcases eq_norm_mul_I_or h1 with h | h
      · exact ⟨1, by rw [markedPoint_two.2, h, h2]; simp⟩
      · exact ⟨0, by rw [markedPoint_two.1, h, h2]; simp⟩
    · rintro ⟨j, rfl⟩
      have h := norm_markedPoint j
      refine ⟨⟨?_, by rw [h]; norm_num, h.le⟩, mem_sphere_zero_iff_norm.2 h⟩
      fin_cases j
      · simp [markedPoint_two.1]
      · simp [markedPoint_two.2]

theorem hole_annulus (w : ℂ) : annulus.hole 0 w = w / 4 := by
  simp only [hole, annulus]
  ring

theorem field_annulus : annulus.field = twoHalves := by
  have h2 : ∀ z, z ∈ ⋃ i, annulus.hole i '' ball 0 2 ↔ ‖z‖ < 1 / 2 := fun z => by
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, w, hw, rfl⟩
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [mem_ball_zero_iff] at hw
      rw [hole_annulus, norm_div, Complex.norm_ofNat]
      linarith
    · intro h
      refine ⟨0, 4 * z, ?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_mul, Complex.norm_ofNat]
        linarith
      · rw [hole_annulus]
        ring
  ext z
  rw [field, mem_sdiff, mem_union, h2, mem_closedBall_zero_iff, not_or, not_lt]
  constructor
  · rintro ⟨h, h', h''⟩
    exact ⟨h'', h, fun h0 => h' ⟨h0, h'', h⟩⟩
  · rintro ⟨h, h', h''⟩
    exact ⟨h', fun h0 => h'' h0.1, h⟩

/-- The marked points with the number `1` lie on the upper strand. -/
theorem point_annulus (x : ArcEnd (Fin 1) (fun _ => 2) 2) :
    annulus.point x ∈ twoRays ∧
      (0 < (annulus.point x).im ↔ Sum.elim id (fun x => x.2) x = (1 : Fin 2)) := by
  rcases x with j | ⟨i, j⟩
  · fin_cases j
    · simp [point, twoRays, markedPoint_two.1]
      norm_num
    · simp [point, twoRays, markedPoint_two.2]
      norm_num
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    fin_cases j
    · simp [point, twoRays, hole_annulus, markedPoint_two.1]
      norm_num
    · simp [point, twoRays, hole_annulus, markedPoint_two.2]
      norm_num

theorem isPictureOf_annulus : annulus.IsPictureOf (.radial 2) := by
  refine ⟨fun x y => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := point_annulus x
    obtain ⟨h1', h2'⟩ := point_annulus y
    have h3 := im_ne_zero_of_mem_twoRays h1
    have h3' := im_ne_zero_of_mem_twoRays h1'
    refine (mem_connectedComponentIn_twoRays_iff h1 h1').trans ?_
    have h4 : 0 < (annulus.point x).im * (annulus.point y).im ↔
        (0 < (annulus.point x).im ↔ 0 < (annulus.point y).im) := by
      rcases lt_or_gt_of_ne h3 with h | h <;> rcases lt_or_gt_of_ne h3' with h' | h'
      · exact iff_of_true (mul_pos_of_neg_of_neg h h') (iff_of_false h.not_gt h'.not_gt)
      · exact iff_of_false (mul_neg_of_neg_of_pos h h').not_gt fun h'' => h.not_gt (h''.2 h')
      · exact iff_of_false (mul_neg_of_pos_of_neg h h').not_gt fun h'' => h'.not_gt (h''.1 h)
      · exact iff_of_true (mul_pos h h') (iff_of_true h h')
    have key : ∀ x y : ArcEnd (Fin 1) (fun _ => 2) 2,
        (Sum.elim id (fun x => x.2) x = (1 : Fin 2) ↔ Sum.elim id (fun x => x.2) y = (1 : Fin 2)) ↔
          y = x ∨ y = (ArcDiagram.radial 2).pair x := by decide
    rw [h4, h2, h2', key]
  · refine Set.encard_eq_zero.2 (eq_empty_of_forall_notMem ?_)
    rintro _ ⟨⟨z, hz, rfl⟩, h⟩
    have key : ∀ j : Fin 2, ¬ 0 < z.im * (annulus.point (Sum.inl j)).im := fun j h' =>
      h (Sum.inl j) ((mem_connectedComponentIn_twoRays_iff hz (point_annulus _).1).2 h')
    have h0 := key 0
    have h1 := key 1
    simp only [point, Sum.elim_inl, markedPoint_two.1, markedPoint_two.2, Complex.neg_im,
      Complex.I_im, not_lt] at h0 h1
    exact im_ne_zero_of_mem_twoRays hz (by linarith)

/-- The right and the left half of the annulus. -/
def halves : Fin 2 → Set ℂ :=
  ![{z | z ∈ twoHalves ∧ 0 < z.re}, {z | z ∈ twoHalves ∧ z.re < 0}]

theorem range_halves : range halves = connectedComponentIn twoHalves '' twoHalves := by
  have h1 : (3 / 4 : ℂ) ∈ twoHalves := ⟨by norm_num, by norm_num, by norm_num⟩
  have h2 : (-3 / 4 : ℂ) ∈ twoHalves := ⟨by norm_num, by norm_num, by norm_num⟩
  have hc : ∀ {z}, z ∈ twoHalves →
      connectedComponentIn twoHalves z = {w | w ∈ twoHalves ∧ 0 < z.re * w.re} := fun {z} hz =>
    Set.ext fun w => ⟨fun h => ⟨connectedComponentIn_subset _ _ h,
      (mem_connectedComponentIn_twoHalves_iff hz (connectedComponentIn_subset _ _ h)).1 h⟩,
      fun h => (mem_connectedComponentIn_twoHalves_iff hz h.1).2 h.2⟩
  have hp : ∀ {z}, z ∈ twoHalves → 0 < z.re → connectedComponentIn twoHalves z = halves 0 :=
    fun {z} hz h => (hc hz).trans (Set.ext fun w => and_congr_right fun _ =>
      mul_pos_iff_of_pos_left h)
  have hn : ∀ {z}, z ∈ twoHalves → z.re < 0 → connectedComponentIn twoHalves z = halves 1 :=
    fun {z} hz h => (hc hz).trans (Set.ext fun w => and_congr_right fun _ =>
      ⟨fun h' => by by_contra h''; nlinarith, fun h' => mul_pos_of_neg_of_neg h h'⟩)
  ext K
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact ⟨_, h1, hp h1 (by norm_num)⟩
    · exact ⟨_, h2, hn h2 (by norm_num)⟩
  · rintro ⟨z, hz, rfl⟩
    rcases lt_or_gt_of_ne hz.2.2 with h | h
    · exact ⟨1, (hn hz h).symm⟩
    · exact ⟨0, (hp hz h).symm⟩

/-- **Example.** Two opposite radial strands in an annulus show the radial diagram with two arcs. -/
theorem shows_annulus : annulus.Shows radialTwo := by
  refine ⟨isPictureOf_annulus, halves, Fin.elim0, ?_, ?_, fun l : Fin 0 => l.elim0, ?_,
    fun x => ?_, ?_, fun i => ?_, fun l : Fin 0 => l.elim0⟩
  · intro i j hij
    by_contra hne
    have h1 : (3 / 4 : ℂ) ∈ halves 0 := ⟨⟨by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
    have h2 : halves 0 = halves 1 := by
      fin_cases i <;> fin_cases j
      exacts [absurd rfl hne, hij, hij.symm, absurd rfl hne]
    rw [h2] at h1
    have h3 : (3 / 4 : ℂ).re < 0 := h1.2
    norm_num at h3
  · rw [field_annulus]
    exact range_halves
  · rw [Set.encard_eq_zero.1 isPictureOf_annulus.encard_eq]
    exact range_eq_empty (ι := Fin 0) _
  · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
    have hε := Real.sin_pos_of_mem_Ioo hε
    have hn : ‖Complex.exp (ε * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I ε
    have hn' : ‖Complex.exp (-ε * Complex.I)‖ = 1 := by
      exact_mod_cast Complex.norm_exp_ofReal_mul_I (-ε)
    have hi : (Complex.exp (ε * Complex.I)).im = Real.sin ε := Complex.exp_ofReal_mul_I_im ε
    have hi' : (Complex.exp (-ε * Complex.I)).im = -Real.sin ε := by
      exact_mod_cast (Complex.exp_ofReal_mul_I_im (-ε)).trans (Real.sin_neg ε)
    rw [neg_mul] at hn' hi'
    rcases x with j | ⟨i, j⟩
    · fin_cases j
      · refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;>
          simp [nextTo, markedPoint_two.1, hn, hi, hε.ne', hε]
        norm_num
      · refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;>
          simp [nextTo, markedPoint_two.2, hn, hi, hε.ne', hε]
        norm_num
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      fin_cases j
      · refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;>
          simp [nextTo, markedPoint_two.1, hole_annulus, hn', hi', hε.ne'] <;> linarith
      · refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;>
          simp [nextTo, markedPoint_two.2, hole_annulus, hn', hi', hε.ne'] <;> linarith
  · filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with ε hε
    have hn : ‖Complex.exp (ε * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I ε
    have hc : (-Complex.exp (ε * Complex.I)).re < 0 := by
      rw [Complex.neg_re, Complex.exp_ofReal_mul_I_re]
      exact neg_neg_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hε.1, Real.pi_pos], hε.2⟩)
    exact ⟨⟨by rw [norm_neg, hn]; norm_num, by rw [norm_neg, hn], hc.ne⟩, hc⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> rw [hole_annulus] <;> norm_num

/-- The part of the imaginary axis in the disc. -/
def diameter : Set ℂ := {z | z.re = 0 ∧ ‖z‖ ≤ 1}

/-- If a diameter is placed into the hole, then a diameter arises. -/
theorem curve_annulus : annulus.curve (fun _ => diameter) = diameter := by
  have key : ∀ w : ℂ, ‖w‖ ≤ 2 → (w ∈ shrink ⁻¹' diameter ↔ w.re = 0) := fun w hw => by
    have h : (shrink w).re = shrinkFactor w * w.re := by
      simp [shrink]
    rw [mem_preimage, diameter, mem_ofPred_eq, h, mul_eq_zero,
      or_iff_right (shrinkFactor_pos w).ne', and_iff_left (norm_shrink_le w)]
  ext z
  rw [curve, mem_union, mem_iUnion]
  constructor
  · rintro (⟨h1, -, h2⟩ | ⟨i, w, ⟨hw, hw'⟩, rfl⟩)
    · exact ⟨h1, h2⟩
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [mem_closedBall_zero_iff] at hw
      rw [hole_annulus]
      refine ⟨?_, ?_⟩
      · rw [Complex.div_ofNat_re, (key w hw).1 hw', zero_div]
      · rw [norm_div, Complex.norm_ofNat]
        linarith
  · rintro ⟨h1, h2⟩
    rcases le_total (1 / 2) ‖z‖ with h | h
    · exact Or.inl ⟨h1, h, h2⟩
    · have h3 : ‖4 * z‖ ≤ 2 := by
        rw [norm_mul, Complex.norm_ofNat]
        linarith
      refine Or.inr ⟨0, 4 * z, ⟨mem_closedBall_zero_iff.2 h3, (key _ h3).2 ?_⟩, ?_⟩
      · simp [h1]
      · rw [hole_annulus]
        ring

/-- The annulus in numbers. If the whole disc is placed into the hole, then the hole is filled, and
the strands remain. -/
theorem exists_annulus : ∃ P : ArcPicture (fun _ : Fin 1 => 2) (markedPoint 2),
    P.center 0 = 0 ∧ P.axis 0 = 1 / 4 ∧ P.strands = twoRays ∧ P.field = twoHalves ∧
    (∀ j, P.point (Sum.inr ⟨0, j⟩) = markedPoint 2 j / 2) ∧
    (∀ (ε : ℝ) (j : Fin 2), P.nextTo ε (Sum.inr ⟨0, j⟩) =
      markedPoint 2 j / 2 * Complex.exp (-ε * Complex.I)) ∧
    P.curve (fun _ => univ) = twoRays ∪ closedBall 0 (1 / 2) ∧
    P.surface (fun _ => univ) = twoRays ×ˢ Icc 0 1 ∪ closedBall 0 (1 / 2) ×ˢ univ := by
  have h : annulus.hole 0 '' closedBall 0 2 = closedBall 0 (1 / 2) := by
    ext z
    rw [mem_closedBall_zero_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [mem_closedBall_zero_iff] at hw
      rw [hole_annulus, norm_div, Complex.norm_ofNat]
      linarith
    · intro hz
      refine ⟨4 * z, ?_, by rw [hole_annulus, mul_div_cancel_left₀ _ (by norm_num)]⟩
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_ofNat]
      linarith
  refine ⟨annulus, rfl, rfl, rfl, field_annulus, fun j => ?_, fun ε j => ?_, ?_, ?_⟩
  · refine (hole_annulus _).trans ?_
    ring
  · refine (hole_annulus _).trans ?_
    ring
  · simp only [curve, preimage_univ, inter_univ, iUnion, iSup_unique, Fin.default_eq_zero, h]
    rfl
  · simp only [surface, preimage_univ, inter_univ, iUnion, iSup_unique, Fin.default_eq_zero,
      prodMap_image_prod, h, image_id]
    rfl

/-! ### Pictures and planar arc diagrams -/

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ}

/-- **Every planar arc diagram has a picture.** -/
theorem nonempty_pictureOf_markedPoint (D : PlanarArcDiagram (Fin d) ks k) :
    Nonempty (PictureOf D (markedPoint k)) :=
  nonempty_pictureOf D norm_markedPoint (strictMono_arg_markedPoint k)

/-- A picture of two planar arc diagrams does not exist. -/
theorem eq_of_toArcPicture_eq {D D' : PlanarArcDiagram (Fin d) ks k} (Q : PictureOf D p)
    (Q' : PictureOf D' p) (h : Q.toArcPicture = Q'.toArcPicture) : D = D' := by
  obtain ⟨D, rfl⟩ := D.exists_mk
  obtain ⟨D', rfl⟩ := D'.exists_mk
  exact PlanarArcDiagram.mk_eq_mk_iff.2 (Shows.iso (P := Q.toArcPicture) Q.shows
    (h.symm ▸ Q'.shows))

/-- The annulus with two radial strands is a picture of the radial diagram. -/
theorem exists_pictureOf_radialTwo :
    ∃ Q : PictureOf (.mk radialTwo) (markedPoint 2), Q.toArcPicture = annulus :=
  ⟨⟨annulus, shows_annulus⟩, rfl⟩

/-- **Arcs that cross have no picture.** -/
theorem not_isPictureOf {ks : Fin 0 → ℕ} {p : Fin 4 → ℂ} (P : ArcPicture ks p)
    {D : ArcDiagram (Fin 0) ks 4} (h0 : D.pair (Sum.inl 0) = Sum.inl 2)
    (h1 : D.pair (Sum.inl 1) = Sum.inl 3) : ¬ P.IsPictureOf D := fun h => by
  have hS : IsSmoothing (range p) P.strands := by
    have := P.isSmoothing_curve (T := fun _ => ∅) fun i => i.elim0
    rwa [curve, iUnion_of_empty, union_empty] at this
  have hi := injective_of_strictMono_arg P.strictMono_arg
  have key : ∀ a b, D.pair (Sum.inl a) = Sum.inl b → otherEnd hi hS a = b := fun a b hab => by
    have h2 := (h.mem_iff (Sum.inl a) (Sum.inl (otherEnd hi hS a))).1
      ((mem_component_iff hi hS).2 (Or.inr rfl))
    rcases h2 with h2 | h2
    · exact absurd (Sum.inl_injective h2) (otherEnd_ne hi hS a)
    · exact Sum.inl_injective (h2.trans hab)
  have h2 := otherEnd_lt P.strictMono_arg hS (i := 0) (j := 1) (by decide)
    (by rw [key 0 2 h0]; decide)
  rw [key 0 2 h0, key 1 3 h1] at h2
  exact absurd h2 (by decide)

/-! ### Crossings -/

/-- The two smoothings of a crossing are quarter turns of each other. -/
theorem I_mul_mem_crossingCurve_iff (oddOver b : Bool) (z : ℂ) :
    Complex.I * z ∈ crossingCurve oddOver (!b) ↔ z ∈ crossingCurve oddOver b := by
  have h : crossingParameter oddOver (!b) = -crossingParameter oddOver b := by
    cases oddOver <;> cases b <;> norm_num [crossingParameter]
  simp only [crossingCurve, hyperbola, mem_ofPred_eq, h, norm_mul, Complex.norm_I, one_mul, mul_pow,
    Complex.I_sq, neg_mul, Complex.neg_re, neg_inj]

/-- The surface between two smoothings, turned upside down. -/
theorem mem_crossingSurface_swap (oddOver b b' : Bool) (z : ℂ) (t : ℝ) :
    (z, 1 - t) ∈ crossingSurface oddOver b b' ↔ (z, t) ∈ crossingSurface oddOver b' b := by
  have h : (2 * (1 - t) - 1 / 2 : ℝ) = 1 - (2 * t - 1 / 2) := by ring
  refine and_congr ?_ ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
    fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  simp only [h, Real.smoothTransition_one_sub, AffineMap.lineMap_apply_one_sub]

/-- The saddle point. -/
theorem zero_mem_crossingSurface_iff (oddOver b : Bool) (t : ℝ) :
    (0, t) ∈ crossingSurface oddOver b (!b) ↔ t = 1 / 2 := by
  have hp : crossingParameter oddOver (!b) = -crossingParameter oddOver b := by
    cases oddOver <;> cases b <;> norm_num [crossingParameter]
  have hp0 : crossingParameter oddOver b ≠ 0 := by
    cases oddOver <;> cases b <;> norm_num [crossingParameter]
  have h1 : (0, t) ∈ crossingSurface oddOver b (!b) ↔
      Real.smoothTransition (2 * t - 1 / 2) = 1 / 2 ∧ t ∈ Icc (0 : ℝ) 1 := by
    refine and_congr ?_ Iff.rfl
    simp only [hyperbola, mem_ofPred_eq, hp, AffineMap.lineMap_apply_ring']
    norm_num
    constructor
    · intro h
      have : crossingParameter oddOver b * (2 * Real.smoothTransition (2 * t - 1 / 2) - 1) = 0 := by
        linarith
      have := (mul_eq_zero.1 this).resolve_left hp0
      linarith
    · intro h
      rw [h]
      ring
  rw [h1]
  constructor
  · rintro ⟨h, -⟩
    set x := 2 * t - 1 / 2 with hx
    have h0 : 0 < x := by
      by_contra h'
      rw [Real.smoothTransition.zero_of_nonpos (not_lt.1 h')] at h
      norm_num at h
    have h0' : x < 1 := by
      by_contra h'
      rw [Real.smoothTransition.one_of_one_le (not_lt.1 h')] at h
      norm_num at h
    have h2 := Real.smoothTransition.pos_denom x
    rw [Real.smoothTransition, div_eq_div_iff h2.ne' two_ne_zero] at h
    have h3 : expNegInvGlue x = expNegInvGlue (1 - x) := by linarith
    rw [expNegInvGlue, expNegInvGlue, if_neg h0.not_ge, if_neg (by linarith)] at h3
    have h4 := inv_injective (neg_injective (Real.exp_injective h3))
    linarith
  · rintro rfl
    refine ⟨?_, by norm_num, by norm_num⟩
    have := Real.smoothTransition_one_sub (1 / 2)
    norm_num at this ⊢
    linarith

/-- **The curve of a smoothing of a crossing** joins the marked points as the abstract smoothing
does. -/
theorem nonempty_iso_crossingCurve (oddOver b : Bool) :
    Nonempty ((crossingSmoothing oddOver b).Iso
      (Underlying.smoothing (strictMono_arg_markedPoint 4)
        (isSmoothing_crossingCurve oddOver b))) :=
  ⟨crossingIso oddOver b⟩

end RefinedNotions.ArcPicture
