/-
The rays at the four sites of the loop of a cap and their slots.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapPiece.Window
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The sites of the loop

The sites of the loop of a cap are its bottom, its top and its two highest points.  In the figure
round a circle (`ring`) the bottom is a vertex too, with a line upwards into the middle, and has a
smaller disc.  In a disc around each site the loop runs along two rays given by chords of the
circle, and the discs are narrow
enough to see only the arcs next to their sites.  Along each ray the height changes in one
direction, and the slots are where it takes given values.

## Main definitions

* `DefectTQFT.FRS.CapPiece.vertexAngle`, `DefectTQFT.FRS.CapPiece.discRadius`: the sites.
* `DefectTQFT.FRS.CapPiece.rayAngle`, `DefectTQFT.FRS.CapPiece.rayTime`: the rays.
* `DefectTQFT.FRS.CapPiece.slotTime`, `DefectTQFT.FRS.CapPiece.slotRadius`: the slots.

## Main results

* `DefectTQFT.FRS.CapPiece.windowRay_eq_loop`: the rays run along the loop.
* `DefectTQFT.FRS.CapPiece.abs_le_or_le_of_dist_le`: a disc sees only the arcs next to its site.
* `DefectTQFT.FRS.CapPiece.strictMonoOn_rise_height`: the height along a ray.
-/

open Set Real

noncomputable section

namespace DefectTQFT.FRS.CapPiece

open Net (Plane polar dir)

variable (ring : Bool)

/-- The numbers of rays at the sites. -/
def size : Fin 4 → ℕ :=
  ![if ring then 3 else 2, 3, 2, 2]

/-- The sites: the bottom of the loop, its top and its two highest points. -/
def place : Fin 4 → Plane :=
  ![!₂[0, 1], !₂[0, 5], !₂[-√3, 11 / 2], !₂[√3, 11 / 2]]

/-- The angles of the sites on the loop. -/
def vertexAngle : Fin 4 → ℝ :=
  ![-(π / 2), π / 2, 5 * π / 6, π / 6]

theorem loop_vertexAngle (i : Fin 4) : loop (vertexAngle i) = place i := by
  have h3 : (√3) ^ 2 = 3 := sq_sqrt (by norm_num)
  have e : cos (5 * π / 6) = -(√3 / 2) ∧ sin (5 * π / 6) = 1 / 2 := by
    rw [show 5 * π / 6 = π - π / 6 by ring]
    simp
  ext k
  fin_cases i <;> fin_cases k <;>
    simp [vertexAngle, place, loop, e.1, e.2] <;> nlinarith

/-- The radii of the discs at the sites. -/
def discRadius : Fin 4 → ℝ :=
  ![if ring then 3 / 4 else 12 / 5, 3 / 4, 3 / 5, 3 / 5]

theorem discRadius_mem (i : Fin 4) : discRadius ring i ∈ Ioo (0 : ℝ) (5 / 2) := by
  fin_cases i <;> cases ring <;> norm_num [discRadius]

/-- Half the angle which the loop spans in a disc. -/
def discWidth (i : Fin 4) : ℝ :=
  2 * arcsin (discRadius ring i / 4)

/-- The centres of the discs. -/
def centre (i : Fin 4) : Plane :=
  polar !₂[4, 3] 2 (vertexAngle i)

theorem toDisc_place (i : Fin 4) : toDisc (place i) = centre i := by
  rw [← loop_vertexAngle, toDisc_loop, centre]

theorem discWidth_pos (i : Fin 4) : 0 < discWidth ring i :=
  mul_pos two_pos (arcsin_pos.2 (div_pos (discRadius_mem ring i).1 four_pos))

theorem discWidth_lt_pi_div_two (i : Fin 4) : discWidth ring i < π / 2 := by
  have h2 : (7 / 5 : ℝ) < √2 := (lt_sqrt (by norm_num)).2 (by norm_num)
  have h : arcsin (discRadius ring i / 4) < π / 4 := by
    rw [arcsin_lt_iff_lt_sin' ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, sin_pi_div_four]
    linarith [(discRadius_mem ring i).2]
  rw [discWidth]
  linarith

theorem discWidth_lt_pi_div_six {i : Fin 4} (hi : ring = true ∨ i ≠ 0) : discWidth ring i < π / 6
    := by
  have h : arcsin (discRadius ring i / 4) < π / 12 := by
    rw [arcsin_lt_iff_lt_sin' ⟨by linarith [pi_pos], by linarith [pi_pos]⟩]
    calc discRadius ring i / 4 ≤ 3 / 16 := by
          fin_cases i <;> cases ring <;> simp [discRadius] at hi ⊢ <;> norm_num
      _ < sin (1 / 4) := by
          have := sin_gt_sub_cube (show (0 : ℝ) < 1 / 4 by norm_num)
          linarith
      _ ≤ sin (π / 12) := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
          (by linarith [pi_pos]) (by linarith [pi_gt_three])
  rw [discWidth]
  linarith

theorem sin_half_discWidth (i : Fin 4) : sin (discWidth ring i / 2) = discRadius ring i / 4 := by
  rw [discWidth, mul_div_cancel_left₀ _ two_ne_zero]
  exact sin_arcsin (by linarith [(discRadius_mem ring i).1])
      (by linarith [(discRadius_mem ring i).2])

theorem cos_discWidth (i : Fin 4) : cos (discWidth ring i) = 1 - discRadius ring i ^ 2 / 8 := by
  have h := cos_two_mul (discWidth ring i / 2)
  have h' := sin_sq_add_cos_sq (discWidth ring i / 2)
  rw [sin_half_discWidth ring] at h'
  rw [mul_div_cancel₀ _ two_ne_zero] at h
  rw [h]
  linear_combination 2 * h'

/-- The chord between two points of the circle. -/
theorem dist_polar_polar (c : Plane) (φ d : ℝ) :
    dist (polar c 2 (φ + d)) (polar c 2 φ) = 4 * |sin (d / 2)| := by
  obtain ⟨u, rfl⟩ : ∃ u, d = 2 * u := ⟨d / 2, by ring⟩
  rw [mul_div_cancel_left₀ u two_ne_zero]
  have e : polar c 2 (φ + 2 * u) - polar c 2 φ = (4 * sin u) • dir (φ + u + π / 2) := by
    have hsq := sin_sq_add_cos_sq u
    ext k
    fin_cases k <;>
      simp [polar, cos_add, sin_add, cos_two_mul, sin_two_mul]
    · linear_combination (4 * cos φ) * hsq
    · linear_combination (4 * sin φ) * hsq
  rw [dist_eq_norm, e, norm_smul, Net.norm_dir, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (four_pos (α := ℝ))]

variable {ring} in
/-- **A disc sees only the arcs next to its site.** -/
theorem abs_le_or_le_of_dist_le {i : Fin 4} {d : ℝ}
    (h : dist (polar !₂[4, 3] 2 (vertexAngle i + d)) (centre i) ≤ discRadius ring i) :
    |d| ≤ discWidth ring i ∨ 2 * π - discWidth ring i ≤ |d| := by
  rw [centre, dist_polar_polar] at h
  by_contra! hne
  have hb := discWidth_lt_pi_div_two ring i
  have hp := discWidth_pos ring i
  have key : sin (discWidth ring i / 2) < |sin (d / 2)| := by
    have habs : |sin (d / 2)| = sin (|d| / 2) := by
      rcases abs_choice d with e | e <;> rw [e] at hne ⊢
      · exact abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith [e ▸ abs_nonneg d])
          (by linarith [hne.2]))
      · rw [neg_div, sin_neg]
        exact abs_of_nonpos (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [e ▸ abs_nonneg d])
          (by linarith))
    rw [habs]
    rcases le_total (|d| / 2) (π / 2) with hle | hle
    · exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hle (by linarith)
    · rw [← sin_pi_sub (|d| / 2)]
      exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  rw [sin_half_discWidth ring] at key
  linarith

/-- The ray number `1` at the top, and at the bottom of a ring, runs straight up. -/
def IsExit (i : Fin 4) (j : ℕ) : Prop :=
  (i = 1 ∨ ring = true ∧ i = 0) ∧ j = 1

instance (i : Fin 4) (j : ℕ) : Decidable (IsExit ring i j) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The first ray of a site runs clockwise, the others counterclockwise. -/
def raySign (j : ℕ) : ℝ :=
  if j = 0 then -1 else 1

theorem raySign_mul_self (j : ℕ) : raySign j * raySign j = 1 := by
  unfold raySign
  split_ifs <;> norm_num

/-- The angle on the loop of the point of a ray at the radius `ρ`. -/
def rayTime (i : Fin 4) (j : ℕ) (ρ : ℝ) : ℝ :=
  vertexAngle i + raySign j * (2 * arcsin (ρ / 4))

/-- The angle of a ray at the radius `ρ`. -/
def rayAngle (i : Fin 4) (j : ℕ) (ρ : ℝ) : ℝ :=
  if IsExit ring i j then π / 2 else vertexAngle i + raySign j * (π / 2 + arcsin (ρ / 4))

/-- The rays in the window. -/
def windowRay (i : Fin 4) (j : ℕ) (ρ : ℝ) : Plane :=
  fromDisc (polar (centre i) ρ (rayAngle ring i j ρ))

theorem polar_rayAngle {i : Fin 4} {j : ℕ} (h : ¬ IsExit ring i j) {ρ : ℝ} (hρ : |ρ| ≤ 4) :
    polar (centre i) ρ (rayAngle ring i j ρ) = polar !₂[4, 3] 2 (rayTime i j ρ) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hρ
  rw [rayAngle, if_neg h, rayTime, centre]
  set α := arcsin (ρ / 4) with hα
  set φ := vertexAngle i
  have hs : ρ = 4 * sin α := by
    rw [hα, sin_arcsin (by linarith) (by linarith)]
    ring
  have hsq := sin_sq_add_cos_sq α
  rw [hs]
  rcases (show raySign j = -1 ∨ raySign j = 1 by unfold raySign; split_ifs <;> simp) with e | e <;>
    rw [e] <;> ext k <;> fin_cases k <;>
    simp [polar, cos_add, sin_add, cos_two_mul, sin_two_mul]
  · linear_combination -(4 * cos φ) * hsq
  · linear_combination -(4 * sin φ) * hsq
  · linear_combination -(4 * cos φ) * hsq
  · linear_combination -(4 * sin φ) * hsq

/-- The rays run along the loop. -/
theorem windowRay_eq_loop {i : Fin 4} {j : ℕ} (h : ¬ IsExit ring i j) {ρ : ℝ} (hρ : |ρ| ≤ 4) :
    windowRay ring i j ρ = loop (rayTime i j ρ) := by
  rw [windowRay, polar_rayAngle ring h hρ, ← loop_eq_fromDisc]

/-- The exit runs straight up. -/
theorem windowRay_exit {i : Fin 4} {j : ℕ} (h : IsExit ring i j) (ρ : ℝ) :
    windowRay ring i j ρ = !₂[0, place i 1 + ρ] := by
  rw [windowRay, rayAngle, if_pos h, centre]
  rcases h.1 with rfl | ⟨-, rfl⟩ <;> ext k <;> fin_cases k <;>
    simp [fromDisc, polar, vertexAngle, place] <;> ring

/-- Up on a ray at the bottom and the top, down at the highest points. -/
def rise : Fin 4 → ℝ :=
  ![1, 1, -1, -1]

/-- Along a ray the loop rises, or falls. -/
theorem rise_loopVel_pos {i : Fin 4} {j : ℕ} {d : ℝ} (hd : d ∈ Ioc 0 (discWidth ring i)) :
    0 < rise i * (raySign j * loopVel (vertexAngle i + raySign j * d) 1) := by
  have hd0 : d < π / 2 := hd.2.trans_lt (discWidth_lt_pi_div_two ring i)
  have hd' : i ≠ 0 → d < π / 6 := fun hi => hd.2.trans_lt (discWidth_lt_pi_div_six ring (Or.inr hi))
  have hsin : 0 < sin d := sin_pos_of_pos_of_lt_pi hd.1 (by linarith [pi_pos])
  have hcos : 0 < cos d := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hd.1], hd0⟩
  have hlarge : i ≠ 0 → 1 / 2 < cos d := fun hi => by
    rw [← cos_pi_div_three]
    exact cos_lt_cos_of_nonneg_of_le_pi hd.1.le (by linarith [pi_pos])
      (by linarith [hd' hi, pi_pos])
  have hsmall : i ≠ 0 → sin d < 1 / 2 := fun hi => by
    rw [← sin_pi_div_six]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos, hd.1]) (by linarith [pi_pos])
      (hd' hi)
  have h32 : √3 < 2 := (sqrt_lt' two_pos).2 (by norm_num)
  have h30 : 1 < √3 := (lt_sqrt zero_le_one).2 (by norm_num)
  have h3 := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hsq := sin_sq_add_cos_sq d
  have e : cos (5 * π / 6) = -(√3 / 2) ∧ sin (5 * π / 6) = 1 / 2 := by
    rw [show 5 * π / 6 = π - π / 6 by ring]
    simp
  rcases (show raySign j = -1 ∨ raySign j = 1 by
    unfold raySign; split_ifs <;> simp) with hs | hs <;>
    rw [hs] <;> fin_cases i <;>
    simp [rise, loopVel, vertexAngle, cos_add, sin_add, e.1, e.2]
  all_goals first
    | nlinarith [mul_pos hsin hcos, hlarge (by decide), hsmall (by decide)]
    | nlinarith [mul_pos hsin hcos]
    | (have hc : 1 - cos d < sin d := by nlinarith [hlarge (by decide), hsmall (by decide)]
       have hA : 0 < √3 * sin d - (1 - cos d) := by nlinarith
       have hB : 0 < √3 * cos d - sin d := by nlinarith [hlarge (by decide), hsmall (by decide)]
       have hC : 0 < √3 * sin d + (1 - cos d) := by nlinarith [cos_le_one d]
       have hD : 0 < √3 * cos d + sin d := by nlinarith
       nlinarith [mul_pos hA hB, mul_pos hA hD, mul_pos hC hB, mul_pos hC hD])

/-- **The height along a ray.** -/
theorem strictMonoOn_rise_height (i : Fin 4) (j : ℕ) :
    StrictMonoOn (fun d => rise i * height (sin (vertexAngle i + raySign j * d)))
      (Icc 0 (discWidth ring i)) := by
  have hd : ∀ d, HasDerivAt (fun d => rise i * height (sin (vertexAngle i + raySign j * d)))
      (rise i * (raySign j * loopVel (vertexAngle i + raySign j * d) 1)) d := fun d => by
    have h1 : HasDerivAt (fun d => vertexAngle i + raySign j * d) (raySign j) d := by
      simpa using ((hasDerivAt_id' d).const_mul (raySign j)).const_add (vertexAngle i)
    have h2 := ((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _
      (hasDerivAt_loop (vertexAngle i + raySign j * d))).comp d h1
    refine ((h2.congr_deriv (mul_comm _ _)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u => ?_)).const_mul (rise i)
    exact (loop_one_apply _).symm
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun d _ => (hd d).continuousAt.continuousWithinAt) fun d hd' => ?_
  rw [interior_Icc] at hd'
  rw [(hd d).deriv]
  exact rise_loopVel_pos ring ⟨hd'.1, hd'.2.le⟩

/-- The sine of the loop at the bottom of the field. -/
def fieldBottom : ℝ :=
  (1 - √5) / 2

/-- The sine of the loop at the top of the field. -/
def fieldTop : ℝ :=
  (1 - √3) / 2

theorem fieldBottom_mem : fieldBottom ∈ Ioo (-(5 / 8) : ℝ) (-(3 / 5)) := by
  have h1 : √5 < 9 / 4 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  have h2 : 11 / 5 < √5 := (lt_sqrt (by norm_num)).2 (by norm_num)
  constructor <;> simp only [fieldBottom] <;> linarith

theorem fieldTop_mem : fieldTop ∈ Ioo (-(3 / 8) : ℝ) (-(9 / 25)) := by
  have h1 : √3 < 7 / 4 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  have h2 : 43 / 25 < √3 := (lt_sqrt (by norm_num)).2 (by norm_num)
  constructor <;> simp only [fieldTop] <;> linarith

theorem height_fieldBottom : height fieldBottom = 3 := by
  have h := sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  simp only [height, fieldBottom]
  linear_combination -(1 / 2 : ℝ) * h

theorem height_fieldTop : height fieldTop = 4 := by
  have h := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  simp only [height, fieldTop]
  linear_combination -(1 / 2 : ℝ) * h

/-- The angles of the slots on the loop, beside the exit. -/
def slotTime (i : Fin 4) (j : ℕ) : ℝ :=
  ![if j = 0 then (if ring then -π + arcsin (24 / 25) else -π - arcsin fieldTop)
      else arcsin (-(24 / 25)),
    if j = 0 then arcsin (24 / 25) else π - arcsin (24 / 25),
    if j = 0 then π - arcsin (3 / 5) else π - arcsin (2 / 5),
    if j = 0 then arcsin (2 / 5) else arcsin (3 / 5)] i

/-- The height of a slot. -/
def slotHeight (i : Fin 4) (j : ℕ) : ℝ :=
  ![if j = 0 ∧ ring = false then 4 else 773 / 625, 3173 / 625, 137 / 25, 137 / 25] i

/-- The angle from the site to the slot. -/
def slotWidth (i : Fin 4) (j : ℕ) : ℝ :=
  raySign j * (slotTime ring i j - vertexAngle i)

/-- The radii of the slots. -/
def slotRadius (i : Fin 4) (j : ℕ) : ℝ :=
  if IsExit ring i j then slotHeight ring i j - place i 1 else 4 * sin (slotWidth ring i j / 2)

/-- The sines of the slots. -/
theorem sin_arcsin_slot :
    sin (arcsin fieldTop) = fieldTop ∧ sin (arcsin (24 / 25 : ℝ)) = 24 / 25 ∧
      sin (arcsin (3 / 5 : ℝ)) = 3 / 5 ∧ sin (arcsin (2 / 5 : ℝ)) = 2 / 5 :=
  ⟨sin_arcsin (by linarith [fieldTop_mem.1]) (by linarith [fieldTop_mem.2]),
    sin_arcsin (by norm_num) (by norm_num), sin_arcsin (by norm_num) (by norm_num),
    sin_arcsin (by norm_num) (by norm_num)⟩

theorem loop_slotTime_one (i : Fin 4) (j : ℕ) : loop (slotTime ring i j) 1 = slotHeight ring i j :=
    by
  rw [loop_one_apply]
  obtain ⟨e0, e1, e2, e3⟩ := sin_arcsin_slot
  fin_cases i <;> cases ring <;> simp [slotTime, slotHeight] <;> split_ifs <;>
    (try simp [sin_sub, sin_add, e0, e1, e2, e3, height_fieldTop]) <;> norm_num [height]

/-- The slots are nearer to their sites than the edges of the discs. -/
theorem cos_discWidth_lt (i : Fin 4) (j : ℕ) :
    cos (discWidth ring i) < cos (slotTime ring i j - vertexAngle i) := by
  obtain ⟨hb, hb'⟩ := fieldTop_mem
  obtain ⟨e0, e1, e2, e3⟩ := sin_arcsin_slot
  have hs3 : 17 / 10 < √3 := (lt_sqrt (by norm_num)).2 (by norm_num)
  have hs21 : 9 / 2 < √21 := (lt_sqrt (by norm_num)).2 (by norm_num)
  have hs : 153 / 20 < √21 * √3 :=
    lt_of_eq_of_lt (by norm_num : (153 / 20 : ℝ) = 9 / 2 * (17 / 10))
      (mul_lt_mul'' hs21 hs3 (by norm_num) (by norm_num))
  have h21 : √(1 - (2 / 5 : ℝ) ^ 2) = √21 / 5 := by
    rw [show (1 - (2 / 5 : ℝ) ^ 2) = 21 / 5 ^ 2 by norm_num, sqrt_div (by norm_num),
      sqrt_sq (by norm_num)]
  have h45 : √(1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    rw [show (1 - (3 / 5 : ℝ) ^ 2) = (4 / 5) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have hc : cos (5 * π / 6) = -(√3 / 2) ∧ sin (5 * π / 6) = 1 / 2 := by
    rw [show 5 * π / 6 = π - π / 6 by ring]
    simp
  rw [cos_discWidth ring]
  fin_cases i <;> cases ring <;>
    simp [slotTime, vertexAngle, discRadius] <;> split_ifs <;>
    (try simp [cos_add, cos_sub, sin_add, sin_sub, e0, e1, e2, e3, cos_arcsin, h21, h45, hc.1,
        hc.2]) <;>
    linarith

theorem slotWidth_mem (i : Fin 4) (j : ℕ) :
    slotWidth ring i j ∈ Ioo 0 (discWidth ring i) := by
  have key : cos (discWidth ring i) < cos (slotTime ring i j - vertexAngle i) ∧
      0 < slotWidth ring i j ∧ slotWidth ring i j ≤ π := by
    refine ⟨cos_discWidth_lt ring i j, ?_⟩
    obtain ⟨hb, hb'⟩ := fieldTop_mem
    have a1 := neg_pi_div_two_lt_arcsin.2 (show -1 < fieldTop by linarith)
    have a2 : arcsin fieldTop ≤ 0 := arcsin_nonpos.2 (by linarith)
    have a3 : arcsin (24 / 25 : ℝ) < π / 2 := arcsin_lt_pi_div_two.2 (by norm_num)
    have a4 : 0 ≤ arcsin (24 / 25 : ℝ) := arcsin_nonneg.2 (by norm_num)
    have a5 : π / 6 < arcsin (3 / 5 : ℝ) :=
      (lt_arcsin_iff_sin_lt' ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).2
        (by rw [sin_pi_div_six]; norm_num)
    have a6 : arcsin (2 / 5 : ℝ) < π / 6 :=
      (arcsin_lt_iff_lt_sin' ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).2
        (by rw [sin_pi_div_six]; norm_num)
    have a7 : 0 ≤ arcsin (2 / 5 : ℝ) := arcsin_nonneg.2 (by norm_num)
    have a8 := arcsin_le_pi_div_two (3 / 5 : ℝ)
    fin_cases i <;> cases ring <;> simp [slotWidth, slotTime, raySign, vertexAngle] <;> split_ifs
        <;>
      constructor <;> linarith [pi_pos]
  obtain ⟨hcos, hpos, hpi⟩ := key
  refine ⟨hpos, not_le.1 fun hle => ?_⟩
  have := cos_le_cos_of_nonneg_of_le_pi (discWidth_pos ring i).le hpi hle
  have e : cos (slotWidth ring i j) = cos (slotTime ring i j - vertexAngle i) := by
    rw [slotWidth]
    unfold raySign
    split_ifs
    · rw [neg_one_mul, cos_neg]
    · rw [one_mul]
  linarith

theorem slotRadius_mem (i : Fin 4) (j : ℕ) :
    slotRadius ring i j ∈ Ioo 0 (discRadius ring i) := by
  unfold slotRadius
  split_ifs with h
  · obtain ⟨rfl | ⟨rfl, rfl⟩, rfl⟩ := h <;> norm_num [slotHeight, discRadius, place]
  · obtain ⟨h0, h1⟩ := slotWidth_mem ring i j
    have hb := discWidth_lt_pi_div_two ring i
    have hlt := sin_lt_sin_of_lt_of_le_pi_div_two (x := slotWidth ring i j / 2)
        (y := discWidth ring i / 2)
      (by linarith) (by linarith) (by linarith)
    rw [sin_half_discWidth ring] at hlt
    exact ⟨mul_pos four_pos (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)), by linarith⟩

theorem rayTime_slotRadius {i : Fin 4} {j : ℕ} (h : ¬ IsExit ring i j) :
    rayTime i j (slotRadius ring i j) = slotTime ring i j := by
  obtain ⟨h0, h1⟩ := slotWidth_mem ring i j
  have hb := discWidth_lt_pi_div_two ring i
  rw [rayTime, slotRadius, if_neg h, mul_div_cancel_left₀ _ four_ne_zero,
    arcsin_sin (by linarith) (by linarith), mul_div_cancel₀ _ two_ne_zero, slotWidth, ← mul_assoc,
    raySign_mul_self, one_mul]
  ring

end DefectTQFT.FRS.CapPiece

end
