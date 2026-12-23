/-
The curves of the filling: they are apart, regular and inside the handlebody.
-/
import Canon.Homfly.GraphBasis.Proofs.Pairing.ClosingCurves
import Canon.Homfly.GraphBasis.Proofs.Pairing.Heights

/-!
# The curves of the filling

At every ordinate the legs of the lower coupon and the two sides of each loop are ordered by
their abscissa as their ports are.  Before its end on the sheet everything lies strictly between
the two sheets over the flat part.

## Main results

* `SkeinStructure.GraphBasis.Pairing.eq_of_lowerLeg_eq`, `lowerLeg_ne_loop`, `eq_of_loop_eq`:
  the strands are embedded and apart.
* `SkeinStructure.GraphBasis.Pairing.deriv_lowerLeg_ne_zero`, `deriv_loop_ne_zero`: they are
  regular, transversally to their normals.
* `SkeinStructure.GraphBasis.Pairing.lowerLeg_mem`, `loop_mem`, `lowerSquare_mem`: they are over
  the flat part, in a box.
-/

open scoped ContDiff Topology
open RibbonGraphB Real Set Filter
open DGGPR.StateSpace.Handlebody (loopProfile loopProfile_of_le loopProfile_of_ge loopProfile_pos
  loopProfile_neg abs_loopProfile_le loopProfile_mid contDiff_loopProfile cos_sq_le_loopProfile_sq
  sin_pi_mul_mem)

noncomputable section

namespace SkeinStructure.GraphBasis.Pairing

/-- The place of a side of a loop at the fan `F`. -/
def loopSide (G n : ℕ) (F : ℝ) (j : Fin G) (e : Bool) : ℝ :=
  (1 - F) * (centre j + (if e then 29 / 20 else -(29 / 20))) +
    F * portPlace G (n + 2 * G) (footPort G n j e)

variable {G n : ℕ} {F : ℝ}

/-- At every fan the legs are to the left of the loops. -/
theorem legSide_lt_loopSide (hF : F ∈ Icc (0 : ℝ) 1) (i : Fin n) (j : Fin G) (e : Bool) :
    legSide G n F i < loopSide G n F j e := by
  refine combination_lt hF ?_ (strictMono_portPlace G _ (rowPort_lt_footPort G n i j e))
  have := (markPlace_mem n i).2
  have := three_le_centre j
  cases e <;> simp <;> linarith

/-- At every fan the sides of the loops keep their order. -/
theorem loopSide_lt_loopSide (hF : F ∈ Icc (0 : ℝ) 1) {j k : Fin G} {e e' : Bool}
    (h : j < k ∨ j = k ∧ e = false ∧ e' = true) : loopSide G n F j e < loopSide G n F k e' := by
  refine combination_lt hF ?_ (strictMono_portPlace G _ (footPort_lt_footPort G n h))
  rcases h with h | ⟨rfl, rfl, rfl⟩
  · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
    cases e <;> cases e' <;>
      simp only [centre, Bool.false_eq_true, if_false, if_true] <;> linarith
  · norm_num

/-- The side of a leg is over the lower coupon. -/
theorem legSide_mem (hF : F ∈ Icc (0 : ℝ) 1) (i : Fin n) :
    legSide G n F i ∈ Icc (-(3 / 4)) (couponRight G) := by
  obtain ⟨a0, a1⟩ := markPlace_mem n i
  obtain ⟨b0, b1⟩ := portPlace_mem G _ (rowPort G n i)
  have := (couponRight_mem G).1
  constructor <;> simp only [legSide] <;> nlinarith [hF.1, hF.2]

/-- The sides of the loops are in the box. -/
theorem loopSide_mem (hF : F ∈ Icc (0 : ℝ) 1) (j : Fin G) (e : Bool) :
    loopSide G n F j e ∈ Icc (-(3 / 4)) (3 * (G : ℝ) + 8 / 5) := by
  obtain ⟨b0, b1⟩ := portPlace_mem G _ (footPort G n j e)
  have := (couponRight_mem G).2
  have hc := three_le_centre j
  have hj : (j : ℝ) + 1 ≤ G := by exact_mod_cast j.2
  have hc' : centre j ≤ 3 * G := by simp only [centre]; linarith
  cases e <;> constructor <;>
    simp only [loopSide, Bool.false_eq_true, if_false, if_true] <;> nlinarith [hF.1, hF.2]

variable (G n)

/-- The weight of the lower fan is between zero and one. -/
theorem lowerFan_mem (y : ℝ) : lowerFan y ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (smoothStep_le_one _ _ _), sub_le_self _ (smoothStep_nonneg _ _ _)⟩

/-- From ordinate `-5/4` on the lower fan does not act. -/
theorem lowerFan_of_ge {y : ℝ} (h : -(5 / 4) ≤ y) : lowerFan y = 0 := by
  simp [lowerFan, smoothStep_of_ge (show (-(3 / 2) : ℝ) < -(5 / 4) by norm_num) h]

/-- The abscissa along a leg of the lower coupon is its side at the fan there. -/
theorem lowerLeg_fst (i : Fin n) (s : ℝ) :
    (lowerLeg G n i s).1 = legSide G n (lowerFan (lowerLegOrdinate s)) i := by
  simp only [lowerLeg, legSide]
  ring

/-- The abscissa along a loop is the mean of its two sides weighted by the profile. -/
theorem loop_fst (j : Fin G) (s : ℝ) :
    (loop G n j s).1 =
      (1 + loopProfile s) / 2 * loopSide G n (lowerFan (loopOrdinate G j s)) j false +
        (1 - loopProfile s) / 2 * loopSide G n (lowerFan (loopOrdinate G j s)) j true := by
  simp only [loop, loopSide, footShift, Bool.false_eq_true, if_false, if_true]
  ring

/-- A loop runs between its two sides. -/
theorem loop_fst_mem (j : Fin G) (s : ℝ) :
    (loop G n j s).1 ∈ Icc (loopSide G n (lowerFan (loopOrdinate G j s)) j false)
      (loopSide G n (lowerFan (loopOrdinate G j s)) j true) := by
  obtain ⟨h0, h1⟩ := abs_le.1 (abs_loopProfile_le s)
  have hlt := loopSide_lt_loopSide (n := n) (lowerFan_mem (loopOrdinate G j s))
    (Or.inr ⟨rfl, rfl, rfl⟩ : j < j ∨ j = j ∧ false = false ∧ true = true)
  rw [loop_fst]
  constructor <;> nlinarith

/-! ### Ordinates -/

/-- The ordinate along a leg of the lower coupon is in `[-3/2, 0]`. -/
theorem lowerLegOrdinate_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    lowerLegOrdinate s ∈ Icc (-(3 / 2) : ℝ) 0 := by
  have h0 := smoothStep_nonneg (1 / 2) (3 / 4) s
  have h1 := smoothStep_le_one (1 / 2) (3 / 4) s
  constructor <;> simp only [lowerLegOrdinate] <;> nlinarith [hs.1, hs.2]

/-- After its start it is above that of the coupon. -/
theorem lowerLegOrdinate_gt {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    -(3 / 2) < lowerLegOrdinate s := by
  have h0 := smoothStep_nonneg (1 / 2) (3 / 4) s
  simp only [lowerLegOrdinate]
  nlinarith [hs.1, hs.2]

/-- Its normal coordinate is under the upper sheet, and on it only at the end. -/
theorem lowerLegDepth_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    lowerLegDepth G s ∈ Icc 0 (sheetHeight G) ∧ (s < 1 → lowerLegDepth G s < sheetHeight G) := by
  have h0 := smoothStep_nonneg (1 / 4) (1 / 2) s
  have h1 := smoothStep_le_one (1 / 4) (1 / 2) s
  have hH := sheetHeight_pos G
  have hp : s * smoothStep (1 / 4) (1 / 2) s ≤ s := mul_le_of_le_one_right hs.1 h1
  refine ⟨⟨mul_nonneg hH.le (mul_nonneg hs.1 h0), mul_le_of_le_one_right hH.le (hp.trans hs.2)⟩,
    fun h => mul_lt_of_lt_one_right hH (hp.trans_lt h)⟩

/-- The heights of the loops are near `13/4`. -/
theorem loopRise_mem (j : Fin G) : loopRise G j ∈ Icc (13 / 4 : ℝ) (163 / 50) := by
  obtain ⟨h0, h1⟩ := stagger_mem G j
  constructor <;> simp only [loopRise] <;> linarith

/-- The ordinates along a loop are in `[-3/2, 88/50]`. -/
theorem loopOrdinate_mem (j : Fin G) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    loopOrdinate G j s ∈ Icc (-(3 / 2) : ℝ) (88 / 50) := by
  obtain ⟨h0, h1⟩ := loopRise_mem G j
  obtain ⟨u0, u1⟩ := sin_pi_mul_mem hs
  constructor <;> simp only [loopOrdinate] <;> nlinarith

/-- A loop is at the level of the coupon at its two feet only. -/
theorem eq_level_of_loopOrdinate_eq (j : Fin G) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : loopOrdinate G j s = -(3 / 2)) : ∃ e, s = level e := by
  have h' : sin (π * s) = 0 := by
    have := (loopRise_mem G j).1
    simp only [loopOrdinate, add_eq_left, mul_eq_zero] at h
    exact h.resolve_left (by linarith)
  rcases eq_or_lt_of_le hs.1 with h0 | h0
  · exact ⟨false, h0.symm⟩
  rcases eq_or_lt_of_le hs.2 with h1 | h1
  · exact ⟨true, h1⟩
  exact absurd h' (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos h0)
    (mul_lt_of_lt_one_right pi_pos h1)).ne'

/-! ### The strands are apart -/

/-- The legs of the lower coupon are embedded and apart. -/
theorem eq_of_lowerLeg_eq {i i' : Fin n} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (h : lowerLeg G n i s = lowerLeg G n i' t) : i = i' ∧ s = t := by
  have hy : lowerLegOrdinate s = lowerLegOrdinate t :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have hz : lowerLegDepth G s = lowerLegDepth G t :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  obtain rfl : s = t := (strictMonoOn_lowerLegHeight (G := G) (c := 1) one_pos).injOn hs ht (by
    simp only [lowerLegHeight, hy, hz])
  have hx := congrArg Prod.fst h
  rw [lowerLeg_fst, lowerLeg_fst] at hx
  rcases lt_trichotomy i i' with hi | hi | hi
  · exact absurd hx (legSide_lt_legSide (lowerFan_mem _) hi).ne
  · exact ⟨hi, rfl⟩
  · exact absurd hx (legSide_lt_legSide (lowerFan_mem _) hi).ne'

/-- A leg of the lower coupon does not meet a loop. -/
theorem lowerLeg_ne_loop (i : Fin n) (j : Fin G) (s t : ℝ) :
    lowerLeg G n i s ≠ loop G n j t := fun h => by
  have hy : lowerLegOrdinate s = loopOrdinate G j t :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have hx := congrArg Prod.fst h
  rw [lowerLeg_fst, hy] at hx
  exact ((legSide_lt_loopSide (lowerFan_mem _) i j false).trans_le
    (loop_fst_mem G n j t).1).ne hx

/-- The sine takes a value on the half turn at mirror points only. -/
theorem eq_or_eq_of_sin_eq {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : sin (π * s) = sin (π * t)) : s = t ∨ t = 1 - s := by
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 / 2 → 0 ≤ b → b ≤ 1 / 2 →
      sin (π * a) = sin (π * b) → a = b := fun a b ha ha' hb hb' he => by
    have := injOn_sin (show π * a ∈ Icc (-(π / 2)) (π / 2) from
      ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩) (show π * b ∈ Icc (-(π / 2)) (π / 2) from
      ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩) he
    exact mul_left_cancel₀ pi_ne_zero this
  have hflip : ∀ a : ℝ, sin (π * a) = sin (π * (1 - a)) := fun a => by
    rw [mul_sub, mul_one, sin_pi_sub]
  rcases le_total s (1 / 2) with a | a <;> rcases le_total t (1 / 2) with b | b
  · exact Or.inl (key s t hs.1 a ht.1 b h)
  · rw [hflip t] at h
    exact Or.inr (by linarith [key s (1 - t) hs.1 a (by linarith [ht.2]) (by linarith) h])
  · rw [hflip s] at h
    exact Or.inr (by linarith [key (1 - s) t (by linarith [hs.2]) (by linarith) ht.1 b h])
  · rw [hflip s, hflip t] at h
    have := key (1 - s) (1 - t) (by linarith [hs.2]) (by linarith) (by linarith [ht.2])
      (by linarith) h
    exact Or.inl (by linarith)

/-- The loops are embedded and apart. -/
theorem eq_of_loop_eq {j k : Fin G} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : loop G n j s = loop G n k t) : j = k ∧ s = t := by
  have hy : loopOrdinate G j s = loopOrdinate G k t :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have hx := congrArg Prod.fst h
  have key : ∀ {j k : Fin G} {s t : ℝ}, j < k → loopOrdinate G j s = loopOrdinate G k t →
      (loop G n j s).1 < (loop G n k t).1 := fun {j k s t} hjk hy => by
    have h1 := (loop_fst_mem G n j s).2
    have h2 := (loop_fst_mem G n k t).1
    rw [← hy] at h2
    exact h1.trans_lt ((loopSide_lt_loopSide (lowerFan_mem _) (Or.inl hjk)).trans_le h2)
  rcases lt_trichotomy j k with hjk | rfl | hjk
  · exact absurd hx (key hjk hy).ne
  · refine ⟨rfl, by_contra fun hst => ?_⟩
    have hsin : sin (π * s) = sin (π * t) := by
      have := (loopRise_mem G j).1
      simpa [loopOrdinate, (show loopRise G j ≠ 0 by linarith)] using hy
    obtain rfl := (eq_or_eq_of_sin_eq hs ht hsin).resolve_left hst
    rw [loop_fst, loop_fst, ← hy] at hx
    have hlt := loopSide_lt_loopSide (n := n) (lowerFan_mem (loopOrdinate G j s))
      (Or.inr ⟨rfl, rfl, rfl⟩ : j < j ∨ j = j ∧ false = false ∧ true = true)
    have hp : loopProfile s = loopProfile (1 - s) := by
      by_contra hne
      exact hne (mul_right_cancel₀ (sub_ne_zero.2 hlt.ne) (by linarith))
    rcases lt_or_gt_of_ne (show s ≠ 1 / 2 from fun e => hst (by rw [e]; norm_num)) with a | a
    · linarith [loopProfile_pos hs.1 a,
        loopProfile_neg (show 1 / 2 < 1 - s by linarith) (by linarith [hs.1])]
    · linarith [loopProfile_neg a hs.2,
        loopProfile_pos (show (0 : ℝ) ≤ 1 - s by linarith [hs.2]) (by linarith)]
  · exact absurd hx (key hjk hy.symm).ne'

/-- A leg meets the coupon at its start only, on the upper base. -/
theorem eq_of_lowerLeg_eq_lowerSquare (i : Fin n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) (h : lowerLeg G n i s = lowerSquare G q) : s = 0 ∧ q.2 = 1 := by
  have hy : lowerLegOrdinate s = -(8 / 5) + q.2 / 10 :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have h1 := hq.2.2
  rcases eq_or_lt_of_le hs.1 with h0 | h0
  · refine ⟨h0.symm, ?_⟩
    rw [← h0, lowerLegOrdinate, smoothStep_of_le (show (1 / 2 : ℝ) < 3 / 4 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)] at hy
    linarith
  · linarith [lowerLegOrdinate_gt ⟨h0, hs.2⟩]

/-- A loop meets the coupon at its feet only, on the upper base. -/
theorem eq_of_loop_eq_lowerSquare (j : Fin G) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) (h : loop G n j s = lowerSquare G q) :
    (∃ e, s = level e) ∧ q.2 = 1 := by
  have hy : loopOrdinate G j s = -(8 / 5) + q.2 / 10 :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have h0 := (loopOrdinate_mem G j hs).1
  have h1 := hq.2.2
  exact ⟨eq_level_of_loopOrdinate_eq G j hs (by linarith), by linarith⟩

/-! ### The strands are regular -/

/-- Along a leg the ordinate or the depth moves. -/
theorem deriv_lowerLeg_ne_zero {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    deriv lowerLegOrdinate s ≠ 0 ∨ deriv (lowerLegDepth G) s ≠ 0 := by
  by_contra h
  push Not at h
  have := deriv_lowerLegHeight_pos (G := G) one_pos hs
  rw [deriv_lowerLegHeight, h.1, h.2] at this
  simp at this

/-- The ordinate and normal parts of the velocity of a leg. -/
theorem deriv_lowerLeg_snd (i : Fin n) (s : ℝ) :
    (deriv (lowerLeg G n i) s).2 = (deriv lowerLegOrdinate s, deriv (lowerLegDepth G) s) := by
  have hd := ((contDiff_lowerLeg G n i).differentiable (by simp) s).hasDerivAt
  have h := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s hd
  exact h.unique ((hasDerivAt_lowerLegOrdinate s).differentiableAt.hasDerivAt.prodMk
    (hasDerivAt_lowerLegDepth G s).differentiableAt.hasDerivAt)

/-- The derivative of the ordinate along a loop. -/
theorem hasDerivAt_loopOrdinate (j : Fin G) (s : ℝ) :
    HasDerivAt (loopOrdinate G j) (loopRise G j * (π * cos (π * s))) s := by
  have h := (((hasDerivAt_sin (π * s)).comp s ((hasDerivAt_id s).const_mul π)).const_mul
    (loopRise G j)).const_add (-(3 / 2) : ℝ)
  exact h.congr_deriv (by simp only [mul_one]; ring)

/-- The ordinate and normal parts of the velocity of a loop. -/
theorem deriv_loop_snd (j : Fin G) (s : ℝ) :
    (deriv (loop G n j) s).2 = (loopRise G j * (π * cos (π * s)), 0) := by
  have hd := ((contDiff_loop G n j).differentiable (by simp) s).hasDerivAt
  have h := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s hd
  exact h.unique ((hasDerivAt_loopOrdinate G j s).prodMk (hasDerivAt_const s (0 : ℝ)))

/-- Along a loop the abscissa or the ordinate moves. -/
theorem deriv_loop_ne_zero (j : Fin G) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (deriv (loop G n j) s).1 ≠ 0 ∨ (deriv (loop G n j) s).2.1 ≠ 0 := by
  have h0 := (loopRise_mem G j).1
  by_cases hc : cos (π * s) = 0
  · refine Or.inl ?_
    obtain rfl : s = 1 / 2 := by
      rcases lt_trichotomy s (1 / 2) with hlt | heq | hgt
      · have := cos_pos_of_mem_Ioo (x := π * s)
          ⟨by nlinarith [pi_pos, hs.1], by nlinarith [pi_pos]⟩
        linarith
      · exact heq
      · have := cos_neg_of_pi_div_two_lt_of_lt (x := π * s)
          (by nlinarith [pi_pos]) (by nlinarith [pi_pos, hs.2])
        linarith
    have hev : (fun t => (loop G n j t).1) =ᶠ[𝓝 (1 / 2 : ℝ)]
        fun t => centre j - 29 / 20 * cos (π * t) := by
      have hO : Continuous (loopOrdinate G j) := by unfold loopOrdinate; fun_prop
      filter_upwards [(hO.tendsto _).eventually (Ioi_mem_nhds
          (show -(5 / 4) < loopOrdinate G j (1 / 2) by
            simp only [loopOrdinate, show π * (1 / 2) = π / 2 by ring, sin_pi_div_two]
            linarith)),
        Ioo_mem_nhds (show (1 / 4 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 3 / 4 by norm_num)]
        with t ht ht'
      simp [loop, lowerFan_of_ge (le_of_lt ht), loopProfile_mid ht'.1.le ht'.2.le]
    have hd := ((contDiff_loop G n j).differentiable (by simp) (1 / 2)).hasDerivAt
    have h1 : HasDerivAt (fun t => (loop G n j t).1) (deriv (loop G n j) (1 / 2)).1 (1 / 2) :=
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt (1 / 2 : ℝ) hd :)
    have h := (((hasDerivAt_cos _).comp (1 / 2 : ℝ)
      ((hasDerivAt_id (1 / 2 : ℝ)).const_mul π)).const_mul (29 / 20 : ℝ)).const_sub (centre j)
    rw [(h1.congr_of_eventuallyEq hev.symm).unique h, id_eq,
      show π * (1 / 2) = π / 2 by ring, sin_pi_div_two]
    simp [pi_ne_zero]
  · refine Or.inr ?_
    rw [deriv_loop_snd]
    exact mul_ne_zero (by linarith) (mul_ne_zero pi_ne_zero hc)

/-! ### The filling is over the flat part -/

/-- A band below the holes is flat. -/
theorem mem_flat_of_mem_band {x y : ℝ} (hx : x ∈ Icc (-(3 / 4)) (couponRight G))
    (hy : y ∈ Icc (-(8 / 5) : ℝ) 0) (hy' : y ≤ -(5 / 4) ∨ x ≤ 3 / 4) : (x, y) ∈ Model.flat G := by
  rw [mem_flat_iff]
  have hG := Nat.cast_nonneg (α := ℝ) G
  refine ⟨?_, fun k _ => ?_⟩
  · rcases eq_or_ne G 0 with rfl | hG0
    · simp only [couponRight, if_true] at hx
      simp only [Nat.cast_zero]
      nlinarith [hx.1, hx.2, hy.1, hy.2]
    · have h1 : (1 : ℝ) ≤ G := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hG0)
      simp only [couponRight, hG0, if_false] at hx
      nlinarith [hx.1, hx.2, hy.1, hy.2]
  · have := three_le_centre k
    rcases hy' with h | h <;> nlinarith

/-- A leg of the lower coupon is over the flat part and over the coupon. -/
theorem lowerLeg_mem (i : Fin n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ((lowerLeg G n i s).1, (lowerLeg G n i s).2.1) ∈ Model.flat G ∧
      (lowerLeg G n i s).1 ∈ Icc (-(3 / 4)) (couponRight G) := by
  have hy := lowerLegOrdinate_mem hs
  have hx : (lowerLeg G n i s).1 ∈ Icc (-(3 / 4)) (couponRight G) := by
    rw [lowerLeg_fst]
    exact legSide_mem (lowerFan_mem _) i
  refine ⟨mem_flat_of_mem_band G hx ⟨le_trans (by norm_num) hy.1, hy.2⟩ ?_, hx⟩
  rcases le_total (lowerLegOrdinate s) (-(5 / 4)) with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    rw [lowerLeg_fst, lowerFan_of_ge h]
    simp only [legSide, sub_zero, one_mul, zero_mul, add_zero]
    linarith [(markPlace_mem n i).2]

/-- The lower coupon is over the flat part below the holes. -/
theorem lowerSquare_mem {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ((lowerSquare G q).1, (lowerSquare G q).2.1) ∈ Model.flat G ∧
      (lowerSquare G q).1 ∈ Icc (-(3 / 4)) (couponRight G) ∧
      (lowerSquare G q).2.1 ∈ Icc (-(8 / 5) : ℝ) (-(3 / 2)) := by
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := hq
  have := (couponRight_mem G).1
  have hx : (lowerSquare G q).1 ∈ Icc (-(3 / 4)) (couponRight G) := by
    constructor <;> simp only [lowerSquare] <;> nlinarith
  have hy : (lowerSquare G q).2.1 ∈ Icc (-(8 / 5) : ℝ) (-(3 / 2)) := by
    constructor <;> simp only [lowerSquare] <;> linarith
  exact ⟨mem_flat_of_mem_band G hx ⟨hy.1, hy.2.trans (by norm_num)⟩
    (Or.inl (hy.2.trans (by norm_num))), hx, hy⟩

/-- A loop is over the flat part and in the box. -/
theorem loop_mem (j : Fin G) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ((loop G n j s).1, (loop G n j s).2.1) ∈ Model.flat G ∧
      (loop G n j s).1 ∈ Icc (-(3 / 4)) (3 * (G : ℝ) + 8 / 5) := by
  obtain ⟨hy0, hy1⟩ := loopOrdinate_mem G j hs
  obtain ⟨hm0, hm1⟩ := loop_fst_mem G n j s
  have hF := lowerFan_mem (loopOrdinate G j s)
  have hx0 := (loopSide_mem (n := n) hF j false).1.trans hm0
  have hx1 := hm1.trans (loopSide_mem (n := n) hF j true).2
  refine ⟨?_, hx0, hx1⟩
  have hG : (1 : ℝ) ≤ G := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 (by
    intro h; exact (Fin.cast h j).elim0))
  rw [mem_flat_iff]
  show (loop G n j s).1 ^ 2 + loopOrdinate G j s ^ 2 < _ ∧ ∀ k < G,
    3 / 2 < ((loop G n j s).1 - centre k) ^ 2 + loopOrdinate G j s ^ 2
  refine ⟨by nlinarith, fun k _ => ?_⟩
  rcases le_total (loopOrdinate G j s) (-(5 / 4)) with h | h
  · nlinarith [sq_nonneg ((loop G n j s).1 - centre k)]
  obtain ⟨p0, p1⟩ := abs_le.1 (abs_loopProfile_le s)
  have hx : (loop G n j s).1 = centre j - 29 / 20 * loopProfile s := by
    simp [loop, lowerFan_of_ge h]
  rw [hx]
  rcases eq_or_ne k (j : ℕ) with rfl | hkj
  · have hc := cos_sq_le_loopProfile_sq hs
    rw [cos_sq'] at hc
    obtain ⟨r0, r1⟩ := loopRise_mem G j
    obtain ⟨u0, u1⟩ := sin_pi_mul_mem hs
    simp only [loopOrdinate]
    set u := sin (π * s)
    set H := loopRise G j
    have hA : (0 : ℝ) < H ^ 2 - 841 / 400 := by nlinarith
    have hB : (0 : ℝ) < (841 / 400 + 9 / 4 - 3 / 2) * (H ^ 2 - 841 / 400) - 9 / 4 * H ^ 2 := by
      nlinarith
    have key : 0 < (H ^ 2 - 841 / 400) * ((H ^ 2 - 841 / 400) * u ^ 2 - 3 * H * u +
        (841 / 400 + 9 / 4 - 3 / 2)) := by
      nlinarith [sq_nonneg ((H ^ 2 - 841 / 400) * u - 3 / 2 * H)]
    have := (pos_iff_pos_of_mul_pos key).1 hA
    nlinarith
  · have hd : 1 ≤ |(j : ℝ) - k| := by
      rcases lt_or_gt_of_ne hkj with hlt | hlt
      · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast hlt
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hlt
        rw [abs_of_nonpos (by linarith)]
        linarith
    have h155 : 155 / 100 ≤ |centre j - 29 / 20 * loopProfile s - centre k| := by
      simp only [centre]
      rcases le_abs'.1 hd with hd | hd
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    nlinarith [sq_abs (centre j - 29 / 20 * loopProfile s - centre k)]

end SkeinStructure.GraphBasis.Pairing

end
