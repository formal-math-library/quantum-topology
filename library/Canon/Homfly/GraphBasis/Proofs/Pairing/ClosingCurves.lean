/-
The curves of the closing: they are apart, regular and off the handlebody.
-/
import Canon.DGGPR.Proofs.Spanning.Neck.RowSphere
import Canon.Homfly.GraphBasis.Proofs.Existence.Lift
import Canon.Homfly.GraphBasis.Proofs.Pairing.Curves

/-!
# The curves of the closing

At every ordinate the strands of the closing are ordered by their abscissa as their ports are:
the legs first, then the two sides of each hook, hole by hole.

## Main results

* `SkeinStructure.GraphBasis.Pairing.eq_of_upperLeg_eq`, `upperLeg_ne_hook`, `eq_of_hook_eq`:
  the strands are embedded and apart.
* `SkeinStructure.GraphBasis.Pairing.deriv_upperLeg_ne_zero`, `deriv_hook_ne_zero`: they are
  regular, transversally to their normals.
* `SkeinStructure.GraphBasis.Pairing.upperLeg_notMem_solid`, `hook_notMem_solid`,
  `upperSquare_notMem_solid`: they are off the handlebody.
-/

open scoped ContDiff Topology
open RibbonGraphB Real Set Filter
open DGGPR.Spanning (legPlace strictMono_legPlace legPlace_mem_Ioo)
open DGGPR.StateSpace.Handlebody (loopProfile loopProfile_of_le loopProfile_of_ge loopProfile_pos
  loopProfile_neg abs_loopProfile_le loopProfile_mid contDiff_loopProfile)

noncomputable section

namespace SkeinStructure.GraphBasis

variable (G : ℕ)

/-- The sheets are at most one from the middle plane. -/
theorem sheetHeight_le_one : sheetHeight G ≤ 1 := by
  have hb : ∀ t, expNegInvGlue t ≤ 1 := fun t => by
    unfold expNegInvGlue
    split_ifs with h
    · exact zero_le_one
    · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (not_le.1 h).le))
  rw [sheetHeight, Real.sqrt_le_one]
  have := hb (expNegInvGlue 1)
  linarith [(Canon.StandardCollar.level_spec G).1, show Canon.HandlebodyProfile.edge ≤ 1 from this]

/-- Outside the vertical range of the handlebody a point is off it. -/
theorem notMem_solid_of_lt_abs {p : ℝ × ℝ × ℝ} (h : sheetHeight G < |p.2.2|) :
    p ∉ Model.solid G := by
  rw [mem_solid_iff, not_le]
  refine lt_of_le_of_lt (b := sheetHeight G ^ 2) ?_ ?_
  · rw [sheetProfile, sq_sheetHeight]
    exact sub_le_sub_right (Canon.HandlebodyProfile.profile_le_edge G _) _
  · rw [← sq_abs p.2.2]
    exact pow_lt_pow_left₀ h (sheetHeight_pos G).le two_ne_zero

/-- Beyond the disc a point is off the handlebody. -/
theorem notMem_solid_of_lt_ordinate {p : ℝ × ℝ × ℝ} (h : 3 * (G : ℝ) + 2 < p.2.1) :
    p ∉ Model.solid G := fun hp => by
  rw [mem_solid_iff] at hp
  have h' := ((sheetProfile_nonneg_iff G).1 ((sq_nonneg _).trans hp)).1
  simp only [discSq] at h'
  nlinarith [(rimGap_mem G).1, sq_nonneg p.1, Nat.cast_nonneg (α := ℝ) G]

/-- In a hole a point is off the handlebody. -/
theorem notMem_solid_of_mem_hole {p : ℝ × ℝ × ℝ} {j : ℕ} (hj : j < G)
    (h : (p.1 - centre j) ^ 2 + p.2.1 ^ 2 < 1) : p ∉ Model.solid G := fun hp => by
  rw [mem_solid_iff] at hp
  have h' := ((sheetProfile_nonneg_iff G).1 ((sq_nonneg _).trans hp)).2 j hj
  linarith [(holeSq_mem G).1]

namespace Pairing

variable (n : ℕ)

/-! ### Places -/

/-- The right end of the coupons is to the right of the marks and inside the box. -/
theorem couponRight_mem : 3 / 4 ≤ couponRight G ∧ couponRight G ≤ 3 * G + 8 / 5 := by
  have := Nat.cast_nonneg (α := ℝ) G
  unfold couponRight
  split_ifs <;> constructor <;> linarith

/-- The places on a base of a coupon increase. -/
theorem strictMono_portPlace (m : ℕ) : StrictMono (portPlace G m) := fun i j h => by
  have := (couponRight_mem G).1
  exact add_lt_add_right (mul_lt_mul_of_pos_right (strictMono_legPlace m h) (by linarith)) _

/-- The places on a base are strictly between its ends. -/
theorem portPlace_mem (m : ℕ) (i : Fin m) :
    portPlace G m i ∈ Ioo (-(3 / 4) : ℝ) (couponRight G) := by
  obtain ⟨h0, h1⟩ := legPlace_mem_Ioo m i
  have := (couponRight_mem G).1
  constructor <;> simp only [portPlace] <;> nlinarith

/-- The marks are strictly within a half of the middle. -/
theorem markPlace_mem (i : Fin n) : markPlace n i ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by
  obtain ⟨h0, h1⟩ := legPlace_mem_Ioo n i
  constructor <;> simp only [markPlace] <;> linarith

/-- The places of the marks increase. -/
theorem strictMono_markPlace : StrictMono (markPlace n) := fun _ _ h =>
  add_lt_add_right (strictMono_legPlace n h) _

/-- The ports of the row come before those of the feet. -/
theorem rowPort_lt_footPort (i : Fin n) (j : Fin G) (e : Bool) :
    rowPort G n i < footPort G n j e := by
  show (i : ℕ) < n + 2 * j + e.toNat
  omega

/-- The ports of the feet come hole by hole, the left foot first. -/
theorem footPort_lt_footPort {j k : Fin G} {e e' : Bool}
    (h : j < k ∨ j = k ∧ e = false ∧ e' = true) : footPort G n j e < footPort G n k e' := by
  show n + 2 * (j : ℕ) + e.toNat < n + 2 * k + e'.toNat
  rcases h with h | ⟨rfl, rfl, rfl⟩
  · have : (j : ℕ) < k := h
    cases e <;> simp <;> omega
  · simp

/-- The place of a side of a hook at the fan `F`. -/
def hookSide (F : ℝ) (j : Fin G) (e : Bool) : ℝ :=
  (1 - F) * (centre j + (if e then 1 / 3 else -(1 / 4))) +
    F * portPlace G (n + 2 * G) (footPort G n j e)

/-- The place of a leg at the fan `F`. -/
def legSide (F : ℝ) (i : Fin n) : ℝ :=
  (1 - F) * markPlace n i + F * portPlace G (n + 2 * G) (rowPort G n i)

/-- An affine combination keeps a strict order. -/
theorem combination_lt {F a a' b b' : ℝ} (hF : F ∈ Icc (0 : ℝ) 1) (ha : a < a') (hb : b < b') :
    (1 - F) * a + F * b < (1 - F) * a' + F * b' := by
  rcases eq_or_lt_of_le hF.1 with rfl | h
  · simpa using ha
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ha.le (sub_nonneg.2 hF.2))
      (mul_lt_mul_of_pos_left hb h)

variable {G n} {F : ℝ}

/-- At every fan the legs keep their order. -/
theorem legSide_lt_legSide (hF : F ∈ Icc (0 : ℝ) 1) {i i' : Fin n} (h : i < i') :
    legSide G n F i < legSide G n F i' :=
  combination_lt hF (strictMono_markPlace n h) (strictMono_portPlace G _ h)

/-- At every fan the legs are to the left of the hooks. -/
theorem legSide_lt_hookSide (hF : F ∈ Icc (0 : ℝ) 1) (i : Fin n) (j : Fin G) (e : Bool) :
    legSide G n F i < hookSide G n F j e := by
  refine combination_lt hF ?_ (strictMono_portPlace G _ (rowPort_lt_footPort G n i j e))
  have := (markPlace_mem n i).2
  have := three_le_centre j
  cases e <;> simp <;> linarith

/-- At every fan the sides of the hooks keep their order. -/
theorem hookSide_lt_hookSide (hF : F ∈ Icc (0 : ℝ) 1) {j k : Fin G} {e e' : Bool}
    (h : j < k ∨ j = k ∧ e = false ∧ e' = true) : hookSide G n F j e < hookSide G n F k e' := by
  refine combination_lt hF ?_ (strictMono_portPlace G _ (footPort_lt_footPort G n h))
  rcases h with h | ⟨rfl, rfl, rfl⟩
  · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
    cases e <;> cases e' <;>
      simp only [centre, Bool.false_eq_true, if_false, if_true] <;> linarith
  · norm_num

/-- The left side of a hook is to the left of its right side. -/
theorem hookSide_false_le_true (hF : F ∈ Icc (0 : ℝ) 1) (j : Fin G) :
    hookSide G n F j false < hookSide G n F j true :=
  hookSide_lt_hookSide hF (Or.inr ⟨rfl, rfl, rfl⟩)

variable (G n)

/-- The weight of the upper fan is between zero and one. -/
theorem upperFan_mem (y : ℝ) : upperFan G y ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩

/-- Well below the upper coupon its fan does not act. -/
theorem upperFan_of_le {y : ℝ} (h : y ≤ 15 / 16 * upperLevel G) : upperFan G y = 0 :=
  smoothStep_of_le (by linarith [upperLevel_pos G]) h

/-- The abscissa along a leg of the upper coupon is its side at the fan there. -/
theorem upperLeg_fst (i : Fin n) (s : ℝ) :
    (upperLeg G n i s).1 = legSide G n (upperFan G (upperLegOrdinate G s)) i := by
  simp only [upperLeg, legSide]
  ring

/-- The abscissa along a hook is the mean of its two sides weighted by the profile. -/
theorem hook_fst (j : Fin G) (s : ℝ) :
    (hook G n j s).1 =
      (1 + hookProfile G s) / 2 * hookSide G n (upperFan G (hookOrdinate G j s)) j false +
        (1 - hookProfile G s) / 2 * hookSide G n (upperFan G (hookOrdinate G j s)) j true := by
  simp only [hook, hookSide, footShift, Bool.false_eq_true, if_false, if_true]
  ring

/-- The profile of a hook is between minus one and one. -/
theorem hookProfile_mem (s : ℝ) : hookProfile G s ∈ Icc (-1 : ℝ) 1 :=
  abs_le.1 (abs_loopProfile_le _)

/-- A hook runs between its two sides. -/
theorem hook_fst_mem (j : Fin G) (s : ℝ) :
    (hook G n j s).1 ∈ Icc (hookSide G n (upperFan G (hookOrdinate G j s)) j false)
      (hookSide G n (upperFan G (hookOrdinate G j s)) j true) := by
  obtain ⟨h0, h1⟩ := hookProfile_mem G s
  have hlt := hookSide_false_le_true (n := n) (upperFan_mem G (hookOrdinate G j s)) j
  rw [hook_fst]
  constructor <;> nlinarith

/-- On the left half of a hook the profile is positive, on the right half negative. -/
theorem hookProfile_pos {s : ℝ} (h : s < 1 / 2) : 0 < hookProfile G s := by
  have hu : (2 * s - 1) / hookWidth G < 0 := div_neg_of_neg_of_pos (by linarith) (hookWidth_pos G)
  rcases le_total 0 ((1 + (2 * s - 1) / hookWidth G) / 2) with h' | h'
  · exact loopProfile_pos h' (by linarith)
  · rw [hookProfile, loopProfile_of_le (by linarith)]; norm_num

/-- On the right half of a hook the profile is negative. -/
theorem hookProfile_neg {s : ℝ} (h : 1 / 2 < s) : hookProfile G s < 0 := by
  have hu : 0 < (2 * s - 1) / hookWidth G := div_pos (by linarith) (hookWidth_pos G)
  rcases le_total ((1 + (2 * s - 1) / hookWidth G) / 2) 1 with h' | h'
  · exact loopProfile_neg (by linarith) h'
  · rw [hookProfile, loopProfile_of_ge (by linarith)]; norm_num

/-! ### Ordinates -/

/-- The staggers are small. -/
theorem stagger_mem (j : Fin G) : stagger G j ∈ Icc (0 : ℝ) (1 / 100) := by
  have hj : (j : ℝ) + 1 ≤ G := by exact_mod_cast j.2
  refine ⟨by unfold stagger; positivity, ?_⟩
  rw [stagger, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- The upper coupon has ordinate four or more. -/
theorem four_le_upperLevel : 4 ≤ upperLevel G := by
  have := Nat.cast_nonneg (α := ℝ) G
  simp only [upperLevel]
  linarith

/-- A hook stays between the middle of its hole and the upper coupon. -/
theorem hookOrdinate_mem (j : Fin G) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    hookOrdinate G j s ∈ Icc 0 (upperLevel G) := by
  obtain ⟨h0, h1⟩ := stagger_mem G j
  have hY := four_le_upperLevel G
  have hu : (2 * s - 1) ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  simp only [hookOrdinate]
  constructor <;> nlinarith [sq_nonneg (2 * s - 1)]

/-- The ordinate along a hook takes a value at mirror parameters only. -/
theorem eq_or_eq_of_hookOrdinate_eq (j : Fin G) {s t : ℝ}
    (h : hookOrdinate G j s = hookOrdinate G j t) : s = t ∨ t = 1 - s := by
  have hY : upperLevel G - stagger G j ≠ 0 := by
    linarith [four_le_upperLevel G, (stagger_mem G j).2]
  simp only [hookOrdinate, add_right_inj, mul_right_inj' hY, sq_eq_sq_iff_eq_or_eq_neg] at h
  rcases h with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- A leg of the upper coupon starts vertically over its mark. -/
theorem upperLegOrdinate_of_le {s : ℝ} (h : s ≤ 1 / 8) : upperLegOrdinate G s = 0 := by
  rw [upperLegOrdinate, smoothStep_of_le (by norm_num) h, mul_zero, mul_zero]

/-- From a quarter on its ordinate is linear in the parameter. -/
theorem upperLegOrdinate_of_ge {s : ℝ} (h : 1 / 4 ≤ s) :
    upperLegOrdinate G s = upperLevel G * s := by
  rw [upperLegOrdinate, smoothStep_of_ge (by norm_num) h, mul_one]

/-- Its ordinate is between zero and that of the upper coupon. -/
theorem upperLegOrdinate_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    upperLegOrdinate G s ∈ Icc 0 (upperLevel G) := by
  have hY := upperLevel_pos G
  have h0 := smoothStep_nonneg (1 / 8) (1 / 4) s
  have h1 := smoothStep_le_one (1 / 8) (1 / 4) s
  have hp : s * smoothStep (1 / 8) (1 / 4) s ≤ 1 := mul_le_one₀ hs.2 h0 h1
  constructor <;> simp only [upperLegOrdinate]
  · exact mul_nonneg hY.le (mul_nonneg hs.1 h0)
  · exact mul_le_of_le_one_right hY.le hp

/-- Up to three quarters its normal coordinate is linear in the parameter. -/
theorem upperLegDepth_of_le {s : ℝ} (h : s ≤ 3 / 4) :
    upperLegDepth G s = sheetHeight G * (1 + s) := by
  simp [upperLegDepth, smoothStep_of_le (show (3 / 4 : ℝ) < 7 / 8 by norm_num) h]

/-- Its normal coordinate is between zero and two. -/
theorem upperLegDepth_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    upperLegDepth G s ∈ Icc (0 : ℝ) 2 := by
  have h0 := smoothStep_nonneg (3 / 4) (7 / 8) s
  have h1 := smoothStep_le_one (3 / 4) (7 / 8) s
  have hH := sheetHeight_pos G
  have hH' := sheetHeight_le_one G
  have ha : sheetHeight G * (1 + s) ∈ Icc (0 : ℝ) 2 := by
    constructor <;> nlinarith [hs.1, hs.2]
  constructor <;> simp only [upperLegDepth]
  · exact mul_nonneg (by linarith) ha.1
  · nlinarith [ha.1, ha.2]

/-- Ordinate and depth determine the parameter of a leg. -/
theorem eq_of_upperLegOrdinate_eq {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (ho : upperLegOrdinate G s = upperLegOrdinate G t)
    (hd : upperLegDepth G s = upperLegDepth G t) : s = t := by
  have hm := monotone_smoothStep (show (1 / 8 : ℝ) < 1 / 4 by norm_num)
  have hY := upperLevel_pos G
  simp only [upperLegOrdinate, mul_right_inj' hY.ne'] at ho
  have key : ∀ a b : ℝ, 0 ≤ a → a < b →
      a * smoothStep (1 / 8) (1 / 4) a = b * smoothStep (1 / 8) (1 / 4) b → b ≤ 1 / 4 := by
    intro a b ha hab he
    by_contra hb
    rw [smoothStep_of_ge (t := b) (by norm_num) (not_le.1 hb).le] at he
    nlinarith [smoothStep_le_one (1 / 8) (1 / 4) a]
  rcases lt_trichotomy s t with h | h | h
  · have := key s t hs.1 h ho
    rw [upperLegDepth_of_le G (by linarith), upperLegDepth_of_le G (by linarith)] at hd
    have := mul_left_cancel₀ (sheetHeight_pos G).ne' hd
    linarith
  · exact h
  · have := key t s ht.1 h ho.symm
    rw [upperLegDepth_of_le G (by linarith), upperLegDepth_of_le G (by linarith)] at hd
    have := mul_left_cancel₀ (sheetHeight_pos G).ne' hd
    linarith

/-! ### The strands are apart -/

/-- The legs of the upper coupon are embedded and apart. -/
theorem eq_of_upperLeg_eq {i i' : Fin n} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (h : upperLeg G n i s = upperLeg G n i' t) : i = i' ∧ s = t := by
  obtain rfl := eq_of_upperLegOrdinate_eq G hs ht (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h)
    (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h)
  have hx := congrArg Prod.fst h
  rw [upperLeg_fst, upperLeg_fst] at hx
  rcases lt_trichotomy i i' with hi | hi | hi
  · exact absurd hx (legSide_lt_legSide (upperFan_mem G _) hi).ne
  · exact ⟨hi, rfl⟩
  · exact absurd hx (legSide_lt_legSide (upperFan_mem G _) hi).ne'

/-- A leg of the upper coupon does not meet a hook. -/
theorem upperLeg_ne_hook (i : Fin n) (j : Fin G) (s t : ℝ) :
    upperLeg G n i s ≠ hook G n j t := fun h => by
  have hy : upperLegOrdinate G s = hookOrdinate G j t :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have hx := congrArg Prod.fst h
  rw [upperLeg_fst, hy] at hx
  exact ((legSide_lt_hookSide (upperFan_mem G _) i j false).trans_le
    (hook_fst_mem G n j t).1).ne hx

/-- The hooks are embedded and apart. -/
theorem eq_of_hook_eq {j k : Fin G} {s t : ℝ} (h : hook G n j s = hook G n k t) :
    j = k ∧ s = t := by
  have hy : hookOrdinate G j s = hookOrdinate G k t :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have hx := congrArg Prod.fst h
  have key : ∀ {j k : Fin G} {s t : ℝ}, j < k → hookOrdinate G j s = hookOrdinate G k t →
      (hook G n j s).1 < (hook G n k t).1 := fun {j k s t} hjk hy => by
    have h1 := (hook_fst_mem G n j s).2
    have h2 := (hook_fst_mem G n k t).1
    rw [← hy] at h2
    exact h1.trans_lt ((hookSide_lt_hookSide (upperFan_mem G _) (Or.inl hjk)).trans_le h2)
  rcases lt_trichotomy j k with hjk | rfl | hjk
  · exact absurd hx (key hjk hy).ne
  · refine ⟨rfl, by_contra fun hst => ?_⟩
    have ht := (eq_or_eq_of_hookOrdinate_eq G j hy).resolve_left hst
    rw [hook_fst, hook_fst, ← hy] at hx
    have hlt := hookSide_false_le_true (n := n) (upperFan_mem G (hookOrdinate G j s)) j
    have hp : hookProfile G s = hookProfile G t := by
      by_contra hne
      exact hne (mul_right_cancel₀ (sub_ne_zero.2 hlt.ne) (by linarith))
    subst ht
    rcases lt_or_gt_of_ne (show s ≠ 1 / 2 from fun e => hst (by rw [e]; norm_num)) with a | a
    · linarith [hookProfile_pos G a, hookProfile_neg G (show 1 / 2 < 1 - s by linarith)]
    · linarith [hookProfile_neg G a, hookProfile_pos G (show 1 - s < 1 / 2 by linarith)]
  · exact absurd hx (key hjk hy.symm).ne'

/-! ### The strands are regular -/

/-- The derivative of the ordinate along a hook. -/
theorem hasDerivAt_hookOrdinate (j : ℕ) (s : ℝ) :
    HasDerivAt (hookOrdinate G j) ((upperLevel G - stagger G j) * (4 * (2 * s - 1))) s := by
  have h := (((((hasDerivAt_id s).const_mul 2).sub_const 1).pow 2).const_mul
    (upperLevel G - stagger G j)).const_add (stagger G j)
  refine h.congr_deriv ?_
  simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

/-- Along a hook the abscissa or the ordinate moves. -/
theorem deriv_hook_ne_zero (j : Fin G) (s : ℝ) :
    (deriv (hook G n j) s).1 ≠ 0 ∨ (deriv (hook G n j) s).2.1 ≠ 0 := by
  have hd := ((contDiff_hook G n j).differentiable (by simp) s).hasDerivAt
  have h1 : HasDerivAt (fun t => (hook G n j t).1) (deriv (hook G n j) s).1 s :=
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s hd :)
  have h2 : HasDerivAt (hookOrdinate G j) (deriv (hook G n j) s).2.1 s :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
      ).hasFDerivAt.comp_hasDerivAt s hd :)
  have hY : (0 : ℝ) < upperLevel G - stagger G j := by
    linarith [four_le_upperLevel G, (stagger_mem G j).2]
  by_cases hs : s = 1 / 2
  · refine Or.inl ?_
    subst hs
    have hev : (fun t => (hook G n j t).1) =ᶠ[𝓝 (1 / 2 : ℝ)]
        fun t => centre j + 1 / 24 - 7 / 24 * cos (π * ((1 + (2 * t - 1) / hookWidth G) / 2)) := by
      have hc : Continuous (hookOrdinate G j) := by unfold hookOrdinate; fun_prop
      have hq : Continuous fun t : ℝ => (1 + (2 * t - 1) / hookWidth G) / 2 := by fun_prop
      filter_upwards [(hc.tendsto _).eventually (Iio_mem_nhds
          (show hookOrdinate G j (1 / 2) < 15 / 16 * upperLevel G by
            simp only [hookOrdinate]
            norm_num
            linarith [four_le_upperLevel G, (stagger_mem G j).2])),
        (hq.tendsto _).eventually (Ioo_mem_nhds
          (show (1 / 4 : ℝ) < (1 + (2 * (1 / 2) - 1) / hookWidth G) / 2 by norm_num)
          (show ((1 + (2 * (1 / 2) - 1) / hookWidth G) / 2 : ℝ) < 3 / 4 by norm_num))]
        with t ht ht'
      simp [hook, hookProfile, upperFan_of_le G (le_of_lt ht), loopProfile_mid ht'.1.le ht'.2.le]
    have hlin : HasDerivAt (fun t : ℝ => π * ((1 + (2 * t - 1) / hookWidth G) / 2))
        (π * (2 / hookWidth G / 2)) (1 / 2) := by
      simpa using (((((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).sub_const 1).div_const
        (hookWidth G)).const_add 1 |>.div_const 2).const_mul π
    have h := (((hasDerivAt_cos _).comp (1 / 2 : ℝ) hlin).const_mul (7 / 24 : ℝ)).const_sub
      (centre j + 1 / 24)
    rw [(h1.congr_of_eventuallyEq hev.symm).unique h,
      show π * ((1 + (2 * (1 / 2) - 1) / hookWidth G) / 2) = π / 2 by ring, sin_pi_div_two]
    simp [pi_ne_zero, (hookWidth_pos G).ne']
  · refine Or.inr ?_
    rw [h2.unique (hasDerivAt_hookOrdinate G j s)]
    exact mul_ne_zero hY.ne' (mul_ne_zero (by norm_num) (fun h => hs (by linarith)))

/-- Before three quarters the normal coordinate grows at a constant rate. -/
theorem deriv_upperLegDepth_of_lt {s : ℝ} (h : s < 3 / 4) :
    deriv (upperLegDepth G) s = sheetHeight G := by
  have e : upperLegDepth G =ᶠ[𝓝 s] fun t => sheetHeight G * (1 + t) :=
    eventually_of_mem (Iio_mem_nhds h) fun t ht => upperLegDepth_of_le G (le_of_lt ht)
  rw [e.deriv_eq]
  simp

/-- After a quarter the ordinate grows at a constant rate. -/
theorem deriv_upperLegOrdinate_of_gt {s : ℝ} (h : 1 / 4 < s) :
    deriv (upperLegOrdinate G) s = upperLevel G := by
  have e : upperLegOrdinate G =ᶠ[𝓝 s] fun t => upperLevel G * t :=
    eventually_of_mem (Ioi_mem_nhds h) fun t ht => upperLegOrdinate_of_ge G (le_of_lt ht)
  rw [e.deriv_eq]
  simp

/-- The ordinate and normal parts of the velocity of a leg. -/
theorem deriv_upperLeg_snd (i : Fin n) (s : ℝ) :
    (deriv (upperLeg G n i) s).2 = (deriv (upperLegOrdinate G) s, deriv (upperLegDepth G) s) := by
  have hd := ((contDiff_upperLeg G n i).differentiable (by simp) s).hasDerivAt
  have h := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s hd
  exact h.unique (((contDiff_upperLegOrdinate G).differentiable (by simp) s).hasDerivAt.prodMk
    ((contDiff_upperLegDepth G).differentiable (by simp) s).hasDerivAt)

/-- Along a leg the ordinate or the depth moves. -/
theorem deriv_upperLeg_ne_zero (i : Fin n) (s : ℝ) :
    (deriv (upperLeg G n i) s).2.1 ≠ 0 ∨ (deriv (upperLeg G n i) s).2.2 ≠ 0 := by
  rw [deriv_upperLeg_snd]
  rcases lt_or_ge s (1 / 2) with h | h
  · refine Or.inr ?_
    rw [deriv_upperLegDepth_of_lt G (show s < 3 / 4 by linarith)]
    exact (sheetHeight_pos G).ne'
  · refine Or.inl ?_
    rw [deriv_upperLegOrdinate_of_gt G (show 1 / 4 < s by linarith)]
    exact (upperLevel_pos G).ne'

/-! ### The closing is off the handlebody -/

/-- After its start a leg of the upper coupon is off the handlebody. -/
theorem upperLeg_notMem_solid (i : Fin n) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    upperLeg G n i s ∉ Model.solid G := by
  rcases lt_or_ge s (3 / 4) with h | h
  · refine notMem_solid_of_lt_abs G ?_
    show _ < |upperLegDepth G s|
    rw [upperLegDepth_of_le G h.le]
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    nlinarith [sheetHeight_pos G, hs.1]
  · refine notMem_solid_of_lt_ordinate G ?_
    show _ < upperLegOrdinate G s
    rw [upperLegOrdinate_of_ge G (by linarith)]
    have := Nat.cast_nonneg (α := ℝ) G
    simp only [upperLevel]
    nlinarith

/-- The upper coupon is off the handlebody. -/
theorem upperSquare_notMem_solid {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    upperSquare G q ∉ Model.solid G := by
  refine notMem_solid_of_lt_ordinate G ?_
  simp only [upperSquare, upperLevel]
  linarith [hq.2.1, Nat.cast_nonneg (α := ℝ) G]

/-- A hook is off the handlebody. -/
theorem hook_notMem_solid (j : Fin G) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    hook G n j s ∉ Model.solid G := by
  have hY := four_le_upperLevel G
  have hw := hookWidth_pos G
  set u := 2 * s - 1 with hu
  rcases le_or_gt |u| (hookWidth G) with h | h
  · refine notMem_solid_of_mem_hole G j.2 ?_
    have hy : hookOrdinate G j s ≤ 3 / 10 := by
      have h2 : u ^ 2 ≤ hookWidth G ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg u) h 2
      have hG : upperLevel G * hookWidth G ^ 2 ≤ 1 / 4 := by
        rw [upperLevel, hookWidth, div_pow, one_pow, mul_one_div, div_le_iff₀ (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) G]
      have := (stagger_mem G j).1
      have := (stagger_mem G j).2
      simp only [hookOrdinate, ← hu]
      nlinarith [sq_nonneg u]
    have hx := hook_fst_mem G n j s
    rw [upperFan_of_le G (hy.trans (by linarith))] at hx
    simp only [hookSide, sub_zero, one_mul, zero_mul, add_zero, Bool.false_eq_true, if_false,
      if_true] at hx
    have hy0 : 0 ≤ (hook G n j s).2.1 := (hookOrdinate_mem G j hs).1
    have hy1 : (hook G n j s).2.1 ≤ 3 / 10 := hy
    nlinarith [hx.1, hx.2]
  · rcases lt_or_ge (hookOrdinate G j s) (3 / 4 * upperLevel G) with hy | hy
    · refine notMem_solid_of_lt_abs G ?_
      show _ < |hookDepth G j s|
      rw [hookDepth, smoothStep_of_le (by linarith) hy.le, sub_zero, mul_one, abs_neg, abs_mul,
        abs_two, abs_div, abs_of_pos (Real.sqrt_pos.2 (by positivity)), ← hu, ← mul_div_assoc,
        lt_div_iff₀ (Real.sqrt_pos.2 (by positivity))]
      calc sheetHeight G * √(u ^ 2 + hookWidth G ^ 2) ≤ 1 * √(u ^ 2 + hookWidth G ^ 2) :=
            mul_le_mul_of_nonneg_right (sheetHeight_le_one G) (Real.sqrt_nonneg _)
        _ < 2 * |u| := by
          rw [one_mul, Real.sqrt_lt' (by linarith)]
          nlinarith [sq_abs u]
    · refine notMem_solid_of_lt_ordinate G ?_
      show _ < hookOrdinate G j s
      simp only [upperLevel] at hy
      linarith [Nat.cast_nonneg (α := ℝ) G]

end Pairing

end SkeinStructure.GraphBasis

end
