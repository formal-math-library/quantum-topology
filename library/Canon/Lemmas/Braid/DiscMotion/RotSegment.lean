import Canon.Lemmas.Braid.DiscMotion.Chamber

/-!
# A rotation path is a product of straight paths

Let two labels `a` and `b` be neighbours in the order `α`, the label `a` on the left.  A
straight path of configurations from the chamber of `α` to the chamber of the order with `a` and
`b` exchanged, along which the point `a` passes below the point `b`, is homotopic to the
counterclockwise rotation path of the two standard punctures concerned, with straight paths in
the two chambers before and after it; if `a` passes above `b`, the rotation is clockwise.  The
proof cuts the rotation path at its middle, where the two punctures are one above the other: the
first half, the second half, and the straight path each stay in a convex set of injective tuples
that contains the middle configuration.

## Main definitions

* `Braid.rotSet α a b u v`: the tuples that respect the order `α` on all pairs of labels other
  than `(a, b)` and in which the vector from the point `a` to the point `b` has a positive
  product with the vector `(u, v)`.

## Main results

* `Braid.segClass_eq_rot`: the class of the straight path across the wall between two
  neighbouring chambers, in terms of the class of a rotation path.
-/

namespace Braid

variable {n : ℕ}

/-! ### The points of a rotation path -/

/-- The sign of a direction of rotation: `1` for the counterclockwise one (`true`) and `-1` for
the clockwise one (`false`). -/
def dirSign (ε : Bool) : ℝ :=
  bif ε then 1 else -1

/-- The square of the sign of a direction is one. -/
theorem dirSign_mul_self (ε : Bool) : dirSign ε * dirSign ε = 1 := by
  cases ε <;> simp [dirSign]

/-- A puncture at the distance `1 / (n + 1)` from the midpoint of a rotation turns rigidly about
the midpoint. -/
theorem rotPoint_of_near {i : Fin (n - 1)} {j : Fin n} {d : ℝ}
    (hd : standardCoord n j - standardMid n i = d / ((n : ℝ) + 1)) (hd1 : |d| = 1) (ε : Bool)
    (s : ℝ) :
    rotPoint n i ε j s = (standardMid n i : ℂ) + ((d / ((n : ℝ) + 1) : ℝ) : ℂ) *
      Complex.exp ((((bif ε then Real.pi else -Real.pi) * s : ℝ) : ℂ) * Complex.I) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hρ : (0 : ℝ) < 2 / ((n : ℝ) + 1) := by positivity
  have h2 : (standardCoord n j : ℂ) - (standardMid n i : ℂ) = ((d / ((n : ℝ) + 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sub, hd]
  have h1 : ‖(standardCoord n j : ℂ) - (standardMid n i : ℂ)‖ ≤ 2 / ((n : ℝ) + 1) / 2 := by
    rw [h2, Complex.norm_real, Real.norm_eq_abs, abs_div, hd1, abs_of_pos hn]
    apply le_of_eq
    field_simp
  rw [rotPoint, DiscTwist.rotate_of_le_half hρ _ h1, h2]

/-- The distance from the left one of the two punctures of a rotation to their midpoint. -/
theorem standardCoord_sub_standardMid_left {i : Fin (n - 1)} {j : Fin n} (hj : (j : ℕ) = i) :
    standardCoord n j - standardMid n i = -1 / ((n : ℝ) + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [standardCoord, standardMid, hj]
  field_simp
  ring

/-- The distance from the right one of the two punctures of a rotation to their midpoint. -/
theorem standardCoord_sub_standardMid_right {i : Fin (n - 1)} {j : Fin n}
    (hj : (j : ℕ) = i + 1) : standardCoord n j - standardMid n i = 1 / ((n : ℝ) + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [standardCoord, standardMid, hj]
  push_cast
  field_simp
  ring

/-- The real part of the left one of the two punctures that a rotation moves. -/
theorem rotPoint_re_left {i : Fin (n - 1)} {j : Fin n} (hj : (j : ℕ) = i) (ε : Bool) (s : ℝ) :
    (rotPoint n i ε j s).re = standardMid n i - Real.cos (Real.pi * s) / ((n : ℝ) + 1) := by
  rw [rotPoint_of_near (standardCoord_sub_standardMid_left hj) (by norm_num), Complex.add_re,
    Complex.ofReal_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  cases ε
  · simp only [cond_false, neg_mul, Real.cos_neg]
    ring
  · simp only [cond_true]
    ring

/-- The imaginary part of the left one of the two punctures that a rotation moves. -/
theorem rotPoint_im_left {i : Fin (n - 1)} {j : Fin n} (hj : (j : ℕ) = i) (ε : Bool) (s : ℝ) :
    (rotPoint n i ε j s).im = -(dirSign ε * Real.sin (Real.pi * s)) / ((n : ℝ) + 1) := by
  rw [rotPoint_of_near (standardCoord_sub_standardMid_left hj) (by norm_num), Complex.add_im,
    Complex.ofReal_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  cases ε
  · simp only [cond_false, neg_mul, Real.sin_neg, dirSign]
    ring
  · simp only [cond_true, dirSign]
    ring

/-- The real part of the right one of the two punctures that a rotation moves. -/
theorem rotPoint_re_right {i : Fin (n - 1)} {j : Fin n} (hj : (j : ℕ) = i + 1) (ε : Bool)
    (s : ℝ) :
    (rotPoint n i ε j s).re = standardMid n i + Real.cos (Real.pi * s) / ((n : ℝ) + 1) := by
  rw [rotPoint_of_near (standardCoord_sub_standardMid_right hj) (by norm_num), Complex.add_re,
    Complex.ofReal_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  cases ε
  · simp only [cond_false, neg_mul, Real.cos_neg]
    ring
  · simp only [cond_true]
    ring

/-- The imaginary part of the right one of the two punctures that a rotation moves. -/
theorem rotPoint_im_right {i : Fin (n - 1)} {j : Fin n} (hj : (j : ℕ) = i + 1) (ε : Bool)
    (s : ℝ) :
    (rotPoint n i ε j s).im = dirSign ε * Real.sin (Real.pi * s) / ((n : ℝ) + 1) := by
  rw [rotPoint_of_near (standardCoord_sub_standardMid_right hj) (by norm_num), Complex.add_im,
    Complex.ofReal_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  cases ε
  · simp only [cond_false, neg_mul, Real.sin_neg, dirSign]
    ring
  · simp only [cond_true, dirSign]
    ring

/-- A rotation does not move the punctures other than the two that it exchanges. -/
theorem rotPoint_of_far {i : Fin (n - 1)} {j : Fin n} (hj : (j : ℕ) ≠ i)
    (hj' : (j : ℕ) ≠ i + 1) (ε : Bool) (s : ℝ) :
    rotPoint n i ε j s = (standardCoord n j : ℂ) :=
  rotate_standardCoord_of_ne n hj hj' (by positivity) (two_div_le_three_div n) _

/-- Where the real parts of the points of a rotation lie: left of the two moving points, between
them, or right of them. -/
theorem rotPoint_re_bounds (i : Fin (n - 1)) (ε : Bool) (j : Fin n) (s : ℝ) :
    ((j : ℕ) < i → (rotPoint n i ε j s).re ≤ standardMid n i - 3 / ((n : ℝ) + 1)) ∧
    (((j : ℕ) = i ∨ (j : ℕ) = i + 1) →
      standardMid n i - 1 / ((n : ℝ) + 1) ≤ (rotPoint n i ε j s).re ∧
        (rotPoint n i ε j s).re ≤ standardMid n i + 1 / ((n : ℝ) + 1)) ∧
    (i + 1 < (j : ℕ) → standardMid n i + 3 / ((n : ℝ) + 1) ≤ (rotPoint n i ε j s).re) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hc1 : Real.cos (Real.pi * s) / ((n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
    div_le_div_of_nonneg_right (Real.cos_le_one _) hn.le
  have hc2 : -(1 / ((n : ℝ) + 1)) ≤ Real.cos (Real.pi * s) / ((n : ℝ) + 1) := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (Real.neg_one_le_cos _) hn.le
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [rotPoint_of_far (by omega) (by omega), Complex.ofReal_re, standardCoord, standardMid,
      ← sub_div, div_le_div_iff_of_pos_right hn]
    have h' : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  · rcases h with h | h
    · rw [rotPoint_re_left h]
      constructor <;> linarith
    · rw [rotPoint_re_right h]
      constructor <;> linarith
  · rw [rotPoint_of_far (by omega) (by omega), Complex.ofReal_re, standardCoord, standardMid,
      ← add_div, div_le_div_iff_of_pos_right hn]
    have h' : ((i : ℕ) : ℝ) + 2 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h
    linarith

/-- Along a rotation the real parts of two points keep their order, unless the points are the
two that the rotation exchanges. -/
theorem rotPoint_re_lt {i : Fin (n - 1)} {x y : Fin n} (hxy : x < y)
    (hne : ¬((x : ℕ) = i ∧ (y : ℕ) = i + 1)) (ε : Bool) (s : ℝ) :
    (rotPoint n i ε x s).re < (rotPoint n i ε y s).re := by
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have h3 : 3 / ((n : ℝ) + 1) = 3 * (1 / ((n : ℝ) + 1)) := by ring
  obtain ⟨hx1, hx2, hx3⟩ := rotPoint_re_bounds i ε x s
  obtain ⟨hy1, hy2, hy3⟩ := rotPoint_re_bounds i ε y s
  have hxy' := Fin.lt_def.1 hxy
  by_cases hxn : (x : ℕ) = i ∨ (x : ℕ) = i + 1
  · have hy : (i : ℕ) + 1 < y := by omega
    have := (hx2 hxn).2
    have := hy3 hy
    linarith
  by_cases hyn : (y : ℕ) = i ∨ (y : ℕ) = i + 1
  · have hx : (x : ℕ) < i := by omega
    have := (hy2 hyn).1
    have := hx1 hx
    linarith
  · rw [rotPoint_of_far (by omega) (by omega), rotPoint_of_far (by omega) (by omega),
      Complex.ofReal_re, Complex.ofReal_re]
    exact standardCoord_strictMono n hxy'

/-! ### The convex sets across a wall -/

/-- The tuples of points of the plane that respect the order `α` of the labels on all pairs
other than `(a, b)`, and in which the vector from the point `a` to the point `b` has a positive
scalar product with the vector `(u, v)`. -/
def rotSet (α : Equiv.Perm (Fin n)) (a b : Fin n) (u v : ℝ) : Set (Fin n → ℂ) :=
  {R | (∀ c d, α c < α d → ¬(c = a ∧ d = b) → (R c).re < (R d).re) ∧
    0 < u * ((R b).re - (R a).re) + v * ((R b).im - (R a).im)}

/-- The sets `rotSet α a b u v` are convex sets of injective tuples. -/
theorem injConvex_rotSet (α : Equiv.Perm (Fin n)) (a b : Fin n) (u v : ℝ) :
    InjConvex (rotSet α a b u v) := by
  refine ⟨fun R hR S hS p q hp hq hpq => ⟨fun c d hcd hne => ?_, ?_⟩, fun R hR c d hcd => ?_⟩
  · simpa using convexComb_lt hp hq hpq (hR.1 c d hcd hne) (hS.1 c d hcd hne)
  · have h := convexComb_lt hp hq hpq hR.2 hS.2
    simp only [Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    linarith
  · by_contra hne
    by_cases hab : (c = a ∧ d = b) ∨ (c = b ∧ d = a)
    · have h := hR.2
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hcd] at h
        simp at h
      · rw [hcd] at h
        simp at h
    · rcases lt_or_gt_of_ne (fun h => hne (α.injective h)) with h | h
      · exact (hR.1 c d h fun h' => hab (Or.inl h')).ne (congrArg Complex.re hcd)
      · exact (hR.1 d c h fun h' => hab (Or.inr ⟨h'.2, h'.1⟩)).ne' (congrArg Complex.re hcd)

/-- A tuple of the chamber of `α` lies in `rotSet α a b u v` as soon as the vector from its
point `a` to its point `b` has a positive product with `(u, v)`. -/
theorem mem_rotSet_of_mem_chamber {α : Equiv.Perm (Fin n)} {a b : Fin n} {u v : ℝ}
    {R : Fin n → ℂ} (hR : R ∈ chamber α)
    (h : 0 < u * ((R b).re - (R a).re) + v * ((R b).im - (R a).im)) : R ∈ rotSet α a b u v :=
  ⟨fun c d hcd _ => hR c d hcd, h⟩

/-- If the labels `a` and `b` are neighbours in the order `α`, a tuple of the chamber of the
order with `a` and `b` exchanged lies in `rotSet α a b u v` as soon as the vector from its point
`a` to its point `b` has a positive product with `(u, v)`. -/
theorem mem_rotSet_of_mem_chamber_adjSwap {i : Fin (n - 1)} {α : Equiv.Perm (Fin n)}
    {a b : Fin n} (ha : (α a : ℕ) = i) (hb : (α b : ℕ) = i + 1) {u v : ℝ} {R : Fin n → ℂ}
    (hR : R ∈ chamber (BraidGroup.adjSwap n i * α))
    (h : 0 < u * ((R b).re - (R a).re) + v * ((R b).im - (R a).im)) : R ∈ rotSet α a b u v := by
  refine ⟨fun c d hcd hne => hR c d ?_, h⟩
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  exact adjSwap_lt_adjSwap_of_lt hcd fun h' => hne
    ⟨α.injective (Fin.ext (h'.1.trans ha.symm)), α.injective (Fin.ext (h'.2.trans hb.symm))⟩

/-- A point of the rotation path of the labels `a` and `b` lies in `rotSet α a b u v`, with `v`
the sign of the direction of the rotation, as soon as the vector `(cos (π s), sin (π s))` has a
positive product with `(u, 1)`. -/
theorem rotPath_mem_rotSet {i : Fin (n - 1)} {α : Equiv.Perm (Fin n)} {a b : Fin n}
    (ha : (α a : ℕ) = i) (hb : (α b : ℕ) = i + 1) (ε : Bool) (s : unitInterval) {u : ℝ}
    (h : 0 < u * Real.cos (Real.pi * s) + Real.sin (Real.pi * s)) :
    (rotPath n i ε α s).1 ∈ rotSet α a b u (dirSign ε) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨fun c d hcd hne => ?_, ?_⟩
  · rw [rotPath_apply, rotPath_apply]
    exact rotPoint_re_lt hcd (fun h' => hne
      ⟨α.injective (Fin.ext (h'.1.trans ha.symm)), α.injective (Fin.ext (h'.2.trans hb.symm))⟩) ε s
  · rw [rotPath_apply, rotPath_apply, rotPoint_re_left ha, rotPoint_re_right hb,
      rotPoint_im_left ha, rotPoint_im_right hb]
    have e : u * (standardMid n i + Real.cos (Real.pi * s) / ((n : ℝ) + 1) -
          (standardMid n i - Real.cos (Real.pi * s) / ((n : ℝ) + 1))) +
        dirSign ε * (dirSign ε * Real.sin (Real.pi * s) / ((n : ℝ) + 1) -
          -(dirSign ε * Real.sin (Real.pi * s)) / ((n : ℝ) + 1)) =
        2 / ((n : ℝ) + 1) * (u * Real.cos (Real.pi * s) +
          dirSign ε * dirSign ε * Real.sin (Real.pi * s)) := by
      ring
    rw [e, dirSign_mul_self, one_mul]
    exact mul_pos (by positivity) h

/-- In the first quarter turn the cosine and the sine are not both zero. -/
theorem cos_add_sin_pos {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 2) :
    0 < 1 * Real.cos (Real.pi * s) + Real.sin (Real.pi * s) := by
  have hc : 0 ≤ Real.cos (Real.pi * s) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
  have hs : 0 ≤ Real.sin (Real.pi * s) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  nlinarith [mul_nonneg hc (sub_nonneg.2 (Real.cos_le_one (Real.pi * s))),
    mul_nonneg hs (sub_nonneg.2 (Real.sin_le_one (Real.pi * s))),
    Real.sin_sq_add_cos_sq (Real.pi * s)]

/-- In the second quarter turn the sine exceeds the cosine. -/
theorem neg_cos_add_sin_pos {s : ℝ} (h0 : 1 / 2 ≤ s) (h1 : s ≤ 1) :
    0 < -1 * Real.cos (Real.pi * s) + Real.sin (Real.pi * s) := by
  have hc : Real.cos (Real.pi * s) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
  have hs : 0 ≤ Real.sin (Real.pi * s) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hc' : 0 ≤ 1 + Real.cos (Real.pi * s) := by
    linarith [Real.neg_one_le_cos (Real.pi * s)]
  nlinarith [mul_nonneg (neg_nonneg.2 hc) hc',
    mul_nonneg hs (sub_nonneg.2 (Real.sin_le_one (Real.pi * s))),
    Real.sin_sq_add_cos_sq (Real.pi * s)]

/-! ### The straight path across a wall -/

/-- Let the labels `a` and `b` be neighbours in the order `α`, the label `a` on the left, and
let `G` be a configuration in the chamber of `α` and `G'` one in the chamber of the order with
`a` and `b` exchanged, such that in both the point `b` lies above the point `a` (for the
counterclockwise direction `ε = true`; below it for the clockwise direction).  Then the straight
path from `G` to `G'` is homotopic to the straight path from `G` to the standard configuration
of `α`, followed by the rotation path of the punctures at the places of `a` and `b` in the
direction `ε`, followed by the straight path to `G'`. -/
theorem segClass_eq_rot {i : Fin (n - 1)} {α : Equiv.Perm (Fin n)} {a b : Fin n}
    (ha : (α a : ℕ) = i) (hb : (α b : ℕ) = i + 1) (ε : Bool) {G G' : DiscConf n}
    (hG : G.1 ∈ chamber α) (hG' : G'.1 ∈ chamber (BraidGroup.adjSwap n i * α))
    (him : 0 < dirSign ε * ((G.1 b).im - (G.1 a).im))
    (him' : 0 < dirSign ε * ((G'.1 b).im - (G'.1 a).im))
    (h : SegInj G.1 G'.1) (h₁ : SegInj G.1 (stdConf n α).1)
    (h₂ : SegInj (stdConf n (BraidGroup.adjSwap n i * α)).1 G'.1) :
    segClass G G' h = (segClass G (stdConf n α) h₁).trans
      ((Path.Homotopic.Quotient.mk (rotPath n i ε α)).trans
        (segClass (stdConf n (BraidGroup.adjSwap n i * α)) G' h₂)) := by
  have hab : α a < α b := by
    rw [Fin.lt_def]
    omega
  have hK₁ := injConvex_rotSet α a b 1 (dirSign ε)
  have hK₀ := injConvex_rotSet α a b 0 (dirSign ε)
  have hK₂ := injConvex_rotSet α a b (-1) (dirSign ε)
  have hρ₁ : ∀ s : unitInterval, (s : ℝ) ≤ 1 / 2 →
      (rotPath n i ε α s).1 ∈ rotSet α a b 1 (dirSign ε) :=
    fun s hs => rotPath_mem_rotSet ha hb ε s (cos_add_sin_pos s.2.1 hs)
  have hρ₂ : ∀ s : unitInterval, 1 / 2 ≤ (s : ℝ) →
      (rotPath n i ε α s).1 ∈ rotSet α a b (-1) (dirSign ε) :=
    fun s hs => rotPath_mem_rotSet ha hb ε s (neg_cos_add_sin_pos hs s.2.2)
  have hM₀ : (rotPath n i ε α ⟨1 / 2, by norm_num, by norm_num⟩).1 ∈
      rotSet α a b 0 (dirSign ε) := by
    refine rotPath_mem_rotSet ha hb ε _ ?_
    have h2 : Real.pi * (1 / 2) = Real.pi / 2 := by ring
    simp only [zero_mul, zero_add]
    rw [h2, Real.sin_pi_div_two]
    exact one_pos
  have hM₁ := hρ₁ ⟨1 / 2, by norm_num, by norm_num⟩ le_rfl
  have hM₂ := hρ₂ ⟨1 / 2, by norm_num, by norm_num⟩ le_rfl
  have hs₁ : (stdConf n α).1 ∈ rotSet α a b 1 (dirSign ε) := by
    have h0 := hρ₁ 0 (by norm_num)
    rwa [Path.source] at h0
  have hs₂ : (stdConf n (BraidGroup.adjSwap n i * α)).1 ∈ rotSet α a b (-1) (dirSign ε) := by
    have h0 := hρ₂ 1 (by norm_num)
    rwa [Path.target] at h0
  have hG₁ : G.1 ∈ rotSet α a b 1 (dirSign ε) :=
    mem_rotSet_of_mem_chamber hG (by
      have h0 := hG a b hab
      linarith)
  have hG₀ : G.1 ∈ rotSet α a b 0 (dirSign ε) :=
    mem_rotSet_of_mem_chamber hG (by linarith)
  have hG'₀ : G'.1 ∈ rotSet α a b 0 (dirSign ε) :=
    mem_rotSet_of_mem_chamber_adjSwap ha hb hG' (by linarith)
  have hG'₂ : G'.1 ∈ rotSet α a b (-1) (dirSign ε) :=
    mem_rotSet_of_mem_chamber_adjSwap ha hb hG' (by
      have h0 : (G'.1 b).re < (G'.1 a).re := hG' b a (by
        rw [adjSwap_mul_eq ha hb]
        simpa using hab)
      linarith)
  rw [mk_eq_segClass_trans_of_halves hK₁ hK₂ (rotPath n i ε α) hρ₁ hρ₂ (hK₁.segInj hs₁ hM₁)
      (hK₂.segInj hM₂ hs₂),
    Path.Homotopic.Quotient.trans_assoc, segClass_trans_assoc hK₁ hG₁ hs₁ hM₁,
    segClass_trans hK₂ hM₂ hs₂ hG'₂, segClass_trans hK₀ hG₀ hM₀ hG'₀]

end Braid
