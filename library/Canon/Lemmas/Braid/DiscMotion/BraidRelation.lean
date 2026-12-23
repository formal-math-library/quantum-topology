import Canon.Lemmas.Braid.DiscMotion.Conf

/-!
# The braid relation for rotation paths

Three neighbouring standard punctures `p_i`, `p_{i+1}`, `p_{i+2}` can be exchanged by rotation
paths in two ways: turn the first pair, then the second, then the first again, or start with
the second pair.  Both threefold products are homotopic, inside the space of configurations, to
one and the same path: the rigid half turn of the three punctures about the middle one.  The
homotopies are straight-line homotopies; they stay in the configuration space because at no
time the difference of two points along one path is opposite to the difference of the same
points along the other.

## Main definitions

* `Braid.NotOpposite d d'`: the segment from `d` to `d'` avoids the origin.
* `Braid.triPos n i A B E m`: the position of the point that started at the puncture `p_m`
  when the three punctures `p_i`, `p_{i+1}`, `p_{i+2}` have moved to `c + h A`, `c + h B`,
  `c + h E`, with `c = p_{i+1}` and `h = 1 / (n + 1)`, and the other punctures rest.
* `Braid.turnConf n i hi α a`: the standard configuration turned rigidly about `p_{i+1}` by
  the angle `a`.

## Main statements

* `Braid.DiscConf.homotopic_of_notOpposite`: the straight-line homotopy.
* `Braid.rotPath_braid_homotopic`: the braid relation for rotation paths.
-/

open Metric unitInterval

namespace Braid

/-! ### Pairs of complex numbers that are not opposite -/

/-- Two complex numbers `d` and `d'` are *not opposite* when no point of the segment from `d`
to `d'` is the origin. -/
def NotOpposite (d d' : ℂ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ((1 - r : ℝ) : ℂ) * d + (r : ℂ) * d' ≠ 0

/-- The negatives of two numbers that are not opposite are not opposite. -/
theorem NotOpposite.neg {d d' : ℂ} (h : NotOpposite d d') : NotOpposite (-d) (-d') := by
  intro r hr0 hr1 h0
  apply h r hr0 hr1
  linear_combination -h0

/-- Multiplying two numbers that are not opposite by the same non-zero number gives numbers that
are not opposite. -/
theorem NotOpposite.mul_left {d d' : ℂ} (h : NotOpposite d d') {c : ℂ} (hc : c ≠ 0) :
    NotOpposite (c * d) (c * d') := by
  intro r hr0 hr1 h0
  apply h r hr0 hr1
  have h1 : c * (((1 - r : ℝ) : ℂ) * d + (r : ℂ) * d') = 0 := by linear_combination h0
  exact (mul_eq_zero.1 h1).resolve_left hc

/-- A non-zero number is not opposite to itself. -/
theorem notOpposite_self {d : ℂ} (hd : d ≠ 0) : NotOpposite d d := by
  intro r _ _ h0
  apply hd
  have h1 : ((1 - r : ℝ) : ℂ) * d + (r : ℂ) * d = d := by
    push_cast
    ring
  rwa [h1] at h0

/-- A number with positive real part is not opposite to a non-zero number with non-negative real
part. -/
theorem notOpposite_of_re_pos {d d' : ℂ} (hd : 0 < d.re) (hd' : 0 ≤ d'.re) (h0 : d' ≠ 0) :
    NotOpposite d d' := by
  intro r hr0 hr1 h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.zero_re] at hre
  have h1 : (1 - r) * d.re = 0 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hr1) hd.le, mul_nonneg hr0 hd']
  have hr : r = 1 := by
    rcases mul_eq_zero.1 h1 with h2 | h2
    · linarith
    · exact absurd h2 hd.ne'
  subst hr
  apply h0
  simpa using h

/-- A number with negative real part is not opposite to a non-zero number with non-positive real
part. -/
theorem notOpposite_of_re_neg {d d' : ℂ} (hd : d.re < 0) (hd' : d'.re ≤ 0) (h0 : d' ≠ 0) :
    NotOpposite d d' := by
  have h := (notOpposite_of_re_pos (d := -d) (d' := -d') (by simpa using hd) (by simpa using hd')
    (neg_ne_zero.2 h0)).neg
  simpa using h

/-- Two non-zero numbers whose inner product `re (d * conj d')` is non-negative are not
opposite. -/
theorem notOpposite_of_inner_nonneg {d d' : ℂ} (h : 0 ≤ (d * (starRingEnd ℂ) d').re)
    (hd : d ≠ 0) (hd' : d' ≠ 0) : NotOpposite d d' := by
  intro r hr0 hr1 h0
  have h1 : ((1 - r : ℝ) : ℂ) * (d * (starRingEnd ℂ) d') + (r : ℂ) * (Complex.normSq d' : ℂ) =
      0 := by
    rw [← Complex.mul_conj]
    linear_combination (starRingEnd ℂ) d' * h0
  have h2 := congrArg Complex.re h1
  rw [← Complex.ofReal_mul] at h2
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.zero_re] at h2
  have hpos : 0 < Complex.normSq d' := Complex.normSq_pos.2 hd'
  have hr : r * Complex.normSq d' = 0 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hr1) h, mul_nonneg hr0 hpos.le]
  have hr' : r = 0 := by
    rcases mul_eq_zero.1 hr with h3 | h3
    · exact h3
    · exact absurd h3 hpos.ne'
  subst hr'
  apply hd
  simpa using h0

/-! ### The straight-line homotopy -/

/-- **Straight-line homotopy.**  Two paths of configurations with the same ends are homotopic
if at every time, for every two labels, the difference of the two points along the first path is
not opposite to their difference along the second path. -/
theorem DiscConf.homotopic_of_notOpposite {n : ℕ} {x y : DiscConf n} (γ γ' : Path x y)
    (h : ∀ (s : unitInterval) (j k : Fin n), j ≠ k →
      NotOpposite ((γ s).1 j - (γ s).1 k) ((γ' s).1 j - (γ' s).1 k)) :
    γ.Homotopic γ' := by
  have hcont : Continuous fun p : unitInterval × unitInterval => fun k : Fin n =>
      ((1 - (p.1 : ℝ) : ℝ) : ℂ) * (γ p.2).1 k + ((p.1 : ℝ) : ℂ) * (γ' p.2).1 k := by
    refine continuous_pi fun k => ?_
    have h1 : Continuous fun p : unitInterval × unitInterval => (γ p.2).1 k :=
      (continuous_apply k).comp (continuous_subtype_val.comp (γ.continuous.comp continuous_snd))
    have h2 : Continuous fun p : unitInterval × unitInterval => (γ' p.2).1 k :=
      (continuous_apply k).comp (continuous_subtype_val.comp (γ'.continuous.comp continuous_snd))
    have h3 : Continuous fun p : unitInterval × unitInterval => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((Complex.continuous_ofReal.comp (continuous_const.sub h3)).mul h1).add
      ((Complex.continuous_ofReal.comp h3).mul h2)
  refine ⟨{ toFun := fun p => ⟨fun k => ((1 - (p.1 : ℝ) : ℝ) : ℂ) * (γ p.2).1 k +
                ((p.1 : ℝ) : ℂ) * (γ' p.2).1 k, ?_, ?_⟩
            continuous_toFun := hcont.subtype_mk _
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro j k hjk
    by_contra hne
    refine h p.2 j k hne p.1 p.1.2.1 p.1.2.2 ?_
    simp only at hjk
    linear_combination hjk
  · intro k
    have hr0 : (0 : ℝ) ≤ p.1 := p.1.2.1
    have hr1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
    have ha : ‖(γ p.2).1 k‖ < 1 := (γ p.2).2.2 k
    have ha' : ‖(γ' p.2).1 k‖ < 1 := (γ' p.2).2.2 k
    calc ‖((1 - (p.1 : ℝ) : ℝ) : ℂ) * (γ p.2).1 k + ((p.1 : ℝ) : ℂ) * (γ' p.2).1 k‖
        ≤ ‖((1 - (p.1 : ℝ) : ℝ) : ℂ) * (γ p.2).1 k‖ + ‖((p.1 : ℝ) : ℂ) * (γ' p.2).1 k‖ :=
          norm_add_le _ _
      _ = (1 - (p.1 : ℝ)) * ‖(γ p.2).1 k‖ + (p.1 : ℝ) * ‖(γ' p.2).1 k‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (sub_nonneg.2 hr1), Real.norm_of_nonneg hr0]
      _ ≤ (1 - (p.1 : ℝ)) * max ‖(γ p.2).1 k‖ ‖(γ' p.2).1 k‖ +
            (p.1 : ℝ) * max ‖(γ p.2).1 k‖ ‖(γ' p.2).1 k‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.2 hr1))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hr0)
      _ = max ‖(γ p.2).1 k‖ ‖(γ' p.2).1 k‖ := by ring
      _ < 1 := max_lt ha ha'
  · intro s
    apply Subtype.ext
    funext k
    simp
  · intro s
    apply Subtype.ext
    funext k
    simp
  · intro t s hs
    apply Subtype.ext
    funext k
    rcases hs with rfl | hs
    · simp only [ContinuousMap.coe_mk, Path.coe_toContinuousMap, Path.source]
      push_cast
      ring
    · rw [Set.mem_singleton_iff] at hs
      subst hs
      simp only [ContinuousMap.coe_mk, Path.coe_toContinuousMap, Path.target]
      push_cast
      ring

/-! ### Three neighbouring punctures -/

/-- The position of the point that started at the standard puncture `p_m`, when the punctures
`p_i`, `p_{i+1}`, `p_{i+2}` have moved to `c + h A`, `c + h B`, `c + h E`, where `c = p_{i+1}`
and `h = 1 / (n + 1)` is half the distance of neighbouring punctures, and the other punctures
have not moved. -/
noncomputable def triPos (n i : ℕ) (A B E : ℂ) (m : ℕ) : ℂ :=
  if m = i then (standardCoord n (i + 1) : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * A
  else if m = i + 1 then (standardCoord n (i + 1) : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * B
  else if m = i + 2 then (standardCoord n (i + 1) : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * E
  else (standardCoord n m : ℂ)

/-- The first of the three points. -/
theorem triPos_self (n i : ℕ) (A B E : ℂ) :
    triPos n i A B E i = (standardCoord n (i + 1) : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * A := by
  simp [triPos]

/-- The second of the three points. -/
theorem triPos_succ (n i : ℕ) (A B E : ℂ) :
    triPos n i A B E (i + 1) =
      (standardCoord n (i + 1) : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * B := by
  simp [triPos]

/-- The third of the three points. -/
theorem triPos_succ_succ (n i : ℕ) (A B E : ℂ) :
    triPos n i A B E (i + 2) =
      (standardCoord n (i + 1) : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * E := by
  simp [triPos]

/-- The other points rest. -/
theorem triPos_of_ne (n : ℕ) {i m : ℕ} (A B E : ℂ) (h1 : m ≠ i) (h2 : m ≠ i + 1)
    (h3 : m ≠ i + 2) : triPos n i A B E m = (standardCoord n m : ℂ) := by
  simp [triPos, h1, h2, h3]

/-- Every index is one of the three or none of them. -/
theorem eq_or_eq_or_eq_or_ne (i m : ℕ) :
    m = i ∨ m = i + 1 ∨ m = i + 2 ∨ (m ≠ i ∧ m ≠ i + 1 ∧ m ≠ i + 2) := by
  omega

/-- The standard punctures themselves, in the three-point form. -/
theorem triPos_standard (n i m : ℕ) : triPos n i (-2) 0 2 m = (standardCoord n m : ℂ) := by
  have hn : ((n : ℂ) + 1) ≠ 0 := by
    have h : ((n : ℝ) + 1 : ℝ) ≠ 0 := by positivity
    exact_mod_cast h
  rcases eq_or_eq_or_eq_or_ne i m with rfl | rfl | rfl | ⟨h1, h2, h3⟩
  · rw [triPos_self]
    simp only [standardCoord]
    push_cast
    field_simp
    ring
  · rw [triPos_succ]
    simp
  · rw [triPos_succ_succ]
    simp only [standardCoord]
    push_cast
    field_simp
    ring
  · rw [triPos_of_ne n _ _ _ h1 h2 h3]

/-- The real distance of a resting puncture to the middle one of the three is at least
`4 / (n + 1)`. -/
theorem four_div_le_abs_standardCoord_sub (n : ℕ) {i m : ℕ} (h1 : m ≠ i) (h2 : m ≠ i + 1)
    (h3 : m ≠ i + 2) :
    4 / ((n : ℝ) + 1) ≤ |standardCoord n m - standardCoord n (i + 1)| := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h : standardCoord n m - standardCoord n (i + 1) =
      2 * ((m : ℝ) - i - 1) / ((n : ℝ) + 1) := by
    simp only [standardCoord]
    push_cast
    field_simp
    ring
  rw [h, abs_div, abs_of_pos hn, div_le_div_iff_of_pos_right hn]
  rcases Nat.lt_or_ge m i with hlt | hge
  · have h' : (m : ℝ) + 1 ≤ i := by exact_mod_cast hlt
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have h4 : i + 3 ≤ m := by omega
    have h' : (i : ℝ) + 3 ≤ m := by exact_mod_cast h4
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- A point near the middle puncture and a resting puncture: their differences along two
motions are not opposite. -/
theorem notOpposite_triPos_aux (n : ℕ) {i m : ℕ} (h1 : m ≠ i) (h2 : m ≠ i + 1) (h3 : m ≠ i + 2)
    {X X' : ℂ} (hX : ‖X‖ ≤ 2) (hX' : ‖X'‖ ≤ 2) :
    NotOpposite
      ((standardCoord n (i + 1) : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * X - standardCoord n m)
      ((standardCoord n (i + 1) : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * X' - standardCoord n m) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hh : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have key : ∀ Y : ℂ, ‖Y‖ ≤ 2 →
      |(((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Y).re| ≤ 2 / ((n : ℝ) + 1) := by
    intro Y hY
    rw [Complex.re_ofReal_mul, abs_mul, abs_of_pos hh]
    have h4 : |Y.re| ≤ 2 := (Complex.abs_re_le_norm Y).trans hY
    calc 1 / ((n : ℝ) + 1) * |Y.re| ≤ 1 / ((n : ℝ) + 1) * 2 :=
          mul_le_mul_of_nonneg_left h4 hh.le
      _ = 2 / ((n : ℝ) + 1) := by ring
  have hre : ∀ Y : ℂ, ((standardCoord n (i + 1) : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Y -
      standardCoord n m).re = (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Y).re -
        (standardCoord n m - standardCoord n (i + 1)) := by
    intro Y
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
    ring
  have h4 := four_div_le_abs_standardCoord_sub n h1 h2 h3
  have h24 : 2 / ((n : ℝ) + 1) < 4 / ((n : ℝ) + 1) :=
    div_lt_div_of_pos_right (by norm_num) hn
  have hX1 := abs_le.1 (key X hX)
  have hX2 := abs_le.1 (key X' hX')
  rcases le_or_gt 0 (standardCoord n m - standardCoord n (i + 1)) with hs | hs
  · rw [abs_of_nonneg hs] at h4
    have hneg : ∀ Y : ℂ, |(((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Y).re| ≤ 2 / ((n : ℝ) + 1) →
        ((standardCoord n (i + 1) : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Y -
          standardCoord n m).re < 0 := by
      intro Y hY
      rw [hre]
      have := (abs_le.1 hY).2
      linarith
    refine notOpposite_of_re_neg (hneg X (key X hX)) (hneg X' (key X' hX')).le fun h0 => ?_
    have := hneg X' (key X' hX')
    rw [h0] at this
    simp at this
  · rw [abs_of_neg hs] at h4
    have hpos : ∀ Y : ℂ, |(((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Y).re| ≤ 2 / ((n : ℝ) + 1) →
        0 < ((standardCoord n (i + 1) : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Y -
          standardCoord n m).re := by
      intro Y hY
      rw [hre]
      have := (abs_le.1 hY).1
      linarith
    refine notOpposite_of_re_pos (hpos X (key X hX)) (hpos X' (key X' hX')).le fun h0 => ?_
    have := hpos X' (key X' hX')
    rw [h0] at this
    simp at this

/-- Two of the three moving points: their differences along two motions are not opposite when
the differences of the parameters are not. -/
theorem notOpposite_triPos_pair (n : ℕ) (c : ℂ) {X Y X' Y' : ℂ}
    (h : NotOpposite (X - Y) (X' - Y')) :
    NotOpposite (c + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * X - (c + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Y))
      (c + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * X' - (c + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Y')) := by
  have hh : (((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) ≠ 0 := by
    have h0 : (1 / ((n : ℝ) + 1) : ℝ) ≠ 0 := by positivity
    exact_mod_cast h0
  have h1 := h.mul_left hh
  have e1 : c + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * X - (c + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Y) =
      ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * (X - Y) := by ring
  have e2 : c + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * X' - (c + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Y') =
      ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * (X' - Y') := by ring
  rw [e1, e2]
  exact h1

/-- If three points stay within the distance `2 h` of the middle puncture along two motions,
and their mutual differences along the two motions are not opposite, then the differences of
any two of all the points along the two motions are not opposite. -/
theorem notOpposite_triPos (n i : ℕ) {A B E A' B' E' : ℂ} (hA : ‖A‖ ≤ 2) (hB : ‖B‖ ≤ 2)
    (hE : ‖E‖ ≤ 2) (hA' : ‖A'‖ ≤ 2) (hB' : ‖B'‖ ≤ 2) (hE' : ‖E'‖ ≤ 2)
    (hAB : NotOpposite (A - B) (A' - B')) (hAE : NotOpposite (A - E) (A' - E'))
    (hBE : NotOpposite (B - E) (B' - E')) {m m' : ℕ} (hm : m ≠ m') :
    NotOpposite (triPos n i A B E m - triPos n i A B E m')
      (triPos n i A' B' E' m - triPos n i A' B' E' m') := by
  have hBA : NotOpposite (B - A) (B' - A') := by simpa using hAB.neg
  have hEA : NotOpposite (E - A) (E' - A') := by simpa using hAE.neg
  have hEB : NotOpposite (E - B) (E' - B') := by simpa using hBE.neg
  have flip : ∀ {d d' e e' : ℂ}, NotOpposite (d - e) (d' - e') →
      NotOpposite (e - d) (e' - d') := by
    intro d d' e e' h
    simpa using h.neg
  rcases eq_or_eq_or_eq_or_ne i m with h | h | h | ⟨h1, h2, h3⟩ <;>
    rcases eq_or_eq_or_eq_or_ne i m' with h' | h' | h' | ⟨h1', h2', h3'⟩
  · exact absurd (h.trans h'.symm) hm
  · rw [h, h']
    simp only [triPos_self, triPos_succ]
    exact notOpposite_triPos_pair n _ hAB
  · rw [h, h']
    simp only [triPos_self, triPos_succ_succ]
    exact notOpposite_triPos_pair n _ hAE
  · rw [h]
    simp only [triPos_self, triPos_of_ne n _ _ _ h1' h2' h3']
    exact notOpposite_triPos_aux n h1' h2' h3' hA hA'
  · rw [h, h']
    simp only [triPos_succ, triPos_self]
    exact notOpposite_triPos_pair n _ hBA
  · exact absurd (h.trans h'.symm) hm
  · rw [h, h']
    simp only [triPos_succ, triPos_succ_succ]
    exact notOpposite_triPos_pair n _ hBE
  · rw [h]
    simp only [triPos_succ, triPos_of_ne n _ _ _ h1' h2' h3']
    exact notOpposite_triPos_aux n h1' h2' h3' hB hB'
  · rw [h, h']
    simp only [triPos_succ_succ, triPos_self]
    exact notOpposite_triPos_pair n _ hEA
  · rw [h, h']
    simp only [triPos_succ_succ, triPos_succ]
    exact notOpposite_triPos_pair n _ hEB
  · exact absurd (h.trans h'.symm) hm
  · rw [h]
    simp only [triPos_succ_succ, triPos_of_ne n _ _ _ h1' h2' h3']
    exact notOpposite_triPos_aux n h1' h2' h3' hE hE'
  · rw [h']
    simp only [triPos_self, triPos_of_ne n _ _ _ h1 h2 h3]
    exact flip (notOpposite_triPos_aux n h1 h2 h3 hA hA')
  · rw [h']
    simp only [triPos_succ, triPos_of_ne n _ _ _ h1 h2 h3]
    exact flip (notOpposite_triPos_aux n h1 h2 h3 hB hB')
  · rw [h']
    simp only [triPos_succ_succ, triPos_of_ne n _ _ _ h1 h2 h3]
    exact flip (notOpposite_triPos_aux n h1 h2 h3 hE hE')
  · rw [triPos_of_ne n _ _ _ h1 h2 h3, triPos_of_ne n _ _ _ h1' h2' h3',
      triPos_of_ne n _ _ _ h1 h2 h3, triPos_of_ne n _ _ _ h1' h2' h3']
    refine notOpposite_self fun h0 => hm ?_
    have h5 : standardCoord n m = standardCoord n m' :=
      Complex.ofReal_injective (sub_eq_zero.1 h0)
    exact (standardCoord_strictMono n).injective h5

/-! ### Twists in the three-point form -/

/-- A twist about the midpoint of `p_i` and `p_{i+1}` with the radius of the half twists moves
the standard punctures as follows: `p_i` and `p_{i+1}` turn about the midpoint, the others
rest. -/
theorem rotate_standardMid_eq_triPos (n i m : ℕ) (a : ℝ) :
    DiscTwist.rotate (standardMid n i) (2 / ((n : ℝ) + 1)) a (standardCoord n m) =
      triPos n i (-1 - Complex.exp (a * Complex.I)) (-1 + Complex.exp (a * Complex.I)) 2 m := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hρ : (0 : ℝ) < 2 / ((n : ℝ) + 1) := by positivity
  have hnC : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast hn.ne'
  rcases eq_or_eq_or_eq_or_ne i m with h | h | h | ⟨h1, h2, h3⟩
  · have hle : ‖(standardCoord n i : ℂ) - (standardMid n i : ℂ)‖ ≤ 2 / ((n : ℝ) + 1) / 2 := by
      rw [norm_standardCoord_sub_standardMid]
      simp only [sub_self, mul_zero, zero_sub, abs_neg, abs_one]
      exact le_of_eq (by ring)
    rw [h, DiscTwist.rotate_of_le_half hρ a hle, triPos_self]
    simp only [standardCoord, standardMid]
    push_cast
    field_simp
    ring
  · have hle : ‖(standardCoord n (i + 1) : ℂ) - (standardMid n i : ℂ)‖ ≤
        2 / ((n : ℝ) + 1) / 2 := by
      rw [norm_standardCoord_sub_standardMid]
      have h5 : |2 * (((i + 1 : ℕ) : ℝ) - i) - 1| = 1 := by
        push_cast
        norm_num
      rw [h5]
      exact le_of_eq (by ring)
    rw [h, DiscTwist.rotate_of_le_half hρ a hle, triPos_succ]
    simp only [standardCoord, standardMid]
    push_cast
    field_simp
    ring
  · rw [h, rotate_standardCoord_of_ne n (by omega) (by omega) hρ (two_div_le_three_div n) a,
      triPos_succ_succ]
    simp only [standardCoord]
    push_cast
    field_simp
    ring
  · rw [rotate_standardCoord_of_ne n h1 h2 hρ (two_div_le_three_div n) a,
      triPos_of_ne n _ _ _ h1 h2 h3]

/-- A twist about the midpoint of `p_{i+1}` and `p_{i+2}` with the radius of the half twists
moves the standard punctures as follows: `p_{i+1}` and `p_{i+2}` turn about the midpoint, the
others rest. -/
theorem rotate_standardMid_succ_eq_triPos (n i m : ℕ) (a : ℝ) :
    DiscTwist.rotate (standardMid n (i + 1)) (2 / ((n : ℝ) + 1)) a (standardCoord n m) =
      triPos n i (-2) (1 - Complex.exp (a * Complex.I)) (1 + Complex.exp (a * Complex.I)) m := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hρ : (0 : ℝ) < 2 / ((n : ℝ) + 1) := by positivity
  have hnC : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast hn.ne'
  rcases eq_or_eq_or_eq_or_ne i m with h | h | h | ⟨h1, h2, h3⟩
  · rw [h, rotate_standardCoord_of_ne n (by omega) (by omega) hρ (two_div_le_three_div n) a,
      triPos_self]
    simp only [standardCoord]
    push_cast
    field_simp
    ring
  · have hle : ‖(standardCoord n (i + 1) : ℂ) - (standardMid n (i + 1) : ℂ)‖ ≤
        2 / ((n : ℝ) + 1) / 2 := by
      rw [norm_standardCoord_sub_standardMid]
      simp only [sub_self, mul_zero, zero_sub, abs_neg, abs_one]
      exact le_of_eq (by ring)
    rw [h, DiscTwist.rotate_of_le_half hρ a hle, triPos_succ]
    simp only [standardCoord, standardMid]
    push_cast
    field_simp
    ring
  · have hle : ‖(standardCoord n (i + 2) : ℂ) - (standardMid n (i + 1) : ℂ)‖ ≤
        2 / ((n : ℝ) + 1) / 2 := by
      rw [norm_standardCoord_sub_standardMid]
      have h5 : |2 * (((i + 2 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ)) - 1| = 1 := by
        push_cast
        norm_num
      rw [h5]
      exact le_of_eq (by ring)
    rw [h, DiscTwist.rotate_of_le_half hρ a hle, triPos_succ_succ]
    simp only [standardCoord, standardMid]
    push_cast
    field_simp
    ring
  · rw [rotate_standardCoord_of_ne n h2 h3 hρ (two_div_le_three_div n) a,
      triPos_of_ne n _ _ _ h1 h2 h3]

/-- A twist about the puncture `p_{i+1}` with the radius `4 / (n + 1)` moves the standard
punctures as follows: `p_i` and `p_{i+2}` turn rigidly about `p_{i+1}`, and all the others
rest. -/
theorem rotate_standardCoord_eq_triPos (n i m : ℕ) (a : ℝ) :
    DiscTwist.rotate (standardCoord n (i + 1)) (4 / ((n : ℝ) + 1)) a (standardCoord n m) =
      triPos n i (-2 * Complex.exp (a * Complex.I)) 0 (2 * Complex.exp (a * Complex.I)) m := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hρ : (0 : ℝ) < 4 / ((n : ℝ) + 1) := by positivity
  have hnC : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast hn.ne'
  have hnorm : ∀ k : ℕ, ‖(standardCoord n k : ℂ) - (standardCoord n (i + 1) : ℂ)‖ =
      |standardCoord n k - standardCoord n (i + 1)| := by
    intro k
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rcases eq_or_eq_or_eq_or_ne i m with h | h | h | ⟨h1, h2, h3⟩
  · have hle : ‖(standardCoord n i : ℂ) - (standardCoord n (i + 1) : ℂ)‖ ≤
        4 / ((n : ℝ) + 1) / 2 := by
      have h5 : standardCoord n i - standardCoord n (i + 1) = -(2 / ((n : ℝ) + 1)) := by
        simp only [standardCoord]
        push_cast
        field_simp
        ring
      rw [hnorm, h5, abs_neg, abs_of_pos (by positivity)]
      exact le_of_eq (by ring)
    rw [h, DiscTwist.rotate_of_le_half hρ a hle, triPos_self]
    simp only [standardCoord]
    push_cast
    field_simp
    ring
  · rw [h, triPos_succ]
    simp [DiscTwist.rotate]
  · have hle : ‖(standardCoord n (i + 2) : ℂ) - (standardCoord n (i + 1) : ℂ)‖ ≤
        4 / ((n : ℝ) + 1) / 2 := by
      have h5 : standardCoord n (i + 2) - standardCoord n (i + 1) = 2 / ((n : ℝ) + 1) := by
        simp only [standardCoord]
        push_cast
        field_simp
        ring
      rw [hnorm, h5, abs_of_pos (by positivity)]
      exact le_of_eq (by ring)
    rw [h, DiscTwist.rotate_of_le_half hρ a hle, triPos_succ_succ]
    simp only [standardCoord]
    push_cast
    field_simp
    ring
  · rw [triPos_of_ne n _ _ _ h1 h2 h3]
    apply DiscTwist.rotate_of_le hρ
    rw [hnorm]
    exact four_div_le_abs_standardCoord_sub n h1 h2 h3

/-- Exchanging the labels of the first two of the three punctures exchanges their positions. -/
theorem triPos_adjSwap (n : ℕ) (i : Fin (n - 1)) (A B E : ℂ) (m : Fin n) :
    triPos n i A B E (BraidGroup.adjSwap n i m) = triPos n i B A E m := by
  unfold BraidGroup.adjSwap
  by_cases h1 : (m : ℕ) = i
  · have hm : m = ⟨i.val, by omega⟩ := Fin.ext h1
    rw [hm, Equiv.swap_apply_left]
    simp [triPos]
  by_cases h2 : (m : ℕ) = i + 1
  · have hm : m = ⟨i.val + 1, by omega⟩ := Fin.ext h2
    rw [hm, Equiv.swap_apply_right]
    simp [triPos]
  · have hm1 : m ≠ ⟨i.val, by omega⟩ := fun h => h1 (congrArg Fin.val h)
    have hm2 : m ≠ ⟨i.val + 1, by omega⟩ := fun h => h2 (congrArg Fin.val h)
    rw [Equiv.swap_apply_of_ne_of_ne hm1 hm2]
    simp [triPos, h1, h2]

/-- Exchanging the labels of the last two of the three punctures exchanges their positions. -/
theorem triPos_adjSwap_succ (n i : ℕ) (j : Fin (n - 1)) (hj : (j : ℕ) = i + 1) (A B E : ℂ)
    (m : Fin n) : triPos n i A B E (BraidGroup.adjSwap n j m) = triPos n i A E B m := by
  unfold BraidGroup.adjSwap
  by_cases h1 : (m : ℕ) = i + 1
  · have hm : m = ⟨j.val, by omega⟩ := Fin.ext (by rw [h1, hj])
    rw [hm, Equiv.swap_apply_left]
    show triPos n i A B E (j.val + 1) = triPos n i A E B j.val
    rw [hj]
    exact (triPos_succ_succ n i A B E).trans (triPos_succ n i A E B).symm
  by_cases h2 : (m : ℕ) = i + 2
  · have hm : m = ⟨j.val + 1, by omega⟩ := Fin.ext (by
      show (m : ℕ) = j.val + 1
      omega)
    rw [hm, Equiv.swap_apply_right]
    show triPos n i A B E j.val = triPos n i A E B (j.val + 1)
    rw [hj]
    exact (triPos_succ n i A B E).trans (triPos_succ_succ n i A E B).symm
  · have hm1 : m ≠ ⟨j.val, by omega⟩ := fun h => h1 (by rw [h]; exact hj)
    have hm2 : m ≠ ⟨j.val + 1, by omega⟩ := fun h => h2 (by
      rw [h]
      show j.val + 1 = i + 2
      omega)
    rw [Equiv.swap_apply_of_ne_of_ne hm1 hm2]
    simp [triPos, h1, h2]

/-! ### Differences of points on circles -/

/-- The inner product of two points of the unit circle is the cosine of the difference of their
angles. -/
theorem re_exp_mul_conj_exp (x y : ℝ) :
    (Complex.exp (x * Complex.I) * (starRingEnd ℂ) (Complex.exp (y * Complex.I))).re =
      Real.cos (x - y) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  have h : (x : ℂ) * Complex.I + (y : ℂ) * -Complex.I = ((x - y : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_ofReal_mul_I_re]

/-- Two real multiples, by factors of the same sign, of points of the unit circle whose angles
differ by at most a right angle are not opposite. -/
theorem notOpposite_exp_exp {a b : ℝ} (hab : 0 < a * b) {x y : ℝ} (h : 0 ≤ Real.cos (x - y)) :
    NotOpposite ((a : ℂ) * Complex.exp (x * Complex.I))
      ((b : ℂ) * Complex.exp (y * Complex.I)) := by
  have ha : a ≠ 0 := fun h0 => by simp [h0] at hab
  have hb : b ≠ 0 := fun h0 => by simp [h0] at hab
  refine notOpposite_of_inner_nonneg ?_
    (mul_ne_zero (Complex.ofReal_ne_zero.2 ha) (Complex.exp_ne_zero _))
    (mul_ne_zero (Complex.ofReal_ne_zero.2 hb) (Complex.exp_ne_zero _))
  have h1 : (a : ℂ) * Complex.exp (x * Complex.I) *
      (starRingEnd ℂ) ((b : ℂ) * Complex.exp (y * Complex.I)) =
      ((a * b : ℝ) : ℂ) * (Complex.exp (x * Complex.I) *
        (starRingEnd ℂ) (Complex.exp (y * Complex.I))) := by
    rw [map_mul, Complex.conj_ofReal]
    push_cast
    ring
  rw [h1, Complex.re_ofReal_mul, re_exp_mul_conj_exp]
  exact mul_nonneg hab.le h

/-- The case of the factors `-2` and `-2`. -/
theorem notOpposite_neg_two_exp {x y : ℝ} (h : 0 ≤ Real.cos (x - y)) :
    NotOpposite (-2 * Complex.exp (x * Complex.I)) (-2 * Complex.exp (y * Complex.I)) := by
  have h1 := notOpposite_exp_exp (a := -2) (b := -2) (by norm_num) h
  have e : ((-2 : ℝ) : ℂ) = -2 := by norm_num
  rwa [e] at h1

/-- The case of the factors `-2` and `-4`. -/
theorem notOpposite_neg_two_exp_neg_four_exp {x y : ℝ} (h : 0 ≤ Real.cos (x - y)) :
    NotOpposite (-2 * Complex.exp (x * Complex.I)) (-4 * Complex.exp (y * Complex.I)) := by
  have h1 := notOpposite_exp_exp (a := -2) (b := -4) (by norm_num) h
  have e : ((-2 : ℝ) : ℂ) = -2 := by norm_num
  have e' : ((-4 : ℝ) : ℂ) = -4 := by norm_num
  rwa [e, e'] at h1

/-- The sum of `3` and a number of modulus at most `1` is not opposite to a non-zero number with
non-negative real part. -/
theorem notOpposite_three_add {w d' : ℂ} (hw : ‖w‖ ≤ 1) (hd' : 0 ≤ d'.re) (h0 : d' ≠ 0) :
    NotOpposite (3 + w) d' := by
  refine notOpposite_of_re_pos ?_ hd' h0
  have h1 := (abs_le.1 ((Complex.abs_re_le_norm w).trans hw)).1
  simp only [Complex.add_re, Complex.re_ofNat]
  linarith

/-- The sum of `-3` and a number of modulus at most `1` is not opposite to a non-zero number
with non-positive real part. -/
theorem notOpposite_neg_three_add {w d' : ℂ} (hw : ‖w‖ ≤ 1) (hd' : d'.re ≤ 0) (h0 : d' ≠ 0) :
    NotOpposite (-3 + w) d' := by
  refine notOpposite_of_re_neg ?_ hd' h0
  have h1 := (abs_le.1 ((Complex.abs_re_le_norm w).trans hw)).2
  simp only [Complex.add_re, Complex.neg_re, Complex.re_ofNat]
  linarith

/-- The real part of a real multiple of a point of the unit circle. -/
theorem re_ofReal_mul_exp (a y : ℝ) :
    ((a : ℂ) * Complex.exp (y * Complex.I)).re = a * Real.cos y := by
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- The data for a straight-line homotopy between two motions of three neighbouring punctures:
along both motions the three points stay within the distance `2 h` of the middle puncture, and
the mutual differences along the first motion are not opposite to those along the second. -/
def TriGood (A B E A' B' E' : ℂ) : Prop :=
  ‖A‖ ≤ 2 ∧ ‖B‖ ≤ 2 ∧ ‖E‖ ≤ 2 ∧ ‖A'‖ ≤ 2 ∧ ‖B'‖ ≤ 2 ∧ ‖E'‖ ≤ 2 ∧
    NotOpposite (A - B) (A' - B') ∧ NotOpposite (A - E) (A' - E') ∧ NotOpposite (B - E) (B' - E')

/-- The differences of any two points along two motions with good data are not opposite. -/
theorem TriGood.notOpposite {A B E A' B' E' : ℂ} (h : TriGood A B E A' B' E') (n i : ℕ)
    {m m' : ℕ} (hm : m ≠ m') :
    NotOpposite (triPos n i A B E m - triPos n i A B E m')
      (triPos n i A' B' E' m - triPos n i A' B' E' m') :=
  notOpposite_triPos n i h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
    h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2 hm

/-- Bounds for the moduli of the parameters that occur in the motions below. -/
theorem norm_params_le (x : ℝ) :
    ‖-1 - Complex.exp (x * Complex.I)‖ ≤ 2 ∧ ‖-1 + Complex.exp (x * Complex.I)‖ ≤ 2 ∧
    ‖1 - Complex.exp (x * Complex.I)‖ ≤ 2 ∧ ‖1 + Complex.exp (x * Complex.I)‖ ≤ 2 ∧
    ‖-2 * Complex.exp (x * Complex.I)‖ ≤ 2 ∧ ‖2 * Complex.exp (x * Complex.I)‖ ≤ 2 ∧
    ‖(2 : ℂ)‖ ≤ 2 ∧ ‖(-2 : ℂ)‖ ≤ 2 ∧ ‖(0 : ℂ)‖ ≤ 2 := by
  have hu : ‖Complex.exp (x * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I x
  have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h2.le, ?_, ?_⟩
  · calc ‖-1 - Complex.exp (x * Complex.I)‖ ≤ ‖(-1 : ℂ)‖ + ‖Complex.exp (x * Complex.I)‖ :=
          norm_sub_le _ _
      _ = 2 := by rw [norm_neg, h1, hu]; norm_num
  · calc ‖-1 + Complex.exp (x * Complex.I)‖ ≤ ‖(-1 : ℂ)‖ + ‖Complex.exp (x * Complex.I)‖ :=
          norm_add_le _ _
      _ = 2 := by rw [norm_neg, h1, hu]; norm_num
  · calc ‖1 - Complex.exp (x * Complex.I)‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (x * Complex.I)‖ :=
          norm_sub_le _ _
      _ = 2 := by rw [h1, hu]; norm_num
  · calc ‖1 + Complex.exp (x * Complex.I)‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (x * Complex.I)‖ :=
          norm_add_le _ _
      _ = 2 := by rw [h1, hu]; norm_num
  · rw [norm_mul, norm_neg, h2, hu, mul_one]
  · rw [norm_mul, h2, hu, mul_one]
  · rw [norm_neg, h2]
  · rw [norm_zero]
    norm_num

/-- A number of modulus at most `1` plus `-3` is not opposite to a negative multiple of a point
of the unit circle in the closed right half plane. -/
theorem notOpposite_neg_three_add_exp {w₀ : ℂ} (hw : ‖w₀‖ ≤ 1) {a y : ℝ} (ha : a < 0)
    (hy : 0 ≤ Real.cos y) :
    NotOpposite (-3 + w₀) ((a : ℂ) * Complex.exp (y * Complex.I)) := by
  refine notOpposite_neg_three_add hw ?_
    (mul_ne_zero (Complex.ofReal_ne_zero.2 ha.ne) (Complex.exp_ne_zero _))
  rw [re_ofReal_mul_exp]
  exact mul_nonpos_of_nonpos_of_nonneg ha.le hy

/-- A number of modulus at most `1` plus `3` is not opposite to a negative multiple of a point
of the unit circle in the closed left half plane. -/
theorem notOpposite_three_add_exp {w₀ : ℂ} (hw : ‖w₀‖ ≤ 1) {a y : ℝ} (ha : a < 0)
    (hy : Real.cos y ≤ 0) :
    NotOpposite (3 + w₀) ((a : ℂ) * Complex.exp (y * Complex.I)) := by
  refine notOpposite_three_add hw ?_
    (mul_ne_zero (Complex.ofReal_ne_zero.2 ha.ne) (Complex.exp_ne_zero _))
  rw [re_ofReal_mul_exp]
  exact mul_nonneg_of_nonpos_of_nonpos ha.le hy

/-- Good data for the first turn of the product that starts with the first pair, against the rigid
turn of the three punctures by the angle `y`, the pair having turned by the angle `x`. -/
theorem triGood_left_first (x y : ℝ) (hxy : 0 ≤ Real.cos (x - y)) (hy : 0 ≤ Real.cos y) :
    TriGood (-1 - Complex.exp (x * Complex.I)) (-1 + Complex.exp (x * Complex.I)) 2
      (-2 * Complex.exp (y * Complex.I)) 0 (2 * Complex.exp (y * Complex.I)) := by
  obtain ⟨h1, h2, h3, h4, -, -, h7, h8, h9⟩ := norm_params_le x
  obtain ⟨-, -, -, -, k5, k6, -, -, -⟩ := norm_params_le y
  have hu : ‖Complex.exp (x * Complex.I)‖ ≤ 1 := (Complex.norm_exp_ofReal_mul_I x).le
  have hu' : ‖-Complex.exp (x * Complex.I)‖ ≤ 1 := by
    rw [norm_neg]
    exact hu
  have e2 : ((-2 : ℝ) : ℂ) = -2 := by norm_num
  have e4 : ((-4 : ℝ) : ℂ) = -4 := by norm_num
  refine ⟨h1, h2, h7, k5, h9, k6, ?_, ?_, ?_⟩
  · have e : -1 - Complex.exp (x * Complex.I) - (-1 + Complex.exp (x * Complex.I)) =
        -2 * Complex.exp (x * Complex.I) := by ring
    have e' : -2 * Complex.exp (y * Complex.I) - 0 = -2 * Complex.exp (y * Complex.I) := by ring
    rw [e, e']
    exact notOpposite_neg_two_exp hxy
  · have e : -1 - Complex.exp (x * Complex.I) - 2 = -3 + -Complex.exp (x * Complex.I) := by ring
    have e' : -2 * Complex.exp (y * Complex.I) - 2 * Complex.exp (y * Complex.I) =
        -4 * Complex.exp (y * Complex.I) := by ring
    rw [e, e', ← e4]
    exact notOpposite_neg_three_add_exp hu' (by norm_num) hy
  · have e : -1 + Complex.exp (x * Complex.I) - 2 = -3 + Complex.exp (x * Complex.I) := by ring
    have e' : 0 - 2 * Complex.exp (y * Complex.I) = -2 * Complex.exp (y * Complex.I) := by ring
    rw [e, e', ← e2]
    exact notOpposite_neg_three_add_exp hu (by norm_num) hy

/-- Good data for the second turn of the product that starts with the first pair, against the rigid
turn of the three punctures by the angle `y`, the pair having turned by the angle `x`. -/
theorem triGood_left_second (x y : ℝ) (hxy : 0 ≤ Real.cos (x - y))
    (hy : 0 ≤ Real.cos y) (hy' : Real.cos y ≤ 0) :
    TriGood (1 - Complex.exp (x * Complex.I)) (-2) (1 + Complex.exp (x * Complex.I))
      (-2 * Complex.exp (y * Complex.I)) 0 (2 * Complex.exp (y * Complex.I)) := by
  obtain ⟨h1, h2, h3, h4, -, -, h7, h8, h9⟩ := norm_params_le x
  obtain ⟨-, -, -, -, k5, k6, -, -, -⟩ := norm_params_le y
  have hu : ‖Complex.exp (x * Complex.I)‖ ≤ 1 := (Complex.norm_exp_ofReal_mul_I x).le
  have hu' : ‖-Complex.exp (x * Complex.I)‖ ≤ 1 := by
    rw [norm_neg]
    exact hu
  have e2 : ((-2 : ℝ) : ℂ) = -2 := by norm_num
  have e4 : ((-4 : ℝ) : ℂ) = -4 := by norm_num
  refine ⟨h3, h8, h4, k5, h9, k6, ?_, ?_, ?_⟩
  · have e : 1 - Complex.exp (x * Complex.I) - (-2) = 3 + -Complex.exp (x * Complex.I) := by ring
    have e' : -2 * Complex.exp (y * Complex.I) - 0 = -2 * Complex.exp (y * Complex.I) := by ring
    rw [e, e', ← e2]
    exact notOpposite_three_add_exp hu' (by norm_num) hy'
  · have e : 1 - Complex.exp (x * Complex.I) - (1 + Complex.exp (x * Complex.I)) =
        -2 * Complex.exp (x * Complex.I) := by ring
    have e' : -2 * Complex.exp (y * Complex.I) - 2 * Complex.exp (y * Complex.I) =
        -4 * Complex.exp (y * Complex.I) := by ring
    rw [e, e']
    exact notOpposite_neg_two_exp_neg_four_exp hxy
  · have e : -2 - (1 + Complex.exp (x * Complex.I)) = -3 + -Complex.exp (x * Complex.I) := by ring
    have e' : 0 - 2 * Complex.exp (y * Complex.I) = -2 * Complex.exp (y * Complex.I) := by ring
    rw [e, e', ← e2]
    exact notOpposite_neg_three_add_exp hu' (by norm_num) hy

/-- Good data for the third turn of the product that starts with the first pair, against the rigid
turn of the three punctures by the angle `y`, the pair having turned by the angle `x`. -/
theorem triGood_left_third (x y : ℝ) (hxy : 0 ≤ Real.cos (x - y)) (hy' : Real.cos y ≤ 0) :
    TriGood 2 (-1 - Complex.exp (x * Complex.I)) (-1 + Complex.exp (x * Complex.I))
      (-2 * Complex.exp (y * Complex.I)) 0 (2 * Complex.exp (y * Complex.I)) := by
  obtain ⟨h1, h2, h3, h4, -, -, h7, h8, h9⟩ := norm_params_le x
  obtain ⟨-, -, -, -, k5, k6, -, -, -⟩ := norm_params_le y
  have hu : ‖Complex.exp (x * Complex.I)‖ ≤ 1 := (Complex.norm_exp_ofReal_mul_I x).le
  have hu' : ‖-Complex.exp (x * Complex.I)‖ ≤ 1 := by
    rw [norm_neg]
    exact hu
  have e2 : ((-2 : ℝ) : ℂ) = -2 := by norm_num
  have e4 : ((-4 : ℝ) : ℂ) = -4 := by norm_num
  refine ⟨h7, h1, h2, k5, h9, k6, ?_, ?_, ?_⟩
  · have e : 2 - (-1 - Complex.exp (x * Complex.I)) = 3 + Complex.exp (x * Complex.I) := by ring
    have e' : -2 * Complex.exp (y * Complex.I) - 0 = -2 * Complex.exp (y * Complex.I) := by ring
    rw [e, e', ← e2]
    exact notOpposite_three_add_exp hu (by norm_num) hy'
  · have e : 2 - (-1 + Complex.exp (x * Complex.I)) = 3 + -Complex.exp (x * Complex.I) := by ring
    have e' : -2 * Complex.exp (y * Complex.I) - 2 * Complex.exp (y * Complex.I) =
        -4 * Complex.exp (y * Complex.I) := by ring
    rw [e, e', ← e4]
    exact notOpposite_three_add_exp hu' (by norm_num) hy'
  · have e : -1 - Complex.exp (x * Complex.I) - (-1 + Complex.exp (x * Complex.I)) =
        -2 * Complex.exp (x * Complex.I) := by ring
    have e' : 0 - 2 * Complex.exp (y * Complex.I) = -2 * Complex.exp (y * Complex.I) := by ring
    rw [e, e']
    exact notOpposite_neg_two_exp hxy

/-- Good data for the first turn of the product that starts with the second pair, against the rigid
turn of the three punctures by the angle `y`, the pair having turned by the angle `x`. -/
theorem triGood_right_first (x y : ℝ) (hxy : 0 ≤ Real.cos (x - y)) (hy : 0 ≤ Real.cos y) :
    TriGood (-2) (1 - Complex.exp (x * Complex.I)) (1 + Complex.exp (x * Complex.I))
      (-2 * Complex.exp (y * Complex.I)) 0 (2 * Complex.exp (y * Complex.I)) := by
  obtain ⟨h1, h2, h3, h4, -, -, h7, h8, h9⟩ := norm_params_le x
  obtain ⟨-, -, -, -, k5, k6, -, -, -⟩ := norm_params_le y
  have hu : ‖Complex.exp (x * Complex.I)‖ ≤ 1 := (Complex.norm_exp_ofReal_mul_I x).le
  have hu' : ‖-Complex.exp (x * Complex.I)‖ ≤ 1 := by
    rw [norm_neg]
    exact hu
  have e2 : ((-2 : ℝ) : ℂ) = -2 := by norm_num
  have e4 : ((-4 : ℝ) : ℂ) = -4 := by norm_num
  refine ⟨h8, h3, h4, k5, h9, k6, ?_, ?_, ?_⟩
  · have e : -2 - (1 - Complex.exp (x * Complex.I)) = -3 + Complex.exp (x * Complex.I) := by ring
    have e' : -2 * Complex.exp (y * Complex.I) - 0 = -2 * Complex.exp (y * Complex.I) := by ring
    rw [e, e', ← e2]
    exact notOpposite_neg_three_add_exp hu (by norm_num) hy
  · have e : -2 - (1 + Complex.exp (x * Complex.I)) = -3 + -Complex.exp (x * Complex.I) := by ring
    have e' : -2 * Complex.exp (y * Complex.I) - 2 * Complex.exp (y * Complex.I) =
        -4 * Complex.exp (y * Complex.I) := by ring
    rw [e, e', ← e4]
    exact notOpposite_neg_three_add_exp hu' (by norm_num) hy
  · have e : 1 - Complex.exp (x * Complex.I) - (1 + Complex.exp (x * Complex.I)) =
        -2 * Complex.exp (x * Complex.I) := by ring
    have e' : 0 - 2 * Complex.exp (y * Complex.I) = -2 * Complex.exp (y * Complex.I) := by ring
    rw [e, e']
    exact notOpposite_neg_two_exp hxy

/-- Good data for the second turn of the product that starts with the second pair, against the rigid
turn of the three punctures by the angle `y`, the pair having turned by the angle `x`. -/
theorem triGood_right_second (x y : ℝ) (hxy : 0 ≤ Real.cos (x - y))
    (hy : 0 ≤ Real.cos y) (hy' : Real.cos y ≤ 0) :
    TriGood (-1 - Complex.exp (x * Complex.I)) 2 (-1 + Complex.exp (x * Complex.I))
      (-2 * Complex.exp (y * Complex.I)) 0 (2 * Complex.exp (y * Complex.I)) := by
  obtain ⟨h1, h2, h3, h4, -, -, h7, h8, h9⟩ := norm_params_le x
  obtain ⟨-, -, -, -, k5, k6, -, -, -⟩ := norm_params_le y
  have hu : ‖Complex.exp (x * Complex.I)‖ ≤ 1 := (Complex.norm_exp_ofReal_mul_I x).le
  have hu' : ‖-Complex.exp (x * Complex.I)‖ ≤ 1 := by
    rw [norm_neg]
    exact hu
  have e2 : ((-2 : ℝ) : ℂ) = -2 := by norm_num
  have e4 : ((-4 : ℝ) : ℂ) = -4 := by norm_num
  refine ⟨h1, h7, h2, k5, h9, k6, ?_, ?_, ?_⟩
  · have e : -1 - Complex.exp (x * Complex.I) - 2 = -3 + -Complex.exp (x * Complex.I) := by ring
    have e' : -2 * Complex.exp (y * Complex.I) - 0 = -2 * Complex.exp (y * Complex.I) := by ring
    rw [e, e', ← e2]
    exact notOpposite_neg_three_add_exp hu' (by norm_num) hy
  · have e : -1 - Complex.exp (x * Complex.I) - (-1 + Complex.exp (x * Complex.I)) =
        -2 * Complex.exp (x * Complex.I) := by ring
    have e' : -2 * Complex.exp (y * Complex.I) - 2 * Complex.exp (y * Complex.I) =
        -4 * Complex.exp (y * Complex.I) := by ring
    rw [e, e']
    exact notOpposite_neg_two_exp_neg_four_exp hxy
  · have e : 2 - (-1 + Complex.exp (x * Complex.I)) = 3 + -Complex.exp (x * Complex.I) := by ring
    have e' : 0 - 2 * Complex.exp (y * Complex.I) = -2 * Complex.exp (y * Complex.I) := by ring
    rw [e, e', ← e2]
    exact notOpposite_three_add_exp hu' (by norm_num) hy'

/-- Good data for the third turn of the product that starts with the second pair, against the rigid
turn of the three punctures by the angle `y`, the pair having turned by the angle `x`. -/
theorem triGood_right_third (x y : ℝ) (hxy : 0 ≤ Real.cos (x - y)) (hy' : Real.cos y ≤ 0) :
    TriGood (1 - Complex.exp (x * Complex.I)) (1 + Complex.exp (x * Complex.I)) (-2)
      (-2 * Complex.exp (y * Complex.I)) 0 (2 * Complex.exp (y * Complex.I)) := by
  obtain ⟨h1, h2, h3, h4, -, -, h7, h8, h9⟩ := norm_params_le x
  obtain ⟨-, -, -, -, k5, k6, -, -, -⟩ := norm_params_le y
  have hu : ‖Complex.exp (x * Complex.I)‖ ≤ 1 := (Complex.norm_exp_ofReal_mul_I x).le
  have hu' : ‖-Complex.exp (x * Complex.I)‖ ≤ 1 := by
    rw [norm_neg]
    exact hu
  have e2 : ((-2 : ℝ) : ℂ) = -2 := by norm_num
  have e4 : ((-4 : ℝ) : ℂ) = -4 := by norm_num
  refine ⟨h3, h4, h8, k5, h9, k6, ?_, ?_, ?_⟩
  · have e : 1 - Complex.exp (x * Complex.I) - (1 + Complex.exp (x * Complex.I)) =
        -2 * Complex.exp (x * Complex.I) := by ring
    have e' : -2 * Complex.exp (y * Complex.I) - 0 = -2 * Complex.exp (y * Complex.I) := by ring
    rw [e, e']
    exact notOpposite_neg_two_exp hxy
  · have e : 1 - Complex.exp (x * Complex.I) - (-2) = 3 + -Complex.exp (x * Complex.I) := by ring
    have e' : -2 * Complex.exp (y * Complex.I) - 2 * Complex.exp (y * Complex.I) =
        -4 * Complex.exp (y * Complex.I) := by ring
    rw [e, e', ← e4]
    exact notOpposite_three_add_exp hu' (by norm_num) hy'
  · have e : 1 + Complex.exp (x * Complex.I) - (-2) = 3 + Complex.exp (x * Complex.I) := by ring
    have e' : 0 - 2 * Complex.exp (y * Complex.I) = -2 * Complex.exp (y * Complex.I) := by ring
    rw [e, e', ← e2]
    exact notOpposite_three_add_exp hu (by norm_num) hy'

/-! ### Rigid turns of three punctures -/

/-- The disc of radius `4 / (n + 1)` about an inner puncture `p_{i+1}` lies in the closed unit
disc. -/
theorem norm_standardCoord_succ_add_le {n i : ℕ} (hi : i + 2 < n) :
    ‖(standardCoord n (i + 1) : ℂ)‖ + 4 / ((n : ℝ) + 1) ≤ 1 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hi' : (i : ℝ) + 3 ≤ n := by exact_mod_cast (by omega : i + 3 ≤ n)
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rw [Complex.norm_real, Real.norm_eq_abs, standardCoord, abs_div, abs_of_pos hn, ← add_div,
    div_le_one hn]
  have h : |2 * ((i + 1 : ℕ) : ℝ) + 1 - n| ≤ n - 3 := by
    rw [abs_le]
    push_cast
    constructor <;> linarith
  linarith

/-- The standard configuration with the labels permuted by `α`, turned about the puncture
`p_{i+1}` by the twist of radius `4 / (n + 1)` and angle `a`: the punctures `p_i` and `p_{i+2}`
turn rigidly about `p_{i+1}` by the angle `a`, and all the other punctures rest. -/
noncomputable def turnConf (n i : ℕ) (hi : i + 2 < n) (α : Equiv.Perm (Fin n)) (a : ℝ) :
    DiscConf n :=
  ⟨fun k => DiscTwist.rotate (standardCoord n (i + 1)) (4 / ((n : ℝ) + 1)) a
      (standardCoord n (α k)),
    fun _ _ hjk => α.injective (Fin.val_injective ((standardCoord_strictMono n).injective
      (Complex.ofReal_injective (rotate_injective' _ _ _ hjk)))),
    fun k => norm_rotate_lt (by positivity) (norm_standardCoord_succ_add_le hi) a (by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_standardCoord_lt (α k).isLt)⟩

/-- The points of a turned configuration, in the three-point form. -/
theorem turnConf_apply (n i : ℕ) (hi : i + 2 < n) (α : Equiv.Perm (Fin n)) (a : ℝ) (k : Fin n) :
    (turnConf n i hi α a).1 k = triPos n i (-2 * Complex.exp (a * Complex.I)) 0
      (2 * Complex.exp (a * Complex.I)) (α k) :=
  rotate_standardCoord_eq_triPos n i (α k) a

/-- The turned configuration depends continuously on the angle. -/
theorem continuous_turnConf (n i : ℕ) (hi : i + 2 < n) (α : Equiv.Perm (Fin n)) :
    Continuous (turnConf n i hi α) :=
  Continuous.subtype_mk (continuous_pi fun _ => DiscTwist.continuous_rotate_comp _
    continuous_const continuous_id continuous_const fun _ => by positivity) _

/-- Turning by the angle `0` changes nothing. -/
theorem turnConf_zero (n i : ℕ) (hi : i + 2 < n) (α : Equiv.Perm (Fin n)) :
    turnConf n i hi α 0 = stdConf n α :=
  Subtype.ext (funext fun _ => DiscTwist.rotate_zero _ _ _)

/-- The path of configurations along which the standard configuration turns about `p_{i+1}` by
the angle `f s` at the time `s`. -/
noncomputable def turnPath (n i : ℕ) (hi : i + 2 < n) (α : Equiv.Perm (Fin n)) (f : C(ℝ, ℝ))
    {x y : DiscConf n} (h0 : turnConf n i hi α (f 0) = x) (h1 : turnConf n i hi α (f 1) = y) :
    Path x y where
  toFun s := turnConf n i hi α (f s)
  continuous_toFun := (continuous_turnConf n i hi α).comp (f.continuous.comp continuous_subtype_val)
  source' := by simpa using h0
  target' := by simpa using h1

/-- The configuration at the time `s` of a path of turns. -/
theorem turnPath_apply (n i : ℕ) (hi : i + 2 < n) (α : Equiv.Perm (Fin n)) (f : C(ℝ, ℝ))
    {x y : DiscConf n} (h0 : turnConf n i hi α (f 0) = x) (h1 : turnConf n i hi α (f 1) = y)
    (s : unitInterval) : turnPath n i hi α f h0 h1 s = turnConf n i hi α (f s) :=
  rfl

/-- The point of the unit circle at the angle `π` or `-π` is `-1`. -/
theorem exp_turn_mul_I (b : Bool) :
    Complex.exp (((bif b then Real.pi else -Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
  cases b
  · simp only [cond_false, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I,
      inv_neg_one]
  · simp only [cond_true, Complex.exp_pi_mul_I]

/-- The cosine does not see the direction of the turn. -/
theorem cos_turn_mul (b : Bool) (r : ℝ) :
    Real.cos ((bif b then Real.pi else -Real.pi) * r) = Real.cos (Real.pi * r) := by
  cases b
  · simp only [cond_false, neg_mul, Real.cos_neg]
  · simp only [cond_true]

/-- After half a turn in either direction the punctures `p_i` and `p_{i+2}` have exchanged their
places: the end of the product of rotations that starts with the pair `p_i`, `p_{i+1}`. -/
theorem turnConf_turn_eq_left (n : ℕ) (i j : Fin (n - 1)) (hij : (i : ℕ) + 1 = j)
    (hi : (i : ℕ) + 2 < n) (b : Bool) (α : Equiv.Perm (Fin n)) :
    turnConf n i hi α (bif b then Real.pi else -Real.pi) =
      stdConf n (BraidGroup.adjSwap n i * (BraidGroup.adjSwap n j *
        (BraidGroup.adjSwap n i * α))) := by
  apply Subtype.ext
  funext k
  rw [turnConf_apply, stdConf_apply, exp_turn_mul_I]
  simp only [Equiv.Perm.mul_apply]
  rw [← triPos_standard n i, triPos_adjSwap, triPos_adjSwap_succ n i j hij.symm, triPos_adjSwap]
  norm_num

/-- After half a turn in either direction the punctures `p_i` and `p_{i+2}` have exchanged their
places: the end of the product of rotations that starts with the pair `p_{i+1}`, `p_{i+2}`. -/
theorem turnConf_turn_eq_right (n : ℕ) (i j : Fin (n - 1)) (hij : (i : ℕ) + 1 = j)
    (hi : (i : ℕ) + 2 < n) (b : Bool) (α : Equiv.Perm (Fin n)) :
    turnConf n i hi α (bif b then Real.pi else -Real.pi) =
      stdConf n (BraidGroup.adjSwap n j * (BraidGroup.adjSwap n i *
        (BraidGroup.adjSwap n j * α))) := by
  apply Subtype.ext
  funext k
  rw [turnConf_apply, stdConf_apply, exp_turn_mul_I]
  simp only [Equiv.Perm.mul_apply]
  rw [← triPos_standard n i, triPos_adjSwap_succ n i j hij.symm, triPos_adjSwap,
    triPos_adjSwap_succ n i j hij.symm]
  norm_num

/-- The angle of the rigid turn that accompanies a product of three rotations: it grows from
`0` to a quarter turn during the first rotation (the first half of the time), stays there
during the second (the third quarter of the time) and grows to half a turn during the third.
The turn is counterclockwise if `b` is true and clockwise otherwise. -/
noncomputable def halfTurnAngle (b : Bool) : C(ℝ, ℝ) :=
  ⟨fun s => (bif b then Real.pi else -Real.pi) * (min s (1 / 2) + max 0 (2 * s - 3 / 2)),
    by fun_prop⟩

/-- The angle of the accompanying turn during the first rotation. -/
theorem halfTurnAngle_of_le (b : Bool) {s : ℝ} (hs : s ≤ 1 / 2) :
    halfTurnAngle b s = (bif b then Real.pi else -Real.pi) * s := by
  show (bif b then Real.pi else -Real.pi) * (min s (1 / 2) + max 0 (2 * s - 3 / 2)) = _
  rw [min_eq_left hs, max_eq_left (by linarith), add_zero]

/-- The angle of the accompanying turn during the second rotation. -/
theorem halfTurnAngle_of_le_of_le (b : Bool) {s : ℝ} (hs : 1 / 2 ≤ s) (hs' : s ≤ 3 / 4) :
    halfTurnAngle b s = (bif b then Real.pi else -Real.pi) * (1 / 2) := by
  show (bif b then Real.pi else -Real.pi) * (min s (1 / 2) + max 0 (2 * s - 3 / 2)) = _
  rw [min_eq_right hs, max_eq_left (by linarith), add_zero]

/-- The angle of the accompanying turn during the third rotation. -/
theorem halfTurnAngle_of_ge (b : Bool) {s : ℝ} (hs : 3 / 4 ≤ s) :
    halfTurnAngle b s = (bif b then Real.pi else -Real.pi) * (2 * s - 1) := by
  show (bif b then Real.pi else -Real.pi) * (min s (1 / 2) + max 0 (2 * s - 3 / 2)) = _
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  ring

/-- The accompanying turn starts at the angle `0`. -/
theorem halfTurnAngle_zero (b : Bool) : halfTurnAngle b 0 = 0 := by
  rw [halfTurnAngle_of_le b (by norm_num), mul_zero]

/-- The accompanying turn ends at half a turn. -/
theorem halfTurnAngle_one (b : Bool) :
    halfTurnAngle b 1 = bif b then Real.pi else -Real.pi := by
  rw [halfTurnAngle_of_ge b (by norm_num)]
  ring

/-! ### Products of three paths -/

/-- A product of three paths during the first half of the time. -/
theorem trans_trans_apply_of_le {X : Type*} [TopologicalSpace X] {x y z w : X} (p : Path x y)
    (q : Path y z) (r : Path z w) (s : unitInterval) (hs : (s : ℝ) ≤ 1 / 2)
    (h : 2 * (s : ℝ) ∈ Set.Icc (0 : ℝ) 1) : (p.trans (q.trans r)) s = p ⟨2 * s, h⟩ := by
  rw [Path.trans_apply, dif_pos hs]

/-- A product of three paths during the third quarter of the time. -/
theorem trans_trans_apply_of_le_of_le {X : Type*} [TopologicalSpace X] {x y z w : X}
    (p : Path x y) (q : Path y z) (r : Path z w) (s : unitInterval) (hs : 1 / 2 < (s : ℝ))
    (hs' : (s : ℝ) ≤ 3 / 4) (h : 2 * (2 * (s : ℝ) - 1) ∈ Set.Icc (0 : ℝ) 1) :
    (p.trans (q.trans r)) s = q ⟨2 * (2 * s - 1), h⟩ := by
  rw [Path.trans_apply, dif_neg (not_le.2 hs), Path.trans_apply, dif_pos]
  show 2 * (s : ℝ) - 1 ≤ 1 / 2
  linarith

/-- A product of three paths during the last quarter of the time. -/
theorem trans_trans_apply_of_ge {X : Type*} [TopologicalSpace X] {x y z w : X} (p : Path x y)
    (q : Path y z) (r : Path z w) (s : unitInterval) (hs : 3 / 4 < (s : ℝ))
    (h : 2 * (2 * (s : ℝ) - 1) - 1 ∈ Set.Icc (0 : ℝ) 1) :
    (p.trans (q.trans r)) s = r ⟨2 * (2 * s - 1) - 1, h⟩ := by
  rw [Path.trans_apply, dif_neg (not_le.2 (by linarith)), Path.trans_apply, dif_neg]
  show ¬ 2 * (s : ℝ) - 1 ≤ 1 / 2
  linarith

/-! ### The braid relation -/

/-- The product of the rotations of the pairs `(p_i, p_{i+1})`, `(p_{i+1}, p_{i+2})`,
`(p_i, p_{i+1})`, all in the same direction, is homotopic to the rigid half turn of the three
punctures about the middle one. -/
theorem rotPath_trans_homotopic_turnPath_left (n : ℕ) (i j : Fin (n - 1))
    (hij : (i : ℕ) + 1 = j) (hi : (i : ℕ) + 2 < n) (b : Bool) (α : Equiv.Perm (Fin n))
    (h0 : turnConf n i hi α (halfTurnAngle b 0) = stdConf n α)
    (h1 : turnConf n i hi α (halfTurnAngle b 1) = stdConf n (BraidGroup.adjSwap n i *
      (BraidGroup.adjSwap n j * (BraidGroup.adjSwap n i * α)))) :
    ((rotPath n i b α).trans ((rotPath n j b (BraidGroup.adjSwap n i * α)).trans
      (rotPath n i b (BraidGroup.adjSwap n j * (BraidGroup.adjSwap n i * α))))).Homotopic
      (turnPath n i hi α (halfTurnAngle b) h0 h1) := by
  apply DiscConf.homotopic_of_notOpposite
  intro s k l hkl
  have hne : ((α k : Fin n) : ℕ) ≠ ((α l : Fin n) : ℕ) := fun h => hkl (α.injective (Fin.ext h))
  have hs0 : (0 : ℝ) ≤ s := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  have hpi := Real.pi_pos
  rcases le_or_gt (s : ℝ) (1 / 2) with hs | hs
  · have hW : ∀ k, (((rotPath n i b α).trans ((rotPath n j b (BraidGroup.adjSwap n i * α)).trans
        (rotPath n i b (BraidGroup.adjSwap n j * (BraidGroup.adjSwap n i * α))))) s).1 k =
        triPos n i
          (-1 - Complex.exp ((((bif b then Real.pi else -Real.pi) * (2 * (s : ℝ)) : ℝ) : ℂ) *
            Complex.I))
          (-1 + Complex.exp ((((bif b then Real.pi else -Real.pi) * (2 * (s : ℝ)) : ℝ) : ℂ) *
            Complex.I)) 2 (α k) := by
      intro k
      rw [trans_trans_apply_of_le _ _ _ s hs ⟨by linarith, by linarith⟩, rotPath_apply]
      exact rotate_standardMid_eq_triPos n i (α k) _
    have hD : ∀ k, (turnPath n i hi α (halfTurnAngle b) h0 h1 s).1 k = triPos n i
        (-2 * Complex.exp ((((bif b then Real.pi else -Real.pi) * (s : ℝ) : ℝ) : ℂ) * Complex.I))
        0 (2 * Complex.exp ((((bif b then Real.pi else -Real.pi) * (s : ℝ) : ℝ) : ℂ) *
          Complex.I)) (α k) := by
      intro k
      rw [turnPath_apply, turnConf_apply, halfTurnAngle_of_le b hs]
    have hc : 0 ≤ Real.cos ((bif b then Real.pi else -Real.pi) * (s : ℝ)) := by
      rw [cos_turn_mul]
      exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
    have hG := triGood_left_first ((bif b then Real.pi else -Real.pi) * (2 * (s : ℝ)))
      ((bif b then Real.pi else -Real.pi) * (s : ℝ)) (by
        have e : (bif b then Real.pi else -Real.pi) * (2 * (s : ℝ)) -
            (bif b then Real.pi else -Real.pi) * (s : ℝ) =
            (bif b then Real.pi else -Real.pi) * (s : ℝ) := by ring
        rw [e]
        exact hc) hc
    rw [hW k, hW l, hD k, hD l]
    exact hG.notOpposite n i hne
  rcases le_or_gt (s : ℝ) (3 / 4) with hs' | hs'
  · have hW : ∀ k, (((rotPath n i b α).trans ((rotPath n j b (BraidGroup.adjSwap n i * α)).trans
        (rotPath n i b (BraidGroup.adjSwap n j * (BraidGroup.adjSwap n i * α))))) s).1 k =
        triPos n i
          (1 - Complex.exp ((((bif b then Real.pi else -Real.pi) * (2 * (2 * (s : ℝ) - 1)) : ℝ) :
            ℂ) * Complex.I)) (-2)
          (1 + Complex.exp ((((bif b then Real.pi else -Real.pi) * (2 * (2 * (s : ℝ) - 1)) : ℝ) :
            ℂ) * Complex.I)) (α k) := by
      intro k
      rw [trans_trans_apply_of_le_of_le _ _ _ s hs hs' ⟨by linarith, by linarith⟩, rotPath_apply,
        ← triPos_adjSwap]
      have e := rotate_standardMid_succ_eq_triPos n i (BraidGroup.adjSwap n i (α k))
        ((bif b then Real.pi else -Real.pi) * (2 * (2 * (s : ℝ) - 1)))
      rw [← e]
      show DiscTwist.rotate (standardMid n (j : ℕ)) _ _ _ = _
      rw [← hij]
      rfl
    have hD : ∀ k, (turnPath n i hi α (halfTurnAngle b) h0 h1 s).1 k = triPos n i
        (-2 * Complex.exp ((((bif b then Real.pi else -Real.pi) * (1 / 2) : ℝ) : ℂ) * Complex.I))
        0 (2 * Complex.exp ((((bif b then Real.pi else -Real.pi) * (1 / 2) : ℝ) : ℂ) *
          Complex.I)) (α k) := by
      intro k
      rw [turnPath_apply, turnConf_apply, halfTurnAngle_of_le_of_le b hs.le hs']
    have hc : Real.cos ((bif b then Real.pi else -Real.pi) * (1 / 2)) = 0 := by
      rw [cos_turn_mul]
      have e : Real.pi * (1 / 2) = Real.pi / 2 := by ring
      rw [e, Real.cos_pi_div_two]
    have hG := triGood_left_second ((bif b then Real.pi else -Real.pi) * (2 * (2 * (s : ℝ) - 1)))
      ((bif b then Real.pi else -Real.pi) * (1 / 2)) (by
        have e : (bif b then Real.pi else -Real.pi) * (2 * (2 * (s : ℝ) - 1)) -
            (bif b then Real.pi else -Real.pi) * (1 / 2) =
            (bif b then Real.pi else -Real.pi) * (4 * (s : ℝ) - 5 / 2) := by ring
        rw [e, cos_turn_mul]
        exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) (by nlinarith))
      hc.ge hc.le
    rw [hW k, hW l, hD k, hD l]
    exact hG.notOpposite n i hne
  · have hW : ∀ k, (((rotPath n i b α).trans ((rotPath n j b (BraidGroup.adjSwap n i * α)).trans
        (rotPath n i b (BraidGroup.adjSwap n j * (BraidGroup.adjSwap n i * α))))) s).1 k =
        triPos n i 2
          (-1 - Complex.exp ((((bif b then Real.pi else -Real.pi) *
            (2 * (2 * (s : ℝ) - 1) - 1) : ℝ) : ℂ) * Complex.I))
          (-1 + Complex.exp ((((bif b then Real.pi else -Real.pi) *
            (2 * (2 * (s : ℝ) - 1) - 1) : ℝ) : ℂ) * Complex.I)) (α k) := by
      intro k
      rw [trans_trans_apply_of_ge _ _ _ s hs' ⟨by linarith, by linarith⟩, rotPath_apply,
        ← triPos_adjSwap, ← triPos_adjSwap_succ n i j hij.symm]
      exact rotate_standardMid_eq_triPos n i
        (BraidGroup.adjSwap n j (BraidGroup.adjSwap n i (α k))) _
    have hD : ∀ k, (turnPath n i hi α (halfTurnAngle b) h0 h1 s).1 k = triPos n i
        (-2 * Complex.exp ((((bif b then Real.pi else -Real.pi) * (2 * (s : ℝ) - 1) : ℝ) : ℂ) *
          Complex.I))
        0 (2 * Complex.exp ((((bif b then Real.pi else -Real.pi) * (2 * (s : ℝ) - 1) : ℝ) : ℂ) *
          Complex.I)) (α k) := by
      intro k
      rw [turnPath_apply, turnConf_apply, halfTurnAngle_of_ge b hs'.le]
    have hG := triGood_left_third
      ((bif b then Real.pi else -Real.pi) * (2 * (2 * (s : ℝ) - 1) - 1))
      ((bif b then Real.pi else -Real.pi) * (2 * (s : ℝ) - 1)) (by
        have e : (bif b then Real.pi else -Real.pi) * (2 * (2 * (s : ℝ) - 1) - 1) -
            (bif b then Real.pi else -Real.pi) * (2 * (s : ℝ) - 1) =
            (bif b then Real.pi else -Real.pi) * (2 * (s : ℝ) - 2) := by ring
        rw [e, cos_turn_mul]
        exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) (by nlinarith)) (by
        rw [cos_turn_mul]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith))
    rw [hW k, hW l, hD k, hD l]
    exact hG.notOpposite n i hne

/-- The product of the rotations of the pairs `(p_{i+1}, p_{i+2})`, `(p_i, p_{i+1})`,
`(p_{i+1}, p_{i+2})`, all in the same direction, is homotopic to the rigid half turn of the three
punctures about the middle one. -/
theorem rotPath_trans_homotopic_turnPath_right (n : ℕ) (i j : Fin (n - 1))
    (hij : (i : ℕ) + 1 = j) (hi : (i : ℕ) + 2 < n) (b : Bool) (α : Equiv.Perm (Fin n))
    (h0 : turnConf n i hi α (halfTurnAngle b 0) = stdConf n α)
    (h1 : turnConf n i hi α (halfTurnAngle b 1) = stdConf n (BraidGroup.adjSwap n j *
      (BraidGroup.adjSwap n i * (BraidGroup.adjSwap n j * α)))) :
    ((rotPath n j b α).trans ((rotPath n i b (BraidGroup.adjSwap n j * α)).trans
      (rotPath n j b (BraidGroup.adjSwap n i * (BraidGroup.adjSwap n j * α))))).Homotopic
      (turnPath n i hi α (halfTurnAngle b) h0 h1) := by
  apply DiscConf.homotopic_of_notOpposite
  intro s k l hkl
  have hne : ((α k : Fin n) : ℕ) ≠ ((α l : Fin n) : ℕ) := fun h => hkl (α.injective (Fin.ext h))
  have hs0 : (0 : ℝ) ≤ s := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  have hpi := Real.pi_pos
  rcases le_or_gt (s : ℝ) (1 / 2) with hs | hs
  · have hW : ∀ k, (((rotPath n j b α).trans ((rotPath n i b (BraidGroup.adjSwap n j * α)).trans
        (rotPath n j b (BraidGroup.adjSwap n i * (BraidGroup.adjSwap n j * α))))) s).1 k =
        triPos n i (-2)
          (1 - Complex.exp ((((bif b then Real.pi else -Real.pi) * (2 * (s : ℝ)) : ℝ) : ℂ) *
            Complex.I))
          (1 + Complex.exp ((((bif b then Real.pi else -Real.pi) * (2 * (s : ℝ)) : ℝ) : ℂ) *
            Complex.I)) (α k) := by
      intro k
      rw [trans_trans_apply_of_le _ _ _ s hs ⟨by linarith, by linarith⟩, rotPath_apply]
      have e := rotate_standardMid_succ_eq_triPos n i (α k)
        ((bif b then Real.pi else -Real.pi) * (2 * (s : ℝ)))
      rw [← e]
      show DiscTwist.rotate (standardMid n (j : ℕ)) _ _ _ = _
      rw [← hij]
    have hD : ∀ k, (turnPath n i hi α (halfTurnAngle b) h0 h1 s).1 k = triPos n i
        (-2 * Complex.exp ((((bif b then Real.pi else -Real.pi) * (s : ℝ) : ℝ) : ℂ) * Complex.I))
        0 (2 * Complex.exp ((((bif b then Real.pi else -Real.pi) * (s : ℝ) : ℝ) : ℂ) *
          Complex.I)) (α k) := by
      intro k
      rw [turnPath_apply, turnConf_apply, halfTurnAngle_of_le b hs]
    have hc : 0 ≤ Real.cos ((bif b then Real.pi else -Real.pi) * (s : ℝ)) := by
      rw [cos_turn_mul]
      exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
    have hG := triGood_right_first ((bif b then Real.pi else -Real.pi) * (2 * (s : ℝ)))
      ((bif b then Real.pi else -Real.pi) * (s : ℝ)) (by
        have e : (bif b then Real.pi else -Real.pi) * (2 * (s : ℝ)) -
            (bif b then Real.pi else -Real.pi) * (s : ℝ) =
            (bif b then Real.pi else -Real.pi) * (s : ℝ) := by ring
        rw [e]
        exact hc) hc
    rw [hW k, hW l, hD k, hD l]
    exact hG.notOpposite n i hne
  rcases le_or_gt (s : ℝ) (3 / 4) with hs' | hs'
  · have hW : ∀ k, (((rotPath n j b α).trans ((rotPath n i b (BraidGroup.adjSwap n j * α)).trans
        (rotPath n j b (BraidGroup.adjSwap n i * (BraidGroup.adjSwap n j * α))))) s).1 k =
        triPos n i
          (-1 - Complex.exp ((((bif b then Real.pi else -Real.pi) * (2 * (2 * (s : ℝ) - 1)) :
            ℝ) : ℂ) * Complex.I)) 2
          (-1 + Complex.exp ((((bif b then Real.pi else -Real.pi) * (2 * (2 * (s : ℝ) - 1)) :
            ℝ) : ℂ) * Complex.I)) (α k) := by
      intro k
      rw [trans_trans_apply_of_le_of_le _ _ _ s hs hs' ⟨by linarith, by linarith⟩, rotPath_apply,
        ← triPos_adjSwap_succ n i j hij.symm]
      exact rotate_standardMid_eq_triPos n i (BraidGroup.adjSwap n j (α k)) _
    have hD : ∀ k, (turnPath n i hi α (halfTurnAngle b) h0 h1 s).1 k = triPos n i
        (-2 * Complex.exp ((((bif b then Real.pi else -Real.pi) * (1 / 2) : ℝ) : ℂ) * Complex.I))
        0 (2 * Complex.exp ((((bif b then Real.pi else -Real.pi) * (1 / 2) : ℝ) : ℂ) *
          Complex.I)) (α k) := by
      intro k
      rw [turnPath_apply, turnConf_apply, halfTurnAngle_of_le_of_le b hs.le hs']
    have hc : Real.cos ((bif b then Real.pi else -Real.pi) * (1 / 2)) = 0 := by
      rw [cos_turn_mul]
      have e : Real.pi * (1 / 2) = Real.pi / 2 := by ring
      rw [e, Real.cos_pi_div_two]
    have hG := triGood_right_second
      ((bif b then Real.pi else -Real.pi) * (2 * (2 * (s : ℝ) - 1)))
      ((bif b then Real.pi else -Real.pi) * (1 / 2)) (by
        have e : (bif b then Real.pi else -Real.pi) * (2 * (2 * (s : ℝ) - 1)) -
            (bif b then Real.pi else -Real.pi) * (1 / 2) =
            (bif b then Real.pi else -Real.pi) * (4 * (s : ℝ) - 5 / 2) := by ring
        rw [e, cos_turn_mul]
        exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) (by nlinarith))
      hc.ge hc.le
    rw [hW k, hW l, hD k, hD l]
    exact hG.notOpposite n i hne
  · have hW : ∀ k, (((rotPath n j b α).trans ((rotPath n i b (BraidGroup.adjSwap n j * α)).trans
        (rotPath n j b (BraidGroup.adjSwap n i * (BraidGroup.adjSwap n j * α))))) s).1 k =
        triPos n i
          (1 - Complex.exp ((((bif b then Real.pi else -Real.pi) *
            (2 * (2 * (s : ℝ) - 1) - 1) : ℝ) : ℂ) * Complex.I))
          (1 + Complex.exp ((((bif b then Real.pi else -Real.pi) *
            (2 * (2 * (s : ℝ) - 1) - 1) : ℝ) : ℂ) * Complex.I)) (-2) (α k) := by
      intro k
      rw [trans_trans_apply_of_ge _ _ _ s hs' ⟨by linarith, by linarith⟩, rotPath_apply,
        ← triPos_adjSwap_succ n i j hij.symm, ← triPos_adjSwap]
      have e := rotate_standardMid_succ_eq_triPos n i
        (BraidGroup.adjSwap n i (BraidGroup.adjSwap n j (α k)))
        ((bif b then Real.pi else -Real.pi) * (2 * (2 * (s : ℝ) - 1) - 1))
      rw [← e]
      show DiscTwist.rotate (standardMid n (j : ℕ)) _ _ _ = _
      rw [← hij]
      rfl
    have hD : ∀ k, (turnPath n i hi α (halfTurnAngle b) h0 h1 s).1 k = triPos n i
        (-2 * Complex.exp ((((bif b then Real.pi else -Real.pi) * (2 * (s : ℝ) - 1) : ℝ) : ℂ) *
          Complex.I))
        0 (2 * Complex.exp ((((bif b then Real.pi else -Real.pi) * (2 * (s : ℝ) - 1) : ℝ) : ℂ) *
          Complex.I)) (α k) := by
      intro k
      rw [turnPath_apply, turnConf_apply, halfTurnAngle_of_ge b hs'.le]
    have hG := triGood_right_third
      ((bif b then Real.pi else -Real.pi) * (2 * (2 * (s : ℝ) - 1) - 1))
      ((bif b then Real.pi else -Real.pi) * (2 * (s : ℝ) - 1)) (by
        have e : (bif b then Real.pi else -Real.pi) * (2 * (2 * (s : ℝ) - 1) - 1) -
            (bif b then Real.pi else -Real.pi) * (2 * (s : ℝ) - 1) =
            (bif b then Real.pi else -Real.pi) * (2 * (s : ℝ) - 2) := by ring
        rw [e, cos_turn_mul]
        exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) (by nlinarith)) (by
        rw [cos_turn_mul]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith))
    rw [hW k, hW l, hD k, hD l]
    exact hG.notOpposite n i hne

/-- The two threefold products of transpositions of neighbours give the same standard
configuration. -/
theorem stdConf_adjSwap_braid (n : ℕ) (i j : Fin (n - 1)) (hij : (i : ℕ) + 1 = j)
    (α : Equiv.Perm (Fin n)) :
    stdConf n (BraidGroup.adjSwap n i * (BraidGroup.adjSwap n j * (BraidGroup.adjSwap n i * α))) =
      stdConf n (BraidGroup.adjSwap n j * (BraidGroup.adjSwap n i *
        (BraidGroup.adjSwap n j * α))) := by
  rw [← mul_assoc, ← mul_assoc, BraidGroup.adjSwap_braid n i j hij, mul_assoc, mul_assoc]

/-- Homotopic paths stay homotopic when their common end is renamed. -/
theorem homotopic_cast_right {X : Type*} [TopologicalSpace X] {x y y' : X} {p q : Path x y}
    (h : p.Homotopic q) (hy : y' = y) : (p.cast rfl hy).Homotopic (q.cast rfl hy) := by
  subst hy
  exact h

/-- **The braid relation for rotation paths.**  For neighbouring pairs of punctures, the product
of the rotations of the first pair, the second pair and the first pair again is homotopic to the
product of the rotations of the second pair, the first pair and the second pair again, all
rotations having the same direction. -/
theorem rotPath_braid_homotopic (n : ℕ) (i j : Fin (n - 1)) (hij : (i : ℕ) + 1 = j) (b : Bool)
    (α : Equiv.Perm (Fin n))
    (h : stdConf n (BraidGroup.adjSwap n i * (BraidGroup.adjSwap n j *
        (BraidGroup.adjSwap n i * α))) =
      stdConf n (BraidGroup.adjSwap n j * (BraidGroup.adjSwap n i *
        (BraidGroup.adjSwap n j * α)))) :
    ((rotPath n i b α).trans ((rotPath n j b (BraidGroup.adjSwap n i * α)).trans
      (rotPath n i b (BraidGroup.adjSwap n j * (BraidGroup.adjSwap n i * α))))).Homotopic
      (((rotPath n j b α).trans ((rotPath n i b (BraidGroup.adjSwap n j * α)).trans
        (rotPath n j b (BraidGroup.adjSwap n i * (BraidGroup.adjSwap n j * α))))).cast rfl h) := by
  have hi : (i : ℕ) + 2 < n := by
    have := j.isLt
    omega
  have h0 : turnConf n i hi α (halfTurnAngle b 0) = stdConf n α := by
    rw [halfTurnAngle_zero, turnConf_zero]
  have h1 : turnConf n i hi α (halfTurnAngle b 1) = stdConf n (BraidGroup.adjSwap n i *
      (BraidGroup.adjSwap n j * (BraidGroup.adjSwap n i * α))) := by
    rw [halfTurnAngle_one, turnConf_turn_eq_left n i j hij hi]
  have h1' : turnConf n i hi α (halfTurnAngle b 1) = stdConf n (BraidGroup.adjSwap n j *
      (BraidGroup.adjSwap n i * (BraidGroup.adjSwap n j * α))) := by
    rw [halfTurnAngle_one, turnConf_turn_eq_right n i j hij hi]
  have hl := rotPath_trans_homotopic_turnPath_left n i j hij hi b α h0 h1
  have hr := homotopic_cast_right (rotPath_trans_homotopic_turnPath_right n i j hij hi b α h0 h1') h
  have e : (turnPath n i hi α (halfTurnAngle b) h0 h1').cast rfl h =
      turnPath n i hi α (halfTurnAngle b) h0 h1 := by
    ext s
    rfl
  rw [e] at hr
  exact hl.trans hr.symm

end Braid
