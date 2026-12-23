/-
The signed number of crossings of an axis by any path in the punctured plane.
-/
import Canon.Lemmas.Analysis.AxisCrossings

/-!
# The signed number of crossings of an axis, for any path

Let `u ↦ (D u, L u)`, `a ≤ u ≤ b`, be a path in the plane which avoids the origin, with a continuous
polar angle `φ`.  The number of the levels `π / 2 + k π` below `φ a` minus the number of those below
`φ b` is the signed number of crossings of the second axis `D = 0` (`AxisCrossings.index`).  It is
defined also for paths which touch the axis or run along it.

## Main results

* `AxisCrossings.sum_sign_eq_index`: for simple crossings it is the sum of their signs.
* `AxisCrossings.index_rectangle`: the two ways round a rectangle have the same number.
* `AxisCrossings.index_eq_of_linear`: it does not change under a linear map which keeps the second
  axis and the orientation.
* `AxisCrossings.index_eq_of_mul_eq`: it depends on the path of lines only.
-/

open Set Filter Topology

open scoped Real

noncomputable section

namespace AxisCrossings

/-- `φ` is a continuous polar angle of the path `(D, L)` on `[a, b]`. -/
def IsAngle (D L φ : ℝ → ℝ) (a b : ℝ) : Prop :=
  ContinuousOn φ (Icc a b) ∧
    ∀ u ∈ Icc a b, ∃ r : ℝ, 0 < r ∧ D u = r * Real.cos (φ u) ∧ L u = r * Real.sin (φ u)

/-- The number of the level `π / 2 + k π` that is reached by the angle `φ`. -/
def level (φ : ℝ) : ℤ := ⌊φ / π - 1 / 2⌋

/-- Half a turn of the angle moves the level by one. -/
theorem level_add_int_mul_pi (φ : ℝ) (n : ℤ) : level (φ + n * π) = level φ + n := by
  have h : (φ + n * π) / π - 1 / 2 = φ / π - 1 / 2 + n := by
    field_simp
    ring
  rw [level, h, Int.floor_add_intCast, level]

/-- Two polar angles of the same path of lines differ by a constant multiple of `π`. -/
theorem IsAngle.exists_eq_add {D L D' L' φ φ' : ℝ → ℝ} {a b : ℝ} (h : IsAngle D L φ a b)
    (h' : IsAngle D' L' φ' a b) (hD : ∀ u ∈ Icc a b, D' u * L u = D u * L' u) :
    ∃ n : ℤ, ∀ u ∈ Icc a b, φ' u = φ u + n * π := by
  have key : ∀ u ∈ Icc a b, ∃ n : ℤ, (n : ℝ) = (φ' u - φ u) / π := fun u hu => by
    obtain ⟨r, hr, h1, h2⟩ := h.2 u hu
    obtain ⟨r', hr', h1', h2'⟩ := h'.2 u hu
    have hs : Real.sin (φ' u - φ u) = 0 := by
      have h3 := hD u hu
      rw [h1, h2, h1', h2'] at h3
      have h4 : r * r' * Real.sin (φ' u - φ u) = 0 := by
        rw [Real.sin_sub]
        linear_combination -h3
      exact (mul_eq_zero.1 h4).resolve_left (mul_pos hr hr').ne'
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hs
    exact ⟨n, by rw [← hn, mul_div_cancel_right₀ _ Real.pi_ne_zero]⟩
  rcases lt_or_ge b a with hab | hab
  · exact ⟨0, fun u hu => absurd (hu.1.trans hu.2) (not_le.2 hab)⟩
  choose! g hg using key
  have hc : ContinuousOn g (Icc a b) := by
    rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuousOn_iff]
    exact ((h'.1.sub h.1).div_const π).congr hg
  refine ⟨g a, fun u hu => ?_⟩
  rw [isPreconnected_Icc.constant hc (left_mem_Icc.2 hab) hu, hg u hu]
  field_simp
  ring

/-- The difference of levels of two polar angles of the same path of lines is the same. -/
theorem IsAngle.level_sub_eq {D L D' L' φ φ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : IsAngle D L φ a b) (h' : IsAngle D' L' φ' a b)
    (hD : ∀ u ∈ Icc a b, D' u * L u = D u * L' u) :
    level (φ' a) - level (φ' b) = level (φ a) - level (φ b) := by
  obtain ⟨n, hn⟩ := h.exists_eq_add h' hD
  rw [hn a (left_mem_Icc.2 hab), hn b (right_mem_Icc.2 hab), level_add_int_mul_pi,
    level_add_int_mul_pi]
  ring

open scoped Classical in
/-- The signed number of crossings of the axis `D = 0` by the path `(D, L)` from `a` to `b`, counted
negatively in the counterclockwise sense. -/
def index (D L : ℝ → ℝ) (a b : ℝ) : ℤ :=
  if h : ∃ φ, IsAngle D L φ a b then level (h.choose a) - level (h.choose b) else 0

/-- The signed number of crossings through a polar angle of any path with the same lines. -/
theorem index_eq {D L D' L' φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : IsAngle D L φ a b)
    (h' : ∃ φ', IsAngle D' L' φ' a b) (hD : ∀ u ∈ Icc a b, D' u * L u = D u * L' u) :
    index D' L' a b = level (φ a) - level (φ b) := by
  rw [index, dif_pos h']
  exact h.level_sub_eq hab h'.choose_spec hD

/-- The signed number of crossings depends on the path on the interval only. -/
theorem index_congr {D L D' L' : ℝ → ℝ} {a b : ℝ} (h : ∀ u ∈ Icc a b, D' u = D u ∧ L' u = L u) :
    index D' L' a b = index D L a b := by
  have h1 : (fun φ => IsAngle D' L' φ a b) = fun φ => IsAngle D L φ a b := funext fun φ =>
    propext (and_congr_right fun _ => forall₂_congr fun u hu => by rw [(h u hu).1, (h u hu).2])
  unfold index
  rw [h1]

/-- A continuous family of paths which avoid the origin has a continuous polar angle. -/
theorem exists_angle {D L : ℝ → ℝ → ℝ} {a b x y : ℝ} (hab : a ≤ b) (hxy : x ≤ y)
    (hD : ContinuousOn (fun q : ℝ × ℝ => D q.1 q.2) (Icc a b ×ˢ Icc x y))
    (hL : ContinuousOn (fun q : ℝ × ℝ => L q.1 q.2) (Icc a b ×ˢ Icc x y))
    (hne : ∀ u ∈ Icc a b, ∀ s ∈ Icc x y, D u s = 0 → L u s ≠ 0) :
    ∃ φ : ℝ → ℝ → ℝ, (∀ u ∈ Icc a b, IsAngle (D u) (L u) (φ u) x y) ∧
      ∀ s ∈ Icc x y, IsAngle (D · s) (L · s) (φ · s) a b := by
  -- the family on the whole plane, by clamping
  set cl : ℝ × ℝ → ℝ × ℝ := fun q => (max a (min b q.1), max x (min y q.2)) with hcl
  have hclc : Continuous cl :=
    (continuous_const.max (continuous_const.min continuous_fst)).prodMk
      (continuous_const.max (continuous_const.min continuous_snd))
  have hclmem : ∀ q, cl q ∈ Icc a b ×ˢ Icc x y := fun q =>
    ⟨⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩,
      ⟨le_max_left _ _, max_le hxy (min_le_left _ _)⟩⟩
  have hcleq : ∀ u ∈ Icc a b, ∀ s ∈ Icc x y, cl (u, s) = (u, s) := fun u hu s hs => by
    simp only [hcl, min_eq_right hu.2, max_eq_right hu.1, min_eq_right hs.2, max_eq_right hs.1]
  set w : ℝ × ℝ → ℂ := fun q =>
    (D (cl q).1 (cl q).2 : ℂ) + (L (cl q).1 (cl q).2 : ℂ) * Complex.I with hw
  have hwc : Continuous w :=
    (Complex.continuous_ofReal.comp (hD.comp_continuous hclc hclmem)).add
      ((Complex.continuous_ofReal.comp (hL.comp_continuous hclc hclmem)).mul continuous_const)
  have hwne : ∀ q, w q ≠ 0 := by
    intro q h0
    have hre : D (cl q).1 (cl q).2 = 0 := by simpa [hw] using congrArg Complex.re h0
    have him : L (cl q).1 (cl q).2 = 0 := by simpa [hw] using congrArg Complex.im h0
    exact hne _ (hclmem q).1 _ (hclmem q).2 hre him
  obtain ⟨F, hFc, hF⟩ := Complex.exists_continuous_log_of_simplyConnected hwc hwne
  have key : ∀ u ∈ Icc a b, ∀ s ∈ Icc x y, ∃ r : ℝ, 0 < r ∧
      D u s = r * Real.cos (F (u, s)).im ∧ L u s = r * Real.sin (F (u, s)).im := fun u hu s hs => by
    have h0 := hF (u, s)
    simp only [hw, hcleq u hu s hs] at h0
    have h1 := congrArg Complex.re h0
    have h2 := congrArg Complex.im h0
    rw [Complex.exp_re] at h1
    rw [Complex.exp_im] at h2
    exact ⟨_, Real.exp_pos (F (u, s)).re, by simpa using h1.symm, by simpa using h2.symm⟩
  exact ⟨fun u s => (F (u, s)).im, fun u hu => ⟨(Complex.continuous_im.comp
      (hFc.comp (continuous_const.prodMk continuous_id))).continuousOn, fun s hs => key u hu s hs⟩,
    fun s hs => ⟨(Complex.continuous_im.comp
      (hFc.comp (continuous_id.prodMk continuous_const))).continuousOn, fun u hu => key u hu s hs⟩⟩

/-- A path which avoids the origin has a continuous polar angle. -/
theorem exists_isAngle {D L : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hD : ContinuousOn D (Icc a b))
    (hL : ContinuousOn L (Icc a b)) (hne : ∀ u ∈ Icc a b, D u = 0 → L u ≠ 0) :
    ∃ φ, IsAngle D L φ a b := by
  obtain ⟨φ, h, -⟩ := exists_angle (D := fun _ => D) (L := fun _ => L) (le_refl (0 : ℝ)) hab
    (hD.comp continuousOn_snd fun q hq => hq.2) (hL.comp continuousOn_snd fun q hq => hq.2)
    fun _ _ => hne
  exact ⟨_, h 0 (left_mem_Icc.2 le_rfl)⟩

/-- **The two ways round a rectangle** have the same signed number of crossings. -/
theorem index_rectangle {D L : ℝ → ℝ → ℝ} {a b x y : ℝ} (hab : a ≤ b) (hxy : x ≤ y)
    (hD : ContinuousOn (fun q : ℝ × ℝ => D q.1 q.2) (Icc a b ×ˢ Icc x y))
    (hL : ContinuousOn (fun q : ℝ × ℝ => L q.1 q.2) (Icc a b ×ˢ Icc x y))
    (hne : ∀ u ∈ Icc a b, ∀ s ∈ Icc x y, D u s = 0 → L u s ≠ 0) :
    index (D a) (L a) x y + index (D · y) (L · y) a b =
      index (D · x) (L · x) a b + index (D b) (L b) x y := by
  obtain ⟨φ, h1, h2⟩ := exists_angle hab hxy hD hL hne
  have ha := h1 a (left_mem_Icc.2 hab)
  have hb := h1 b (right_mem_Icc.2 hab)
  have hx := h2 x (left_mem_Icc.2 hxy)
  have hy := h2 y (right_mem_Icc.2 hxy)
  rw [index_eq hxy ha ⟨_, ha⟩ fun _ _ => rfl, index_eq hxy hb ⟨_, hb⟩ fun _ _ => rfl,
    index_eq hab hx ⟨_, hx⟩ fun _ _ => rfl, index_eq hab hy ⟨_, hy⟩ fun _ _ => rfl]
  ring

/-- A path which does not meet the axis has no crossings. -/
theorem index_eq_zero {D L : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hD : ContinuousOn D (Icc a b))
    (hL : ContinuousOn L (Icc a b)) (hne : ∀ u ∈ Icc a b, D u ≠ 0) : index D L a b = 0 := by
  obtain ⟨φ, h⟩ := exists_isAngle hab hD hL fun u hu h => absurd h (hne u hu)
  choose! r hr h1 h2 using h.2
  rw [index_eq hab h ⟨_, h⟩ fun _ _ => rfl, level, level,
    floor_eq_of_forall_ne_zero hab h.1 h1 hne, sub_self]

/-- The signed number of crossings depends on the path of lines only. -/
theorem index_eq_of_mul_eq {D L D' L' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hD : ContinuousOn D (Icc a b)) (hL : ContinuousOn L (Icc a b))
    (hne : ∀ u ∈ Icc a b, D u = 0 → L u ≠ 0) (hD' : ContinuousOn D' (Icc a b))
    (hL' : ContinuousOn L' (Icc a b)) (hne' : ∀ u ∈ Icc a b, D' u = 0 → L' u ≠ 0)
    (h : ∀ u ∈ Icc a b, D' u * L u = D u * L' u) : index D' L' a b = index D L a b := by
  obtain ⟨φ, hφ⟩ := exists_isAngle hab hD hL hne
  rw [index_eq hab hφ (exists_isAngle hab hD' hL' hne') h, index_eq hab hφ ⟨_, hφ⟩ fun _ _ => rfl]

/-- For simple crossings in the interior the signed number is the sum of the signs. -/
theorem sum_sign_eq_index {D L : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y) (hD : ContinuousOn D (Icc x y))
    (hL : ContinuousOn L (Icc x y)) (hne : ∀ s ∈ Icc x y, D s = 0 → L s ≠ 0)
    (hsimple : ∀ s ∈ Icc x y, D s = 0 → deriv D s ≠ 0) (hx : D x ≠ 0) (hy : D y ≠ 0)
    {Z : Finset ℝ} (hZ : ∀ s, s ∈ Z ↔ s ∈ Icc x y ∧ D s = 0) :
    ∑ s ∈ Z, (SignType.sign (L s) : ℤ) * (SignType.sign (deriv D s) : ℤ) = index D L x y := by
  obtain ⟨φ, h⟩ := exists_isAngle hxy hD hL hne
  choose! r hr h1 h2 using h.2
  rw [index_eq hxy h ⟨_, h⟩ fun _ _ => rfl]
  exact sum_sign_eq_floor_sub hxy h.1 hr h1 h2 hsimple hx hy hZ

/-- A path along the axis has no crossings. -/
theorem index_eq_zero_of_forall_eq_zero {D L : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hL : ContinuousOn L (Icc a b)) (hD : ∀ u ∈ Icc a b, D u = 0) (hne : ∀ u ∈ Icc a b, L u ≠ 0) :
    index D L a b = 0 := by
  have h : IsAngle (fun _ => 0) (fun _ => 1) (fun _ => π / 2) a b :=
    ⟨continuousOn_const, fun _ _ => ⟨1, one_pos, by simp, by simp⟩⟩
  rw [index_eq hab h (exists_isAngle hab (continuousOn_const.congr hD) hL fun u hu _ => hne u hu)
    fun u hu => by rw [hD u hu]; ring, sub_self]

/-- **The signed number of crossings in other coordinates**: it does not change under a linear map
which keeps the axis and the orientation.  Nothing is asked of the second coordinate away from the
axis except continuity. -/
theorem index_eq_of_linear {D L D' L' : ℝ → ℝ} {a b c l : ℝ} (hab : a ≤ b)
    (hD : ContinuousOn D (Icc a b)) (hL : ContinuousOn L (Icc a b))
    (hne : ∀ u ∈ Icc a b, D u = 0 → L u ≠ 0) (hL' : ContinuousOn L' (Icc a b)) (hcl : 0 < c * l)
    (h : ∀ u ∈ Icc a b, D' u = c * D u) (h0 : ∀ u ∈ Icc a b, D u = 0 → L' u = l * L u) :
    index D' L' a b = index D L a b := by
  obtain ⟨ε, hε, hc, hl⟩ : ∃ ε : ℝ, ε * ε = 1 ∧ 0 < ε * c ∧ 0 < ε * l := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hcl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨1, by norm_num, by linarith, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith, by linarith⟩
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, 0 < ε * r → (1 - t) * ε + t * r ≠ 0 := by
    intro t ht r hr h1
    have h2 : (1 - t) + t * (ε * r) = 0 := by linear_combination ε * h1 - (1 - t) * hε
    rcases eq_or_lt_of_le ht.1 with h3 | h3
    · rw [← h3] at h2
      norm_num at h2
    · nlinarith [mul_pos h3 hr, ht.2]
  set 𝒟 : ℝ → ℝ → ℝ := fun t u => ((1 - t) * ε + t * c) * D u
  set ℒ : ℝ → ℝ → ℝ := fun t u => (1 - t) * ε * L u + t * L' u
  have hne' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc a b, 𝒟 t u = 0 → ℒ t u ≠ 0 := fun t ht u hu h1 => by
    have h2 := (mul_eq_zero.1 h1).resolve_left (hpos t ht c hc)
    have h3 : ℒ t u = ((1 - t) * ε + t * l) * L u := by
      simp only [ℒ, h0 u hu h2]
      ring
    rw [h3]
    exact mul_ne_zero (hpos t ht l hl) (hne u hu h2)
  have hside : ∀ u ∈ Icc a b, index (𝒟 · u) (ℒ · u) 0 1 = 0 := fun u hu => by
    by_cases h1 : D u = 0
    · have h2 : ∀ t ∈ Icc (0 : ℝ) 1, 𝒟 t u = 0 := fun t _ => by simp only [𝒟, h1, mul_zero]
      exact index_eq_zero_of_forall_eq_zero zero_le_one (by fun_prop) h2
        fun t ht => hne' t ht u hu (h2 t ht)
    · exact index_eq_zero zero_le_one (by fun_prop) (by fun_prop)
        fun t ht => mul_ne_zero (hpos t ht c hc) h1
  have hr := index_rectangle (D := 𝒟) (L := ℒ) zero_le_one hab
    (ContinuousOn.mul (by fun_prop) (hD.comp continuousOn_snd fun q hq => hq.2))
    (ContinuousOn.add (ContinuousOn.mul (by fun_prop) (hL.comp continuousOn_snd fun q hq => hq.2))
      (ContinuousOn.mul (by fun_prop) (hL'.comp continuousOn_snd fun q hq => hq.2))) hne'
  rw [hside a (left_mem_Icc.2 hab), hside b (right_mem_Icc.2 hab), add_zero, zero_add] at hr
  have hcont : ∀ t, ContinuousOn (𝒟 t) (Icc a b) ∧ ContinuousOn (ℒ t) (Icc a b) := fun t =>
    ⟨continuousOn_const.mul hD, (continuousOn_const.mul hL).add (continuousOn_const.mul hL')⟩
  have h1 : ∀ u ∈ Icc a b, D' u = 𝒟 1 u ∧ L' u = ℒ 1 u := fun u hu => by simp [𝒟, ℒ, h u hu]
  have h2 := index_eq_of_mul_eq hab (hcont 1).1 (hcont 1).2 (hne' 1 (right_mem_Icc.2 zero_le_one))
    ((hcont 1).1.congr fun u hu => (h1 u hu).1) hL'
    (fun u hu => by rw [(h1 u hu).1, (h1 u hu).2]; exact hne' 1 (right_mem_Icc.2 zero_le_one) u hu)
    fun u hu => by rw [(h1 u hu).1, (h1 u hu).2]
  rw [h2, ← hr]
  exact index_eq_of_mul_eq hab hD hL hne (hcont 0).1 (hcont 0).2
    (hne' 0 (left_mem_Icc.2 zero_le_one)) fun u _ => by
      simp only [𝒟, ℒ]
      ring

/-- The signed number of crossings of a path run through in two parts. -/
theorem index_add {D L : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hD : ContinuousOn D (Icc a c)) (hL : ContinuousOn L (Icc a c))
    (hne : ∀ u ∈ Icc a c, D u = 0 → L u ≠ 0) :
    index D L a b + index D L b c = index D L a c := by
  obtain ⟨φ, h⟩ := exists_isAngle (hab.trans hbc) hD hL hne
  have h1 : IsAngle D L φ a b :=
    ⟨h.1.mono (Icc_subset_Icc_right hbc), fun u hu => h.2 u (Icc_subset_Icc_right hbc hu)⟩
  have h2 : IsAngle D L φ b c :=
    ⟨h.1.mono (Icc_subset_Icc_left hab), fun u hu => h.2 u (Icc_subset_Icc_left hab hu)⟩
  rw [index_eq hab h1 ⟨_, h1⟩ fun _ _ => rfl, index_eq hbc h2 ⟨_, h2⟩ fun _ _ => rfl,
    index_eq (hab.trans hbc) h ⟨_, h⟩ fun _ _ => rfl]
  ring

/-- The signed number of crossings of a vector turning in a positively oriented basis
`(D₁, L₁), (D₂, L₂)` of the plane. -/
theorem exists_index_turning {D₁ L₁ D₂ L₂ : ℝ} (h : 0 < D₁ * L₂ - D₂ * L₁) :
    ∃ β : ℝ, ∀ (f : ℝ → ℝ) (a b : ℝ), a ≤ b → ContinuousOn f (Icc a b) →
      index (fun u => Real.cos (f u) * D₁ + Real.sin (f u) * D₂)
        (fun u => Real.cos (f u) * L₁ + Real.sin (f u) * L₂) a b =
      level (f a - β) - level (f b - β) := by
  set z : ℂ := D₁ + D₂ * Complex.I with hz
  have hz0 : z ≠ 0 := fun h0 => by
    have h1 : D₁ = 0 := by simpa [hz] using congrArg Complex.re h0
    have h2 : D₂ = 0 := by simpa [hz] using congrArg Complex.im h0
    simp [h1, h2] at h
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have h1 : D₁ = ‖z‖ * Real.cos z.arg := by rw [Complex.norm_mul_cos_arg]; simp [hz]
  have h2 : D₂ = ‖z‖ * Real.sin z.arg := by rw [Complex.norm_mul_sin_arg]; simp [hz]
  refine ⟨z.arg, fun f a b hab hf => ?_⟩
  have hφ : IsAngle (fun u => Real.cos (f u - z.arg)) (fun u => Real.sin (f u - z.arg))
      (fun u => f u - z.arg) a b :=
    ⟨hf.sub continuousOn_const, fun u _ => ⟨1, one_pos, (one_mul _).symm, (one_mul _).symm⟩⟩
  have hcos := Real.continuous_cos.comp_continuousOn hf
  have hsin := Real.continuous_sin.comp_continuousOn hf
  rw [← index_eq hab hφ ⟨_, hφ⟩ fun _ _ => rfl]
  refine index_eq_of_linear (c := ‖z‖) (l := (D₁ * L₂ - D₂ * L₁) / ‖z‖) hab
    (Real.continuous_cos.comp_continuousOn hφ.1) (Real.continuous_sin.comp_continuousOn hφ.1)
    (fun u _ hc hs => ?_) ((hcos.mul continuousOn_const).add (hsin.mul continuousOn_const))
    (mul_pos hr (div_pos h hr)) (fun u _ => ?_) fun u _ hc => ?_
  · simpa [hc, hs] using Real.sin_sq_add_cos_sq (f u - z.arg)
  · rw [Real.cos_sub]
    linear_combination Real.cos (f u) * h1 + Real.sin (f u) * h2
  · rw [Real.cos_sub] at hc
    have h3 : Real.cos (f u) * D₁ + Real.sin (f u) * D₂ = 0 := by
      linear_combination ‖z‖ * hc + Real.cos (f u) * h1 + Real.sin (f u) * h2
    have h4 : ‖z‖ * Real.sin (f u - z.arg) = Real.sin (f u) * D₁ - Real.cos (f u) * D₂ := by
      rw [Real.sin_sub]
      linear_combination -Real.sin (f u) * h1 + Real.cos (f u) * h2
    have h5 : ‖z‖ * ‖z‖ = D₁ * D₁ + D₂ * D₂ := by
      linear_combination -(D₁ + ‖z‖ * Real.cos z.arg) * h1 - (D₂ + ‖z‖ * Real.sin z.arg) * h2 -
        ‖z‖ ^ 2 * Real.sin_sq_add_cos_sq z.arg
    rw [div_mul_eq_mul_div, eq_div_iff hr.ne']
    refine mul_left_cancel₀ hr.ne' ?_
    linear_combination (Real.cos (f u) * L₁ + Real.sin (f u) * L₂) * h5 -
      (D₁ * L₂ - D₂ * L₁) * h4 + (D₁ * L₁ + D₂ * L₂) * h3

end AxisCrossings
