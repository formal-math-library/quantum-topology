/-
The turn of space about the ribbon of the closing through a hole.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.Closing.Cofilling
import Canon.DefectTQFT.Proofs.RT.Handlebody.GapSlices
import Canon.DefectTQFT.Proofs.RT.Handlebody.Rim.DiscTurn
import Canon.DefectTQFT.Proofs.RT.Handlebody.SpaceMaps
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.RibbonGraph.MovingPoints

/-!
# The turn in a hole

Near a hole the handlebody is what lies outside discs about the axis of the hole, one at each
height.  The ribbon of the closing that steps back into the hole crosses these discs, in a window
of heights, once each.  Turning each disc about that point by an angle that depends on the height
is a map of the outside of the handlebody onto itself.

## Main definitions

* `DefectTQFT.HandlebodyModel.holeProfile`, `levelSq`: the profile near a hole and its inverse.
* `DefectTQFT.HandlebodyModel.rimHeight`, `rimPoint`: the place of the ribbon in the hole.
* `DefectTQFT.HandlebodyModel.rimTurn`: the turn.

## Main results

* `DefectTQFT.HandlebodyModel.rimTurn_mem_solid_iff`: it keeps the outside.
* `DefectTQFT.HandlebodyModel.contDiffWithinAt_rimTurn`: it is smooth there.
-/

open scoped ContDiff Topology
open Set Function Filter RibbonGraphB
open Canon.HandlebodyProfile (factor bump edge profile rounded)
open DGGPR.StateSpace.Handlebody (solid openSolid)

noncomputable section

namespace DefectTQFT.HandlebodyModel

/-- The profile at a squared distance from the axis of a hole. -/
def holeProfile (s : ℝ) : ℝ :=
  edge - bump (3 - 2 * s)

theorem contDiff_holeProfile : ContDiff ℝ ∞ holeProfile :=
  contDiff_const.sub (Canon.HandlebodyProfile.contDiff_bump.comp (by fun_prop))

theorem holeProfile_one : holeProfile 1 = 0 := by
  norm_num [holeProfile, edge]

theorem holeProfile_of_ge {s : ℝ} (h : 3 / 2 ≤ s) : holeProfile s = edge := by
  rw [holeProfile, Canon.HandlebodyProfile.bump_of_nonpos (by linarith), sub_zero]

theorem hasDerivAt_holeProfile (s : ℝ) :
    HasDerivAt holeProfile (2 * deriv bump (3 - 2 * s)) s := by
  have h : HasDerivAt (fun x : ℝ => 3 - 2 * x) (-2) s := by
    simpa using ((hasDerivAt_id s).const_mul 2).const_sub 3
  refine (((Canon.HandlebodyProfile.contDiff_bump.differentiable (by simp)) _).hasDerivAt.comp s
    h |>.const_sub edge).congr_deriv ?_
  ring

theorem deriv_holeProfile_pos {s : ℝ} (h : s < 3 / 2) : 0 < deriv holeProfile s := by
  rw [(hasDerivAt_holeProfile s).deriv]
  exact mul_pos two_pos (Canon.HandlebodyProfile.deriv_bump_pos (by linarith))

theorem strictMonoOn_holeProfile : StrictMonoOn holeProfile (Iic (3 / 2)) :=
  strictMonoOn_of_deriv_pos (convex_Iic _) contDiff_holeProfile.continuous.continuousOn
    fun s hs => deriv_holeProfile_pos (by simpa using hs)

/-- **Near a hole the profile depends on the distance from its axis.** -/
theorem profile_near_hole {n : ℕ} (j : Fin n) {q : EuclideanSpace ℝ (Fin 3)}
    (h : (q 0 - holeMiddle j) ^ 2 + q 1 ^ 2 < 14 / 5) :
    profile n q = holeProfile ((q 0 - holeMiddle j) ^ 2 + q 1 ^ 2) := by
  unfold holeMiddle at h ⊢
  by_cases hs : factor n (some j) q < 1 / 2
  · rw [Canon.HandlebodyProfile.profile_eq_of_factor_lt hs, holeProfile]
    simp only [factor]
    ring_nf
  rw [not_lt] at hs
  have hx : |q 0 - 3 * ((j : ℕ) + 1)| ≤ 17 / 10 :=
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (q 1)]) (by norm_num)
  obtain ⟨hx0, hx1⟩ := abs_le.1 hx
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.2
  have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  rw [Canon.HandlebodyProfile.profile_eq_edge, holeProfile_of_ge]
  · simp only [factor] at hs
    linarith
  intro k
  cases k with
  | none =>
    simp only [factor]
    nlinarith [sq_nonneg (q 1), sq_nonneg (q 0 - 3 * ((j : ℕ) + 1) - 17 / 10)]
  | some i =>
    simp only [factor]
    rcases lt_trichotomy (i : ℕ) j with hi | hi | hi
    · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hi
      nlinarith [sq_nonneg (q 1)]
    · simpa [factor, Fin.ext hi] using hs
    · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hi
      nlinarith [sq_nonneg (q 1)]

/-- The squared distance from the axis of a hole at which the profile has a value. -/
def levelSq (ℓ : ℝ) : ℝ :=
  invFunOn holeProfile (Ioo (3 / 4) (3 / 2)) ℓ

variable {ℓ : ℝ}

theorem mem_image_holeProfile (h0 : 0 ≤ ℓ) (h1 : ℓ < edge) :
    ℓ ∈ holeProfile '' Ioo (3 / 4) (3 / 2) := by
  refine intermediate_value_Ioo (by norm_num) contDiff_holeProfile.continuous.continuousOn ⟨?_, ?_⟩
  · exact lt_of_lt_of_le (strictMonoOn_holeProfile (mem_Iic.2 (by norm_num))
      (mem_Iic.2 (by norm_num)) (by norm_num : (3 / 4 : ℝ) < 1)) (holeProfile_one.le.trans h0)
  · rwa [holeProfile_of_ge le_rfl]

theorem levelSq_mem (h0 : 0 ≤ ℓ) (h1 : ℓ < edge) : levelSq ℓ ∈ Ioo (3 / 4 : ℝ) (3 / 2) :=
  invFunOn_mem (mem_image_holeProfile h0 h1)

theorem holeProfile_levelSq (h0 : 0 ≤ ℓ) (h1 : ℓ < edge) : holeProfile (levelSq ℓ) = ℓ :=
  invFunOn_eq (mem_image_holeProfile h0 h1)

theorem contDiffAt_levelSq (h0 : 0 ≤ ℓ) (h1 : ℓ < edge) : ContDiffAt ℝ ∞ levelSq ℓ := by
  obtain ⟨ho, hc⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv (f := holeProfile) isOpen_Ioo
    contDiff_holeProfile.contDiffOn
    (strictMonoOn_holeProfile.injOn.mono fun x hx => mem_Iic.2 hx.2.le) fun s hs => by
      refine ⟨fun a b hab => ?_, fun b => ⟨b / deriv holeProfile s, ?_⟩⟩
      · have e : ∀ a : ℝ, fderiv ℝ holeProfile s a = a * deriv holeProfile s := fun a => by
          rw [← fderiv_apply_one_eq_deriv, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
        rw [e, e] at hab
        exact mul_right_cancel₀ (deriv_holeProfile_pos hs.2).ne' hab
      · rw [← mul_one (b / _), ← smul_eq_mul, map_smul, fderiv_apply_one_eq_deriv, smul_eq_mul,
          div_mul_cancel₀ _ (deriv_holeProfile_pos hs.2).ne']
  exact hc.contDiffAt (ho.mem_nhds (mem_image_holeProfile h0 h1))

/-- Below a level are the points nearer to the axis. -/
theorem holeProfile_le_iff (h0 : 0 ≤ ℓ) (h1 : ℓ < edge) (s : ℝ) :
    (holeProfile s ≤ ℓ ↔ s ≤ levelSq ℓ) ∧ (holeProfile s = ℓ ↔ s = levelSq ℓ) := by
  have hm := levelSq_mem h0 h1
  have he := holeProfile_levelSq h0 h1
  rcases le_or_gt s (3 / 2) with hs | hs
  · conv in (holeProfile s ≤ ℓ) => rw [← he]
    conv in (holeProfile s = ℓ) => rw [← he]
    exact ⟨strictMonoOn_holeProfile.le_iff_le hs hm.2.le,
      strictMonoOn_holeProfile.injOn.eq_iff hs hm.2.le⟩
  · rw [holeProfile_of_ge hs.le]
    exact ⟨iff_of_false (not_le.2 h1) (by linarith [hm.2]),
      iff_of_false h1.ne' (by linarith [hm.2])⟩

theorem one_le_levelSq (h0 : 0 ≤ ℓ) (h1 : ℓ < edge) : 1 ≤ levelSq ℓ :=
  ((holeProfile_le_iff h0 h1 1).1).1 (holeProfile_one.le.trans h0)

theorem levelSq_lt_levelSq {m : ℝ} (h0 : 0 ≤ ℓ) (h1 : ℓ < m) (h2 : m < edge) :
    levelSq ℓ < levelSq m := by
  refine lt_of_not_ge fun h => h1.not_ge ?_
  have := ((holeProfile_le_iff h0 (h1.trans h2) (levelSq m)).1).2 h
  rwa [holeProfile_levelSq (h0.trans h1.le) h2] at this

/-- Late in the last step the ribbon is low. -/
theorem exists_rimStart (j : ℕ) :
    ∃ t ∈ Ico (23 / 25 : ℝ) (49 / 50), (((j : ℝ) + 3 / 2) * stepOut t) ^ 2 < edge / 4 := by
  have hc : Continuous fun t : ℝ => (((j : ℝ) + 3 / 2) * stepOut t) ^ 2 := by
    have h1 := contDiff_smoothStep (1 / 20) (3 / 10)
    have h2 := contDiff_smoothStep (23 / 25) (49 / 50)
    exact (continuous_const.mul (h1.continuous.mul (continuous_const.sub h2.continuous))).pow 2
  have h0 : (((j : ℝ) + 3 / 2) * stepOut (49 / 50)) ^ 2 < edge / 4 := by
    rw [stepOut, smoothStep_of_ge (b := 49 / 50) (by norm_num) le_rfl]
    simpa using Canon.HandlebodyProfile.edge_pos
  obtain ⟨t, ht, ht'⟩ := (((hc.continuousAt.eventually
    (eventually_lt_nhds h0)).filter_mono nhdsWithin_le_nhds).and
      (Ico_mem_nhdsLT (by norm_num : (23 / 25 : ℝ) < 49 / 50))).exists
  exact ⟨t, ht', ht⟩

/-- A time from which on the ribbon is low. -/
def rimStart (j : ℕ) : ℝ :=
  Classical.choose (exists_rimStart j)

/-- The times of the turn. -/
def rimTime (j : ℕ) (h : ℝ) : ℝ :=
  rimStart j + (49 / 50 - rimStart j) * (h + 2) / 5

/-- The height of the ribbon at a time of the turn. -/
def rimHeight (j : ℕ) (h : ℝ) : ℝ :=
  ((j : ℝ) + 3 / 2) * stepOut (rimTime j h)

/-- The window of heights of the turn. -/
def rimWindow (j : ℕ) : Set ℝ :=
  rimHeight j '' Ioo (-2) 3

/-- The time of the turn at a height. -/
def rimParam (j : ℕ) : ℝ → ℝ :=
  invFunOn (rimHeight j) (Ioo (-2) 3)

/-- The point of the ribbon in the hole at a height, from the axis. -/
def rimPoint (j : ℕ) (z : ℝ) : ℂ :=
  ⟨3 / 10, -(6 / 5) + 3 / 8 * rimTime j (rimParam j z)⟩

/-- The squared radius of the disc at a height. -/
def rimRadiusSq (g : ℕ) (z : ℝ) : ℝ :=
  levelSq (Canon.StandardCollar.level (g + 1) / 2 + z ^ 2)

/-- The horizontal place of a point of space from the axis of a hole. -/
def rimReading (j : ℕ) (q : ℝ × ℝ × ℝ) : ℂ :=
  ⟨q.1 - holeMiddle j, q.2.1⟩

/-- The point of space at a place from the axis of a hole and a height. -/
def rimPlace (j : ℕ) (v : ℂ) (z : ℝ) : ℝ × ℝ × ℝ :=
  (holeMiddle j + v.re, v.im, z)

open Classical in
/-- The turn in the hole. -/
def rimTurn (g j : ℕ) (A : ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if q.2.2 ∈ rimWindow j ∧ Complex.normSq (rimReading j q) ≤ rimRadiusSq g q.2.2 then
    rimPlace j (discTurn (rimRadiusSq g q.2.2) (rimPoint j q.2.2) (A (rimParam j q.2.2))
      (rimReading j q)) q.2.2
  else q

variable {g j : ℕ}

theorem rimTime_mem {h : ℝ} (hh : h ∈ Ioo (-2 : ℝ) 3) :
    rimTime j h ∈ Ioo (23 / 25 : ℝ) (49 / 50) := by
  obtain ⟨⟨h1, h2⟩, -⟩ := Classical.choose_spec (exists_rimStart j)
  change 23 / 25 ≤ rimStart j at h1
  change rimStart j < 49 / 50 at h2
  unfold rimTime
  constructor <;> nlinarith [hh.1, hh.2]

theorem rimHeight_eq {h : ℝ} (hh : h ∈ Ioo (-2 : ℝ) 3) :
    rimHeight j h = ((j : ℝ) + 3 / 2) * (1 - smoothStep (23 / 25) (49 / 50) (rimTime j h)) := by
  rw [rimHeight, stepOut, smoothStep_of_ge (b := 3 / 10) (by norm_num)
    (by linarith [(rimTime_mem (j := j) hh).1]), one_mul]

theorem contDiff_rimHeight : ContDiff ℝ ∞ (rimHeight j) := by
  have h1 := contDiff_smoothStep (1 / 20) (3 / 10)
  have h2 := contDiff_smoothStep (23 / 25) (49 / 50)
  unfold rimHeight stepOut rimTime
  fun_prop

theorem deriv_rimHeight_neg {h : ℝ} (hh : h ∈ Ioo (-2 : ℝ) 3) : deriv (rimHeight j) h < 0 := by
  obtain ⟨-, h2⟩ := (Classical.choose_spec (exists_rimStart j)).1
  change rimStart j < 49 / 50 at h2
  have hs := (((contDiff_smoothStep (23 / 25) (49 / 50)).differentiable (by simp))
    (rimTime j h)).hasDerivAt
  have ht : HasDerivAt (rimTime j) ((49 / 50 - rimStart j) / 5) h :=
    (((((hasDerivAt_id h).add_const 2).const_mul (49 / 50 - rimStart j)).div_const 5).const_add
      (rimStart j)).congr_deriv (by ring)
  have hev : rimHeight j =ᶠ[𝓝 h]
      fun x => ((j : ℝ) + 3 / 2) * (1 - smoothStep (23 / 25) (49 / 50) (rimTime j x)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hh] with x hx
    exact rimHeight_eq hx
  rw [(((hs.comp h ht).const_sub 1).const_mul ((j : ℝ) + 3 / 2)).congr_of_eventuallyEq hev
    |>.deriv]
  refine mul_neg_of_pos_of_neg (by positivity) (neg_neg_of_pos (mul_pos ?_ (by linarith)))
  exact deriv_smoothStep_pos (by norm_num) (rimTime_mem hh)

theorem strictAntiOn_rimHeight : StrictAntiOn (rimHeight j) (Ioo (-2) 3) :=
  strictAntiOn_of_deriv_neg (convex_Ioo _ _) contDiff_rimHeight.continuous.continuousOn
    fun _ hx => deriv_rimHeight_neg (interior_subset hx)

theorem isOpen_rimWindow_and_contDiffOn :
    IsOpen (rimWindow j) ∧ ContDiffOn ℝ ∞ (rimParam j) (rimWindow j) :=
  Manifold.contDiffOn_invFunOn_of_bijective_fderiv isOpen_Ioo contDiff_rimHeight.contDiffOn
    strictAntiOn_rimHeight.injOn fun x hx => by
      have e : ∀ a : ℝ, fderiv ℝ (rimHeight j) x a = a * deriv (rimHeight j) x := fun a => by
        rw [← fderiv_apply_one_eq_deriv, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
      exact ⟨fun a b hab => by
          rw [e, e] at hab; exact mul_right_cancel₀ (deriv_rimHeight_neg hx).ne hab,
        fun b => ⟨b / deriv (rimHeight j) x, by
          rw [e, div_mul_cancel₀ _ (deriv_rimHeight_neg hx).ne]⟩⟩

theorem rimParam_spec {z : ℝ} (hz : z ∈ rimWindow j) :
    rimParam j z ∈ Ioo (-2 : ℝ) 3 ∧ rimHeight j (rimParam j z) = z :=
  ⟨invFunOn_mem hz, invFunOn_eq hz⟩

theorem rimParam_rimHeight {h : ℝ} (hh : h ∈ Ioo (-2 : ℝ) 3) :
    rimParam j (rimHeight j h) = h :=
  strictAntiOn_rimHeight.injOn.leftInvOn_invFunOn hh

theorem rimWindow_bounds {z : ℝ} (hz : z ∈ rimWindow j) : 0 < z ∧ z ^ 2 < edge / 4 := by
  obtain ⟨h, hh, rfl⟩ := hz
  obtain ⟨⟨h1, h2⟩, h3⟩ := Classical.choose_spec (exists_rimStart j)
  change 23 / 25 ≤ rimStart j at h1
  change rimStart j < 49 / 50 at h2
  change (((j : ℝ) + 3 / 2) * stepOut (rimStart j)) ^ 2 < edge / 4 at h3
  have ht := rimTime_mem (j := j) hh
  have hd : 0 < (j : ℝ) + 3 / 2 := by positivity
  have hlt : smoothStep (23 / 25) (49 / 50) (rimTime j h) < 1 := by
    have hm : StrictMonoOn (smoothStep (23 / 25) (49 / 50)) (Icc (23 / 25) (49 / 50)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) (contDiff_smoothStep _ _).continuous.continuousOn
        fun x hx => deriv_smoothStep_pos (by norm_num) (by simpa using hx)
    exact lt_of_lt_of_eq (hm (Ioo_subset_Icc_self ht) (right_mem_Icc.2 (by norm_num)) ht.2)
      (smoothStep_of_ge (by norm_num) le_rfl)
  have hpos : 0 < rimHeight j h := by
    rw [rimHeight_eq hh]
    exact mul_pos hd (by linarith)
  refine ⟨hpos, lt_of_le_of_lt (pow_le_pow_left₀ hpos.le ?_ 2) h3⟩
  rw [rimHeight_eq hh, stepOut, smoothStep_of_ge (b := 3 / 10) (by norm_num) (by linarith), one_mul]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left (monotone_smoothStep (by norm_num) ?_) 1) hd.le
  unfold rimTime
  nlinarith [hh.1]

theorem rimLevel_mem {z : ℝ} (hz : z ^ 2 < edge / 4) :
    0 ≤ Canon.StandardCollar.level (g + 1) / 2 + z ^ 2 ∧
      Canon.StandardCollar.level (g + 1) / 2 + z ^ 2 < edge := by
  have := (Canon.StandardCollar.level_spec (g + 1)).1
  constructor <;> nlinarith [middle_le_half_edge g, Canon.HandlebodyProfile.edge_pos, sq_nonneg z]

theorem rimRadiusSq_mem {z : ℝ} (hz : z ^ 2 < edge / 4) :
    1 ≤ rimRadiusSq g z ∧ rimRadiusSq g z < 3 / 2 :=
  ⟨one_le_levelSq (rimLevel_mem hz).1 (rimLevel_mem hz).2,
    (levelSq_mem (rimLevel_mem hz).1 (rimLevel_mem hz).2).2⟩

theorem normSq_rimPoint_lt {z : ℝ} (hz : z ∈ rimWindow j) :
    Complex.normSq (rimPoint j z) < rimRadiusSq g z := by
  obtain ⟨h1, h2⟩ := rimTime_mem (j := j) (rimParam_spec hz).1
  refine lt_of_lt_of_le ?_ (rimRadiusSq_mem (rimWindow_bounds hz).2).1
  simp only [rimPoint, Complex.normSq_mk]
  nlinarith

theorem rimReading_rimPlace (v : ℂ) (z : ℝ) : rimReading j (rimPlace j v z) = v := by
  simp [rimReading, rimPlace]

theorem rimPlace_rimReading (q : ℝ × ℝ × ℝ) : rimPlace j (rimReading j q) q.2.2 = q := by
  simp [rimReading, rimPlace]

/-- Near a hole the rounded profile is that of the distance from its axis. -/
theorem rounded_near_hole (j : Fin (g + 1)) {q : ℝ × ℝ × ℝ}
    (h : Complex.normSq (rimReading j q) < 14 / 5) :
    rounded (g + 1) (Skein.ofCoords3 q) =
      holeProfile (Complex.normSq (rimReading j q)) - q.2.2 ^ 2 := by
  have e : Complex.normSq (rimReading j q) =
      ((Skein.ofCoords3 q) 0 - holeMiddle j) ^ 2 + (Skein.ofCoords3 q) 1 ^ 2 := by
    simp [rimReading, Complex.normSq_mk, Skein.ofCoords3_apply, sq]
  rw [e] at h ⊢
  rw [rounded, profile_near_hole j h]
  simp [Skein.ofCoords3_apply]

/-- **Near a hole the outside of the handlebody is a stack of discs.** -/
theorem notMem_openSolid_iff_disc (j : Fin (g + 1)) {q : ℝ × ℝ × ℝ}
    (h : Complex.normSq (rimReading j q) < 14 / 5) (hz : q.2.2 ^ 2 < edge / 4) :
    (q ∉ openSolid g ↔ Complex.normSq (rimReading j q) ≤ rimRadiusSq g q.2.2) ∧
      (q ∉ solid g ↔ Complex.normSq (rimReading j q) < rimRadiusSq g q.2.2) := by
  obtain ⟨h1, h2⟩ := rimLevel_mem (g := g) hz
  obtain ⟨e1, e2⟩ := holeProfile_le_iff h1 h2 (Complex.normSq (rimReading j q))
  constructor
  · refine Iff.trans ?_ e1
    show ¬ _ < rounded (g + 1) _ ↔ _
    rw [rounded_near_hole j h, not_lt]
    exact sub_le_iff_le_add
  · show ¬ _ ≤ rounded (g + 1) _ ↔ _
    rw [rounded_near_hole j h, not_le, sub_lt_iff_lt_add, lt_iff_le_and_ne, e1, ne_eq, e2,
      rimRadiusSq, lt_iff_le_and_ne]

/-- The condition under which a point is turned. -/
theorem rimTurn_of_disc {A : ℝ → ℝ} {q : ℝ × ℝ × ℝ} (hz : q.2.2 ∈ rimWindow j)
    (hv : Complex.normSq (rimReading j q) ≤ rimRadiusSq g q.2.2) :
    rimTurn g j A q = rimPlace j (discTurn (rimRadiusSq g q.2.2) (rimPoint j q.2.2)
      (A (rimParam j q.2.2)) (rimReading j q)) q.2.2 := by
  rw [rimTurn, if_pos ⟨hz, hv⟩]

variable {A : ℝ → ℝ} (hA : ∀ h, h ∉ Icc (4 / 9 : ℝ) (5 / 9) → ∃ n : ℤ, A h = n * (2 * Real.pi))

/-- The turn keeps a disc. -/
theorem normSq_rimReading_rimTurn_le {q : ℝ × ℝ × ℝ} (hz : q.2.2 ∈ rimWindow j)
    (hv : Complex.normSq (rimReading j q) ≤ rimRadiusSq g q.2.2) :
    (rimTurn g j A q).2.2 = q.2.2 ∧
      Complex.normSq (rimReading j (rimTurn g j A q)) ≤ rimRadiusSq g q.2.2 ∧
      (Complex.normSq (rimReading j (rimTurn g j A q)) = rimRadiusSq g q.2.2 ↔
        Complex.normSq (rimReading j q) = rimRadiusSq g q.2.2) := by
  rw [rimTurn_of_disc hz hv, rimReading_rimPlace]
  exact ⟨rfl, normSq_discTurn_le _ (normSq_rimPoint_lt hz) hv,
    normSq_discTurn_eq_iff _ (normSq_rimPoint_lt hz) hv⟩

/-- **The opposite turn undoes a turn.** -/
theorem rimTurn_neg (q : ℝ × ℝ × ℝ) : rimTurn g j (-A) (rimTurn g j A q) = q := by
  by_cases h : q.2.2 ∈ rimWindow j ∧ Complex.normSq (rimReading j q) ≤ rimRadiusSq g q.2.2
  · obtain ⟨e1, e2, -⟩ := normSq_rimReading_rimTurn_le (A := A) h.1 h.2
    rw [rimTurn_of_disc (e1.symm ▸ h.1) (e1.symm ▸ e2), e1, rimTurn_of_disc h.1 h.2,
      rimReading_rimPlace, Pi.neg_apply, discTurn_neg _ (normSq_rimPoint_lt h.1) h.2,
      rimPlace_rimReading]
  · rw [rimTurn, rimTurn, if_neg h, if_neg h]

/-- **The turn keeps the inside and the boundary of the outside.** -/
theorem rimTurn_mem_solid_iff (j : Fin (g + 1)) {q : ℝ × ℝ × ℝ} (hq : q ∉ openSolid g) :
    rimTurn g j A q ∉ openSolid g ∧ (rimTurn g j A q ∈ solid g ↔ q ∈ solid g) := by
  by_cases h : q.2.2 ∈ rimWindow j ∧ Complex.normSq (rimReading j q) ≤ rimRadiusSq g q.2.2
  · obtain ⟨e1, e2, e3⟩ := normSq_rimReading_rimTurn_le (A := A) h.1 h.2
    have hb := (rimWindow_bounds h.1).2
    have hR := (rimRadiusSq_mem (g := g) hb).2
    obtain ⟨a1, a2⟩ := notMem_openSolid_iff_disc j (q := rimTurn g j A q) (by linarith)
      (by rwa [e1])
    obtain ⟨-, b2⟩ := notMem_openSolid_iff_disc j (q := q) (by linarith [h.2]) hb
    rw [e1] at a1 a2
    refine ⟨a1.2 e2, ?_⟩
    rw [← not_iff_not, a2, b2, lt_iff_le_and_ne, lt_iff_le_and_ne, ne_eq, e3]
    exact and_congr_left' (iff_of_true e2 h.2)
  · rw [rimTurn, if_neg h]
    exact ⟨hq, Iff.rfl⟩

/-- Far from the axis or off the window nothing is turned. -/
theorem rimTurn_of_far {q : ℝ × ℝ × ℝ}
    (h : q.2.2 ∉ rimWindow j ∨ rimRadiusSq g q.2.2 < Complex.normSq (rimReading j q)) :
    rimTurn g j A q = q := by
  rw [rimTurn, if_neg]
  rintro ⟨h1, h2⟩
  exact h.elim (absurd h1) fun h => h2.not_gt h

include hA in
/-- **Off the heights of the angle nothing near a point is turned.** -/
theorem rimTurn_eventuallyEq_id {q : ℝ × ℝ × ℝ}
    (hq : q.2.2 ∉ rimHeight j '' Icc (4 / 9) (5 / 9)) : rimTurn g j A =ᶠ[𝓝 q] id := by
  have hK : IsClosed (rimHeight j '' Icc (4 / 9) (5 / 9)) :=
    (isCompact_Icc.image contDiff_rimHeight.continuous).isClosed
  filter_upwards [(hK.isOpen_compl.preimage (continuous_snd.comp continuous_snd)).mem_nhds hq]
    with x hx
  by_cases h : x.2.2 ∈ rimWindow j ∧ Complex.normSq (rimReading j x) ≤ rimRadiusSq g x.2.2
  · obtain ⟨n, hn⟩ := hA (rimParam j x.2.2) fun h' =>
      hx ⟨_, h', (rimParam_spec h.1).2⟩
    rw [rimTurn_of_disc h.1 h.2, discTurn_of_int hn (normSq_rimPoint_lt h.1) h.2,
      rimPlace_rimReading, id]
  · rw [rimTurn, if_neg h]; rfl

theorem continuous_rimReading : Continuous (rimReading j) := by
  have e : rimReading j = fun q : ℝ × ℝ × ℝ =>
      Complex.equivRealProdCLM.symm (q.1 - holeMiddle j, q.2.1) := funext fun q => by
    apply Complex.ext <;> simp [rimReading, Complex.equivRealProdCLM_symm_apply]
  rw [e]
  exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop)

theorem contDiff_rimReading : ContDiff ℝ ∞ (rimReading j) := by
  have e : rimReading j = fun q : ℝ × ℝ × ℝ =>
      Complex.equivRealProdCLM.symm (q.1 - holeMiddle j, q.2.1) := funext fun q => by
    apply Complex.ext <;> simp [rimReading, Complex.equivRealProdCLM_symm_apply]
  rw [e]
  exact Complex.equivRealProdCLM.symm.contDiff.comp (by fun_prop)

theorem contDiff_rimPlace : ContDiff ℝ ∞ fun x : ℂ × ℝ => rimPlace j x.1 x.2 :=
  (contDiff_const.add (Complex.reCLM.contDiff.comp contDiff_fst)).prodMk
    ((Complex.imCLM.contDiff.comp contDiff_fst).prodMk contDiff_snd)

theorem contDiffAt_rimPoint {z : ℝ} (hz : z ∈ rimWindow j) :
    ContDiffAt ℝ ∞ (rimPoint j) z := by
  obtain ⟨ho, hc⟩ := isOpen_rimWindow_and_contDiffOn (j := j)
  have hp := hc.contDiffAt (ho.mem_nhds hz)
  have e : rimPoint j = fun z => ((3 / 10 : ℝ) : ℂ) +
      ((-(6 / 5) + 3 / 8 * rimTime j (rimParam j z) : ℝ) : ℂ) * Complex.I := funext fun z => by
    apply Complex.ext <;> simp [rimPoint]
  rw [e]
  refine contDiffAt_const.add ((Complex.ofRealCLM.contDiff.contDiffAt.comp z ?_).mul
    contDiffAt_const)
  exact contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_const.add
    ((contDiffAt_const.mul (hp.add contDiffAt_const)).div_const _)))

theorem contDiffAt_rimRadiusSq {z : ℝ} (hz : z ^ 2 < edge / 4) :
    ContDiffAt ℝ ∞ (rimRadiusSq g) z :=
  (contDiffAt_levelSq (rimLevel_mem hz).1 (rimLevel_mem hz).2).comp z (by fun_prop)

include hA in
/-- **The turn is smooth on the outside.** -/
theorem contDiffWithinAt_rimTurn (j : Fin (g + 1)) (hAs : ContDiff ℝ ∞ A) (q : ℝ × ℝ × ℝ) :
    ContDiffWithinAt ℝ ∞ (rimTurn g j A) (openSolid g)ᶜ q := by
  by_cases hK : q.2.2 ∈ rimHeight j '' Icc (4 / 9) (5 / 9)
  swap
  · exact (contDiffAt_id.congr_of_eventuallyEq (rimTurn_eventuallyEq_id hA hK)).contDiffWithinAt
  have hW : q.2.2 ∈ rimWindow j := image_mono (Icc_subset_Ioo (by norm_num) (by norm_num)) hK
  obtain ⟨ho, hc⟩ := isOpen_rimWindow_and_contDiffOn (j := j.1)
  have hb := (rimWindow_bounds hW).2
  have hzc : Continuous fun x : ℝ × ℝ × ℝ => x.2.2 := by fun_prop
  have hwin : ∀ᶠ x in 𝓝 q, x.2.2 ∈ rimWindow j :=
    hzc.continuousAt.eventually_mem (ho.mem_nhds hW)
  by_cases hv : Complex.normSq (rimReading j q) ≤ rimRadiusSq g q.2.2
  · have hR := (rimRadiusSq_mem (g := g) hb).2
    have hf : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ × ℝ => rimPlace j (discTurn (rimRadiusSq g x.2.2)
        (rimPoint j x.2.2) (A (rimParam j x.2.2)) (rimReading j x)) x.2.2) q := by
      have hz : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ × ℝ => x.2.2) q := by fun_prop
      exact contDiff_rimPlace.contDiffAt.comp q ((contDiffAt_discTurn
        ((contDiffAt_rimRadiusSq hb).comp (f := fun x : ℝ × ℝ × ℝ => x.2.2) q hz)
        ((contDiffAt_rimPoint hW).comp (f := fun x : ℝ × ℝ × ℝ => x.2.2) q hz)
        (hAs.contDiffAt.comp q
          ((hc.contDiffAt (ho.mem_nhds hW)).comp (f := fun x : ℝ × ℝ × ℝ => x.2.2) q hz))
        contDiff_rimReading.contDiffAt (normSq_rimPoint_lt hW) hv).prodMk hz)
    refine hf.contDiffWithinAt.congr_of_eventuallyEq ?_ (rimTurn_of_disc hW hv)
    filter_upwards [nhdsWithin_le_nhds hwin, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (((Complex.continuous_normSq.comp
        continuous_rimReading).continuousAt).eventually (eventually_lt_nhds
        (show (Complex.normSq ∘ rimReading j) q < 14 / 5 by
          simp only [comp_apply]; linarith)))] with x hx hxs hxn
    exact rimTurn_of_disc hx ((notMem_openSolid_iff_disc j hxn (rimWindow_bounds hx).2).1.1 hxs)
  · refine (contDiffAt_id.congr_of_eventuallyEq ?_).contDiffWithinAt
    have hc' : ContinuousAt (fun x : ℝ × ℝ × ℝ =>
        rimRadiusSq g x.2.2 - Complex.normSq (rimReading j x)) q :=
      ((contDiffAt_rimRadiusSq hb).continuousAt.comp (f := fun x : ℝ × ℝ × ℝ => x.2.2)
        hzc.continuousAt).sub (Complex.continuous_normSq.comp continuous_rimReading).continuousAt
    filter_upwards [hc'.eventually (eventually_lt_nhds
      (show rimRadiusSq g q.2.2 - Complex.normSq (rimReading j q) < 0 by linarith))] with x hx
    exact rimTurn_of_far (Or.inr (by linarith))

/-- The angle of the turn: one whole turn across the middle of the window. -/
def rimAngle (h : ℝ) : ℝ :=
  2 * Real.pi * smoothStep (4 / 9) (5 / 9) h

theorem contDiff_rimAngle : ContDiff ℝ ∞ rimAngle :=
  contDiff_const.mul (contDiff_smoothStep _ _)

theorem rimAngle_int {h : ℝ} (hh : h ∉ Icc (4 / 9 : ℝ) (5 / 9)) :
    ∃ n : ℤ, rimAngle h = n * (2 * Real.pi) := by
  rcases le_or_gt h (4 / 9) with h1 | h1
  · exact ⟨0, by simp [rimAngle, smoothStep_of_le (show (4 / 9 : ℝ) < 5 / 9 by norm_num) h1]⟩
  · refine ⟨1, ?_⟩
    rw [rimAngle, smoothStep_of_ge (by norm_num) (le_of_not_ge fun h2 => hh ⟨h1.le, h2⟩)]
    simp

theorem neg_rimAngle_int {h : ℝ} (hh : h ∉ Icc (4 / 9 : ℝ) (5 / 9)) :
    ∃ n : ℤ, (-rimAngle) h = n * (2 * Real.pi) := by
  obtain ⟨n, hn⟩ := rimAngle_int hh
  exact ⟨-n, by simp [hn]⟩

end DefectTQFT.HandlebodyModel

end
