/-
The layer of a birth drawn in the profiles of a pane.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Births
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Pane.Equations

/-!
# The layer of a pane

The arc of this layer lies on `u² = M - χ`, six units to a level: at the parameter `w` the square
`s` of the height solves `s - χ = 36 w²`, so it is a smooth function of `w`, and the square of the
place is then the bent square of `6 w`.  The old parallels move between the levels `1/16` and
`1/8`.

## Main definitions and results

* `FoamCat.KirbyColour.panePath`, `paneArcLevel`, `paneArcPlace`: the paths and the arc.
* `FoamCat.KirbyColour.isLayer_pane`: they are a layer.
* `FoamCat.KirbyColour.sq_eq_bentSquare_sub_iff`: the arc is the curve `u² = M - χ`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour

/-- The square of a height less the cutoff, as a function of that square. -/
def heightShift (s : ℝ) : ℝ := s - 1 + Real.smoothTransition ((s - 9) / 3)

theorem heightShift_sq (v : ℝ) : heightShift (v ^ 2) = v ^ 2 - heightCutoff v := by
  rw [heightShift, heightCutoff]
  ring

theorem heightShift_le (s : ℝ) : heightShift s ≤ s := by
  unfold heightShift
  linarith [Real.smoothTransition.le_one ((s - 9) / 3)]

theorem heightShift_of_ge {s : ℝ} (h : 12 ≤ s) : heightShift s = s := by
  rw [heightShift, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem hasDerivAt_heightShift (s : ℝ) :
    HasDerivAt heightShift (1 + deriv Real.smoothTransition ((s - 9) / 3) * (1 / 3)) s :=
  ((hasDerivAt_id' s).sub_const 1).fun_add
    (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp s
      (((hasDerivAt_id' s).sub_const 9).div_const 3))

theorem deriv_heightShift_pos (s : ℝ) : 0 < deriv heightShift s := by
  rw [(hasDerivAt_heightShift s).deriv]
  linarith [Real.smoothTransition.monotone.deriv_nonneg (x := (s - 9) / 3)]

theorem strictMono_heightShift : StrictMono heightShift :=
  strictMono_of_deriv_pos deriv_heightShift_pos

theorem contDiff_heightShift : ContDiff ℝ ∞ heightShift :=
  (contDiff_id.sub contDiff_const).add
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

theorem surjective_heightShift : Surjective heightShift := fun x => by
  refine (Exists.imp fun s h => h.2) (intermediate_value_Icc (show x - 1 ≤ x + 1 by linarith)
    contDiff_heightShift.continuous.continuousOn ⟨?_, ?_⟩)
  · linarith [heightShift_le (x - 1)]
  · unfold heightShift
    linarith [Real.smoothTransition.nonneg ((x + 1 - 9) / 3)]

/-- The square of the height at which it, less the cutoff, has a given value. -/
def heightRoot : ℝ → ℝ := Function.invFun heightShift

theorem heightShift_heightRoot (x : ℝ) : heightShift (heightRoot x) = x :=
  Function.invFun_eq (surjective_heightShift x)

theorem heightRoot_heightShift (s : ℝ) : heightRoot (heightShift s) = s :=
  Function.leftInverse_invFun strictMono_heightShift.injective s

theorem heightRoot_of_ge {x : ℝ} (h : 12 ≤ x) : heightRoot x = x := by
  conv_lhs => rw [← heightShift_of_ge h]
  exact heightRoot_heightShift x

theorem one_le_heightRoot {x : ℝ} (h : 0 ≤ x) : 1 ≤ heightRoot x := by
  rw [← strictMono_heightShift.le_iff_le, heightShift_heightRoot, heightShift,
    Real.smoothTransition.zero_of_nonpos (by norm_num)]
  linarith

theorem contDiff_heightRoot : ContDiff ℝ ∞ heightRoot := by
  let H : ℝ ≃ₜ ℝ :=
    (strictMono_heightShift.orderIsoOfSurjective heightShift surjective_heightShift).toHomeomorph
  have e : heightRoot = H.symm := funext fun x =>
    strictMono_heightShift.injective ((heightShift_heightRoot x).trans (H.apply_symm_apply x).symm)
  rw [e]
  exact H.contDiff_symm_deriv (fun x => (deriv_heightShift_pos x).ne')
    (fun x => (contDiff_heightShift.differentiable (by simp) x).hasDerivAt) contDiff_heightShift

theorem deriv_heightRoot_pos (x : ℝ) : 0 < deriv heightRoot x := by
  have h : HasDerivAt (fun y => heightShift (heightRoot y))
      (deriv heightShift (heightRoot x) * deriv heightRoot x) x :=
    (contDiff_heightShift.differentiable (by simp) _).hasDerivAt.comp x
      (contDiff_heightRoot.differentiable (by simp) x).hasDerivAt
  simp only [heightShift_heightRoot] at h
  exact pos_of_mul_pos_right (h.unique (hasDerivAt_id' x) ▸ one_pos)
    (deriv_heightShift_pos _).le

/-- The bent square increases with the square. -/
theorem bentSquare_le_bentSquare {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) :
    bentSquare a ≤ bentSquare b := by
  rcases le_or_gt (121 / 4) (b ^ 2) with hb | hb
  · rw [bentSquare_eq hb]
    exact bentSquare_le a
  · have hm : Real.smoothTransition ((a ^ 2 - 49 / 4) / 18) ≤
        Real.smoothTransition ((b ^ 2 - 49 / 4) / 18) :=
      Real.smoothTransition.monotone (by linarith)
    unfold bentSquare
    nlinarith [Real.smoothTransition.le_one ((a ^ 2 - 49 / 4) / 18)]

theorem bentSquare_pos {v : ℝ} (h : v ≠ 0) : 0 < bentSquare v := by
  rcases le_or_gt (49 / 4) (v ^ 2) with hv | hv
  · have := bentSquare_le_bentSquare (a := 7 / 2) (b := v) (by linarith)
    rw [bentSquare_eq_sq (show (7 / 2 : ℝ) ^ 2 ≤ 49 / 4 by norm_num)] at this
    linarith
  · rw [bentSquare_eq_sq hv.le]
    exact pow_pos (abs_pos.2 h) 2 |>.trans_eq (sq_abs v)

/-- On the heights of the square `s` with `s - χ = x²` the arc has the square of the place
`bentSquare x`. -/
theorem bentSquare_sub_cutoff {v x : ℝ} (h : heightShift (v ^ 2) = x ^ 2) :
    bentSquare v - heightCutoff v = bentSquare x := by
  rcases le_or_gt (v ^ 2) (49 / 4) with hv | hv
  · rw [bentSquare_eq_sq hv, bentSquare_eq_sq (h ▸ (heightShift_le _).trans hv), ← h,
      heightShift_sq]
  · rw [heightShift_of_ge (by linarith)] at h
    rw [heightCutoff_eq_zero (by linarith), sub_zero, bentSquare, bentSquare, h]

/-- The level of the arc of the layer of a pane. -/
def paneArcLevel (w : ℝ) : ℝ := Real.sqrt (heightRoot (36 * w ^ 2)) / 6

/-- The denominator of the slope of the arc, kept positive. -/
def slopeWeight (w : ℝ) : ℝ := 36 * (w ^ 2 + (1 - Real.smoothTransition (4 * w ^ 2)))

/-- The square of the slope of the place over the parameter. -/
def arcSlope (w : ℝ) : ℝ := 1 + (bentSquare (6 * w) - 36 * w ^ 2) / slopeWeight w

/-- The place of the arc in units of a sixth of half the gap. -/
def arcUnitPlace (w : ℝ) : ℝ := 6 * w * Real.sqrt (arcSlope w)

/-- The place of the arc of the layer of a pane of the pair `j`. -/
def paneArcPlace (j : ℕ) (w : ℝ) : ℝ := pairMiddle j + pairHalf j * arcUnitPlace w / 6

variable {n : ℕ} {m : Fin n → ℕ}

/-- The path of an old parallel in the layer of a pane: in its new place from the level `1/8`. -/
def panePath (i : Fin n) (j : ℕ) (a : Parallel m) (v : ℝ) : ℝ := strandPath m i j a (2 * v)

theorem slopeWeight_pos (w : ℝ) : 0 < slopeWeight w := by
  unfold slopeWeight
  rcases eq_or_ne w 0 with rfl | h
  · simp [Real.smoothTransition.zero_of_nonpos]
  · linarith [sq_pos_of_ne_zero h, Real.smoothTransition.le_one (4 * w ^ 2)]

theorem arcSlope_eq_one {w : ℝ} (h : 36 * w ^ 2 ≤ 49 / 4) : arcSlope w = 1 := by
  rw [arcSlope, bentSquare_eq_sq (by linarith)]
  ring

theorem arcSlope_mul_sq (w : ℝ) : 36 * w ^ 2 * arcSlope w = bentSquare (6 * w) := by
  rcases le_or_gt (36 * w ^ 2) (49 / 4) with h | h
  · rw [arcSlope_eq_one h, bentSquare_eq_sq (by linarith)]
    ring
  · have hd : slopeWeight w = 36 * w ^ 2 := by
      rw [slopeWeight, Real.smoothTransition.one_of_one_le (by linarith)]
      ring
    rw [arcSlope, hd]
    have : w ≠ 0 := by rintro rfl; norm_num at h
    field_simp
    ring

theorem arcSlope_pos (w : ℝ) : 0 < arcSlope w := by
  rcases le_or_gt (36 * w ^ 2) (49 / 4) with h | h
  · rw [arcSlope_eq_one h]; exact one_pos
  · refine pos_of_mul_pos_right ?_ (by positivity : (0 : ℝ) ≤ 36 * w ^ 2)
    rw [arcSlope_mul_sq]
    exact bentSquare_pos (mul_ne_zero (by norm_num) (by rintro rfl; norm_num at h))

theorem arcUnitPlace_sq (w : ℝ) : arcUnitPlace w ^ 2 = bentSquare (6 * w) := by
  rw [← arcSlope_mul_sq, arcUnitPlace, mul_pow, Real.sq_sqrt (arcSlope_pos w).le]
  ring

theorem arcUnitPlace_nonneg {w : ℝ} (h : 0 ≤ w) : 0 ≤ arcUnitPlace w :=
  mul_nonneg (mul_nonneg (by norm_num) h) (Real.sqrt_nonneg _)

theorem arcUnitPlace_neg (w : ℝ) : arcUnitPlace (-w) = -arcUnitPlace w := by
  simp only [arcUnitPlace, arcSlope, slopeWeight, neg_sq, mul_neg, neg_mul, bentSquare]

theorem arcUnitPlace_eq_zero_iff {w : ℝ} : arcUnitPlace w = 0 ↔ w = 0 := by
  simp [arcUnitPlace, (Real.sqrt_pos.2 (arcSlope_pos w)).ne']

theorem monotone_arcUnitPlace : Monotone arcUnitPlace := by
  have hp : ∀ a b : ℝ, 0 ≤ a → a ≤ b → arcUnitPlace a ≤ arcUnitPlace b := fun a b ha hab => by
    refine (sq_le_sq₀ (arcUnitPlace_nonneg ha) (arcUnitPlace_nonneg (ha.trans hab))).1 ?_
    rw [arcUnitPlace_sq, arcUnitPlace_sq]
    exact bentSquare_le_bentSquare (by nlinarith)
  intro a b hab
  rcases le_total 0 a with ha | ha
  · exact hp a b ha hab
  rcases le_total 0 b with hb | hb
  · have := arcUnitPlace_nonneg hb
    have := arcUnitPlace_nonneg (neg_nonneg.2 ha)
    rw [arcUnitPlace_neg] at this
    linarith
  · have := hp (-b) (-a) (neg_nonneg.2 hb) (by linarith)
    rw [arcUnitPlace_neg, arcUnitPlace_neg] at this
    linarith

theorem arcUnitPlace_mem (w : ℝ) : arcUnitPlace w ∈ Icc (-6 : ℝ) 6 := by
  rw [mem_Icc, ← abs_le, ← sq_le_sq₀ (abs_nonneg _) (by norm_num), sq_abs, arcUnitPlace_sq]
  linarith [bentSquare_le (6 * w)]

theorem arcUnitPlace_of_ge {w : ℝ} (h : 15 / 16 ≤ w) : arcUnitPlace w = 6 := by
  refine (sq_eq_sq₀ (arcUnitPlace_nonneg (by linarith)) (by norm_num)).1 ?_
  rw [arcUnitPlace_sq, bentSquare_eq (by nlinarith)]
  norm_num

theorem arcUnitPlace_of_le {w : ℝ} (h : w ≤ -(15 / 16)) : arcUnitPlace w = -6 := by
  rw [← neg_neg w, arcUnitPlace_neg, arcUnitPlace_of_ge (by linarith)]

theorem paneArcLevel_eq {w : ℝ} (h : 12 ≤ 36 * w ^ 2) : paneArcLevel w = |w| := by
  rw [paneArcLevel, heightRoot_of_ge h, show 36 * w ^ 2 = (6 * w) ^ 2 by ring,
    Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (show (0 : ℝ) < 6 by norm_num)]
  ring

theorem one_sixth_le_paneArcLevel (w : ℝ) : 1 / 6 ≤ paneArcLevel w := by
  have := Real.one_le_sqrt.2 (one_le_heightRoot (show 0 ≤ 36 * w ^ 2 by positivity))
  unfold paneArcLevel
  linarith

theorem sq_six_mul_paneArcLevel (w : ℝ) : (6 * paneArcLevel w) ^ 2 = heightRoot (36 * w ^ 2) := by
  rw [paneArcLevel, mul_div_cancel₀ _ (by norm_num),
    Real.sq_sqrt (zero_le_one.trans (one_le_heightRoot (by positivity)))]

theorem pairPlace_paneArcPlace (j : ℕ) (w : ℝ) :
    pairPlace j (paneArcPlace j w) = arcUnitPlace w :=
  pairPlace_middle_add j _

/-- **The arc is the curve `u² = M - χ`** between the heights `0` and `6`. -/
theorem sq_eq_bentSquare_sub_iff (j : ℕ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 6) (u : ℝ) :
    u ^ 2 = bentSquare v - heightCutoff v ↔ ∃ w ∈ Icc (-1 : ℝ) 1,
      v = 6 * paneArcLevel w ∧ u = pairPlace j (paneArcPlace j w) := by
  constructor
  · intro hu
    have h0 : 0 ≤ heightShift (v ^ 2) := by
      rcases le_or_gt (v ^ 2) 12 with h | h
      · rw [heightShift_sq, ← bentSquare_eq_sq (by linarith), ← hu]
        exact sq_nonneg u
      · rw [heightShift_of_ge h.le]
        positivity
    obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ 36 * r ^ 2 = heightShift (v ^ 2) :=
      ⟨Real.sqrt (heightShift (v ^ 2) / 36), Real.sqrt_nonneg _, by
        rw [Real.sq_sqrt (by positivity)]; ring⟩
    have hr1 : r ≤ 1 := by nlinarith [heightShift_le (v ^ 2), hv.1, hv.2]
    obtain ⟨w, hw, hws, hsign⟩ : ∃ w ∈ Icc (-1 : ℝ) 1, w ^ 2 = r ^ 2 ∧ 0 ≤ u * arcUnitPlace w := by
      rcases le_total 0 u with h | h
      · exact ⟨r, ⟨by linarith, hr1⟩, rfl, mul_nonneg h (arcUnitPlace_nonneg hr0)⟩
      · refine ⟨-r, ⟨by linarith, by linarith⟩, neg_sq r, ?_⟩
        rw [arcUnitPlace_neg]
        exact mul_nonneg_of_nonpos_of_nonpos h (neg_nonpos.2 (arcUnitPlace_nonneg hr0))
    rw [← hws] at hr
    refine ⟨w, hw, ?_, ?_⟩
    · refine (sq_eq_sq₀ hv.1 (by linarith [one_sixth_le_paneArcLevel w])).1 ?_
      rw [sq_six_mul_paneArcLevel, hr, heightRoot_heightShift]
    · rw [pairPlace_paneArcPlace]
      have e : u ^ 2 = arcUnitPlace w ^ 2 := by
        rw [hu, arcUnitPlace_sq]
        exact bentSquare_sub_cutoff (by rw [← hr]; ring)
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with e | e
      · exact e
      · rw [e] at hsign ⊢
        have : arcUnitPlace w = 0 := by nlinarith
        rw [this, neg_zero]
  · rintro ⟨w, -, rfl, rfl⟩
    rw [pairPlace_paneArcPlace, arcUnitPlace_sq]
    refine (bentSquare_sub_cutoff ?_).symm
    rw [sq_six_mul_paneArcLevel, heightShift_heightRoot]
    ring

theorem contDiff_paneArcLevel : ContDiff ℝ ∞ paneArcLevel :=
  ((contDiff_heightRoot.comp (contDiff_const.mul (contDiff_id.pow 2))).sqrt fun w =>
    (zero_lt_one.trans_le (one_le_heightRoot (show 0 ≤ 36 * w ^ 2 by positivity))).ne').div_const _

theorem contDiff_arcUnitPlace : ContDiff ℝ ∞ arcUnitPlace := by
  have hd : ContDiff ℝ ∞ slopeWeight :=
    contDiff_const.mul ((contDiff_id.pow 2).add (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.pow 2)))))
  have hq : ContDiff ℝ ∞ arcSlope :=
    contDiff_const.add (((contDiff_bentSquare.comp (contDiff_const.mul contDiff_id)).sub
      (contDiff_const.mul (contDiff_id.pow 2))).div hd fun w => (slopeWeight_pos w).ne')
  exact (contDiff_const.mul contDiff_id).mul (hq.sqrt fun w => (arcSlope_pos w).ne')

theorem deriv_paneArcLevel (w : ℝ) : deriv paneArcLevel w =
    w * (6 * deriv heightRoot (36 * w ^ 2) / Real.sqrt (heightRoot (36 * w ^ 2))) := by
  have h1 : HasDerivAt (fun v : ℝ => 36 * v ^ 2) (72 * w) w :=
    ((hasDerivAt_pow 2 w).const_mul 36).congr_deriv (by norm_num; ring)
  have h2 := (((contDiff_heightRoot.differentiable (by simp) _).hasDerivAt.comp w h1).sqrt
    (zero_lt_one.trans_le (one_le_heightRoot (show 0 ≤ 36 * w ^ 2 by positivity))).ne').div_const 6
  refine (show HasDerivAt paneArcLevel _ w from h2).deriv.trans ?_
  simp only [comp_apply]
  ring

theorem deriv_arcUnitPlace_zero : deriv arcUnitPlace 0 = 6 := by
  have e : arcUnitPlace =ᶠ[𝓝 0] fun w => 6 * w := by
    filter_upwards [Ioo_mem_nhds (show -(1 / 4 : ℝ) < 0 by norm_num)
      (by norm_num : (0 : ℝ) < 1 / 4)]
      with w hw
    rw [arcUnitPlace, arcSlope_eq_one (by nlinarith [hw.1, hw.2]), Real.sqrt_one, mul_one]
  rw [e.deriv_eq, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]

/-- A place after a birth of an old parallel is off the places of the pair. -/
theorem copyRadius_newNumber_notMem {i : Fin n} (j : ℕ) {a : Parallel m} (ha : a.1 = i) :
    copyRadius (newNumber i j a) ∉ Icc (copyRadius j) (copyRadius (j + 1)) := by
  rintro ⟨hl, hr⟩
  rcases newNumber_ne j ha with h | h
  · exact absurd (copyRadius_strictMono h) (not_lt.2 hl)
  · exact absurd (copyRadius_strictMono h) (not_lt.2 hr)

/-- From the level `1/8` on the paths are in the new places. -/
theorem panePath_of_ge (i : Fin n) (j : ℕ) (a : Parallel m) {v : ℝ} (hv : 1 / 8 ≤ v) :
    panePath i j a v = copyRadius (newNumber i j a) := by
  rw [panePath, strandPath_of_ge (by linarith)]
  rfl

/-- **The layer of a pane.** -/
theorem isLayer_pane {i : Fin n} {j : ℕ} (hj : j ≤ m i) :
    IsLayer m i j (panePath i j) paneArcLevel (paneArcPlace j) := by
  have hy : ContDiff ℝ ∞ (paneArcPlace j) :=
    contDiff_const.add ((contDiff_const.mul contDiff_arcUnitPlace).div_const _)
  have hd : ∀ w, deriv (paneArcPlace j) w = pairHalf j * deriv arcUnitPlace w / 6 := fun w =>
    ((((contDiff_arcUnitPlace.differentiable (by simp) w).hasDerivAt.const_mul
      (pairHalf j)).div_const 6).const_add (pairMiddle j)).deriv
  have hk : ∀ w, 0 < 6 * deriv heightRoot (36 * w ^ 2) / Real.sqrt (heightRoot (36 * w ^ 2)) :=
    fun w => div_pos (mul_pos (by norm_num) (deriv_heightRoot_pos _))
      (Real.sqrt_pos.2 (zero_lt_one.trans_le (one_le_heightRoot (by positivity))))
  have hmem : ∀ w, paneArcPlace j w ∈ Icc (copyRadius j) (copyRadius (j + 1)) := fun w => by
    obtain ⟨h1, h2⟩ := arcUnitPlace_mem w
    have := pairHalf_pos j
    unfold paneArcPlace pairMiddle pairHalf at *
    constructor <;> nlinarith
  refine ⟨hj, fun a => (contDiff_strandPath m i j a).comp (contDiff_const.mul contDiff_id),
    contDiff_paneArcLevel, hy, fun a v hv => strandPath_of_le (by linarith),
    fun a v hv => panePath_of_ge i j a (by linarith), fun a b hc h v => strandPath_lt hc h _,
    fun w => lt_of_lt_of_le (by norm_num) (one_sixth_le_paneArcLevel w), fun w hw => ?_,
    fun w hw => paneArcLevel_eq (by nlinarith [sq_abs w]), fun w hw => ?_, fun w hw => ?_, hmem,
    fun w hw => ?_, fun w hw => ?_, fun w => ?_, fun w => ?_, fun a b e => ?_, fun a ha w e => ?_⟩
  · have hx : heightRoot (36 * w ^ 2) < 36 := by
      rw [← strictMono_heightShift.lt_iff_lt, heightShift_heightRoot,
        heightShift_of_ge (by norm_num)]
      nlinarith [sq_abs w, abs_nonneg w]
    have := (Real.sqrt_lt' (show (0 : ℝ) < 6 by norm_num)).2 (by linarith)
    unfold paneArcLevel
    linarith
  · rw [paneArcPlace, arcUnitPlace_of_le hw, pairMiddle, pairHalf]; ring
  · rw [paneArcPlace, arcUnitPlace_of_ge hw, pairMiddle, pairHalf]; ring
  · rw [deriv_paneArcLevel]; exact mul_nonneg hw (hk w).le
  · rw [deriv_paneArcLevel]; exact mul_nonpos_of_nonpos_of_nonneg hw (hk w).le
  · rw [hd]
    exact div_nonneg (mul_nonneg (pairHalf_pos j).le monotone_arcUnitPlace.deriv_nonneg)
      (by norm_num)
  · rcases eq_or_ne w 0 with rfl | hw
    · refine .inr ?_
      rw [hd, deriv_arcUnitPlace_zero]
      simpa using (pairHalf_pos j).ne'
    · exact .inl (by rw [deriv_paneArcLevel]; exact mul_ne_zero hw (hk w).ne')
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have e3 : arcUnitPlace a = arcUnitPlace b := by
      rw [← pairPlace_paneArcPlace j, e2, pairPlace_paneArcPlace]
    have e4 := congrArg (fun x : ℝ => heightShift ((6 * x) ^ 2)) e1
    simp only [sq_six_mul_paneArcLevel, heightShift_heightRoot] at e4
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show a ^ 2 = b ^ 2 by linarith) with rfl | rfl
    · rfl
    · rw [arcUnitPlace_neg] at e3
      rw [arcUnitPlace_eq_zero_iff.1 (show arcUnitPlace b = 0 by linarith), neg_zero]
  · rw [panePath_of_ge i j a (by linarith [one_sixth_le_paneArcLevel w])] at e
    exact copyRadius_newNumber_notMem j ha (e ▸ hmem w)

end FoamCat.KirbyColour

end
