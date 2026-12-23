/-
The pictures of a pane as sheets of its equations.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Pane.Cut
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Pane.Equations
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Pane.Pictures

/-!
# Pictures as sheets

The straight pair, the death below the birth and the circle of a birth and a death are the sheets
of `straightFn`, `capCupFn` and `circleFn` in the pane of the pair, beside the other parallels,
which stay off the box of the pane.

## Main results

* `FoamCat.KirbyColour.hasPane_straightPair_iff`, `hasPane_capCup_iff`, `hasPane_circle_iff`: the
  shapes of these pictures are the other parallels and the sheets.
* `FoamCat.KirbyColour.paneMap_notMem_straightRest`, `paneMap_notMem_circleRest`: the other
  parallels are off the boxes.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour

open Lasagna.LevelSheet (Slice)

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L}
  {m : Fin n → ℕ} {i : Fin n} {j : ℕ} {F : ℝ → ℝ}

/-! ### Zero curves of a squared place -/

/-- The equation `u² = F` in level and place, signed with the direction of the lower parallel. -/
def sqEquation (j : ℕ) (F : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  parallelSign j * (pairPlace j p.2 ^ 2 - F p.1)

theorem differentiable_sqEquation (hF : Differentiable ℝ F) :
    Differentiable ℝ (sqEquation j F) :=
  ((((contDiff_pairPlace j).differentiable (by simp)).comp differentiable_snd).pow 2 |>.sub
    (hF.comp differentiable_fst)).const_mul _

theorem sqEquation_eq_zero_iff {p : ℝ × ℝ} :
    sqEquation j F p = 0 ↔ pairPlace j p.2 ^ 2 = F p.1 := by
  simp [sqEquation, parallelSign_ne_zero j, sub_eq_zero]

theorem hasDerivAt_pairPlace (j : ℕ) (x : ℝ) :
    HasDerivAt (pairPlace j) (6 / pairHalf j) x := by
  have h := (((hasDerivAt_id' x).sub_const (pairMiddle j)).const_mul 6).div_const (pairHalf j)
  exact h.congr_deriv (by ring)

theorem fderiv_sqEquation_place (hF : Differentiable ℝ F) (p : ℝ × ℝ) :
    fderiv ℝ (sqEquation j F) p (0, 1) =
      parallelSign j * (2 * pairPlace j p.2 * (6 / pairHalf j)) := by
  have hc := ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
  have h1 := ((differentiable_sqEquation (j := j) hF) p).hasFDerivAt.comp_hasDerivAt
    (f := fun x : ℝ => (p.1, x)) p.2 hc
  have h2 : HasDerivAt (fun x : ℝ => sqEquation j F (p.1, x))
      (parallelSign j * (2 * pairPlace j p.2 * (6 / pairHalf j))) p.2 := by
    simpa [sqEquation] using
      ((((hasDerivAt_pairPlace j p.2).fun_pow 2).sub_const (F p.1)).const_mul (parallelSign j))
  exact h1.unique h2

theorem fderiv_sqEquation_level (hF : Differentiable ℝ F) (p : ℝ × ℝ) :
    fderiv ℝ (sqEquation j F) p (1, 0) = -(parallelSign j * deriv F p.1) := by
  have hc := ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
  have h1 := ((differentiable_sqEquation (j := j) hF) p).hasFDerivAt.comp_hasDerivAt
    (f := fun l : ℝ => (l, p.2)) p.1 hc
  have h2 : HasDerivAt (fun l : ℝ => sqEquation j F (l, p.2))
      (-(parallelSign j * deriv F p.1)) p.1 := by
    simpa [sqEquation] using
      (((hF p.1).hasDerivAt).const_sub (pairPlace j p.2 ^ 2)).const_mul (parallelSign j)
  exact h1.unique h2

/-- Along zero curves the differential vanishes. -/
theorem fderiv_apply_deriv_eq_zero {g : ℝ × ℝ → ℝ} {e : ℝ → ℝ × ℝ} (hg : Differentiable ℝ g)
    (he : Differentiable ℝ e) (h0 : EqOn (g ∘ e) (fun _ => 0) (Icc 0 1)) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : fderiv ℝ g (e u) (deriv e u) = 0 :=
  (uniqueDiffOn_Icc zero_lt_one u hu).eq_deriv _
    ((hg _).hasFDerivAt.comp_hasDerivAt u (he u).hasDerivAt).hasDerivWithinAt
    ((hasDerivWithinAt_const u _ (0 : ℝ)).congr h0 (h0 hu))

/-- On a zero curve the proper side is given by the places where the levels change. -/
theorem dir_pos_of_place {D : ℝ × ℝ →L[ℝ] ℝ} {v : ℝ × ℝ} (h0 : D v = 0)
    (h : D (0, 1) * v.1 < 0) : 0 < D (1, 0) * v.2 - D (0, 1) * v.1 := by
  have e : D v = v.1 * D (1, 0) + v.2 * D (0, 1) := by
    conv_lhs => rw [show v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) by simp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hv : v.1 ≠ 0 := fun e' => by rw [e', mul_zero] at h; exact h.false
  have hs : 0 < v.1 ^ 2 + v.2 ^ 2 := by positivity
  have key : (D (1, 0) * v.2 - D (0, 1) * v.1) * v.1 ^ 2 =
      -(D (0, 1) * v.1) * (v.1 ^ 2 + v.2 ^ 2) := by
    linear_combination v.2 * v.1 * (e.symm.trans h0)
  exact pos_of_mul_pos_left (key ▸ mul_pos (neg_pos.2 h) hs) (sq_nonneg _)

/-- Two pairs on one component. -/
theorem twoPairComp_self (i : Fin n) :
    twoPairComp (m := m) i i = Sum.elim Sigma.fst fun _ : Bool => i := by
  funext α; rcases α with _ | _ <;> simp [twoPairComp]

/-- A shape which is the sheet of an equation, beside another one. -/
theorem hasShape_union_iff_hasPane {S : Lasagna.Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))}
    {R P : Lasagna.Shape n} {G : Slice → ℝ}
    (h : Lasagna.Shape.carrier T.toSphere P = paneCarrier T i G ∧
      Lasagna.Shape.frames T.toSphere P = paneFrames T i G ∧
      Lasagna.Shape.normal T.toSphere P = paneNormal T i G fun _ => Lasagna.LevelSheet.normalVec) :
    S.HasShape T.toSphere (R ∪ P) ↔ HasPane T i S R G (turnedField j 0 G) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  rw [turnedField_zero]
  constructor <;> intro hS <;> refine ⟨?_, ?_, ?_⟩
  · rw [hS.carrier_eq, Lasagna.Shape.carrier_union, h₁]
  · rw [hS.frames_eq, Lasagna.Shape.frames_union, h₂]
  · rw [hS.normal_eq, Lasagna.Shape.normal_union, h₃]
  · rw [Lasagna.Shape.carrier_union, h₁]; exact hS.carrier_eq
  · rw [Lasagna.Shape.frames_union, h₂]; exact hS.frames_eq
  · rw [Lasagna.Shape.normal_union, h₃]; exact hS.normal_eq

/-! ### The straight pair -/

/-- The square of the place on the straight pair over the levels. -/
def straightLevelSquare (l : ℝ) : ℝ := bentSquare (6 * (l - 1)) + heightCutoff (6 * (l - 1))

theorem contDiff_straightLevelSquare : ContDiff ℝ ∞ straightLevelSquare :=
  (contDiff_bentSquare.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).add
    (contDiff_heightCutoff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))

theorem levelEquation_straight :
    levelEquation (sqEquation j straightLevelSquare) = paneFn j straightFn := by
  funext q
  simp only [levelEquation, sqEquation, straightLevelSquare, paneFn, straightFn, paneHeight]
  ring

theorem straightLevelSquare_eq_iff (l x : ℝ) :
    pairPlace j x ^ 2 = straightLevelSquare l ↔ ∃ t, straightPairPlace j t l = x := by
  have hinj : ∀ a b, pairPlace j a = pairPlace j b → a = b := fun a b e => by
    rw [pairPlace, pairPlace, div_left_inj' (pairHalf_pos j).ne'] at e
    linarith
  rw [straightLevelSquare, sq_eq_straightSquare_iff j,
    show 1 + 6 * (l - 1) / 6 = l by ring]
  exact exists_congr fun t => ⟨fun e => (hinj _ _ e).symm, fun e => e ▸ rfl⟩

/-- The straight pair is the sheet of `straightFn`. -/
theorem paneSheet_straightPair :
    let P := planarShape 2 (fun _ : Bool => i)
      fun t => graphCurve 2 (if t then j + 1 else j) (straightPairPlace j t)
    Lasagna.Shape.carrier T.toSphere P = paneCarrier T i (paneFn j straightFn) ∧
      Lasagna.Shape.frames T.toSphere P = paneFrames T i (paneFn j straightFn) ∧
      Lasagna.Shape.normal T.toSphere P =
        paneNormal T i (paneFn j straightFn) fun _ => Lasagna.LevelSheet.normalVec := by
  rw [← levelEquation_straight]
  have hFd := contDiff_straightLevelSquare.differentiable (by simp)
  refine paneSheet_of_curves (differentiable_sqEquation hFd)
    (fun t => contDiff_graphCurve (contDiff_straightPairPlace j t)) (fun t u hu => ?_)
    (fun l hl x => ?_) fun t u hu => ?_
  · obtain ⟨h1, h2⟩ := orient_mem (if t then j + 1 else j) hu
    simp only [graphCurve, mem_Icc]
    constructor <;> linarith
  · rw [sqEquation_eq_zero_iff, straightLevelSquare_eq_iff]
    constructor
    · rintro ⟨t, (ht : straightPairPlace j t l = x)⟩
      subst ht
      refine ⟨t, orient (if t then j + 1 else j) (l / 2), orient_mem _ ?_, ?_⟩
      · exact ⟨by linarith [hl.1], by linarith [hl.2]⟩
      · simp only [graphCurve, orient_orient, mul_div_cancel₀ l (two_ne_zero' ℝ)]
    · rintro ⟨t, u, -, e⟩
      simp only [graphCurve, Prod.mk.injEq] at e
      exact ⟨t, by rw [← e.1, e.2]⟩
  · have hd := (contDiff_straightPairPlace j t).differentiable (by simp)
    refine dir_pos_of_place (fderiv_apply_deriv_eq_zero (differentiable_sqEquation hFd)
      ((contDiff_graphCurve (contDiff_straightPairPlace j t)).differentiable (by simp))
      (fun v _ => sqEquation_eq_zero_iff.2 ((straightLevelSquare_eq_iff _ _).2 ⟨t, rfl⟩)) hu) ?_
    rw [fderiv_sqEquation_place hFd, deriv_graphCurve hd]
    simp only [graphCurve, straightPairPlace, pairPlace_middle_add]
    have hs := Real.sqrt_pos.2
      (straightSquare_pos (6 * (2 * orient (if t then j + 1 else j) u - 1)))
    have hH : 0 < 6 / pairHalf j := div_pos (by norm_num) (pairHalf_pos j)
    have hσ := parallelSign_mul_self j
    have := mul_pos hs hH
    cases t <;>
      simp only [Bool.false_eq_true, if_false, if_true, parallelSign_succ] at this ⊢ <;>
      nlinarith

/-- The picture of the straight pair is the other parallels and the sheet of `straightFn`. -/
theorem hasPane_straightPair_iff {S : Lasagna.Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))} :
    S.HasShape T.toSphere
        (planarShape 2 (twoPairComp (m := m) i i) (straightPairCurve i j)) ↔
      HasPane T i S
        (planarShape 2 (fun a : Parallel m => a.1) fun a => straightCurve 2 (newParallel i j a))
        (paneFn j straightFn) (turnedField j 0 (paneFn j straightFn)) := by
  have e : straightPairCurve (m := m) i j =
      Sum.elim (fun a => straightCurve 2 (newParallel i j a))
        fun t => graphCurve 2 (if t then j + 1 else j) (straightPairPlace j t) := by
    funext α; rcases α with _ | _ <;> rfl
  rw [twoPairComp_self, e, planarShape_sum_elim]
  exact hasShape_union_iff_hasPane paneSheet_straightPair

/-! ### Two arcs -/

/-- The two arcs in a pane: the rise from the level `a` and the same upside down. -/
def paneArcs (j : ℕ) (a : ℝ) : Bool → ℝ → ℝ × ℝ
  | false => riseCurve j (fun w => a + paneArcLevel w) (paneArcPlace j)
  | true => flipCurve 2 (riseCurve j (fun w => a + paneArcLevel w) (paneArcPlace j))

theorem paneArcLevel_le_one {w : ℝ} (hw : w ∈ Icc (-1 : ℝ) 1) : paneArcLevel w ≤ 1 := by
  have h : heightRoot (36 * w ^ 2) ≤ 6 ^ 2 := by
    rw [← strictMono_heightShift.le_iff_le, heightShift_heightRoot,
      heightShift_of_ge (by norm_num)]
    nlinarith [hw.1, hw.2]
  have := (Real.sqrt_le_left (show (0 : ℝ) ≤ 6 by norm_num)).2 h
  unfold paneArcLevel
  linarith

/-- Two arcs whose levels sweep `[0, 2]` are the sheet of their equation. -/
theorem paneSheet_paneArcs {a : ℝ} (ha : a = 0 ∨ a = 1) (hFd : Differentiable ℝ F)
    (hsym : ∀ l, F (2 - l) = F l)
    (hF : ∀ l ∈ Icc (0 : ℝ) 1, F (a + l) = bentSquare (6 * l) - heightCutoff (6 * l)) :
    let P := planarShape 2 (fun _ : Bool => i) (paneArcs j a)
    let G := levelEquation (sqEquation j F)
    Lasagna.Shape.carrier T.toSphere P = paneCarrier T i G ∧
      Lasagna.Shape.frames T.toSphere P = paneFrames T i G ∧
      Lasagna.Shape.normal T.toSphere P =
        paneNormal T i G fun _ => Lasagna.LevelSheet.normalVec := by
  have hL := fun w => one_sixth_le_paneArcLevel w
  have hl : ContDiff ℝ ∞ fun w => a + paneArcLevel w := contDiff_const.add contDiff_paneArcLevel
  have hy : ContDiff ℝ ∞ (paneArcPlace j) :=
    contDiff_const.add ((contDiff_const.mul contDiff_arcUnitPlace).div_const _)
  have hr := contDiff_riseCurve (j := j) hl hy
  have he : ∀ t, ContDiff ℝ ∞ (paneArcs j a t) := fun t => by
    cases t
    exacts [hr, contDiff_flipCurve hr]
  have hg := differentiable_sqEquation (j := j) hFd
  have hw : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → arcParam j u ∈ Icc (-1 : ℝ) 1 := fun hu =>
    abs_le.1 (abs_arcParam_le j hu)
  have hzero : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 →
      pairPlace j (paneArcPlace j (arcParam j u)) ^ 2 = F (a + paneArcLevel (arcParam j u)) := by
    intro u hu
    rw [hF _ ⟨by linarith [hL (arcParam j u)], paneArcLevel_le_one (hw hu)⟩,
      pairPlace_paneArcPlace, arcUnitPlace_sq]
    refine (bentSquare_sub_cutoff ?_).symm
    rw [sq_six_mul_paneArcLevel, heightShift_heightRoot]
    ring
  have hzero' : ∀ t, EqOn (sqEquation j F ∘ paneArcs j a t) (fun _ => 0) (Icc 0 1) := by
    intro t u hu
    cases t
    · exact sqEquation_eq_zero_iff.2 (hzero hu)
    · exact sqEquation_eq_zero_iff.2 ((hzero (one_sub_mem hu)).trans (hsym _).symm)
  -- the middle of the arcs
  have hmid : deriv F (a + 1 / 6) = 12 := by
    have e : F =ᶠ[𝓝 (a + 1 / 6)] fun l => 36 * (l - a) ^ 2 - 1 := by
      filter_upwards [Ioo_mem_nhds (show a < a + 1 / 6 by linarith)
        (show a + 1 / 6 < a + 1 / 2 by linarith)] with l hl'
      have h := hF (l - a) ⟨by linarith [hl'.1], by linarith [hl'.2]⟩
      rw [add_sub_cancel] at h
      rw [h, bentSquare_eq_sq (by nlinarith [hl'.1, hl'.2]),
        heightCutoff_eq_one (by nlinarith [hl'.1, hl'.2])]
      ring
    have h2 : HasDerivAt (fun l : ℝ => 36 * (l - a) ^ 2 - 1) 12 (a + 1 / 6) :=
      (((((hasDerivAt_id' (a + 1 / 6)).sub_const a).fun_pow 2).const_mul 36).sub_const
        1).congr_deriv (by norm_num)
    rw [e.deriv_eq, h2.deriv]
  have hmid' : deriv F (2 - (a + 1 / 6)) = -12 := by
    have := deriv_comp_const_sub (f := F) (a := 2) (x := a + 1 / 6)
    simp only [hsym] at this
    linarith
  have hH : 0 < 6 / pairHalf j := div_pos (by norm_num) (pairHalf_pos j)
  have hσ := parallelSign_mul_self j
  have hdir : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1,
      0 < fderiv ℝ (sqEquation j F) (paneArcs j a t u) (1, 0) *
            (deriv (paneArcs j a t) u).2 -
          fderiv ℝ (sqEquation j F) (paneArcs j a t u) (0, 1) *
            (deriv (paneArcs j a t) u).1 := by
    intro t u hu
    have h0 := fderiv_apply_deriv_eq_zero hg ((he t).differentiable (by simp)) (hzero' t) hu
    obtain ⟨v, hv⟩ : ∃ v, v = arcParam j (if t then 1 - u else u) := ⟨_, rfl⟩
    have hd := deriv_riseCurve (j := j) (hl.differentiable (by simp))
      (hy.differentiable (by simp))
    rw [show deriv (fun w => a + paneArcLevel w) = deriv paneArcLevel from
      deriv_const_add' a] at hd
    rcases eq_or_ne v 0 with h | h
    · have hy0 : deriv (paneArcPlace j) 0 = pairHalf j := by
        have := (((contDiff_arcUnitPlace.differentiable (by simp) 0).hasDerivAt.const_mul
          (pairHalf j)).div_const 6).const_add (pairMiddle j)
        rw [show paneArcPlace j = fun w => pairMiddle j + pairHalf j * arcUnitPlace w / 6 from rfl,
          this.deriv, deriv_arcUnitPlace_zero]
        ring
      have hl0 : deriv paneArcLevel 0 = 0 := by rw [deriv_paneArcLevel, zero_mul]
      have hL0 : paneArcLevel 0 = 1 / 6 := by
        have : heightRoot (36 * (0 : ℝ) ^ 2) = 1 := by
          conv_rhs => rw [← heightRoot_heightShift 1]
          congr 1
          rw [heightShift, Real.smoothTransition.zero_of_nonpos (by norm_num)]
          ring
        rw [paneArcLevel, this, Real.sqrt_one]
      have := pairHalf_pos j
      cases t <;>
        simp only [Bool.false_eq_true, if_false, if_true] at hv <;>
        simp only [paneArcs, flipCurve, riseCurve, deriv_flipCurve (hr.differentiable (by simp)),
          hd, ← hv, h, hl0, hy0, hL0, fderiv_sqEquation_level hFd, hmid, hmid', Prod.smul_mk,
          smul_eq_mul, parallelSign_succ] <;>
        nlinarith
    · refine dir_pos_of_place h0 ?_
      have hk : 0 < pairPlace j (paneArcPlace j v) * deriv paneArcLevel v := by
        rw [pairPlace_paneArcPlace, deriv_paneArcLevel, arcUnitPlace, show ∀ x y z : ℝ,
          6 * x * y * (x * z) = 6 * x ^ 2 * (y * z) from fun x y z => by ring]
        exact mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero h))
          (mul_pos (Real.sqrt_pos.2 (arcSlope_pos v)) (div_pos
            (mul_pos (by norm_num) (deriv_heightRoot_pos _))
            (Real.sqrt_pos.2 (zero_lt_one.trans_le (one_le_heightRoot (by positivity))))))
      have := mul_pos hk hH
      rw [fderiv_sqEquation_place hFd]
      cases t <;>
        simp only [Bool.false_eq_true, if_false, if_true] at hv <;>
        simp only [paneArcs, flipCurve, riseCurve, deriv_flipCurve (hr.differentiable (by simp)),
          hd, ← hv, Prod.smul_mk, smul_eq_mul, parallelSign_succ] <;>
        nlinarith
  refine paneSheet_of_curves hg he (fun t u hu => ?_) (fun l hl' x => ?_) hdir
  · have h1 := hL (arcParam j u)
    have h2 := hL (arcParam j (1 - u))
    have h3 := paneArcLevel_le_one (hw hu)
    have h4 := paneArcLevel_le_one (hw (one_sub_mem hu))
    cases t <;> simp only [paneArcs, riseCurve, flipCurve, mem_Icc] <;>
      constructor <;> rcases ha with rfl | rfl <;> linarith
  constructor
  · intro h
    rw [sqEquation_eq_zero_iff] at h
    -- a level of the rise or its mirror
    have key : ∀ {k y : ℝ}, k - a ∈ Icc (0 : ℝ) 1 → pairPlace j y ^ 2 = F k →
        ∃ u ∈ Icc (0 : ℝ) 1, riseCurve j (fun w => a + paneArcLevel w) (paneArcPlace j) u =
          (k, y) := by
      intro k y hk hy'
      have h' := hF _ hk
      rw [add_sub_cancel] at h'
      rw [h'] at hy'
      obtain ⟨w, hw', e1, e2⟩ := (sq_eq_bentSquare_sub_iff j
        (v := 6 * (k - a)) ⟨by linarith [hk.1], by linarith [hk.2]⟩ _).1 hy'
      refine ⟨orient (j + 1) ((w + 1) / 2),
        orient_mem _ ⟨by linarith [hw'.1], by linarith [hw'.2]⟩, ?_⟩
      have ep : arcParam j (orient (j + 1) ((w + 1) / 2)) = w := by
        rw [arcParam, orient_orient]; ring
      rw [pairPlace, pairPlace, div_left_inj' (pairHalf_pos j).ne'] at e2
      simp only [riseCurve, ep, Prod.mk.injEq]
      constructor <;> linarith
    by_cases hc : l - a ∈ Icc (0 : ℝ) 1
    · obtain ⟨u, hu, e⟩ := key hc h
      exact ⟨false, u, hu, e⟩
    · have hc' : 2 - l - a ∈ Icc (0 : ℝ) 1 := by
        rw [mem_Icc, not_and_or] at hc
        rcases ha with rfl | rfl <;> rcases hc with hc | hc <;> constructor <;>
          linarith [hl'.1, hl'.2]
      obtain ⟨u, hu, e⟩ := key hc' (h.trans (hsym l).symm)
      refine ⟨true, 1 - u, one_sub_mem hu, ?_⟩
      simp [paneArcs, flipCurve, e]
  · rintro ⟨t, u, hu, e⟩
    rw [← e]
    exact hzero' t hu

/-- The square of the place on the arcs of a death and a birth over the levels. -/
def capCupLevelSquare (l : ℝ) : ℝ := bentSquare (6 * (l - 1)) - heightCutoff (6 * (l - 1))

/-- The arcs of a death and a birth are the sheet of `capCupFn`. -/
theorem paneSheet_capCupArcs :
    let P := planarShape 2 (fun _ : Bool => i) (paneArcs j 1)
    Lasagna.Shape.carrier T.toSphere P = paneCarrier T i (paneFn j capCupFn) ∧
      Lasagna.Shape.frames T.toSphere P = paneFrames T i (paneFn j capCupFn) ∧
      Lasagna.Shape.normal T.toSphere P =
        paneNormal T i (paneFn j capCupFn) fun _ => Lasagna.LevelSheet.normalVec := by
  have e : levelEquation (sqEquation j capCupLevelSquare) = paneFn j capCupFn := by
    funext q
    simp only [levelEquation, sqEquation, capCupLevelSquare, paneFn, capCupFn, paneHeight]
    ring
  rw [← e]
  have hc : ContDiff ℝ ∞ fun l : ℝ => 6 * (l - 1) :=
    contDiff_const.mul (contDiff_id.sub contDiff_const)
  refine paneSheet_paneArcs (.inr rfl)
    (((contDiff_bentSquare.comp hc).sub (contDiff_heightCutoff.comp hc)).differentiable
      (by simp)) (fun l => ?_) fun l _ => ?_
  · simp only [capCupLevelSquare, show 6 * (2 - l - 1) = -(6 * (l - 1)) by ring, bentSquare,
      heightCutoff, neg_sq]
  · simp [capCupLevelSquare]

/-- The picture of the death below the birth is the other parallels and the sheet of
`capCupFn`. -/
theorem hasPane_capCup_iff {S : Lasagna.Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))} :
    S.HasShape T.toSphere (planarShape 2 (twoPairComp (m := m) i i) (capCupCurve i j)) ↔
      HasPane T i S
        (planarShape 2 (fun a : Parallel m => a.1) fun a => straightCurve 2 (newParallel i j a))
        (paneFn j capCupFn) (turnedField j 0 (paneFn j capCupFn)) := by
  have e : capCupCurve (m := m) i j =
      Sum.elim (fun a => straightCurve 2 (newParallel i j a)) (paneArcs j 1) := by
    funext α; rcases α with _ | ⟨_ | _⟩ <;> rfl
  rw [twoPairComp_self, e, planarShape_sum_elim]
  exact hasShape_union_iff_hasPane paneSheet_capCupArcs

/-- The arcs of the circle of a birth and a death are the sheet of `circleFn`. -/
theorem paneSheet_circleArcs :
    let P := planarShape 2 (fun _ : Bool => i) (circleArcCurve j)
    Lasagna.Shape.carrier T.toSphere P = paneCarrier T i (paneFn j circleFn) ∧
      Lasagna.Shape.frames T.toSphere P = paneFrames T i (paneFn j circleFn) ∧
      Lasagna.Shape.normal T.toSphere P =
        paneNormal T i (paneFn j circleFn) fun _ => Lasagna.LevelSheet.normalVec := by
  rw [show circleArcCurve j = paneArcs j 0 by
    funext t; cases t <;> simp [circleArcCurve, paneArcs]]
  rw [show paneFn j circleFn =
    levelEquation (sqEquation j fun l => circleSquare (6 * (l - 1))) from rfl]
  refine paneSheet_paneArcs (.inl rfl)
    ((contDiff_circleSquare.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))).differentiable (by simp))
    (fun l => ?_) fun l hl => ?_
  · simp only [show 6 * (2 - l - 1) = -(6 * (l - 1)) by ring, circleSquare_neg]
  · rw [zero_add, show 6 * (l - 1) = -(6 * (1 - l)) by ring, circleSquare_neg,
      circleSquare_of_mem ⟨by linarith [hl.2], by linarith [hl.1]⟩,
      show 6 - 6 * (1 - l) = 6 * l by ring]

/-- The picture of the old parallels and the circle is these parallels and the sheet of
`circleFn`. -/
theorem hasPane_circle_iff {S : Lasagna.Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))} :
    S.HasShape T.toSphere
        (planarShape 2 (Sigma.fst (β := fun i => Fin (m i))) (circleRestCurve i j) ∪
          planarShape 2 (fun _ : Bool => i) (circleArcCurve j)) ↔
      HasPane T i S (planarShape 2 (Sigma.fst (β := fun i => Fin (m i))) (circleRestCurve i j))
        (paneFn j circleFn) (turnedField j 0 (paneFn j circleFn)) :=
  hasShape_union_iff_hasPane paneSheet_circleArcs

/-! ### The other parallels -/

/-- The places of other parallels are far beyond the pair. -/
theorem eight_le_abs_pairPlace {j k : ℕ} (hk : k < j ∨ j + 1 < k) :
    8 ≤ |pairPlace j (copyRadius k)| := by
  have hH := pairHalf_pos j
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [pairPlace, abs_div, abs_of_pos hH, le_div_iff₀ hH, abs_mul,
    abs_of_pos (show (0 : ℝ) < 6 by norm_num)]
  rcases hk with hk | hk
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have h : copyRadius k ≤ copyRadius i :=
      copyRadius_strictMono.monotone (by omega)
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have key : 8 * pairHalf (i + 1) ≤ 6 * (pairMiddle (i + 1) - copyRadius i) := by
      simp only [pairHalf, pairMiddle, copyRadius]
      push_cast
      field_simp
      nlinarith
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have h : copyRadius (j + 2) ≤ copyRadius k :=
      copyRadius_strictMono.monotone (by omega)
    have key : 8 * pairHalf j ≤ 6 * (copyRadius (j + 2) - pairMiddle j) := by
      simp only [pairHalf, pairMiddle, copyRadius]
      push_cast
      field_simp
      nlinarith
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- Curves in far places are off the points of the pane with places near the pair. -/
theorem paneMap_notMem_carrier {κ : Type} {comp : κ → Fin n} {c : κ → ℝ → ℝ × ℝ} {p : ℂ × ℂ}
    (hn : ‖p.1‖ ∈ Icc (1 : ℝ) (7 / 4)) (hz : |pairPlace j p.2.re| < 8)
    (hc : ∀ α, comp α = i → ∀ u ∈ Icc (0 : ℝ) 1, 6 * ((c α u).1 - 1) = paneHeight p.1 →
      8 ≤ |pairPlace j (c α u).2|) :
    paneMap T i p ∉ Lasagna.Shape.carrier T.toSphere (planarShape 2 comp c) := by
  obtain ⟨w, z⟩ := p
  rintro ⟨_, _, _, ⟨α, u, hu, r, -, e⟩, t, hp⟩
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, -⟩ := e
  obtain ⟨l, hl, t', rfl⟩ := exists_paneBase_eq (w := w) hn
  rw [paneMap_paneBase T i hl] at hp
  obtain ⟨hi, hr, hx, -⟩ := Lasagna.eq_of_shellMap_eq T.toSphere (levelRadius_pos 2 l)
    (by simp only [stripCurve, radialCurve]; exact levelRadius_pos 2 _) hp
  simp only [stripCurve, radialCurve, Pi.zero_apply, Complex.ofReal_zero, zero_mul,
    add_zero] at hr hx
  obtain rfl := (levelRadius_strictMono 2).injective hr
  rw [hx, Complex.ofReal_re] at hz
  exact absurd hz (not_lt.2 (hc α hi.symm u hu (by rw [paneHeight, paneLevel_paneBase hl])))

/-- The straight other parallels are off all places near the pair. -/
theorem paneMap_notMem_straightRest {p : ℂ × ℂ} (hn : ‖p.1‖ ∈ Icc (1 : ℝ) (7 / 4))
    (hz : |pairPlace j p.2.re| < 8) :
    paneMap T i p ∉ Lasagna.Shape.carrier T.toSphere
      (planarShape 2 (fun a : Parallel m => a.1) fun a => straightCurve 2 (newParallel i j a)) :=
  paneMap_notMem_carrier hn hz fun _ ha _ _ _ => eight_le_abs_pairPlace (newNumber_ne j ha)

/-- The straight other parallels are off the boxes. -/
theorem disjoint_straightRest (h : ℝ) :
    Disjoint (Lasagna.Shape.carrier T.toSphere
        (planarShape 2 (fun a : Parallel m => a.1) fun a => straightCurve 2 (newParallel i j a)))
      (paneMap T i '' paneBox j h) := by
  rw [Set.disjoint_right]
  rintro _ ⟨p, ⟨hn, -, hz⟩, rfl⟩
  exact paneMap_notMem_straightRest (Ioo_subset_Icc_self hn) hz

/-- The old parallels through a birth and a death are off the places near the pair at the heights
below `21/4`. -/
theorem paneMap_notMem_circleRest (hj : j ≤ m i) {p : ℂ × ℂ}
    (hn : ‖p.1‖ ∈ Icc (1 : ℝ) (7 / 4)) (hh : |paneHeight p.1| < 21 / 4)
    (hz : |pairPlace j p.2.re| < 8) :
    paneMap T i p ∉ Lasagna.Shape.carrier T.toSphere
      (planarShape 2 (Sigma.fst (β := fun i => Fin (m i))) (circleRestCurve i j)) := by
  refine paneMap_notMem_carrier hn hz fun a ha u _ hv => ?_
  rw [← hv] at hh
  simp only [circleRestCurve, graphCurve] at hh ⊢
  obtain ⟨h1, h2⟩ := abs_lt.1 hh
  rw [circleRest_path_eq hj a ⟨by linarith, by linarith⟩]
  exact eight_le_abs_pairPlace (newNumber_ne j ha)

/-- The old parallels through a birth and a death are off the box of the heights below `21/4`. -/
theorem disjoint_circleRest (hj : j ≤ m i) :
    Disjoint (Lasagna.Shape.carrier T.toSphere
        (planarShape 2 (Sigma.fst (β := fun i => Fin (m i))) (circleRestCurve i j)))
      (paneMap T i '' paneBox j (21 / 4)) := by
  rw [Set.disjoint_right]
  rintro _ ⟨p, ⟨hn, hh, hz⟩, rfl⟩
  exact paneMap_notMem_circleRest hj (Ioo_subset_Icc_self hn) hh hz

end FoamCat.KirbyColour

end
