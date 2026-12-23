/-
The branch set after the exchange in the balls consists of smooth curves.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.BallMap
import Canon.Lemmas.BranchedCover.ThreeFold.MoveCurves

/-!
# The branch set of a surgered covering

Outside the unit cores of the balls the new branch set is the old one, and it is completed by the
compact parts of the arcs `crossArc`.  In a ball an arc goes by the tube and the standard covering
to a regular curve: off the branch circles all differentials are bijective, and on them the turn
is extremal, so the depth moves and carries the point along the height.

## Main results

* `BranchedCover.crossArc_injective`, `BranchedCover.isProperMap_crossArc`.
* `BranchedCover.LiftedLink.Tubes.IsGoodRadius.isCompact_newBranch`,
  `BranchedCover.LiftedLink.Tubes.IsGoodRadius.isSmoothCurves_newBranch`.
-/

open Metric Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

namespace BranchedCover

/-- The signed depth of an arc. -/
def arcLevel (b : Bool) (l : ℝ) : ℝ := if b then arcDepth l else -arcDepth l

/-- An arc is the fold of a real diameter point at the turn and the signed depth. -/
theorem crossArc_eq (b : Bool) (l : ℝ) :
    crossArc b l = tubeFold (arcTurn l, (arcLevel b l : ℂ)) :=
  rfl

/-- An arc in the coordinates of the quotient. -/
theorem crossArc_eq_prod (b : Bool) (l : ℝ) :
    crossArc b l = (arcLevel b l, ((Real.cos (2 * Real.pi * arcTurn l) : ℝ) : ℂ)) := by
  rw [crossArc_eq]
  simp [tubeFold, Complex.ofReal_cos]

/-- The two arcs do not meet. -/
theorem crossArc_ne {b c : Bool} (h : b ≠ c) (l m : ℝ) : crossArc b l ≠ crossArc c m := by
  intro he
  have h1 := congrArg Prod.fst he
  rw [crossArc_eq_prod, crossArc_eq_prod] at h1
  cases b <;> cases c <;> simp [arcLevel] at h h1 <;>
    linarith [arcDepth_pos l, arcDepth_pos m]

/-- The turn stays in half a turn. -/
theorem arcTurn_mem_Icc (l : ℝ) : arcTurn l ∈ Icc (0 : ℝ) (1 / 2) := by
  unfold arcTurn
  constructor <;> linarith [Real.smoothTransition.nonneg l, Real.smoothTransition.le_one l]

/-- An arc is injective. -/
theorem crossArc_injective (b : Bool) : Injective (crossArc b) := by
  intro l m h
  rw [crossArc_eq_prod, crossArc_eq_prod, Prod.mk.injEq, Complex.ofReal_inj] at h
  obtain ⟨h1, h2⟩ := h
  have hd : arcDepth l = arcDepth m := by cases b <;> simpa [arcLevel] using h1
  have hsq : (l - m) * (l + m - 1) = 0 := by
    unfold arcDepth at hd
    linear_combination hd / 2
  rcases mul_eq_zero.1 hsq with h' | h'
  · linarith
  have hm : m = 1 - l := by linarith
  subst hm
  have hmem : ∀ x, 2 * Real.pi * arcTurn x ∈ Icc (0 : ℝ) Real.pi := fun x =>
    ⟨by have := (arcTurn_mem_Icc x).1; positivity,
      by nlinarith [(arcTurn_mem_Icc x).2, Real.pi_pos]⟩
  have he := mul_left_cancel₀ Real.two_pi_pos.ne'
    (Real.injOn_cos (hmem l) (hmem (1 - l)) h2)
  simp only [arcTurn, smoothTransition_one_sub] at he
  have hs : Real.smoothTransition l = 1 / 2 := by linarith
  have hl : l ∈ Icc (0 : ℝ) 1 := by
    constructor
    · by_contra hl
      rw [Real.smoothTransition.zero_of_nonpos (le_of_not_ge hl)] at hs
      norm_num at hs
    · by_contra hl
      rw [Real.smoothTransition.one_of_one_le (le_of_not_ge hl)] at hs
      norm_num at hs
  have hhalf : Real.smoothTransition (1 / 2) = 1 / 2 := by
    have := smoothTransition_one_sub (1 / 2)
    norm_num at this ⊢
    linarith
  have := strictMonoOn_smoothTransition.injOn hl ⟨by norm_num, by norm_num⟩ (hs.trans hhalf.symm)
  linarith

/-- An arc is continuous. -/
theorem continuous_crossArc (b : Bool) : Continuous (crossArc b) := by
  have h1 := contDiff_arcTurn.continuous
  have h2 := contDiff_arcDepth.continuous
  exact continuous_tubeFold.comp
    (h1.prodMk (Complex.continuous_ofReal.comp (by cases b <;> simp <;> fun_prop)))

/-- An arc is proper. -/
theorem isProperMap_crossArc (b : Bool) : IsProperMap (crossArc b) := by
  refine isProperMap_iff_tendsto_cocompact.2 ⟨continuous_crossArc b, ?_⟩
  rw [Filter.hasBasis_cocompact.tendsto_right_iff]
  intro K hK
  obtain ⟨r, hr⟩ := hK.isBounded.exists_norm_le
  filter_upwards [(isCompact_closedBall (1 / 2 : ℝ) (|r| + 1)).compl_mem_cocompact] with l hl hK'
  have hn := hr _ hK'
  have h1 : arcDepth l ≤ ‖crossArc b l‖ := by
    refine le_trans ?_ (norm_fst_le _)
    rw [crossArc_eq_prod]
    cases b <;> simp [arcLevel, abs_of_pos (arcDepth_pos l)]
  have h2 : |r| + 1 < |l - 1 / 2| := by simpa [Real.dist_eq] using hl
  have h3 : arcDepth l = 1 / 2 + 2 * |l - 1 / 2| ^ 2 := by rw [sq_abs]; rfl
  nlinarith [le_abs_self r, abs_nonneg r]

/-- A point of an arc is in the open unit tube exactly inside `(0, 1)`. -/
theorem crossArc_mem_image_iff (b : Bool) (l : ℝ) :
    crossArc b l ∈ tubeFold '' {p | ‖p.2‖ < 1} ↔ l ∈ Ioo (0 : ℝ) 1 := by
  have hn : ∀ p : ℝ × ℂ, tubeFold p = crossArc b l → ‖p.2‖ = arcDepth l := by
    intro p hp
    rw [← (tubeFold_eq_iff.1 hp).norm_eq]
    cases b <;> simp [abs_of_pos (arcDepth_pos l)]
  constructor
  · rintro ⟨p, hp, he⟩
    have h : arcDepth l < 1 := (hn p he) ▸ hp
    unfold arcDepth at h
    constructor <;> nlinarith
  · intro hl
    refine ⟨_, ?_, rfl⟩
    have h : arcDepth l < 1 := by unfold arcDepth; nlinarith [hl.1, hl.2]
    cases b <;> simpa [abs_of_pos (arcDepth_pos l)] using h

/-- Outside the open interval an arc runs on the lines. -/
theorem crossArc_snd_of_notMem (b : Bool) {l : ℝ} (hl : l ∉ Ioo (0 : ℝ) 1) :
    (crossArc b l).2 = 1 ∨ (crossArc b l).2 = -1 := by
  rw [crossArc_eq_prod]
  rcases le_or_gt l 0 with h | h
  · left
    simp [arcTurn, Real.smoothTransition.zero_of_nonpos h]
  · right
    have h1 : 1 ≤ l := le_of_not_gt fun h1 => hl ⟨h, h1⟩
    simp [arcTurn, Real.smoothTransition.one_of_one_le h1,
      show 2 * (Real.pi : ℂ) * 2⁻¹ = Real.pi by ring]

/-- Outside the open unit tube the lines are covered by the arcs. -/
theorem exists_crossArc_eq {w : ℝ × ℂ} (hw : w.2 = 1 ∨ w.2 = -1)
    (hC : w ∉ tubeFold '' {p | ‖p.2‖ < 1}) : ∃ b l, crossArc b l = w := by
  obtain ⟨d, hd⟩ : ∃ d : Bool, tubeFold ((if d then 0 else 1 / 2 : ℝ), (w.1 : ℂ)) = w := by
    rcases hw with h | h
    · exact ⟨true, Prod.ext (by simp [tubeFold]) (by simp [tubeFold, h])⟩
    · exact ⟨false, Prod.ext (by simp [tubeFold])
        (by simp [tubeFold, h, show 2 * (Real.pi : ℂ) * 2⁻¹ = Real.pi by ring])⟩
  have ha : 1 ≤ |w.1| := le_of_not_gt fun h => hC ⟨_, by simpa using h, hd⟩
  set e := Real.sqrt ((|w.1| - 1 / 2) / 2)
  have he : e ^ 2 = (|w.1| - 1 / 2) / 2 := Real.sq_sqrt (by linarith)
  have he2 : 1 / 2 ≤ e := Real.le_sqrt_of_sq_le (by linarith)
  set l := if d then 1 / 2 - e else 1 / 2 + e
  have hdepth : arcDepth l = |w.1| := by
    cases d <;> simp only [l, arcDepth, if_true, if_false, Bool.false_eq_true] <;>
      linear_combination 2 * he
  have hturn : arcTurn l = if d then 0 else 1 / 2 := by
    cases d <;> simp only [l, arcTurn, if_true, if_false, Bool.false_eq_true]
    · rw [Real.smoothTransition.one_of_one_le (by linarith)]
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
      norm_num
  refine ⟨decide (0 ≤ w.1), l, ?_⟩
  rw [crossArc, hdepth, hturn]
  rcases le_or_gt 0 w.1 with h | h
  · simpa [h, abs_of_nonneg h] using hd
  · simpa [not_le.2 h, abs_of_neg h] using hd

namespace LiftedLink

variable {L : LiftedLink} (T : L.Tubes)

/-- Along the disc the differential of the tube is given by the two fields. -/
theorem Tubes.fderiv_map_disc (i : Fin L.numComponents) (p : ℝ × ℂ) (w : ℂ) :
    fderiv ℝ (T.map i) p ((0 : ℝ), w) = w.re • T.first i p.1 + w.im • T.second i p.1 := by
  have hline : HasDerivAt (fun s : ℝ => p + s • (((0 : ℝ), w) : ℝ × ℂ)) ((0 : ℝ), w) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (((0 : ℝ), w) : ℝ × ℂ)).const_add p
  have h1 := ((T.contDiff_map i).differentiable (by simp)
    (p + (0 : ℝ) • (((0 : ℝ), w) : ℝ × ℂ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  rw [zero_smul, add_zero] at h1
  have h2 : HasDerivAt (fun s : ℝ => T.map i (p + s • (((0 : ℝ), w) : ℝ × ℂ)))
      (w.re • T.first i p.1 + w.im • T.second i p.1) 0 := by
    have e : (fun s : ℝ => T.map i (p + s • (((0 : ℝ), w) : ℝ × ℂ))) = fun s =>
        T.map i p + s • (w.re • T.first i p.1 + w.im • T.second i p.1) := by
      funext s
      simp only [Tubes.map, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, mul_zero,
        add_zero, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
        add_smul, mul_smul, smul_add]
      abel
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (w.re • T.first i p.1 + w.im • T.second i p.1)).const_add (T.map i p)
  exact h1.unique h2

/-- At a fixed parameter the first field is vertical and not zero. -/
theorem Tubes.first_snd_ne_zero (i : Fin L.numComponents) {t : ℝ} (ht : t = 0 ∨ t = 1 / 2) :
    (T.first i t).2 ≠ 0 := by
  have h1 : T.first i (-t) = T.first i t := by
    rcases ht with rfl | rfl
    · rw [neg_zero]
    · rw [← T.periodic_first i]; norm_num
  rw [T.first_neg] at h1
  have h2 : (T.first i t).1 = 0 := by
    have := congrArg Prod.fst h1
    simp only [reflectVec] at this
    linear_combination -this / 2
  intro h3
  exact (T.independent i t).ne_zero 1 (by simpa using Prod.ext h2 h3)

/-- An arc in the ball, in the axis coordinates. -/
def Tubes.arcCoord (ρ : ℝ) (n : Fin L.numComponents → ℤ) (i : Fin L.numComponents) (b : Bool)
    (l : ℝ) : ℂ × ℝ :=
  (2 * Complex.cos (3 * (T.map i (squeezeShear ρ (n i) (arcTurn l, (arcLevel b l : ℂ)))).1),
    (T.map i (squeezeShear ρ (n i) (arcTurn l, (arcLevel b l : ℂ)))).2)

variable {T} {ρ : ℝ} {n : Fin L.numComponents → ℤ} {i : Fin L.numComponents}

/-- An arc in the ball. -/
theorem Tubes.ballMap_crossArc (b : Bool) (l : ℝ) :
    T.ballMap ρ n i (crossArc b l) = axisPoint (T.arcCoord ρ n i b l) := by
  rw [crossArc_eq, Tubes.ballMap_tubeFold, Tubes.sphereTube_eq, cubicCover_cosPoint]
  rfl

/-- The squeezed and turned arc upstairs is smooth. -/
theorem contDiff_squeezeShear_arc (ρ : ℝ) (m : ℤ) (b : Bool) :
    ContDiff ℝ ∞ fun l => squeezeShear ρ m (arcTurn l, (arcLevel b l : ℂ)) := by
  have h1 := contDiff_arcTurn
  have h2 : ContDiff ℝ ∞ (arcLevel b) := by
    cases b
    · exact contDiff_arcDepth.neg
    · exact contDiff_arcDepth
  refine h1.prodMk ((ContDiff.mul (Complex.ofRealCLM.contDiff.comp
    (contDiff_const.div ?_ fun l => by positivity))
      (Complex.ofRealCLM.contDiff.comp h2)).mul ?_)
  · exact (contDiff_const.add ((Complex.ofRealCLM.contDiff.comp h2).norm_sq ℝ)).sqrt
      fun l => by positivity
  · exact (Complex.contDiff_exp (𝕜 := ℝ)).comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul h1)).mul contDiff_const)

/-- An arc in the axis coordinates is smooth. -/
theorem Tubes.contDiff_arcCoord (b : Bool) : ContDiff ℝ ∞ (T.arcCoord ρ n i b) := by
  have h := (T.contDiff_map i).comp (contDiff_squeezeShear_arc ρ (n i) b)
  exact (contDiff_const.mul (((Complex.contDiff_cos (n := ∞)).restrict_scalars ℝ).comp
    (contDiff_const.mul h.fst))).prodMk h.snd

/-- An arc in the axis coordinates is regular. -/
theorem Tubes.IsGoodRadius.deriv_arcCoord_ne_zero (hg : T.IsGoodRadius ρ) (b : Bool) (l : ℝ) :
    deriv (T.arcCoord ρ n i b) l ≠ 0 := by
  set c : ℝ → ℝ × ℂ := fun l => squeezeShear ρ (n i) (arcTurn l, (arcLevel b l : ℂ))
  have hc := ((contDiff_squeezeShear_arc ρ (n i) b).differentiable (by simp) l).hasDerivAt
  set v := deriv c l
  set D := fderiv ℝ (T.map i) (c l)
  have hnorm := norm_squeezeShear_lt hg.pos (n i) (arcTurn l, (arcLevel b l : ℂ))
  have hDb : Bijective D := hg.deriv_bijective i _ hnorm.le
  have hQ : HasDerivAt (fun l => T.map i (c l)) (D v) l :=
    ((T.contDiff_map i).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt l hc
  have hQ1 : HasDerivAt (fun l => (T.map i (c l)).1) (D v).1 l :=
    (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt l hQ
  have hQ2 : HasDerivAt (fun l => (T.map i (c l)).2) (D v).2 l :=
    (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt l hQ
  have hF : HasDerivAt (T.arcCoord ρ n i b)
      (2 * (-Complex.sin (3 * (T.map i (c l)).1) * (3 * (D v).1)), (D v).2) l :=
    (((Complex.hasDerivAt_cos _).comp l (hQ1.const_mul 3)).const_mul 2).prodMk hQ2
  rw [hF.deriv]
  -- the first coordinate of the velocity upstairs
  have hv1 : v.1 = deriv arcTurn l :=
    ((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt l hc).deriv.symm
  -- where the turn is at rest
  have hrest : deriv arcTurn l = 0 → v.2 =
      ((ρ / Real.sqrt (1 + arcLevel b l ^ 2) ^ 3 * deriv (arcLevel b) l : ℝ) : ℂ) *
        Complex.exp ((2 * Real.pi * n i * arcTurn l : ℝ) * Complex.I) := by
    intro h0
    have ht : HasDerivAt arcTurn 0 l :=
      h0 ▸ (contDiff_arcTurn.differentiable (by simp) l).hasDerivAt
    have ha : HasDerivAt (arcLevel b) (deriv (arcLevel b) l) l := by
      refine (ContDiff.differentiable (n := ∞) ?_ (by simp) l).hasDerivAt
      cases b
      · exact contDiff_arcDepth.neg
      · exact contDiff_arcDepth
    have hpos : 0 < 1 + arcLevel b l ^ 2 := by positivity
    have hs := Real.sqrt_pos.2 hpos
    have hg' : HasDerivAt (fun l => ρ / Real.sqrt (1 + arcLevel b l ^ 2) * arcLevel b l)
        (ρ / Real.sqrt (1 + arcLevel b l ^ 2) ^ 3 * deriv (arcLevel b) l) l := by
      refine (((hasDerivAt_const l ρ).div (((ha.pow 2).const_add 1).sqrt hpos.ne') hs.ne').mul
        ha).congr_deriv ?_
      have hsq := Real.sq_sqrt hpos.le
      simp only [Pi.pow_apply, Pi.div_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
        zero_mul, zero_sub]
      field_simp
      linear_combination ρ * deriv (arcLevel b) l * hsq
    have he : HasDerivAt
        (fun l => Complex.exp ((2 * Real.pi * n i * arcTurn l : ℝ) * Complex.I)) 0 l := by
      simpa using (((ht.const_mul (2 * Real.pi * n i)).ofReal_comp).mul_const Complex.I).cexp
    have hz := (hg'.ofReal_comp).mul he
    rw [mul_zero, add_zero] at hz
    have hsnd : HasDerivAt (fun l => (c l).2) v.2 l :=
      (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt l hc
    refine hsnd.unique (hz.congr_of_eventuallyEq (.of_forall fun l => ?_))
    simp [c, squeezeShear, Complex.norm_real, sq_abs]
  have hlevel : deriv arcTurn l = 0 → deriv (arcLevel b) l ≠ 0 := fun h0 => by
    have := (deriv_arcTurn_ne_zero_or l).resolve_left (fun h => h h0)
    cases b
    · rw [show arcLevel false = fun x => -arcDepth x from rfl, deriv.fun_neg]
      exact neg_ne_zero.2 this
    · rw [show arcLevel true = arcDepth from rfl]
      exact this
  have hv0 : v ≠ 0 := by
    intro h
    have h0 : deriv arcTurn l = 0 := by rw [← hv1, h]; rfl
    have h2 := hrest h0
    rw [h, Prod.snd_zero, eq_comm, mul_eq_zero, Complex.ofReal_eq_zero] at h2
    rcases h2 with h2 | h2
    · exact mul_ne_zero (div_ne_zero hg.pos.ne' (by positivity)) (hlevel h0) h2
    · exact Complex.exp_ne_zero _ h2
  intro hzero
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hzero
  simp only [Prod.fst_zero, Prod.snd_zero] at e1 e2
  by_cases hsin : Complex.sin (3 * (T.map i (c l)).1) = 0
  · -- on a branch circle
    have hbr : cubicCover (cosPoint (T.map i (c l))) ∈ cubicBranch := by
      refine cubicCover_cosPoint_mem_cubicBranch_iff.2 ?_
      have := Complex.sin_sq_add_cos_sq (3 * (T.map i (c l)).1)
      rw [hsin, zero_pow two_ne_zero, zero_add] at this
      exact sq_eq_one_iff.1 this
    obtain ⟨him, k, hk⟩ := (hg.mem_branch_iff i _ hnorm.le).1 hbr
    have hk' : 2 * arcTurn l = k := hk
    have hmem := arcTurn_mem_Icc l
    have hend : arcTurn l = 0 ∨ arcTurn l = 1 / 2 := by
      have h1 : (k : ℝ) < 2 := by linarith [hmem.2]
      have h2 : (-1 : ℝ) < k := by linarith [hmem.1]
      norm_cast at h1 h2
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · exact .inl (by simpa using hk')
      · exact .inr (by push_cast at hk'; linarith)
    have h0 : deriv arcTurn l = 0 := by
      rcases hend with h | h
      · exact IsLocalMin.deriv_eq_zero (.of_forall fun x => h.trans_le (arcTurn_mem_Icc x).1)
      · exact IsLocalMax.deriv_eq_zero
          (.of_forall fun x => (arcTurn_mem_Icc x).2.trans_eq h.symm)
    have hv2 := hrest h0
    have hexp : Complex.exp ((2 * Real.pi * n i * arcTurn l : ℝ) * Complex.I) =
        ((Real.cos (2 * Real.pi * n i * arcTurn l) : ℝ) : ℂ) := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        show Real.sin (2 * Real.pi * n i * arcTurn l) = 0 by
          rw [show 2 * Real.pi * n i * arcTurn l = ((n i * k : ℤ) : ℝ) * Real.pi by
            push_cast; linear_combination Real.pi * n i * hk']
          exact Real.sin_int_mul_pi _]
      simp
    rw [hexp, ← Complex.ofReal_mul] at hv2
    have hv : v = ((0 : ℝ), v.2) := Prod.ext (hv1.trans h0) rfl
    rw [hv, T.fderiv_map_disc, Prod.snd_add, Prod.smul_snd, Prod.smul_snd, hv2,
      Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero, smul_eq_mul, mul_eq_zero] at e2
    refine e2.elim (fun h => hv0 ?_) (T.first_snd_ne_zero i hend)
    rw [hv, hv2, h]
    rfl
  · refine hv0 (hDb.1 ?_)
    rw [_root_.map_zero]
    refine Prod.ext ?_ e2
    have h3 : Complex.sin (3 * (T.map i (c l)).1) * (D v).1 = 0 := by
      linear_combination -e1 / 6
    exact (mul_eq_zero.1 h3).resolve_left hsin

/-- An arc in a ball as a curve in the sphere: smooth and regular. -/
theorem Tubes.IsGoodRadius.mfderiv_ballMap_crossArc (hg : T.IsGoodRadius ρ) (b : Bool) (a : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun s => T.ballMap ρ n i (crossArc b (a + s))) ∧
      ∀ s, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => T.ballMap ρ n i (crossArc b (a + s))) s ≠ 0 := by
  set F : ℝ → ℂ × ℝ := fun s => T.arcCoord ρ n i b (a + s)
  have hF : ContDiff ℝ ∞ F :=
    (Tubes.contDiff_arcCoord b).comp (contDiff_const.add contDiff_id)
  suffices H : ∀ f, f = axisPoint ∘ F → ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ f ∧
      ∀ s, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f s ≠ 0 from
    H _ (funext fun s => Tubes.ballMap_crossArc b (a + s))
  rintro f rfl
  refine ⟨contMDiff_axisPoint.comp hF.contMDiff, fun s h => ?_⟩
  have hcomp := mfderiv_comp_apply (I' := 𝓘(ℝ, ℂ × ℝ)) (f := F) (g := axisPoint) s
    (contMDiff_axisPoint.mdifferentiableAt (by simp))
    (hF.differentiable (by simp) s).mdifferentiableAt (1 : ℝ)
  rw [h] at hcomp
  have hne : fderiv ℝ F s 1 ≠ 0 := by
    rw [fderiv_apply_one_eq_deriv, deriv_comp_const_add]
    exact hg.deriv_arcCoord_ne_zero b _
  have h2 := ((isLocalDiffeomorph_axisPoint (F s)).mfderivToContinuousLinearEquiv
    (by simp)).injective
  refine hne ?_
  rw [mfderiv_eq_fderiv] at hcomp
  exact h2 (hcomp.symm.trans (_root_.map_zero _).symm)

/-- In a ball the new branch set is the two arcs. -/
theorem Tubes.IsGoodRadius.ballMap_mem_newBranch_iff (hg : T.IsGoodRadius ρ) (w : ℝ × ℂ) :
    T.ballMap ρ n i w ∈ T.newBranch ρ n ↔ w ∈ range (crossArc true) ∪ range (crossArc false) := by
  rw [← image_crossHomeomorph_lines]
  constructor
  · rintro (⟨-, h⟩ | h)
    · exact absurd (mem_iUnion.2 ⟨i, mem_range_self w⟩) h
    · obtain ⟨j, v, hv, he⟩ := mem_iUnion.1 h
      obtain ⟨rfl, rfl⟩ := hg.ballMap_eq_imp he
      exact hv
  · exact fun h => .inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ h⟩)

/-- The new branch set is the old one less the open unit tubes, with the compact arcs. -/
theorem Tubes.IsGoodRadius.newBranch_eq (hg : T.IsGoodRadius ρ) :
    T.newBranch ρ n = (cubicBranch \ ⋃ i, T.ballMap ρ n i '' (tubeFold '' {p | ‖p.2‖ < 1})) ∪
      ⋃ i, ⋃ b : Bool, T.ballMap ρ n i '' (crossArc b '' Icc 0 1) := by
  have hsplit : ∀ y, y ∈ (cubicBranch \ ⋃ i, T.ballMap ρ n i '' (tubeFold '' {p | ‖p.2‖ < 1})) ∪
      ⋃ i, ⋃ b : Bool, T.ballMap ρ n i '' (crossArc b '' Icc 0 1) ↔
        (y ∈ cubicBranch ∧ y ∉ ⋃ i, T.ballMap ρ n i '' (tubeFold '' {p | ‖p.2‖ < 1})) ∨
          ∃ i b, ∃ l ∈ Icc (0 : ℝ) 1, T.ballMap ρ n i (crossArc b l) = y := fun y => by
    simp [mem_union]
  ext y
  rw [hsplit]
  by_cases hy : y ∈ ⋃ i, range (T.ballMap ρ n i)
  · obtain ⟨i, w, rfl⟩ := mem_iUnion.1 hy
    rw [hg.ballMap_mem_newBranch_iff, hg.ballMap_mem_cubicBranch_iff]
    have hcore : T.ballMap ρ n i w ∈ ⋃ j, T.ballMap ρ n j '' (tubeFold '' {p | ‖p.2‖ < 1}) ↔
        w ∈ tubeFold '' {p | ‖p.2‖ < 1} := by
      refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, mem_image_of_mem _ h⟩⟩
      obtain ⟨j, v, hv, he⟩ := mem_iUnion.1 h
      obtain ⟨-, rfl⟩ := hg.ballMap_eq_imp he
      exact hv
    constructor
    · intro h
      obtain ⟨b, l, rfl⟩ : ∃ b l, crossArc b l = w := by
        rcases h with ⟨l, rfl⟩ | ⟨l, rfl⟩
        exacts [⟨_, l, rfl⟩, ⟨_, l, rfl⟩]
      by_cases hl : l ∈ Icc (0 : ℝ) 1
      · exact .inr ⟨i, b, l, hl, rfl⟩
      · have hl' : l ∉ Ioo (0 : ℝ) 1 := fun h => hl (Ioo_subset_Icc_self h)
        refine .inl ⟨crossArc_snd_of_notMem b hl', ?_⟩
        rw [hcore, crossArc_mem_image_iff]
        exact hl'
    · rintro (⟨h1, h2⟩ | ⟨j, b, l, -, he⟩)
      · obtain ⟨b, l, rfl⟩ := exists_crossArc_eq h1 (mt hcore.2 h2)
        cases b
        exacts [.inr (mem_range_self l), .inl (mem_range_self l)]
      · obtain ⟨-, rfl⟩ := hg.ballMap_eq_imp he
        cases b
        exacts [.inr (mem_range_self l), .inl (mem_range_self l)]
  · constructor
    · rintro (⟨h, -⟩ | h)
      · refine .inl ⟨h, fun h' => hy ?_⟩
        exact iUnion_mono (fun i => image_subset_range _ _) h'
      · exact absurd (iUnion_mono (fun i => image_subset_range _ _) h) hy
    · rintro (⟨h, -⟩ | ⟨i, b, l, -, rfl⟩)
      · exact .inl ⟨h, hy⟩
      · exact absurd (mem_iUnion.2 ⟨i, mem_range_self _⟩) hy

/-- The new branch set is compact. -/
theorem Tubes.IsGoodRadius.isCompact_newBranch (hg : T.IsGoodRadius ρ) :
    IsCompact (T.newBranch ρ n) := by
  rw [hg.newBranch_eq]
  refine (isCompact_cubicBranch.diff (isOpen_iUnion fun i => ?_)).union
    (isCompact_iUnion fun i => isCompact_iUnion fun b =>
      (isCompact_Icc.image (continuous_crossArc b)).image (T.continuous_ballMap ρ n i))
  exact hg.isOpenEmbedding_ballMap.isOpenMap _
    (isOpenMap_tubeFold _ (isOpen_lt continuous_snd.norm continuous_const))

/-- The new branch set consists of smooth curves. -/
theorem Tubes.IsGoodRadius.isSmoothCurves_newBranch (hg : T.IsGoodRadius ρ) :
    IsSmoothCurves (𝓡 3) (T.newBranch ρ n) where
  isCompact := hg.isCompact_newBranch
  exists_arc := by
    intro y hy
    by_cases hA : y ∈ ⋃ i, range (T.ballMap ρ n i)
    · -- in a ball
      obtain ⟨i, w, rfl⟩ := mem_iUnion.1 hA
      obtain ⟨b, a, rfl⟩ : ∃ b a, crossArc b a = w := by
        rcases (hg.ballMap_mem_newBranch_iff w).1 hy with ⟨l, rfl⟩ | ⟨l, rfl⟩
        exacts [⟨_, l, rfl⟩, ⟨_, l, rfl⟩]
      set W : Set (ℝ × ℂ) := (range (crossArc !b) ∪ crossArc b '' (Ioo (a - 1) (a + 1))ᶜ)ᶜ
      have hW : IsOpen W := ((isProperMap_crossArc _).isClosedMap.isClosed_range.union
        ((isProperMap_crossArc b).isClosedMap _ isOpen_Ioo.isClosed_compl)).isOpen_compl
      have hmemW : ∀ l ∈ Ioo (a - 1) (a + 1), crossArc b l ∈ W := by
        rintro l hl (⟨m, hm⟩ | ⟨m, hm, he⟩)
        · exact crossArc_ne (by simp) m l hm
        · exact hm (crossArc_injective b he ▸ hl)
      obtain ⟨hsmooth, hreg⟩ := hg.mfderiv_ballMap_crossArc (n := n) (i := i) b a
      refine ⟨T.ballMap ρ n i '' W, _, hg.isOpenEmbedding_ballMap.isOpenMap _ hW,
        mem_image_of_mem _ (hmemW a ⟨by linarith, by linarith⟩), hsmooth, fun s _ => hreg s,
        fun s _ t _ h => ?_, ?_⟩
      · exact add_left_cancel (crossArc_injective b (hg.ballMap_eq_imp h).2)
      · refine Subset.antisymm ?_ ?_
        · rintro _ ⟨s, hs, rfl⟩
          refine ⟨(hg.ballMap_mem_newBranch_iff _).2 ?_,
            mem_image_of_mem _ (hmemW _ ⟨by linarith [hs.1], by linarith [hs.2]⟩)⟩
          cases b
          exacts [.inr (mem_range_self _), .inl (mem_range_self _)]
        · rintro _ ⟨hN, v, hv, rfl⟩
          obtain ⟨c, l, rfl⟩ : ∃ c l, crossArc c l = v := by
            rcases (hg.ballMap_mem_newBranch_iff v).1 hN with ⟨l, rfl⟩ | ⟨l, rfl⟩
            exacts [⟨_, l, rfl⟩, ⟨_, l, rfl⟩]
          obtain rfl : c = b := by
            by_contra h
            have hc : c = !b := by cases b <;> cases c <;> simp_all
            subst hc
            exact hv (.inl (mem_range_self l))
          have hl : l ∈ Ioo (a - 1) (a + 1) := by_contra fun h => hv (.inr ⟨l, h, rfl⟩)
          exact ⟨l - a, ⟨by linarith [hl.1], by linarith [hl.2]⟩, by simp⟩
    · -- away from the balls
      set C := ⋃ i, T.ballMap ρ n i '' (tubeFold '' (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1))
      have hC : IsClosed C := (isCompact_iUnion fun i =>
        ((isCompact_Icc.prod (isCompact_closedBall _ _)).image continuous_tubeFold).image
          (T.continuous_ballMap ρ n i)).isClosed
      have hyC : y ∉ C := fun h => hA (iUnion_mono (fun i => image_subset_range _ _) h)
      have hcore : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 →
          tubeFold p ∈ tubeFold '' (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1) := fun p hp =>
        ⟨(Int.fract p.1, p.2), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, by simpa using hp⟩,
          tubeFold_eq_iff.2 (.inl ⟨rfl, ⌊p.1⌋, (Int.fract_add_floor p.1).symm⟩)⟩
      have hout : ∀ z ∉ C, z ∈ T.newBranch ρ n ↔ z ∈ cubicBranch := by
        intro z hz
        have h1 : z ∉ ⋃ i, T.ballMap ρ n i '' (tubeFold '' {p | ‖p.2‖ < 1}) := by
          intro h
          obtain ⟨i, _, ⟨p, hp, rfl⟩, rfl⟩ := mem_iUnion.1 h
          exact hz (mem_iUnion.2 ⟨i, mem_image_of_mem _ (hcore p (le_of_lt hp))⟩)
        have h2 : z ∉ ⋃ i, ⋃ b : Bool, T.ballMap ρ n i '' (crossArc b '' Icc 0 1) := by
          intro h
          obtain ⟨i, h⟩ := mem_iUnion.1 h
          obtain ⟨b, _, ⟨l, hl, rfl⟩, rfl⟩ := mem_iUnion.1 h
          refine hz (mem_iUnion.2 ⟨i, mem_image_of_mem _ (hcore _ ?_)⟩)
          cases b <;> simpa [abs_of_pos (arcDepth_pos l)] using (arcDepth_le_one_iff l).2 hl
        rw [hg.newBranch_eq]
        simp [h1, h2]
      obtain ⟨U, γ, hU, hyU, hUV, hγ, hne, hinj, him⟩ :=
        isSmoothCurves_cubicBranch.exists_arc_subset ((hout y hyC).1 hy) hC.isOpen_compl hyC
      refine ⟨U, γ, hU, hyU, hγ, hne, hinj, him.trans (ext fun z => ?_)⟩
      exact ⟨fun h => ⟨(hout z (hUV h.2)).2 h.1, h.2⟩, fun h => ⟨(hout z (hUV h.2)).1 h.1, h.2⟩⟩

end LiftedLink

end BranchedCover
