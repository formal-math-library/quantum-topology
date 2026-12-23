/-
A line across which the manifold extends can be twisted in a filling.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.FillingSurgery
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LineTurn
import Canon.Lemmas.Knot.CircleFields

/-!
# Twisting a line

Rotating space round a line, by more and more turns while the height passes the slab, is a germ
for the straight tangle once the boundary of a thin tube round the line is left out.  When the
embedding of space off the lines extends across the line, this rotation also moves the manifold
outside a compact part, so it changes the germ of a filling without changing the filling.

## Main definitions and results

* `FiniteTypeFoundations.Slots.lineRotation`, `lineTwist`: the rotation, and its part in the tube.
* `FiniteTypeFoundations.Slots.IsFilling.exists_twist`: the change of the germ.
-/

open Set Filter Topology Metric TopManifold
open FiniteTypeFoundations.LocalDegree
open Canon (SlabTangle)
open Canon.SlabTangle (straight)
open Knot.CircleField (re_exp im_exp)
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.Slots

variable {g f m : ℕ} {ρ : ℝ} {i : Fin m} {n : ℤ} {v : Space}

/-- Space rotated round the line `i` by `n` turns between the heights `0` and `1`. -/
def lineRotation (i : Fin m) (n : ℤ) (v : Space) : Space :=
  (straight m 0).toFun i (v 2) + planeVec
    (Complex.exp (((n : ℝ) * (2 * Real.pi * Real.smoothTransition (v 2)) : ℝ) * Complex.I) *
      lineCoord i v)

/-- The rotation round a line within a tube round it, the identity outside. -/
def lineTwist (ρ : ℝ) (i : Fin m) (n : ℤ) (v : Space) : Space :=
  if ‖lineCoord i v‖ < ρ then lineRotation i n v else v

/-- A point is where its height and its place beside a line put it. -/
theorem straight_add_planeVec (i : Fin m) (v : Space) :
    (straight m 0).toFun i (v 2) + planeVec (lineCoord i v) = v := by
  ext l
  fin_cases l <;> simp [planeVec, lineCoord]

@[simp] theorem lineRotation_two (i : Fin m) (n : ℤ) (v : Space) : lineRotation i n v 2 = v 2 := by
  simp [lineRotation, planeVec]

theorem lineCoord_lineRotation (i : Fin m) (n : ℤ) (v : Space) :
    lineCoord i (lineRotation i n v) =
      Complex.exp (((n : ℝ) * (2 * Real.pi * Real.smoothTransition (v 2)) : ℝ) * Complex.I) *
        lineCoord i v :=
  lineCoord_beside i _ _

theorem norm_lineCoord_lineRotation (i : Fin m) (n : ℤ) (v : Space) :
    ‖lineCoord i (lineRotation i n v)‖ = ‖lineCoord i v‖ := by
  rw [lineCoord_lineRotation, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The rotation fixes what is outside the slab, and the line. -/
theorem lineRotation_eq_self (h : v 2 ∉ Ioo (0 : ℝ) 1 ∨ lineCoord i v = 0) :
    lineRotation i n v = v := by
  refine Eq.trans (congrArg (fun w => (straight m 0).toFun i (v 2) + planeVec w) ?_)
    (straight_add_planeVec i v)
  rcases h with h | h
  · suffices Complex.exp
        (((n : ℝ) * (2 * Real.pi * Real.smoothTransition (v 2)) : ℝ) * Complex.I) = 1 by
      rw [this, one_mul]
    rcases not_and_or.1 h with h | h
    · simp [Real.smoothTransition.zero_of_nonpos (not_lt.1 h)]
    · rw [Real.smoothTransition.one_of_one_le (not_lt.1 h)]
      simpa [mul_assoc] using Complex.exp_int_mul_two_pi_mul_I n
  · rw [h, mul_zero]

theorem lineRotation_neg_apply (i : Fin m) (n : ℤ) (v : Space) :
    lineRotation i (-n) (lineRotation i n v) = v := by
  show (straight m 0).toFun i (lineRotation i n v 2) + planeVec _ = _
  rw [lineCoord_lineRotation, ← mul_assoc, ← Complex.exp_add, lineRotation_two]
  refine Eq.trans ?_ (straight_add_planeVec i v)
  congr 2
  rw [show ((((-n : ℤ) : ℝ) * (2 * Real.pi * Real.smoothTransition (v 2)) : ℝ) : ℂ) * Complex.I +
    (((n : ℝ) * (2 * Real.pi * Real.smoothTransition (v 2)) : ℝ) : ℂ) * Complex.I = 0 by
      push_cast; ring, Complex.exp_zero, one_mul]

theorem contDiff_lineRotation (i : Fin m) (n : ℤ) : ContDiff ℝ ∞ (lineRotation i n) := by
  have h2 : ContDiff ℝ ∞ fun v : Space => v 2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have hc : ContDiff ℝ ∞ (lineCoord i) := by
    have : lineCoord i = fun x : Space =>
        Complex.ofRealCLM (x 0 - ((i : ℝ) + 1)) + Complex.ofRealCLM (x 1) * Complex.I := by
      funext x
      apply Complex.ext <;> simp [lineCoord]
    rw [this]
    exact (Complex.ofRealCLM.contDiff.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.sub contDiff_const)).add
        ((Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff).mul
          contDiff_const)
  have hp : ContDiff ℝ ∞ planeVec := by
    refine contDiff_euclidean.2 fun k => ?_
    fin_cases k
    · exact Complex.reCLM.contDiff
    · exact Complex.imCLM.contDiff
    · exact contDiff_const
  refine (((straight m 0).smooth i).comp h2).add (hp.comp (ContDiff.mul ?_ hc))
  exact (((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp h2)))).mul contDiff_const)).cexp

/-- The rotation keeps the orientation. -/
theorem det_fderiv_lineRotation_pos (i : Fin m) (n : ℤ) (v : Space) :
    0 < (fderiv ℝ (lineRotation i n) v).det := by
  have hd : ∀ k x, DifferentiableAt ℝ (lineRotation i k) x := fun k x =>
    (contDiff_lineRotation i k).differentiable (by simp) x
  have hne : ∀ x, (fderiv ℝ (lineRotation i n) x).det ≠ 0 := fun x h0 => by
    have e := fderiv_comp x (hd (-n) _) (hd n x)
    rw [show lineRotation i (-n) ∘ lineRotation i n = id from
      funext (lineRotation_neg_apply i n), fderiv_id] at e
    have e' := congrArg ContinuousLinearMap.det e
    simp [ContinuousLinearMap.det] at e'
    exact absurd e' (by simp [ContinuousLinearMap.det] at h0; simp [h0])
  have h0 : 0 < (fderiv ℝ (lineRotation i n) (!₂[0, 0, -1] : Space)).det := by
    rw [Filter.EventuallyEq.fderiv_eq (f₁ := lineRotation i n) (f := id) (eventually_of_mem
      ((isOpen_Iio.preimage (PiLp.continuous_apply 2 _ (2 : Fin 3))).mem_nhds
        (show (!₂[0, 0, -1] : Space) ∈ (fun x : Space => x 2) ⁻¹' Iio 0 by simp))
      fun x hx => lineRotation_eq_self (.inl fun h => lt_asymm h.1 hx)), fderiv_id]
    simp [ContinuousLinearMap.det]
  by_contra hn
  have hc : ContinuousOn (fun x => (fderiv ℝ (lineRotation i n) x).det) univ :=
    (ContinuousLinearMap.continuous_det.comp
      ((contDiff_lineRotation i n).continuous_fderiv (by simp))).continuousOn
  obtain ⟨x, -, hx⟩ := isPreconnected_univ.intermediate_value (mem_univ v) (mem_univ _) hc
    ⟨not_lt.1 hn, h0.le⟩
  exact hne x hx

theorem norm_lineCoord_lineTwist (ρ : ℝ) (i : Fin m) (n : ℤ) (v : Space) :
    ‖lineCoord i (lineTwist ρ i n v)‖ = ‖lineCoord i v‖ := by
  unfold lineTwist
  split_ifs
  exacts [norm_lineCoord_lineRotation i n v, rfl]

theorem lineTwist_neg_apply (ρ : ℝ) (i : Fin m) (n : ℤ) (v : Space) :
    lineTwist ρ i (-n) (lineTwist ρ i n v) = v := by
  by_cases h : ‖lineCoord i v‖ < ρ
  · rw [show lineTwist ρ i n v = lineRotation i n v from if_pos h, lineTwist,
      if_pos ((norm_lineCoord_lineRotation i n v).trans_lt h), lineRotation_neg_apply]
  · rw [show lineTwist ρ i n v = v from if_neg h, lineTwist, if_neg h]

/-- The twist fixes what is outside the slab or outside the tube, and the lines. -/
theorem lineTwist_eq_self (hρ : ρ ≤ 1)
    (h : v 2 ∉ Ioo (0 : ℝ) 1 ∨ ρ ≤ ‖lineCoord i v‖ ∨ v ∈ lineTubes m 0) :
    lineTwist ρ i n v = v := by
  unfold lineTwist
  split_ifs with hv
  · refine lineRotation_eq_self ?_
    rcases h with h | h | h
    · exact .inl h
    · exact absurd h (not_le.2 hv)
    · exact .inr (by_contra fun h0 => notMem_lineTubes_of_coord i h0 (hv.trans_le hρ) h)
  · rfl

/-- The part of a closed tube round a line over the slab is compact. -/
theorem isCompact_tubePart (i : Fin m) (ρ : ℝ) :
    IsCompact {v : Space | ‖lineCoord i v‖ ≤ ρ ∧ v 2 ∈ Icc (0 : ℝ) 1} := by
  refine IsCompact.of_isClosed_subset ((isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) ρ)).image
    (show Continuous fun p : ℝ × ℂ => (straight m 0).toFun i p.1 + planeVec p.2 from
      (((straight m 0).smooth i).continuous.comp continuous_fst).add
        ((show Continuous planeVec by unfold planeVec; fun_prop).comp continuous_snd)))
    ((isClosed_le (continuous_lineCoord i).norm continuous_const).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ (2 : Fin 3))))
    fun v hv => ⟨(v 2, lineCoord i v), ⟨hv.2, mem_closedBall_zero_iff.2 hv.1⟩,
      straight_add_planeVec i v⟩

/-- The twist is a germ for the straight tangle where it has no seam. -/
theorem isLineGerm_lineTwist (hρ1 : ρ < 1) (n : ℤ) {U : Set Space} (hU : IsOpen U)
    (hl : lineTubes m 0 ⊆ U) (hc : IsCompact Uᶜ)
    (hK : ∀ v ∈ U, ‖lineCoord i v‖ = ρ → v 2 ∉ Icc (0 : ℝ) 1) :
    IsLineGerm (straight m 0) (lineTwist ρ i n) U := by
  have hev : ∀ v ∈ U, lineTwist ρ i n =ᶠ[𝓝 v] lineRotation i n ∨
      lineTwist ρ i n =ᶠ[𝓝 v] id := fun v hv => by
    rcases lt_trichotomy ‖lineCoord i v‖ ρ with h | h | h
    · exact .inl (((continuous_lineCoord i).norm.continuousAt.eventually (gt_mem_nhds h)).mono
        fun x hx => if_pos hx)
    · have hm : {x : Space | x 2 ∈ Icc (0 : ℝ) 1}ᶜ ∈ 𝓝 v :=
        (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ (2 : Fin 3))).isOpen_compl.mem_nhds
          (hK v hv h)
      exact .inr (eventually_of_mem hm fun x hx => lineTwist_eq_self hρ1.le
        (.inl fun h' => hx (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 1) h')))
    · exact .inr (((continuous_lineCoord i).norm.continuousAt.eventually (lt_mem_nhds h)).mono
        fun x hx => if_neg (not_lt.2 hx.le))
  refine ⟨hU, hl, fun v hv => ?_, fun v hv => ?_, fun a _ b _ e => ?_, ?_, fun j => ?_⟩
  · refine ContDiffAt.contDiffWithinAt ?_
    rcases hev v hv with h | h
    · exact (contDiff_lineRotation i n).contDiffAt.congr_of_eventuallyEq h
    · exact contDiff_id.contDiffAt.congr_of_eventuallyEq h
  · rcases hev v hv with h | h
    · rw [h.fderiv_eq]
      exact det_fderiv_lineRotation_pos i n v
    · rw [h.fderiv_eq, fderiv_id]
      simp [ContinuousLinearMap.det]
  · rw [← lineTwist_neg_apply ρ i n a, e, lineTwist_neg_apply]
  · refine ⟨{v | ‖lineCoord i v‖ ≤ ρ ∧ v 2 ∈ Icc (0 : ℝ) 1} ∪ Uᶜ,
      (isCompact_tubePart i ρ).union hc, fun x hx => not_not.1 fun hn => hx (.inr hn),
      fun x hx => ?_⟩
    refine lineTwist_eq_self hρ1.le ?_
    by_contra hn
    simp only [not_or, not_not, not_le] at hn
    exact hx (.inl ⟨hn.2.1.le, Ioo_subset_Icc_self hn.1⟩)
  · have hfix : ∀ x ∈ range ((straight m 0).toFun j), lineTwist ρ i n x = x := fun x hx =>
      lineTwist_eq_self hρ1.le (.inr (.inr (lineTubes_zero_eq_iUnion m ▸ mem_iUnion.2 ⟨j, hx⟩)))
    rw [image_congr hfix, image_id']

/-- The twist turns the direction from its line as often as it rotates, backwards. -/
theorem turns_lineDir_lineTwist (hρ : 0 < ρ) (hρ1 : ρ < 1) (i : Fin m) (n : ℤ) :
    Turns (lineDir i ∘ lineTwist ρ i n) i (-n) := by
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
  filter_upwards [Ioo_mem_nhdsGT hρ] with δ ⟨hδ, hδρ⟩
  let Z : Circle → ℝ := fun z => pushedSquare R δ i z 2
  have hZ : ∀ z : Circle, Z z = max (-R) (min R (4 * R * (z : ℂ).im)) := fun z => by
    simp [Z, pushedSquare]
  have hσ : ∀ z : Circle, 1 / 2 ≤ |(z : ℂ).im| → (z : ℂ).im < 0 ∧
      Real.smoothTransition (Z z) = 0 ∨ 0 < (z : ℂ).im ∧ Real.smoothTransition (Z z) = 1 := by
    intro z hz
    rcases le_abs.1 hz with h | h
    · refine .inr ⟨by linarith, Real.smoothTransition.one_of_one_le ?_⟩
      rw [hZ, min_eq_left (by nlinarith), max_eq_right (by linarith)]
      linarith
    · refine .inl ⟨by linarith, Real.smoothTransition.zero_of_nonpos ?_⟩
      rw [hZ, min_eq_right (by nlinarith), max_eq_left (by nlinarith)]
      linarith
  have hexp : ∀ z : Circle, 1 / 2 ≤ |(z : ℂ).im| →
      Circle.exp (2 * Real.pi * Real.smoothTransition (Z z)) = 1 := fun z hz => by
    rcases hσ z hz with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
  have hedge : ∀ z : Circle, (z : ℂ).re = 0 → 1 / 2 ≤ |(z : ℂ).im| := fun z hz => by
    have h := Circle.norm_coe z
    rw [← Complex.abs_im_eq_norm.2 hz] at h
    linarith
  have hZc : Continuous Z := (PiLp.continuous_apply 2 _ (2 : Fin 3)).comp
    ((continuous_pushedSquare R i).comp (by fun_prop : Continuous fun z : Circle => (δ, z)))
  -- the turn once backwards
  let W : C(Circle, Circle) :=
    ⟨fun z => if (z : ℂ).re ≤ 0 then Circle.exp (2 * Real.pi * Real.smoothTransition (Z z)) else 1,
      continuous_if_le (by fun_prop) continuous_const
        ((Circle.exp.continuous.comp (continuous_const.mul
          (Real.smoothTransition.continuous.comp hZc))).continuousOn) continuousOn_const
        fun z hz => hexp z (hedge z hz)⟩
  have hW : Circle.degree W = -1 := by
    let ℓ : Circle → ℝ := fun z => if (z : ℂ).re ≤ 0 then
        2 * Real.pi * Real.smoothTransition (Z z) - Real.pi - Real.arcsin (z : ℂ).im
      else Real.arcsin (z : ℂ).im
    have hℓc : Continuous ℓ := by
      refine continuous_if_le (by fun_prop) continuous_const (Continuous.continuousOn ?_)
        (Real.continuous_arcsin.comp (by fun_prop)).continuousOn fun z hz => ?_
      · exact ((continuous_const.mul (Real.smoothTransition.continuous.comp hZc)).sub
          continuous_const).sub (Real.continuous_arcsin.comp (by fun_prop))
      · have h := Circle.norm_coe z
        rw [← Complex.abs_im_eq_norm.2 hz] at h
        rcases hσ z (hedge z hz) with ⟨hs, e⟩ | ⟨hs, e⟩ <;> rw [e]
        · rw [abs_of_neg hs] at h
          rw [show (z : ℂ).im = -1 by linarith, Real.arcsin_neg_one]
          ring
        · rw [abs_of_pos hs] at h
          rw [h, Real.arcsin_one]
          ring
    have hℓ : ∀ z, Circle.exp (ℓ z) = W z * z := fun z => by
      have hsq : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
        have := Circle.normSq_coe z
        rw [Complex.normSq_apply] at this
        linarith [sq (z : ℂ).re, sq (z : ℂ).im]
      have him := abs_le.1 ((Complex.abs_im_le_norm (z : ℂ)).trans_eq (Circle.norm_coe z))
      have hcos : Real.sqrt (1 - (z : ℂ).im ^ 2) = |(z : ℂ).re| := by
        rw [show 1 - (z : ℂ).im ^ 2 = (z : ℂ).re ^ 2 by linarith, Real.sqrt_sq_eq_abs]
      simp only [ℓ, W, ContinuousMap.coe_mk]
      split_ifs with h
      · rw [show 2 * Real.pi * Real.smoothTransition (Z z) - Real.pi - Real.arcsin (z : ℂ).im =
            2 * Real.pi * Real.smoothTransition (Z z) + (Real.pi - Real.arcsin (z : ℂ).im) -
              2 * Real.pi by ring, Circle.periodic_exp.sub_eq, Circle.exp_add]
        congr 1
        refine Circle.ext (Complex.ext ?_ ?_)
        · rw [re_exp, Real.cos_pi_sub, Real.cos_arcsin, hcos, abs_of_nonpos h, neg_neg]
        · rw [im_exp, Real.sin_pi_sub, Real.sin_arcsin him.1 him.2]
      · rw [one_mul]
        refine Circle.ext (Complex.ext ?_ ?_)
        · rw [re_exp, Real.cos_arcsin, hcos, abs_of_pos (not_le.1 h)]
        · rw [im_exp, Real.sin_arcsin him.1 him.2]
    have e := Circle.degree_zpow_mul_zpow W (ContinuousMap.id Circle) 1 1
    rw [Circle.degree_id] at e
    have h0 : Circle.degree (⟨fun z => W z ^ (1 : ℤ) * (ContinuousMap.id Circle) z ^ (1 : ℤ),
        ((continuous_zpow 1).comp W.continuous).mul ((continuous_zpow 1).comp continuous_id)⟩ :
          C(Circle, Circle)) = 0 := by
      refine Circle.degree_eq_of_lift (F := fun t => ℓ (Circle.exp t))
        (hℓc.comp Circle.exp.continuous) (fun t => ?_) (t := 0) ?_
      · simpa using hℓ _
      · simp
    rw [h0] at e
    linarith
  let D : C(Circle, Circle) := ⟨fun z => W z ^ n *
      (ContinuousMap.const Circle (Circle.exp (Real.pi / 2))) z ^ (1 : ℤ),
    ((continuous_zpow n).comp W.continuous).mul ((continuous_zpow 1).comp continuous_const)⟩
  refine ⟨D, fun z => ?_, ?_⟩
  · set p := pushedSquare R δ i z with hp
    have hy : p 1 = max δ (min R (δ + 4 * R * (z : ℂ).re)) := by simp [hp, pushedSquare]
    have hy0 : 0 < p 1 := hδ.trans_le (hy ▸ le_max_left _ _)
    have hn : ‖lineCoord i p‖ = p 1 := by
      rw [lineCoord_pushedSquare, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hy0.le]
    have hdir := lineDir_pushedSquare R hδ i z
    -- beside the segment the twist turns, elsewhere it is trivial
    have key : lineTwist ρ i n p = lineRotation i n p ∧
        W z = Circle.exp (2 * Real.pi * Real.smoothTransition (Z z)) ∨
        lineTwist ρ i n p = p ∧ W z = 1 := by
      by_cases h : (z : ℂ).re ≤ 0
      · refine .inl ⟨if_pos ?_, if_pos h⟩
        rw [hn, hy, max_eq_left ((min_le_right _ _).trans (by nlinarith))]
        exact hδρ
      · refine .inr ⟨?_, if_neg h⟩
        by_cases h' : ‖lineCoord i p‖ < ρ
        · refine lineTwist_eq_self hρ1.le (.inl fun hm => ?_)
          rw [hn, hy] at h'
          have h1 : min R (δ + 4 * R * (z : ℂ).re) < ρ := (le_max_right _ _).trans_lt h'
          rcases min_lt_iff.1 h1 with h1 | h1
          · linarith
          have hre : (z : ℂ).re < 1 / 2 := by nlinarith
          have him : 1 / 2 ≤ |(z : ℂ).im| := by
            have := sq_abs (z : ℂ).im
            have h2 := Circle.normSq_coe z
            rw [Complex.normSq_apply] at h2
            nlinarith [not_le.1 h, abs_nonneg (z : ℂ).im]
          have h3 : Z z = p 2 := rfl
          rw [← h3, hZ] at hm
          rcases le_abs.1 him with h4 | h4
          · rw [min_eq_left (by nlinarith), max_eq_right (by linarith)] at hm
            linarith [hm.2]
          · rw [min_eq_right (by nlinarith), max_eq_left (by nlinarith)] at hm
            linarith [hm.1]
        · exact if_neg h'
    show W z ^ n * Circle.exp (Real.pi / 2) ^ (1 : ℤ) = lineDir i (lineTwist ρ i n p)
    rw [zpow_one]
    rcases key with ⟨e, e'⟩ | ⟨e, e'⟩
    · rw [e, e', lineDir, lineCoord_lineRotation, ← Circle.exp_intCast_mul]
      show _ = Jordan.dir (Complex.exp (((n : ℝ) * (2 * Real.pi * Real.smoothTransition (Z z)) :
        ℝ) * Complex.I) * lineCoord i p)
      rw [← Circle.coe_exp, lineCoord_pushedSquare]
      have hI : Complex.I = ((Circle.exp (Real.pi / 2) : Circle) : ℂ) := by
        rw [Circle.coe_exp]
        push_cast
        exact Complex.exp_pi_div_two_mul_I.symm
      rw [hI]
      refine (Jordan.dir_ofReal_mul hy0 _).symm.trans (congrArg Jordan.dir ?_)
      rw [Circle.coe_mul]
      ring
    · rw [e, e', one_zpow, one_mul, hdir]
  · rw [show Circle.degree D = n * Circle.degree W +
      1 * Circle.degree (ContinuousMap.const Circle (Circle.exp (Real.pi / 2))) from
        Circle.degree_zpow_mul_zpow W _ n 1, hW, Circle.degree_const]
    ring

/-- **Twisting a line.**  When the embedding extends across a line, a filling by a germ is one by
a germ of the same tangle after which a given map, which winds backwards once round the line,
does not turn along it. -/
theorem IsFilling.exists_twist {M N : Cobordism g f} {E : Space → M.carrier} {γ : SlabTangle m 0}
    {h : Space → Space} {U : Set Space} (hh : IsLineGerm γ h U)
    (i : Fin m)
    (hEc : ContinuousOn E ((lineTubes m 0)ᶜ ∪ {v | lineCoord i v = 0}))
    (hEi : InjOn E ((lineTubes m 0)ᶜ ∪ {v | lineCoord i v = 0}))
    (hN : IsFilling M E m h U N) {G : Space → Circle}
    (hG : ContinuousOn G (h '' lineTubes m 0)ᶜ) (hμ : Winds G i (-1)) :
    ∃ (h' : Space → Space) (U' : Set Space), IsLineGerm γ h' U' ∧ IsFilling M E m h' U' N ∧
      Turns (G ∘ h') i 0 ∧ U' ⊆ U ∧ ∀ v, 1 ≤ ‖lineCoord i v‖ → h' v = h v := by
  classical
  have := M.isTopologicalManifold.t2Space
  have hGh : ContinuousOn (G ∘ h) (U \ lineTubes m 0) :=
    hG.comp (hh.contDiffOn.continuousOn.mono sdiff_subset) fun x hx => hh.apply_notMem hx
  obtain ⟨a, ha⟩ := exists_turns i hh.lines_subset hh.isCompact_compl hGh
  obtain ⟨ρ, ⟨hρ, hρ1⟩, hcol⟩ := exists_column_subset i hh.lines_subset hh.isCompact_compl
  -- the seam left out, and the twist
  set n : ℤ := -a
  set K : Set Space := {v | ‖lineCoord i v‖ = ρ ∧ v 2 ∈ Icc (0 : ℝ) 1}
  have hKc : IsCompact K := (isCompact_tubePart i ρ).of_isClosed_subset
    ((isClosed_eq (continuous_lineCoord i).norm continuous_const).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ (2 : Fin 3))))
    fun v hv => ⟨hv.1.le, hv.2⟩
  set U' := U \ K with hU'
  have hU'o : IsOpen U' := hh.isOpen.sdiff hKc.isClosed
  have hlU' : lineTubes m 0 ⊆ U' := fun v hv => ⟨hh.lines_subset hv, fun hK' => by
    refine notMem_lineTubes_of_coord i (fun e => ?_) (hK'.1.trans_lt hρ1) hv
    have := hK'.1
    rw [e, norm_zero] at this
    linarith⟩
  have hcU' : IsCompact U'ᶜ := by
    rw [hU', sdiff_eq, compl_inter, compl_compl]
    exact hh.isCompact_compl.union hKc
  set τ := lineTwist ρ i n with hτ
  have hg : IsLineGerm (straight m 0) τ U' :=
    isLineGerm_lineTwist hρ1 n hU'o hlU' hcU' fun v hv e hz => hv.2 ⟨e, hz⟩
  have hgU : ∀ k v, v ∈ U' → lineTwist ρ i k v ∈ U' := fun k v hv => by
    by_cases hlt : ‖lineCoord i v‖ < ρ
    · have hlt' := (norm_lineCoord_lineTwist ρ i k v).trans_lt hlt
      exact ⟨hcol _ hlt'.le, fun hK' => hlt'.ne hK'.1⟩
    · rwa [show lineTwist ρ i k v = v from if_neg hlt]
  have hfix : ∀ v ∈ lineTubes m 0, τ v = v := fun v hv =>
    lineTwist_eq_self hρ1.le (.inr (.inr hv))
  have himg : (h ∘ τ) '' lineTubes m 0 = h '' lineTubes m 0 :=
    image_congr fun v hv => congrArg h (hfix v hv)
  obtain ⟨C, hC, hCU, hid⟩ := hh.eventually_id
  obtain ⟨C', hC', -, hid'⟩ := hg.eventually_id
  have hh' : IsLineGerm γ (h ∘ τ) U' := by
    refine ⟨hU'o, hlU', hh.contDiffOn.comp hg.contDiffOn fun v hv => (hgU n v hv).1,
      fun v hv => ?_, fun x hx y hy e => hg.injOn hx hy
        (hh.injOn (hgU n x hx).1 (hgU n y hy).1 e), ?_, fun j => ?_⟩
    · rw [fderiv_comp v (hh.contDiffOn.differentiableOn (by simp) |>.differentiableAt
        (hh.isOpen.mem_nhds (hgU n v hv).1))
        (hg.contDiffOn.differentiableOn (by simp) |>.differentiableAt (hU'o.mem_nhds hv))]
      have := mul_pos (hh.det_pos _ (hgU n v hv).1) (hg.det_pos v hv)
      simpa [ContinuousLinearMap.det, LinearMap.det_comp] using this
    · refine ⟨C ∪ C' ∪ U'ᶜ, (hC.union hC').union hcU', fun x hx => not_not.1 fun hn =>
        hx (.inr hn), fun x hx => ?_⟩
      rw [Function.comp_apply, hid' x fun hm => hx (.inl (.inr hm)),
        hid x fun hm => hx (.inl (.inl hm))]
    · rw [image_comp, hg.image_line, hh.image_line]
  refine ⟨h ∘ τ, U', hh', ?_, ?_, sdiff_subset, fun v hv => by
    rw [Function.comp_apply, hτ, lineTwist_eq_self hρ1.le (.inr (.inl (hρ1.le.trans hv)))]⟩
  swap
  · have hwind : Winds (G ∘ h) i (-1) :=
      hμ.congr_far hC fun v hv => by rw [Function.comp_apply, hid v hv]
    have := (turns_lineDir_lineTwist hρ hρ1 i n).comp hg hh.lines_subset hh.isCompact_compl hGh
      hwind ha
    rwa [show a + -n * -1 = 0 by ring] at this
  -- the manifold off the compact part is moved along
  obtain ⟨iN, E', hN⟩ := hN
  set S : Set Space := (lineTubes m 0)ᶜ ∪ {v | lineCoord i v = 0} with hS
  set T : Set Space := {v | ‖lineCoord i v‖ < ρ} with hT
  set Q : Set Space := {v | ‖lineCoord i v‖ ≤ ρ ∧ v 2 ∈ Icc (0 : ℝ) 1}
  have hTS : ∀ v, ‖lineCoord i v‖ ≤ ρ → v ∈ S := fun v hv => by
    by_cases h0 : lineCoord i v = 0
    · exact .inr h0
    · exact .inl (notMem_lineTubes_of_coord i h0 (hv.trans_lt hρ1))
  have hSo : IsOpen S := by
    have e : S = (lineTubes m 0 ∩ {v | 1 ≤ ‖lineCoord i v‖})ᶜ := by
      ext v
      simp only [S, mem_union, mem_compl_iff, mem_ofPred_eq, mem_inter_iff, not_and, not_le]
      refine ⟨fun hv hl => hv.elim (absurd hl) fun h0 => by rw [h0, norm_zero]; exact one_pos,
        fun hv => (em (v ∈ lineTubes m 0)).elim (fun hl => .inr (by_contra fun h0 =>
          notMem_lineTubes_of_coord i h0 (hv hl) hl)) .inl⟩
    rw [e]
    exact ((isClosed_lineTubes 0).inter
      (isClosed_le continuous_const (continuous_lineCoord i).norm)).isOpen_compl
  obtain ⟨hemb, hint⟩ := isOpenEmbedding_domRestrict M hSo hEc hEi
  have hQc : IsClosed (E '' Q) := ((isCompact_tubePart i ρ).image_of_continuousOn
    (hEc.mono fun v hv => hTS v hv.1)).isClosed
  let P : ℤ → M.carrier → M.carrier := fun k x =>
    if hx : ∃ v ∈ T, E v = x then E (lineTwist ρ i k hx.choose) else x
  have hP : ∀ k, ∀ v ∈ T, P k (E v) = E (lineTwist ρ i k v) := fun k v hv => by
    have hx : ∃ w ∈ T, E w = E v := ⟨v, hv, rfl⟩
    simp only [P, dif_pos hx]
    rw [hEi (hTS _ hx.choose_spec.1.le) (hTS v hv.le) hx.choose_spec.2]
  have hPout : ∀ k, ∀ x ∉ E '' T, P k x = x := fun k x hx => dif_neg fun ⟨v, hv, e⟩ =>
    hx ⟨v, hv, e⟩
  have hgT : ∀ k, ∀ v ∈ T, lineTwist ρ i k v ∈ T := fun k v hv =>
    (norm_lineCoord_lineTwist ρ i k v).trans_lt hv
  have hPinv : ∀ k x, P (-k) (P k x) = x := fun k x => by
    by_cases hx : x ∈ E '' T
    · obtain ⟨v, hv, rfl⟩ := hx
      rw [hP k v hv, hP (-k) _ (hgT k v hv), lineTwist_neg_apply]
    · rw [hPout k x hx, hPout (-k) x hx]
  have hmaps : ∀ k, MapsTo (P k) (E '' U'ᶜ)ᶜ (E '' U'ᶜ)ᶜ := fun k x hx => by
    by_cases hxT : x ∈ E '' T
    · obtain ⟨v, hv, rfl⟩ := hxT
      rw [hP k v hv]
      rintro ⟨u, hu, e⟩
      have huS : u ∈ S := .inl fun hm => hu (hlU' hm)
      rw [hEi huS (hTS _ (hgT k v hv).le) e] at hu
      exact hu ⟨hcol _ (hgT k v hv).le, fun hK' => (hgT k v hv).ne hK'.1⟩
    · rwa [hPout k x hxT]
  have hsub : (E '' U'ᶜ)ᶜ ⊆ (E '' Uᶜ)ᶜ :=
    compl_subset_compl.2 (image_mono (compl_subset_compl.2 sdiff_subset))
  refine ⟨iN ∘ P n, E', ?_, ?_, himg ▸ hN.continuousOn_inside, himg ▸ hN.injOn_inside,
    himg ▸ hN.mem_interior, himg ▸ hN.carries, fun w => ?_, ?_, ?_⟩
  · refine hN.continuousOn_outside.comp (fun x hx => ContinuousAt.continuousWithinAt ?_)
      fun x hx => hsub (hmaps n hx)
    by_cases hxT : x ∈ E '' T
    · obtain ⟨v, hv, rfl⟩ := hxT
      have hTo : IsOpen T := isOpen_lt (continuous_lineCoord i).norm continuous_const
      refine (hemb.continuousAt_iff (g := P n) (x := ⟨v, hTS v hv.le⟩)).1 ?_
      have hc : ContinuousAt (E ∘ lineTwist ρ i n) v := by
        refine ContinuousAt.comp ((hEc.continuousAt (hSo.mem_nhds (hTS _ (hgT n v hv).le)))) ?_
        exact ((contDiff_lineRotation i n).continuous.continuousAt).congr
          (eventually_of_mem (hTo.mem_nhds hv) fun u hu => (if_pos hu).symm)
      refine (hc.comp continuous_subtype_val.continuousAt).congr ?_
      exact eventually_of_mem ((hTo.preimage continuous_subtype_val).mem_nhds
        (show (⟨v, hTS v hv.le⟩ : S) ∈ (Subtype.val : S → Space) ⁻¹' T from hv))
        fun u hu => (hP n u.1 hu).symm
    · have hxQ : x ∉ E '' Q := by
        rintro ⟨v, hv, rfl⟩
        rcases hv.1.lt_or_eq with hlt | heq
        · exact hxT ⟨v, hlt, rfl⟩
        · exact hx ⟨v, fun hU'' => hU''.2 ⟨heq, hv.2⟩, rfl⟩
      refine continuousAt_id.congr (eventually_of_mem (hQc.isOpen_compl.mem_nhds hxQ) fun y hy => ?_)
      by_cases hyT : y ∈ E '' T
      · obtain ⟨v, hv, rfl⟩ := hyT
        rw [hP n v hv, lineTwist_eq_self hρ1.le
          (.inl fun hm => hy ⟨v, ⟨hv.le, Ioo_subset_Icc_self hm⟩, rfl⟩)]
        rfl
      · exact (hPout n y hyT).symm
  · exact fun x hx y hy e => by
      rw [← hPinv n x, hN.injOn_outside (hsub (hmaps n hx)) (hsub (hmaps n hy)) e, hPinv]
  · rw [Function.comp_apply, hPout n _ fun ⟨v, hv, e⟩ =>
      hint v (hTS v hv.le) (e ▸ M.param_mem_boundary w), hN.param]
  · rw [himg]
    refine eq_univ_of_forall fun z => ?_
    rcases hN.cover.ge (mem_univ z) with ⟨x, hx, rfl⟩ | hz
    · by_cases hx' : x ∈ E '' U'ᶜ
      · obtain ⟨v, hv, rfl⟩ := hx'
        have hvU : v ∈ U \ lineTubes m 0 :=
          ⟨not_not.1 fun hn => hx ⟨v, hn, rfl⟩, fun hm => hv (hlU' hm)⟩
        exact .inr ⟨h v, hh.apply_notMem hvU,
          ((hN.glue _ hx _ (hh.apply_notMem hvU)).2 ⟨v, hvU, rfl, rfl⟩).symm⟩
      · refine .inl ⟨P (-n) x, hmaps (-n) hx', ?_⟩
        have e := hPinv (-n) x
        rw [neg_neg] at e
        rw [Function.comp_apply, e]
    · exact .inr hz
  · rw [himg]
    intro x hx y hy
    rw [Function.comp_apply, hN.glue _ (hsub (hmaps n hx)) y hy]
    constructor
    · rintro ⟨u, hu, e, rfl⟩
      have huS : u ∈ S := .inl hu.2
      by_cases hxT : x ∈ E '' T
      · obtain ⟨v, hv, rfl⟩ := hxT
        rw [hP n v hv] at e
        have e' := hEi (hTS _ (hgT n v hv).le) huS e
        refine ⟨v, ⟨⟨hcol v hv.le, fun hK' => hv.ne hK'.1⟩, fun hm => hu.2 ?_⟩, rfl,
          congrArg h e'.symm⟩
        rwa [← e', show lineTwist ρ i n v = v from hfix v hm]
      · rw [hPout n x hxT] at e
        subst e
        refine ⟨u, ⟨not_not.1 fun hn => hx ⟨u, hn, rfl⟩, hu.2⟩, rfl, ?_⟩
        rw [Function.comp_apply, hτ,
          show lineTwist ρ i n u = u from if_neg fun hlt => hxT ⟨u, hlt, rfl⟩]
    · rintro ⟨v, hv, rfl, rfl⟩
      refine ⟨τ v, ⟨(hgU n v hv.1).1, fun hm => hg.apply_notMem hv ?_⟩, ?_, rfl⟩
      · rw [hg.image_lineTubes, ← lineTubes_zero_eq_iUnion]
        exact hm
      · by_cases hvT : v ∈ T
        · rw [hP n v hvT, hτ]
        · rw [hτ, show lineTwist ρ i n v = v from if_neg hvT, hPout n]
          rintro ⟨u, hu, e⟩
          exact hvT (hEi (hTS u hu.le) (.inl hv.2) e ▸ hu)

end FiniteTypeFoundations.Slots

end
