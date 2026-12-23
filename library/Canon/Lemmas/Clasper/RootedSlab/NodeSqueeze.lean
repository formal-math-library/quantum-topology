/-
The squeeze of the contents of a node, seen from the root, into the band of the root.
-/
import Canon.Lemmas.Clasper.AtlasSqueeze.Profile
import Canon.Lemmas.Clasper.RootedSlab.Regions
import Canon.Lemmas.Clasper.TreeSurgery.Carry
import Canon.Lemmas.Clasper.TreeSurgery.Regions
import Canon.Lemmas.Clasper.SurgeryTube
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Canon.Lemmas.Analysis.SmoothReparam

/-!
# The squeeze at a node

A node next to the root has its centre at `26/5` in the plane of the root.  A contraction towards
that centre, switched on beyond the abscissa `18/5`, draws the two far slots in; a cap of the
abscissa then pulls everything short of `7/2`.  Both maps are the identity near the root.

## Main definitions and results

* `Clasper.RootedSlab.nodePlane`, `nodeContent`: the plane of the node and what it carries.
* `Clasper.RootedSlab.exists_nodeSqueeze`: the squeeze, and isotopies in the plane of the node
  that realise it on compact parts of the contents.
-/

open Set Function Metric
open scoped Manifold ContDiff Topology
open SmoothReparam (step contDiff_step step_of_le step_of_ge step_nonneg step_le_one
  hasDerivAt_step deriv_step_nonneg deriv_step_of_ge)

noncomputable section

namespace Clasper.RootedSlab

/-- The plane section of the chart domain of a node, in the coordinates of the root. -/
def nodePlane : Set ℂ := {z | ((0 : ℝ), 26 / 5 - z) ∈ nodeDomain}

/-- The disc at the slot towards the root and the discs with their bands at the other two slots
of a node, in the coordinates of the root. -/
def nodeContent : Set ℂ :=
  {z | 26 / 5 - z ∈ closedBall (1 : ℂ) (21 / 10) ∪
    ⋃ k ∈ ({1, 2} : Set (Fin 3)), (fun v => slotDir k * v) '' (closedBall 1 (21 / 10) ∪ band)}

/-! ### The plane of the node -/

/-- The plane of the node is open. -/
theorem isOpen_nodePlane : IsOpen nodePlane :=
  isOpen_nodeDomain.preimage (f := fun z : ℂ => ((0 : ℝ), 26 / 5 - z)) (by fun_prop)

/-- The plane of the node is star-shaped about its centre. -/
theorem add_smul_mem_nodePlane {z : ℂ} (hz : z ∈ nodePlane) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    26 / 5 + a • (z - 26 / 5) ∈ nodePlane := by
  show ((0 : ℝ), (26 / 5 : ℂ) - (26 / 5 + a • (z - 26 / 5))) ∈ nodeDomain
  rw [show (26 / 5 : ℂ) - (26 / 5 + a • (z - 26 / 5)) = a • (26 / 5 - z) by
    simp only [Complex.real_smul]; ring]
  rcases hz with ⟨h1, h2⟩ | hz
  · refine .inl ⟨h1, ?_⟩
    show ‖a • (26 / 5 - z)‖ < 3
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha1).trans_lt h2
  · obtain ⟨k, ⟨h, v⟩, ⟨h1, h2, h3, h4⟩, e⟩ := mem_iUnion.1 hz
    obtain ⟨e1, e2⟩ := Prod.mk_inj.1 e
    refine .inr (mem_iUnion.2 ⟨k, (h, a • v), ⟨h1, ?_, ?_, ?_⟩, Prod.ext e1 ?_⟩)
    · simpa using mul_pos ha h2
    · show (a • v).re < 7 / 2
      rw [Complex.smul_re, smul_eq_mul]
      nlinarith
    · show |(a • v).im| < 11 / 5
      rw [Complex.smul_im, smul_eq_mul, abs_mul, abs_of_pos ha]
      exact (mul_le_of_le_one_left (abs_nonneg _) ha1).trans_lt h4
    · show slotDir k * (a • v) = a • (26 / 5 - z)
      rw [← e2, mul_smul_comm]

/-- The part of the plane of the node over the domain of a disk-leaf at the slot towards the
root is star-shaped about the centre of the node. -/
theorem flip_add_smul_mem_diskLeafDomain {z : ℂ} (hz : ((0 : ℝ), 26 / 5 - z) ∈ diskLeafDomain)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ((0 : ℝ), (26 / 5 : ℂ) - (26 / 5 + a • (z - 26 / 5))) ∈ diskLeafDomain := by
  rw [show (26 / 5 : ℂ) - (26 / 5 + a • (z - 26 / 5)) = a • (26 / 5 - z) by
    simp only [Complex.real_smul]; ring]
  rcases hz with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · refine .inl ⟨h1, ?_⟩
    show ‖a • (26 / 5 - z)‖ < 3
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha1).trans_lt h2
  · refine .inr ⟨h1, ?_, ?_, ?_⟩
    · show 0 < (a • (26 / 5 - z)).re
      rw [Complex.smul_re, smul_eq_mul]
      exact mul_pos ha h2
    · show (a • (26 / 5 - z)).re < 7 / 2
      rw [Complex.smul_re, smul_eq_mul]
      nlinarith
    · show |(a • (26 / 5 - z)).im| < 11 / 5
      rw [Complex.smul_im, smul_eq_mul, abs_mul, abs_of_pos ha]
      exact (mul_le_of_le_one_left (abs_nonneg _) ha1).trans_lt h4

/-- A box beyond the root lies over the domain of a disk-leaf at the slot of the node towards
the root. -/
theorem flip_mem_diskLeafDomain_of_bounds {z : ℂ} (h1 : 17 / 10 < z.re) (h2 : z.re ≤ 263 / 50)
    (h3 : |z.im| < 11 / 5) : ((0 : ℝ), 26 / 5 - z) ∈ diskLeafDomain := by
  rcases lt_or_ge z.re (26 / 5) with h | h
  · refine .inr ⟨by norm_num, ?_, ?_, ?_⟩
    · simp
      linarith
    · simp
      linarith
    · simpa using h3
  · refine .inl ⟨by norm_num, ?_⟩
    have hre : |(26 / 5 - z : ℂ).re| ≤ 3 / 50 := by
      simp only [Complex.sub_re, abs_le]
      norm_num
      constructor <;> linarith
    have him : |(26 / 5 - z : ℂ).im| < 11 / 5 := by simpa using h3
    exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by linarith)

/-- The plane of the node contains the domain of a disk-leaf at the slot towards the root. -/
theorem mem_nodePlane_of_mem_diskLeafDomain {z : ℂ}
    (hz : ((0 : ℝ), 26 / 5 - z) ∈ diskLeafDomain) : z ∈ nodePlane :=
  hz.imp id fun h => mem_iUnion.2 ⟨0, _, h, by simp [slotRot, slotDir]⟩

/-- Where the contents of the node lie. -/
theorem nodeContent_bounds {z : ℂ} (hz : z ∈ nodeContent) :
    ‖26 / 5 - z‖ ≤ 6 ∧ 21 / 10 ≤ z.re ∧ (z.re ≤ 4 → |z.im| < 11 / 5) := by
  suffices h : ‖26 / 5 - z‖ ≤ 6 ∧ (26 / 5 - z : ℂ).re ≤ 31 / 10 ∧
      (6 / 5 ≤ (26 / 5 - z : ℂ).re → |(26 / 5 - z : ℂ).im| < 11 / 5) by
    obtain ⟨a, b, c⟩ := h
    simp only [Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re, Complex.re_ofNat,
      Complex.div_ofNat_im, Complex.im_ofNat, zero_div, zero_sub, abs_neg] at b c
    exact ⟨a, by linarith, fun h => c (by linarith)⟩
  have hball : ∀ v ∈ closedBall (1 : ℂ) (21 / 10), ((0 : ℝ), v) ∈ TreeSurgery.endCylinder :=
    fun v hv => ⟨by norm_num, by simpa [dist_eq_norm] using hv⟩
  have hnorm : ∀ v ∈ closedBall (1 : ℂ) (21 / 10), ‖v‖ ≤ 6 := fun v hv => by
    have h := norm_le_norm_add_norm_sub' v 1
    rw [mem_closedBall, dist_eq_norm] at hv
    rw [norm_one] at h
    linarith
  replace hz : 26 / 5 - z ∈ closedBall (1 : ℂ) (21 / 10) ∪ ⋃ k ∈ ({1, 2} : Set (Fin 3)),
      (fun v => slotDir k * v) '' (closedBall 1 (21 / 10) ∪ band) := hz
  revert hz
  generalize (26 / 5 - z : ℂ) = u
  rintro (hu | hu)
  · obtain ⟨-, -, h3, h4, -⟩ := TreeSurgery.endCylinder_bounds (hball u hu)
    exact ⟨hnorm u hu, h3, fun _ => h4.trans_lt (by norm_num)⟩
  · obtain ⟨k, hk, v, hv, rfl⟩ := mem_iUnion₂.1 hu
    have hk0 : k ≠ 0 := by rcases hk with rfl | rfl <;> decide
    have hn : ‖slotDir k * v‖ = ‖v‖ := by
      rw [norm_mul, slotDir, Complex.norm_exp_ofReal_mul_I, one_mul]
    rcases hv with hv | ⟨b1, b2, b3⟩
    · have h1 : (slotDir k * v).re ≤ 8 / 5 :=
        TreeSurgery.re_of_mem_slotRot_endCylinder hk0 (hball v hv)
      obtain ⟨-, -, -, -, h5⟩ := TreeSurgery.endCylinder_bounds (hball v hv)
      refine ⟨hn ▸ hnorm v hv, h1.trans (by norm_num), fun hp => ?_⟩
      have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
      have hs1 : Real.sqrt 3 ≤ 1733 / 1000 := by nlinarith
      rw [slotDir_eq_cases] at hp ⊢
      rw [abs_lt]
      rcases hk with rfl | rfl
      · simp only [Complex.mul_re, Complex.mul_im, Matrix.cons_val_one, Matrix.cons_val_zero]
          at hp ⊢
        constructor <;> nlinarith
      · simp only [Complex.mul_re, Complex.mul_im, Matrix.cons_val] at hp ⊢
        constructor <;> nlinarith
    · have hv6 : ‖v‖ ≤ 6 := (Complex.norm_le_abs_re_add_abs_im v).trans (by
        rw [abs_of_pos (by linarith : 0 < v.re)]
        linarith)
      have hre : (slotDir k * v).re < 6 / 5 := by
        have hs : Real.sqrt 3 ≤ 1733 / 1000 :=
          Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
        have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
        obtain ⟨b4, b5⟩ := abs_lt.1 b3
        rw [slotDir_eq_cases]
        rcases hk with rfl | rfl
        · simp only [Complex.mul_re, Matrix.cons_val_one, Matrix.cons_val_zero]
          nlinarith
        · simp only [Complex.mul_re, Matrix.cons_val]
          nlinarith
      exact ⟨hn ▸ hv6, hre.le.trans (by norm_num), fun h => absurd h hre.not_ge⟩

/-! ### The two stages -/

/-- The factor of the contraction towards the centre of the node. -/
def pullFactor (w x : ℝ) : ℝ := 1 - w * step (18 / 5) 4 x

/-- The contraction towards the centre of the node. -/
def pullIn (w : ℝ) (z : ℂ) : ℂ := 26 / 5 + pullFactor w z.re • (z - 26 / 5)

/-- The new abscissa in the second stage. -/
def cutProfile (w x : ℝ) : ℝ := (1 - w) * x + w * capAbove (16 / 5) (1 / 4) x

/-- The cap of the abscissa. -/
def cutOff (w : ℝ) (z : ℂ) : ℂ := ⟨cutProfile w z.re, z.im⟩

variable {w : ℝ} (hw : 0 ≤ w) (hw1 : w < 1)

include hw hw1 in
/-- The factor of the contraction lies in `(0, 1]`. -/
theorem pullFactor_mem (x : ℝ) : 0 < pullFactor w x ∧ pullFactor w x ≤ 1 := by
  have h0 := step_nonneg (18 / 5) 4 x
  have h1 := step_le_one (18 / 5) 4 x
  constructor <;> · rw [pullFactor]; nlinarith

/-- The abscissa after the contraction. -/
theorem pullIn_re (w : ℝ) (z : ℂ) :
    (pullIn w z).re = 26 / 5 + pullFactor w z.re * (z.re - 26 / 5) := by
  simp [pullIn]

/-- The ordinate after the contraction. -/
theorem pullIn_im (w : ℝ) (z : ℂ) : (pullIn w z).im = pullFactor w z.re * z.im := by
  simp [pullIn]

/-- The contraction is the identity up to the abscissa `18/5`. -/
theorem pullIn_eq_self (w : ℝ) {z : ℂ} (hz : z.re ≤ 18 / 5) : pullIn w z = z := by
  simp [pullIn, pullFactor, step_of_le (by norm_num : (18 / 5 : ℝ) < 4) hz]

/-- The cap is the identity up to the abscissa `16/5`. -/
theorem cutOff_eq_self (w : ℝ) {z : ℂ} (hz : z.re ≤ 16 / 5) : cutOff w z = z := by
  rw [cutOff, cutProfile, capAbove_of_le (by norm_num) hz,
    show (1 - w) * z.re + w * z.re = z.re by ring]

/-- The contraction is smooth, also in its strength. -/
theorem contDiff_pullIn : ContDiff ℝ ∞ fun p : ℝ × ℂ => pullIn p.1 p.2 :=
  contDiff_const.add ((contDiff_const.sub (contDiff_fst.mul ((contDiff_step _ _).comp
    (Complex.reCLM.contDiff.comp contDiff_snd)))).smul (contDiff_snd.sub contDiff_const))

/-- The cap is smooth, also in its strength. -/
theorem contDiff_cutOff : ContDiff ℝ ∞ fun p : ℝ × ℂ => cutOff p.1 p.2 := by
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have hcap : ContDiff ℝ ∞ fun p : ℝ × ℂ => capAbove (16 / 5) (1 / 4) p.2.re :=
    contDiff_iff_contDiffAt.2 fun p => contDiffAt_capAbove _ contDiffAt_const hre.contDiffAt
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    ((((contDiff_const.sub contDiff_fst).mul hre).add (contDiff_fst.mul hcap)).prodMk
      (Complex.imCLM.contDiff.comp contDiff_snd))

include hw hw1 in
/-- The derivative of the abscissa in the contraction is positive. -/
theorem pull_slope_pos (x : ℝ) :
    0 < pullFactor w x - w * deriv (step (18 / 5) 4) x * (x - 26 / 5) := by
  have h0 := (pullFactor_mem hw hw1 x).1
  rcases le_or_gt x (26 / 5) with h | h
  · have := mul_nonneg (mul_nonneg hw (deriv_step_nonneg (by norm_num : (18 / 5 : ℝ) < 4) x))
      (sub_nonneg.2 h)
    linarith
  · rw [deriv_step_of_ge (by norm_num) (by linarith), mul_zero, zero_mul, sub_zero]
    exact h0

include hw hw1 in
/-- The contraction has positive Jacobian. -/
theorem det_fderiv_pullIn_pos (z : ℂ) : 0 < (fderiv ℝ (pullIn w) z).det := by
  have ha : HasFDerivAt (fun z : ℂ => pullFactor w z.re)
      (-(w • (deriv (step (18 / 5) 4) z.re • Complex.reCLM))) z :=
    (((hasDerivAt_step (18 / 5) 4 z.re).comp_hasFDerivAt (h₂ := step (18 / 5) 4) z
      Complex.reCLM.hasFDerivAt).const_mul w).const_sub 1
  have hd := (ha.smul ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const (26 / 5 : ℂ))).const_add (26 / 5 : ℂ)
  rw [show fderiv ℝ (pullIn w) z = _ from hd.fderiv, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  have h := mul_pos (pull_slope_pos hw hw1 z.re) (pullFactor_mem hw hw1 z.re).1
  simp [LinearMap.toMatrix_apply]
  nlinarith

include hw hw1 in
/-- The contraction is bijective. -/
theorem bijective_pullIn : Bijective (pullIn w) := by
  set g : ℝ → ℝ := fun x => pullFactor w x * (x - 26 / 5) with hg
  have hgd : ∀ x, HasDerivAt g
      (-(w * deriv (step (18 / 5) 4) x) * (x - 26 / 5) + pullFactor w x * 1) x :=
    fun x => (((hasDerivAt_step _ _ x).const_mul w).const_sub 1).mul
      ((hasDerivAt_id' x).sub_const _)
  have hmono : StrictMono g := strictMono_of_deriv_pos fun x => by
    rw [(hgd x).deriv]
    linarith [pull_slope_pos hw hw1 x]
  have hcont : Continuous g := continuous_iff_continuousAt.2 fun x => (hgd x).continuousAt
  refine ⟨fun z z' e => ?_, fun t => ?_⟩
  · have hx : z.re = z'.re := hmono.injective (by
      have := congrArg Complex.re e
      rw [pullIn_re, pullIn_re] at this
      show pullFactor w z.re * _ = pullFactor w z'.re * _
      linarith)
    have e' : pullFactor w z.re • (z - 26 / 5) = pullFactor w z.re • (z' - 26 / 5) := by
      simpa [pullIn, ← hx] using e
    exact sub_left_inj.1 (smul_right_injective ℂ (pullFactor_mem hw hw1 _).1.ne' e')
  · obtain ⟨x, hx⟩ : ∃ x, g x = t.re - 26 / 5 := by
      have hlo : g (min (18 / 5) t.re) ≤ t.re - 26 / 5 := by
        simp only [hg, pullFactor, step_of_le (by norm_num : (18 / 5 : ℝ) < 4) (min_le_left _ t.re),
          mul_zero, sub_zero, one_mul]
        linarith [min_le_right (18 / 5 : ℝ) t.re]
      have hhi : t.re - 26 / 5 ≤ g (max 4 (26 / 5 + (t.re - 26 / 5) / (1 - w))) := by
        simp only [hg, pullFactor,
          step_of_ge (by norm_num : (18 / 5 : ℝ) < 4) (le_max_left _ _), mul_one]
        have h := le_max_right (4 : ℝ) (26 / 5 + (t.re - 26 / 5) / (1 - w))
        have := mul_le_mul_of_nonneg_left h (sub_nonneg.2 hw1.le)
        rw [mul_add, mul_div_cancel₀ _ (by linarith : 1 - w ≠ 0)] at this
        linarith
      exact intermediate_value_univ _ _ hcont ⟨hlo, hhi⟩
    have ha := (pullFactor_mem hw hw1 x).1.ne'
    set z : ℂ := 26 / 5 + (pullFactor w x)⁻¹ • (t - 26 / 5) with hz
    have hzre : z.re = x := by
      have h1 : x - 26 / 5 = (pullFactor w x)⁻¹ * (t.re - 26 / 5) := by
        rw [← hx, hg, inv_mul_cancel_left₀ ha]
      simp [hz, ← h1]
    refine ⟨z, ?_⟩
    rw [pullIn, hzre, hz, add_sub_cancel_left, smul_inv_smul₀ ha, add_sub_cancel]

include hw hw1 in
/-- The derivative of the capped abscissa is positive. -/
theorem exists_hasDerivAt_cutProfile (x : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (cutProfile w) d x := by
  obtain ⟨d, hd, -, h⟩ := exists_hasDerivAt_capAbove (a := 16 / 5) (η := 1 / 4) (by norm_num) x
  exact ⟨_, by nlinarith, ((hasDerivAt_id' x).const_mul (1 - w)).add (h.const_mul w)⟩

include hw hw1 in
/-- The cap has positive Jacobian. -/
theorem det_fderiv_cutOff_pos (z : ℂ) : 0 < (fderiv ℝ (cutOff w) z).det := by
  obtain ⟨d, hd, h⟩ := exists_hasDerivAt_cutProfile hw hw1 z.re
  have hd' : HasFDerivAt (cutOff w) ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
      ((d • Complex.reCLM).prod Complex.imCLM)) z :=
    Complex.equivRealProdCLM.symm.hasFDerivAt.comp z
      ((h.comp_hasFDerivAt (h₂ := cutProfile w) z Complex.reCLM.hasFDerivAt).prodMk
        Complex.imCLM.hasFDerivAt)
  rw [hd'.fderiv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, hd]

include hw hw1 in
/-- The cap is bijective. -/
theorem bijective_cutOff : Bijective (cutOff w) := by
  have hmono : StrictMono (cutProfile w) := strictMono_of_deriv_pos fun x => by
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_cutProfile hw hw1 x
    rwa [h.deriv]
  have hcont : Continuous (cutProfile w) := continuous_iff_continuousAt.2 fun x =>
    (exists_hasDerivAt_cutProfile hw hw1 x).choose_spec.2.continuousAt
  refine ⟨fun z z' e => Complex.ext (hmono.injective (congrArg Complex.re e :))
    (congrArg Complex.im e :), fun t => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, cutProfile w x = t.re := by
    rcases le_or_gt t.re (16 / 5) with h | h
    · exact ⟨t.re, congrArg Complex.re (cutOff_eq_self w h)⟩
    · have hhi : t.re ≤ cutProfile w (t.re / (1 - w)) := by
        have h1 : t.re ≤ t.re / (1 - w) := by
          rw [le_div_iff₀ (by linarith)]
          nlinarith
        have h2 := lt_capAbove (a := 16 / 5) (η := 1 / 4) (by norm_num) (h.trans_le h1)
        rw [cutProfile, mul_div_cancel₀ _ (by linarith : 1 - w ≠ 0)]
        nlinarith
      have hlo : cutProfile w (16 / 5) ≤ t.re := by
        rw [cutProfile, capAbove_of_le (by norm_num) le_rfl]
        linarith
      exact intermediate_value_univ _ _ hcont ⟨hlo, hhi⟩
  exact ⟨⟨x, t.im⟩, Complex.ext hx rfl⟩

/-! ### The squeeze -/

/-- A smooth family of positive embeddings of the plane, starting at the identity, is followed on
a compact set by an isotopy supported where that set moves. -/
theorem exists_followFamily {κ : ℝ → ℂ → ℂ} (hκ : ContDiff ℝ ∞ fun p : ℝ × ℂ => κ p.1 p.2)
    (hinj : ∀ v, Injective (κ v)) (hdet : ∀ v x, 0 < (fderiv ℝ (κ v) x).det)
    (h0 : ∀ x, κ 0 x = x) {A V : Set ℂ} (hA : IsCompact A) (hV : IsOpen V)
    (hAV : ∀ v, ∀ x ∈ A, κ v x ∈ V) :
    ∃ ψ : SupportedIsotopy 𝓘(ℝ, ℂ) ℂ, ψ.support ⊆ V ∧
      (∀ t x, (∀ v, κ v x = x) → ψ.toFun t x = x) ∧ ∀ x ∈ A, ψ.toFun 1 x = κ 1 x := by
  obtain ⟨ψ, hs, -, hfix, hmv⟩ := SupportedIsotopy.exists_carryOn (κ := κ) (O := univ)
    isOpen_univ (W := univ) isOpen_univ (by simp) hκ.contDiffOn
    (fun p _ q _ e => by
      obtain ⟨h1, h2⟩ := Prod.mk_inj.1 e
      exact Prod.ext h1 (hinj q.1 (by rwa [h1] at h2)))
    (fun p _ => by
      obtain ⟨v, x⟩ := p
      have hd : DifferentiableAt ℝ (fun p : ℝ × ℂ => κ p.1 p.2) (v, x) :=
        hκ.differentiable (by simp) _
      have hF := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℂ) (p := (v, x))).prodMk hd.hasFDerivAt
      rw [show fderiv ℝ (fun p : ℝ × ℂ => (p.1, κ p.1 p.2)) (v, x) = _ from hF.fderiv]
      have hker : Injective ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          (fderiv ℝ (fun p : ℝ × ℂ => κ p.1 p.2) (v, x))) := by
        refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
        obtain ⟨s, u⟩ := q
        obtain ⟨h1, h2⟩ : s = 0 ∧ fderiv ℝ (fun p : ℝ × ℂ => κ p.1 p.2) (v, x) (s, u) = 0 := by
          simpa using hq
        subst h1
        have h3 : HasFDerivAt (κ v) ((fderiv ℝ (fun p : ℝ × ℂ => κ p.1 p.2) (v, x)).comp
            (ContinuousLinearMap.inr ℝ ℝ ℂ)) x :=
          hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right v x)
        have h4 : fderiv ℝ (κ v) x u = 0 := by rw [h3.fderiv]; simpa using h2
        have h5 := ((fderiv ℝ (κ v) x).toContinuousLinearEquivOfDetNeZero (hdet v x).ne').injective
        exact Prod.ext rfl (h5 (a₁ := u) (a₂ := 0) (by simpa using h4))
      exact ⟨hker, (LinearMap.injective_iff_surjective (f := ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        (fderiv ℝ (fun p : ℝ × ℂ => κ p.1 p.2) (v, x))).toLinearMap)).1 hker⟩)
    (zero_le_one' ℝ) hA (subset_univ _) (isClosed_empty (X := ℂ)) hV (fun _ _ _ _ => not_false)
    fun v _ => hAV v
  exact ⟨ψ, hs, fun t x hx => hfix t x fun v _ => ⟨mem_univ _, hx v⟩,
    fun x hx => by simpa [h0] using hmv x hx⟩

/-- The strength of a stage at a time. -/
def strength (v : ℝ) : ℝ := 99 / 100 * Real.smoothTransition v

/-- The strength stays in `[0, 1)`. -/
theorem strength_mem (v : ℝ) : 0 ≤ strength v ∧ strength v < 1 := by
  have h0 := Real.smoothTransition.nonneg v
  have h1 := Real.smoothTransition.le_one v
  constructor <;> · rw [strength]; linarith

/-- The strength is smooth. -/
theorem contDiff_strength : ContDiff ℝ ∞ strength :=
  contDiff_const.mul Real.smoothTransition.contDiff

/-- The full contraction takes the contents of the node into a box. -/
theorem pullIn_bounds {z : ℂ} (hz : z ∈ nodeContent) :
    21 / 10 ≤ (pullIn (99 / 100) z).re ∧ (pullIn (99 / 100) z).re ≤ 263 / 50 ∧
      |(pullIn (99 / 100) z).im| < 11 / 5 := by
  obtain ⟨hn, hre, him⟩ := nodeContent_bounds hz
  obtain ⟨ha, ha1⟩ := pullFactor_mem (w := 99 / 100) (by norm_num) (by norm_num) z.re
  rw [pullIn_re, pullIn_im, abs_mul, abs_of_pos ha]
  rcases le_or_gt z.re 4 with h | h
  · exact ⟨by nlinarith, by nlinarith,
      (mul_le_of_le_one_left (abs_nonneg _) ha1).trans_lt (him h)⟩
  · have hre' := abs_le.1 ((Complex.abs_re_le_norm _).trans hn)
    have him' := (Complex.abs_im_le_norm _).trans hn
    simp only [Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re, Complex.re_ofNat,
      Complex.div_ofNat_im, Complex.im_ofNat, zero_div, zero_sub, abs_neg] at hre' him'
    rw [pullFactor, step_of_ge (by norm_num) h.le]
    exact ⟨by linarith, by linarith, by linarith⟩

include hw hw1 in
/-- The cap leaves no abscissa short of its threshold and enlarges none. -/
theorem cutProfile_bounds (x : ℝ) :
    min x (16 / 5) ≤ cutProfile w x ∧ cutProfile w x ≤ x := by
  have h1 : capAbove (16 / 5) (1 / 4) x ≤ x := capAbove_le_self (by norm_num)
  rcases le_or_gt x (16 / 5) with h | h
  · rw [cutProfile, capAbove_of_le (by norm_num) h, min_eq_left h]
    constructor <;> linarith
  · have h2 := lt_capAbove (η := 1 / 4) (by norm_num) h
    rw [cutProfile, min_eq_right h.le]
    constructor <;> nlinarith

/-- **The squeeze at a node.**  A positive diffeomorphism of the plane, the identity near the
root, takes the contents of a node into the band of the root, and on every compact part of the
contents it is the end of an isotopy inside the plane of the node, or inside any other open set
which is star-shaped about the centre of the node and contains the box beyond the root. -/
theorem exists_nodeSqueeze : ∃ σ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ,
    (∀ z, 0 < (fderiv ℝ σ z).det) ∧ (∀ z : ℂ, z.re ≤ 306 / 100 → σ z = z) ∧
      MapsTo σ nodeContent band ∧
      ∀ U : Set ℂ, IsOpen U →
        (∀ z ∈ U, ∀ a : ℝ, 0 < a → a ≤ 1 → 26 / 5 + a • (z - 26 / 5) ∈ U) →
        (∀ z : ℂ, 17 / 10 < z.re → z.re ≤ 263 / 50 → |z.im| < 11 / 5 → z ∈ U) →
        ∀ C : Set ℂ, IsCompact C → C ⊆ nodeContent ∩ U →
        ∃ ψ : SupportedIsotopy 𝓘(ℝ, ℂ) ℂ,
          ψ.support ⊆ U ∩ {z | 29 / 10 < z.re} ∧
          (∀ z : ℂ, z.re ≤ 306 / 100 → ψ.toFun 1 z = z) ∧ EqOn (ψ.toFun 1) σ C := by
  have e0 : (0 : ℝ) ≤ 99 / 100 := by norm_num
  have e1 : (99 / 100 : ℝ) < 1 := by norm_num
  set f : ℂ → ℂ := fun z => cutOff (99 / 100) (pullIn (99 / 100) z) with hf
  have hp : ContDiff ℝ ∞ (pullIn (99 / 100)) :=
    contDiff_pullIn.comp (contDiff_const.prodMk contDiff_id)
  have hc : ContDiff ℝ ∞ (cutOff (99 / 100)) :=
    contDiff_cutOff.comp (contDiff_const.prodMk contDiff_id)
  have hdet : ∀ z, 0 < (fderiv ℝ f z).det := fun z => by
    rw [show f = cutOff (99 / 100) ∘ pullIn (99 / 100) from rfl,
      fderiv_comp z (hc.differentiable (by simp) _) (hp.differentiable (by simp) z)]
    exact lt_of_lt_of_eq (mul_pos (det_fderiv_cutOff_pos e0 e1 _) (det_fderiv_pullIn_pos e0 e1 z))
      (LinearMap.det_comp _ _).symm
  obtain ⟨σ, hσ⟩ := Manifold.exists_diffeomorph_of_bijective_mfderiv (E := ℂ) (F := ℂ)
    (n := ∞) (f := f) (by simp) (hc.comp hp).contMDiff
    ((bijective_cutOff e0 e1).comp (bijective_pullIn e0 e1)) fun z => by
      rw [mfderiv_eq_fderiv]
      exact ((fderiv ℝ f z).toContinuousLinearEquivOfDetNeZero (hdet z).ne').bijective
  have hσ' : ⇑σ = f := hσ
  refine ⟨σ, by rw [hσ']; exact hdet, fun z hz => ?_, fun z hz => ?_,
    fun U hUo hstar hbox C hC hCN => ?_⟩
  · rw [hσ', hf]
    show cutOff _ (pullIn _ z) = z
    rw [pullIn_eq_self _ (by linarith), cutOff_eq_self _ (by linarith)]
  · obtain ⟨h1, h2, h3⟩ := pullIn_bounds hz
    rw [hσ']
    refine ⟨?_, ?_, h3⟩
    · have := (cutProfile_bounds e0 e1 (pullIn (99 / 100) z).re).1
      show 17 / 10 < cutProfile _ _
      rcases le_total (pullIn (99 / 100) z).re (16 / 5) with h | h
      · rw [min_eq_left h] at this
        linarith
      · rw [min_eq_right h] at this
        linarith
    · show cutProfile _ _ < 7 / 2
      have := capAbove_le (a := 16 / 5) (η := 1 / 4) (x := (pullIn (99 / 100) z).re) (by norm_num)
      rw [cutProfile]
      linarith
  set V : Set ℂ := U ∩ {z | 29 / 10 < z.re}
  have hV : IsOpen V := hUo.inter (isOpen_lt continuous_const Complex.continuous_re)
  set A : Set ℂ := C ∩ {z | 31 / 10 ≤ z.re}
  have hA : IsCompact A := hC.inter_right (isClosed_le continuous_const Complex.continuous_re)
  have hone : strength 1 = 99 / 100 := by
    rw [strength, Real.smoothTransition.one_of_one_le le_rfl, mul_one]
  have hzero : strength 0 = 0 := by
    rw [strength, Real.smoothTransition.zero_of_nonpos le_rfl, mul_zero]
  have hpull : ∀ v, ∀ x ∈ A, pullIn (strength v) x ∈ V ∧ 31 / 10 ≤ (pullIn (strength v) x).re :=
      fun v x hx => by
    obtain ⟨hv0, hv1⟩ := strength_mem v
    obtain ⟨ha, ha1⟩ := pullFactor_mem hv0 hv1 x.re
    have hx' : (31 / 10 : ℝ) ≤ x.re := hx.2
    have hre : 31 / 10 ≤ (pullIn (strength v) x).re := by
      rw [pullIn_re]
      rcases le_total x.re (26 / 5) with h | h <;> nlinarith
    exact ⟨⟨hstar x (hCN hx.1).2 _ ha ha1,
      show 29 / 10 < (pullIn (strength v) x).re by linarith⟩, hre⟩
  obtain ⟨ψ₁, hs₁, hfix₁, hψ₁⟩ := exists_followFamily
    (κ := fun v => pullIn (strength v))
    (contDiff_pullIn.comp ((contDiff_strength.comp contDiff_fst).prodMk contDiff_snd))
    (fun v => (bijective_pullIn (strength_mem v).1 (strength_mem v).2).injective)
    (fun v => det_fderiv_pullIn_pos (strength_mem v).1 (strength_mem v).2)
    (fun x => by simp [hzero, pullIn, pullFactor]) hA hV fun v x hx => (hpull v x hx).1
  obtain ⟨ψ₂, hs₂, hfix₂, hψ₂⟩ := exists_followFamily (κ := fun v => cutOff (strength v))
    (contDiff_cutOff.comp ((contDiff_strength.comp contDiff_fst).prodMk contDiff_snd))
    (fun v => (bijective_cutOff (strength_mem v).1 (strength_mem v).2).injective)
    (fun v => det_fderiv_cutOff_pos (strength_mem v).1 (strength_mem v).2)
    (fun x => by simp [hzero, cutOff, cutProfile]) (hA.image hp.continuous) hV fun v y hy => by
      obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨-, b2, b3⟩ := pullIn_bounds (hCN hx.1).1
      have b1 := (hpull 1 x hx).2
      rw [hone] at b1
      obtain ⟨c1, c2⟩ := cutProfile_bounds (strength_mem v).1 (strength_mem v).2
        (pullIn (99 / 100) x).re
      have c3 : 31 / 10 ≤ cutProfile (strength v) (pullIn (99 / 100) x).re :=
        (le_min b1 (by norm_num)).trans c1
      refine ⟨hbox _ ?_ (c2.trans b2) b3, ?_⟩
      · show 17 / 10 < cutProfile _ _
        linarith
      · show 29 / 10 < cutProfile _ _
        linarith
  have hlow : ∀ z : ℂ, z.re ≤ 31 / 10 → (ψ₁.trans ψ₂).toFun 1 z = z := fun z hz => by
    rw [SupportedIsotopy.trans_toFun, hfix₁ 1 z fun v => pullIn_eq_self _ (by linarith),
      hfix₂ 1 z fun v => cutOff_eq_self _ (by linarith)]
  refine ⟨ψ₁.trans ψ₂, union_subset hs₁ hs₂, fun z hz => hlow z (by linarith), fun z hz => ?_⟩
  rcases le_or_gt z.re (31 / 10) with h | h
  · rw [hlow z h, hσ', hf]
    show z = cutOff _ (pullIn _ z)
    rw [pullIn_eq_self _ (by linarith), cutOff_eq_self _ (by linarith)]
  · have hzA : z ∈ A := ⟨hz, h.le⟩
    rw [SupportedIsotopy.trans_toFun, hψ₁ z hzA, hone, hψ₂ _ (mem_image_of_mem _ hzA), hone, hσ']

end Clasper.RootedSlab
