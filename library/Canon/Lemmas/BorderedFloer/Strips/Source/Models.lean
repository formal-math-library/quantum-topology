/-
The two local deformations of the projection of a curve to the strip: unfolding a branch point and
moving the height of a level.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Wirtinger
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Models of the deformations of the projection

Near a branch point of order `m` the projection is `z ^ m`; it is deformed to `z ^ m` plus a
polynomial of degree at most `m - 2`, cut off near the edge of a disc.  Near the height of a level
it is composed with a map of the plane that keeps the real part and adds a number to the imaginary
part, cut off near the edge of a disc.  For small parameters both have, where they are not
holomorphic, a conjugate derivative less than half the derivative, and the second is a
homeomorphism.

## Main definitions

* `BorderedFloer.Strips.unfolding`: the deformed power.
* `BorderedFloer.Strips.heightShift`: the cut-off translations.

## Main results

* `BorderedFloer.Strips.eventually_regular_unfolding`,
  `BorderedFloer.Strips.eventually_dist_unfolding_le`.
* `BorderedFloer.Strips.eventually_regular_heightShift`,
  `BorderedFloer.Strips.eventually_isHomeomorph_heightShift`.
-/

open scoped ContDiff Topology NNReal
open Set Filter StableMappingClass.Moduli

noncomputable section

namespace BorderedFloer.Strips

/-- The slices of a smooth family of functions on the plane have Wirtinger derivatives depending
continuously on the parameter and the point. -/
theorem continuous_wirtinger_slice {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → ℂ → ℂ} (hf : ContDiff ℝ 1 fun p : P × ℂ => f p.1 p.2) :
    (Continuous fun p : P × ℂ => wirtinger (f p.1) p.2) ∧
      Continuous fun p : P × ℂ => wirtingerBar (f p.1) p.2 := by
  have hd : ∀ p : P × ℂ, fderiv ℝ (f p.1) p.2 =
      (fderiv ℝ (fun q : P × ℂ => f q.1 q.2) p).comp (ContinuousLinearMap.inr ℝ P ℂ) := fun p => by
    exact (((hf.differentiable one_ne_zero) p).hasFDerivAt.comp p.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).fderiv
  have hc : ∀ v : ℂ, Continuous fun p : P × ℂ => fderiv ℝ (f p.1) p.2 v := fun v => by
    simp only [hd]
    exact ((hf.continuous_fderiv one_ne_zero).clm_comp continuous_const).clm_apply continuous_const
  constructor
  · exact ((hc 1).sub (continuous_const.mul (hc Complex.I))).div_const 2
  · exact ((hc 1).add (continuous_const.mul (hc Complex.I))).div_const 2

/-- A regularity of the slices that holds at the zero parameter on a compact set, and outside it
for all parameters, holds for all small parameters. -/
theorem eventually_regular_slice {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → ℂ → ℂ} (hf : ContDiff ℝ 1 fun p : P × ℂ => f p.1 p.2) {K : Set ℂ} (hK : IsCompact K)
    (h0 : ∀ z ∈ K, wirtingerBar (f 0) z = 0 ∧ wirtinger (f 0) z ≠ 0) :
    ∀ᶠ b in 𝓝 0, ∀ z ∈ K, 2 * ‖wirtingerBar (f b) z‖ < ‖wirtinger (f b) z‖ := by
  refine hK.eventually_forall_of_forall_eventually fun z hz => ?_
  obtain ⟨hc, hc'⟩ := continuous_wirtinger_slice hf
  refine (hc'.norm.const_mul 2).continuousAt.eventually_lt hc.norm.continuousAt ?_
  simp [(h0 z hz).1, (h0 z hz).2]

/-! ### The unfolding of a branch point -/

variable {m : ℕ} (χ : ContDiffBump (0 : ℂ))

/-- The `m`th power deformed by a polynomial of degree at most `m - 2`, cut off by `χ`. -/
def unfolding (m : ℕ) (b : Fin (m - 1) → ℂ) (z : ℂ) : ℂ :=
  z ^ m + (χ z : ℂ) * ∑ j, b j * z ^ (j : ℕ)

/-- The unfolding is smooth in the parameter and the point. -/
theorem contDiff_unfolding :
    ContDiff ℝ ∞ fun p : (Fin (m - 1) → ℂ) × ℂ => unfolding χ m p.1 p.2 := by
  refine (contDiff_snd.pow m).add ((Complex.ofRealCLM.contDiff.comp
    (χ.contDiff.comp contDiff_snd)).mul (ContDiff.sum fun j _ => ?_))
  exact (contDiff_apply ℝ ℂ j).comp contDiff_fst |>.mul (contDiff_snd.pow _)

/-- At the zero parameter the unfolding is the power. -/
@[simp] theorem unfolding_zero : unfolding χ m 0 = fun z => z ^ m := by
  funext z
  simp [unfolding]

/-- Off the disc of the cut-off the unfolding is the power. -/
theorem unfolding_of_rOut_le (b : Fin (m - 1) → ℂ) {z : ℂ} (hz : χ.rOut ≤ ‖z‖) :
    unfolding χ m b z = z ^ m := by
  simp [unfolding, χ.zero_of_le_dist (x := z) (by simpa using hz)]

/-- Near the branch point the unfolding is the polynomial. -/
theorem unfolding_of_le_rIn (b : Fin (m - 1) → ℂ) {z : ℂ} (hz : ‖z‖ ≤ χ.rIn) :
    unfolding χ m b z = z ^ m + ∑ j, b j * z ^ (j : ℕ) := by
  simp [unfolding, χ.one_of_mem_closedBall (x := z) (by simpa using hz)]

/-- Near the branch point the unfolding is holomorphic. -/
theorem differentiableOn_unfolding (b : Fin (m - 1) → ℂ) :
    DifferentiableOn ℂ (unfolding χ m b) (Metric.ball 0 χ.rIn) := by
  refine DifferentiableOn.congr (f := fun z => z ^ m + ∑ j, b j * z ^ (j : ℕ)) ?_
    fun z hz => unfolding_of_le_rIn χ b (mem_ball_zero_iff.1 hz).le
  fun_prop

/-- **Regularity of the unfolding.** For small parameters the conjugate derivative is less than
half the derivative off the inner disc. -/
theorem eventually_regular_unfolding (hm : 0 < m) :
    ∀ᶠ b in 𝓝 0, ∀ z, χ.rIn ≤ ‖z‖ →
      2 * ‖wirtingerBar (unfolding χ m b) z‖ < ‖wirtinger (unfolding χ m b) z‖ := by
  have hpow : ∀ z : ℂ, z ≠ 0 →
      wirtingerBar (fun w : ℂ => w ^ m) z = 0 ∧ wirtinger (fun w : ℂ => w ^ m) z ≠ 0 :=
    fun z hz => by
    obtain ⟨h1, h2⟩ := wirtinger_of_differentiableAt (f := fun w : ℂ => w ^ m) (z := z)
      (by fun_prop)
    refine ⟨h2, ?_⟩
    rw [h1, deriv_pow_field]
    exact mul_ne_zero (Nat.cast_ne_zero.2 hm.ne') (pow_ne_zero _ hz)
  set K := Metric.closedBall (0 : ℂ) χ.rOut \ Metric.ball 0 χ.rIn
  filter_upwards [eventually_regular_slice (f := fun b => unfolding χ m b)
    ((contDiff_unfolding χ).of_le (by simp)) (K := K)
    ((isCompact_closedBall _ _).diff Metric.isOpen_ball) fun z hz => by
      rw [unfolding_zero]
      exact hpow z fun h => hz.2 (by simp [h, χ.rIn_pos])] with b hb z hz
  rcases le_or_gt ‖z‖ χ.rOut with h | h
  · exact hb z ⟨by simpa using h, by simpa using hz⟩
  · have hev : unfolding χ m b =ᶠ[𝓝 z] fun w => w ^ m := by
      filter_upwards [continuous_norm.continuousAt.eventually_mem (isOpen_Ioi.mem_nhds h)] with w hw
      exact unfolding_of_rOut_le χ b (le_of_lt hw)
    have hne : z ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at h
      linarith [χ.rOut_pos]
    simp only [wirtinger, wirtingerBar, hev.fderiv_eq]
    obtain ⟨h1, h2⟩ := hpow z hne
    rw [wirtingerBar] at h1
    rw [wirtinger] at h2
    rw [h1, norm_zero, mul_zero]
    exact norm_pos_iff.2 h2

/-- For small parameters the unfolding is uniformly near the power. -/
theorem eventually_dist_unfolding_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in 𝓝 0, ∀ z, dist (unfolding χ m b z) (z ^ m) ≤ ε := by
  have h : ∀ᶠ b in 𝓝 0, ∀ z ∈ Metric.closedBall (0 : ℂ) χ.rOut,
      dist (unfolding χ m b z) (z ^ m) < ε := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun z _ => ?_
    exact ((contDiff_unfolding χ).continuous.dist
      (continuous_snd.pow m)).continuousAt.eventually_lt continuousAt_const (by simp [hε])
  filter_upwards [h] with b hb z
  rcases le_or_gt ‖z‖ χ.rOut with hz | hz
  · exact (hb z (by simpa using hz)).le
  · simp [unfolding_of_rOut_le χ b hz.le, hε.le]

/-! ### Moving the heights of the levels -/

variable {ι : Type*} [Fintype ι] {c : ι → ℂ} (ψ : ∀ l, ContDiffBump (c l))

/-- The map of the plane adding `b l` to the imaginary part near `c l`, cut off by `ψ l`. -/
def heightShift (b : ι → ℝ) (w : ℂ) : ℂ :=
  w + Complex.I * ((∑ l, b l * ψ l w : ℝ) : ℂ)

/-- The real part is kept. -/
@[simp] theorem re_heightShift (b : ι → ℝ) (w : ℂ) : (heightShift ψ b w).re = w.re := by
  simp [heightShift]

/-- The shift is smooth in the parameter and the point. -/
theorem contDiff_heightShift : ContDiff ℝ ∞ fun p : (ι → ℝ) × ℂ => heightShift ψ p.1 p.2 := by
  refine contDiff_snd.add (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (ContDiff.sum fun l _ => ?_)))
  exact ((contDiff_apply ℝ ℝ l).comp contDiff_fst).mul ((ψ l).contDiff.comp contDiff_snd)

/-- At the zero parameter the shift is the identity. -/
@[simp] theorem heightShift_zero : heightShift ψ 0 = id := by
  funext w
  simp [heightShift]

/-- Off the discs of the cut-offs nothing moves. -/
theorem heightShift_of_forall_le (b : ι → ℝ) {w : ℂ} (hw : ∀ l, (ψ l).rOut ≤ dist w (c l)) :
    heightShift ψ b w = w := by
  simp [heightShift, fun l => (ψ l).zero_of_le_dist (hw l)]

/-- Near one centre, away from the other discs, the shift is the translation. -/
theorem heightShift_of_dist_le (b : ι → ℝ) {l : ι} {w : ℂ} (hw : dist w (c l) ≤ (ψ l).rIn)
    (hsep : ∀ l' ≠ l, (ψ l').rOut ≤ dist w (c l')) :
    heightShift ψ b w = w + Complex.I * b l := by
  rw [heightShift, Finset.sum_eq_single l (fun l' _ hl' => by
    rw [(ψ l').zero_of_le_dist (hsep l' hl'), mul_zero]) (by simp),
    (ψ l).one_of_mem_closedBall hw, mul_one]

/-- **Regularity of the shift.** For small parameters the conjugate derivative is less than half
the derivative everywhere. -/
theorem eventually_regular_heightShift :
    ∀ᶠ b in 𝓝 0, ∀ w, 2 * ‖wirtingerBar (heightShift ψ b) w‖ < ‖wirtinger (heightShift ψ b) w‖ := by
  have hid : ∀ w : ℂ, wirtingerBar (fun z : ℂ => z) w = 0 ∧ wirtinger (fun z : ℂ => z) w ≠ 0 :=
    fun w => by
      obtain ⟨h1, h2⟩ := wirtinger_of_differentiableAt (f := fun z : ℂ => z) (z := w) (by fun_prop)
      exact ⟨h2, by simp [h1]⟩
  filter_upwards [eventually_regular_slice (f := fun b => heightShift ψ b)
    ((contDiff_heightShift ψ).of_le (by simp)) (K := ⋃ l, Metric.closedBall (c l) (ψ l).rOut)
    (isCompact_iUnion fun l => isCompact_closedBall _ _) fun w _ => by
      rw [heightShift_zero]
      exact hid w] with b hb w
  by_cases hw : w ∈ ⋃ l, Metric.closedBall (c l) (ψ l).rOut
  · exact hb w hw
  · have hev : heightShift ψ b =ᶠ[𝓝 w] fun z => z := by
      filter_upwards [(isClosed_iUnion_of_finite fun l =>
        Metric.isClosed_closedBall).isOpen_compl.mem_nhds hw] with z hz
      simp only [mem_compl_iff, mem_iUnion, Metric.mem_closedBall, not_exists, not_le] at hz
      exact heightShift_of_forall_le ψ b fun l => (hz l).le
    simp only [wirtinger, wirtingerBar, hev.fderiv_eq]
    obtain ⟨h1, h2⟩ := hid w
    rw [wirtingerBar] at h1
    rw [wirtinger] at h2
    rw [h1, norm_zero, mul_zero]
    exact norm_pos_iff.2 h2

/-- **The shift is a homeomorphism** for small parameters. -/
theorem eventually_isHomeomorph_heightShift :
    ∀ᶠ b in 𝓝 0, IsHomeomorph (heightShift ψ b) := by
  choose K hK using fun l => (ψ l).contDiff (n := 1).lipschitzWith_of_hasCompactSupport
    (ψ l).hasCompactSupport one_ne_zero
  have hsum : ∀ᶠ b : ι → ℝ in 𝓝 0, ∑ l, |b l| * K l < 1 / 2 :=
    ((continuous_finsetSum _ fun l _ => ((continuous_apply l).abs.mul
      continuous_const)).continuousAt).eventually_lt continuousAt_const (by simp)
  filter_upwards [hsum] with b hb
  set g : ℂ → ℂ := fun w => Complex.I * ((∑ l, b l * ψ l w : ℝ) : ℂ)
  have hg : LipschitzWith (1 / 2) g := by
    refine LipschitzWith.of_dist_le_mul fun w w' => ?_
    rw [dist_eq_norm, show g w - g w' = Complex.I * ((∑ l, b l * (ψ l w - ψ l w') : ℝ) : ℂ) by
      simp only [g, mul_sub, Finset.sum_sub_distrib]; push_cast; ring, norm_mul, Complex.norm_I,
      one_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ l, |b l * (ψ l w - ψ l w')| ≤ ∑ l, |b l| * K l * dist w w' :=
          Finset.sum_le_sum fun l _ => by
            rw [abs_mul, mul_assoc, ← Real.dist_eq]
            exact mul_le_mul_of_nonneg_left ((hK l).dist_le_mul w w') (abs_nonneg _)
      _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist w w' := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (by simpa using hb.le) dist_nonneg
  have hform : heightShift ψ b = fun w => w + g w := rfl
  have hanti : AntilipschitzWith 2 (heightShift ψ b) := by
    refine AntilipschitzWith.of_le_mul_dist fun w w' => ?_
    have h1 := hg.dist_le_mul w w'
    rw [dist_eq_norm, dist_eq_norm] at h1 ⊢
    rw [hform]
    have h2 := norm_sub_norm_le (w - w') (-(g w - g w'))
    rw [norm_neg, sub_neg_eq_add, show w - w' + (g w - g w') = w + g w - (w' + g w') by ring] at h2
    push_cast at h1 ⊢
    linarith
  have hsurj : Function.Surjective (heightShift ψ b) := fun y => by
    have hT : ContractingWith (1 / 2 : ℝ≥0) fun w => y - g w :=
      ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w w' => by
        rw [dist_sub_left]
        exact hg.dist_le_mul w w'⟩
    refine ⟨hT.fixedPoint _, ?_⟩
    have h := hT.fixedPoint_isFixedPt
    simp only [Function.IsFixedPt] at h
    rw [hform]
    exact eq_sub_iff_add_eq.1 h.symm
  refine isHomeomorph_iff_exists_inverse.2 ⟨(contDiff_heightShift ψ).continuous.comp
    (continuous_const.prodMk continuous_id), Function.invFun (heightShift ψ b),
    Function.leftInverse_invFun hanti.injective, Function.rightInverse_invFun hsurj, ?_⟩
  exact (hanti.to_rightInverse (Function.rightInverse_invFun hsurj)).continuous

end BorderedFloer.Strips
