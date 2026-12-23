/-
Operators on a wide strip of which the potential has the normal zero.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.HiddenEquations
import Canon.Lemmas.FloerAnalysis.SquareStrip.PageOperators
import Canon.Lemmas.FloerAnalysis.SquareStrip.StripFields
import Canon.Lemmas.FloerAnalysis.SquareStrip.TurnedPaths
import Canon.Lemmas.FloerAnalysis.SquareStrip.ZeroFrames
import Canon.Lemmas.FloerAnalysis.SquareStrip.ZeroSigns

/-!
# The normal zero on a wide strip

The potential of the normal zero at `1 / 2`, in a frame which takes the zero away near the edges, is
turned by the half turn of the strip and continued to a wider strip.  With the two equations at the
zero its operator is invertible.  Beside the operator without the zero it becomes complex linear.

## Main definition

* `FloerAnalysis.Orientation.quarterTurn`: the complex structure of the two equations.

## Main result

* `FloerAnalysis.Orientation.becomesLinearBeside_zero`: **the operator becomes complex linear.**
-/

open scoped ContDiff Topology BoundedContinuousFunction RealInnerProductSpace ComplexConjugate
open Set Filter MeasureTheory HeegaardFloer
open FloerAnalysis.StripTurn (turn_turn turn_apply turn_mem_strip_iff contDiff_turn)
open FarFloer.Signs (norm_iteratedFDerivWithin_turn fderivWithin_turn_apply)
open FurtherProofs.InstantonKnot

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- Functions on the plane after the half turn of the strip. -/
private theorem isPlanePath_turnedPath {f : ℂ → EuclideanSpace ℂ (Fin d)}
    {u : SquarePaths (IntervalFunctions d 0 1)} (h : IsPlanePath f u) :
    IsPlanePath (fun z => f (1 - z)) (turnedPath d u) := by
  have h1 : MeasurePreserving (fun s : ℝ => 1 - s) (volume.restrict (Icc 0 1))
      (volume.restrict (Icc 0 1)) := by
    have h2 := (Measure.measurePreserving_sub_left volume (1 : ℝ)).restrict_preimage
      (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
    rwa [preimage_const_sub_Icc, sub_self, sub_zero] at h2
  have h3 := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h
  filter_upwards [coeFn_turnPath (show (-1 : ℝ) * -1 = 1 by norm_num) (flipInterval d) u, h3]
    with t h4 h5
  change turnPath _ (flipInterval d) u t =ᵐ[volume.restrict (Icc 0 1)] _
  rw [h4, neg_one_mul]
  refine (coeFn_flipInterval _).trans ((h1.quasiMeasurePreserving.ae_eq_comp h5).trans
    (.of_forall fun s => congrArg f ?_))
  exact Complex.ext rfl (zero_sub t).symm

/-- The inverse of a change of frame intertwines the potentials in the other order. -/
private theorem Intertwines.inverse {S T W : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : Intertwines T S W) (hW : IsFrameField W) :
    Intertwines S T fun p => Ring.inverse (W p) where
  contDiffOn := hW.hasBoundedDeriv_inverse.1
  commute p hp := commute_inverse (hW.commute hp) (hW.isUnit hp)
  eq p hp := eq_of_comp (C := fun _ => 1) hp hW.hasBoundedDeriv_inverse.1 h.contDiffOn
    (commute_inverse (hW.commute hp) (hW.isUnit hp))
    (fun q hq => (Ring.inverse_mul_cancel _ (hW.isUnit hq)).symm) (hW.isUnit hp) (h.eq p hp) (by
      simp [dbarField])

variable [NeZero d] {a : Fin d → ℝ}

/-- The normal zero in another frame. -/
private theorem intertwines_zero {W T : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hT : Intertwines T (normalPotential a a (1 / 2, 0)) W) (hW : IsFrameField W) :
    Intertwines (fun _ => diagI a) T
      fun p => Ring.inverse (W p) * normalField d (1 / 2, 0) p := by
  rw [← stdPotential_self a]
  exact (intertwines_normal a a (by norm_num)).comp (hT.inverse hW)

omit [NeZero d] in
/-- Fields on the turned strip have bounded derivatives. -/
private theorem HasBoundedDeriv.turned {f : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : HasBoundedDeriv f strip) : HasBoundedDeriv (fun p => f (StripTurn.turn p)) strip := by
  refine ⟨h.1.comp contDiff_turn.contDiffOn fun p hp => turn_mem_strip_iff.2 hp, fun n => ?_⟩
  obtain ⟨C, hC⟩ := h.2 n
  exact ⟨C, fun p hp => (norm_iteratedFDerivWithin_turn f n hp).trans_le
    (hC _ (turn_mem_strip_iff.2 hp))⟩

/-- The normal zero in a frame has bounded derivatives. -/
private theorem hasBoundedDeriv_zero {W : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hW : IsFrameField W) :
    HasBoundedDeriv (fun p => Ring.inverse (W p) * normalField d (1 / 2, 0) p) strip :=
  hW.hasBoundedDeriv_inverse.bilinear (ContinuousLinearMap.mul ℝ _)
    (isInsertion_normal (0 : Fin d → ℝ) 0 (by norm_num)).hasBoundedDeriv uniqueDiffOn_strip

/-- The rotation of pairs of numbers. -/
def quarterTurn : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ :=
  .pi ![-.proj 1, .proj 0]

theorem quarterTurn_quarterTurn (y : Fin 2 → ℝ) : quarterTurn (quarterTurn y) = -y := by
  ext i
  fin_cases i
  · rfl
  · rfl

/-- Multiplication by `i` is an isometry. -/
private theorem inner_smul_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedSpace ℂ E] [SMulCommClass ℂ ℝ E] (x y : E) : ⟪Complex.I • x, Complex.I • y⟫ = ⟪x, y⟫ :=
  LinearIsometry.inner_map_map (⟨DistribSMul.toLinearMap ℝ E Complex.I, fun x => by
    change ‖Complex.I • x‖ = ‖x‖
    rw [norm_smul, Complex.norm_I, one_mul]⟩ : E →ₗᵢ[ℝ] E) x y

private theorem inner_smul_eq_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedSpace ℂ E] [SMulCommClass ℂ ℝ E] (x y : E) :
    ⟪x, Complex.I • y⟫ = -⟪Complex.I • x, y⟫ := by
  rw [← inner_smul_smul x, smul_smul, Complex.I_mul_I, neg_one_smul, inner_neg_right]

omit [NeZero d] in
/-- The two equations are complex linear together. -/
private theorem complexClock_smul {α β : ℝ} (p u : SquarePaths (IntervalFunctions d α β)) :
    complexClock p (Complex.I • u) = quarterTurn (complexClock p u) := by
  ext i
  fin_cases i
  · exact inner_smul_eq_neg p u
  · exact inner_smul_smul p u

/-- The turned test function. -/
private def turnedTest (a : ℝ) (c : ℂ) (z : ℂ) : EuclideanSpace ℂ (Fin d) :=
  -(c • zeroTest d a (1 - z))

private theorem turnedTest_eq_zero (a : ℝ) (c : ℂ) {z : ℂ} (hz : z.re ∉ Ioo (0 : ℝ) 1) :
    turnedTest (d := d) a c z = 0 := by
  rw [turnedTest, zeroTest_eq_zero, smul_zero, neg_zero]
  intro h
  have h1 := (Complex.abs_re_le_norm (1 - z - 1 / 2)).trans_lt (mem_ball_iff_norm.1 h)
  have h2 : |1 - z.re - 1 / 2| < 1 / 8 := by simpa using h1
  obtain ⟨h3, h4⟩ := abs_lt.1 h2
  exact hz ⟨by linarith, by linarith⟩

private theorem isStripTest_turnedTest {α β : ℝ} (hI : Icc (0 : ℝ) 1 ⊆ Icc α β) (a : ℝ) (c : ℂ) :
    IsStripTest α β (turnedTest (d := d) a c) where
  contDiff := (((contDiff_zeroTest a).comp (contDiff_const.sub contDiff_id)).const_smul c).neg
  hasCompactSupport := .intro (isCompact_closedBall (1 / 2 : ℂ) (1 / 8)) fun z hz => by
    rw [turnedTest, zeroTest_eq_zero, smul_zero, neg_zero]
    intro h
    refine hz (Metric.ball_subset_closedBall ?_)
    have h1 : -(z - 1 / 2) = 1 - z - 1 / 2 := by ring
    rw [mem_ball_iff_norm, ← norm_neg, h1]
    exact mem_ball_iff_norm.1 h
  left t := by
    rw [turnedTest_eq_zero, map_zero]
    exact fun h => by linarith [(hI (left_mem_Icc.2 zero_le_one)).1, h.1]
  right t := by
    rw [turnedTest_eq_zero, map_zero]
    exact fun h => by linarith [(hI (right_mem_Icc.2 zero_le_one)).2, h.2]

private theorem fderiv_turnedTest (a : ℝ) (c z v : ℂ) : fderiv ℝ (turnedTest (d := d) a c) z v =
    c • fderiv ℝ (zeroTest d a) (1 - z) v := by
  have h1 := ((contDiff_zeroTest (d := d) a).differentiable (by simp) (1 - z)).hasFDerivAt.comp z
    ((hasFDerivAt_id z).const_sub 1)
  have h2 := congrArg (· v) (h1.const_smul c).neg.fderiv
  refine h2.trans ?_
  change -(c • fderiv ℝ (zeroTest d a) (1 - z) (-v)) = _
  rw [map_neg, smul_neg, neg_neg]

/-- **The equations at the zero** for products with the normal zero. -/
private theorem inner_turnedTest (c z : ℂ) {m : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hm : ∀ v, zeroVector d (a 0) (1 - z) ≠ 0 →
      m v 0 = zeroFunction (1 / 2, 0) ((1 - z).re, (1 - z).im) * v 0) (v : Fin d → ℂ) :
    ⟪c • zeroVector d (a 0) (1 - z), hermitian d (m v)⟫ =
      ⟪turnedTest (a 0) c z, hermitian d (Complex.I • diagI a v)⟫ -
        ⟪fderiv ℝ (turnedTest (a 0) c) z Complex.I +
          Complex.I • fderiv ℝ (turnedTest (a 0) c) z 1, hermitian d v⟫ := by
  obtain ⟨κ, hκ⟩ := exists_zeroTest_eq (d := d) (a 0) (1 - z)
  have h1 := smul_zeroTest_sub (d := d) (a 0) (1 - z)
  have h2 : fderiv ℝ (turnedTest (d := d) (a 0) c) z Complex.I +
      Complex.I • fderiv ℝ (turnedTest (a 0) c) z 1 = c • (a 0 • zeroTest d (a 0) (1 - z) -
        conj (zeroFunction (1 / 2, 0) ((1 - z).re, (1 - z).im)) • zeroVector d (a 0) (1 - z)) := by
    rw [← h1, sub_sub_cancel, fderiv_turnedTest, fderiv_turnedTest, smul_add, smul_comm c]
  obtain ⟨y, hy⟩ : ∃ y : ℂ, zeroVector d (a 0) (1 - z) = y • EuclideanSpace.single 0 1 := ⟨_, rfl⟩
  have h3 : ⟪c • zeroVector d (a 0) (1 - z), hermitian d (m v)⟫ = (conj (c * y) *
      (zeroFunction (1 / 2, 0) ((1 - z).re, (1 - z).im) * v 0)).re := by
    by_cases h : zeroVector d (a 0) (1 - z) = 0
    · have h4 : y = 0 := by simpa [hy] using congrFun (congrArg WithLp.ofLp h) 0
      rw [h, h4, smul_zero, inner_zero_left, mul_zero, map_zero, zero_mul, Complex.zero_re]
    · rw [hy, smul_smul, inner_smul_single, hermitian_apply, hm v h]
  have h4 : a 0 • κ • EuclideanSpace.single (0 : Fin d) (1 : ℂ) =
      (a 0 * κ) • EuclideanSpace.single 0 1 := by rw [← Complex.coe_smul, smul_smul]
  have h5 (x : ℂ) : c • ((a 0 * κ) • EuclideanSpace.single (0 : Fin d) (1 : ℂ) -
      x • y • EuclideanSpace.single 0 1) = (c * (a 0 * κ - x * y)) • EuclideanSpace.single 0 1 := by
    module
  rw [h3, h2, turnedTest, hκ, hy, h4, h5, smul_smul, ← neg_smul, inner_smul_single,
    inner_smul_single, ← Complex.sub_re]
  refine congrArg Complex.re ?_
  simp only [hermitian_apply, diagI, CR.diagTerm_apply, Pi.smul_apply, smul_eq_mul, map_mul,
    map_neg, map_sub, Complex.conj_conj, Complex.conj_ofReal]
  linear_combination (conj c * conj κ * a 0 * v 0) * Complex.I_mul_I

omit [NeZero d] in
private theorem hermitianMap_smul {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : Commute A (Gauge.mulI d)) (x : EuclideanSpace ℂ (Fin d)) :
    hermitianMap A (Complex.I • x) = Complex.I • hermitianMap A x := by
  obtain ⟨v, rfl⟩ := (hermitian d).surjective x
  have h1 (v : Fin d → ℂ) : Complex.I • hermitian d v = hermitian d (Complex.I • v) := rfl
  rw [h1, hermitianMap_apply, hermitianMap_apply, h1, commute_mulI_iff.1 hA]

omit [NeZero d] in
private theorem hermitianMap_mulI (x : EuclideanSpace ℂ (Fin d)) :
    hermitianMap (Gauge.mulI d) x = Complex.I • x := rfl

omit [NeZero d] in
private theorem mulI_mul_mulI : Gauge.mulI d * Gauge.mulI d = -1 :=
  ContinuousLinearMap.ext fun v => by
    change Complex.I • Complex.I • v = -v
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]

omit [NeZero d] in
/-- The equation of a change of frame after the half turn of the strip. -/
private theorem Intertwines.turned {S T Q : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hQ : Intertwines S T Q) {p : ℝ × ℝ} (hp : p ∈ strip) :
    fderivWithin ℝ (fun p => Q (StripTurn.turn p)) strip p (0, 1) -
        Gauge.mulI d * fderivWithin ℝ (fun p => Q (StripTurn.turn p)) strip p (1, 0) +
          -(Gauge.mulI d * -T (StripTurn.turn p)) * Q (StripTurn.turn p) =
      Q (StripTurn.turn p) * -(Gauge.mulI d * -S (StripTurn.turn p)) := by
  have h1 (v : ℝ × ℝ) : fderivWithin ℝ (fun p => Q (StripTurn.turn p)) strip p v =
      -fderivWithin ℝ Q strip (StripTurn.turn p) v := fderivWithin_turn_apply hp v
  have hp' : StripTurn.turn p ∈ strip := turn_mem_strip_iff.2 hp
  have h2 := congrArg (Gauge.mulI d * ·) (hQ.eq _ hp')
  simp only [dbarField, mul_add, ← mul_assoc, mulI_mul_mulI, ← (hQ.commute _ hp').eq] at h2
  simp only [h1, mul_neg, neg_neg, ← mul_assoc, ← h2]
  noncomm_ring

omit [NeZero d] in
private theorem commute_potential {S T W : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : Intertwines T S W) (hW : IsFrameField W) {p : ℝ × ℝ} (hp : p ∈ strip)
    (hS : Commute (S p) (Gauge.mulI d)) : Commute (T p) (Gauge.mulI d) := by
  have h1 := commute_fderivWithin (h.contDiffOn.differentiableOn (by simp)) h.commute hp
  rw [h.eq_inverse_mul hp (hW.isUnit hp)]
  exact (commute_inverse (hW.commute hp) (hW.isUnit hp)).mul_left (((h1 _).add_left
    ((Commute.refl _).mul_left (h1 _))).add_left (hS.mul_left (h.commute p hp)))

omit [NeZero d] in
private theorem commute_diagI_mulI (a : Fin d → ℝ) : Commute (diagI a) (Gauge.mulI d) :=
  commute_mulI_iff.2 fun w => funext fun k => by
    simp only [diagI, CR.diagTerm_apply, Pi.smul_apply, smul_eq_mul]
    ring

private theorem commute_normalPotential (a b : Fin d → ℝ) (p q : ℝ × ℝ) :
    Commute (normalPotential a b p q) (Gauge.mulI d) :=
  (((commute_diagI_mulI a).smul_left _).add_left ((commute_diagI_mulI b).smul_left _)).sub_left
    (commute_firstEntry_mulI _)

omit [NeZero d] in
/-- Multiples of functions on the plane. -/
private theorem isPlanePath_smul {α β : ℝ} (c : ℂ) {f : ℂ → EuclideanSpace ℂ (Fin d)}
    {u : SquarePaths (IntervalFunctions d α β)} (h : IsPlanePath f u) :
    IsPlanePath (fun z => c • f z) (c • u) := by
  filter_upwards [h, Lp.coeFn_smul c u] with t h1 h2
  rw [h2, Pi.smul_apply]
  filter_upwards [h1, Lp.coeFn_smul c (u t)] with s h3 h4
  rw [h4, Pi.smul_apply, h3]

omit [NeZero d] in
/-- The half turn is complex linear. -/
private theorem turnedPath_smul (u : SquarePaths (IntervalFunctions d 0 1)) :
    turnedPath d (Complex.I • u) = Complex.I • turnedPath d u := by
  have h0 : IsPlanePath (fun z => u z.im z.re) u := .of_forall fun t => .rfl
  refine Lp.ext ?_
  filter_upwards [isPlanePath_turnedPath (isPlanePath_smul Complex.I h0),
    isPlanePath_smul Complex.I (isPlanePath_turnedPath h0)] with t h1 h2
  exact Lp.ext (h1.trans h2.symm)

/-- **The equations at the zero** hold for solutions on the page. -/
private theorem complexClock_eq_zero {α β : ℝ} (hαβ : α < β) (hI : Icc (0 : ℝ) 1 ⊆ Icc α β)
    {M A : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
    {Q : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hM : ∀ p ∈ strip, M p = hermitianMap (Q (StripTurn.turn p)))
    (hA : ∀ p ∈ strip, A p = hermitianMap (-(Gauge.mulI d * -diagI a)))
    (hQ : ∀ p ∈ strip, p.1 ∈ Icc (3 / 8 : ℝ) (5 / 8) → p.2 ≤ 1 / 8 →
      Q p = normalField d (1 / 2, 0) p)
    {q : SquarePaths (IntervalFunctions d 0 1)} (hq : IsPlanePath (zeroVector d (a 0)) q)
    {w : IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β}
    (hw : ∀ x, changeInterval α β 0 1 (w x) = 0) {f g : SquarePaths (IntervalFunctions d α β)}
    (hf : greenOperator (timeGreen (intervalInverse α β)) (pageStripTerm α β A) f =
      fibreMul volume 2 (.const ℝ w) g) :
    complexClock q (turnedPath d (fibreMul volume 2 (sliceTerm 0 1 M)
      ((changeInterval α β 0 1).compLpL 2 volume (timeGreen (intervalInverse α β) f)))) = 0 := by
  have key (c : ℂ) : ⟪c • q, turnedPath d (fibreMul volume 2 (sliceTerm 0 1 M)
      ((changeInterval α β 0 1).compLpL 2 volume (timeGreen (intervalInverse α β) f)))⟫ = 0 := by
    rw [← turnedPath_symm, ← LinearIsometryEquiv.inner_map_eq_flip]
    refine (isStripTest_turnedTest hI (a 0) c).inner_eq_zero hαβ hI (fun z hz => ?_)
      (fun z hz x => ?_) (isPlanePath_turnedPath (isPlanePath_smul c hq)) hw hf
    · filter_upwards [(isClosed_Icc.preimage Complex.continuous_re).isOpen_compl.mem_nhds hz]
        with w hw using turnedTest_eq_zero _ _ fun h => hw (Ioo_subset_Icc_self h)
    · obtain ⟨v, rfl⟩ := (hermitian d).surjective x
      have hp : (z.re, z.im) ∈ strip := ⟨hz, mem_univ _⟩
      rw [hM _ hp, hA _ hp, hermitianMap_apply, hermitianMap_apply]
      refine (inner_turnedTest c z (fun w hw => ?_) v).trans ?_
      · have h1 : StripTurn.turn (z.re, z.im) = ((1 - z).re, (1 - z).im) := by
          rw [turn_apply]
          simp
        have h2 : 1 - z ∈ Metric.closedBall (1 / 2 : ℂ) (1 / 8) := by
          by_contra h
          exact hw (by rw [zeroVector, zeroWeight_eq_zero h, map_zero, zero_mul, zero_smul])
        have h3 : |1 - z.re - 1 / 2| ≤ 1 / 8 := by
          simpa using (Complex.abs_re_le_norm (1 - z - 1 / 2)).trans (mem_closedBall_iff_norm.1 h2)
        have h4 : |-z.im| ≤ 1 / 8 := by
          simpa using (Complex.abs_im_le_norm (1 - z - 1 / 2)).trans (mem_closedBall_iff_norm.1 h2)
        obtain ⟨h5, h6⟩ := abs_le.1 h3
        rw [hQ _ (turn_mem_strip_iff.2 hp) (by
          rw [turn_apply]
          constructor <;> linarith) (by
          rw [turn_apply]
          exact (le_abs_self _).trans h4), h1, normalField_apply, if_pos rfl]
      · rw [mul_neg, neg_neg]
        rfl
  ext i
  fin_cases i
  · exact (congrArg (⟪·, _⟫) (one_smul ℂ q)).symm.trans (key 1)
  · exact key Complex.I

/-- **The normal zero on a wide strip**, with the equations at the zero, becomes complex linear
beside the operator without the zero. -/
theorem becomesLinearBeside_zero {α β ℓ : ℝ} {φ φ' : ℝ →ᵇ ℝ} (hαβ : α < β)
    (hI : Icc (0 : ℝ) 1 ⊆ Icc α β) (hφ : ∀ s, HasDerivAt φ (φ' s) s) (hα : φ α = 0)
    (hβ : φ β = 0) (hφ1 : ∀ s ∈ Icc (0 : ℝ) 1, φ s = Real.pi / 2)
    (hφ2 : ∀ s ∈ Icc (0 : ℝ) 1, φ' s = 0) {W T : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hW : IsFrameField W) (hT : Intertwines T (normalPotential a a (1 / 2, 0)) W) (hℓ : 0 < ℓ)
    (hW1 : ∀ p ∈ strip, p.1 ∈ Icc (3 / 8 : ℝ) (5 / 8) → p.2 ≤ 1 / 8 → W p = 1)
    (hW2 : ∀ p ∈ strip, p.1 ≤ ℓ ∨ 1 - ℓ ≤ p.1 → W p = normalField d (1 / 2, 0) p)
    {S A : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
    (hS : ∀ p ∈ strip, S p = hermitianMap (-(Gauge.mulI d * -T (StripTurn.turn p))))
    (hA : ∀ p ∈ strip, A p = hermitianMap (-(Gauge.mulI d * -diagI a)))
    {q : SquarePaths (IntervalFunctions d 0 1)} (hq : IsPlanePath (zeroVector d (a 0)) q)
    {θ : SquarePaths (IntervalFunctions d 0 1) →L[ℝ] Fin 2 → ℝ}
    (hθ : θ = -(complexClock q ∘L (turnedPath d).toContinuousLinearEquiv.toContinuousLinearMap))
    (hi : (clockOperator (timeGreen (intervalInverse α β)) (pageStripTerm α β S)
      (θ ∘L (changeInterval α β 0 1).compLpL 2 volume)).IsInvertible)
    (hi' : (greenOperator (timeGreen (intervalInverse α β)) (pageStripTerm α β A)).IsInvertible) :
    let U := constTurn (phaseTurn (d := d) (α := α) (β := β) (fun _ => 1) φ)
    BecomesLinearBeside (timeGreen (intervalInverse α β))
      (fibreMul volume 2 ((1 / 2 : ℝ) • (U.1 - U⁻¹.1)))
      (fibreMul volume 2 ((1 / 2 : ℝ) • (U.1 + U⁻¹.1)))
      (greenOperator (timeGreen (intervalInverse α β)) (pageStripTerm α β A))
      (greenOperator (timeGreen (intervalInverse α β)) (pageStripTerm α β S))
      (θ ∘L (changeInterval α β 0 1).compLpL 2 volume) quarterTurn := by
  set Q : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fun p => Ring.inverse (W p) * normalField d (1 / 2, 0) p with hQd
  have hQ : Intertwines (fun _ => diagI a) T Q := intertwines_zero hT hW
  have ht (p : ℝ × ℝ) (hp : p ∈ strip) : StripTurn.turn p ∈ strip := turn_mem_strip_iff.2 hp
  obtain ⟨M, M₁, M₂, h1, h2, h3, h4⟩ := exists_pageField (hasBoundedDeriv_zero hW).turned hℓ
    fun p hp h => by
      have h5 : W (StripTurn.turn p) = normalField d (1 / 2, 0) (StripTurn.turn p) :=
        hW2 _ (ht p hp) (by
          rw [FarFloer.Signs.turn_fst]
          exact h.symm.imp (fun h => by linarith) fun h => by linarith)
      rw [← h5, Ring.inverse_mul_cancel _ (hW.isUnit (ht p hp))]
  refine becomesLinearBeside_pageStripTerm hαβ hI hφ hα hβ hφ1 hφ2 (M := M) (M₁ := M₁) (M₂ := M₂)
    (K := M₂ - .const _ (hermitianMap (Gauge.mulI d)) * M₁) (fun s hs t x => ?_)
    (fun s hs t x => ?_) h1 h2 (fun p x => ?_) h3 (fun p x => ?_) (fun s hs t x => ?_)
    quarterTurn_quarterTurn (fun u => ?_) hi hi' fun f g hf => ?_
  · have hp : (s, t) ∈ strip := ⟨hs, mem_univ t⟩
    have h5 := commute_potential hT hW (ht _ hp) (commute_normalPotential _ _ _ _)
    rw [hS _ hp]
    exact hermitianMap_smul ((Commute.refl _).mul_left h5.neg_left).neg_left x
  · rw [hA _ ⟨hs, mem_univ t⟩]
    exact hermitianMap_smul ((Commute.refl _).mul_left (commute_diagI_mulI a).neg_left).neg_left x
  · by_cases hp : p ∈ strip
    · rw [(h4 p hp).1]
      exact hermitianMap_smul (hQ.commute _ (ht p hp)) x
    · have h5 : M p = 1 := h3 p.1 (fun h => hp ⟨Ioo_subset_Icc_self h, mem_univ _⟩) p.2
      rw [h5]
      rfl
  · rfl
  · have hp : (s, t) ∈ strip := ⟨hs, mem_univ t⟩
    obtain ⟨e1, e2, e3⟩ := h4 (s, t) hp
    have e6 : M₂ (s, t) - hermitianMap (Gauge.mulI d) * M₁ (s, t) + S (s, t) * M (s, t) =
        M (s, t) * A (s, t) := by
      rw [e1, e2, e3, hS _ hp, hA _ hp, ← map_mul, ← map_mul, ← map_mul, ← map_sub, ← map_add]
      exact congrArg _ (hQ.turned hp)
    exact DFunLike.congr_fun e6 x
  · rw [hθ]
    change -complexClock q (turnedPath d (Complex.I • u)) =
      quarterTurn (-complexClock q (turnedPath d u))
    rw [turnedPath_smul, complexClock_smul, map_neg]
  · rw [hθ]
    exact neg_eq_zero.2 (complexClock_eq_zero hαβ hI (Q := Q) (fun p hp => (h4 p hp).1) hA
      (fun p hp h h' => by simp only [hQd, hW1 p hp h h', Ring.inverse_one, one_mul]) hq
      (changeInterval_speedTerm hI hφ2) hf)

end FloerAnalysis.Orientation
