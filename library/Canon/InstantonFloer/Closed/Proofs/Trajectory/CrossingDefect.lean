/-
Frame Hessians under conjugations by converging gauge transformations.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FrameContinuity
import Canon.InstantonFloer.Closed.Proofs.Trajectory.CrossingFields
import Canon.InstantonFloer.Closed.Proofs.Trajectory.CrossingOrders
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.RotatedOperators
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.InteriorAbsorption
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MovingVelocity

/-!
# Frame Hessians under conjugations

Conjugation by a gauge transformation `g` moves the Hessian of a frame `f'`, read on the fields
of `f`, by the brackets with the form `g⁻¹ dg` in the frame `f'`.  For gauge transformations with
a limit the conjugations carry the Hessians of a path of frames to themselves up to a defect of
order zero, uniformly on compact sets of times, and approximants of the limit and of the form
`φ⁻¹ dφ` bounded in an order bound the defect in that order.

## Main results

* `FarTopology.InstantonClosed.mulEndField_frameHessian`: one gauge transformation.
* `FarTopology.InstantonClosed.IsGaugeLimit.exists_frameDefect`: the defect of a limit.
* `FarTopology.InstantonClosed.IsGaugeLimit.exists_sum_sq_frameDefect_one_le`: the order one.
* `FarTopology.InstantonClosed.IsGaugeLimit.exists_sum_sq_pow_frameDefect_le`: the orders from two.
-/

open Set Module MeasureTheory Filter InstantonFloer.Closed UniformSpace
open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder (frameFields frameHessian hessianBracket bracketMap)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The transitions to a smooth path of frames from any frame are smooth. -/
theorem IsSmoothFramePath.isSmoothFamily_transition {e : OrientedFrame o}
    {F : ℝ → OrientedFrame o} (hF : IsSmoothFramePath e F) (f : OrientedFrame o) (a b : Fin 3) :
    IsSmoothFamily fun t x => f.transition (F t) x a b := by
  intro p
  refine ContMDiffAt.congr_of_eventuallyEq
    (f := fun q : ℝ × M => ∑ c, e.transition (F q.1) q.2 a c * f.transition e q.2 c b) ?_
    (Eventually.of_forall fun q => transition_apply_eq_sum e f (F q.1) q.2 a b)
  exact contMDiffAt_finsetSum fun c _ => (hF.smooth a c p).mul
    ((contMDiff_transition f e c b).contMDiffAt.comp p contMDiffAt_snd)

/-- The brackets with a form given in the frame `f` and read in the frame `f'`. -/
def frameBracket (f f' : OrientedFrame o) (w : Form M) (x : M) :
    imaginaryValues →L[ℝ] imaginaryValues :=
  ∑ a, ∑ b, f.transition f' x a b • hessianBracket (componentInclusion a.succ (w b x))

variable {f : OrientedFrame o}

/-- They depend linearly on the form. -/
theorem frameBracket_sub (f' : OrientedFrame o) (w w' : Form M) (x : M) :
    frameBracket f f' (w - w') x = frameBracket f f' w x - frameBracket f f' w' x := by
  simp only [frameBracket, Pi.sub_apply, map_sub, smul_sub, Finset.sum_sub_distrib]

/-- They are smooth for a smooth form. -/
theorem contMDiff_frameBracket (f' : OrientedFrame o) {w : Form M}
    (hw : ∀ b, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (w b)) :
    ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞ (frameBracket f f' w) :=
  contMDiff_finsetSum fun a _ => contMDiff_finsetSum fun b _ =>
    (contMDiff_transition f f' a b).smul
      (((hessianBracket.comp (componentInclusion a.succ)).contMDiff).comp (hw b))

/-- They are continuous for a continuous form. -/
theorem continuous_frameBracket (f' : OrientedFrame o) {w : Form M}
    (hw : ∀ b, Continuous (w b)) : Continuous (frameBracket f f' w) :=
  continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    (contMDiff_transition f f' a b).continuous.smul
      ((hessianBracket.comp (componentInclusion a.succ)).continuous.comp (hw b))

variable [MeasurableSpace M] [BorelSpace M]

omit [MeasurableSpace M] [BorelSpace M] in
/-- Read on a form of a frame they are the brackets with its field in the other frame. -/
theorem frameBracket_eq (f' : OrientedFrame o) {w : Form M}
    (hw : IsConnection (matForm (f.transition f') w)) (x : M) :
    frameBracket f f' w x = hessianBracket (formField f (matForm (f.transition f') w) hw x) := by
  have h : ∀ a, ∑ b, f.transition f' x a b • hessianBracket (componentInclusion a.succ (w b x)) =
      hessianBracket (componentInclusion a.succ (matForm (f.transition f') w a x)) := fun a => by
    simp only [matForm, map_sum, map_smul]
  rw [frameBracket, congrFun (coe_formField (matForm (f.transition f') w) hw) x]
  simp only [h, Fin.sum_univ_three, Pi.add_apply, map_add]
  rfl

variable [CompactSpace M]

/-- The square mean of a difference through a third function. -/
theorem meanNorm_sub_le_of_center (e : OrientedFrame o) {V : Type*} [NormedAddCommGroup V]
    {u v w : M → V} (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    meanNorm e.toFun (u - v) ≤ meanNorm e.toFun (u - w) + meanNorm e.toFun (v - w) := by
  rw [show u - v = (u - w) + -(v - w) by abel]
  refine (meanNorm_add_le e.isFrame (hu.sub hw) (hv.sub hw).neg).trans (add_le_add le_rfl ?_)
  exact (meanNorm_le_mul e.isFrame (hv.sub hw) zero_le_one fun x => by
    rw [Pi.neg_apply, norm_neg, one_mul]).trans_eq (one_mul _)

/-- The square mean of a function through another one. -/
theorem meanNorm_le_center_add (e : OrientedFrame o) {V : Type*} [NormedAddCommGroup V]
    {u w : M → V} (hu : Continuous u) (hw : Continuous w) :
    meanNorm e.toFun u ≤ meanNorm e.toFun w + meanNorm e.toFun (u - w) := by
  have h := meanNorm_add_le e.isFrame hw (hu.sub hw)
  rwa [show w + (u - w) = u by abel] at h

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- Conjugation by a gauge transformation carries the extended Hessian to that at the transform. -/
theorem mulEndField_extendedHessianEnd {e : OrientedFrame o} {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) {A : Form M} (hA : IsConnection A) (u : PairFields e) :
    mulEndField e.isFrame (conjEndField g) (contMDiff_conjEndField hg.1)
        (extendedHessianEnd hA u) =
      extendedHessianEnd (isConnection_gaugeTransform e hg hA)
        (mulEndField e.isFrame (conjEndField g) (contMDiff_conjEndField hg.1) u) := by
  refine toPair_injective ?_
  rw [toPair_mulEndField hg.1, toPair_extendedHessianEnd, toPair_extendedHessianEnd,
    toPair_mulEndField hg.1, extendedHessian_gaugeTransform e hg A (isSmoothPair_toPair u)]

/-- **Conjugation moves the Hessian of a frame by a bracket.** -/
theorem mulEndField_frameHessian (f' : OrientedFrame o) {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M)
    (z : PairFields f) :
    mulEndField f.isFrame (conjEndField g) (contMDiff_conjEndField hg.1) (frameHessian f f' z) =
      frameHessian f f' (mulEndField f.isFrame (conjEndField g) (contMDiff_conjEndField hg.1) z) +
        bracketMap (formField f (matForm (f.transition f') (gaugeTransform f g 0))
            (isConnection_matForm f f' (isConnection_gaugeTransform f hg isConnection_trivial)))
          (mulEndField f.isFrame (conjEndField g) (contMDiff_conjEndField hg.1) z) := by
  set w := matForm (f.transition f') (gaugeTransform f g 0)
  have hw : IsConnection w :=
    isConnection_matForm f f' (isConnection_gaugeTransform f hg isConnection_trivial)
  have hw' : gaugeTransform f' g 0 = 0 + w := by
    have h0 : matForm (f.transition f') (0 : Form M) = 0 := by
      funext a x; simp [matForm]
    have h := gaugeTransform_matForm f f' g 0
    rw [h0] at h
    rw [zero_add, h]
  have hcongr : ∀ {A A' : Form M} (hA : IsConnection A) (hA' : IsConnection A'), A = A' →
      ∀ u : PairFields f', extendedHessianEnd hA u = extendedHessianEnd hA' u :=
    fun _ _ h u => by subst h; rfl
  obtain ⟨u, rfl⟩ := (frameFields f f').surjective z
  have hmul : ∀ v : PairFields f',
      mulEndField f.isFrame (conjEndField g) (contMDiff_conjEndField hg.1) (frameFields f f' v) =
        frameFields f f' (mulEndField f'.isFrame (conjEndField g)
          (contMDiff_conjEndField hg.1) v) := fun v => FrameFields.ext' <| funext fun x => by simp
  set v := mulEndField f'.isFrame (conjEndField g) (contMDiff_conjEndField hg.1) u
  have hbr : bracketMap (formField f w hw) (frameFields f f' v) =
      frameFields f f' (bracketMap (formField f' w hw) v) := FrameFields.ext' <| funext fun x => by
    have h : formField f w hw x = formField f' w hw x := by
      rw [congrFun (coe_formField (e := f) w hw) x, congrFun (coe_formField (e := f') w hw) x]
    simp [h]
  rw [Cylinder.frameHessian_apply, LinearIsometryEquiv.symm_apply_apply, hmul, hmul,
    Cylinder.frameHessian_apply, LinearIsometryEquiv.symm_apply_apply,
    mulEndField_extendedHessianEnd hg isConnection_trivial, hcongr _ (isConnection_trivial.add hw) hw',
    Cylinder.extendedHessianEnd_add, map_add, hbr]

variable [T2Space M] {F : ℝ → OrientedFrame o}
  (hT : ∀ a b, IsSmoothFamily fun t x => f.transition (F t) x a b) {K : Set ℝ} (hK : IsCompact K)

include hT hK

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- The brackets are bounded pointwise by the form, uniformly on a compact set of times. -/
theorem exists_norm_frameBracket_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ K, ∀ (w : Form M) x,
    ‖frameBracket f (F t) w x‖ ≤ C * ∑ b, ‖w b x‖ := by
  choose T hT' using fun a b => (hK.prod (isCompact_univ (X := M))).exists_bound_of_continuousOn
    (hT a b).continuous.continuousOn
  set β : Fin 3 → ℍ[ℝ] →L[ℝ] _ := fun a => hessianBracket.comp (componentInclusion a.succ)
  refine ⟨∑ a, ∑ b, |T a b| * ‖β a‖, by positivity, fun t ht w x => ?_⟩
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [norm_smul, mul_assoc]
  exact mul_le_mul ((hT' a b (t, x) ⟨ht, trivial⟩).trans (le_abs_self _))
    (((β a).le_opNorm _).trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun b => ‖w b x‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)) (norm_nonneg _)))
    (norm_nonneg _) (abs_nonneg _)

omit [T2Space M] in
/-- Combinations of images of a form by the transitions are bounded in every order by the form,
uniformly on a compact set of times. -/
theorem exists_jetNorm_transition_sum_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (β : Fin 3 → ℍ[ℝ] →L[ℝ] V) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ K, ∀ w : Form M,
    (∀ b, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (w b)) →
      jetNorm f.toFun n (fun x => ∑ a, ∑ b, f.transition (F t) x a b • β a (w b x)) ≤
        C * formJet f n w := by
  choose T hT0 hT' using fun a b => exists_jetNorm_family_smul_le f (P := V) hK
    (φ := fun t x => f.transition (F t) x a b) (hT a b) n
  refine ⟨∑ a, ∑ b, T a b * ‖β a‖,
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (hT0 a b) (norm_nonneg (β a)), fun t ht w hw => ?_⟩
  have hs : ∀ a b, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞
      fun x => f.transition (F t) x a b • β a (w b x) := fun a b =>
    (contMDiff_transition f (F t) a b).smul ((β a).contMDiff.comp (hw b))
  rw [show (fun x => ∑ a, ∑ b, f.transition (F t) x a b • β a (w b x)) = ∑ p : Fin 3 × Fin 3,
      fun x => f.transition (F t) x p.1 p.2 • β p.1 (w p.2 x) from funext fun x => by
    simp only [Finset.sum_apply, Fintype.sum_prod_type]]
  refine (jetNorm_sum_le f.isFrame n Finset.univ (fun p : Fin 3 × Fin 3 => hs p.1 p.2)).trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [mul_assoc]
  exact (hT' a b t ht _ ((β a).contMDiff.comp (hw b))).trans (mul_le_mul_of_nonneg_left
    ((jetNorm_clm_le f.isFrame (β a) n (hw b)).trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun b => jetNorm f.toFun n (w b))
        (fun _ _ => jetNorm_nonneg n _) (Finset.mem_univ b)) (norm_nonneg _))) (hT0 a b))

omit [T2Space M] in
/-- The brackets are bounded in every order by the form, uniformly on a compact set of times. -/
theorem exists_jetNorm_frameBracket_le (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ K, ∀ w : Form M,
    (∀ b, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (w b)) →
      jetNorm f.toFun n (frameBracket f (F t) w) ≤ C * formJet f n w :=
  exists_jetNorm_transition_sum_le hT hK
    (fun a => hessianBracket.comp (componentInclusion a.succ)) n

omit hT hK

namespace IsGaugeLimit

variable {g : ℕ → M → ℍ[ℝ]} {φ : M → ℍ[ℝ]} {η : Fin 3 → M → ℍ[ℝ]} (hg : IsGaugeLimit f g φ η)

include hg hT hK

omit [T2Space M] in
/-- **Approximants of the defect**: brackets with approximants of `φ⁻¹ dφ` of fields conjugated
by approximants of `φ` tend in square mean to those with the limits. -/
theorem tendsto_meanNorm_frameBracket {t : ℝ} (ht : t ∈ K) {χ : ℕ → M → ℍ[ℝ]}
    (hχ : ∀ m, Continuous (χ m)) {S : ℝ} (hS : ∀ m x, ‖χ m x‖ ≤ S)
    (hlim : Tendsto (fun m => meanNorm f.toFun (χ m - φ)) atTop (𝓝 0)) {w : ℕ → Form M}
    (hw : ∀ m b, Continuous (w m b)) (hwlim : ∀ b, Tendsto
      (fun m => meanNorm f.toFun (w m b - fun x => star (φ x) * η b x)) atTop (𝓝 0))
    (z : PairFields f) :
    Tendsto (fun m => meanNorm f.toFun
      ((fun x => frameBracket f (F t) (w m) x (conjEndField (χ m) x (z x))) -
        fun x => frameBracket f (F t) (fun b y => star (φ y) * η b y) x
          (conjEndField φ x (z x)))) atTop (𝓝 0) := by
  set w₀ : Form M := fun b y => star (φ y) * η b y
  have hw₀ : ∀ b, Continuous (w₀ b) := fun b => hg.continuous.star.mul (hg.continuous_deriv b)
  obtain ⟨CT, hCT, hT'⟩ := exists_norm_frameBracket_le hT hK
  choose W hW using fun b =>
    (isCompact_univ (X := M)).exists_bound_of_continuousOn (hw₀ b).continuousOn
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    z.contMDiff.continuous.continuousOn
  have hS' : ∀ m x, ‖χ m x‖ ≤ |S| := fun m x => (hS m x).trans (le_abs_self S)
  have hz : ∀ x, ‖z x‖ ≤ |B| := fun x => (hB x (mem_univ x)).trans (le_abs_self B)
  have hconj : ∀ m x, ‖conjEndField (χ m) x (z x)‖ ≤ ‖conjPairValue‖ * |S| * |S| * |B| :=
    fun m x => (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      ((conjPairValue.le_opNorm₂ _ _).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (hS' m x) (norm_nonneg _)) (hS' m x) (norm_nonneg _)
        (by positivity))) (hz x) (norm_nonneg _) (by positivity))
  set a₁ := CT * (‖conjPairValue‖ * |S| * |S| * |B|)
  set a₂ := CT * (∑ b, |W b|) * (‖conjPairValue‖ * (|S| + 1) * |B|)
  have hsum := (tendsto_finsetSum Finset.univ fun b _ => (hwlim b).const_mul a₁).add
    (hlim.const_mul a₂)
  refine squeeze_zero (fun m => ENNReal.toReal_nonneg) (g := fun m =>
      (∑ b, a₁ * meanNorm f.toFun (w m b - w₀ b)) + a₂ * meanNorm f.toFun (χ m - φ)) (fun m => ?_)
    (by simpa using hsum)
  have hd : ∀ b, Continuous (w m b - w₀ b) := fun b => (hw m b).sub (hw₀ b)
  have hc₁ : Continuous fun x => frameBracket f (F t) (w m - w₀) x (conjEndField (χ m) x (z x)) :=
    (continuous_frameBracket (F t) hd).clm_apply
      (((conjPairValue.continuous.comp (hχ m)).clm_apply (hχ m)).clm_apply z.contMDiff.continuous)
  have hc₂ : Continuous fun x => frameBracket f (F t) w₀ x
      (conjEndField (χ m) x (z x) - conjEndField φ x (z x)) :=
    (continuous_frameBracket (F t) hw₀).clm_apply
      ((((conjPairValue.continuous.comp (hχ m)).clm_apply (hχ m)).clm_apply
        z.contMDiff.continuous).sub (((conjPairValue.continuous.comp hg.continuous).clm_apply
          hg.continuous).clm_apply z.contMDiff.continuous))
  rw [show ((fun x => frameBracket f (F t) (w m) x (conjEndField (χ m) x (z x))) -
      fun x => frameBracket f (F t) w₀ x (conjEndField φ x (z x))) =
      (fun x => frameBracket f (F t) (w m - w₀) x (conjEndField (χ m) x (z x))) +
        fun x => frameBracket f (F t) w₀ x
          (conjEndField (χ m) x (z x) - conjEndField φ x (z x)) from funext fun x => by
    simp only [Pi.add_apply, Pi.sub_apply, frameBracket_sub, _root_.sub_apply, map_sub]
    abel]
  refine (meanNorm_add_le f.isFrame hc₁ hc₂).trans (add_le_add ?_ ?_)
  · refine (meanNorm_le_mul f.isFrame (g := fun x => ∑ b, ‖(w m b - w₀ b) x‖)
      (continuous_finsetSum Finset.univ fun b _ => (hd b).norm)
      (show 0 ≤ a₁ by positivity) fun x => ?_).trans ?_
    · rw [Real.norm_of_nonneg (Finset.sum_nonneg fun b _ => norm_nonneg _)]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul (hT' t ht _ x) (hconj m x)
        (norm_nonneg _) (by positivity)).trans_eq ?_)
      simp only [a₁, Pi.sub_apply]
      ring
    · rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [show (fun x => ∑ b, ‖(w m b - w₀ b) x‖) = (fun x => ‖(w m 0 - w₀ 0) x‖) +
        (fun x => ‖(w m 1 - w₀ 1) x‖) + fun x => ‖(w m 2 - w₀ 2) x‖ from
          funext fun x => Fin.sum_univ_three _, Fin.sum_univ_three]
      have hn : ∀ b, meanNorm f.toFun (fun x => ‖(w m b - w₀ b) x‖) ≤
          meanNorm f.toFun (w m b - w₀ b) := fun b =>
        (meanNorm_le_mul f.isFrame (hd b) zero_le_one fun x => by simp).trans_eq (one_mul _)
      exact (meanNorm_add_le f.isFrame ((hd 0).norm.add (hd 1).norm) (hd 2).norm).trans
        (add_le_add ((meanNorm_add_le f.isFrame (hd 0).norm (hd 1).norm).trans
          (add_le_add (hn 0) (hn 1))) (hn 2))
  · refine meanNorm_le_mul f.isFrame ((hχ m).sub hg.continuous) (by positivity) fun x => ?_
    refine (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul ((hT' t ht _ x).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ =>
        (hW b x (mem_univ x)).trans (le_abs_self _)) hCT))
      (norm_bilin_diag_apply_sub_le conjPairValue (hS' m x) (hg.norm_eq_one x).le (hz x))
      (norm_nonneg _) (by positivity)).trans_eq ?_)
    simp only [a₂, Pi.sub_apply]
    ring

omit hT hK in
omit [T2Space M] in
/-- The forms `g⁻¹ dg` tend in square mean to `φ⁻¹ dφ`. -/
theorem tendsto_meanNorm_gaugeTransform_zero (a : Fin 3) :
    Tendsto (fun m => meanNorm f.toFun
      (gaugeTransform f (g m) 0 a - fun x => star (φ x) * η a x)) atTop (𝓝 0) := by
  obtain ⟨W, hW⟩ := (isCompact_univ (X := M)).exists_bound_of_continuousOn
    (hg.continuous_deriv a).continuousOn
  refine squeeze_zero (fun m => ENNReal.toReal_nonneg) (g := fun m =>
      1 * meanNorm f.toFun (Manifold.frameDeriv f.toFun a (g m) - η a) +
        |W| * meanNorm f.toFun (g m - φ)) (fun m => ?_)
    (by simpa using ((hg.tendsto_deriv a).const_mul 1).add (hg.tendsto.const_mul |W|))
  have hgm := hg.mem_gaugeGroup m
  have hd : Continuous (Manifold.frameDeriv f.toFun a (g m) - η a) :=
    (contMDiff_frameDeriv' f.isFrame a hgm.1).continuous.sub (hg.continuous_deriv a)
  have hs : Continuous (g m - φ) := hgm.1.continuous.sub hg.continuous
  rw [show (gaugeTransform f (g m) 0 a - fun x => star (φ x) * η a x) =
      (fun x => star (g m x) * (Manifold.frameDeriv f.toFun a (g m) - η a) x) +
        fun x => star ((g m - φ) x) * η a x from funext fun x => by
    simp only [gaugeTransform, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, mul_zero, zero_mul,
      zero_add, inv_eq_star_of_mem_gaugeGroup hgm, OrientedFrame.deriv, star_sub, mul_sub, sub_mul]
    abel]
  refine (meanNorm_add_le f.isFrame (hgm.1.continuous.star.mul hd)
    (hs.star.mul (hg.continuous_deriv a))).trans (add_le_add ?_ ?_)
  · exact meanNorm_le_mul f.isFrame hd zero_le_one fun x => by simp [hgm.2 x]
  · refine meanNorm_le_mul f.isFrame hs (abs_nonneg W) fun x => ?_
    rw [Pi.mul_apply, norm_mul, norm_star, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hW x (mem_univ x)).trans (le_abs_self W)) (norm_nonneg _)

variable {G : PairFields f →L[ℝ] Completion (PairFields f)} (hG : hg.HasLimitMap G)
  {ι : Type*} {b : HilbertBasis ι ℝ (Completion (PairFields f))} {ek : ι → PairFields f}
  (hek : ∀ k, (ek k : Completion (PairFields f)) = b k)

include hG hek

/-- The coefficients of the defect are the limits of those of any approximants. -/
theorem tendsto_inner_frameDefect {t : ℝ} (ht : t ∈ K) {χ : ℕ → M → ℍ[ℝ]}
    (hχ : ∀ m, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (χ m)) {S : ℝ} (hS : ∀ m x, ‖χ m x‖ ≤ S)
    (hlim : Tendsto (fun m => meanNorm f.toFun (χ m - φ)) atTop (𝓝 0)) {w : ℕ → Form M}
    (hw : ∀ m b, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (w m b)) (hwlim : ∀ b, Tendsto
      (fun m => meanNorm f.toFun (w m b - fun x => star (φ x) * η b x)) atTop (𝓝 0))
    (k : ι) (z : PairFields f) :
    Tendsto (fun m => ⟪b k, ((mulEndField f.isFrame (frameBracket f (F t) (w m))
        (contMDiff_frameBracket (F t) (hw m)) (mulEndField f.isFrame (conjEndField (χ m))
          (contMDiff_conjEndField (hχ m)) z) : PairFields f) : Completion (PairFields f))⟫) atTop
      (𝓝 (⟪b k, G (frameHessian f (F t) z)⟫ -
        ⟪(frameHessian f (F t) (ek k) : Completion (PairFields f)), G z⟫)) := by
  have hgm := hg.mem_gaugeGroup
  set w' : ℕ → Form M := fun m => gaugeTransform f (g m) 0
  have hwc : ∀ m, IsConnection (w' m) := fun m =>
    isConnection_gaugeTransform f (hgm m) isConnection_trivial
  set u : ℕ → PairFields f := fun m => mulEndField f.isFrame (frameBracket f (F t) (w m))
    (contMDiff_frameBracket (F t) (hw m)) (mulEndField f.isFrame (conjEndField (χ m))
      (contMDiff_conjEndField (hχ m)) z)
  set v : ℕ → PairFields f := fun m => mulEndField f.isFrame (frameBracket f (F t) (w' m))
    (contMDiff_frameBracket (F t) fun b => (hwc m b).1) (hg.conjMap m z)
  have hv : Tendsto (fun m => ⟪b k, (v m : Completion (PairFields f))⟫) atTop
      (𝓝 (⟪b k, G (frameHessian f (F t) z)⟫ -
        ⟪(frameHessian f (F t) (ek k) : Completion (PairFields f)), G z⟫)) := by
    refine (((tendsto_const_nhds (x := b k)).inner (hG (frameHessian f (F t) z))).sub
      ((tendsto_const_nhds (x := ((frameHessian f (F t) (ek k) : PairFields f) :
        Completion (PairFields f)))).inner (hG z))).congr fun m => ?_
    have hvm : v m = bracketMap (formField f (matForm (f.transition (F t)) (w' m))
        (isConnection_matForm f (F t) (hwc m))) (hg.conjMap m z) :=
      FrameFields.ext' <| funext fun x => by
        simp only [v, mulEndField_apply, Cylinder.bracketMap_apply,
          frameBracket_eq (F t) (isConnection_matForm f (F t) (hwc m))]
    rw [hvm, ← hek, Completion.inner_coe, Completion.inner_coe, Completion.inner_coe,
      Cylinder.inner_frameHessian, conjMap, mulEndField_frameHessian (F t) (hgm m),
      inner_add_right, add_sub_cancel_left]
  have h1 := tendsto_meanNorm_frameBracket hT hK hg ht (fun m => (hχ m).continuous) hS hlim
    (fun m b => (hw m b).continuous) hwlim z
  have h2 := tendsto_meanNorm_frameBracket hT hK hg ht (fun m => (hgm m).1.continuous)
    (fun m x => ((hgm m).2 x).le) hg.tendsto (fun m b => (hwc m b).1.continuous)
    hg.tendsto_meanNorm_gaugeTransform_zero z
  have hdiff : Tendsto (fun m => ((u m : Completion (PairFields f)) - v m)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m => ?_) (by simpa using h1.add h2)
    rw [← Completion.coe_sub, Completion.norm_coe, FrameFields.norm_eq, FrameFields.coe_sub]
    set w₀ : M → imaginaryValues := fun x =>
      frameBracket f (F t) (fun b y => star (φ y) * η b y) x (conjEndField φ x (z x))
    have hw₀ : Continuous w₀ :=
      (continuous_frameBracket (F t) fun b => hg.continuous.star.mul
        (hg.continuous_deriv b)).clm_apply
        (((conjPairValue.continuous.comp hg.continuous).clm_apply hg.continuous).clm_apply
          z.contMDiff.continuous)
    exact meanNorm_sub_le_of_center f (u m).contMDiff.continuous (v m).contMDiff.continuous hw₀
  refine (hv.add (by simpa using (tendsto_const_nhds (x := b k)).inner hdiff)).congr' ?_ |>.trans
    (by simp)
  exact Eventually.of_forall fun m => by simp only [inner_sub_right, u]; ring

/-- **The defect of the Hessians of a path of frames**, of order zero. -/
theorem exists_frameDefect :
    ∃ (Kd : ℝ → PairFields f →L[ℝ] Completion (PairFields f)) (C : ℝ), 0 ≤ C ∧ ∀ t ∈ K,
      (∀ k z, ⟪b k, G (frameHessian f (F t) z)⟫ =
        ⟪(frameHessian f (F t) (ek k) : Completion (PairFields f)), G z⟫ + ⟪b k, Kd t z⟫) ∧
      ∀ z, ‖Kd t z‖ ≤ C * ‖z‖ := by
  classical
  set w₀ : Form M := fun b y => star (φ y) * η b y
  obtain ⟨CT, hCT, hT'⟩ := exists_norm_frameBracket_le hT hK
  choose W hW using fun b => (isCompact_univ (X := M)).exists_bound_of_continuousOn
    (hg.continuous.star.mul (hg.continuous_deriv b) : Continuous (w₀ b)).continuousOn
  set C := CT * ∑ b, |W b|
  let H : ℝ → End ℝ (PairFields f) := fun t => frameHessian f (F t)
  let L : ℝ → ι → PairFields f →ₗ[ℝ] ℝ := fun t k =>
    (innerSL ℝ (b k)).toLinearMap ∘ₗ G.toLinearMap ∘ₗ H t -
      (innerSL ℝ (H t (ek k) : Completion (PairFields f))).toLinearMap ∘ₗ G.toLinearMap
  have hbound : ∀ t ∈ K, ∀ (I : Finset ι) z, ∑ k ∈ I, L t k z ^ 2 ≤ (C * ‖z‖) ^ 2 := by
    intro t ht I z
    have hgm := hg.mem_gaugeGroup
    have hwc : ∀ m, IsConnection (gaugeTransform f (g m) 0) := fun m =>
      isConnection_gaugeTransform f (hgm m) isConnection_trivial
    set u : ℕ → PairFields f := fun m =>
      mulEndField f.isFrame (frameBracket f (F t) (gaugeTransform f (g m) 0))
        (contMDiff_frameBracket (F t) fun b => (hwc m b).1)
        (mulEndField f.isFrame (conjEndField (g m)) (contMDiff_conjEndField (hgm m).1) z)
    have hk := fun k => tendsto_inner_frameDefect hT hK hg hG hek ht (fun m => (hgm m).1)
      (fun m x => ((hgm m).2 x).le) hg.tendsto (fun m b => (hwc m b).1)
      hg.tendsto_meanNorm_gaugeTransform_zero k z
    refine le_of_tendsto_of_tendsto (tendsto_finsetSum I fun k _ => (hk k).pow 2)
      (g := fun m => (C * ‖z‖ + meanNorm f.toFun (⇑(u m) -
        fun x => frameBracket f (F t) w₀ x (conjEndField φ x (z x)))) ^ 2) ?_
      (Eventually.of_forall fun m => ?_)
    · simpa [u, w₀, FrameFields.coe_sub, Pi.sub_def] using (((tendsto_meanNorm_frameBracket hT hK hg ht (fun m => (hgm m).1.continuous)
        (fun m x => ((hgm m).2 x).le) hg.tendsto (fun m b => (hwc m b).1.continuous)
        hg.tendsto_meanNorm_gaugeTransform_zero z).const_add (C * ‖z‖)).pow 2)
    · refine (sum_sq_coeff_le (b := b) I (u m : Completion (PairFields f))).trans ?_
      rw [Completion.norm_coe, FrameFields.norm_eq, FrameFields.norm_eq]
      refine pow_le_pow_left₀ ENNReal.toReal_nonneg ?_ 2
      set w₁ : M → imaginaryValues := fun x =>
        frameBracket f (F t) w₀ x (conjEndField φ x (z x))
      have hw₁ : Continuous w₁ :=
        (continuous_frameBracket (F t) fun b => hg.continuous.star.mul
          (hg.continuous_deriv b)).clm_apply
          (((conjPairValue.continuous.comp hg.continuous).clm_apply hg.continuous).clm_apply
            z.contMDiff.continuous)
      refine (meanNorm_le_center_add f (u m).contMDiff.continuous hw₁).trans
        (add_le_add ?_ le_rfl)
      refine meanNorm_le_mul f.isFrame z.contMDiff.continuous (by positivity) fun x => ?_
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [show conjEndField φ x (z x) = conjPairValue (φ x) (φ x) (z x) from rfl,
        norm_conjPairValue (hg.norm_eq_one x)]
      exact mul_le_mul_of_nonneg_right ((hT' t ht w₀ x).trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun b _ => (hW b x (mem_univ x)).trans (le_abs_self _)) hCT))
        (norm_nonneg _)
  choose! Kd hKd using fun t ht => exists_clm_of_sum_sq_le b (L t) (hbound t ht)
  refine ⟨Kd, C, by positivity, fun t ht => ⟨fun k z => ?_, fun z => ?_⟩⟩
  · rw [hKd t ht k z]
    simp [L, H]
  · refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
      (IsCrossingSolution.norm_sq_le_of_sum (b := b) _ fun I => ?_)
    simpa only [hKd t ht] using hbound t ht I z

variable {lam : ι → ℝ} (heig : ∀ k, zeroHessian f (ek k) = lam k • ek k)

include heig

/-- A bound in an order of approximants bounds the defect in that order. -/
theorem sum_sq_pow_frameDefect_le {t : ℝ} (ht : t ∈ K) {χ : ℕ → M → ℍ[ℝ]}
    (hχ : ∀ m, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (χ m)) {S : ℝ} (hS : ∀ m x, ‖χ m x‖ ≤ S)
    (hlim : Tendsto (fun m => meanNorm f.toFun (χ m - φ)) atTop (𝓝 0)) {w : ℕ → Form M}
    (hw : ∀ m b, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (w m b)) (hwlim : ∀ b, Tendsto
      (fun m => meanNorm f.toFun (w m b - fun x => star (φ x) * η b x)) atTop (𝓝 0))
    {Kd : PairFields f →L[ℝ] Completion (PairFields f)}
    (hKd : ∀ k z, ⟪b k, G (frameHessian f (F t) z)⟫ =
      ⟪(frameHessian f (F t) (ek k) : Completion (PairFields f)), G z⟫ + ⟪b k, Kd z⟫)
    {n : ℕ} {z : PairFields f} {D : ℝ}
    (hD : ∀ᶠ m in atTop, powerSum (zeroHessian f) n (mulEndField f.isFrame
      (frameBracket f (F t) (w m)) (contMDiff_frameBracket (F t) (hw m))
        (mulEndField f.isFrame (conjEndField (χ m)) (contMDiff_conjEndField (hχ m)) z)) ≤ D)
    (I : Finset ι) : ∑ k ∈ I, (lam k ^ n * ⟪b k, Kd z⟫) ^ 2 ≤ D ^ 2 := by
  have hsymm := isSymmetric_extendedHessianEnd (e := f) isConnection_trivial
  have hk : ∀ k, Tendsto (fun m => ⟪b k, ((mulEndField f.isFrame (frameBracket f (F t) (w m))
      (contMDiff_frameBracket (F t) (hw m)) (mulEndField f.isFrame (conjEndField (χ m))
        (contMDiff_conjEndField (hχ m)) z) : PairFields f) : Completion (PairFields f))⟫) atTop
      (𝓝 ⟪b k, Kd z⟫) := fun k => by
    have h := tendsto_inner_frameDefect hT hK hg hG hek ht hχ hS hlim hw hwlim k z
    rwa [hKd, add_sub_cancel_left] at h
  refine le_of_tendsto (tendsto_finsetSum I fun k _ => ((hk k).const_mul (lam k ^ n)).pow 2)
    (hD.mono fun m hm => ?_)
  · simp only [← inner_pow_coe hsymm hek heig]
    refine (sum_sq_coeff_le (b := b) I _).trans ?_
    rw [Completion.norm_coe]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_pow_le_powerSum _ le_rfl _).trans hm) 2

/-- **The defect in the order one**, by bounded approximants of `φ⁻¹ dφ`. -/
theorem exists_sum_sq_frameDefect_one_le {w : ℕ → Form M}
    (hw : ∀ m b, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (w m b)) {S : ℝ}
    (hS : ∀ m b x, ‖w m b x‖ ≤ S) (hj : ∀ m, formJet f 1 (w m) ≤ S)
    (hwlim : ∀ b, Tendsto
      (fun m => meanNorm f.toFun (w m b - fun x => star (φ x) * η b x)) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ K, ∀ Kd : PairFields f →L[ℝ] Completion (PairFields f),
      (∀ k z, ⟪b k, G (frameHessian f (F t) z)⟫ =
        ⟪(frameHessian f (F t) (ek k) : Completion (PairFields f)), G z⟫ + ⟪b k, Kd z⟫) →
      ∀ (z : PairFields f) (B : ℝ), (∀ x, ‖z x‖ ≤ B) → ∀ I : Finset ι,
        ∑ k ∈ I, (lam k * ⟪b k, Kd z⟫) ^ 2 ≤
          (C * (B + powerSum (zeroHessian f) 1 z)) ^ 2 := by
  obtain ⟨CT, hCT, hT'⟩ := exists_norm_frameBracket_le hT hK
  obtain ⟨CJ, hCJ, hJ'⟩ := exists_jetNorm_frameBracket_le hT hK 1
  obtain ⟨p₁, hp₁, hpow⟩ := exists_powerSum_le_jetNorm (e := f) isConnection_trivial 1
  obtain ⟨p₂, hp₂, hjet⟩ := exists_jetNorm_le_powerSum (e := f) isConnection_trivial 1
  have hgm := hg.mem_gaugeGroup
  -- the first derivatives of the gauge transformations stay bounded in square mean
  obtain ⟨E, hE, hgE⟩ : ∃ E : ℝ, 0 ≤ E ∧
      ∀ᶠ m in atTop, jetNorm f.toFun 1 (g m) ≤ E := by
    set E := meanNorm f.toFun φ + ∑ a, meanNorm f.toFun (η a) + 4
    refine ⟨E, add_nonneg (add_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun a _ => ENNReal.toReal_nonneg)) (by norm_num), ?_⟩
    filter_upwards [hg.tendsto.eventually_le_const one_pos,
      eventually_all.2 fun a => (hg.tendsto_deriv a).eventually_le_const one_pos] with m h1 h2
    have hle : ∀ {u v : M → ℍ[ℝ]}, Continuous u → Continuous v →
        meanNorm f.toFun (u - v) ≤ 1 → meanNorm f.toFun u ≤ meanNorm f.toFun v + 1 :=
      fun {u v} hu hv h => by
        have := meanNorm_add_le f.isFrame hv (hu.sub hv)
        rw [show v + (u - v) = u by abel] at this
        linarith
    refine (add_le_add (hle (hgm m).1.continuous hg.continuous h1) (Finset.sum_le_sum fun a _ =>
      (hle (contMDiff_frameDeriv' f.isFrame a (hgm m).1).continuous (hg.continuous_deriv a)
        (h2 a) : jetNorm f.toFun 0 _ ≤ _))).trans_eq ?_
    simp only [E, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
    ring
  set β := ContinuousLinearMap.id ℝ (imaginaryValues →L[ℝ] imaginaryValues)
  set Dw := CT * (3 * |S|)
  set C := p₁ * (‖β‖ * (Dw * (‖β‖ * (p₂ + ‖conjPairValue‖ * (2 * E))) + CJ * |S|))
  refine ⟨C, by positivity, fun t ht Kd hKd z B hzB I => ?_⟩
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · have h0 : z = 0 := FrameFields.ext' (funext fun x => isEmptyElim x)
    simp [h0, sq_nonneg]
  have hB : 0 ≤ B := (norm_nonneg _).trans (hzB x₀)
  have h := sum_sq_pow_frameDefect_le hT hK hg hG hek heig ht (fun m => (hgm m).1)
    (fun m x => ((hgm m).2 x).le) hg.tendsto hw hwlim hKd
    (n := 1) (z := z) (D := C * (B + powerSum (zeroHessian f) 1 z)) ?_ I
  · simpa using h
  filter_upwards [hgE] with m hm
  have hconj := contMDiff_conjEndField (hgm m).1
  have hbr := contMDiff_frameBracket (f := f) (F t) (hw m)
  have hcz : ∀ x, ‖conjEndField (g m) x (z x)‖ ≤ B := fun x =>
    (norm_conjPairValue ((hgm m).2 x) (z x)).trans_le (hzB x)
  have hwD : ∀ x, ‖frameBracket f (F t) (w m) x‖ ≤ Dw := fun x =>
    (hT' t ht _ x).trans (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun b _ =>
      (hS m b x).trans (le_abs_self S)).trans_eq (by simp)) hCT)
  have hin : jetNorm f.toFun 1 (fun x => conjEndField (g m) x (z x)) ≤
      ‖β‖ * (p₂ * powerSum (zeroHessian f) 1 z + B * (‖conjPairValue‖ * (2 * E))) := by
    refine (jetNorm_one_bilin_le_sup β hconj z.contMDiff
      (fun x => norm_conjPairValue_le ((hgm m).2 x)) hzB zero_le_one hB).trans
      (mul_le_mul_of_nonneg_left (add_le_add ((one_mul _).le.trans (hjet z))
        (mul_le_mul_of_nonneg_left ?_ hB)) (norm_nonneg β))
    refine (jetNorm_one_bilin_le_sup conjPairValue (hgm m).1 (hgm m).1
      (fun x => ((hgm m).2 x).le) (fun x => ((hgm m).2 x).le) zero_le_one zero_le_one).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    linarith
  refine (hpow _).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left ((jetNorm_one_bilin_le_sup β hbr
    (Manifold.contMDiff_bilin β hconj z.contMDiff)
      hwD hcz (by positivity) hB).trans (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hin (by positivity))
        (mul_le_mul_of_nonneg_left ((hJ' t ht _ (hw m)).trans
          (mul_le_mul_of_nonneg_left ((hj m).trans (le_abs_self S)) hCJ)) hB)) (norm_nonneg β)))
      hp₁) ?_
  have hP := powerSum_nonneg (zeroHessian f) 1 z
  set P := powerSum (zeroHessian f) 1 z
  have h1 : 0 ≤ p₁ * ‖β‖ * (Dw * ‖β‖ * p₂) * B := by positivity
  have h2 : 0 ≤ p₁ * ‖β‖ * (Dw * ‖β‖ * (‖conjPairValue‖ * (2 * E)) + CJ * |S|) * P := by
    positivity
  simp only [C]
  nlinarith

/-- **The defect in the orders from two**, by approximants of `φ` and of `φ⁻¹ dφ` bounded in that
order. -/
theorem exists_sum_sq_pow_frameDefect_le [ConnectedSpace M] {n : ℕ} (hn : 2 ≤ n)
    {χ : ℕ → M → ℍ[ℝ]} (hχ : ∀ m, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (χ m)) {S : ℝ}
    (hχj : ∀ m, jetNorm f.toFun n (χ m) ≤ S)
    (hlim : Tendsto (fun m => meanNorm f.toFun (χ m - g m)) atTop (𝓝 0)) {w : ℕ → Form M}
    (hw : ∀ m b, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (w m b)) (hj : ∀ m, formJet f n (w m) ≤ S)
    (hwlim : ∀ b, Tendsto
      (fun m => meanNorm f.toFun (w m b - fun x => star (φ x) * η b x)) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ K, ∀ Kd : PairFields f →L[ℝ] Completion (PairFields f),
      (∀ k z, ⟪b k, G (frameHessian f (F t) z)⟫ =
        ⟪(frameHessian f (F t) (ek k) : Completion (PairFields f)), G z⟫ + ⟪b k, Kd z⟫) →
      ∀ (z : PairFields f) (I : Finset ι), ∑ k ∈ I, (lam k ^ n * ⟪b k, Kd z⟫) ^ 2 ≤
        (C * powerSum (zeroHessian f) n z) ^ 2 := by
  have hfin := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)
  set β := ContinuousLinearMap.id ℝ (imaginaryValues →L[ℝ] imaginaryValues)
  obtain ⟨CJ, hCJ, hJ'⟩ := exists_jetNorm_frameBracket_le hT hK n
  obtain ⟨p₁, hp₁, hpow⟩ := exists_powerSum_le_jetNorm (e := f) isConnection_trivial n
  obtain ⟨p₂, hp₂, hjet⟩ := exists_jetNorm_le_powerSum (e := f) isConnection_trivial n
  obtain ⟨Cs, hCs, hsup⟩ := exists_norm_le_jetNorm (V := ℍ[ℝ]) f.isFrame hfin
  obtain ⟨Q, hQ, hQb⟩ := exists_jetNorm_bilin_le f.isFrame hfin conjPairValue n hn
  obtain ⟨W, hW, hWb⟩ := exists_jetNorm_bilin_le f.isFrame hfin β n hn
  set D := p₁ * (W * (CJ * |S| * (W * (Q * (|S| * |S|) * p₂))))
  refine ⟨D, by positivity, fun t ht Kd hKd z I => ?_⟩
  refine sum_sq_pow_frameDefect_le hT hK hg hG hek heig ht hχ (S := Cs * |S|)
    (fun m x => (hsup _ (hχ m) x).trans (mul_le_mul_of_nonneg_left
      (((jetNorm_mono hn _).trans (hχj m)).trans (le_abs_self S)) hCs))
    (squeeze_zero (fun m => ENNReal.toReal_nonneg) (fun m => ?_)
      (by simpa using hlim.add hg.tendsto)) hw hwlim hKd
    (Eventually.of_forall fun m => ?_) I
  · rw [show χ m - φ = (χ m - g m) + (g m - φ) by abel]
    exact meanNorm_add_le f.isFrame ((hχ m).continuous.sub (hg.mem_gaugeGroup m).1.continuous)
      ((hg.mem_gaugeGroup m).1.continuous.sub hg.continuous)
  refine (hpow _).trans ?_
  rw [mul_assoc p₁]
  refine mul_le_mul_of_nonneg_left ?_ hp₁
  refine (hWb _ (contMDiff_frameBracket (F t) (hw m)) _
    (Manifold.contMDiff_bilin β (contMDiff_conjEndField (hχ m)) z.contMDiff)).trans ?_
  rw [mul_assoc W, mul_assoc (CJ * |S|), mul_assoc W, mul_assoc (Q * (|S| * |S|))]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ((hJ' t ht _ (hw m)).trans
    (mul_le_mul_of_nonneg_left ((hj m).trans (le_abs_self S)) hCJ)) ?_ (jetNorm_nonneg _ _)
    (by positivity)) hW
  refine (hWb _ (contMDiff_conjEndField (hχ m)) _ z.contMDiff).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul ((hQb _ (hχ m) _ (hχ m)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul ((hχj m).trans (le_abs_self S))
        ((hχj m).trans (le_abs_self S)) (jetNorm_nonneg _ _) (abs_nonneg S)) hQ))
      (hjet z) (jetNorm_nonneg _ _) (by positivity)) hW)

end IsGaugeLimit

end FarTopology.InstantonClosed

end
