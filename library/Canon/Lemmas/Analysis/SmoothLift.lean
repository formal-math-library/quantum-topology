/-
Maps that are smooth after a linear embedding.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Maps that are smooth after a linear embedding

Let `T` be a continuous linear map between Banach spaces with `‖x‖ ≤ C ‖T x‖`.  If `T ∘ f` is
smooth, then so is `f`.

## Main result

* `AntilipschitzWith.contDiffOn_of_comp`: maps that are smooth after a linear embedding are smooth.
-/

open Set Topology
open scoped ContDiff NNReal

universe u

variable {X E F : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
  {T : E →L[ℝ] F} {C : ℝ≥0}

/-- The derivative of a map before a linear embedding. -/
theorem AntilipschitzWith.exists_hasFDerivAt (hT : AntilipschitzWith C T) {f : X → E}
    {A : X →L[ℝ] F} {x : X} (h : HasFDerivAt (T ∘ f) A x) :
    ∃ B : X →L[ℝ] E, T ∘L B = A ∧ HasFDerivAt f B x := by
  have hc : IsClosed (range T) := hT.isClosed_range T.uniformContinuous
  have hA (v : X) : A v ∈ range T := by
    refine hc.mem_of_tendsto (h.lim_real v) (.of_forall fun c => ?_)
    exact ⟨c • (f (x + c⁻¹ • v) - f x), by simp⟩
  let e := T.equivRange hT.injective hc
  let B : X →L[ℝ] E := e.symm ∘L A.codRestrict T.range hA
  have hB (v : X) : T (B v) = A v :=
    congrArg Subtype.val (e.apply_symm_apply (A.codRestrict T.range hA v))
  refine ⟨B, ContinuousLinearMap.ext hB, hasFDerivAt_iff_isLittleO.2 ?_⟩
  refine (Asymptotics.IsBigO.of_bound C (.of_forall fun y => ?_)).trans_isLittleO
    (hasFDerivAt_iff_isLittleO.1 h)
  simpa [hB] using ZeroHomClass.bound_of_antilipschitz T hT (f y - f x - B (y - x))

/-- **Maps that are smooth after a linear embedding are smooth.** -/
theorem AntilipschitzWith.contDiffOn_of_comp (hT : AntilipschitzWith C T) {f : X → E} {O : Set X}
    (hO : IsOpen O) (h : ContDiffOn ℝ ∞ (T ∘ f) O) : ContDiffOn ℝ ∞ f O := by
  refine contDiffOn_infty.2 fun n => ?_
  replace h : ContDiffOn ℝ n (T ∘ f) O := h.of_le (by exact_mod_cast le_top)
  induction n generalizing E F with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero] at h ⊢
    exact (hT.isUniformInducing T.uniformContinuous).isInducing.continuousOn_iff.2 h
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hO] at h ⊢
    have hd {x : X} (hx : x ∈ O) : DifferentiableAt ℝ f x ∧
        T ∘L fderiv ℝ f x = fderiv ℝ (T ∘ f) x := by
      obtain ⟨B, hB, hfB⟩ :=
        hT.exists_hasFDerivAt ((h.1 x hx).differentiableAt (hO.mem_nhds hx)).hasFDerivAt
      exact ⟨hfB.differentiableAt, by rw [hfB.fderiv, hB]⟩
    refine ⟨fun x hx => (hd hx).1.differentiableWithinAt, by simp,
      ih (T := ContinuousLinearMap.compL ℝ X E F T) ?_ (h.2.2.congr fun x hx => (hd hx).2)⟩
    refine AddMonoidHomClass.antilipschitz_of_bound _ fun B =>
      B.opNorm_le_bound (by positivity) fun v => ?_
    refine (ZeroHomClass.bound_of_antilipschitz T hT (B v)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((T ∘L B).le_opNorm v) C.coe_nonneg
