/-
The index of an evolution equation as a number of its two ends.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.EndGap
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.IndexCongr
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingAdditivity
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ComplexEnd
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.FlowIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.GapPaths
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SymmetricExtension

/-!
# The relative index of two ends

Let `T` be a solvable operator.  The equation `v' - T v + B t v = f` on bounded paths has an index
if the terms `B t` tend to limits such that `-T + B` has no imaginary eigenvalue.  The operators
need not be symmetric.  The index depends on the limits only, is additive, and does not change along
a path of such limits.  It changes by one where a real eigenvalue that splits off changes its sign.

## Main definitions

* `SemilinearFlow.relativeIndex T B₀ B₁`: the index of the equation from `B₀` to `B₁`.
* `SemilinearFlow.lineTerm B₀ φ m`: the term `B₀` with `m` times the projection onto a line.

## Main results

* `SemilinearFlow.index_eq_relativeIndex`: the limits determine the index.
* `SemilinearFlow.relativeIndex_add`: additivity.
* `SemilinearFlow.relativeIndex_eq_zero`: invariance along paths.
* `SemilinearFlow.relativeIndex_congr`: invariance under isometries.
* `SemilinearFlow.relativeIndex_lineTerm`: one eigenvalue.
-/

open Filter Set Topology Module UniformSpace
open FarTopology.InstantonClosed.Cylinder
open FurtherProofs.InstantonKnot
open SpectralFlow (RegularOperator SolvableOperator)
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace SemilinearFlow

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {B₀ B₁ B₂ : Completion S →L[ℝ] Completion S}

/-- A smooth step from the term `B₀` to the term `B₁`. -/
def stepTerm (B₀ B₁ : Completion S →L[ℝ] Completion S) :
    ℝ →ᵇ (Completion S →L[ℝ] Completion S) :=
  .ofNormedAddCommGroup (fun t => B₀ + Real.smoothTransition t • (B₁ - B₀))
    (continuous_const.add (Real.smoothTransition.continuous.smul continuous_const))
    (‖B₀‖ + ‖B₁ - B₀‖) fun t => by
      refine (norm_add_le B₀ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg t)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one t)

variable (T B₀ B₁) in
/-- **The relative index** of the terms `B₀` and `B₁`: the index of the equation
`v' - T v + B t v = f` on bounded paths, where `B t` steps from `B₀` to `B₁`. -/
def relativeIndex : ℤ :=
  index toCompletion (-(toCompletion ∘ₗ T)) (stepTerm B₀ B₁)

theorem tendsto_stepTerm_atBot : Tendsto (stepTerm B₀ B₁) atBot (𝓝 B₀) :=
  tendsto_const_nhds.congr' ((eventually_le_atBot 0).mono fun t ht => by
    simp [stepTerm, Real.smoothTransition.zero_of_nonpos ht])

theorem tendsto_stepTerm_atTop : Tendsto (stepTerm B₀ B₁) atTop (𝓝 B₁) :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun t ht => by
    simp [stepTerm, Real.smoothTransition.one_of_one_le ht])

/-- **The Green operator** of an end without imaginary eigenvalues. -/
theorem exists_isEndOperator_of_hasGap (h : HasGap T 0 B₀) (hT : RegularOperator T) :
    ∃ G, IsEndOperator toCompletion (-(toCompletion ∘ₗ T)) B₀ G := by
  obtain ⟨Q, Q', -, hQ', h⟩ := h
  obtain ⟨ι, b, e, lam, hb, he, hfin⟩ := exists_eigenBasis hT.neg
  have := countable_of_eigenvalues hfin
  obtain ⟨c, hc, h1⟩ := FurtherProofs.InstantonKnot.exists_isClear (b := b) hfin (B := B₀)
    (isCompact_singleton (x := (0 : ℝ))) fun m hm ω => by
      rintro ⟨x, y, p, q, h0, h2⟩
      exact h0 (h m ω x y (abs_nonpos_iff.2 hm)
        ((isWeakEigenvector_iff hb he hQ' hT.neg.isSymmetric).2 ⟨p, q, h2⟩))
  refine exists_isEndOperator (b := b) (lam := lam) (e := e) hb (fun k => ?_) (fun v w => ?_) hfin
    (by simpa using h1 0 rfl) hc
  · rw [← hb, ← Completion.coe_smul, ← he, LinearMap.neg_apply, LinearMap.neg_apply,
      Completion.coe_neg]
    rfl
  · simp only [LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply, inner_neg_left,
      inner_neg_right, Completion.inner_coe, hT.isSymmetric v w]

/-- The operator of the equation in the coefficients of an eigenbasis. -/
private theorem exists_eigenbasis (hT : RegularOperator T) :
    ∃ (κ : Type) (b : HilbertBasis κ ℝ (Completion S)) (e : κ → S) (lam : κ → ℝ),
      (∀ k, toCompletion (e k) = b k) ∧ (∀ k, (-(toCompletion ∘ₗ T)) (e k) = lam k • b k) ∧
        ∀ N, ∃ F : Finset κ, ∀ k ∉ F, N ≤ |lam k| := by
  obtain ⟨κ, b, e, lam, hb, he, hfin⟩ := exists_eigenBasis hT
  refine ⟨κ, b, e, fun k => -lam k, hb, fun k => ?_, fun N => by simpa using hfin N⟩
  rw [← hb, neg_smul, ← Completion.coe_smul, ← he]
  rfl

/-- There are numbers which are not eigenvalues. -/
theorem exists_injective_sub (hT : RegularOperator T) :
    ∃ c : ℝ, ∀ v, T v = c • v → v = 0 := by
  obtain ⟨κ, b, e, lam, hb, he, hfin⟩ := exists_eigenBasis hT
  have := countable_of_eigenvalues hfin
  obtain ⟨c, hc⟩ := (Set.Countable.dense_compl ℝ (countable_range lam)).nonempty
  refine ⟨c, fun v hv => Completion.coe_injective S (Eq.trans ?_ Completion.coe_zero.symm)⟩
  refine b.repr.injective (lp.ext (funext fun k => ?_))
  have h1 := hT.isSymmetric (e k) v
  rw [he, hv, real_inner_smul_left, real_inner_smul_right] at h1
  rw [b.repr_apply_apply, ← hb, Completion.inner_coe, map_zero, lp.coeFn_zero, Pi.zero_apply]
  by_contra h2
  exact hc ⟨k, mul_right_cancel₀ h2 h1⟩

section

variable (hT : RegularOperator T)
include hT

/-- **The limits determine the index.** -/
theorem index_eq_relativeIndex (h₀ : HasGap T 0 B₀) (h₁ : HasGap T 0 B₁)
    {B : ℝ →ᵇ (Completion S →L[ℝ] Completion S)} (hB₀ : Tendsto B atBot (𝓝 B₀))
    (hB₁ : Tendsto B atTop (𝓝 B₁)) :
    index toCompletion (-(toCompletion ∘ₗ T)) B = relativeIndex T B₀ B₁ := by
  obtain ⟨G₀, hG₀⟩ := exists_isEndOperator_of_hasGap h₀ hT
  obtain ⟨G₁, hG₁⟩ := exists_isEndOperator_of_hasGap h₁ hT
  have h := pathIndex_eq_of_limits (Y := ℝ) (A := fun _ => -(toCompletion ∘ₗ T))
    (i := toCompletion) (θ := fun _ => 0) (lo := 0) (hi := 0) (a := 0) (fun _ φ ψ => by
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply, inner_neg_left,
        inner_neg_right, Completion.inner_coe, hT.isSymmetric φ ψ])
    (fun _ ε hε => .of_forall fun _ φ => by
      rw [sub_self, norm_zero]
      positivity) (fun _ => exists_eigenbasis hT) continuous_const (fun _ _ => rfl) (fun _ _ => rfl)
    hG₁ hG₀ hB₁ hB₀ (tendsto_stepTerm_atTop (B₀ := B₀)) (tendsto_stepTerm_atBot (B₁ := B₁))
  rwa [pathIndex_const, pathIndex_const] at h

/-- The index of a constant equation. -/
theorem relativeIndex_self (h₀ : HasGap T 0 B₀) : relativeIndex T B₀ B₀ = 0 := by
  obtain ⟨G₀, hG₀⟩ := exists_isEndOperator_of_hasGap h₀ hT
  have h1 : ⇑(stepTerm B₀ B₀) = fun _ => B₀ := funext fun t => by simp [stepTerm]
  have h2 : solutions toCompletion (-(toCompletion ∘ₗ T)) (fun _ => B₀) = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun v hv => hG₀.eq_zero v hv
  have h3 : rightHandSides toCompletion (-(toCompletion ∘ₗ T)) (fun _ => B₀) = ⊤ :=
    eq_top_iff.2 fun f _ => ⟨G₀ f, hG₀.isWeak f⟩
  have := Submodule.Quotient.subsingleton_iff.2 h3
  rw [relativeIndex, h1, index, h2, finrank_bot, finrank_zero_of_subsingleton, sub_self]

/-- **Additivity.** -/
theorem relativeIndex_add (h₀ : HasGap T 0 B₀) (h₁ : HasGap T 0 B₁) (h₂ : HasGap T 0 B₂) :
    relativeIndex T B₀ B₁ + relativeIndex T B₁ B₂ = relativeIndex T B₀ B₂ := by
  obtain ⟨c, hc⟩ := exists_injective_sub hT
  set C : Completion S →L[ℝ] Completion S := c • .id ℝ _
  have key {B B' : Completion S →L[ℝ] Completion S} (h : HasGap T 0 B) (h' : HasGap T 0 B') :
      relativeIndex T B B' = relativeIndex T B C + relativeIndex T C B' := by
    obtain ⟨G₀, hG₀⟩ := exists_isEndOperator_of_hasGap h hT
    obtain ⟨G₁, hG₁⟩ := exists_isEndOperator_of_hasGap h' hT
    have h := pathIndex_eq_add (A := fun _ => -(toCompletion ∘ₗ T))
      (i := toCompletion) (θ := fun _ => 0) (lo := 0) (hi := 0) (a := 0) (c := c) (fun _ φ ψ => by
        simp only [LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply, inner_neg_left,
          inner_neg_right, Completion.inner_coe, hT.isSymmetric φ ψ])
      (fun _ ε hε => .of_forall fun _ φ => by
        rw [sub_self, norm_zero]
        positivity) (fun _ => exists_eigenbasis hT) continuous_const (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ φ hφ => ?_) hG₁ hG₀ (tendsto_stepTerm_atTop (B₀ := B))
      (tendsto_stepTerm_atBot (B₁ := B')) (tendsto_stepTerm_atBot (B₁ := C)) tendsto_stepTerm_atTop
      (tendsto_stepTerm_atBot (B₀ := C)) (tendsto_stepTerm_atTop (B₁ := B'))
    · rwa [pathIndex_const] at h
    · have h1 : T φ = c • φ := Completion.coe_injective S (by
        rw [Completion.coe_smul]
        exact (eq_of_sub_eq_zero ((sub_eq_neg_add _ _).trans hφ)).symm)
      rw [hc φ h1]
      exact Completion.coe_zero
  have h3 := key h₁ h₁
  rw [relativeIndex_self hT h₁] at h3
  rw [key h₀ h₁, key h₁ h₂, key h₀ h₂]
  linarith

/-- Near an end the relative index vanishes. -/
theorem eventually_relativeIndex_eq_zero (h₀ : HasGap T 0 B₀) :
    ∀ᶠ B in 𝓝 B₀, relativeIndex T B₀ B = 0 := by
  obtain ⟨G, hG⟩ := exists_isEndOperator_of_hasGap h₀ hT
  have hc : Continuous fun B => ‖B - B₀‖ * ‖G‖ := by fun_prop
  filter_upwards [(hc.tendsto B₀).eventually_lt_const (u := 1) (by
    rw [sub_self, norm_zero, zero_mul]
    exact one_pos)] with B hB
  have h1 : ‖stepTerm B₀ B - .const ℝ B₀‖ ≤ ‖B - B₀‖ := by
    refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun t => ?_
    simp only [stepTerm, BoundedContinuousFunction.coe_sub, Pi.sub_apply,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup, BoundedContinuousFunction.const_apply,
      add_sub_cancel_left, norm_smul]
    rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg t)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one t)
  set N := mulOp (stepTerm B₀ B - .const ℝ B₀) ∘L G
  have h2 : ‖-N‖ < 1 := by
    rw [norm_neg]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_mulOp_le _).trans h1) (norm_nonneg G))).trans_lt hB
  have h3 : Function.Bijective (equationMap G (stepTerm B₀ B - .const ℝ B₀)) := by
    have h4 := isUnit_one_sub_of_norm_lt_one h2
    rw [sub_neg_eq_add] at h4
    exact ContinuousLinearMap.isUnit_iff_bijective.1 h4
  have h5 := pathIndex_eq_index_equationMap (B₀ := .const ℝ B₀) hG.isPathOperator (stepTerm B₀ B)
  rw [pathIndex_const] at h5
  exact h5.trans (LinearEquiv.ofBijective _ h3).index_eq_zero

/-- **Invariance along paths.** -/
theorem relativeIndex_eq_zero {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {C : X → Completion S →L[ℝ] Completion S} (hC : Continuous C) (h : ∀ x, HasGap T 0 (C x))
    (x y : X) : relativeIndex T (C x) (C y) = 0 := by
  have h1 : IsLocallyConstant fun y => relativeIndex T (C x) (C y) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_
    filter_upwards [(hC.tendsto z).eventually (eventually_relativeIndex_eq_zero hT (h z))] with y hy
    rw [← relativeIndex_add hT (h x) (h z) (h y), hy, add_zero]
  exact (h1.apply_eq_of_preconnectedSpace y x).trans (relativeIndex_self hT (h x))

end

/-- **Isometries** keep the relative index. -/
theorem relativeIndex_congr (hT : T.IsSymmetric) (U : S ≃ₗᵢ[ℝ] S)
    {C₀ C₁ : Completion S →L[ℝ] Completion S}
    (h₀ : ∀ v : S, C₀ (U v) - T (U v) = completionCongr U (B₀ v - T v))
    (h₁ : ∀ v : S, C₁ (U v) - T (U v) = completionCongr U (B₁ v - T v)) :
    relativeIndex T C₀ C₁ = relativeIndex T B₀ B₁ := by
  set Z := C₀ - termCongr U B₀
  set D : End ℝ S := T - U.toLinearEquiv.conj T
  have hD (v : S) : D (U v) = T (U v) - U (T v) :=
    congrArg (fun w => T (U v) - U (T w)) (U.symm_apply_apply v)
  have hC {B C : Completion S →L[ℝ] Completion S}
      (h : ∀ v : S, C (U v) - T (U v) = completionCongr U (B v - T v)) (v : S) :
      (C - termCongr U B) v = D v := by
    obtain ⟨v, rfl⟩ := U.surjective v
    rw [sub_apply, ← completionCongr_coe, termCongr_apply, completionCongr_coe, hD,
      Completion.coe_sub, sub_eq_sub_iff_add_eq_add]
    have := h v
    rw [map_sub, completionCongr_coe, sub_eq_sub_iff_add_eq_add] at this
    rw [this, add_comm]
  have hZ₀ (v : S) : Z v = D v := hC h₀ v
  have hZ : ∀ x y, ⟪Z x, y⟫ = ⟪x, Z y⟫ := inner_extension hZ₀ fun v w => by
    obtain ⟨v, rfl⟩ := U.surjective v
    obtain ⟨w, rfl⟩ := U.surjective w
    rw [hD, hD, inner_sub_left, inner_sub_right, hT, U.inner_map_map, U.inner_map_map, hT]
  have hZ₁ : C₁ - termCongr U B₁ = Z := ContinuousLinearMap.ext fun x => by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih v => rw [hC h₁, hZ₀]
  have hB (t : ℝ) : stepTerm C₀ C₁ t - Z = termCongr U (stepTerm B₀ B₁ t) := by
    have h2 : C₁ - C₀ = termCongr U (B₁ - B₀) := by
      rw [map_sub, sub_eq_sub_iff_sub_eq_sub, hZ₁]
    simp only [stepTerm, BoundedContinuousFunction.coe_ofNormedAddCommGroup, map_add, map_smul, h2]
    simp only [Z]
    abel
  have h2 := index_absorb (i := toCompletion) (A := -(toCompletion ∘ₗ T)) hZ (stepTerm C₀ C₁)
  rw [relativeIndex, ← h2]
  refine index_congr (completionCongr U) U.symm U.symm.surjective (fun v => ?_) (fun v => ?_)
    fun t x => ?_
  · rw [toCompletion_apply, toCompletion_apply, completionCongr_coe, U.apply_symm_apply]
  · obtain ⟨v, rfl⟩ := U.surjective v
    simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply,
      U.symm_apply_apply, map_neg, completionCongr_coe, ContinuousLinearMap.coe_coe, hZ₀, hD,
      Completion.coe_sub]
    abel
  · rw [hB, termCongr_apply]

section Line

/-- The coefficient `tanh` goes from `-1` to `1`. -/
private theorem tendsto_tanh :
    Tendsto Real.tanh atTop (𝓝 1) ∧ Tendsto Real.tanh atBot (𝓝 (-1)) := by
  have h1 : Tendsto Real.tanh atTop (𝓝 1) := by
    have h2 : Tendsto (fun t : ℝ => Real.exp (-2 * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    have h3 := (h2.const_sub 1).div (h2.const_add 1) (by norm_num)
    rw [sub_zero, add_zero, div_one] at h3
    refine h3.congr fun t => ?_
    have h4 : Real.exp (-2 * t) = Real.exp (-t) * (Real.exp t)⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]
      ring_nf
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Pi.div_apply, h4]
    field_simp
  refine ⟨h1, (h1.neg.comp tendsto_neg_atBot_atTop).congr fun t => ?_⟩
  simp [Real.tanh_neg]

private theorem abs_sinh_le_cosh (t : ℝ) : |Real.sinh t| ≤ Real.cosh t :=
  abs_le_of_sq_le_sq (by linarith [Real.cosh_sq t]) (Real.cosh_pos t).le

/-- Bounded solutions of the scalar equation with the coefficient `tanh`. -/
private theorem exists_hasDerivAt_tanh {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ t, |f t| ≤ C) :
    ∃ u : ℝ → ℝ, (∀ t, |u t| ≤ C) ∧ ∀ t, HasDerivAt u (f t - Real.tanh t * u t) t := by
  have hc : Continuous fun t => Real.cosh t * f t := Real.continuous_cosh.mul hf
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have h2 (t : ℝ) : HasDerivAt (fun t => C * Real.sinh t) (C * Real.cosh t) t :=
    (Real.hasDerivAt_sinh t).const_mul C
  have h3 (t : ℝ) : ‖Real.cosh t * f t‖ ≤ C * Real.cosh t := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.cosh_pos t), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC t) (Real.cosh_pos t).le
  refine ⟨fun t => (∫ s in (0 : ℝ)..t, Real.cosh s * f s) / Real.cosh t, fun t => ?_, fun t => ?_⟩
  · have h1 : |∫ s in (0 : ℝ)..t, Real.cosh s * f s| ≤ |∫ s in (0 : ℝ)..t, C * Real.cosh s| :=
      intervalIntegral.norm_integral_le_abs_of_norm_le (.of_forall h3)
        ((Real.continuous_cosh.const_mul C).intervalIntegrable _ _)
    rw [abs_div, abs_of_pos (Real.cosh_pos t), div_le_iff₀ (Real.cosh_pos t)]
    refine h1.trans ?_
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h2 s)
      ((Real.continuous_cosh.const_mul C).intervalIntegrable _ _), Real.sinh_zero, mul_zero,
      sub_zero, abs_mul, abs_of_nonneg hC0]
    exact mul_le_mul_of_nonneg_left (abs_sinh_le_cosh t) hC0
  · have h1 := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.div (Real.hasDerivAt_cosh t)
      (Real.cosh_pos t).ne'
    refine h1.congr_deriv ?_
    have := (Real.cosh_pos t).ne'
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp

variable (B₀) in
/-- The term `B₀ + m P`, where `P` is the projection onto the line of the unit vector `φ`. -/
def lineTerm (φ : S) (m : ℝ) : Completion S →L[ℝ] Completion S :=
  B₀ + m • (innerSL ℝ (φ : Completion S)).smulRight (φ : Completion S)

variable {φ : S} {l m n : ℝ}

theorem lineTerm_apply (v : Completion S) :
    lineTerm B₀ φ m v = B₀ v + (m * ⟪(φ : Completion S), v⟫) • (φ : Completion S) := by
  simp [lineTerm, smul_smul]

theorem lineTerm_zero : lineTerm B₀ φ 0 = B₀ := by
  rw [lineTerm, zero_smul, add_zero]

theorem continuous_lineTerm : Continuous (lineTerm B₀ φ) := by
  unfold lineTerm
  fun_prop

/-- The terms depend continuously on the line. -/
theorem tendsto_lineTerm {ι : Type*} {a : Filter ι} {B : ι → Completion S →L[ℝ] Completion S}
    {f : ι → S} {k : ι → ℝ} (hB : Tendsto B a (𝓝 B₀))
    (hf : Tendsto (fun i => (f i : Completion S)) a (𝓝 φ)) (hk : Tendsto k a (𝓝 m)) :
    Tendsto (fun i => lineTerm (B i) (f i) (k i)) a (𝓝 (lineTerm B₀ φ m)) :=
  have h {E : Type _} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
      Continuous fun x : E => (innerSL ℝ x).smulRight x := by fun_prop
  hB.add (hk.smul ((h.tendsto _).comp hf))

variable (hφ : ‖φ‖ = 1) (he : ContinuousLinearMap.adjoint B₀ φ = T φ + l • (φ : Completion S))
include hφ he

/-- The component of a solution in the line. -/
theorem hasDerivAt_inner_of_isWeak {m : ℝ → ℝ} {f v : ℝ → Completion S}
    (h : IsWeak toCompletion (-(toCompletion ∘ₗ T)) (fun t => lineTerm B₀ φ (m t)) f v) (t : ℝ) :
    HasDerivAt (fun t => ⟪v t, (φ : Completion S)⟫)
      (⟪f t, (φ : Completion S)⟫ - (l + m t) * ⟪v t, (φ : Completion S)⟫) t := by
  refine (h φ t).congr_deriv ?_
  rw [LinearMap.neg_apply, inner_neg_right, LinearMap.comp_apply, toCompletion_apply,
    toCompletion_apply, lineTerm_apply, inner_add_left, ← ContinuousLinearMap.adjoint_inner_right,
    he, real_inner_smul_left, real_inner_self_eq_norm_sq, Completion.norm_coe, hφ, inner_add_right,
    real_inner_smul_right, real_inner_comm _ (φ : Completion S)]
  ring

/-- An eigenvalue which splits off can be moved away from zero. -/
theorem hasGap_lineTerm (h : HasGap T 0 B₀) (hm : l + m ≠ 0) : HasGap T 0 (lineTerm B₀ φ m) := by
  obtain ⟨Q, Q', hQ, hQ', h⟩ := h
  set P : End ℝ S := (innerSL ℝ φ).toLinearMap.smulRight φ
  have hP (v : S) : P v = ⟪φ, v⟫ • φ := rfl
  refine hasGap_of_inner_eq (Q := Q + m • P) (Q' := Q' + m • P) (fun v => ?_) (fun v w => ?_)
    fun p τ x y hp hxy => ?_
  · rw [lineTerm_apply, hQ, LinearMap.add_apply, LinearMap.smul_apply, hP, Completion.coe_add,
      smul_smul, Completion.coe_smul, Completion.inner_coe]
  · have h1 : ⟪Q v, w⟫ = ⟪v, Q' w⟫ := by
      rw [← Completion.inner_coe, ← Completion.inner_coe v, ← hQ, ← hQ',
        ContinuousLinearMap.adjoint_inner_right]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, hP, inner_add_left, inner_add_right, h1,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm v]
    ring
  · have hp0 : p = 0 := abs_nonpos_iff.1 hp
    have h2 (v : S) : (((-T + (Q' + m • P)) v : S) : Completion S) =
        ((-T + Q') v : S) + (m * ⟪φ, v⟫) • (φ : Completion S) := by
      rw [← add_assoc, LinearMap.add_apply, LinearMap.smul_apply, hP, smul_smul, Completion.coe_add,
        Completion.coe_smul]
    have h3 : (((-T + Q') φ : S) : Completion S) = l • (φ : Completion S) := by
      rw [LinearMap.add_apply, Completion.coe_add, ← hQ', he, LinearMap.neg_apply,
        Completion.coe_neg, neg_add_cancel_left]
    have h4 := hxy φ
    rw [h2, h3, real_inner_self_eq_norm_sq, hφ, ← add_smul, real_inner_smul_right,
      real_inner_smul_right, hp0, one_pow, mul_one, zero_mul, zero_mul, zero_sub, zero_add] at h4
    have h5 (a b : ℝ) (h : (l + m) * a = -(τ * b)) (h' : (l + m) * b = τ * a) : a = 0 := by
      have h6 : ((l + m) ^ 2 + τ ^ 2) * a = 0 := by linear_combination (l + m) * h - τ * h'
      exact (mul_eq_zero.1 h6).resolve_left (by positivity)
    have hx := h5 _ _ h4.1 h4.2
    have hy : ⟪y, (φ : Completion S)⟫ = 0 := by
      have := h4.2
      rw [hx, mul_zero] at this
      exact (mul_eq_zero.1 this).resolve_left hm
    refine h p τ x y hp fun v => ?_
    have h6 := hxy v
    rwa [h2, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, hx, hy,
      mul_zero, add_zero, add_zero] at h6

/-- **A simple crossing.** -/
private theorem relativeIndex_cross (hT : RegularOperator T) (h : HasGap T 0 B₀) (hl : l ≠ 0) :
    relativeIndex T (lineTerm B₀ φ (-1 - l)) (lineTerm B₀ φ (1 - l)) = 1 := by
  obtain ⟨G, hG⟩ := exists_isEndOperator_of_hasGap h hT
  set m : ℝ → ℝ := fun t => Real.tanh t - l
  have hm : Continuous m := by
    have : Continuous Real.tanh := by
      simp_rw [funext Real.tanh_eq_sinh_div_cosh]
      exact Real.continuous_sinh.div₀ Real.continuous_cosh fun t => (Real.cosh_pos t).ne'
    fun_prop
  have hmb (t : ℝ) : |m t| ≤ 1 + |l| := by
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos t),
      div_le_one (Real.cosh_pos t)]
    exact abs_sinh_le_cosh t
  set B : ℝ →ᵇ (Completion S →L[ℝ] Completion S) :=
    .ofNormedAddCommGroup (fun t => lineTerm B₀ φ (m t)) (continuous_lineTerm.comp hm)
      (‖B₀‖ + (1 + |l|) * ‖(innerSL ℝ (φ : Completion S)).smulRight (φ : Completion S)‖) fun t => by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hmb t) (norm_nonneg _)
  have hB₀ : Tendsto B atBot (𝓝 (lineTerm B₀ φ (-1 - l))) :=
    (continuous_lineTerm.tendsto _).comp (tendsto_tanh.2.sub_const l)
  have hB₁ : Tendsto B atTop (𝓝 (lineTerm B₀ φ (1 - l))) :=
    (continuous_lineTerm.tendsto _).comp (tendsto_tanh.1.sub_const l)
  rw [← index_eq_relativeIndex hT (hasGap_lineTerm hφ he h (by simp)) (hasGap_lineTerm hφ he h
    (by simp)) hB₀ hB₁]
  -- solutions with a given component in the line
  have key (f : ℝ →ᵇ Completion S) (u : ℝ →ᵇ ℝ)
      (hu : ∀ t, HasDerivAt u (⟪f t, (φ : Completion S)⟫ - Real.tanh t * u t) t) :
      ∃ v : ℝ →ᵇ Completion S, IsWeak toCompletion (-(toCompletion ∘ₗ T)) B f v ∧
        ∀ t, ⟪v t, (φ : Completion S)⟫ = u t := by
    set g : ℝ →ᵇ Completion S := f -
      .ofNormedAddCommGroup (fun t => (m t * u t) • (φ : Completion S)) (by fun_prop)
        ((1 + |l|) * ‖u‖) fun t => by
        rw [norm_smul, Completion.norm_coe, hφ, mul_one, norm_mul]
        exact mul_le_mul (hmb t) (u.norm_coe_le_norm t) (norm_nonneg _) (by positivity)
    have hg (t : ℝ) : g t = f t - (m t * u t) • (φ : Completion S) := rfl
    have h1 := hG.isWeak g
    have h2 : (fun t => ⟪G g t, (φ : Completion S)⟫ - u t) = 0 := by
      refine eq_zero_of_hasDerivAt (a := l) (η := 0) (ε := 0) (C := ‖G g‖ + ‖u‖) (fun t => ?_)
        (by simpa using lt_or_gt_of_ne hl) fun t => ?_
      · have h3 := hasDerivAt_inner_of_isWeak hφ he (m := fun _ => 0) (by
          simpa only [lineTerm, zero_smul, add_zero] using h1) t
        refine (h3.sub (hu t)).congr_deriv ?_
        rw [hg, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          Completion.norm_coe, hφ]
        ring
      · have h3 := (abs_real_inner_le_norm (G g t) (φ : Completion S)).trans_eq (by
          rw [Completion.norm_coe, hφ, mul_one])
        have h4 := (G g).norm_coe_le_norm t
        have h5 := u.norm_coe_le_norm t
        have h6 := abs_sub ⟪G g t, (φ : Completion S)⟫ (u t)
        have h7 := norm_nonneg (G g)
        have h8 := norm_nonneg u
        rw [Real.norm_eq_abs] at h5
        simp only [neg_zero, zero_mul, Real.exp_zero]
        linarith
    have h3 (t : ℝ) : ⟪G g t, (φ : Completion S)⟫ = u t := eq_of_sub_eq_zero (congrFun h2 t)
    refine ⟨G g, ?_, h3⟩
    have h4 : (fun t => g t + (B t - B₀) (G g t)) = f := funext fun t => by
      have h5 : B t (G g t) = lineTerm B₀ φ (m t) (G g t) := rfl
      rw [hg, sub_apply, h5, lineTerm_apply, add_sub_cancel_left, real_inner_comm, h3,
        sub_add_cancel]
    exact h4 ▸ h1.change B
  -- the kernel is a line
  have hu₀ (t : ℝ) : |(Real.cosh t)⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.2 (Real.cosh_pos t))]
    exact inv_le_one_of_one_le₀ (Real.one_le_cosh t)
  obtain ⟨v₀, h0, h1⟩ := key 0 (.ofNormedAddCommGroup (fun t => (Real.cosh t)⁻¹)
    (Real.continuous_cosh.inv₀ fun t => (Real.cosh_pos t).ne') 1 hu₀) fun t => by
      refine ((Real.hasDerivAt_cosh t).inv (Real.cosh_pos t).ne').congr_deriv ?_
      have := (Real.cosh_pos t).ne'
      rw [BoundedContinuousFunction.coe_zero, Pi.zero_apply, inner_zero_left,
        Real.tanh_eq_sinh_div_cosh]
      simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      field_simp
      simp
  have h2 : solutions toCompletion (-(toCompletion ∘ₗ T)) B = ℝ ∙ v₀ := by
    refine le_antisymm (fun v hv => Submodule.mem_span_singleton.2 ⟨⟪v 0, (φ : Completion S)⟫, ?_⟩)
      ((Submodule.span_singleton_le_iff_mem _ _).2 h0)
    have h3 (t : ℝ) : HasDerivAt (fun t => ⟪v t, (φ : Completion S)⟫ * Real.cosh t) 0 t := by
      refine ((hasDerivAt_inner_of_isWeak hφ he hv t).mul (Real.hasDerivAt_cosh t)).congr_deriv ?_
      have := (Real.cosh_pos t).ne'
      simp only [m, Pi.zero_apply, inner_zero_left, Real.tanh_eq_sinh_div_cosh]
      field_simp
      ring
    have h4 (t : ℝ) : ⟪v t, (φ : Completion S)⟫ * Real.cosh t = ⟪v 0, (φ : Completion S)⟫ := by
      simpa using is_const_of_deriv_eq_zero (fun t => (h3 t).differentiableAt)
        (fun t => (h3 t).deriv) t 0
    refine (eq_of_sub_eq_zero (hG.eq_zero _ ?_)).symm
    set w := v - ⟪v 0, (φ : Completion S)⟫ • v₀
    have h5 : w ∈ solutions toCompletion (-(toCompletion ∘ₗ T)) B :=
      Submodule.sub_mem _ hv (Submodule.smul_mem _ _ h0)
    have h6 : (fun t => (0 : ℝ → Completion S) t + (B₀ - B t) (w t)) = 0 := funext fun t => by
      have h7 : B t (w t) = lineTerm B₀ φ (m t) (w t) := rfl
      have h8 : ⟪w t, (φ : Completion S)⟫ = 0 := by
        have h9 : w t = v t - ⟪v 0, (φ : Completion S)⟫ • v₀ t := rfl
        rw [h9, inner_sub_left, real_inner_smul_left, h1, ← h4 t]
        simp [(Real.cosh_pos t).ne']
      rw [sub_apply, h7, lineTerm_apply, real_inner_comm, h8]
      simp
    exact h6 ▸ IsWeak.change h5 fun _ => B₀
  have h3 : rightHandSides toCompletion (-(toCompletion ∘ₗ T)) B = ⊤ := by
    refine eq_top_iff.2 fun f _ => ?_
    have hf (t : ℝ) : |⟪f t, (φ : Completion S)⟫| ≤ ‖f‖ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [Completion.norm_coe, hφ, mul_one]
      exact f.norm_coe_le_norm t
    obtain ⟨u, h4, h5⟩ := exists_hasDerivAt_tanh (by fun_prop) hf
    obtain ⟨v, hv, -⟩ := key f (.ofNormedAddCommGroup u (continuous_iff_continuousAt.2 fun t =>
      (h5 t).continuousAt) ‖f‖ h4) h5
    exact ⟨v, hv⟩
  have := Submodule.Quotient.subsingleton_iff.2 h3
  rw [index, h2, finrank_span_singleton, finrank_zero_of_subsingleton, Nat.cast_one, Nat.cast_zero,
    sub_zero]
  rintro rfl
  have h4 := h1 0
  simp at h4

/-- **One eigenvalue**: the index changes by one where the eigenvalue `l + m`, which splits off,
changes its sign. -/
theorem relativeIndex_lineTerm (hT : RegularOperator T) (h : HasGap T 0 B₀) (hl : l ≠ 0)
    (hm : l + m ≠ 0) (hn : l + n ≠ 0) :
    relativeIndex T (lineTerm B₀ φ m) (lineTerm B₀ φ n) =
      (if l + m < 0 then 1 else 0) - if l + n < 0 then 1 else 0 := by
  have hg {m : ℝ} (hm : l + m ≠ 0) := hasGap_lineTerm hφ he h hm
  have key {m n : ℝ} {s : Set ℝ} (hs : Convex ℝ s) (h0 : ∀ m ∈ s, l + m ≠ 0) (hm : m ∈ s)
      (hn : n ∈ s) : relativeIndex T (lineTerm B₀ φ m) (lineTerm B₀ φ n) = 0 := by
    have := Subtype.preconnectedSpace hs.isPreconnected
    exact relativeIndex_eq_zero hT (C := fun m : s => lineTerm B₀ φ m)
      (continuous_lineTerm.comp continuous_subtype_val) (fun m => hg (h0 m m.2)) ⟨m, hm⟩ ⟨n, hn⟩
  have h1 {m : ℝ} (hm : l + m ≠ 0) :
      relativeIndex T (lineTerm B₀ φ m) (lineTerm B₀ φ (1 - l)) = if l + m < 0 then 1 else 0 := by
    split_ifs with h0
    · have h2 : -1 - l < -l := by linarith
      rw [← relativeIndex_add hT (hg hm) (hg (m := -1 - l) (by simp)) (hg (by simp)),
        relativeIndex_cross hφ he hT h hl, key (convex_Iio (-l))
        (fun m hm => (lt_neg_iff_add_neg'.1 hm).ne) (lt_neg_iff_add_neg'.2 h0) h2, zero_add]
    · refine key (convex_Ioi (-l)) (fun m hm => ?_) ?_ (by simp)
      · exact (neg_lt_iff_pos_add'.1 hm).ne'
      · exact neg_lt_iff_pos_add'.2 (lt_of_le_of_ne (not_lt.1 h0) hm.symm)
  rw [← h1 hm, ← h1 hn, ← relativeIndex_add hT (hg hm) (hg hn) (hg (m := 1 - l) (by simp)),
    add_sub_cancel_right]

end Line

end SemilinearFlow
