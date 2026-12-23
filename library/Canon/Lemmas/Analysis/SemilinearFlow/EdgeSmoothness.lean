/-
Families of solutions that are smooth up to the ends of an interval.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.Superposition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smoothness up to the ends of an interval

Consider functions on an interval that depend smoothly on a parameter, in the sup norm.  Suppose
that the derivative of each function is a smooth function of the parameter, the time, the value, and
the derivative of the value in a direction of the parameters.  Then the family is smooth in the
parameter and the time together, up to the ends of the interval.

## Main definitions

* `SemilinearFlow.HasTimeDerivs`: families whose derivatives in time are smooth in the parameter.
* `SemilinearFlow.superposeTime`: the function `s ↦ f (s, c s)`, for `f` smooth up to the ends.

## Main results

* `SemilinearFlow.HasTimeDerivs.exists_eq_apply`: such a family in terms of linear maps that depend
  on the time.
* `contDiffOn_of_hasDerivWithinAt_apply`: smoothness up to the ends.
-/

open MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff

noncomputable section

universe v

namespace SemilinearFlow

variable {Y F : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {a b : ℝ} (hab : a ≤ b) {O : Set Y}

/-- The integral of a function on `[a, b]` from `a` to `s`. -/
def integralTo (s : ℝ) : (Icc a b →ᵇ F) →L[ℝ] F :=
  have h (f : Icc a b →ᵇ F) : Continuous fun r => f (projIcc a b hab r) :=
    f.continuous.comp continuous_projIcc
  LinearMap.mkContinuous
    { toFun := fun f => ∫ r in a..s, f (projIcc a b hab r)
      map_add' := fun f g =>
        intervalIntegral.integral_add ((h f).intervalIntegrable _ _) ((h g).intervalIntegrable _ _)
      map_smul' := fun c f => intervalIntegral.integral_smul c _ } |s - a| fun f => by
    rw [mul_comm]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun r _ => f.norm_coe_le_norm _

/-- The integral, by definition. -/
theorem integralTo_apply (s : ℝ) (f : Icc a b →ᵇ F) :
    integralTo hab s f = ∫ r in a..s, f (projIcc a b hab r) := rfl

/-- The integral depends continuously on its end, uniformly in the function. -/
theorem continuous_integralTo : Continuous (integralTo (F := F) hab) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun s s' => ?_).continuous
  rw [NNReal.coe_one, one_mul, dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ dist_nonneg fun f => ?_
  have h : Continuous fun r => f (projIcc a b hab r) := f.continuous.comp continuous_projIcc
  rw [sub_apply, integralTo_apply, integralTo_apply,
    intervalIntegral.integral_interval_sub_left (h.intervalIntegrable _ _)
      (h.intervalIntegrable _ _), mul_comm]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun r _ => f.norm_coe_le_norm _

/-- The fundamental theorem of calculus: the derivative of the integral. -/
theorem hasDerivAt_integralTo [CompleteSpace F] (f : Icc a b →ᵇ F) (s : ℝ) :
    HasDerivAt (fun s => integralTo hab s f) (f (projIcc a b hab s)) s := by
  have h : Continuous fun r => f (projIcc a b hab r) := f.continuous.comp continuous_projIcc
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

/-- The fundamental theorem of calculus: a function is the integral of its derivative. -/
theorem eq_add_integralTo [CompleteSpace F] {f f' : Icc a b →ᵇ F} (h : ∀ s : Icc a b,
      HasDerivWithinAt (fun r => f (projIcc a b hab r)) (f' s) (Icc a b) s) (s : Icc a b) :
    f s = f ⟨a, left_mem_Icc.2 hab⟩ + integralTo hab s f' := by
  have h1 : Continuous fun r => f (projIcc a b hab r) := f.continuous.comp continuous_projIcc
  have h2 : Continuous fun r => f' (projIcc a b hab r) := f'.continuous.comp continuous_projIcc
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le s.2.1 h1.continuousOn
    (f' := fun r => f' (projIcc a b hab r)) (fun r hr => ?_) (h2.intervalIntegrable _ _)
  · rw [integralTo_apply, h3, projIcc_val, projIcc_left, add_sub_cancel]
  · have h4 : r ∈ Icc a b := ⟨hr.1.le, hr.2.le.trans s.2.2⟩
    rw [projIcc_of_mem hab h4]
    exact (h ⟨r, h4⟩).hasDerivAt (Icc_mem_nhds hr.1 (hr.2.trans_le s.2.2))

/-- The function `f` on `[a, b]` has the derivative `f'`. -/
def HasTimeDeriv (f f' : Icc a b →ᵇ F) : Prop :=
  ∀ s : Icc a b, HasDerivWithinAt (fun r => f (projIcc a b hab r)) (f' s) (Icc a b) s

/-- The family `g` of functions on `[a, b]` is smooth in the parameter, in the sup norm, and so are
its derivatives up to the order `n`. -/
def HasTimeDerivs (O : Set Y) : ℕ → (Y → Icc a b →ᵇ F) → Prop
  | 0, g => ContDiffOn ℝ ∞ g O
  | n + 1, g => ContDiffOn ℝ ∞ g O ∧
    ∃ g' : Y → Icc a b →ᵇ F, HasTimeDerivs O n g' ∧ ∀ y ∈ O, HasTimeDeriv hab (g y) (g' y)

variable {hab} {n : ℕ} {g : Y → Icc a b →ᵇ F}

/-- The family itself is smooth in the parameter. -/
theorem HasTimeDerivs.contDiffOn (h : HasTimeDerivs hab O n g) : ContDiffOn ℝ ∞ g O := by
  cases n
  exacts [h, h.1]

/-- The value at one time is smooth in the parameter. -/
theorem HasTimeDerivs.contDiffOn_apply (h : HasTimeDerivs hab O n g) (s : Icc a b) :
    ContDiffOn ℝ ∞ (fun y => g y s) O := by
  let E : (Icc a b →ᵇ F) →L[ℝ] F := BoundedContinuousFunction.evalCLM ℝ s
  exact E.contDiff.comp_contDiffOn h.contDiffOn

/-- One derivative in time less. -/
theorem HasTimeDerivs.of_succ (h : HasTimeDerivs hab O (n + 1) g) : HasTimeDerivs hab O n g := by
  induction n generalizing g with
  | zero => exact h.1
  | succ n ih =>
    obtain ⟨h0, g', hg', hd⟩ := h
    exact ⟨h0, g', ih hg', hd⟩

/-- The derivatives of a family in a direction of the parameters. -/
theorem HasTimeDerivs.fderiv_apply [CompleteSpace F] (h : HasTimeDerivs hab O n g) (hO : IsOpen O)
    (e : Y) : HasTimeDerivs hab O n fun y => fderiv ℝ g y e := by
  have hs (g : Y → Icc a b →ᵇ F) (hg : ContDiffOn ℝ ∞ g O) :
      ContDiffOn ℝ ∞ (fun y => fderiv ℝ g y e) O :=
    (hg.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const
  induction n generalizing g with
  | zero => exact hs g h
  | succ n ih =>
    obtain ⟨h0, g', hg', hd⟩ := h
    refine ⟨hs g h0, _, ih hg', fun y hy s => ?_⟩
    have hgy := ((h0.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    have hgy' := ((hg'.contDiffOn.contDiffAt (hO.mem_nhds hy)).differentiableAt
      (by simp)).hasFDerivAt
    have h1 (s : Icc a b) : fderiv ℝ g y e s =
        fderiv ℝ g y e ⟨a, left_mem_Icc.2 hab⟩ + integralTo hab s (fderiv ℝ g' y e) := by
      have h2 := (((BoundedContinuousFunction.evalCLM ℝ ⟨a, left_mem_Icc.2 hab⟩).hasFDerivAt.comp y
        hgy).add ((integralTo hab s).hasFDerivAt.comp y hgy')).congr_of_eventuallyEq
          (f₁ := fun y => g y s) (by
            filter_upwards [hO.mem_nhds hy] with z hz using eq_add_integralTo hab (hd z hz) s)
      let E : (Icc a b →ᵇ F) →L[ℝ] F := BoundedContinuousFunction.evalCLM ℝ s
      have h3 : HasFDerivAt (fun y => g y s) (E.comp (fderiv ℝ g y)) y := E.hasFDerivAt.comp y hgy
      exact DFunLike.congr_fun (h3.unique h2) e
    have h2 := ((hasDerivAt_integralTo hab (fderiv ℝ g' y e) s).const_add
      (fderiv ℝ g y e ⟨a, left_mem_Icc.2 hab⟩)).hasDerivWithinAt (s := Icc a b)
    rw [projIcc_val] at h2
    refine h2.congr (fun r hr => ?_) ?_
    · rw [h1, projIcc_of_mem hab hr]
    · rw [h1, projIcc_val]

/-- Pairs of families. -/
theorem HasTimeDerivs.pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Y → Icc a b →ᵇ E} (hf : HasTimeDerivs hab O n f) (hg : HasTimeDerivs hab O n g) :
    HasTimeDerivs hab O n fun y => pairPath (f y, g y) := by
  have hs {f : Y → Icc a b →ᵇ E} {g : Y → Icc a b →ᵇ F} (hf : ContDiffOn ℝ ∞ f O)
      (hg : ContDiffOn ℝ ∞ g O) : ContDiffOn ℝ ∞ (fun y => pairPath (f y, g y)) O :=
    (pairPath (F := F) (E := E)).contDiff.comp_contDiffOn (hf.prodMk hg)
  induction n generalizing f g with
  | zero => exact hs hf hg
  | succ n ih =>
    obtain ⟨hf0, f', hf', hfd⟩ := hf
    obtain ⟨hg0, g', hg', hgd⟩ := hg
    refine ⟨hs hf0 hg0, _, ih hf' hg', fun y hy s => ?_⟩
    simp only [pairPath_apply]
    exact (hfd y hy s).prodMk (hgd y hy s)

/-- Families of constant functions. -/
theorem HasTimeDerivs.const (n : ℕ) {c : Y → F} (hc : ContDiffOn ℝ ∞ c O) :
    HasTimeDerivs hab O n fun y => BoundedContinuousFunction.const (Icc a b) (c y) := by
  let L : F →L[ℝ] Icc a b →ᵇ F := LinearMap.mkContinuous
    { toFun := BoundedContinuousFunction.const (Icc a b)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun x => by
    rw [one_mul]
    exact BoundedContinuousFunction.norm_const_le x
  induction n generalizing c with
  | zero => exact L.contDiff.comp_contDiffOn hc
  | succ n ih => exact ⟨L.contDiff.comp_contDiffOn hc, _, ih (contDiffOn_const (c := 0)),
      fun y _ s => hasDerivWithinAt_const _ _ _⟩

/-- The values of a function of a function. -/
theorem superpose_apply_of_forall {α E : Type*} [TopologicalSpace α] [CompactSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Set E} (hN : IsOpen N) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f N) {c : α →ᵇ E} (hc : ∀ s, c s ∈ N) (s : α) :
    superpose f c s = f (c s) :=
  ((eventually_superpose_apply hN hf (isCompact_range c.continuous) (range_subset_iff.2 hc)
    fun t => mem_range_self t).self_of_nhds s).2

/-- A smooth map of the line onto `[a, b]`. -/
def foldLine (a b σ : ℝ) : ℝ := a + (b - a) * ((1 + Real.sin σ) / 2)

/-- A continuous map of `[a, b]` to the line that `foldLine` undoes. -/
def unfoldLine (a b : ℝ) : Icc a b →ᵇ ℝ := .mkOfCompact
  ⟨fun s => Real.arcsin (2 * ((s - a) / (b - a)) - 1), by
    have := Real.continuous_arcsin
    fun_prop⟩

/-- The map `foldLine` is smooth. -/
theorem contDiff_foldLine (a b : ℝ) : ContDiff ℝ ∞ (foldLine a b) :=
  contDiff_const.add (contDiff_const.mul ((contDiff_const.add Real.contDiff_sin).div_const 2))

/-- The values of `foldLine`. -/
theorem foldLine_mem (hab : a ≤ b) (σ : ℝ) : foldLine a b σ ∈ Icc a b := by
  have h1 := Real.neg_one_le_sin σ
  have h2 := Real.sin_le_one σ
  constructor <;> unfold foldLine <;> nlinarith

/-- The map `foldLine` undoes `unfoldLine`. -/
theorem foldLine_unfoldLine (hab : a < b) (s : Icc a b) : foldLine a b (unfoldLine a b s) = s := by
  have h := sub_pos.2 hab
  have h1 : 0 ≤ (s - a) / (b - a) := div_nonneg (sub_nonneg.2 s.2.1) h.le
  have h2 : (s - a) / (b - a) ≤ 1 := (div_le_one h).2 (by linarith [s.2.2])
  have h3 : Real.sin (unfoldLine a b s) = 2 * ((s - a) / (b - a)) - 1 :=
    Real.sin_arcsin (by linarith) (by linarith)
  have h4 := h.ne'
  rw [foldLine, h3]
  field_simp
  ring

section Time

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The function `s ↦ f (s, c s)` on `[a, b]`. -/
def superposeTime (f : ℝ × E → F) (c : Icc a b →ᵇ E) : Icc a b →ᵇ F :=
  superpose (fun q : ℝ × E => f (foldLine a b q.1, q.2)) (pairPath (unfoldLine a b, c))

variable {N : Set (ℝ × E)} {f : ℝ × E → F}

/-- What `superposeTime` uses. -/
theorem superposeTime_aux (hab : a < b) (hN : IsOpen N)
    (hf : ContDiffOn ℝ ∞ f (Icc a b ×ˢ univ ∩ N)) :
    IsOpen ((fun q : ℝ × E => (foldLine a b q.1, q.2)) ⁻¹' N) ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × E => f (foldLine a b q.1, q.2))
        ((fun q : ℝ × E => (foldLine a b q.1, q.2)) ⁻¹' N) ∧
      ∀ c : Icc a b →ᵇ E, (∀ s : Icc a b, ((s : ℝ), c s) ∈ N) → ∀ s,
        pairPath (unfoldLine a b, c) s ∈ (fun q : ℝ × E => (foldLine a b q.1, q.2)) ⁻¹' N := by
  have h : ContDiff ℝ ∞ fun q : ℝ × E => (foldLine a b q.1, q.2) :=
    ((contDiff_foldLine a b).comp contDiff_fst).prodMk contDiff_snd
  refine ⟨hN.preimage h.continuous, hf.comp h.contDiffOn fun q hq =>
    ⟨⟨foldLine_mem hab.le q.1, mem_univ _⟩, hq⟩, fun c hc s => ?_⟩
  rw [mem_preimage]
  simpa only [pairPath_apply, foldLine_unfoldLine hab] using hc s

/-- The values of `superposeTime`. -/
theorem superposeTime_apply (hab : a < b) (hN : IsOpen N)
    (hf : ContDiffOn ℝ ∞ f (Icc a b ×ˢ univ ∩ N)) {c : Icc a b →ᵇ E}
    (hc : ∀ s : Icc a b, ((s : ℝ), c s) ∈ N) (s : Icc a b) : superposeTime f c s = f (s, c s) := by
  obtain ⟨h1, h2, h3⟩ := superposeTime_aux hab hN hf
  rw [superposeTime, superpose_apply_of_forall h1 h2 (h3 c hc)]
  simp only [pairPath_apply, foldLine_unfoldLine hab]

/-- The function `superposeTime f c` depends smoothly on `c`. -/
theorem contDiffOn_superposeTime (hab : a < b) (hN : IsOpen N)
    (hf : ContDiffOn ℝ ∞ f (Icc a b ×ˢ univ ∩ N)) {c : Y → Icc a b →ᵇ E} (h : ContDiffOn ℝ ∞ c O)
    (hc : ∀ y ∈ O, ∀ s : Icc a b, ((s : ℝ), c y s) ∈ N) :
    ContDiffOn ℝ ∞ (fun y => superposeTime f (c y)) O := fun y hy => by
  have : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.2 hab.le⟩⟩
  obtain ⟨h1, h2, h3⟩ := superposeTime_aux hab hN hf
  have h4 : ContDiffOn ℝ ∞ (fun y => pairPath (unfoldLine a b, c y)) O :=
    (pairPath (F := E) (E := ℝ)).contDiff.comp_contDiffOn (contDiffOn_const.prodMk h)
  exact (contDiffAt_superpose h1 h2 (isCompact_range (pairPath (unfoldLine a b, c y)).continuous)
    (range_subset_iff.2 (h3 _ (hc y hy))) fun t => mem_range_self t).comp_contDiffWithinAt y
      (h4 y hy)

/-- The inclusion of `[a, b]` has the derivative `1`. -/
theorem hasDerivWithinAt_projIcc (hab : a ≤ b) (s : Icc a b) :
    HasDerivWithinAt (fun r => (projIcc a b hab r : ℝ)) 1 (Icc a b) s :=
  (hasDerivWithinAt_id (s : ℝ) _).congr
    (fun _ hr => congrArg Subtype.val (projIcc_of_mem hab hr))
    (congrArg Subtype.val (projIcc_val hab s))

/-- A smooth function of the time and of a family. -/
theorem HasTimeDerivs.superpose (hab' : a < b) (hN : IsOpen N)
    (hf : ContDiffOn ℝ ∞ f (Icc a b ×ˢ univ ∩ N)) {c : Y → Icc a b →ᵇ E}
    (h : HasTimeDerivs hab O n c) (hc : ∀ y ∈ O, ∀ s : Icc a b, ((s : ℝ), c y s) ∈ N) :
    HasTimeDerivs hab O n fun y => superposeTime f (c y) := by
  have hs := contDiffOn_superposeTime hab' hN hf h.contDiffOn hc
  induction n generalizing E with
  | zero => exact hs
  | succ n ih =>
    obtain ⟨h0, c', hc', hd⟩ := h
    have hu : UniqueDiffOn ℝ (Icc a b ×ˢ univ ∩ N) :=
      ((uniqueDiffOn_Icc hab').prod uniqueDiffOn_univ).inter hN
    have hN' : IsOpen ((fun q : ℝ × E × E => (q.1, q.2.1)) ⁻¹' N) := hN.preimage (by fun_prop)
    have hf' : ContDiffOn ℝ ∞ (fun q : ℝ × E × E =>
        fderivWithin ℝ f (Icc a b ×ˢ univ ∩ N) (q.1, q.2.1) (1, q.2.2))
          (Icc a b ×ˢ univ ∩ (fun q : ℝ × E × E => (q.1, q.2.1)) ⁻¹' N) :=
      ((hf.fderivWithin hu (by simp)).comp (f := fun q : ℝ × E × E => (q.1, q.2.1))
        (contDiff_fst.prodMk contDiff_snd.fst).contDiffOn fun q hq =>
          ⟨⟨hq.1.1, mem_univ _⟩, hq.2⟩).clm_apply
            (contDiff_const.prodMk contDiff_snd.snd).contDiffOn
    have h1 := (HasTimeDerivs.of_succ ⟨h0, c', hc', hd⟩).pair hc'
    have h2 : ∀ y ∈ O, ∀ s : Icc a b, ((s : ℝ), pairPath (c y, c' y) s) ∈
        (fun q : ℝ × E × E => (q.1, q.2.1)) ⁻¹' N := fun y hy s => by
      rw [pairPath_apply]
      exact hc y hy s
    refine ⟨hs, _, ih hN' hf' h1 h2 (contDiffOn_superposeTime hab' hN' hf' h1.contDiffOn h2),
      fun y hy s => ?_⟩
    rw [superposeTime_apply hab' hN' hf' (h2 y hy), pairPath_apply]
    simp only [superposeTime_apply hab' hN hf (hc y hy)]
    have h3 := (hf.differentiableOn (by simp) _
      ⟨⟨s.2, mem_univ _⟩, hc y hy s⟩).hasFDerivWithinAt
    exact HasFDerivWithinAt.comp_hasDerivWithinAt (t := Icc a b ×ˢ univ ∩ N) (s : ℝ)
      (by rwa [projIcc_val]) ((hasDerivWithinAt_projIcc hab s).prodMk (hd y hy s))
        fun r _ => ⟨⟨Subtype.coe_prop _, mem_univ _⟩, hc y hy _⟩

end Time

/-- A family with `n + 1` derivatives is a smooth function of the parameter, followed by a linear
map that has `n` derivatives in `s`. -/
theorem HasTimeDerivs.exists_eq_apply {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {g : Y → Icc a b →ᵇ F} (h : HasTimeDerivs hab O (n + 1) g) :
    ∃ (B : Type v) (_ : NormedAddCommGroup B) (_ : NormedSpace ℝ B) (γ : Y → B) (E : ℝ → B →L[ℝ] F),
      ContDiffOn ℝ ∞ γ O ∧ ContDiff ℝ n E ∧ ∀ y ∈ O, ∀ s : Icc a b, g y s = E s (γ y) := by
  have h1 := h.contDiffOn_apply ⟨a, left_mem_Icc.2 hab⟩
  induction n generalizing g with
  | zero =>
    obtain ⟨h0, g', hg', hd⟩ := h
    exact ⟨F × (Icc a b →ᵇ F), inferInstance, inferInstance, _, fun s =>
      ContinuousLinearMap.fst ℝ _ _ + (integralTo hab s).comp (ContinuousLinearMap.snd ℝ _ _),
        h1.prodMk hg', contDiff_zero.2
          (continuous_const.add ((continuous_integralTo hab).clm_comp continuous_const)),
            fun y hy s => eq_add_integralTo hab (hd y hy) s⟩
  | succ n ih =>
    obtain ⟨h0, g', hg', hd⟩ := h
    obtain ⟨B, _, _, γ, E, hγ, hE, hγE⟩ := ih hg' (hg'.contDiffOn_apply _)
    have h2 (s : ℝ) : HasDerivAt (fun s => ∫ r in a..s, E r) (E s) s :=
      intervalIntegral.integral_hasDerivAt_right (hE.continuous.intervalIntegrable _ _)
        hE.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hE.continuous.continuousAt
    have h3 : ContDiff ℝ (n + 1) fun s => ∫ r in a..s, E r := contDiff_succ_iff_deriv.2
      ⟨fun s => (h2 s).differentiableAt, by simp, by rwa [funext fun s => (h2 s).deriv]⟩
    refine ⟨F × B, inferInstance, inferInstance, _, fun s => ContinuousLinearMap.fst ℝ _ _ +
      (∫ r in a..s, E r).comp (ContinuousLinearMap.snd ℝ _ _), h1.prodMk hγ,
        contDiff_const.add (h3.clm_comp contDiff_const), fun y hy s => ?_⟩
    refine (eq_add_integralTo hab (hd y hy) s).trans (congrArg _ ?_)
    rw [integralTo_apply]
    refine Eq.trans ?_ (ContinuousLinearMap.intervalIntegral_apply
      (hE.continuous.intervalIntegrable _ _) _).symm
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le s.2.1] at hr
    simp only [projIcc_of_mem hab ⟨hr.1, hr.2.trans s.2.2⟩, hγE y hy]
    rfl

end SemilinearFlow

open SemilinearFlow in
/-- **Families that solve an equation are smooth up to an edge.** -/
theorem contDiffOn_of_hasDerivWithinAt_apply {Y V : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {a b : ℝ} (hab : a < b) {O : Set Y}
    (hO : IsOpen O) {u : Y → Icc a b →ᵇ V} (hu : ContDiffOn ℝ ∞ u O) (e : Y)
    {N : Set (ℝ × Y × V × V)} (hN : IsOpen N) {G : ℝ × Y × V × V → V}
    (hG : ContDiffOn ℝ ∞ G (Icc a b ×ˢ univ ∩ N))
    (h : ∀ y ∈ O, ∀ s : Icc a b, (s.1, y, u y s, fderiv ℝ u y e s) ∈ N ∧
      HasDerivWithinAt (fun r => u y (projIcc a b hab.le r)) (G (s, y, u y s, fderiv ℝ u y e s))
        (Icc a b) s) :
    ContDiffOn ℝ ∞ (fun x : Y × ℝ => u x.1 (projIcc a b hab.le x.2)) (O ×ˢ Icc a b) := by
  have hn (n : ℕ) : HasTimeDerivs hab.le O n u := by
    induction n with
    | zero => exact hu
    | succ n ih =>
      have h1 := (HasTimeDerivs.const (hab := hab.le) n (contDiffOn_id (s := O))).pair
        (ih.pair (ih.fderiv_apply hO e))
      have h2 (y : Y) (s : Icc a b) : pairPath (BoundedContinuousFunction.const (Icc a b) (id y),
          pairPath (u y, fderiv ℝ u y e)) s = (y, u y s, fderiv ℝ u y e s) := by
        simp only [pairPath_apply]
        rfl
      have h3 : ∀ y ∈ O, ∀ s : Icc a b, ((s : ℝ),
          pairPath (BoundedContinuousFunction.const (Icc a b) (id y),
            pairPath (u y, fderiv ℝ u y e)) s) ∈ N := fun y hy s => by
        rw [h2]
        exact (h y hy s).1
      refine ⟨hu, _, h1.superpose hab hN hG h3, fun y hy s => ?_⟩
      rw [superposeTime_apply hab hN hG (h3 y hy), h2]
      exact (h y hy s).2
  refine contDiffOn_infty.2 fun n => ?_
  obtain ⟨B, _, _, γ, E, hγ, hE, hγE⟩ := (hn (n + 1)).exists_eq_apply
  have hγn : ContDiffOn ℝ n γ O := hγ.of_le (by exact_mod_cast le_top)
  refine ((hE.contDiffOn.comp contDiffOn_snd (mapsTo_univ _ _)).clm_apply
    (hγn.comp contDiffOn_fst fun x hx => hx.1)).congr fun x hx => ?_
  rw [hγE x.1 hx.1, projIcc_of_mem hab.le hx.2]
  rfl
