import Canon.Geometry.Manifold.MorseTheory.BaseFlow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

open Set Manifold
open scoped Manifold

noncomputable section
namespace BaseFlowSanity

section General

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [TopologicalSpace B] [ChartedSpace HB B] (J : ModelWithCorners ℝ EB HB)

/-- For a non-critical `m` (`η m ≠ 0`), `D̄_m(η)` is empty. -/
theorem compactifiedDescendingSpace_eq_empty (h : B → ℝ) (η : (b : B) → TangentSpace J b)
    {m : B} (hm : η m ≠ 0) : compactifiedDescendingSpace J h η m = ∅ :=
  eq_empty_of_forall_notMem fun _ hγ ↦ hm hγ.1

/-- For a non-critical `m` (`η m ≠ 0`), `Ā_m(η)` is empty. -/
theorem compactifiedAscendingSpace_eq_empty (h : B → ℝ) (η : (b : B) → TangentSpace J b)
    {m : B} (hm : η m ≠ 0) : compactifiedAscendingSpace J h η m = ∅ :=
  eq_empty_of_forall_notMem fun _ hγ ↦ hm hγ.1

/-- For a critical `m`, the constant path at `m` (the point `m ∈ D_m(η)`) lies in `D̄_m(η)`. -/
theorem const_mem_compactifiedDescendingSpace (h : B → ℝ) (η : (b : B) → TangentSpace J b)
    {m : B} (hm : η m = 0) :
    ContinuousMap.const unitInterval m ∈ compactifiedDescendingSpace J h η m :=
  ⟨hm, rfl, fun s ↦ by simp only [ContinuousMap.const_apply]; ring, fun _ _ hs ↦ absurd hm hs⟩

/-- For a critical `m`, the constant path at `m` (the point `m ∈ A_m(η)`) lies in `Ā_m(η)`. -/
theorem const_mem_compactifiedAscendingSpace (h : B → ℝ) (η : (b : B) → TangentSpace J b)
    {m : B} (hm : η m = 0) :
    ContinuousMap.const unitInterval m ∈ compactifiedAscendingSpace J h η m :=
  ⟨hm, rfl, fun s ↦ by simp only [ContinuousMap.const_apply]; ring, fun _ _ hs ↦ absurd hm hs⟩

end General

/-- The height `h(x) = -x` on `ℝ`. -/
def hLin : ℝ → ℝ := fun x ↦ -x

/-- The real function `x ↦ -x²(x - 1)²`, with zeros `0` and `1`. -/
def ηPoly (x : ℝ) : ℝ := -(x ^ 2 * (x - 1) ^ 2)

/-- The field `η(x) = -x²(x - 1)²` on `ℝ`, with zeros `0` and `1`. -/
def ηTwo : (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x := ηPoly

/-- The path `s ↦ 2s`, from `0` through `1` (at `s = 1/2`) to `2`. -/
def γDown : C(unitInterval, ℝ) := ⟨fun s ↦ 2 * (s : ℝ), continuous_const.mul continuous_subtype_val⟩

/-- The path `s ↦ 2s - 2`, from `-2` to `0`. -/
def γUp : C(unitInterval, ℝ) :=
  ⟨fun s ↦ 2 * (s : ℝ) - 2, (continuous_const.mul continuous_subtype_val).sub continuous_const⟩

/-- The path `s ↦ 2s²`, a reparametrisation of `γDown`. -/
def γSq : C(unitInterval, ℝ) :=
  ⟨fun s ↦ 2 * (s : ℝ) ^ 2, continuous_const.mul (continuous_subtype_val.pow 2)⟩

/-- A derivative on `ℝ` of a function agreeing with `γ` on `[0, 1]` is the velocity of the
extension of `γ` at an interior parameter. -/
theorem hasMFDerivAt_extend (γ : C(unitInterval, ℝ)) (g : ℝ → ℝ)
    (hγ : ∀ t : unitInterval, γ t = g t) {s : ℝ} (v : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hd : HasDerivAt g v s) :
    HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℝ) (IccExtend (zero_le_one' ℝ) γ) s
      (ContinuousLinearMap.toSpanSingleton ℝ v) := by
  refine hasMFDerivAt_iff_hasFDerivAt.2 (hd.hasFDerivAt.congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
  rw [IccExtend_of_mem _ _ (Ioo_subset_Icc_self ht)]
  exact hγ _

/-- Off the zeros of `ηPoly`, velocity `2` is a positive multiple of `-ηPoly`. -/
theorem velocity_two {x : ℝ} (hx : ηPoly x ≠ 0) : ∃ C : ℝ, 0 < C ∧ -(C * ηPoly x) = 2 := by
  have hP : x ^ 2 * (x - 1) ^ 2 ≠ 0 := fun h0 ↦ hx (by simp only [ηPoly, h0, neg_zero])
  have hP' : 0 < x ^ 2 * (x - 1) ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hP)
  refine ⟨2 / (x ^ 2 * (x - 1) ^ 2), div_pos two_pos hP', ?_⟩
  simp only [ηPoly]
  rw [mul_neg, neg_neg, div_mul_cancel₀ _ hP]

/-- The line `2s` through the zero `1` of `η` is a height-parametrised flow-line of `-η`: the
velocity clause is waived exactly at the singular parameter `s = 1/2`. -/
theorem isHeightFlowLine_γDown : IsHeightFlowLine 𝓘(ℝ, ℝ) hLin ηTwo γDown := by
  refine ⟨fun s ↦ ?_, fun s hs hη ↦ ?_⟩
  · simp only [hLin, γDown, ContinuousMap.coe_mk, Set.Icc.coe_zero, Set.Icc.coe_one]
    ring
  · obtain ⟨C, hC, hv⟩ := velocity_two (x := γDown s) hη
    refine ⟨C, hC, ?_⟩
    have hd : HasDerivAt (fun t : ℝ ↦ 2 * t) (-(C * ηPoly (γDown s))) s := by
      rw [hv]
      simpa using (hasDerivAt_id' (s : ℝ)).const_mul (2 : ℝ)
    exact hasMFDerivAt_extend γDown _ (fun _ ↦ rfl) _ hs hd

/-- The line `2s - 2` from `-2` to `0` is a height-parametrised flow-line of `-η`. -/
theorem isHeightFlowLine_γUp : IsHeightFlowLine 𝓘(ℝ, ℝ) hLin ηTwo γUp := by
  refine ⟨fun s ↦ ?_, fun s hs hη ↦ ?_⟩
  · simp only [hLin, γUp, ContinuousMap.coe_mk, Set.Icc.coe_zero, Set.Icc.coe_one]
    ring
  · obtain ⟨C, hC, hv⟩ := velocity_two (x := γUp s) hη
    refine ⟨C, hC, ?_⟩
    have hd : HasDerivAt (fun t : ℝ ↦ 2 * t - 2) (-(C * ηPoly (γUp s))) s := by
      rw [hv]
      exact (hasDerivAt_sub_const_iff (2 : ℝ)).2
        (by simpa using (hasDerivAt_id' (s : ℝ)).const_mul (2 : ℝ))
    exact hasMFDerivAt_extend γUp _ (fun _ ↦ rfl) _ hs hd

/-- The reparametrisation `2s²` of the same line is not height-parametrised. -/
theorem not_isHeightFlowLine_γSq : ¬ IsHeightFlowLine 𝓘(ℝ, ℝ) hLin ηTwo γSq := by
  rintro ⟨haff, -⟩
  have := haff ⟨1 / 2, by norm_num, by norm_num⟩
  norm_num [hLin, γSq] at this

/-- The once-broken line `0 → 1 → 2` lies in `D̄_0(η)`. -/
theorem γDown_mem_compactifiedDescendingSpace :
    γDown ∈ compactifiedDescendingSpace 𝓘(ℝ, ℝ) hLin ηTwo 0 :=
  ⟨(by norm_num [ηPoly] : ηPoly 0 = 0),
    show 2 * ((0 : unitInterval) : ℝ) = 0 by simp, isHeightFlowLine_γDown⟩

/-- The unbroken line from `-2` to `0` lies in `Ā_0(η)`. -/
theorem γUp_mem_compactifiedAscendingSpace :
    γUp ∈ compactifiedAscendingSpace 𝓘(ℝ, ℝ) hLin ηTwo 0 :=
  ⟨(by norm_num [ηPoly] : ηPoly 0 = 0),
    show 2 * ((1 : unitInterval) : ℝ) - 2 = 0 by simp, isHeightFlowLine_γUp⟩

/-- The once-broken line `0 → 1 → 2` of `D̄_0(η)` has exactly one singular point, at `1`. -/
theorem flowLineSingularPoints_γDown : flowLineSingularPoints 𝓘(ℝ, ℝ) ηTwo 0 γDown = {1} := by
  ext r
  constructor
  · rintro ⟨-, hr, hr0⟩
    have hr' : r ^ 2 * (r - 1) ^ 2 = 0 := neg_eq_zero.1 (hr : ηPoly r = 0)
    rcases mul_eq_zero.1 hr' with h0 | h0
    · exact absurd ((pow_eq_zero_iff two_ne_zero).1 h0) hr0
    · have := (pow_eq_zero_iff two_ne_zero).1 h0
      show r = 1
      linarith
  · rintro rfl
    refine ⟨⟨⟨1 / 2, by norm_num, by norm_num⟩, ?_⟩, ?_, one_ne_zero⟩
    · show 2 * (1 / 2 : ℝ) = 1
      norm_num
    · exact (by norm_num [ηPoly] : ηPoly 1 = 0)

/-- The unbroken line `-2 → 0` of `Ā_0(η)` has no singular point (its end `0 = m` is not one). -/
theorem flowLineSingularPoints_γUp : flowLineSingularPoints 𝓘(ℝ, ℝ) ηTwo 0 γUp = ∅ := by
  refine eq_empty_of_forall_notMem fun r ⟨⟨s, hs⟩, hr, hr0⟩ ↦ ?_
  have hr' : r ^ 2 * (r - 1) ^ 2 = 0 := neg_eq_zero.1 (hr : ηPoly r = 0)
  have hs' : 2 * (s : ℝ) - 2 = r := hs
  rcases mul_eq_zero.1 hr' with h0 | h0
  · exact hr0 ((pow_eq_zero_iff two_ne_zero).1 h0)
  · have := (pow_eq_zero_iff two_ne_zero).1 h0
    have := s.2.2
    linarith

end BaseFlowSanity
