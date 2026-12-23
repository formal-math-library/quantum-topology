import Canon.Lemmas.Analysis.Sard
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphChart
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Regular values of a height on a fibrewise submanifold

Let `S` be a fibrewise submanifold of `E × P` and `τ` a linear height on `E`.  A point of `S` is
regular when the height does not vanish on the tangent space of its member there, and a height is
a regular value at a parameter when all points of that member at this height are regular.  By
Sard's theorem every interval of heights contains a regular value at each parameter, and when the
height and the parameter together are proper on `S` the pairs of a parameter and a regular value
form an open set.

## Main definitions

* `CobordismProgram.IsRegularPoint S τ q`, `CobordismProgram.IsRegularHeight S τ s a`.

## Main results

* `CobordismProgram.exists_isRegularHeight_mem`: every open interval contains a regular value.
* `CobordismProgram.isOpen_setOf_isRegularHeight`: regularity is open.
-/

open Set Filter MeasureTheory Canon.Bordism
open scoped Topology ContDiff

namespace CobordismProgram

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type*} [TopologicalSpace P] {d : ℕ} {S : Set (E × P)} {τ : E →L[ℝ] ℝ}

/-- The height does not vanish on the tangent space of the member at the point. -/
def IsRegularPoint (S : Set (E × P)) (τ : E →L[ℝ] ℝ) (q : E × P) : Prop :=
  ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1), τ v ≠ 0

/-- All points of the member at the parameter `s` of height `a` are regular. -/
def IsRegularHeight (S : Set (E × P)) (τ : E →L[ℝ] ℝ) (s : P) (a : ℝ) : Prop :=
  ∀ e, (e, s) ∈ S → τ e = a → IsRegularPoint S τ (e, s)

/-- In a chart a point is regular when the derivative of the height read in the chart does not
vanish. -/
theorem isRegularPoint_iff_chart {q : E × P} (hq : q ∈ S)
    {Φ : OpenPartialHomeomorph (E × P) (E × P)} {L : Submodule ℝ E} (hqΦ : q ∈ Φ.source)
    (hsnd : ∀ p ∈ Φ.source, (Φ p).2 = p.2)
    (hs : IsSmoothAlongFibres (fun p ↦ (Φ p).1) Φ.source)
    (hs' : IsSmoothAlongFibres (fun p ↦ (Φ.symm p).1) Φ.target)
    (hmem : ∀ p ∈ Φ.source, (p ∈ S ↔ (Φ p).1 ∈ L)) :
    IsRegularPoint S τ q ↔
      ∃ w ∈ L, τ (fibreDeriv (fun p ↦ (Φ.symm p).1) (Φ q) w) ≠ 0 := by
  rw [IsRegularPoint, (span_tangentConeAt_eq_map hq hqΦ hsnd hs hs' hmem).1]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, h⟩
    exact ⟨w, hw, h⟩
  · rintro ⟨w, hw, h⟩
    exact ⟨_, ⟨w, hw, rfl⟩, h⟩

/-- Near a regular point all points are regular. -/
theorem eventually_isRegularPoint (hS : IsFibrewiseSubmanifold d S) {q : E × P} (hq : q ∈ S)
    (h : IsRegularPoint S τ q) : ∀ᶠ p in 𝓝 q, p ∈ S → IsRegularPoint S τ p := by
  obtain ⟨Φ, L, hqΦ, -, hsnd, hs, hs', hmem⟩ := hS q hq
  obtain ⟨w, hw, hne⟩ := (isRegularPoint_iff_chart hq hqΦ hsnd hs hs' hmem).1 h
  have hcont : ContinuousAt (fun p ↦ τ (fibreDeriv (fun p ↦ (Φ.symm p).1) (Φ p) w)) q := by
    refine τ.continuous.continuousAt.comp ?_
    refine ((ContinuousLinearMap.apply ℝ E w).continuous.continuousAt.comp ?_)
    exact ((((IsContDiffAlongFibres.succ_iff Φ.open_target).1
      (hs'.contDiffAlongFibres 1)).2.2.continuousOn).continuousAt
      (Φ.open_target.mem_nhds (Φ.map_source hqΦ))).comp (Φ.continuousAt hqΦ)
  filter_upwards [Φ.open_source.mem_nhds hqΦ, hcont.eventually_ne hne] with p hp hp' hpS
  exact (isRegularPoint_iff_chart hpS hp hsnd hs hs' hmem).2 ⟨w, hw, hp'⟩

/-- The critical values of one member form a null set. -/
theorem volume_setOf_not_isRegularHeight (hS : IsFibrewiseSubmanifold d S) (s : P) :
    volume {a | ¬ IsRegularHeight S τ s a} = 0 := by
  let A : Set E := {e | (e, s) ∈ S}
  choose Φ L hΦ _ hsnd hs hs' hmem using fun e : A ↦ hS (e.1, s) e.2
  let O : A → Set A := fun e ↦ {e' | (e'.1, s) ∈ (Φ e).source}
  obtain ⟨T, hT, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable O fun e ↦
    (Φ e).open_source.preimage (continuous_subtype_val.prodMk continuous_const)
  -- the height read in a chart, and the set of its arguments
  let U : ∀ e : A, Set (L e) := fun e ↦ {y | ((y : E), s) ∈ (Φ e).target}
  let f : ∀ e : A, L e → ℝ := fun e y ↦ τ ((Φ e).symm ((y : E), s)).1
  have hderiv : ∀ e, ∀ y ∈ U e, HasFDerivAt (f e)
      ((τ.comp (fibreDeriv (fun p ↦ ((Φ e).symm p).1) ((y : E), s))).comp (L e).subtypeL) y :=
    fun e y hy ↦ by
      have h := (hs' e).hasFDerivAt (q := ((y : E), s)) hy
      exact ((τ.hasFDerivAt.comp ((L e).subtypeL y) h).comp y (L e).subtypeL.hasFDerivAt :)
  have hsub : {a | ¬ IsRegularHeight S τ s a} ⊆
      ⋃ e ∈ T, f e '' {y | y ∈ U e ∧ fderiv ℝ (f e) y = 0} := by
    intro a ha
    simp only [IsRegularHeight, not_forall, mem_ofPred_eq] at ha
    obtain ⟨e', he', rfl, hcrit⟩ := ha
    have : (⟨e', he'⟩ : A) ∈ ⋃ e ∈ T, O e := hcov ▸ mem_iUnion.2 ⟨⟨e', he'⟩, hΦ ⟨e', he'⟩⟩
    obtain ⟨e, heT, he⟩ := mem_iUnion₂.1 this
    let y : L e := ⟨(Φ e (e', s)).1, (hmem e _ he).1 he'⟩
    have hy : ((y : E), s) = Φ e (e', s) := Prod.ext rfl (hsnd e _ he).symm
    have hyU : y ∈ U e := show ((y : E), s) ∈ (Φ e).target from hy ▸ (Φ e).map_source he
    refine mem_iUnion₂.2 ⟨e, heT, y, ⟨hyU, ?_⟩, ?_⟩
    · rw [(hderiv e y hyU).fderiv, hy]
      ext w
      by_contra hw
      exact hcrit ((isRegularPoint_iff_chart he' he (hsnd e) (hs e) (hs' e) (hmem e)).2
        ⟨w, w.2, hw⟩)
    · show τ ((Φ e).symm ((y : E), s)).1 = τ e'
      rw [hy, (Φ e).left_inv he]
  refine measure_mono_null hsub ((measure_biUnion_null_iff hT).2 fun e _ ↦ ?_)
  have hU : IsOpen (U e) :=
    (Φ e).open_target.preimage ((L e).subtypeL.continuous.prodMk continuous_const)
  refine Sard.volume_image_setOf_fderiv_eq_zero hU fun y hy ↦ ?_
  exact (τ.contDiff.contDiffAt.comp y ((((hs' e).1 ((y : E), s) hy).comp y
    (L e).subtypeL.contDiff.contDiffAt :))).contDiffWithinAt

/-- Every open interval of heights contains a regular value. -/
theorem exists_isRegularHeight_mem (hS : IsFibrewiseSubmanifold d S) (s : P) {lo hi : ℝ}
    (h : lo < hi) : ∃ a ∈ Ioo lo hi, IsRegularHeight S τ s a := by
  by_contra hne
  simp only [not_exists, not_and] at hne
  have h0 : volume (Ioo lo hi) = 0 :=
    measure_mono_null (fun a ha ↦ hne a ha) (volume_setOf_not_isRegularHeight hS s)
  simp only [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at h0
  exact absurd h0 (not_le.2 h)

/-- When the height and the parameter are proper on the family, the pairs of a parameter and a
regular value form an open set. -/
theorem isOpen_setOf_isRegularHeight (hS : IsFibrewiseSubmanifold d S)
    (hproper : IsProperMap fun q : S ↦ (q.1.2, τ q.1.1)) :
    IsOpen {x : P × ℝ | IsRegularHeight S τ x.1 x.2} := by
  let C : Set S := {q | ¬ IsRegularPoint S τ q.1}
  have hC : IsClosed C := by
    refine ⟨isOpen_iff_mem_nhds.2 fun q hq ↦ ?_⟩
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (eventually_isRegularPoint hS q.2 (not_not.1 hq))] with p hp
    exact not_not.2 (hp p.2)
  rw [← isClosed_compl_iff]
  convert hproper.isClosedMap C hC using 1
  ext x
  simp only [mem_compl_iff, mem_ofPred_eq, IsRegularHeight, not_forall, mem_image]
  constructor
  · rintro ⟨e, he, hτ, hcrit⟩
    exact ⟨⟨(e, x.1), he⟩, hcrit, Prod.ext rfl hτ⟩
  · rintro ⟨⟨⟨e, s⟩, he⟩, hcrit, rfl⟩
    exact ⟨e, he, rfl, hcrit⟩

end CobordismProgram
