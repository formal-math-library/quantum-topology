/-
A height and a field tangent to the boundary that runs between the two ends of the height.
-/
import Canon.Bridge.Proofs.Sutured.EndFlow.InteriorModel
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Limits
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Pairs of a height and a field between two ends

The height has values in `[-1, 1]`, and off the interior it is at an end exactly where the field
vanishes.  In the interior the field has finitely many zeros, all linear, and everywhere else the
height increases along it.  Then the height increases strictly along every orbit that is not
fixed.

## Main definitions

* `Sutured.EndFlow.IsEndPair ι v f`: the pair.
* `Sutured.EndFlow.IsPairFlow ι v Θ φ`: its two flows.

## Main results

* `Sutured.EndFlow.IsEndPair.neg`: the opposite pair.
* `Sutured.EndFlow.IsPairFlow.strictMono_height`: the height increases along the orbits.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.EndFlow

universe u

variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] {P : Type u} [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) P] [IsManifold (𝓡 n) ∞ P] {ι : P → M}
  {v : M → EuclideanSpace ℝ (Fin n)} {f : M → ℝ}

/-- The height `f` runs along the field `v` from the end `-1` to the end `1`, and the field is
tangent to the boundary and has only finitely many linear zeros besides the ends. -/
structure IsEndPair (ι : P → M) (v : M → EuclideanSpace ℝ (Fin n)) (f : M → ℝ) : Prop where
  /-- The map is a model of the interior. -/
  isInteriorModel : IsInteriorModel (n := n) ι
  /-- The field is smooth. -/
  contMDiff_field : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞
    fun q => (⟨q, v q⟩ : TangentBundle (𝓡∂ n) M)
  /-- The height is smooth. -/
  contMDiff_height : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ f
  /-- The height is between the ends. -/
  abs_le : ∀ q, |f q| ≤ 1
  /-- The ends are on the boundary. -/
  abs_lt : ∀ y, |f (ι y)| < 1
  /-- The field is tangent to the boundary. -/
  tangent : ∀ q, (𝓡∂ n).IsBoundaryPoint q → v q 0 = 0
  /-- On the boundary the field vanishes exactly at the ends. -/
  eq_zero_iff : ∀ q, (𝓡∂ n).IsBoundaryPoint q → (v q = 0 ↔ |f q| = 1)
  /-- Inside, the zeros are linear. -/
  linear : ∀ y, pullField ι v y = 0 → ∃ i, Canon.IsLinearZero (pullField ι v) y i
  /-- Inside, there are finitely many zeros. -/
  finite_zero : {y | pullField ι v y = 0}.Finite
  /-- The height increases along the field. -/
  increases : ∀ q, v q ≠ 0 → 0 < (show ℝ from mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f q (v q))

namespace IsEndPair

variable (h : IsEndPair ι v f)
include h

omit [IsManifold (𝓡 n) ∞ P] in
/-- A point at an end is on the boundary. -/
theorem isBoundaryPoint_of_abs {q : M} (hq : |f q| = 1) : (𝓡∂ n).IsBoundaryPoint q := by
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint]
  intro hi
  obtain ⟨y, rfl⟩ := h.isInteriorModel.range_eq.ge hi
  exact (h.abs_lt y).ne hq

omit [IsManifold (𝓡 n) ∞ P] in
/-- The field vanishes at the ends. -/
theorem eq_zero_of_abs {q : M} (hq : |f q| = 1) : v q = 0 :=
  (h.eq_zero_iff q (h.isBoundaryPoint_of_abs hq)).2 hq

omit [IsManifold (𝓡 n) ∞ P] in
/-- A zero of the field is at an end or is the image of a zero on the model. -/
theorem exists_of_eq_zero {q : M} (hq : v q = 0) (hf : |f q| ≠ 1) :
    ∃ y, ι y = q ∧ pullField ι v y = 0 := by
  have hi : q ∈ (𝓡∂ n).interior M := by
    by_contra hb
    exact hf ((h.eq_zero_iff q
      (((𝓡∂ n).isBoundaryPoint_iff_not_isInteriorPoint q).2 hb)).1 hq)
  obtain ⟨y, rfl⟩ := h.isInteriorModel.range_eq.ge hi
  exact ⟨y, rfl, (h.isInteriorModel.pullField_eq_zero_iff v y).2 hq⟩

/-- The field on the model is smooth. -/
theorem contMDiff_pull : ContMDiff (𝓡 n) (𝓡 n).tangent ∞
    fun y => (⟨y, pullField ι v y⟩ : TangentBundle (𝓡 n) P) :=
  h.isInteriorModel.contMDiff_pullField h.contMDiff_field

omit [IsManifold (𝓡 n) ∞ P] in
/-- The height on the model is smooth. -/
theorem contMDiff_comp : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f ∘ ι) :=
  h.contMDiff_height.comp h.isInteriorModel.contMDiff

omit [IsManifold (𝓡 n) ∞ P] in
/-- The rate of the height on the model is the rate on the manifold. -/
theorem differential_comp (w : M → EuclideanSpace ℝ (Fin n)) (y : P) :
    Canon.differential (𝓡 n) 𝓘(ℝ, ℝ) (f ∘ ι) y (pullField ι w y) =
      mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f (ι y) (w (ι y)) := by
  rw [Canon.differential, mfderiv_comp y (h.contMDiff_height.mdifferentiable (by simp) _)
    (h.isInteriorModel.contMDiff.mdifferentiable (by simp) _)]
  show mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f (ι y) (mfderiv (𝓡 n) (𝓡∂ n) ι y (pullField ι w y)) = _
  rw [h.isInteriorModel.mfderiv_pullField]

omit [IsManifold (𝓡 n) ∞ P] in
/-- Where the field on the model is nonzero the height increases along it. -/
theorem differential_pos {y : P} (hy : pullField ι v y ≠ 0) :
    0 < Canon.differential (𝓡 n) 𝓘(ℝ, ℝ) (f ∘ ι) y (pullField ι v y) := by
  rw [h.differential_comp]
  exact h.increases _ fun h0 => hy ((h.isInteriorModel.pullField_eq_zero_iff v y).2 h0)

/-- The opposite field and height form a pair. -/
theorem neg : IsEndPair ι (fun q => -v q) fun q => -f q := by
  have he : pullField ι (fun q => -v q) = fun y => -pullField ι v y :=
    funext fun y => h.isInteriorModel.pullField_neg v y
  refine ⟨h.isInteriorModel, h.contMDiff_field.neg_section, h.contMDiff_height.neg,
    fun q => by rw [abs_neg]; exact h.abs_le q, fun y => by rw [abs_neg]; exact h.abs_lt y,
    fun q hq => by simp [h.tangent q hq], fun q hq => by rw [neg_eq_zero, abs_neg]
                                                         exact h.eq_zero_iff q hq,
    fun y hy => ?_, ?_, fun q hq => ?_⟩
  · rw [he] at hy ⊢
    obtain ⟨i, hi⟩ := h.linear y (neg_eq_zero.1 hy)
    exact ⟨_, hi.neg⟩
  · rw [he]
    simpa using h.finite_zero
  · show 0 < (show ℝ from mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) (-f) q (-v q))
    rw [mfderiv_neg]
    have := h.increases q (neg_ne_zero.1 hq)
    show 0 < (show ℝ from -(mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f q (-v q)))
    have e : mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f q (-v q) = -(mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f q (v q)) :=
      map_neg _ _
    rw [e, neg_neg]
    exact this

end IsEndPair

/-- The flows of the field of a pair, on the manifold and on the model. -/
structure IsPairFlow (ι : P → M) (v : M → EuclideanSpace ℝ (Fin n)) (Θ : Flow ℝ M)
    (φ : ℝ → P → P) : Prop where
  /-- The orbits on the manifold are integral curves. -/
  isIntegralCurve : ∀ q, IsMIntegralCurve (I := 𝓡∂ n) (fun t => Θ t q) fun q => v q
  /-- The flow on the model. -/
  isFlowOf : Canon.IsFlowOf φ (pullField ι v)
  /-- The model map carries one flow into the other. -/
  map_flow : ∀ t y, ι (φ t y) = Θ t (ι y)

variable [T2Space M] [T2Space P] [CompactSpace M]

/-- A pair has flows. -/
theorem IsEndPair.exists_isPairFlow (h : IsEndPair ι v f) :
    ∃ Θ φ, IsPairFlow ι v Θ φ := by
  obtain ⟨Θ, φ, h₁, h₂, h₃⟩ := h.isInteriorModel.exists_flow h.contMDiff_field h.tangent
  exact ⟨Θ, φ, h₁, h₂, h₃⟩

namespace IsPairFlow

variable {Θ : Flow ℝ M} {φ : ℝ → P → P} (h : IsEndPair ι v f) (hF : IsPairFlow ι v Θ φ)
include h hF

omit [T2Space P] [CompactSpace M] in
/-- A zero of the field is fixed. -/
theorem eq_self {q : M} (hq : v q = 0) (t : ℝ) : Θ t q = q :=
  Manifold.eqOn_Ioo_of_isMIntegralCurveOn (h.contMDiff_field.of_le (by simp))
    (show (0 : ℝ) ∈ Ioo (-(|t| + 1)) (|t| + 1) from
      ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩)
    ((hF.isIntegralCurve q).isMIntegralCurveOn _)
    ((isMIntegralCurve_const (x := q) (v := fun q => v q) hq).isMIntegralCurveOn _)
    (Θ.map_zero_apply q) (abs_lt.1 (lt_add_one _))

omit [T2Space P] [CompactSpace M] in
/-- The ends are fixed. -/
theorem eq_self_of_abs {q : M} (hq : |f q| = 1) (t : ℝ) : Θ t q = q :=
  hF.eq_self h (h.eq_zero_of_abs hq) t

omit [T2Space P] [CompactSpace M] in
/-- An orbit through a point with nonzero field has nonzero field. -/
theorem field_ne_zero {q : M} (hq : v q ≠ 0) (t : ℝ) : v (Θ t q) ≠ 0 := fun h0 => hq <| by
  have := hF.eq_self h h0 (-t)
  rw [← Θ.map_add, neg_add_cancel, Θ.map_zero_apply] at this
  rw [this]
  exact h0

omit [T2Space M] [T2Space P] [CompactSpace M] in
/-- The rate of the height along an orbit. -/
theorem hasDerivAt_height (q : M) (t : ℝ) :
    HasDerivAt (fun s => f (Θ s q))
      (show ℝ from mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f (Θ t q) (v (Θ t q))) t := by
  have h1 := ((h.contMDiff_height.mdifferentiable (by simp) _).hasMFDerivAt (x := Θ t q)).comp t
    (hF.isIntegralCurve q t)
  rw [hasMFDerivAt_iff_hasFDerivAt] at h1
  have h2 : HasFDerivAt (fun s => f (Θ s q))
      ((show EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ from mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f (Θ t q)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (v (Θ t q)))) t := h1
  refine h2.hasDerivAt.congr_deriv ?_
  show (show EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ from mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f (Θ t q))
    ((1 : ℝ) • v (Θ t q)) = _
  rw [one_smul]
  rfl

omit [T2Space P] [CompactSpace M] in
/-- Off the zeros the height increases strictly along the orbit. -/
theorem strictMono_height {q : M} (hq : v q ≠ 0) : StrictMono fun t => f (Θ t q) := by
  refine strictMono_of_deriv_pos fun t => ?_
  rw [(hF.hasDerivAt_height h q t).deriv]
  exact h.increases _ (hF.field_ne_zero h hq t)

omit [T2Space P] [CompactSpace M] in
/-- The height never decreases along an orbit. -/
theorem monotone_height (q : M) : Monotone fun t => f (Θ t q) := by
  by_cases hq : v q = 0
  · intro s t _
    simp [hF.eq_self h hq]
  · exact (hF.strictMono_height h hq).monotone

omit [T2Space P] [CompactSpace M] in
/-- The height never decreases along an orbit of the model. -/
theorem monotone_comp (y : P) : Monotone fun t => f (ι (φ t y)) := by
  simp only [hF.map_flow]
  exact hF.monotone_height h (ι y)

omit [T2Space P] [CompactSpace M] in
/-- A zero on the model is fixed. -/
theorem flow_eq_self {y : P} (hy : pullField ι v y = 0) (t : ℝ) : φ t y = y :=
  h.isInteriorModel.isOpenEmbedding.injective (by
    rw [hF.map_flow]
    exact hF.eq_self h ((h.isInteriorModel.pullField_eq_zero_iff v y).1 hy) t)

/-- The flows of the opposite pair. -/
theorem neg : IsPairFlow ι (fun q => -v q) Θ.reverse fun t => φ (-t) := by
  obtain ⟨Θ', φ', hF'⟩ := h.neg.exists_isPairFlow
  have hΘ : ∀ t q, Θ' t q = Θ (-t) q := fun t q => by
    have h1 : IsMIntegralCurve (I := 𝓡∂ n) (fun s => Θ' (-s) q) fun q => v q := by
      have h2 := (hF'.isIntegralCurve q).comp_mul (-1)
      have e1 : ((fun s => Θ' s q) ∘ fun s : ℝ => s * -1) = fun s => Θ' (-s) q := by
        funext s; simp
      rw [e1] at h2
      intro t
      refine (h2 t).congr_mfderiv ?_
      congr 1
      show (-1 : ℝ) • -v (Θ' (-t) q) = v (Θ' (-t) q)
      simp
    simpa [Θ.map_zero_apply, Θ'.map_zero_apply] using
      Manifold.eqOn_Ioo_of_isMIntegralCurveOn (h.contMDiff_field.of_le (by simp))
        (show (0 : ℝ) ∈ Ioo (-(|t| + 1)) (|t| + 1) from
          ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩)
        (h1.isMIntegralCurveOn _) ((hF.isIntegralCurve q).isMIntegralCurveOn _) (by simp)
        (show -t ∈ Ioo (-(|t| + 1)) (|t| + 1) from
          ⟨by linarith [le_abs_self t], by linarith [neg_abs_le t]⟩)
  refine ⟨fun q => ?_, ?_, fun t y => hF.map_flow (-t) y⟩
  · rw [show (fun t => Θ.reverse t q) = fun t => Θ' t q from funext fun t => (hΘ t q).symm]
    exact hF'.isIntegralCurve q
  · have : pullField ι (fun q => -v q) = fun y => -pullField ι v y :=
      funext fun y => h.isInteriorModel.pullField_neg v y
    rw [this]
    exact hF.isFlowOf.reverse

end IsPairFlow

end Sutured.EndFlow
