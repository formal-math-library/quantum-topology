/-
Curves on the interval, charted on the half line.
-/
import Canon.Lemmas.Bordism.CornerCharts
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Curves on the interval

The interval `[0, 1]`, charted on the quadrant `ℝ¹₊` by `Bordism.Corners.iccCharted`, is the domain
of a curve `z ↦ γ z` for every map `γ` of the line. The curve is smooth when `γ` is, and its
differential is the derivative of `γ`, up to the sign of the chart.

## Main results

* `ComplementaryLemmas.IntervalCurve.contMDiff`: the curve is smooth.
* `ComplementaryLemmas.IntervalCurve.hasMFDerivAt`: its differential.
* `ComplementaryLemmas.IntervalCurve.mfderiv_injective`: it is immersed where `γ` is.
* `ComplementaryLemmas.IntervalCurve.isEmbedding`: it is an embedding when `γ` is injective.
-/

open Set Filter Topology Bordism.Corners
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.IntervalCurve

attribute [local instance] halfSpaceCharted iccCharted isManifold_Icc

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {γ : ℝ → F}

/-- In the chart at a point the curve is `γ` after an affine map. -/
theorem writtenInExtChartAt_eventuallyEq (γ : ℝ → F) (z : Icc (0 : ℝ) 1) :
    writtenInExtChartAt (modelWithCornersEuclideanQuadrant 1) 𝓘(ℝ, F) z (fun w => γ w)
      =ᶠ[𝓝[range (modelWithCornersEuclideanQuadrant 1)]
        (extChartAt (modelWithCornersEuclideanQuadrant 1) z z)]
      fun u => γ (iccSign z * u 0 + iccCoord z 0) := by
  filter_upwards [iccCoord_extChartAt_symm z] with u hu
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.comp_apply, id_eq, hu, ← iccCoord_eq]

/-- The chart coordinate at a point, read back, is the point. -/
theorem iccSign_mul_add (z : Icc (0 : ℝ) 1) :
    iccSign z * extChartAt (modelWithCornersEuclideanQuadrant 1) z z 0 + iccCoord z 0 = z := by
  rw [extChartAt_Icc_apply]
  simp only [iccCoord, iccSign]
  split_ifs <;> ring

/-- The curve of a smooth map of the line is smooth. -/
theorem contMDiff (hγ : ContDiff ℝ ∞ γ) :
    ContMDiff (modelWithCornersEuclideanQuadrant 1) 𝓘(ℝ, F) ∞ fun z : Icc (0 : ℝ) 1 => γ z := by
  intro z
  rw [contMDiffAt_iff]
  refine ⟨(hγ.continuous.comp continuous_subtype_val).continuousAt, ?_⟩
  have h := writtenInExtChartAt_eventuallyEq γ z
  exact (ContDiff.contDiffWithinAt (by fun_prop)).congr_of_eventuallyEq h
    (h.eq_of_nhdsWithin (mem_range_self _))

/-- The differential of the curve at a point is the derivative of `γ` there, with the sign of the
chart. -/
theorem hasMFDerivAt {z : Icc (0 : ℝ) 1} {v : F} (hγ : HasDerivAt γ v z) :
    HasMFDerivAt (modelWithCornersEuclideanQuadrant 1) 𝓘(ℝ, F) (fun w : Icc (0 : ℝ) 1 => γ w) z
      ((iccSign z • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight v) := by
  have h := writtenInExtChartAt_eventuallyEq γ z
  refine ⟨(ContinuousAt.comp (g := γ) (f := ((↑) : Icc (0 : ℝ) 1 → ℝ)) hγ.continuousAt
    continuous_subtype_val.continuousAt), ?_⟩
  refine HasFDerivWithinAt.congr_of_eventuallyEq ?_ h (h.eq_of_nhdsWithin (mem_range_self _))
  refine HasFDerivAt.hasFDerivWithinAt ?_
  have h1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) => iccSign z * u 0 + iccCoord z 0)
      (iccSign z • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
      (extChartAt (modelWithCornersEuclideanQuadrant 1) z z) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt).const_mul _).add_const _
  rw [← iccSign_mul_add z] at hγ
  exact (HasFDerivAt.comp (extChartAt (modelWithCornersEuclideanQuadrant 1) z z)
    (f := fun u : EuclideanSpace ℝ (Fin 1) => iccSign z * u 0 + iccCoord z 0) hγ.hasFDerivAt
    h1).congr_fderiv (ContinuousLinearMap.ext fun u => rfl)

/-- The curve is immersed where the derivative of `γ` does not vanish. -/
theorem mfderiv_injective {z : Icc (0 : ℝ) 1} {v : F} (hγ : HasDerivAt γ v z) (hv : v ≠ 0) :
    Function.Injective (mfderiv (modelWithCornersEuclideanQuadrant 1) 𝓘(ℝ, F)
      (fun w : Icc (0 : ℝ) 1 => γ w) z) := by
  refine injective_mfderiv_of_hasMFDerivAt (hasMFDerivAt hγ) fun a b hab => ?_
  have hs : iccSign z ≠ 0 := by
    unfold iccSign
    split_ifs <;> norm_num
  have h : (iccSign z * a 0) • v = (iccSign z * b 0) • v := hab
  ext i
  rw [Subsingleton.elim i 0]
  exact mul_left_cancel₀ hs (smul_left_injective ℝ hv h)

omit [NormedSpace ℝ F] in
/-- The curve is an embedding when `γ` is continuous, and injective on `[0, 1]`. -/
theorem isEmbedding (hγ : Continuous γ) (h : InjOn γ (Icc 0 1)) :
    IsEmbedding fun z : Icc (0 : ℝ) 1 => γ z :=
  ((hγ.comp continuous_subtype_val).isClosedEmbedding fun a b hab =>
    Subtype.ext (h a.2 b.2 hab)).isEmbedding

/-- A curve in `ℝⁿ` is differentiated coordinate by coordinate. -/
theorem hasDerivAt_of_forall {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {t : ℝ} (h : ∀ i, HasDerivAt (fun s => γ s i) (v i) t) :
    HasDerivAt γ v t :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℝ).symm.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.2 h)

/-- Of the directions of the cube `[0, 1]^(1 + k)` only the last one is not among the first `k`. -/
theorem le_val_iff {k : ℕ} (i : Fin (1 + k)) : k ≤ i.val ↔ i = ⟨k, by omega⟩ := by
  rw [Fin.ext_iff]
  have := i.isLt
  constructor <;> intro h <;> simp only at * <;> omega

/-- If a curve reaches the bottom or the top of the cube `[0, 1]^(1 + k)` at its two ends only, then
the number of these faces through a point of it is the corner index of the point. -/
theorem card_faces_eq_cornerIndex {k : ℕ} (P : Fin (1 + k) → Prop) [DecidablePred P]
    (z : Icc (0 : ℝ) 1) (h : P ⟨k, by omega⟩ ↔ (z : ℝ) = 0 ∨ (z : ℝ) = 1) :
    (Finset.univ.filter fun i : Fin (1 + k) => k ≤ i.val ∧ P i).card =
      (chartAt (EuclideanQuadrant 1) z).cornerIndex z := by
  refine Eq.trans ?_ (cornerIndex_Icc z).symm
  by_cases hz : (z : ℝ) = 0 ∨ (z : ℝ) = 1
  · rw [if_pos hz, Finset.card_eq_one]
    refine ⟨⟨k, by omega⟩, Finset.ext fun i => ?_⟩
    rw [Finset.mem_filter, Finset.mem_singleton, le_val_iff]
    exact ⟨fun h => h.2.1, fun hi => ⟨Finset.mem_univ _, hi, hi ▸ h.2 hz⟩⟩
  · rw [if_neg hz, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro i - ⟨hi, h'⟩
    rw [(le_val_iff i).1 hi] at h'
    exact hz (h.1 h')

/-- A curve from the bottom of the square to its top that leaves the one and reaches the other
running along the side. -/
def flat (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[1 / 4 + t / 2, t ^ 2 * (3 - 2 * t)]

/-- The derivative of the curve `flat`: at the ends `t = 0` and `t = 1` its second coordinate
vanishes. -/
theorem hasDerivAt_flat (t : ℝ) : HasDerivAt flat !₂[1 / 2, 6 * t * (1 - t)] t :=
  hasDerivAt_of_forall fun i => by
    fin_cases i
    · simpa [flat] using ((hasDerivAt_id t).div_const 2).const_add (1 / 4 : ℝ)
    · have h := (hasDerivAt_pow 2 t).mul (((hasDerivAt_id t).const_mul 2).const_sub 3)
      exact h.congr_deriv (by simp; ring)

end ComplementaryLemmas.IntervalCurve
