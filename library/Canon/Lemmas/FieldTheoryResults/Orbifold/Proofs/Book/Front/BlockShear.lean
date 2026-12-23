/-
Squeezes and shears of space along the axis of a holed rectangle.
-/
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.Block
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.SlamBlock.Planar
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Squeezes along the axis

A map of space that moves the first coordinate increasingly, and shears and scales the two others
by amounts that depend on the first, is an injective oriented local diffeomorphism.  An increasing
smooth function can be the identity on an interval and squeeze what is near it into any margin.

## Main definitions

* `FieldTheoryResults.Orbifold.blockShear`: the maps.

## Main results

* `FieldTheoryResults.Orbifold.exists_increasing_squeeze`: the functions.
* `FieldTheoryResults.Orbifold.blockShear_spec`: the maps are oriented local diffeomorphisms.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

/-! ### Squeezes of the line -/

/-- **An increasing squeeze**: the identity on an interval, and what is up to `L` beyond it goes
into the margin `δ`. -/
theorem exists_increasing_squeeze {A B : ℝ} (hAB : A < B) {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧ (∀ t ∈ Icc A B, φ t = t) ∧
      ∀ t ∈ Icc (A - L) (B + L), φ t ∈ Icc (A - δ) (B + δ) := by
  obtain ⟨q, hq, hq'⟩ := exists_squeeze hAB.le hL hδ
  have hs : ContDiff ℝ ∞ q := contMDiff_iff_contDiff.1 q.contMDiff
  have hs' : ContDiff ℝ ∞ q.symm := contMDiff_iff_contDiff.1 q.symm.contMDiff
  have hne : ∀ t, deriv q t ≠ 0 := fun t h => by
    have h2 := ((hs'.differentiable (by simp) (q t)).hasDerivAt.comp t
      (hs.differentiable (by simp) t).hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun x => (q.symm_apply_apply x).symm)
    simpa [h] using h2.unique (hasDerivAt_id t)
  obtain ⟨c, hcA, hcB⟩ := exists_between hAB
  have hc : 0 < deriv q c := by
    rw [(show (q : ℝ → ℝ) =ᶠ[𝓝 c] id from by
      filter_upwards [Icc_mem_nhds hcA hcB] with x hx using hq x hx).deriv_eq]
    simp
  refine ⟨q, hs, fun t => ?_, hq, hq'⟩
  by_contra h
  obtain ⟨x, -, hx⟩ := intermediate_value_uIcc ((hs.continuous_deriv (by simp)).continuousOn
    (s := uIcc t c)) (mem_uIcc.2 (Or.inl ⟨not_lt.1 h, hc.le⟩))
  exact hne x hx

/-! ### Shears -/

/-- The map of space which moves the first coordinate by `φ`, and scales the others by `μ` and
shears them by `α`, `β`. -/
def blockShear (φ α β μ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[φ (x 0), α (x 0) + μ (x 0) * x 1, β (x 0) + μ (x 0) * x 2]

theorem blockShear_apply (φ α β μ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    blockShear φ α β μ x 0 = φ (x 0) ∧ blockShear φ α β μ x 1 = α (x 0) + μ (x 0) * x 1 ∧
      blockShear φ α β μ x 2 = β (x 0) + μ (x 0) * x 2 := by
  simp [blockShear]

/-- **Shears are injective oriented local diffeomorphisms.** -/
theorem blockShear_spec {φ α β μ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hα : ContDiff ℝ ∞ α)
    (hβ : ContDiff ℝ ∞ β) (hμ : ContDiff ℝ ∞ μ) (hd : ∀ t, 0 < deriv φ t) (hμ0 : ∀ t, 0 < μ t) :
    ContDiff ℝ ∞ (blockShear φ α β μ) ∧ Injective (blockShear φ α β μ) ∧
      ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (blockShear φ α β μ) x ∧
        (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
          (blockShear φ α β μ) x := by
  have hp : ∀ j : Fin 3, ContDiff ℝ ∞ fun x : (EuclideanSpace ℝ (Fin 3)) => x j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have hs : ContDiff ℝ ∞ (blockShear φ α β μ) := by
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp [blockShear]
    · exact hφ.comp (hp 0)
    · exact (hα.comp (hp 0)).add ((hμ.comp (hp 0)).mul (hp 1))
    · exact (hβ.comp (hp 0)).add ((hμ.comp (hp 0)).mul (hp 2))
  have hinj : Injective (blockShear φ α β μ) := fun x y h => by
    obtain ⟨x0, x1, x2⟩ := blockShear_apply φ α β μ x
    obtain ⟨y0, y1, y2⟩ := blockShear_apply φ α β μ y
    have e0 : x 0 = y 0 := (strictMono_of_deriv_pos hd).injective (by rw [← x0, ← y0, h])
    ext j
    fin_cases j
    · exact e0
    · exact mul_left_cancel₀ (hμ0 (y 0)).ne' (add_left_cancel
        (by rw [h, y1, e0] at x1; exact x1.symm))
    · exact mul_left_cancel₀ (hμ0 (y 0)).ne' (add_left_cancel
        (by rw [h, y2, e0] at x2; exact x2.symm))
  refine ⟨hs, hinj, fun x => ?_⟩
  set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) := fderiv ℝ (blockShear φ α β μ)
      x
  have hcomp : ∀ (v : EuclideanSpace ℝ (Fin 3)) (j : Fin 3),
      L v j = fderiv ℝ (fun y => blockShear φ α β μ y j) x v := fun v j => by
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x
      (hs.differentiable (by simp) x).hasFDerivAt).fderiv
    exact (congrArg (fun M : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => M v) h).symm
  have hP : ∀ j : Fin 3, HasFDerivAt (fun y : (EuclideanSpace ℝ (Fin 3)) => y j)
      (EuclideanSpace.proj (𝕜 := ℝ) j) x :=
    fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  have h0 : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → HasFDerivAt
      (fun y : (EuclideanSpace ℝ (Fin 3)) => f (y 0))
      (deriv f (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x := fun {f} hf =>
    (hf.differentiable (by simp) (x 0)).hasDerivAt.comp_hasFDerivAt x (hP 0)
  have d0 : fderiv ℝ (fun y => blockShear φ α β μ y 0) x =
      deriv φ (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) := by
    simp only [blockShear_apply]
    exact (h0 hφ).fderiv
  have d1 : fderiv ℝ (fun y => blockShear φ α β μ y 1) x =
      deriv α (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
        (μ (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
          x 1 • (deriv μ (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) := by
    simp only [blockShear_apply]
    exact ((h0 hα).add ((h0 hμ).mul (hP 1))).fderiv
  have d2 : fderiv ℝ (fun y => blockShear φ α β μ y 2) x =
      deriv β (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
        (μ (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) +
          x 2 • (deriv μ (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) := by
    simp only [blockShear_apply]
    exact ((h0 hβ).add ((h0 hμ).mul (hP 2))).fderiv
  have hdet : 0 < LinearMap.det (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 3))) :=
      by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, hcomp, d0, d1, d2]
    have := hd (x 0)
    have := hμ0 (x 0)
    positivity
  refine ⟨Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (Filter.Eventually.of_forall fun y => hs.contDiffAt)
    (hs.differentiable (by simp) x).hasFDerivAt ?_,
    Manifold.Orientation.preservesAt_ofModel_of_det_pos _ hdet⟩
  exact (LinearMap.equivOfDetNeZero (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 3)))
      hdet.ne').bijective

end FieldTheoryResults.Orbifold

end
