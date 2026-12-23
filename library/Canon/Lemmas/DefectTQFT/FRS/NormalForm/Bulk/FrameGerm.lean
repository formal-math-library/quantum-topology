/-
Frames at one bulk insertion, compared at it.
-/
import Canon.Lemmas.DefectTQFT.FRS.SurfacePairs
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.FrameChart

/-!
# The germs of frames

At its insertion a frame tells the side of a vector by the orientation and the germ alone, so two
frames at one insertion agree about it, and differ there by a triangular map with positive
diagonal.

## Main results

* `DefectTQFT.FRS.BulkFrame.isPositivePair_germ_iff`: the side by the germ.
* `DefectTQFT.FRS.BulkFrame.exists_germChange`: the triangular map.
-/

open CategoryTheory
open scoped Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {b : X.Bulk}

namespace BulkFrame

variable (F F' : BulkFrame X b)

/-- The origin is in the domain. -/
theorem zero_mem_dom : ((0, 0) : ℝ × ℝ) ∈ F.dom :=
  F.rect_subset ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-- **The side of a vector at the insertion**: its first coordinate is positive exactly when it
forms a positive pair with the germ. -/
theorem isPositivePair_germ_iff (v : ℝ × ℝ) :
    IsPositivePair X.orientation (F (0, 0))
      (F.diff (0, 0) v : TangentSpace (𝓡∂ 2) (F (0, 0)))
      (F.diff (0, 0) (0, 1) : TangentSpace (𝓡∂ 2) (F (0, 0))) ↔ 0 < v.1 := by
  obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair X.orientation (F (0, 0))
  have h := (hσ _ _).1 (F.positive _ F.zero_mem_dom)
  refine (hσ _ _).trans ?_
  change 0 < σ * area (F.diff (0, 0) (1, 0)) (F.diff (0, 0) (0, 1)) at h
  show 0 < σ * area (F.diff (0, 0) v) (F.diff (0, 0) (0, 1)) ↔ _
  have e : σ * area (F.diff (0, 0) v) (F.diff (0, 0) (0, 1)) =
      v.1 * (σ * area (F.diff (0, 0) (1, 0)) (F.diff (0, 0) (0, 1))) := by
    rw [F.diff_apply (0, 0) v]
    simp only [area, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [e, mul_pos_iff_of_pos_right h]

/-- The germs of two frames are positive multiples of each other. -/
theorem exists_diff_germ : ∃ c > (0 : ℝ), F'.diff (0, 0) (0, 1) = c • F.diff (0, 0) (0, 1) := by
  obtain ⟨r, hr, e⟩ := F.germ
  obtain ⟨r', hr', e'⟩ := F'.germ
  refine ⟨r' / r, div_pos hr' hr, ?_⟩
  show (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) F'.toFun (0, 0) (0, 1) : EuclideanSpace ℝ (Fin 2)) =
    (r' / r) • (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) F.toFun (0, 0) (0, 1) : EuclideanSpace ℝ (Fin 2))
  rw [e, e']
  exact ((smul_smul (r' / r) r (X.bulkVec b : EuclideanSpace ℝ (Fin 2))).trans
    (congrArg (· • (X.bulkVec b : EuclideanSpace ℝ (Fin 2))) (div_mul_cancel₀ r' hr.ne'))).symm

/-- **Two frames differ at the insertion by a triangular map with positive diagonal.** -/
theorem exists_germChange :
    ∃ p q r : ℝ, 0 < p ∧ 0 < r ∧
      ∀ v : ℝ × ℝ, F'.diff (0, 0) v = F.diff (0, 0) (p * v.1, q * v.1 + r * v.2) := by
  obtain ⟨c, hc, e⟩ := exists_diff_germ F F'
  obtain ⟨⟨p, q⟩, hpq⟩ := (F.bijective_diff F.zero_mem_dom).2 (F'.diff (0, 0) (1, 0))
  refine ⟨p, q, c, ?_, hc, fun v => ?_⟩
  · obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair X.orientation (F (0, 0))
    have h' := F'.positive _ F'.zero_mem_dom
    rw [show F'.toFun (0, 0) = F.toFun (0, 0) from F'.map_zero.trans F.map_zero.symm] at h'
    replace h' : 0 < σ * area (F'.diff (0, 0) (1, 0)) (F'.diff (0, 0) (0, 1)) := (hσ _ _).1 h'
    rw [e, ← hpq] at h'
    have h : 0 < σ * area (F.diff (0, 0) (p, q)) (F.diff (0, 0) (0, 1)) := by
      have he : σ * area (F.diff (0, 0) (p, q)) (c • F.diff (0, 0) (0, 1)) =
          c * (σ * area (F.diff (0, 0) (p, q)) (F.diff (0, 0) (0, 1))) := by
        simp only [area, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [he] at h'
      exact pos_of_mul_pos_right h' hc.le
    exact (F.isPositivePair_germ_iff (p, q)).1 ((hσ _ _).2 h)
  · rw [F'.diff_apply, F.diff_apply (0, 0) (_, _), e, ← hpq, F.diff_apply (0, 0) (p, q)]
    module

end BulkFrame

end DefectTQFT.FRS

end
