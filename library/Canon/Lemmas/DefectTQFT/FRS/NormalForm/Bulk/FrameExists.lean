/-
Small frames at bulk insertions exist.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Frame
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Chart

/-!
# Existence of frames

The inverse of the preferred chart at a bulk insertion, after an affine map of small linear part,
is a frame there inside any given neighbourhood.

## Main results

* `DefectTQFT.FRS.exists_bulkFrame`: small frames.
-/

open CategoryTheory Set Metric Filter
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane)

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- The inverse of a preferred chart is a drawing map on every ball inside its target, with the
identity as differential at the centre. -/
theorem isDrawingMap_extChartAt_symm {p : X.carrier} {r : ℝ} (hr : 0 < r)
    (hball : ball (extChartAt (𝓡∂ 2) p p) r ⊆ (extChartAt (𝓡∂ 2) p).target) :
    IsDrawingMap (extChartAt (𝓡∂ 2) p).symm (ball (extChartAt (𝓡∂ 2) p p) r) ∧
      ∀ w : Plane, drawDeriv (extChartAt (𝓡∂ 2) p).symm (ball (extChartAt (𝓡∂ 2) p p) r)
        (extChartAt (𝓡∂ 2) p p) w = w := by
  have hrange : ball (extChartAt (𝓡∂ 2) p p) r ⊆ range (𝓡∂ 2) :=
    hball.trans (extChartAt_target_subset_range _)
  have hd : ∀ z ∈ ball (extChartAt (𝓡∂ 2) p p) r,
      mfderivWithin 𝓘(ℝ, Plane) (𝓡∂ 2) (extChartAt (𝓡∂ 2) p).symm
          (ball (extChartAt (𝓡∂ 2) p p) r) z =
        mfderivWithin 𝓘(ℝ, Plane) (𝓡∂ 2) (extChartAt (𝓡∂ 2) p).symm (range (𝓡∂ 2)) z :=
    fun z hz => by
      have hn : range (𝓡∂ 2) ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds hz) hrange
      rw [mfderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hz), mfderivWithin_of_mem_nhds hn]
  refine ⟨⟨convex_ball _ _, ⟨extChartAt (𝓡∂ 2) p p,
    mem_interior.2 ⟨_, Subset.rfl, isOpen_ball, mem_ball_self hr⟩⟩,
    (contMDiffOn_extChartAt_symm p).mono hball, (extChartAt (𝓡∂ 2) p).symm.injOn.mono hball,
    fun z hz => ?_⟩, fun w => ?_⟩
  · rw [hd z hz]
    exact (isInvertible_mfderivWithin_extChartAt_symm (hball hz)).injective
  · rw [drawDeriv, hd _ (mem_ball_self hr)]
    erw [mfderivWithin_range_extChartAt_symm]
    rfl

/-- **Small frames exist**, at every bulk insertion and inside every neighbourhood of it. -/
theorem exists_bulkFrame (b : X.Bulk) {O : Set X.carrier} (hO : O ∈ 𝓝 (X.bulkPt b)) :
    ∃ F : BulkFrame X b, F '' F.dom ⊆ O := by
  set φ := extChartAt (𝓡∂ 2) (X.bulkPt b) with hφ
  set c : Plane := φ (X.bulkPt b)
  have hc : c ∈ interior (range (𝓡∂ 2)) := X.bulkPt_interior b
  have hn : O ∩ (𝓡∂ 2).interior X.carrier ∈ 𝓝 (φ.symm c) := by
    rw [extChartAt_to_inv]
    exact inter_mem hO (((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)).mem_nhds (X.bulkPt_interior b))
  have ht : φ.target ∈ 𝓝 c := by
    rw [← nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hc)]
    exact extChartAt_target_mem_nhdsWithin _
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem ht ((continuousAt_extChartAt_symm _).preimage_mem_nhds hn))
  obtain ⟨hD, hid⟩ := isDrawingMap_extChartAt_symm hr fun z hz => (hball hz).1
  obtain ⟨σ, hσ, hsign⟩ := hD.exists_sign X.orientation
  set g : Plane := X.bulkVec b with hg
  have hg0 : g ≠ 0 := X.bulkVec_ne_zero b
  set h : Plane := !₂[g 1, -g 0] with hh
  have harea : 0 < area h g := by
    have h2 : 0 < g 0 ^ 2 + g 1 ^ 2 := by
      refine lt_of_le_of_ne (by positivity) fun e => hg0 ?_
      have e0 : g 0 = 0 := by nlinarith [sq_nonneg (g 1), sq_nonneg (g 0)]
      have e1 : g 1 = 0 := by nlinarith [sq_nonneg (g 1), sq_nonneg (g 0)]
      ext i
      fin_cases i <;> simp [e0, e1]
    simp only [area, hh, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  have hN : (0 : ℝ) < 12 * (‖h‖ + ‖g‖) + 1 := by positivity
  set δ := r / (12 * (‖h‖ + ‖g‖) + 1) with hδ
  have hδ0 : 0 < δ := div_pos hr hN
  set L := affineSquare c ((σ * δ) • h) (δ • g) with hL
  have hL0 : L (0, 0) = c := by simp [hL, affineSquare]
  have harea' : 0 < σ * area ((σ * δ) • h) (δ • g) := by
    have : σ * area ((σ * δ) • h) (δ • g) = σ * σ * (δ * δ * area h g) := by
      simp only [area, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [this, show σ * σ = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul]
    positivity
  have hrect : frameRect ⊆ L ⁻¹' ball c r := fun q hq => by
    have hσ' : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have h1 : |q.1| ≤ 12 := abs_le.2 ⟨by linarith [hq.1.1], hq.1.2⟩
    have h2 : |q.2| ≤ 12 := abs_le.2 ⟨hq.2.1, by linarith [hq.2.2]⟩
    rw [mem_preimage, mem_ball_iff_norm, hL]
    simp only [affineSquare, add_assoc, add_sub_cancel_left]
    calc ‖q.1 • (σ * δ) • h + q.2 • δ • g‖
        ≤ |q.1| * (δ * ‖h‖) + |q.2| * (δ * ‖g‖) := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          simp [norm_smul, hσ', abs_of_pos hδ0]
      _ ≤ 12 * (δ * ‖h‖) + 12 * (δ * ‖g‖) := by gcongr
      _ < δ * (12 * (‖h‖ + ‖g‖) + 1) := by linarith
      _ = r := div_mul_cancel₀ r hN.ne'
  have hs : ContDiff ℝ ∞ L := contDiff_affineSquare _ _ _
  have hd : ∀ q, L q ∈ ball c r → ∀ v : ℝ × ℝ,
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (φ.symm ∘ L) q v : Plane) =
        drawDeriv φ.symm (ball c r) (L q) (v.1 • (σ * δ) • h + v.2 • δ • g) := fun q hq v => by
    have hmf : MDifferentiableAt 𝓘(ℝ, Plane) (𝓡∂ 2) φ.symm (L q) :=
      ((hD.smooth _ hq).contMDiffAt (isOpen_ball.mem_nhds hq)).mdifferentiableAt (by simp)
    have := mfderiv_comp_apply q hmf ((hs.differentiable (by simp) q).mdifferentiableAt) v
    refine this.trans ?_
    rw [drawDeriv, mfderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hq), mfderiv_eq_fderiv]
    erw [fderiv_affineSquare]
    rfl
  refine ⟨{
    toFun := φ.symm ∘ L
    dom := L ⁻¹' ball c r
    isOpen_dom := isOpen_ball.preimage hs.continuous
    rect_subset := hrect
    contMDiffOn := hD.smooth.comp hs.contMDiff.contMDiffOn fun q hq => hq
    injOn := hD.injOn.comp (affineSquare_injective
      (right_ne_zero_of_mul harea'.ne')).injOn fun q hq => hq
    mapsTo_interior := fun q hq => (hball hq).2.2
    positive := fun q hq => ?_
    map_zero := by rw [Function.comp_apply, hL0]; exact extChartAt_to_inv _
    germ := ⟨δ, hδ0, ?_⟩ }, image_subset_iff.2 fun q hq => (hball hq).2.1⟩
  · have e1 := hd q hq (1, 0)
    have e2 := hd q hq (0, 1)
    simp only [one_smul, zero_smul, add_zero, zero_add] at e1 e2
    erw [e1, e2]
    exact (hsign _ hq _ _).2 harea'
  · have e := hd (0, 0) (by rw [hL0]; exact mem_ball_self hr) (0, 1)
    simp only [one_smul, zero_smul, zero_add] at e
    rw [hL0] at e
    exact e.trans (hid _)

end DefectTQFT.FRS

end
