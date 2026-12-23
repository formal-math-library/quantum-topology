/-
Paths of structures of a surface, read in a chart along a coordinate of the strip.
-/
import Canon.Lemmas.BorderedFloer.CurveBootstrap.PlanarStructure
import Canon.Lemmas.FloerAnalysis.CPT.Limit
import Canon.Lemmas.FloerAnalysis.CPT.PlanarCurl

/-!
# A surface curve in a chart

A curve of a bordered diagram follows, at the source point `z`, the structure `J (Re v z)` of the
path.  For a compact family of paths of positive structures on a surface, a chart that keeps the
orientation and strip coordinates with bounded derivatives, the coefficients in the chart have
bounded derivatives on a box, square to `-1` and are positive; the equation of the curve becomes
the planar equation.

## Main results

* `BorderedFloer.CurveBootstrap.area_planeDet`: a linear map multiplies areas by its determinant.
* `BorderedFloer.CurveBootstrap.hasUniformDerivBounds_chartAlong`: the bounds.
* `BorderedFloer.CurveBootstrap.chartAlong_sq`, `BorderedFloer.CurveBootstrap.chartAlong_pos`.
* `BorderedFloer.CurveBootstrap.planar_equation`, `BorderedFloer.CurveBootstrap.surface_equation`:
  the equation on the surface and in the chart.
-/

open Set Metric FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace BorderedFloer.CurveBootstrap

/-- A linear map of the plane multiplies areas by its determinant. -/
theorem area_planeDet (M : ℂ →L[ℝ] ℂ) (v w : ℂ) :
    area (M v) (M w) = CPT.planeDet M * area v w := by
  rw [CPT.apply_eq_re_im M v, CPT.apply_eq_re_im M w]
  simp only [area, CPT.planeDet, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]

/-- The coefficients in the chart `φ` of the path `P` along the strip coordinate `σ`. -/
def chartAlong (φ : OpenPartialHomeomorph S ℂ) (P : EndomorphismPath 𝓘(ℝ, ℂ) S)
    (σ : ℝ × ℝ → ℝ) (q : (ℝ × ℝ) × ℂ) : ℂ →L[ℝ] ℂ :=
  chartCoeff φ (pathFamily (fun _ : Unit => P) ()) ((σ q.1, 0), q.2)

variable {φ : OpenPartialHomeomorph S ℂ} {ι κ : Type*}

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The coefficients along a coordinate are those of the family that depends on the point of the
strip through the coordinate. -/
theorem chartAlong_eq (P : EndomorphismPath 𝓘(ℝ, ℂ) S) (σ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) (y : ℂ) :
    chartAlong φ P σ (z, y) = chartCoeff φ (fun w => P (σ w)) (z, y) := rfl

/-- **The bounds.**  For a compact family of paths and strip coordinates with values in `[0, 1]`
and bounded derivatives, the coefficients in a chart have bounded derivatives on a box. -/
theorem hasUniformDerivBounds_chartAlong [TopologicalSpace ι] [CompactSpace ι]
    {P : ι → EndomorphismPath 𝓘(ℝ, ℂ) S} (hP : Continuous P)
    (hac : ∀ i, IsAlmostComplexPath 𝓘(ℝ, ℂ) (P i))
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S) {R : ℝ} (hR : 0 < R)
    (hsub : closedBall 0 R ⊆ φ.target) {σ : κ → ℝ × ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hσ : HasUniformDerivBounds ⊤ σ (Icc (0 : ℝ) 1 ×ˢ Icc (-T) T))
    (hσ01 : ∀ j, MapsTo (σ j) (Icc (0 : ℝ) 1 ×ˢ Icc (-T) T) (Icc 0 1)) (π : κ → ι) :
    HasUniformDerivBounds ⊤ (fun j => chartAlong φ (P (π j)) (σ j)) (box T R) := by
  have hfam : IsStructureFamily (∅ : Set S) (∅ : Set S) (pathFamily P) :=
    isStructureFamily_pathFamily hP hac
      (fun φ L h i y hy hyL => absurd ((h.2 _ (φ.map_target hy)).2 (by rwa [φ.right_inv hy]))
        (notMem_empty _))
      fun φ L h i y hy hyL => absurd ((h.2 _ (φ.map_target hy)).2 (by rwa [φ.right_inv hy]))
        (notMem_empty _)
  set B : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-T) T
  have hBu : UniqueDiffOn ℝ B :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by linarith))
  have hball : UniqueDiffOn ℝ (closedBall (0 : ℂ) R) :=
    uniqueDiffOn_convex (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self hR)⟩
  have hSu : UniqueDiffOn ℝ ((Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall (0 : ℂ) R) :=
    (uniqueDiffOn_closedStrip).prod hball
  have hbu := uniqueDiffOn_box hT hR
  have hfst : UniqueDiffOn ℝ (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℂ ⁻¹' B) := by
    simpa [← prod_univ] using hBu.prod (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℂ))
  have hin : HasUniformDerivBounds ⊤ (fun j q => ((σ j q.1, (0 : ℝ)), q.2)) (box T R) := by
    have h1 := hσ.comp_clm hBu (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℂ) hfst hbu fun q hq => hq.1
    exact (h1.prodMk (HasUniformDerivBounds.of_const (C := 0) fun _ => by simp) hbu).prodMk
      ((HasUniformDerivBounds.of_clm (ContinuousLinearMap.id ℝ ℂ)
        (isCompact_closedBall (0 : ℂ) R).isBounded hball).comp_clm hball
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℂ)
        (by simpa [← univ_prod] using (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ × ℝ)).prod hball) hbu
        fun q hq => hq.2) hbu
  exact ((hfam.bounded φ hφ 0 R hR hsub).comp_index π).comp hin hSu hbu
    fun j q hq => ⟨⟨hσ01 j hq.1, trivial⟩, hq.2⟩

/-- The coefficients square to `-1`. -/
theorem chartAlong_sq {P : EndomorphismPath 𝓘(ℝ, ℂ) S} (hac : IsAlmostComplexPath 𝓘(ℝ, ℂ) P)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S) {σ : ℝ × ℝ → ℝ} {q : (ℝ × ℝ) × ℂ}
    (hq : q.2 ∈ φ.target) (hσ : σ q.1 ∈ Icc (0 : ℝ) 1) (w : ℂ) :
    chartAlong φ P σ q (chartAlong φ P σ q w) = -w :=
  chartCoeff_sq hφ hq (fun v => hac.1 _ hσ _ v) w

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- In a chart that keeps the orientation the coefficients are positive. -/
theorem chartAlong_pos {P : EndomorphismPath 𝓘(ℝ, ℂ) S}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S) {σ : ℝ × ℝ → ℝ} {q : (ℝ × ℝ) × ℂ}
    (hq : q.2 ∈ φ.target) (hdet : 0 ≤ CPT.planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (φ.symm q.2)))
    (hpos : ∀ v : ℂ, 0 ≤ area v (P (σ q.1) (φ.symm q.2) v)) (w : ℂ) :
    0 ≤ area w (chartAlong φ P σ q w) := by
  set M : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (φ.symm q.2)
  set M' : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm q.2
  have hw : M (M' w) = w := mfderiv_apply_mfderiv_symm hφ hq w
  show 0 ≤ area w (M (P (σ q.1) (φ.symm q.2) (M' w)))
  refine (mul_nonneg hdet (hpos (M' w))).trans_eq ?_
  refine (area_planeDet M (M' w) _).symm.trans ?_
  exact congrArg (fun x => area x (M (P (σ q.1) (φ.symm q.2) (M' w)))) hw

/-- The planar equation of a map that follows the path along the coordinate. -/
theorem planar_equation {P : EndomorphismPath 𝓘(ℝ, ℂ) S}
    (hac : IsAlmostComplexPath 𝓘(ℝ, ℂ) P) (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S)
    {f : ℝ × ℝ → S} {σ : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) f z) (hz : f z ∈ φ.source)
    (hσ : σ z ∈ Icc (0 : ℝ) 1)
    (h : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) f z (0, 1) =
      P (σ z) (f z) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) f z (1, 0))) :
    fderiv ℝ (φ ∘ f) z (1, 0) +
      chartAlong φ P σ (z, φ (f z)) (fderiv ℝ (φ ∘ f) z (0, 1)) = 0 :=
  fderiv_comp_equation (J := fun w => P (σ w)) hφ hf hz (by
    rw [h, hac.1 _ hσ]
    exact add_neg_cancel _)

/-- A map that solves the planar equation follows the path. -/
theorem surface_equation {P : EndomorphismPath 𝓘(ℝ, ℂ) S}
    (hac : IsAlmostComplexPath 𝓘(ℝ, ℂ) P) (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S)
    {f : ℝ × ℝ → S} {σ : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) f z) (hz : f z ∈ φ.source)
    (hσ : σ z ∈ Icc (0 : ℝ) 1)
    (h : fderiv ℝ (φ ∘ f) z (1, 0) +
      chartAlong φ P σ (z, φ (f z)) (fderiv ℝ (φ ∘ f) z (0, 1)) = 0) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) f z (0, 1) =
      P (σ z) (f z) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) f z (1, 0)) := by
  have h0 := congrArg (P (σ z) (f z))
    (equation_of_fderiv_comp (J := fun w => P (σ w)) hφ hf hz h)
  rw [map_add, map_zero, hac.1 _ hσ, add_neg_eq_zero] at h0
  exact h0.symm

end BorderedFloer.CurveBootstrap
