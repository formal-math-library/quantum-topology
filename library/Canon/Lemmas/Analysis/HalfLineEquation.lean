/-
Linear differential equations on the half line, depending smoothly on parameters.
-/
import Canon.Lemmas.Analysis.LinearEquationLine
import Canon.Lemmas.Analysis.Seeley.HalfSpace
import Canon.Lemmas.InstantonFloer.Closed.HolonomyTimeOne
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The equation `u' = β u` on the half line

For a coefficient `β` that is continuous on `[0, ∞)` the equation `u' = β u` in a Banach algebra
has one solution with `u 0 = 1`.  If `β` depends smoothly on time and on parameters, up to the
time zero, then so does the solution.  The parameters may run over an open set of a normed space
or of a manifold without boundary.

## Main results

* `HalfLineEquation.exists_solution`, `HalfLineEquation.eqOn_Ici`: existence and uniqueness.
* `HalfLineEquation.contDiffOn_solution`, `HalfLineEquation.contMDiffOn_solution`: smoothness in
  time and parameters.
-/

open Set Filter Metric
open scoped ContDiff Topology Manifold

noncomputable section

namespace HalfLineEquation

variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- A solution on the half line, run at the constant speed `t ≥ 0`, is a solution on `[0, 1]`. -/
theorem hasDerivWithinAt_comp_mul {γ u : ℝ → 𝔸}
    (hu : ∀ s, 0 ≤ s → HasDerivWithinAt u (γ s * u s) (Ici 0) s) {t σ : ℝ} (ht : 0 ≤ t)
    (hσ : σ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun x => u (t * x)) (t • γ (t * σ) * u (t * σ)) (Icc 0 1) σ := by
  have hmaps : MapsTo (fun x : ℝ => t * x) (Icc 0 1) (Ici 0) := fun x hx => mul_nonneg ht hx.1
  have h : HasDerivWithinAt (fun x : ℝ => t * x) t (Icc 0 1) σ := by
    simpa using ((hasDerivAt_id σ).const_mul t).hasDerivWithinAt
  rw [smul_mul_assoc]
  exact (hu (t * σ) (mul_nonneg ht hσ.1)).scomp σ h hmaps

/-- A linear equation on the half line with continuous coefficient has at most one solution with a
given initial value. -/
theorem eqOn_Ici {γ u v : ℝ → 𝔸} (hγ : ContinuousOn γ (Ici 0))
    (hu : ∀ t, 0 ≤ t → HasDerivWithinAt u (γ t * u t) (Ici 0) t)
    (hv : ∀ t, 0 ≤ t → HasDerivWithinAt v (γ t * v t) (Ici 0) t) (h0 : u 0 = v 0) :
    EqOn u v (Ici 0) := by
  intro t (ht : 0 ≤ t)
  have hc : ContinuousOn (fun σ => t • γ (t * σ)) (Icc 0 1) := by
    refine (hγ.comp (continuous_const.mul continuous_id).continuousOn fun x hx => ?_).const_smul t
    exact mul_nonneg ht hx.1
  have h := LinearTransport.eqOn_of_hasDerivWithinAt (γ := fun σ => t • γ (t * σ))
    (u := fun σ => u (t * σ)) (v := fun σ => v (t * σ)) hc
    (fun σ hσ => hasDerivWithinAt_comp_mul hu ht hσ)
    (fun σ hσ => hasDerivWithinAt_comp_mul hv ht hσ) (by simpa using h0)
    (right_mem_Icc.2 zero_le_one)
  simpa using h

variable [CompleteSpace 𝔸]

/-- A linear equation on the half line with continuous coefficient has a solution with the initial
value `1`. -/
theorem exists_solution {γ : ℝ → 𝔸} (hγ : ContinuousOn γ (Ici 0)) :
    ∃ u : ℝ → 𝔸, u 0 = 1 ∧ ∀ t, 0 ≤ t → HasDerivWithinAt u (γ t * u t) (Ici 0) t := by
  have hc : Continuous fun s => γ (max s 0) :=
    hγ.comp_continuous (continuous_id.max continuous_const) fun s => le_max_right s 0
  obtain ⟨u, hu0, hu⟩ := LinearEquationLine.exists_solution hc
  refine ⟨u, hu0, fun t ht => ?_⟩
  simpa [max_eq_left ht] using (hu t).hasDerivWithinAt (s := Ici 0)

variable [NormOneClass 𝔸] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- **Smooth dependence.**  If the coefficient is smooth in time and parameters up to time zero,
then so is the solution that starts at `1`. -/
theorem contDiffOn_solution {U : Set E} (hU : IsOpen U) {β u : ℝ × E → 𝔸}
    (hβ : ContDiffOn ℝ ∞ β (Ici 0 ×ˢ U)) (h0 : ∀ z ∈ U, u (0, z) = 1)
    (hu : ∀ t, 0 ≤ t → ∀ z ∈ U,
      HasDerivWithinAt (fun s => u (s, z)) (β (t, z) * u (t, z)) (Ici 0) t) :
    ContDiffOn ℝ ∞ u (Ici 0 ×ˢ U) := by
  rintro ⟨t₀, z₀⟩ ⟨ht₀, hz₀⟩
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz₀)
  have hint : (interior (closedBall z₀ r)).Nonempty :=
    ⟨z₀, interior_mono ball_subset_closedBall
      (by rw [interior_eq_iff_isOpen.2 isOpen_ball]; exact mem_ball_self hr)⟩
  have hf : ContDiffOn ℝ ∞ (fun p : E × ℝ => β (-p.2, p.1)) (closedBall z₀ r ×ˢ Iic 0) :=
    hβ.comp ((contDiff_snd.neg).prodMk contDiff_fst).contDiffOn fun p hp =>
      ⟨neg_nonneg.2 (show p.2 ≤ 0 from hp.2), hrU hp.1⟩
  obtain ⟨g, hg, hgβ⟩ := SeeleyExtension.exists_contDiffOn_extension_halfSpace
    (convex_closedBall z₀ r) hint isClosed_closedBall hf
  let χ : ContDiffBump z₀ := ⟨r / 3, 2 * r / 3, by positivity, by linarith⟩
  have hG : ContDiff ℝ ∞ fun p : E × ℝ => χ p.1 • g p := by
    refine contDiff_iff_contDiffAt.2 fun p => ?_
    by_cases hp : dist p.1 z₀ < r
    · refine (χ.contDiff.comp contDiff_fst).contDiffAt.smul (hg.contDiffAt ?_)
      rw [_root_.mem_nhds_iff]
      exact ⟨ball z₀ r ×ˢ univ, prod_mono ball_subset_closedBall Subset.rfl,
        isOpen_ball.prod isOpen_univ, hp, trivial⟩
    · refine (contDiffAt_const (c := (0 : 𝔸))).congr_of_eventuallyEq ?_
      have hopen : IsOpen {q : E × ℝ | 2 * r / 3 < dist q.1 z₀} :=
        isOpen_lt continuous_const (continuous_fst.dist continuous_const)
      filter_upwards [hopen.mem_nhds (show 2 * r / 3 < dist p.1 z₀ by linarith [not_lt.1 hp])]
        with q hq
      rw [χ.zero_of_le_dist (le_of_lt hq), zero_smul]
  set B : (E × ℝ) × ℝ → 𝔸 := fun q => q.1.2 • (χ q.1.1 • g (q.1.1, -(q.1.2 * q.2))) with hB
  have hBs : ContDiff ℝ ∞ B :=
    (contDiff_snd.comp contDiff_fst).smul (hG.comp
      ((contDiff_fst.comp contDiff_fst).prodMk
        (((contDiff_snd.comp contDiff_fst).mul contDiff_snd).neg)))
  have hkey : EqOn u (fun p : ℝ × E => LinearTransport.solution B ((p.2, p.1), 1))
      (Ici 0 ×ˢ ball z₀ (r / 3)) := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    have hzr : z ∈ closedBall z₀ r := closedBall_subset_closedBall (by linarith)
      (ball_subset_closedBall hz)
    have ht' : 0 ≤ t := ht
    have := LinearTransport.eq_solution hBs (z, t) (u := fun σ => u (t * σ, z))
      (by simpa using h0 z (hrU hzr)) (fun σ hσ => ?_) 1 (right_mem_Icc.2 zero_le_one)
    · simpa using this
    · have hχ : χ z = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hz)
      have hval : B ((z, t), σ) = t • β (t * σ, z) := by
        simp only [hB, hχ, one_smul]
        rw [hgβ z hzr _ (neg_nonpos.2 (mul_nonneg ht' hσ.1)), neg_neg]
      rw [hval]
      exact hasDerivWithinAt_comp_mul (γ := fun s => β (s, z)) (u := fun s => u (s, z))
        (fun s hs => hu s hs z (hrU hzr)) ht' hσ
  have hsol : ContDiff ℝ ∞ fun p : ℝ × E => LinearTransport.solution B ((p.2, p.1), 1) :=
    (LinearTransport.contDiff_solution hBs (right_mem_Icc.2 zero_le_one)).comp
      (contDiff_snd.prodMk contDiff_fst)
  refine (hsol.contDiffWithinAt.congr_of_eventuallyEq ?_ (hkey ?_))
  · refine eventually_of_mem ?_ hkey
    refine mem_nhdsWithin.2 ⟨univ ×ˢ ball z₀ (r / 3), isOpen_univ.prod isOpen_ball,
      ⟨trivial, mem_ball_self (by positivity)⟩, ?_⟩
    rintro p ⟨⟨-, hp⟩, hp', -⟩
    exact ⟨hp', hp⟩
  · exact ⟨ht₀, mem_ball_self (by positivity)⟩

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Smooth dependence on parameters in an open set of a manifold without boundary. -/
theorem contMDiffOn_solution {U : Set M} (hU : IsOpen U) {β u : ℝ → M → 𝔸}
    (hβ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, 𝔸) ∞ (fun p : ℝ × M => β p.1 p.2) (Ici 0 ×ˢ U))
    (h0 : ∀ x ∈ U, u 0 x = 1)
    (hu : ∀ t, 0 ≤ t → ∀ x ∈ U,
      HasDerivWithinAt (fun s => u s x) (β t x * u t x) (Ici 0) t) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, 𝔸) ∞ (fun p : ℝ × M => u p.1 p.2) (Ici 0 ×ˢ U) := by
  rintro ⟨t₀, x₀⟩ ⟨ht₀, hx₀⟩
  set φ := extChartAt I x₀
  set D : Set E := φ.target ∩ φ.symm ⁻¹' U
  have hD : IsOpen D := (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage
    (isOpen_extChartAt_target x₀) hU
  have hmap : ContMDiffOn 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × E => (p.1, φ.symm p.2)) (Ici 0 ×ˢ D) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk ((contMDiffOn_extChartAt_symm x₀).comp
      contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2.1)
  have hB : ContDiffOn ℝ ∞ (fun p : ℝ × E => β p.1 (φ.symm p.2)) (Ici 0 ×ˢ D) :=
    contMDiffOn_iff_contDiffOn.1 (hβ.comp hmap fun p hp => ⟨hp.1, hp.2.2⟩)
  have hu' := contDiffOn_solution (u := fun p : ℝ × E => u p.1 (φ.symm p.2)) hD hB
    (fun z hz => h0 _ hz.2) fun t ht z hz => hu t ht _ hz.2
  set W : Set M := (chartAt H x₀).source ∩ U
  have hW : IsOpen W := (chartAt H x₀).open_source.inter hU
  have hchart : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞
      (fun p : ℝ × M => (p.1, φ p.2)) (Ici 0 ×ˢ W) :=
    contMDiff_fst.contMDiffOn.prodMk_space ((contMDiffOn_extChartAt (x := x₀)).comp
      contMDiff_snd.contMDiffOn fun p hp => hp.2.1)
  have hsrc : ∀ x ∈ W, x ∈ φ.source := fun x hx => by
    rw [extChartAt_source]; exact hx.1
  have hcomp := hu'.contMDiffOn.comp hchart fun p hp =>
    ⟨hp.1, φ.map_source (hsrc _ hp.2), by
      show φ.symm (φ p.2) ∈ U
      rw [φ.left_inv (hsrc _ hp.2)]; exact hp.2.2⟩
  have hcongr : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, 𝔸) ∞ (fun p : ℝ × M => u p.1 p.2)
      (Ici 0 ×ˢ W) :=
    hcomp.congr fun p hp => by simp only [Function.comp_apply, φ.left_inv (hsrc _ hp.2)]
  refine (hcongr _ ⟨ht₀, mem_chart_source H x₀, hx₀⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.2 ⟨univ ×ˢ W, isOpen_univ.prod hW, ⟨trivial, mem_chart_source H x₀, hx₀⟩,
      fun p hp => ⟨hp.2.1, hp.1.2⟩⟩)

end HalfLineEquation
