/-
The filled corners as surfaces.
-/
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.Fins
import Canon.Lemmas.DiscEmbedding.Good.SurfaceCovered

/-!
# Filled corners as surfaces

A filled corner is a connected image of a square inside the boxes of the corners, so finitely many
of them are covered by surfaces.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.isPreconnected_fin`: a filled corner is connected.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.isSurfaceCovered_fins`: they are covered by surfaces.
-/

open Set Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding.PlumbedDiscs.CornerPlan

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {C : PlumbedDiscs J M ι}

/-- A filled corner is covered by surfaces. -/
theorem isSurfaceCovered_fin (P : C.CornerPlan) {pq : (ι × ℂ) × (ι × ℂ)} (hpq : pq ∈ C.pairs) :
    IsSurfaceCovered J (P.fin pq) := by
  set g : ℂ → ℂ × ℂ := fun x => (pq.1.2, 0) + x.re • P.cornerPlace x.im
  have hg : ContDiff ℝ ∞ g := by
    have := contDiff_cornerFoot
    have hof : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
    have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
    have him : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
    simp only [g, cornerPlace]
    fun_prop
  set O := g ⁻¹' (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) C.radius)
  refine ⟨{(fun x => C.toFun pq.1.1 (g x), O)}, countable_singleton _, ?_, ?_⟩
  · rintro _ rfl
    exact ⟨(isOpen_ball.prod isOpen_ball).preimage hg.continuous,
      (C.contMDiffOn pq.1.1).comp hg.contMDiff.contMDiffOn fun x hx => hx⟩
  · rintro _ ⟨u, hu, rfl⟩
    refine mem_iUnion₂.2 ⟨_, rfl, (⟨u.1, u.2⟩ : ℂ), ?_, rfl⟩
    exact P.box_subset_domain hpq ((P.smul_cornerPlace_bounds hu.1 hu.2).1.trans_lt
      (by linarith [P.scale_pos.1]))

variable (P : C.CornerPlan)

/-- The filled corners are covered by surfaces. -/
theorem isSurfaceCovered_fins : IsSurfaceCovered J P.fins :=
  (IsSurfaceCovered.iUnion fun z : C.pairs => P.isSurfaceCovered_fin z.2).mono
    (iUnion₂_subset fun pq h => subset_iUnion_of_subset ⟨pq, h⟩ subset_rfl)

/-- The centre of a filled corner is the double point, on its open disc. -/
theorem centre_mem_fin (pq : (ι × ℂ) × (ι × ℂ)) : C.toFun pq.1.1 (pq.1.2, 0) ∈ P.fin pq :=
  ⟨(0, 0), ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩, by simp⟩

/-- A filled corner is connected. -/
theorem isPreconnected_fin {pq : (ι × ℂ) × (ι × ℂ)} (h : pq ∈ C.pairs) :
    IsPreconnected (P.fin pq) := by
  refine (isPreconnected_Icc.prod isPreconnected_Icc).image _
    ((C.contMDiffOn pq.1.1).continuousOn.comp ?_ fun u hu => P.box_subset_domain h
      ((P.smul_cornerPlace_bounds hu.1 hu.2).1.trans_lt (by linarith [P.scale_pos.1])))
  have := contDiff_cornerFoot.continuous
  unfold cornerPlace
  fun_prop

end DiscEmbedding.PlumbedDiscs.CornerPlan

end
