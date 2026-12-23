/-
Storeys are covered by surfaces.
-/
import Canon.Lemmas.DiscEmbedding.Good.SurfaceCovered
import Canon.Lemmas.DiscEmbedding.Grope.StageSet
import Canon.Lemmas.DiscEmbedding.Grope.Storey

/-!
# Storeys are covered by surfaces

A storey is built from discs, tubes and punctured tori, each the image of a smooth map of an open
set of the plane; there are finitely many of them, so a storey lies in countably many surfaces.
In a four-manifold it is therefore thin for curves in general position.

## Main results

* `DiscEmbedding.TubedDiscs.isSurfaceCovered_stage`: a stage is covered by surfaces.
* `DiscEmbedding.IsStorey.isSurfaceCovered`: a storey is covered by surfaces.
-/

open Set Complex Metric
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

universe u

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}

/-- A disc of a family is covered by surfaces, out to radius two. -/
theorem PlumbedDiscs.isSurfaceCovered_disc (D : PlumbedDiscs J M ι) (i : ι) :
    IsSurfaceCovered J ((fun x => D.toFun i (x, 0)) '' ball 0 2) :=
  ⟨{(fun x => D.toFun i (x, 0), ball 0 2)}, countable_singleton _, by
    rintro _ rfl
    refine ⟨isOpen_ball, (D.contMDiffOn i).comp ?_ fun x hx => ⟨hx, mem_ball_self D.radius_pos⟩⟩
    exact (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn,
    fun y hy => mem_iUnion₂.2 ⟨_, rfl, hy⟩⟩

/-- A tube is covered by surfaces. -/
theorem TubedDiscs.isSurfaceCovered_tube (T : TubedDiscs J M ι) {pq : (ι × ℂ) × (ι × ℂ)}
    (h : pq ∈ T.pairs) : IsSurfaceCovered J (T.tube pq) := by
  set g : ℂ → ℂ × ℂ := fun z =>
    (pq.1.2 + (T.tubeRadius : ℂ) * exp ((z.re : ℂ) * I), (z.im : ℂ))
  have hg : ContDiff ℝ ∞ g := by
    have hre : ContDiff ℝ ∞ fun z : ℂ => (z.re : ℂ) := ofRealCLM.contDiff.comp reCLM.contDiff
    exact (contDiff_const.add (contDiff_const.mul (hre.mul contDiff_const).cexp)).prodMk
      (ofRealCLM.contDiff.comp imCLM.contDiff)
  refine ⟨{(fun z => T.toFun pq.1.1 (g z), g ⁻¹' (ball 0 2 ×ˢ ball 0 T.radius))},
    countable_singleton _, ?_, ?_⟩
  · rintro _ rfl
    exact ⟨(isOpen_ball.prod isOpen_ball).preimage hg.continuous,
      (T.contMDiffOn _).comp hg.contMDiff.contMDiffOn fun z hz => hz⟩
  · rintro _ ⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩
    have ha' : ‖a‖ = T.tubeRadius := mem_sphere_zero_iff_norm.1 ha
    have hz : g ⟨a.arg, t⟩ = (pq.1.2 + a, (t : ℂ)) := by
      simp only [g, Prod.mk.injEq, add_right_inj, and_true]
      rw [← ha', norm_mul_exp_arg_mul_I]
    refine mem_iUnion₂.2 ⟨_, rfl, ⟨a.arg, t⟩, ?_, ?_⟩
    · show g ⟨a.arg, t⟩ ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) T.radius
      rw [hz]
      exact T.mk_mem_domain (PlumbedDiscs.add_mem_closedBall_fst h
        (ha'.trans_lt T.tubeRadius_lt_radius)) (T.norm_ofReal_lt_radius ht)
    · show T.toFun pq.1.1 (g ⟨a.arg, t⟩) = _
      rw [hz]

/-- A punctured torus is covered by surfaces. -/
theorem TubedDiscs.isSurfaceCovered_punctured (T : TubedDiscs J M ι) {pq : (ι × ℂ) × (ι × ℂ)}
    (h : pq ∈ T.pairs) : IsSurfaceCovered J (T.punctured pq) :=
  ⟨{(fun z => T.torus pq (z, 0), univ)}, countable_singleton _, by
    rintro _ rfl
    exact ⟨isOpen_univ, ((T.isTube_torus pq h).contMDiff.comp
      (contDiff_id.prodMk contDiff_const).contMDiff).contMDiffOn⟩,
    fun y ⟨z, _, hy⟩ => mem_iUnion₂.2 ⟨_, rfl, z, mem_univ z, hy⟩⟩

/-- **A stage is covered by surfaces.** -/
theorem TubedDiscs.isSurfaceCovered_stage (T : TubedDiscs J M ι) (i : ι) :
    IsSurfaceCovered J (T.stage i) := by
  refine ((T.toPlumbedDiscs.isSurfaceCovered_disc i).union
    (IsSurfaceCovered.iUnion fun pq : T.pairs =>
      (T.isSurfaceCovered_tube pq.2).union (T.isSurfaceCovered_punctured pq.2))).mono fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ | ⟨pq, h, -, hy⟩ := T.mem_stage_iff.1 hy
  · exact Or.inl ⟨x, closedBall_subset_ball one_lt_two (T.kept_subset_closedBall i hx), rfl⟩
  · exact Or.inr (mem_iUnion.2 ⟨⟨pq, h⟩, hy⟩)

/-- **A storey is covered by surfaces.** -/
theorem IsStorey.isSurfaceCovered {X : Set M} {κ : Type u} {C : κ → ℂ × ℂ → M} {n : ℕ}
    {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {S : Set M} (h : IsStorey J X C n P S) :
    IsSurfaceCovered J S := by
  induction h with
  | @caps X κ _ C D hX hC hD =>
    exact (IsSurfaceCovered.iUnion fun k => D.isSurfaceCovered_disc k).mono
      (iUnion_mono fun k => image_mono (closedBall_subset_ball one_lt_two))
  | @stage X κ _ C n A B PA PB T hX hC hoff hself hA hB ihA ihB =>
    exact ((IsSurfaceCovered.iUnion fun k => T.isSurfaceCovered_stage k).union ihA).union ihB

end DiscEmbedding

end
