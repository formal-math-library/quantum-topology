/-
Null caps over a smaller base.
-/
import Canon.Lemmas.DiscEmbedding.Grope.StoreyBase
import Canon.Lemmas.DiscEmbedding.Tower.NullCaps
import Canon.Lemmas.FundamentalGroup.FreeLoopBased

/-!
# Null caps from a negligible body

A storey over `X'` whose body is negligible there has null caps over a smaller base `X` holding
its rims, once every loop off `X'` dies off `X`: the double point loops of the caps miss `X'` and
the body, so they die off `X`, and then off the body.

## Main results

* `DiscEmbedding.IsStorey.hasNullDoubleLoops_of_base`
-/

open Set Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace DiscEmbedding

universe u

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] [LocallyPathConnectedSpace M]

/-- **Null caps over a smaller base.** The storey itself has them. -/
theorem IsStorey.hasNullDoubleLoops_of_base {X' X : Set M} {κ : Type u} {C : κ → ℂ × ℂ → M}
    {n : ℕ} {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {S : Set M} (h : IsStorey J X' C n P S)
    (hC : ∀ k, IsTube J circlePeriods (C k)) (hX' : IsClosed X') (hX : IsClosed X)
    (hsub : X ⊆ X') (hrim : ∀ k (s : ℝ), C k ((s : ℂ), 0) ∈ X)
    (hloop : ∀ γ : C(Circle, ↥(J.interior M \ X')),
      ((ContinuousMap.inclusion (sdiff_subset_sdiff_right hsub :
        J.interior M \ X' ⊆ J.interior M \ X)).comp γ).Nullhomotopic)
    (hneg : IsNegligible (J.interior M \ X') (storeyBody P S)) :
    ∀ d ∈ P, d.2.HasNullDoubleLoops ((J.interior M \ X) \ storeyBody P S) := by
  have hneg' := h.isNegligible_storeyBody_of_base hC hX' hX hsub hrim hneg
  intro d hd pq hpq hii x γ hγ
  obtain ⟨-, -, hcaps, -⟩ := h.storeyBody_spec hC
  obtain ⟨-, hatt, -⟩ := hcaps d hd
  have hout : ∀ t : I, (γ t : M) ∉ X' := fun t hm => by
    have hb : (1 - (t : ℝ)) • pq.1.2 + (t : ℝ) • pq.2.2 ∈ ball (0 : ℂ) 1 := by
      have hr := d.2.radius_pos
      obtain ⟨h1, h2⟩ := d.2.norm_pairs pq hpq
      exact convex_ball (0 : ℂ) 1 (mem_ball_zero_iff.2 (by linarith))
        (mem_ball_zero_iff.2 (by linarith)) (sub_nonneg.2 t.2.2) t.2.1 (by ring)
    rw [hγ] at hm
    exact (mem_ball_zero_iff.1 hb).ne ((hatt _ _ (ball_subset_closedBall hb)).1 (Or.inl hm))
  obtain ⟨ℓ, hℓ⟩ := FundamentalGroup.exists_circleMap γ
  have hmem : ∀ z, (ℓ z : M) ∈ J.interior M \ X' := fun z => by
    obtain ⟨t, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq z
    rw [hℓ]
    exact ⟨(γ t).2.1.1, hout t⟩
  have hℓnull : ℓ.Nullhomotopic := hneg' ℓ (by
    exact hloop ⟨fun z => ⟨ℓ z, hmem z⟩, by fun_prop⟩)
  exact Path.Homotopic.Quotient.eq.1
    ((FundamentalGroup.representsLoop_fromPath γ ℓ hℓ).eq_one_iff_nullhomotopic.2 hℓnull)

end DiscEmbedding
