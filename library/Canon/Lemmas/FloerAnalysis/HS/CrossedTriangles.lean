/-
The product triangle is unique also when other strands of the curves cross the regions.
-/
import Canon.Lemmas.FloerAnalysis.HS.TriangleProduct

/-!
# Triangles crossed by strands

A long thin triangular region along a band is crossed by other strands of the curves of its short
side.  The points of a triangle confined to the regions that lie on these curves stay on the short
sides, as they start there and the short sides are separated from the other strands.

## Main results

* `FloerAnalysis.eq_productTriangle_of_crossed`: the product triangle is still the only one.
-/

open Set Metric Complex HeegaardFloer SymmetricProductSpace
open scoped Manifold ContDiff Topology

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {K : Fin d → Set S} {A E B : Set S} {Φ : Fin d → S → ℂ} {Ψ : Fin d → ℂ → S}

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- Along a connected set a continuous family of tuples keeps its points in one of two disjoint
closed sets that hold all of them. -/
theorem forall_points_mem_of_isPreconnected {Z : Set ℂ} (hZ : IsPreconnected Z)
    {u : ℂ → SymmetricProductSpace S d} (hu : ContinuousOn u Z) {E F : Set S} (hE : IsClosed E)
    (hF : IsClosed F) (hEF : Disjoint E F) (hall : ∀ z ∈ Z, ∀ p ∈ points (u z), p ∈ E ∪ F)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Z) (h₀ : ∀ p ∈ points (u z₀), p ∈ E) :
    ∀ z ∈ Z, ∀ p ∈ points (u z), p ∈ E := by
  have hclosed : ∀ {C : Set S}, IsClosed C →
      IsClosed {s : SymmetricProductSpace S d | ∀ x ∈ points s, x ∈ C} := fun {C} hC => by
    rw [← isQuotientMap_mk.isClosed_preimage, preimage_mk_setOf_forall_mem, Set.ofPred_forall]
    exact isClosed_iInter fun k => hC.preimage (continuous_apply k)
  have hsome : IsClosed {s : SymmetricProductSpace S d | ∃ x ∈ points s, x ∈ F} := by
    rw [← isQuotientMap_mk.isClosed_preimage]
    have : (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) ⁻¹'
        {s : SymmetricProductSpace S d | ∃ x ∈ points s, x ∈ F} =
        ⋃ k, {q : Fin d → S | q k ∈ F} := by
      ext q
      simp only [mem_preimage, mem_ofPred_eq, mem_iUnion, mem_points_mk]
      exact ⟨fun ⟨x, ⟨k, hk⟩, hx⟩ => ⟨k, hk ▸ hx⟩, fun ⟨k, hk⟩ => ⟨_, ⟨k, rfl⟩, hk⟩⟩
    rw [this]
    exact isClosed_iUnion_of_finite fun k => hF.preimage (continuous_apply k)
  intro z hz p hp
  by_contra hne
  obtain ⟨c₁, hc₁, e₁⟩ := continuousOn_iff_isClosed.1 hu _ (hclosed hE)
  obtain ⟨c₂, hc₂, e₂⟩ := continuousOn_iff_isClosed.1 hu _ hsome
  have mem₁ : ∀ w ∈ Z, w ∈ c₁ ↔ ∀ x ∈ points (u w), x ∈ E := fun w hw =>
    ⟨fun h => ((Set.ext_iff.1 e₁ w).2 ⟨h, hw⟩).1, fun h => ((Set.ext_iff.1 e₁ w).1 ⟨h, hw⟩).1⟩
  have mem₂ : ∀ w ∈ Z, w ∈ c₂ ↔ ∃ x ∈ points (u w), x ∈ F := fun w hw =>
    ⟨fun h => ((Set.ext_iff.1 e₂ w).2 ⟨h, hw⟩).1, fun h => ((Set.ext_iff.1 e₂ w).1 ⟨h, hw⟩).1⟩
  obtain ⟨w, hw, h₁, h₂⟩ := isPreconnected_closed_iff.1 hZ c₁ c₂ hc₁ hc₂ (fun w hw => by
      by_cases h : ∀ x ∈ points (u w), x ∈ E
      · exact Or.inl ((mem₁ w hw).2 h)
      · push Not at h
        obtain ⟨x, hx, hxE⟩ := h
        exact Or.inr ((mem₂ w hw).2 ⟨x, hx, (hall w hw x hx).resolve_left hxE⟩))
    ⟨z₀, hz₀, (mem₁ z₀ hz₀).2 h₀⟩
    ⟨z, hz, (mem₂ z hz).2 ⟨p, hp, (hall z hz p hp).resolve_left hne⟩⟩
  obtain ⟨x, hx, hxF⟩ := (mem₂ w hw).1 h₂
  exact disjoint_left.1 hEF ((mem₁ w hw).1 h₁ x hx) hxF

/-- **Uniqueness with crossed regions.**  The short sides of the regions are the closed set `E`;
the other strands of `A` in the regions form a closed set too.  A holomorphic triangle with the
vertices of the regions, whose sides lie on `A` and `B`, that avoids inside a dense set of the
points outside the regions is the product triangle. -/
theorem eq_productTriangle_of_crossed (hR : ∀ k, IsTriangleRegion (K k) E B (Φ k) (Ψ k))
    (hdisj : Pairwise (Function.onFun Disjoint K)) (hE : IsClosed E)
    (hrest : IsClosed ((A ∩ ⋃ k, K k) \ E)) (hvE : ∀ k, Ψ k (-I) ∈ E)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI u)
    (hA : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (z : ℂ).re →
      ∀ p ∈ points (u z), p ∈ A)
    (hB : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 →
      ∀ p ∈ points (u z), p ∈ B)
    (hvert : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = -I ∨ (z : ℂ) = -1 ∨ (z : ℂ) = I →
      u z = mk fun k => Ψ k z)
    {D : Set S} (hD : (⋃ k, K k)ᶜ ⊆ closure D)
    (havoid : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → ∀ p ∈ D, p ∉ points (u z)) :
    ∀ z, u z = mk fun k => Ψ k z := by
  have hKc : ∀ k, IsCompact (K k) := fun k =>
    (hR k).image_eq ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (hR k).inv_continuousOn
  have hcm : (-I : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by simp)
  have huc : ContinuousOn (diskExtension u) (closedBall 0 1) :=
    MultiplicityUnique.continuousOn_diskExtension u
  have hext : ∀ z : closedBall (0 : ℂ) 1, diskExtension u z = u z := fun z => by
    simp [diskExtension, z.2]
  have hmd : ∀ z ∈ ball (0 : ℂ) 1,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) (diskExtension u) z := fun z hz => by
    refine mdifferentiableAt_iff_target.2
      ⟨huc.continuousAt (Filter.mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall),
        mdifferentiableAt_iff_differentiableAt.2 ?_⟩
    exact StandardDisk.differentiableAt_chartAt_comp hu hz (mem_chart_source _ _)
  have hstart : ∀ q ∈ points (diskExtension u (-I)), ∃ k, Ψ k (-I) = q := fun q hq => by
    rw [hext ⟨_, hcm⟩, hvert _ (Or.inl rfl)] at hq
    exact mem_points_mk.1 hq
  have hin : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ p ∈ points (diskExtension u z), p ∈ ⋃ k, K k := by
    intro z hz p hp
    by_contra hne
    refine forall_mem_of_avoids_dense huc hmd
      (isClosed_iUnion_of_finite fun k => (hKc k).isClosed).isOpen_compl hD
      (fun w hw q hq => hext ⟨w, ball_subset_closedBall hw⟩ ▸
        havoid ⟨w, ball_subset_closedBall hw⟩ (mem_ball_zero_iff.1 hw) q hq) hcm ?_ z hz p hne hp
    intro q hq hqu
    obtain ⟨k, rfl⟩ := hstart q hqu
    exact hq (mem_iUnion.2 ⟨k, (hR k).inv_mapsTo hcm⟩)
  set R : Set ℂ := (fun t : ℝ => exp (t * I)) '' Icc (-(Real.pi / 2)) (Real.pi / 2) with hRdef
  have hnorm : ∀ w ∈ R, ‖w‖ = 1 ∧ 0 ≤ w.re := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨norm_exp_ofReal_mul_I t, by
      rw [exp_ofReal_mul_I_re]; exact Real.cos_nonneg_of_mem_Icc ht⟩
  have hRball : R ⊆ closedBall 0 1 := fun w hw => mem_closedBall_zero_iff.2 (hnorm w hw).1.le
  have hkey : ∀ w ∈ R, ∀ p ∈ points (diskExtension u w), p ∈ E := by
    refine forall_points_mem_of_isPreconnected
      (isPreconnected_Icc.image _ (by fun_prop)) (huc.mono hRball) hE hrest
      disjoint_sdiff_right (fun w hw p hp => ?_) (z₀ := -I)
      ⟨-(Real.pi / 2), left_mem_Icc.2 (by linarith [Real.pi_pos]), ?_⟩ fun p hp => ?_
    · by_cases h : p ∈ E
      · exact Or.inl h
      · refine Or.inr ⟨⟨?_, hin w (hRball hw) p hp⟩, h⟩
        exact hA ⟨w, hRball hw⟩ (hnorm w hw).1 (hnorm w hw).2 p (hext ⟨w, hRball hw⟩ ▸ hp)
    · exact ModelDisk.exp_neg_pi_div_two_mul_I
    · obtain ⟨k, rfl⟩ := hstart p hp
      exact hvE k
  refine eq_productTriangle hR hdisj hu (fun z hz hre p hp => ?_) hB hvert hD havoid
  refine hkey z ⟨arg (z : ℂ), ?_, ?_⟩ p (by rwa [hext])
  · exact abs_le.1 (abs_arg_le_pi_div_two_iff.2 hre)
  · have h := norm_mul_exp_arg_mul_I (z : ℂ)
    rwa [hz, ofReal_one, one_mul] at h

end FloerAnalysis
