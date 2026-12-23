/-
Stabilisations in outer regions, and split stabilisations.
-/
import Canon.Lemmas.FloerAnalysis.Stab.GlueRegularChart
import Canon.Lemmas.Sutured.CappedDiagram.Counts
import Canon.Lemmas.Sutured.Moves.StabilisationAdmissible

/-!
# Stabilisations next to the boundary

A stabilisation is outer when a point of the replaced disc lies in a region that reaches the
boundary of the surface.  It is split when, moreover, the two surfaces are biholomorphic off
neighbourhoods of the replaced pieces that lie in such regions and the two new circles are axes of
a holomorphic coordinate at their crossing.  Then no neck is needed to compare the two complexes:
the counted discs of one diagram are those of the other with the crossing added.

## Main definitions

* `FarFloer.Sutured.IsOuterStabilisation`: the disc lies in an outer region.
* `FarFloer.Sutured.IsSplitStabilisation`: split stabilisations.

## Main results

* `FarFloer.Sutured.IsOuterStabilisation.exists_ball`: the whole disc is then outer.
-/

open scoped Manifold ContDiff
open Set Sutured Manifold3

noncomputable section

namespace FarFloer.Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- The diagram `D'` is a stabilisation of `D` and some point of the surface of `D` in an outer
region does not lie on that of `D'`. -/
structure IsOuterStabilisation (D D' : BalancedDiagram γ) : Prop where
  /-- It is a stabilisation. -/
  isStabilisation : D.IsStabilisation D'
  /-- A point of the replaced disc is outer. -/
  exists_outer : ∃ x ∈ D.outerRegions, D.inclusion x ∉ range D'.inclusion

/-- The ball of an outer stabilisation can be chosen so that all its points of the surface are
outer. -/
theorem IsOuterStabilisation.exists_ball {D D' : BalancedDiagram γ}
    (h : IsOuterStabilisation D D') :
    ∃ (h' : D'.size = D.size + 1) (B : Set M), BalancedDiagram.IsInteriorBall B ∧
      BalancedDiagram.IsDiscReplacement (range D.inclusion) (range D'.inclusion) B ∧
      D.inclusion ⁻¹' B ⊆ D.outerRegions ∧
      ∃ a e : Fin (D.size + 1) ≃ Fin (D.size + 1),
        (∀ i : Fin D.size, Disjoint (range (D.lowerInM i)) B ∧
          Disjoint (range (D.upperInM i)) B ∧
          range (D'.lowerInM (Fin.cast h'.symm (a i.castSucc))) = range (D.lowerInM i) ∧
          range (D'.upperInM (Fin.cast h'.symm (e i.castSucc))) = range (D.upperInM i)) ∧
        BalancedDiagram.MeetOnceInside B
          (range (D'.lowerInM (Fin.cast h'.symm (a (Fin.last _)))))
          (range (D'.upperInM (Fin.cast h'.symm (e (Fin.last _))))) := by
  obtain ⟨⟨h', B, hB, hd, a, e, hold, hnew⟩, x, hx, hxD'⟩ := h
  refine ⟨h', B, hB, hd, fun y hy => ?_, a, e, hold, hnew⟩
  obtain ⟨-, -, hPp, -⟩ := D.exists_disc_of_replacement hd.1
  set Ω := circleSet D.lower ∪ circleSet D.upper
  have hxB : D.inclusion x ∈ B := by_contra fun hxB =>
    hxD' (hd.2.symm.subset ⟨mem_range_self x, fun hi => hxB (interior_subset hi)⟩).1
  have hoff : D.inclusion ⁻¹' B ⊆ Ωᶜ := by
    rintro z hz (hl | hu)
    · obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hl
      exact disjoint_left.1 (hold i).1 ⟨u, rfl⟩ hz
    · obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hu
      exact disjoint_left.1 (hold i).2.1 ⟨u, rfl⟩ hz
  refine ⟨hoff hy, ?_⟩
  rw [← connectedComponentIn_eq (hPp.subset_connectedComponentIn hxB hoff hy)]
  exact hx.2

/-- The diagram `D'` is a *split stabilisation* of `D` along the partial biholomorphism `e` of
their surfaces and the open set `W`, with the circles numbered by `σ` and `τ`, those of `none`
being new and meeting at `c`. -/
structure IsSplitStabilisation (D D' : BalancedDiagram γ)
    (e : OpenPartialHomeomorph D.Surface D'.Surface) (W : Set D'.Surface)
    (σ τ : Option (Fin D.size) ≃ Fin D'.size) (c : D'.Surface) : Prop where
  /-- `e` is holomorphic. -/
  contMDiffOn : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source
  /-- Its inverse is holomorphic. -/
  contMDiffOn_symm : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target
  /-- The two pieces are disjoint. -/
  disjoint : Disjoint e.target W
  /-- The new piece is open. -/
  isOpen : IsOpen W
  /-- The old circles lie in the domain and go onto circles. -/
  lower_old : ∀ k, range (D.lower k) ⊆ e.source ∧
    e '' range (D.lower k) = range (D'.lower (σ (some k)))
  /-- Likewise for the upper circles. -/
  upper_old : ∀ k, range (D.upper k) ⊆ e.source ∧
    e '' range (D.upper k) = range (D'.upper (τ (some k)))
  /-- The new lower circle lies in the piece. -/
  lower_new : range (D'.lower (σ none)) ⊆ W
  /-- The new upper circle lies in the piece. -/
  upper_new : range (D'.upper (τ none)) ⊆ W
  /-- They meet at `c` alone. -/
  inter_eq : range (D'.lower (σ none)) ∩ range (D'.upper (τ none)) = {c}
  /-- They are thin. -/
  interior_eq : interior (range (D'.lower (σ none)) ∪ range (D'.upper (τ none))) = ∅
  /-- The piece without them is connected. -/
  isPreconnected : IsPreconnected (W \ (range (D'.lower (σ none)) ∪ range (D'.upper (τ none))))
  /-- It escapes every compact subset of the piece. -/
  not_subset_compact : ∀ C ⊆ W, IsCompact C →
    ¬ W \ (range (D'.lower (σ none)) ∪ range (D'.upper (τ none))) ⊆ C
  /-- A holomorphic coordinate has them as its axes. -/
  exists_crossingCoord : ∃ φ, FloerAnalysis.Stab.IsCrossingCoord φ W
    (range (D'.lower (σ none))) (range (D'.upper (τ none))) c
  /-- A compact core has the circles in its interior and all points outside it are outer; every
  outer region has a point of the domain outside it. -/
  exists_core : ∃ K : Set D.Surface, IsCompact K ∧ K ⊆ e.source ∧
    circleSet D.lower ∪ circleSet D.upper ⊆ interior K ∧ Kᶜ ⊆ D.outerRegions ∧
      ∀ p ∈ D.outerRegions,
        (connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ p ∩
          (e.source \ K)).Nonempty
  /-- The points off the two pieces are outer. -/
  outer_of_notMem : ∀ q ∉ e.target ∪ W, q ∈ D'.outerRegions
  /-- Outer points correspond. -/
  mem_outer_iff : ∀ p ∈ e.source, e p ∈ D'.outerRegions ↔ p ∈ D.outerRegions
  /-- Every outer region of the stabilised diagram meets the old part. -/
  exists_mem_target : ∀ q ∈ D'.outerRegions,
    (connectedComponentIn (circleSet D'.lower ∪ circleSet D'.upper)ᶜ q ∩ e.target).Nonempty

end FarFloer.Sutured

end
