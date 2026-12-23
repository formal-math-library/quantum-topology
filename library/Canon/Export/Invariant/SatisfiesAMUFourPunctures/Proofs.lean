import Canon.Export.Invariant.SatisfiesAMUFourPunctures.Statements
import Canon.Bridge.Proofs.Export.Invariant.SphereFour.ColourChoice
import Canon.Bridge.Proofs.Export.Invariant.SphereFour.PseudoAnosov

/-!
# The AMU property on the sphere with four marked points: proof
-/

noncomputable section

open scoped Manifold ContDiff

namespace Export

/-- A pseudo-Anosov class of the sphere with four marked points has the AMU property.

Route: no book is at hand; the classical argument. A pseudo-Anosov class is neither periodic nor
reducible (`Export.SphereFour.isPeriodic_of_other_isOfFinOrder`,
`Export.SphereFour.isReducible_of_image_circle`), so a power reads in a plane chart as a product of
the two twists that is not parabolic (`Export.SphereFour.exists_word_or_keeps`), and the twist
functional sends such a power to a matrix of infinite order at large levels
(`Canon.FourPuncturedSphere.exists_forall_hasInfiniteOrderColouring_of_word`, carried over by
`Export.SphereFour.exists_forall_not_isOfFinOrder_rep`). Departure: the twist functional is
constructed (`Canon.FourPuncturedSphere.exists_isTwistFunctional`), not supposed; colour one serves
SU(2) and colour `r - 3` serves SO(3) (`Export.SphereFour.infiniteOrder_su_so_of_forall_colour`). -/
theorem satisfiesAMU_four_punctures_proved {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    (o : Manifold.Orientation (𝓡 2) M) (hM : Surface.IsOfType M 0 0 0) (P : Finset M)
    (hP : P.card = 4) (φ : Surface.Mod o (P : Set M)) (hφ : Surface.Mod.IsPseudoAnosov φ) :
    SatisfiesAMU o (P : Set M) φ := by
  obtain ⟨⟨r₁, h₁⟩, r₂, h₂⟩ := SphereFour.infiniteOrder_su_so_of_forall_colour
    (SphereFour.exists_forall_not_isOfFinOrder_rep_of_isPseudoAnosov o hM hP hφ)
  refine ⟨⟨max r₁ 2, fun r hr A hA => ?_⟩, max r₂ 2, fun r hr hodd A hA => ?_⟩
  · obtain ⟨d, h, hd, hi⟩ := h₁ r (le_of_max_le_left hr) A hA
    exact ⟨0, d, h, fun _ => Finset.mem_range.2 (by have := le_of_max_le_right hr; simp; omega),
      hd, hi⟩
  · obtain ⟨d, h, hd, hi⟩ := h₂ r (le_of_max_le_left hr) hodd A hA
    exact ⟨0, d, h, fun _ => Finset.mem_filter.2
      ⟨Finset.mem_range.2 (by have := le_of_max_le_right hr; simp; omega), by simp⟩, hd, hi⟩

end Export

end
