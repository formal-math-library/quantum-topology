import Canon.DGGPR.Proofs.ClosedInvariant.TradeModel
import Canon.DGGPR.Proofs.Local.FamilyParts
import Canon.Lemmas.RibbonGraph.DrawingFigure

/-!
# Connected cube families in a closed manifold

## Main results

* `DGGPR.Spanning.IsCubeFamily.exists_familyModel`: the members of a connected cube family of closed
  cobordisms in one closed manifold over space.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe w v u

namespace DGGPR.Spanning

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {ι : Type w} [Nonempty ι] {X Y : FreeMonoidalCategory (C × Bool)}
  {E : ι → RibbonDiagramB C X Y}

/-- The parts of a closed cube family, for any empty surface. -/
theorem IsCubeFamily.exists_parts_of_eq (hS : S = DecoratedSurface.empty)
    {W : ι → DecoratedCobordism S S} (h : IsCubeFamily W E) :
    ∃ (P : ι → DecoratedCobordism S S) (Q : DecoratedCobordism S S), IsCubeFamily P E ∧
      ∀ a, ConnectedSpace (P a).toBordismB.carrier ∧ (P a).IsGluing Q (W a) := by
  subst hS
  obtain ⟨P, Q, hP, h⟩ := h.exists_parts
  exact ⟨P, Q, hP, fun a => ⟨(h a).1, (h a).2.1⟩⟩

/-- **One closed manifold for a connected family.** The members of a connected cube family of closed
cobordisms are diffeomorphic to one closed manifold over space, where their graphs are equal outside
a column and show the expressions in it. -/
theorem IsCubeFamily.exists_familyModel [IsEmpty S.surface.carrier] [IsEmpty S'.surface.carrier]
    {W : ι → DecoratedCobordism S S'} (h : IsCubeFamily W E)
    (hc : ∀ a, ConnectedSpace (W a).toBordismB.carrier)
    {T : ∀ a, InManifold C (W a).toBordismB.orientation} (hT : ∀ a, (W a).HasClosedGraph (T a)) :
    ∃ (M : ClosedOrientedManifold 3) (_ : ConnectedSpace M.carrier)
      (g : ∀ a, (W a).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ M.carrier)
      (hg : ∀ a, (W a).toBordismB.orientation.Preserves M.orientation (g a))
      (χ : ℝ × ℝ × ℝ → M.carrier) (U : Set (ℝ × ℝ × ℝ))
      (rest : Set (Σ x : M.carrier, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ×
        Set ((unitSquare → M.carrier) × Arrow C)) (n : ℤ),
      IsOpen U ∧ column ⊆ U ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ χ U ∧ InjOn χ U ∧
      (∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        M.orientation χ p) ∧
      (∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab) ∧ (∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column) ∧
      ∀ a, (W a).weight = n ∧ ((T a).mapDiffeomorph (g a) (hg a)).figure =
        rest ⊔ RibbonGraphB.Figure.image (𝓡 3) χ (columnFigure (E a)) := by
  obtain ⟨a₀⟩ := ‹Nonempty ι›
  obtain ⟨B, χ, U, rest, n, h⟩ := h
  choose ψ hψ hn hfig using h.member
  obtain ⟨M, g, hg⟩ := exists_closedModel B
  have hM : ConnectedSpace M.carrier :=
    have := hc a₀
    ((ψ a₀).trans g).surjective.connectedSpace ((ψ a₀).trans g).continuous
  refine ⟨M, hM, fun a => (ψ a).trans g, fun a => (hψ a).1.diffeomorph_trans hg, g ∘ χ, U,
    ((fun z => ⟨g z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡 3) g z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) (𝓡 3) g z.1 z.2.2.1, z.2.2.2⟩) '' rest.1,
      (fun w => (g ∘ w.1, w.2)) '' rest.2), n,
    h.isOpen, h.column_subset, fun p hp => ?_, fun p hp q hq e => h.injOn hp hq (g.injective e),
    fun p hp => ?_, ?_, ?_, fun a => ⟨hn a, ?_⟩⟩
  · exact (g.contMDiff.contMDiffAt).comp_contMDiffWithinAt p (h.contMDiffOn p hp)
  · exact (hg (χ p)).comp (h.preservesAt p hp) (g.mdifferentiable (by simp) _)
      ((h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hp)).mdifferentiableAt (by simp))
  · rintro _ ⟨z, hz, rfl⟩ ⟨p, hp, e⟩
    exact h.rest_ribbons z hz ⟨p, hp, g.injective e⟩
  · rintro _ ⟨w, hw, rfl⟩ q ⟨p, hp, e⟩
    exact h.rest_coupons w hw q ⟨p, hp, g.injective e⟩
  · have hS : ((T a).mapDiffeomorph (ψ a) (hψ a).1).figure =
        rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (columnFigure (E a)) :=
      (congrArg (BordismFigure.map (ψ a)) (hT a)).trans (hfig a)
    rw [← InManifold.mapDiffeomorph_mapDiffeomorph_of_eq (T a) (ψ a) (hψ a).1 g hg _ _
      fun _ => rfl, Figure.image_diffeomorph_comp]
    refine Prod.ext ?_ ?_
    · show _ '' ((T a).mapDiffeomorph (ψ a) (hψ a).1).figure.1 = _
      rw [hS]
      exact image_union _ _ _
    · show _ '' ((T a).mapDiffeomorph (ψ a) (hψ a).1).figure.2 = _
      rw [hS]
      exact image_union _ _ _

end DGGPR.Spanning

end
