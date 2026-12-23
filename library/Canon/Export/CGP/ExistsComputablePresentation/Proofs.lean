import Canon.Bridge.Proofs.Export.CGP.ComputablePresentation
import Canon.Bridge.Proofs.CGP.State.Value.ExistsPart
import Canon.Export.CGP.ExistsComputablePresentation.Statements

/-!
# Computable surgery presentations
-/

universe u

open scoped Manifold ContDiff
open AlgebraicTopology QuantumGroup UnrolledSl2 CategoryTheory Function Set

noncomputable section

namespace Export

open CGP

/-- A presentation along an empty link gives a diffeomorphism of the 3-sphere with the manifold
that preserves orientation. -/
private theorem exists_sphere_diffeomorph {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0}
    {Tb : Knot.Tube L} {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty}
    {κ : Fin 0 → Fin Λ.graph.ribbons} {T : RibbonGraphB.InManifold C o}
    (h : IsSurgeryPresentation Tb φ Λ κ T) :
    ∃ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M,
      (Manifold.sphereOrientation 3).Preserves o f := by
  obtain ⟨τ, σ, -, hg⟩ := h.exists_gluing
  have hmem : ∀ q, q ∉ (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1).toLink.sphereImage := by
    rintro q ⟨x, hx, -⟩
    obtain ⟨i, -⟩ := mem_iUnion.1 hx
    exact i.elim0
  have hcompl : ∀ q, q ∈ L.complement := fun q hq => hmem q (h.sphereImage_eq ▸ hq)
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ := fun q =>
    hg.exterior_localDiffeomorph q (hmem q)
  have hbij : Bijective φ := by
    refine ⟨fun a b hab => hg.exterior_injective (hmem a) (hmem b) hab, fun x => ?_⟩
    rcases hg.cover x with ⟨q, -, hq⟩ | ⟨i, -⟩
    · exact ⟨q, hq⟩
    · exact i.elim0
  refine ⟨hloc.diffeomorphOfBijective hbij, fun q => ?_⟩
  obtain ⟨-, -, -, -, -, -, hsm, ⟨oU, hoU, hoU'⟩, -⟩ := h.1
  change (Manifold.sphereOrientation 3).PreservesAt o φ q
  exact Manifold.Orientation.PreservesAt.of_comp_right
    (j := (Subtype.val : L.complement → _)) (hoU ⟨q, hcompl q⟩) (hoU' ⟨q, hcompl q⟩)
    ((hloc q).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))

/-- The colour of an edge is the colour of a point of the strands. -/
private theorem exists_strand_of_isEdge {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {T : RibbonGraphB.InManifold C o} {e : Set M} {X : C}
    (h : T.IsEdge e X) : ∃ z ∈ T.strands, z.2.2.2 = X := by
  obtain ⟨P, ρ, rfl, -, rfl⟩ := h
  refine ⟨⟨P.chart (P.diagram.strand ρ 0),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) P.chart (P.diagram.strand ρ 0) (P.diagram.dirVel ρ 0),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) P.chart (P.diagram.strand ρ 0) (P.diagram.framing ρ 0),
      P.diagram.colouring.ribbon ρ⟩,
    ⟨(P.diagram.strand ρ 0, P.diagram.dirVel ρ 0, P.diagram.framing ρ 0,
      P.diagram.colouring.ribbon ρ),
      ⟨ρ, 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, ?_⟩, rfl⟩, rfl⟩
  simp [RibbonGraphB.Diagram.dirVel]

/-- A presented compatible triple with a class that is not integral has an empty link and a
projective colour, or a computable presentation along a non-empty link.

Route: the presentation is read in the other part of the library (`CGP.IsReadingGraph.isReadBy`) and moved by
`Canon.ColouredTriple.IsReadBy.exists_isReadBy_computable`, whose result is drawn again
(`CGP.exists_presentation_of_isReadBy`); for the empty link the surgery map is the diffeomorphism
with the 3-sphere (`CGP.IsSurgeryPresentation.exists_gluing`). -/
theorem exists_isComputablePresentation_of_notIntegral_proved (r : ℕ) [NeZero r] (hr : 2 ≤ r)
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
    (T : RibbonGraphB.InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (hc : CGP.IsCompatible r T w) {n : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (Tb : Knot.Tube L) (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
    (Λ : RibbonGraphB.Diagram (∅ : RibbonGraphB.Boundary (WeightModuleB r)) ∅)
    (κ : Fin n → Fin Λ.graph.ribbons)
    (g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hp : CGP.IsPresentationColouring Tb φ Λ κ T w g)
    (hw : IsNotIntegral w) :
    (n = 0 ∧
      (∃ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M,
        (Manifold.sphereOrientation 3).Preserves o f) ∧
      ∃ z ∈ T.strands, Projective z.2.2.2) ∨
    ∃ (n' : ℕ) (L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n')
      (Tb' : Knot.Tube L') (φ' : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
      (Λ' : RibbonGraphB.Diagram (∅ : RibbonGraphB.Boundary (WeightModuleB r)) ∅)
      (κ' : Fin n' → Fin Λ'.graph.ribbons)
      (g' : Fin Λ'.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      n' ≠ 0 ∧ CGP.IsComputablePresentation T w Tb' φ' Λ' κ' g' := by
  have : r.AtLeastTwo := ⟨hr⟩
  have hw' : ∃ γ : C(Circle, ↥(T.support)ᶜ), ∀ k : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop γ) w ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
    by_contra hne
    push Not at hne
    obtain ⟨y, γ, hγ⟩ := hw
    obtain ⟨k, hk⟩ := singularCohomologyB.exists_int_eq_evalLoop_of_circle hne y γ
    exact hγ k hk
  rcases exists_computable_presentation hp hc hw' with ⟨rfl, e, X, he, hX⟩ |
    ⟨n', L', Tb', φ', Λ', κ', g', hp', hn', hg'⟩
  · obtain ⟨z, hz, rfl⟩ := exists_strand_of_isEdge he
    exact Or.inl ⟨rfl, exists_sphere_diffeomorph hp.1, z, hz, hX⟩
  · exact Or.inr ⟨n', L', Tb', φ', Λ', κ', g', hn', hp', Or.inl ⟨hn', hg'⟩⟩

end Export
