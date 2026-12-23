/-
Values of triples with an integral class and a local modification.
-/
import Canon.Bridge.Proofs.CGP.State.Value.Existence
import Canon.Bridge.Proofs.CGP.State.ValueModification.ModelTransfer
import Canon.Lemmas.QuantumGroup.TypicalDegree
import Canon.Lemmas.RibbonDiagram.Colours
import Canon.Lemmas.RibbonGraph.MeridianDisc

/-!
# Existence of values with an integral class

The class of a local modification along an edge with a projective colour takes the degree of a
typical module on a meridian of the new edge, so it is not integral: the modified triple has a
value of the surgery invariant, and a triple with an integral class that has a local modification
has a value of the invariant of admissible triples.

## Main results

* `CGP.IsProjectiveModification.exists_circle_not_integral`
* `CGP.IsTripleDiffeomorphism.exists_isTripleValue_of_isModelModification`
-/

open CategoryTheory MonoidalCategory AlgebraicTopology QuantumGroup UnrolledSl2
open scoped Manifold ContDiff

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r] {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
  {oX : Manifold.Orientation (𝓡∂ (2 + 1)) X} {U : RibbonGraphB.InManifold (WeightModuleB r) oX}
  {u : singularCohomologyB ℤ ↥(U.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}

/-- The class of a local modification is not integral on a meridian of the new edge. -/
theorem IsProjectiveModification.exists_circle_not_integral
    {U' : RibbonGraphB.InManifold (WeightModuleB r) oX}
    {u' : singularCohomologyB ℤ ↥(U'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (h : IsProjectiveModification U u U' u') :
    ∃ μ : C(Circle, ↥(U'.support)ᶜ), ∀ n : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop μ) u' ≠ ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  obtain ⟨P, W, α, f, g, N, β, -, hα, -, -, -, -, -, -, -, h2, -, -, hc⟩ := h
  obtain ⟨z, hz, hzV⟩ : typicalModule r α ∈
      (RibbonDiagramB.comp
        (RibbonDiagramB.coupon (FreeMonoidalCategory.of (P, true))
          (FreeMonoidalCategory.of (typicalModule r α, true) ⊗
            FreeMonoidalCategory.of (W, true)) f)
        (RibbonDiagramB.coupon
          (FreeMonoidalCategory.of (typicalModule r α, true) ⊗
            FreeMonoidalCategory.of (W, true))
          (FreeMonoidalCategory.of (P, true)) g)).figure.colours :=
    RibbonDiagramB.strandColours_subset_colours_figure _
      (Or.inl (Or.inr ⟨(typicalModule r α, true), List.mem_cons_self, rfl⟩))
  have h3 : ((⟨β z.1, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) β z.1 z.2.1,
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) β z.1 z.2.2.1, z.2.2.2⟩ :
      Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r)) ∈
        {x ∈ U'.figure.1 | x.1 ∈ β '' cube} :=
    (Set.ext_iff.1 (congrArg Prod.fst h2) _).2 ⟨z, hz, rfl⟩
  obtain ⟨e, μ, -, he, hμ⟩ := U'.exists_isMeridian_of_mem_strands h3.1
  refine ⟨μ, fun n hn => ?_⟩
  have hd : WeightModuleB.hasDegree r _ (typicalModule r α) := hzV ▸ hc e _ he μ hμ
  rw [hasDegree_typicalModule_iff, hn] at hd
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_iff_sub_mem).1 hd)
  refine hα (n + 1 - r - k * 2) ?_
  simp only [zsmul_eq_mul] at hk
  push_cast
  linear_combination hk

variable [r.AtLeastTwo] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {T : RibbonGraphB.InManifold (WeightModuleB r) o}
  {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
  {f : X ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ M}

/-- A triple with an integral class, diffeomorphic to a connected closed one with a local
modification, has a value of the invariant of admissible triples. -/
theorem IsTripleDiffeomorphism.exists_isTripleValue_of_isModelModification (h4 : ¬ 4 ∣ r)
    (h : IsTripleDiffeomorphism f U u T w)
    (hu : ∀ (y : ↥(U.support)ᶜ) (γ : Path y y), ∃ n : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ u =
        ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    {T' : RibbonGraphB.InManifold (WeightModuleB r) o}
    {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (hmod : IsModelModification T w T' w') : ∃ x, IsTripleValue U u x := by
  obtain ⟨U', u', hmod', h'⟩ := h.exists_isProjectiveModification_of_isModelModification hmod
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hc⟩ := id hmod'
  obtain ⟨x, hx⟩ :=
    h'.exists_isSurgeryValue_of_notIntegral h4 hc hmod'.exists_circle_not_integral
  exact ⟨x, Or.inr ⟨hu, U', u', hmod', hx⟩⟩

end CGP

end
