/-
The value of the renormalised invariant on the round annulus.
-/
import Canon.Lemmas.CGP.KirbyColor
import Canon.Lemmas.CGP.RenormalizedGraph
import Canon.Lemmas.RibbonDiagram.UnknotLoop.Isotopy
import Canon.Lemmas.RibbonGraph.Deformation

/-!
# The value of `F'` on the round annulus

The round annulus is isotopic to the closure of a vertical strand, so its value coloured by a
typical module `V_α`, `α ∈ (ℂ ∖ ℤ) ∪ rℤ`, is the modified dimension `d(α)`, and its value coloured
by the Kirby colour `Ω_α`, `α` not an integer, is `∑_{k ∈ H_r} d(α + k)²`.

## Main results

* `CGP.isRenormalizedValue_roundAnnulus_typical`
* `CGP.isKirbyColouredValue_roundAnnulus`
-/

open CategoryTheory RibbonGraphB QuantumGroup UnrolledSl2

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]

/-- Recolouring the round annulus changes only the colour of its figure. -/
theorem figure_roundAnnulus_eq_paint (U X : C) (d : Bool) :
    (roundAnnulus U d).figure = Figure.paint U (roundAnnulus X d).figure := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) ?_
  · rintro ⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩
    exact ⟨X, ⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
  · rintro ⟨Y, ⟨ρ, s, hs, a, ha, b, hb, c, e⟩, hU⟩
    refine ⟨ρ, s, hs, a, ha, b, hb, c, ?_⟩
    simp only [Prod.mk.injEq] at e
    exact Prod.ext e.1 (Prod.ext e.2.1 (Prod.ext e.2.2.1 hU))
  · show Set.range _ = Set.range _
    exact Set.ext fun x => ⟨fun ⟨c, _⟩ => c.elim0, fun ⟨c, _⟩ => c.elim0⟩

/-- The round annulus coloured `U` is a recolouring of the round annulus coloured `X`. -/
theorem isRecolouring_roundAnnulus (U X : C) (d : Bool)
    (κ : Fin 1 → Fin (roundAnnulus X d).graph.ribbons) :
    (roundAnnulus X d).IsRecolouring κ (fun _ => U) (roundAnnulus U d) :=
  haveI : Subsingleton (Fin (roundAnnulus X d).graph.ribbons) :=
    inferInstanceAs (Subsingleton (Fin 1))
  isRecolouring_of_paint κ U (figure_roundAnnulus_eq_paint U X d)

end RibbonGraphB.Diagram

namespace CGP

variable {r : ℕ} [NeZero r]

/-- `F'` of the round annulus coloured `V_α`, `α ∈ (ℂ ∖ ℤ) ∪ rℤ`, is `d(α)`. -/
theorem isRenormalizedValue_roundAnnulus_typical (hr : 2 ≤ r) {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) :
    IsRenormalizedValue r (Diagram.roundAnnulus (typicalModule r α) true) (modifiedDim r α) := by
  obtain ⟨D, hD, hiso⟩ :=
    RibbonDiagramB.UnknotLoop.exists_isomorphic_roundAnnulus (typicalModule r α)
  obtain ⟨t, ht⟩ := exists_isModifiedTrace r
  refine (isRenormalizedValue_iff_deformable hr _).2 ⟨t, ht, _, D, hD,
    hiso.isDeformableTo Boundary.isCentred_empty Boundary.isCentred_empty, ht.1,
    _, WeightModuleB.projective_typicalModule hα, _, RibbonDiagramB.IsotopicB.refl _, ?_⟩
  exact ht.2 α (WeightModuleB.projective_typicalModule hα) hα

/-- `F'` of the round annulus coloured by the Kirby colour `Ω_α`, `α` not an integer, is
`∑_{k ∈ H_r} d(α + k)²`. -/
theorem isKirbyColouredValue_roundAnnulus (hr : 2 ≤ r) {α : ℂ}
    (hα : ∀ n : ℤ, α ≠ n) (X : WeightModuleB r)
    (ρ : Fin (Diagram.roundAnnulus X true).graph.ribbons) :
    IsKirbyColouredValue r (Diagram.roundAnnulus X true) (fun _ : Fin 1 => ρ)
      (fun _ => α) (∑ k ∈ weightSet r, modifiedDim r (α + k) ^ 2) := by
  have h := isKirbyColouredValue_of_values hr ρ
    (fun k : ℤ => Diagram.roundAnnulus (typicalModule r (α + k)) true)
    (fun k _ => Diagram.isRecolouring_roundAnnulus _ X true _)
    (fun k : ℤ => modifiedDim r (α + k))
    (fun k _ => isRenormalizedValue_roundAnnulus_typical hr
      (Or.inl fun n e => hα (n - k) (by push_cast; linear_combination e)))
  simpa only [sq] using h

end CGP

end
