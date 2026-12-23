import Canon.Export.Knot.IdealPointLift.Statements
import Canon.Lemmas.Export.Knot.CharacterLift

/-!
# Ideal points of character varieties lift: proof
-/

open AlgebraicSet CharacterVariety Topology

namespace Export

/-- Ideal points of irreducible closed sets of characters lift to representations.

Route: the older theorem `exists_isLift` treats curves only, so the general case is proved here: the pull-back exists and is injective
(`Export.CharacterLift.exists_characterMap_pullback`), a subvariety lies over `Z` by the
Nullstellensatz (`Export.CharacterLift.exists_irreducible_over`), and valuation rings extend
(`Export.CharacterLift.exists_valuationSubring_comap_eq`). -/
theorem exists_valuationSubring_lift_proved (G : Type*) [Group G] [Group.FG G] :
    ∃ c : characterCoordinateRing G →ₐ[ℂ] coordinateRing G, Function.Injective c ∧
      (∀ f ρ, (c f).1 ρ = f.1 (characterMapB ρ)) ∧
      ∀ Z : Set (characterSet G), IsClosed[zariskiTopology (characterCoordinateRing G)] Z →
        @IsIrreducible _ (zariskiTopology (characterCoordinateRing G)) Z →
        ∃ _ : (vanishingIdeal (characterCoordinateRing G) Z).IsPrime,
          ∀ v : ValuationSubring (vanishingIdeal (characterCoordinateRing G) Z).ResidueField,
          (∃ f : characterCoordinateRing G,
            algebraMap _ (vanishingIdeal (characterCoordinateRing G) Z).ResidueField f ∉ v) →
          ∃ (W : Set (G →* Matrix.SpecialLinearGroup (Fin 2) ℂ))
            (_ : IsClosed[zariskiTopology (coordinateRing G)] W)
            (_ : @IsIrreducible _ (zariskiTopology (coordinateRing G)) W)
            (_ : (vanishingIdeal (coordinateRing G) W).IsPrime)
            (h : vanishingIdeal (characterCoordinateRing G) Z =
              (vanishingIdeal (coordinateRing G) W).comap c.toRingHom)
            (w : ValuationSubring (vanishingIdeal (coordinateRing G) W).ResidueField),
            w.comap (Ideal.ResidueField.map _ _ c.toRingHom h) = v ∧
              ∃ f : coordinateRing G,
                algebraMap _ (vanishingIdeal (coordinateRing G) W).ResidueField f ∉ w := by
  obtain ⟨c, hinj, hc⟩ := CharacterLift.exists_characterMap_pullback (G := G)
  refine ⟨c, hinj, hc, fun Z _ hZ => ?_⟩
  have hP := vanishingIdeal_isPrime (characterCoordinateRing G) Z hZ
  refine ⟨hP, fun v ⟨f, hf⟩ => ?_⟩
  obtain ⟨W, hWc, hW, hWZ⟩ := CharacterLift.exists_irreducible_over c hc hZ
  have := vanishingIdeal_isPrime (coordinateRing G) W hW
  obtain ⟨w, hw⟩ := CharacterLift.exists_valuationSubring_comap_eq
    (Ideal.ResidueField.map _ _ c.toRingHom hWZ.symm) v
  refine ⟨W, hWc, hW, this, hWZ.symm, w, hw, c f, fun hfw => hf ?_⟩
  rw [← hw, ValuationSubring.mem_comap]
  exact (Ideal.ResidueField.map_algebraMap _ _ c.toRingHom hWZ.symm f).symm ▸ hfw

end Export
