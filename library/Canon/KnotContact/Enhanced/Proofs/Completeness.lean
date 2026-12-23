/-
Completeness of enhanced knot contact homology: proof.
-/
import Canon.KnotContact.Enhanced.Statements
import Canon.Lemmas.FurtherNotions.KnotContact.EnhancedTriple
import Canon.Lemmas.FurtherProofs.KnotContact.Top.Proofs.CordKnot
import Canon.Lemmas.FurtherProofs.KnotContact.Top.Proofs.EnhancedKnot

/-!
# Completeness of enhanced knot contact homology: proof

Enhanced knot contact homology determines the oriented knot.
-/

noncomputable section

attribute [local instance 0] TopCat.of.chartedSpace

namespace KnotContact

open scoped Manifold

/-- **Completeness of enhanced knot contact homology.**

Route: as in the source, the peripheral system is recovered first
(`exists_mulEquiv_of_hasCordTriple`). This needs three results that the source cites: the product
descends to homology and is the same for all data (Ekholm: `LinkChoices.isWellDefined`,
`EnhancedKCHData.IsomorphicFixingTorus.of_isotopicB`); knot groups are left orderable (Howie and
Short), of which only unique products are used (`Knot.Link.uniqueProds_fundamentalGroup`); the
units of the group ring are then the elements of the group up to sign (Higman:
`Cord.exists_eq_of_mul_eq_one`). Next, Waldhausen's theorem applies: the isomorphism comes from a
homeomorphism of the spheres (`Knot.Tube.exists_homeomorph_of_mulEquiv`), which can be made smooth
(`Knot.Tube.exists_diffeomorph_of_homeomorph`) and gives an isotopy
(`Knot.Tube.isotopicB_of_diffeomorph`). Departure: the source takes from string topology that the
triple is the triple of cords. Here discs are counted for a knot in a thin tube around a circle and
a point on its axis (`Thin.exists_hasCordTriple`). -/
theorem isotopicB_of_isomorphicFixingTorus_proved
    (K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    (∃ K₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        K₁.IsotopicB K ∧ Nonempty (EnhancedKCHData K₁)) ∧
    (∀ (K₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
        (p : EuclideanSpace ℝ (Fin 3))
        (J : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
          EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →L[ℝ]
            EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)),
      K₁.IsotopicB K → IsRegularLinkStructure K₁ p J →
        ∃ D : EnhancedKCHData K₁, p = D.point ∧ J = D.acs) ∧
    (∀ (K₁ K₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
        (D : EnhancedKCHData K₁) (D₂ : EnhancedKCHData K₂),
      K₁.IsotopicB K → K₂.IsotopicB K → D.IsomorphicFixingTorus D₂) ∧
    ∀ (K₁ K₁' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (D : EnhancedKCHData K₁) (D' : EnhancedKCHData K₁'),
      K₁.IsotopicB K → K₁'.IsotopicB K' → D.IsomorphicFixingTorus D' → K.IsotopicB K' :=
  ⟨(exists_isotopicB_hasCordTriple K).imp fun _ h => ⟨h.1, ⟨h.2.choose.enhanced⟩⟩,
    fun _ _ _ _ hJ => hJ.exists_enhancedKCHData,
    fun _ _ D D₂ h h₂ => .of_isotopicB (h.trans h₂.symm) D D₂,
    fun _ _ D D' h h' hDD' => by
      obtain ⟨C, rfl⟩ := D.exists_enhanced_eq
      obtain ⟨C', rfl⟩ := D'.exists_enhanced_eq
      exact isotopicB_of_hasCordTriple exists_isotopicB_hasCordTriple h h'
        ((C.isomorphicFixingTorus_enhanced_iff C').1 hDD')⟩

end KnotContact
