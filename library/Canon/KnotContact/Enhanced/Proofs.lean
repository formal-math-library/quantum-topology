/-
Enhanced knot contact homology: proofs.
-/
import Canon.KnotContact.Enhanced.Statements
import Canon.Lemmas.FurtherNotions.KnotContact.EnhancedTriple
import Canon.Lemmas.FurtherProofs.KnotContact.Top.Proofs.CordKnot
import Canon.Lemmas.FurtherProofs.KnotContact.Top.Proofs.EnhancedGroup
import Canon.Lemmas.FurtherProofs.KnotContact.Top.Proofs.EnhancedKnot

/-!
# Enhanced knot contact homology: proofs

Enhanced knot contact homology recovers the peripheral system of a knot and determines the oriented
knot.
-/

noncomputable section

attribute [local instance 0] TopCat.of.chartedSpace

namespace KnotContact

open scoped Manifold

/-- **Enhanced knot contact homology recovers the peripheral system.**

Route: the argument of the source. What it cites, and the lemmas here: Ekholm's theorem that the
product descends to homology and does not depend on the data (`LinkChoices.isWellDefined`,
`EnhancedKCHData.IsomorphicFixingTorus.of_isotopicB`); the theorem of Howie and Short that knot
groups are left orderable, of which only unique products are used
(`Knot.Link.uniqueProds_fundamentalGroup`); and Higman's theorem that their group rings have only
trivial units (`Cord.exists_eq_of_mul_eq_one`) and no zero divisors (Mathlib's instance for
`UniqueProds`). The group and the peripheral pair come from the triple by
`Cord.exists_mulEquiv_of_areIsomorphic`. The claim ends here, so Waldhausen's theorem, by which the
source goes on to the knot, is not needed. Departures: the source takes from the string topology of
Cieliebak, Ekholm, Latschev and Ng that the triple is the triple of cords. Here discs are counted
for a knot in a thin tube around a circle and a point on its axis (`Thin.exists_hasCordTriple`). The
source rebuilds the group ring from the products of cords that meet at the knot. Here the
isomorphism of group rings is that of the cords to the knot, divided by the image of `1`
(`Cord.exists_ringEquiv_of_areIsomorphic`). Products that meet at the point are compared in the ring
of cords (`Cord.cord_injective`), so it need not embed in the group ring, and the unknot is not
treated apart. -/
theorem exists_mulEquiv_of_isomorphicFixingTorus_proved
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
      K₁.IsotopicB K → K₁'.IsotopicB K' → D.IsomorphicFixingTorus D' →
        ∀ (x : K.associatedSphereLink.complement) (x' : K'.associatedSphereLink.complement)
          (m l : FundamentalGroup K.associatedSphereLink.complement x)
          (m' l' : FundamentalGroup K'.associatedSphereLink.complement x'),
          Knot.IsPeripheralPair K.associatedSphereLink m l →
          Knot.IsPeripheralPair K'.associatedSphereLink m' l' →
          ∃ φ : FundamentalGroup K.associatedSphereLink.complement x ≃*
              FundamentalGroup K'.associatedSphereLink.complement x',
            φ m = m' ∧ φ l = l' ∧
              (Subgroup.closure {m, l}).map φ.toMonoidHom = Subgroup.closure {m', l'} :=
  ⟨(exists_isotopicB_hasCordTriple K).imp fun _ h => ⟨h.1, ⟨h.2.choose.enhanced⟩⟩,
    fun _ _ _ _ hJ => hJ.exists_enhancedKCHData,
    fun _ _ D D₂ h h₂ => .of_isotopicB (h.trans h₂.symm) D D₂,
    fun _ _ D D' h h' hDD' _ _ _ _ _ _ hp hp' => by
      obtain ⟨C, rfl⟩ := D.exists_enhanced_eq
      obtain ⟨C', rfl⟩ := D'.exists_enhanced_eq
      exact exists_mulEquiv_of_hasCordTriple exists_isotopicB_hasCordTriple h h'
        ((C.isomorphicFixingTorus_enhanced_iff C').1 hDD') hp hp'⟩

/-- **Completeness of enhanced knot contact homology.**

Route: as in the source, the peripheral system is recovered first
(`exists_mulEquiv_of_hasCordTriple`): an isomorphism of the triples that keeps the product gives one
of the integral group rings (`KnotContact.Cord.exists_ringEquiv_of_areIsomorphic`), and the integral
group ring determines the group (Higman's theorem, `KnotContact.Cord.exists_mulEquiv_of_ringEquiv`).
Then Waldhausen's theorem applies: the isomorphism comes from a homeomorphism of the spheres
(`Knot.Tube.exists_homeomorph_of_mulEquiv`), which can be made smooth
(`Knot.Tube.exists_diffeomorph_of_homeomorph`) and gives an isotopy
(`Knot.Tube.isotopicB_of_diffeomorph`). That the triple does not depend on the data and is invariant
under isotopy is `KnotContact.EnhancedKCHData.IsomorphicFixingTorus.of_isotopicB`. Departures:
instead of the orderings of knot groups found by Howie and Short, their unique products are used
(`Knot.Link.uniqueProds_fundamentalGroup`). The source takes from string topology that the triple is
the triple of cords; here discs are counted for a knot in a thin tube around a circle and a point on
its axis (`Thin.exists_hasCordTriple`). The source puts the ring of the triple inside the group
ring, which Cieliebak, Ekholm, Latschev and Ng prove for knotted `K`, and quotes from them that the
ring detects the unknot; neither is used here, as the cords alone embed in the ring for every knot
(`KnotContact.Cord.cord_injective`). -/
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
