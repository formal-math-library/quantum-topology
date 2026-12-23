import Canon.Lemmas.DerivedGeometry.IndProper.AdjointablePoints

/-!
# Universal left adjointability and pointwise equivalent maps

Maps in a square whose horizontal maps are pointwise equivalences of prestacks are universally
left adjointable together: one is a pointwise equivalence followed by a base change of the other.

## Main results

* `DerivedGeometry.Prestack.IsUniversallyLeftAdjointable.of_square`.
-/

universe u

open CategoryTheory SSet Simplicial

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)] {X X' V V' : Prestack k}

/-- **Universal left adjointability passes to pointwise equivalent maps.** -/
theorem IsUniversallyLeftAdjointable.of_square {φ : X ⟶ V} {φ' : X' ⟶ V'} {a : X ⟶ X'}
    {b : V ⟶ V'} (H : IsUniversallyLeftAdjointable φ') (ha : IsPointwiseEquivalence a)
    (hb : IsPointwiseEquivalence b) (w : a ≫ φ' = φ ≫ b) : IsUniversallyLeftAdjointable φ := by
  let κ : X ⟶ fibreProduct φ' b := fibreProduct.lift a φ w
  have hκ : IsPointwiseEquivalence κ :=
    (isPointwiseEquivalence_of_rlp (hb.rlp_monomorphisms_fst φ')).of_comp_right
      (show IsPointwiseEquivalence (κ ≫ fibreProduct.fst φ' b) by
        rw [fibreProduct.lift_fst]
        exact ha)
  rw [isUniversallyLeftAdjointable_iff_forall, ← fibreProduct.lift_snd a φ w]
  exact fun A t => (hasKeptUniversalArrows_comp_iff hκ _ t).2
    (isUniversallyLeftAdjointable_iff_forall.1 (H.baseChange b) A t)

end DerivedGeometry.Prestack

end
