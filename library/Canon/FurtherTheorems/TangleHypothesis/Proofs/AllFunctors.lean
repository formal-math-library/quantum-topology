import Canon.Lemmas.FurtherTheorems.TangleHypothesis.Proofs.FunctorsToGroupoid
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.Proofs.PointedMaps
import Canon.FurtherTheorems.TangleHypothesis.Statements
import Canon.Tangle.Higher.Completion.Proofs

/-!
# Proof of the tangle hypothesis for all functors out of the delooped tangles

The proof of `isEssentiallyConstant_functorCategory_iff_and_isWeakEquivalence_evPair`.
-/

open CategoryTheory CartesianMonoidalCategory HigherBord HigherCat HigherTangle

namespace FurtherTheorems.TangleHypothesis

/-- Restriction along an isomorphism of sources is a weak equivalence. -/
theorem isWeakEquivalence_precomp_of_inverse {n : ℕ} {F F' : NUpleSimplicialSpace.{0} n}
    {a : F ⟶ F'} {b : F' ⟶ F} (h : a ≫ b = 𝟙 F) (h' : b ≫ a = 𝟙 F')
    (C : NUpleSimplicialSpace.{0} n) : IsWeakEquivalence (coherentNat.precomp a C) :=
  have : IsIso (coherentNat.precomp a C) := ⟨coherentNat.precomp b C,
    by rw [← coherentNat.precomp_comp, h', coherentNat.precomp_id],
    by rw [← coherentNat.precomp_comp, h, coherentNat.precomp_id]⟩
  isWeakEquivalence_of_isIso _

/-- The objects of the category of functors are the functors. -/
theorem isWeakEquivalence_functorCategory_toMap {n : ℕ} (A C : NUpleSimplicialSpace.{0} n) :
    IsWeakEquivalence (functorCategory.toMap A C) := by
  refine isWeakEquivalence_precomp_of_inverse
    (b := fst A ((NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n))) (lift_fst _ _) ?_ C
  ext l q ⟨x, ⟨⟨f⟩⟩⟩
  · rfl
  · exact congrArg (fun g => ULift.up (Quot.mk _ g)) (hom_zeroIndex_ext _ _)

/-- **Functors out of the delooped tangles.**  They form an `∞`-groupoid exactly when the target is
one, and for a target with adjoints they classify the pairs of an object and an `m`-fold
endomorphism of it.

Route: of tangles the first part uses only that there are some.  Functors into a constant diagram
are the maps out of the realisation of the source, and the realisation of a walking cell is
contractible (`isEssentiallyConstant_coherentHom`); conversely the constant functors make the target
a retract (`isEssentiallyConstant_of_coherentHom`).  The second part is read on the functors with a
given value at the distinguished object (`isWeakEquivalence_lift_of_pointedMapSpace`).  For these it
is `HigherTangle.isWeakEquivalence_evOrigin_proved`, whose own route says what becomes of the
results that Lurie's proof cites. -/
theorem isEssentiallyConstant_functorCategory_iff_and_isWeakEquivalence_evPair_proved (m k : ℕ)
    (C : NUpleSimplicialSpace.{0} (m + k)) (hC : IsCompleteNFoldSegal C) (hA : HasAdjoints C) :
    (IsEssentiallyConstant (functorCategory (Tang 0 m k) C) ↔ IsEssentiallyConstant C) ∧
      IsWeakEquivalence (evPair m k C) := by
  have hK : ∀ K, SSet.KanComplex (C.obj K) := fun K => hC.2.1 K.unop
  refine ⟨⟨isEssentiallyConstant_of_coherentHom hC
      (((Tang 0 m k).map (Quiver.Hom.op fun _ => SimplexCategory.const _ _ 0)).app _
        (Tang.point 0 m k)), fun h => isEssentiallyConstant_coherentHom _ h hK⟩, ?_⟩
  exact (isWeakEquivalence_functorCategory_toMap _ C).comp
    (isWeakEquivalence_lift_of_pointedMapSpace (Tang.cellBoundary_point 0 m k) hK
      (IntN.isWeakEquivalence_toUnit (m + k)) (isWeakEquivalence_evOrigin_proved k m C hC hA) _)

end FurtherTheorems.TangleHypothesis
