import Canon.Bridge.Proofs.Export.Higher.RightAnodyne
import Canon.Export.Higher.IsCofinalIsWeakEquivalence.Statements

/-!
# Cofinal maps are weak homotopy equivalences: proof

The factorisation and the weak equivalence are those of the older part of the library; the realisation of a
weak equivalence is a homotopy equivalence, so a weak homotopy equivalence.
-/

universe u

open CategoryTheory

namespace Export

-- the instance paths of the statements file
attribute [local instance 10000] CategoryTheory.CategoryStruct.toQuiver

/-- Cofinal maps are the right anodyne maps followed by trivial fibrations; they are weak homotopy
equivalences, also after realisation.

Route: the factorisation by `SSet.exists_rightAnodyne_comp_isRightFibration`, contractibility of
the fibres of a cofinal right fibration and `SSet.isCofinal_of_factorisation`
(`Export.isCofinal_iff_exists_factorisation`); the weak equivalence by
`SSet.IsCofinal.isWeakEquivalence`, tested on the projection from a product with a Kan complex;
realisation by `CobordismProgram.Realization.isHomotopyEquiv_toTop_map` and
`Export.isWeakHomotopyEquiv_of_homotopic`. -/
theorem isCofinal_isWeakEquivalence_proved {S T : SSet.{u}} (p : S ⟶ T) :
    (InfinityCat.IsCofinal p ↔ ∃ (Z : SSet.{u}) (i : S ⟶ Z) (q : Z ⟶ T),
        rightAnodyne i ∧ SSet.modelCategoryQuillen.I.{u}.rlp q ∧ i ≫ q = p) ∧
      (InfinityCat.IsCofinal p → HigherCat.IsWeakEquivalence p ∧
        ContinuousMap.IsWeakHomotopyEquiv (SSet.toTop.map p).hom) := by
  refine ⟨(isCofinal_iff_exists_factorisation p).trans ?_, fun hp ↦
    ⟨isWeakEquivalence_of_isCofinal hp,
      isWeakHomotopyEquiv_toTop_map (isWeakEquivalence_of_isCofinal hp)⟩⟩
  simp only [rightAnodyne_iff_o]

end Export
