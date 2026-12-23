import Canon.Bridge.Proofs.Export.Higher.Cofinal
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Factorisation
import Canon.Export.Higher.RightAnodyne
import Canon.Lemmas.CobordismProgram.Realization.Homotopy
import Canon.Lemmas.Export.Higher.WeakHomotopyEquiv
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SiftedContractible

/-!
# Right anodyne maps, cofinal maps and colimit cocones

The maps with the left lifting property against right fibrations are the older right anodyne maps.
A map is cofinal exactly when it is one of them followed by a trivial fibration,
cofinal maps realise to weak homotopy equivalences, and colimit cocones restrict along them.

See more: Lurie, *Higher topos theory*, Propositions 4.1.1.3 and 4.1.1.8.

## Main results

* `Export.rightAnodyne_iff_o`: the two descriptions of right anodyne maps agree.
* `Export.isCofinal_iff_exists_factorisation`: the factorisation of cofinal maps.
* `Export.isColimitCocone_precomp_iff`: colimit cocones restrict along right anodyne maps.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HomotopicalAlgebra

namespace Export

variable {A B S T X : SSet.{u}}

/-- The two descriptions of right anodyne maps agree. -/
theorem rightAnodyne_iff_o (i : A ⟶ B) : rightAnodyne i ↔ SSet.rightAnodyne i :=
  ⟨fun h _ _ q hq ↦ h q ((isRightFibration_iff_o q).2 hq),
    fun h _ _ q hq ↦ h q ((isRightFibration_iff_o q).1 hq)⟩

/-- A map is cofinal exactly when it is a right anodyne map followed by a trivial fibration. -/
theorem isCofinal_iff_exists_factorisation (p : S ⟶ T) :
    InfinityCat.IsCofinal p ↔ ∃ (Z : SSet.{u}) (i : S ⟶ Z) (q : Z ⟶ T),
      SSet.rightAnodyne i ∧ SSet.modelCategoryQuillen.I.rlp q ∧ i ≫ q = p := by
  rw [isCofinal_iff_o]
  constructor
  · intro hp
    obtain ⟨Z, i, q, -, hi, hq, hiq⟩ := SSet.exists_rightAnodyne_comp_isRightFibration p
    refine ⟨Z, i, q, hi, ?_, hiq⟩
    rw [← SSet.rlp_monomorphisms]
    exact hq.rlp_of_isWeakEquivalence_vertexFibre (hq.isWeakEquivalence_vertexFibre_of_isCofinal
      ((SSet.isCofinal_of_rightAnodyne hi).of_comp (hiq ▸ hp)))
  · rintro ⟨Z, i, q, hi, hq, hiq⟩
    rw [← SSet.rlp_monomorphisms] at hq
    obtain ⟨t, -, ht, htq⟩ := SSet.exists_rightAnodyne_section hq
    exact SSet.isCofinal_of_factorisation hi ht htq hiq

/-- A cofinal map is a weak homotopy equivalence of simplicial sets. -/
theorem isWeakEquivalence_of_isCofinal {p : S ⟶ T} (hp : InfinityCat.IsCofinal p) :
    HigherCat.IsWeakEquivalence p :=
  (HigherCat.Bridge.isWeakEquivalence_iff p).1 ((isCofinal_iff_o p).1 hp).isWeakEquivalence

/-- A weak equivalence of simplicial sets realises to a weak homotopy equivalence. -/
theorem isWeakHomotopyEquiv_toTop_map {p : S ⟶ T} (hp : HigherCat.IsWeakEquivalence p) :
    (SSet.toTop.map p).hom.IsWeakHomotopyEquiv := by
  obtain ⟨g, h₁, h₂⟩ := CobordismProgram.Realization.isHomotopyEquiv_toTop_map hp
  exact isWeakHomotopyEquiv_of_homotopic _ g h₁ h₂

/-- A colimit cocone restricts to one along a right anodyne inclusion, and conversely. -/
theorem isColimitCocone_precomp_iff [SSet.Quasicategory X] {k : B ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌}
    (hk : SSet.ι₁ ≫ k = SSet.const z) (i : A ⟶ B) [Mono i] (hi : SSet.rightAnodyne i) :
    InfinityCat.IsColimitCocone (i ▷ Δ[1] ≫ k) z ↔ InfinityCat.IsColimitCocone k z := by
  rw [InfinityCat.isColimitCocone_iff_isColimitCylinder,
    InfinityCat.isColimitCocone_iff_isColimitCylinder]
  exact SSet.IsColimitCylinder.precomp_iff_rightAnodyne hk i hi

end Export
