import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Adjunction
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionImageConverse
import Canon.Lemmas.ClassicalLanglands.SixOperations.HolonomicClosure
import Canon.Lemmas.ClassicalLanglands.SixOperations.KashiwaraHolonomic

/-!
# Holonomic modules supported on a closed smooth subscheme are direct images

Let `g : Z → Y` be a closed immersion of smooth schemes. If a holonomic D-module on `Y` is
`g_* (D_{Y←Z} ⊗ N)`, as those supported on `Z` are by Kashiwara's equivalence, then `N` is
holonomic.

## Main results

* `ClassicalLanglands.exists_isHolonomic_iso_embeddingImage`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry SheafOfModules

namespace ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {Y Z : Over (Spec (CommRingCat.of k))}
  [Smooth Z.hom] [Smooth Y.hom] (g : Z ⟶ Y) [IsClosedImmersion g.left]

omit [CharZero k] [Smooth Z.hom] [Smooth Y.hom] in
/-- A closed immersion has no boundary. -/
theorem top_le_coborderRange_of_isClosedImmersion : ⊤ ≤ g.left.coborderRange := fun y _ =>
  (coborder_eq_univ_iff.2 g.left.isClosedEmbedding.isClosed_range).ge (Set.mem_univ y)

/-- **A holonomic module which is a direct image is the direct image of a holonomic module.** -/
theorem exists_isHolonomic_iso_embeddingImage
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hM : IsHolonomicDModule M)
    (he : (transferBimoduleLeft g).embeddingImage.essImage M) :
    ∃ N : SheafOfModules.{u} (differentialOperatorSheaf Z), IsHolonomicDModule N ∧
      Nonempty ((transferBimoduleLeft g).embeddingImage.obj N ≅ M) := by
  obtain ⟨N, ⟨e⟩⟩ := he
  have hclosed := top_le_coborderRange_of_isClosedImmersion g
  have h : IsHolonomicDModule
      ((pushforwardModules g).obj ((transferBimoduleLeft g).sheafTensorOnSheaves.obj N)) :=
    (IsHolonomicDModule (X := Y)).prop_of_iso e.symm hM
  have hqc : isQuasicoherentDModule Y
      ((pushforwardModules g).obj ((transferBimoduleLeft g).sheafTensorOnSheaves.obj N)) :=
    (isHolonomicDModule_iff.1 h).1.1
  refine ⟨N, (isHolonomicDModule_iff_of_isGeneratedAlong g hclosed hqc
    (isQuasicoherentDModule_of_pushforwardModules g N hclosed hqc)
    (fun U hU => subsingleton_pushforward_of_preimage_eq_bot g (operatorsToPushforward g) _ hU)
    fun U hU hV r d c hker => isGeneratedAlong_pushforwardModules g N hU hV
      (le_top.trans hclosed) c hker).1 h, ⟨e⟩⟩

end ClassicalLanglands

end
