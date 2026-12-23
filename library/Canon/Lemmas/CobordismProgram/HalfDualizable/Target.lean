import Canon.Lemmas.CobordismProgram.HalfDualizable.MaxPlusTarget
import Canon.Lemmas.CobordismProgram.HalfDualizable.OrderedAdjointOnlyIf
import Canon.Lemmas.CobordismProgram.HalfDualizable.OrderedNerveComplete

/-!
# An evaluation with a right adjoint that is no coevaluation

In the max-plus target every evaluation of the three-point space has a right adjoint, but the
endomorphism of the space that corresponds to it is never invertible.

## Main results

* `CobordismProgram.HalfDualizableTarget.not_isHalfDualizable_threePoints`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace (truncation)

noncomputable section

namespace CobordismProgram.HalfDualizableTarget

/-- An adjunction between morphisms of objects read by finite sets is one of the order. -/
theorem le_of_isRightAdjointHom_maxPlus
    {P Q : hoCat ((maxPlusGamma ⋙ truncation 1 1).obj (1 : ℕ))}
    {f : P ⟶ Q} {g : Q ⟶ P} (hfg : IsRightAdjointHom (maxPlusGamma.obj (1 : ℕ)) f g)
    {c d : Colouring 1} (a : (maxPlusReading.obj 1).obj c ≅ P)
    (b : (maxPlusReading.obj 1).obj d ≅ Q) {e : c ⟶ d} {k : d ⟶ c}
    (he : (maxPlusReading.obj 1).map e = a.hom ≫ f ≫ b.inv)
    (hk : (maxPlusReading.obj 1).map k = b.hom ≫ g ≫ a.inv) :
    Colouring.Hom.val (𝟙 c) ≤ (e ≫ k).val ∧ (k ≫ e).val ≤ Colouring.Hom.val (𝟙 d) := by
  obtain ⟨c', rfl⟩ := (orderedHoFunctor_obj_bijective (Colouring.ordered 1)).2 P
  obtain ⟨d', rfl⟩ := (orderedHoFunctor_obj_bijective (Colouring.ordered 1)).2 Q
  let F := orderedHoFunctor (Colouring.ordered 1)
  have : F.Full := inferInstanceAs (maxPlusReading.obj 1).Full
  have : F.Faithful := inferInstanceAs (maxPlusReading.obj 1).Faithful
  obtain ⟨l, rfl⟩ := F.map_surjective f
  obtain ⟨r, rfl⟩ := F.map_surjective g
  obtain ⟨h₁, h₂⟩ := le_of_isRightAdjointHom hfg
  let i : (c : Colouring.ordered 1) ≅ c' := F.preimageIso a
  let j : (d : Colouring.ordered 1) ≅ d' := F.preimageIso b
  have hi : F.mapIso i = a := Iso.ext (F.map_preimage _)
  have hj : F.mapIso j = b := Iso.ext (F.map_preimage _)
  obtain rfl : e = i.hom ≫ l ≫ j.inv :=
    F.map_injective (he.trans (by rw [← hi, ← hj]; simp [F]; rfl))
  obtain rfl : k = j.hom ≫ r ≫ i.inv :=
    F.map_injective (hk.trans (by rw [← hi, ← hj]; simp [F]; rfl))
  exact (adjoint_conj (C := Colouring.ordered 1) i j h₁ h₂).imp Colouring.Hom.le_def.1
    Colouring.Hom.le_def.1

/-- **The three-point space is not half dualizable.** -/
theorem not_isHalfDualizable_threePoints :
    ¬ IsHalfDualizable isSymmetricMonoidalComplete_maxPlusGamma threePoints := by
  let hA := isSymmetricMonoidal_truncationOne isSymmetricMonoidal_maxPlusGamma
  let _ := (hoSymmMonoidal hA).1
  let _ := (hoSymmMonoidal hA).2
  obtain ⟨h⟩ := hoSymmMonoidal_nonempty_comparisons hA
  intro hhalf
  obtain ⟨y, p, S, hf⟩ := hhalf
  revert p S
  rw [toTruncObj, mk_threePoints]
  intro p S hf
  obtain ⟨q⟩ := maxPlusReading.nonempty_exactPairing_ofSet h
  let i : y ≅ maxPlusReading.ofSet {1} := rightDualIso p q
  have hd : Disjoint ({0} : Finset ℕ) {1} := Finset.disjoint_singleton.2 (by decide)
  let a : maxPlusReading.ofSet ({0} ∪ {1}) ≅ maxPlusReading.ofSet {0} ⊗ y :=
    (maxPlusReading.unionIso h hd).symm ≪≫ whiskerLeftIso _ i.symm
  let b : maxPlusReading.ofSet ∅ ≅ 𝟙_ _ := (maxPlusReading.emptyIso h).symm
  obtain ⟨e, he⟩ := (maxPlusReading.obj 1).map_surjective
    (a.hom ≫ ((β_ _ y).hom ≫ p.evaluation') ≫ b.inv)
  obtain ⟨g, hg⟩ := (maxPlusReading.obj 1).map_surjective
    (b.hom ≫ (p.coevaluation' ≫ S.hom ▷ y) ≫ a.inv)
  obtain ⟨hu, hc⟩ := le_of_isRightAdjointHom_maxPlus hf a b he hg
  obtain ⟨B₁, B₂⟩ := bijective_whiskerRight_congr i
    (bijective_whiskerRight_comp_evaluation (@BraidedCategory.exactPairing_swap _ _ _ _ _ _ p))
    (bijective_coevaluation_comp p S)
  refine maxPlusReading.not_bijective_and_bijective h hd e g hu hc ?_ ?_
  · convert B₁ using 2 with v
    rw [he]
    simp only [a, b, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
    erw [Iso.symm_inv, Iso.hom_inv_id_assoc]
    change v ▷ _ ≫ _ = v ▷ _ ≫ _ ≫ (β_ _ y).hom ≫ p.evaluation'
    simp
  · convert B₂ using 2 with v
    rw [hg]
    simp only [a, b, Iso.trans_inv, whiskerLeftIso_inv, Category.assoc]
    erw [Iso.symm_hom, Iso.inv_hom_id_assoc, Iso.symm_inv, Iso.hom_inv_id_assoc]

end CobordismProgram.HalfDualizableTarget
