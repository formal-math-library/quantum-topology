/-
The generating BP Hopf algebra of the free category.
-/
import Canon.CategoryTheory.Monoidal.BPHopf
import Canon.CategoryTheory.Monoidal.BPHopf.FreeCategory

/-!
# The free braided monoidal category on a BP Hopf algebra

The generating object of the presented category is a BP Hopf algebra.

## Main definitions

* `CategoryTheory.FreeBPHopfCat.bpHopfObj`: the generating BP Hopf algebra.
-/

open CategoryTheory MonoidalCategory

namespace CategoryTheory

namespace FreeBPHopfCat

open PROB PROB.Presented

/-- The exchange of the middle factors of four copies of the generator. -/
theorem tensorμ_eq :
    tensorμ gen gen gen gen = (homMk ((iw.tensor (Word.braid 1 1)).tensor iw) :
      (⟨4⟩ : FreeBPHopfCat) ⟶ ⟨4⟩) := by
  have h : (homMk ((iw.tensor (Word.braid 1 1)).tensor iw) : (⟨4⟩ : FreeBPHopfCat) ⟶ ⟨4⟩) =
      homMk (iw.tensor ((Word.braid 1 1).tensor iw)) :=
    (homMk_sound (.comp_id _)).symm.trans
      ((homMk_sound (Congr.tensor_assoc iw (Word.braid 1 1) iw)).trans (homMk_sound (.id_comp _)))
  rw [h]
  simp [tensorμ]
  erw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp, Category.id_comp,
    Category.comp_id]
  rfl

/-- The Hopf algebra on the generating object. -/
abbrev hopfObj : HopfObj gen where
  one := homMk ηw
  mul := homMk μw
  one_mul := homMk_sound (.rel .one_mul)
  mul_one := homMk_sound (.rel .mul_one)
  mul_assoc := (homMk_sound (.rel .mul_assoc)).trans (Category.id_comp _).symm
  counit := homMk εw
  comul := homMk Δw
  counit_comul := homMk_sound (.rel .counit_comul)
  comul_counit := homMk_sound (.rel .comul_counit)
  comul_assoc := by
    refine (homMk_sound (.rel .comul_assoc)).trans ?_
    exact congrArg (homMk Δw ≫ ·) (Category.comp_id (homMk (Δw.tensor iw))).symm
  mul_comul := by
    rw [tensorμ_eq]
    exact homMk_sound (.rel .mul_comul)
  one_comul := (homMk_sound (.rel .one_comul)).trans (Category.id_comp _).symm
  mul_counit := (homMk_sound (.rel .mul_counit)).trans (Category.comp_id _).symm
  one_counit := homMk_sound (.rel .one_counit)
  antipode := homMk Sw
  antipode_left := homMk_sound (.rel .antipode_left)
  antipode_right := homMk_sound (.rel .antipode_right)

/-- The ribbon morphism of the generating object. -/
def ribbonIso : gen ≅ gen where
  hom := homMk vw
  inv := homMk v'w
  hom_inv_id := homMk_sound (.rel .ribbon_ribbonInv)
  inv_hom_id := homMk_sound (.rel .ribbonInv_ribbon)

/-- The insertion of the copairing between two copies of the generator. -/
theorem insertCopairing_eq :
    BPHopfObj.insertCopairing (homMk ww : 𝟙_ FreeBPHopfCat ⟶ gen ⊗ gen) =
      homMk ((iw.tensor ww).tensor iw) := by
  simp only [BPHopfObj.insertCopairing, Presented.rightUnitor_eq, Presented.associator_eq,
    eqToIso.hom, eqToIso.inv, eqToHom_refl]
  erw [Category.id_comp, Category.comp_id, Category.comp_id]
  rfl

/-- The monodromy of the copairing of the generator. -/
theorem monodromy_eq :
    letI := hopfObj
    BPHopfObj.monodromy (homMk ww : 𝟙_ FreeBPHopfCat ⟶ gen ⊗ gen) = homMk monodromyWord := by
  simp only [BPHopfObj.monodromy, insertCopairing_eq]
  rfl

/-- The left coaction of the copairing of the generator. -/
theorem leftCoaction_eq :
    letI := hopfObj
    BPHopfObj.leftCoaction (homMk ww : 𝟙_ FreeBPHopfCat ⟶ gen ⊗ gen) =
      homMk ((ww.tensor iw).comp (iw.tensor μw)) := by
  simp only [BPHopfObj.leftCoaction, Presented.leftUnitor_eq, Presented.associator_eq,
    eqToIso.hom, eqToIso.inv, eqToHom_refl]
  erw [Category.id_comp, Category.id_comp]
  rfl

/-- The right coaction of the copairing of the generator. -/
theorem rightCoaction_eq :
    letI := hopfObj
    BPHopfObj.rightCoaction (homMk ww : 𝟙_ FreeBPHopfCat ⟶ gen ⊗ gen) =
      homMk ((iw.tensor ww).comp (μw.tensor iw)) := by
  simp only [BPHopfObj.rightCoaction, Presented.rightUnitor_eq, Presented.associator_eq,
    eqToIso.inv, eqToHom_refl]
  erw [Category.id_comp, Category.id_comp]
  rfl

/-- The last axiom for the generator. -/
theorem braidingComposite_eq :
    letI := hopfObj
    BPHopfObj.braidingComposite (homMk Sw) (homMk ww : 𝟙_ FreeBPHopfCat ⟶ gen ⊗ gen) =
      (β_ gen gen).hom := by
  simp only [BPHopfObj.braidingComposite]
  rw [monodromy_eq, leftCoaction_eq, rightCoaction_eq, Presented.associator_eq,
    Presented.associator_eq]
  simp only [eqToIso.hom, eqToIso.inv, eqToHom_refl]
  erw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp, Category.id_comp,
    Category.id_comp]
  refine Eq.trans ?_ (homMk_sound (.rel .braiding_eq))
  exact homMk_sound (Congr.comp_congr (.refl _) (Congr.comp_congr
    ((Congr.comp_id _).symm.trans ((Congr.tensor_assoc _ _ _).trans (Congr.id_comp _))).symm
    (.refl _)))

/-- The generating BP Hopf algebra of the free category.

See more: bbrp-algebraic-presentation-4 p.20 -/
def bpHopfObj : BPHopfObj gen where
  hopf := hopfObj
  antipodeInv := homMk S'w
  antipode_antipodeInv := homMk_sound (.rel .antipode_antipodeInv)
  antipodeInv_antipode := homMk_sound (.rel .antipodeInv_antipode)
  integral := homMk lamw
  cointegral := homMk Lamw
  ribbon := ribbonIso
  copairing := homMk ww
  comul_integral := by
    refine Eq.trans ?_ (homMk_sound (.rel .comul_integral))
    exact congrArg (homMk Δw ≫ ·) (Category.comp_id _)
  cointegral_mul := (Category.id_comp _).trans (homMk_sound (.rel .cointegral_mul))
  cointegral_integral := homMk_sound (.rel .cointegral_integral)
  cointegral_antipode := homMk_sound (.rel .cointegral_antipode)
  antipode_integral := homMk_sound (.rel .antipode_integral)
  ribbon_antipode := homMk_sound (.rel .ribbon_antipode)
  ribbon_counit := homMk_sound (.rel .ribbon_counit)
  ribbon_mul := homMk_sound (.rel .ribbon_mul)
  copairing_eq := homMk_sound (.rel .copairing_eq)
  copairing_comul := by
    rw [insertCopairing_eq]
    exact homMk_sound (.rel .copairing_comul)
  ribbonInv_comul := by
    rw [monodromy_eq]
    exact homMk_sound (.rel .ribbonInv_comul)
  braiding_eq := braidingComposite_eq

end FreeBPHopfCat

end CategoryTheory
