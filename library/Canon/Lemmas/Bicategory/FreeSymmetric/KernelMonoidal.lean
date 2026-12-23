/-
The kernel of a model of a symmetric monoidal presentation: the modifications and the axioms of
the monoidal structure.
-/
import Canon.Lemmas.Bicategory.FreeSymmetric.KernelStructure

/-!
# The kernel of a model: the monoidal modifications and axioms

Let `φ` be a model of a symmetric monoidal presentation in a symmetric monoidal bicategory `N`.
Under the kernel of `φ`, the classes of the symbols `π` and `λ` and the mates of the classes of
the symbols `μ`, `ρ` of Schommer-Pries's Table 2.5 are the components of modifications, and they
satisfy the associahedron axiom and the two unit axioms of a monoidal bicategory, because their
values in `N` do.

## Main results

* `SymmetricMonoidalPresentation.Model.laws₄_ker_pentagonator`,
  `SymmetricMonoidalPresentation.Model.laws₄_ker_twoUnitors`: the modification laws.
* `SymmetricMonoidalPresentation.Model.laws₅_ker_associahedron`,
  `SymmetricMonoidalPresentation.Model.laws₅_ker_unitPrism₂`,
  `SymmetricMonoidalPresentation.Model.laws₅_ker_unitPrism₃`: the axioms.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

namespace SymmetricMonoidalPresentation

namespace Model

open SymmetricMonoidalComputad

attribute [local implicit_reducible] Carrier

variable {P : SymmetricMonoidalPresentation.{u}} {N : SymMonBicat.{w, v, u₁}} {φ : P.Model N}
  {h₁ : Laws₁ φ.ker} {h₂ : Laws₂ h₁} {h₃ : Laws₃ h₂}

/-- Under the kernel of a model, the classes of the symbols `π` are the components of a
modification. -/
theorem laws₄_ker_pentagonator (h₃ : Laws₃ h₂) :
    ∃ π : Pentagonator (tensorAssociator h₃),
      π.app = fun a b c d => symIso h₁ (.pentagonator a b c d) := by
  refine ⟨⟨fun a b c d => symIso h₁ (.pentagonator a b c d), fun f g h k => ?_⟩, rfl⟩
  apply φ.kerVal_injective
  simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom, sentence_tensorHom,
    kerValIso_pentagonSourceNat, kerValIso_pentagonTargetNat]
  exact N.monoidal.pentagonator.naturality (φ.sentence f) (φ.sentence g) (φ.sentence h)
    (φ.sentence k)

/-- Under the kernel of a model, the classes of the symbols `λ` and the mates of the classes of
the symbols `μ`, `ρ` are the components of modifications. -/
theorem laws₄_ker_twoUnitors (h₃ : Laws₃ h₂) :
    ∃ ν : TwoUnitors (tensorUnit h₃),
      ν.leftApp = (fun a b => Iso.symm (symIso h₁ (.leftUnitor₂ a b))) ∧
      ν.middleApp = middleApp h₃ ∧ ν.rightApp = rightApp h₃ := by
  refine ⟨TwoUnitors.ofInverse (fun a b => Iso.symm (symIso h₁ (.leftUnitor₂ a b)))
    (fun f g => ?_) (middleApp h₃) (fun f g => ?_) (rightApp h₃) (fun f g => ?_), rfl, rfl, rfl⟩
  · apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom, sentence_tensorHom,
      kerValIso_tensorNat, kerValIso_pasteNat, kerValIso_lNat, kerValIso_idNat, kerValIso_assocNat,
      sentence_id]
    exact N.monoidal.twoUnitors.left_naturality (φ.sentence f) (φ.sentence g)
  · apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom, sentence_tensorHom,
      kerValIso_tensorNat, kerValIso_pasteNat, kerValIso_lNat, kerValIso_rNat, kerValIso_idNat,
      kerValIso_assocNat, kerValIso_middleApp, sentence_id]
    exact N.monoidal.twoUnitors.middle_naturality (φ.sentence f) (φ.sentence g)
  · apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom, sentence_tensorHom,
      kerValIso_tensorNat, kerValIso_pasteNat, kerValIso_rNat, kerValIso_idNat, kerValIso_assocNat,
      kerValIso_rightApp, sentence_id]
    exact N.monoidal.twoUnitors.right_naturality (φ.sentence f) (φ.sentence g)

/-- Under the kernel of a model, the classes of the symbols `π` satisfy the associahedron
axiom. -/
theorem laws₅_ker_associahedron (h₄ : Laws₄ h₃) : (pentagonator h₄).Associahedron := by
  intro A B C D E
  apply φ.kerVal_injective
  simp only [kerVal_bicategoricalComp, kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight,
    kerVal_hom, kerVal_inv, kerVal_id, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, kerValIso_trans,
    kerValIso_symm, kerValIso_refl, kerValIso_whiskerLeftIso, kerValIso_whiskerRightIso,
    kerValIso_associator, kerValIso_leftUnitor, kerValIso_tensorHomIso, kerValIso_tensorIdIso,
    kerValIso_assocNat, kerValIso_tensorIso3, kerValIso_pentagonator_app, sentence_comp,
    sentence_id, sentence_tensorHom, sentence_assocApp, word_tensorObj]
  have h := N.monoidal.associahedron (φ.word A) (φ.word B) (φ.word C) (φ.word D) (φ.word E)
  simp only [bicategoricalComp, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso] at h
  exact h

/-- Under the kernel of a model, the classes of the symbols `π`, `λ` and the mates of the classes
of the symbols `μ` satisfy the first unit axiom. -/
theorem laws₅_ker_unitPrism₂ (h₄ : Laws₄ h₃) :
    (twoUnitors h₄).UnitPrism₂ (pentagonator h₄) := by
  intro A C D
  apply φ.kerVal_injective
  simp only [kerVal_bicategoricalComp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom,
    kerVal_inv, kerVal_id, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, kerValIso_trans, kerValIso_symm, kerValIso_refl,
    kerValIso_whiskerLeftIso, kerValIso_whiskerRightIso, kerValIso_associator, kerValIso_leftUnitor,
    kerValIso_tensorator, kerValIso_tensorHomIso, kerValIso_tensorIdIso, kerValIso_assocNat,
    kerValIso_twoUnitors_leftApp, kerValIso_twoUnitors_middleApp, kerValIso_pentagonator_app,
    sentence_comp, sentence_id, sentence_tensorHom, sentence_assocApp, sentence_lApp, sentence_rApp,
    word_tensorObj, word_unit]
  have h := N.monoidal.unitPrism₂ (φ.word A) (φ.word C) (φ.word D)
  simp only [bicategoricalComp, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso] at h
  exact h

/-- Under the kernel of a model, the classes of the symbols `π` and the mates of the classes of
the symbols `μ`, `ρ` satisfy the second unit axiom. -/
theorem laws₅_ker_unitPrism₃ (h₄ : Laws₄ h₃) :
    (twoUnitors h₄).UnitPrism₃ (pentagonator h₄) := by
  intro A A' D
  apply φ.kerVal_injective
  simp only [kerVal_bicategoricalComp, kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight,
    kerVal_hom, kerVal_inv, kerVal_id, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, kerValIso_trans,
    kerValIso_symm, kerValIso_refl, kerValIso_whiskerLeftIso, kerValIso_whiskerRightIso,
    kerValIso_associator, kerValIso_leftUnitor, kerValIso_tensorator, kerValIso_tensorHomIso,
    kerValIso_tensorIdIso, kerValIso_assocNat, kerValIso_twoUnitors_middleApp,
    kerValIso_twoUnitors_rightApp, kerValIso_pentagonator_app, sentence_comp, sentence_id,
    sentence_tensorHom, sentence_assocApp, sentence_lApp, sentence_rApp, word_tensorObj, word_unit]
  have h := N.monoidal.unitPrism₃ (φ.word A) (φ.word A') (φ.word D)
  simp only [bicategoricalComp, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso] at h
  exact h

end Model

end SymmetricMonoidalPresentation

end CategoryTheory.Bicategory
