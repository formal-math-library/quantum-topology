/-
The kernel of a model of a symmetric monoidal presentation: the braided, sylleptic and symmetric
parts of its laws.
-/
import Canon.Lemmas.Bicategory.FreeSymmetric.KernelAdjunction

/-!
# The braided, sylleptic and symmetric laws for the kernel of a model

For a model `φ` of a symmetric monoidal presentation in a symmetric monoidal bicategory `N`, the
classes of paragraphs with the same value inherit the braided, sylleptic and symmetric structure
of `N`: every law holds among the classes because the value of a class is injective and the law
holds among the values.

* `SymmetricMonoidalPresentation.Model.laws₃_ker_braid`, `laws₃_ker_idTriangle`: the classes of
  the symbols `β` form an adjoint equivalence, and the formal inverse of an identity symbol is an
  adjoint inverse of the identity (conjuncts of `Laws₃`).
* `SymmetricMonoidalPresentation.Model.laws₄_ker_hex`, `laws₄_ker_syllepsis`: the classes of
  `R`, `S` and the mates of the classes of `σ` are modifications (conjuncts of `Laws₄`).
* `SymmetricMonoidalPresentation.Model.laws₅_ker_shuffleOneThree`, `laws₅_ker_shuffleThreeOne`,
  `laws₅_ker_shuffleTwoTwo`, `laws₅_ker_breen`, `laws₅_ker_compatR`, `laws₅_ker_compatS`,
  `laws₅_ker_symmetric`: the axioms of a braided, a sylleptic and a symmetric monoidal
  bicategory (conjuncts of `Laws₅`).
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

/-- For an isomorphism `θ : 𝟙 ≅ j`, the unit `𝟙 ≅ 𝟙 ≫ j` and the counit `j ≫ 𝟙 ≅ 𝟙` that it
induces satisfy the triangle identity: `j` is an adjoint inverse of the identity. -/
theorem leftZigzagIso_of_iso_id {B : Type*} [Bicategory B] {a : B} {j : a ⟶ a} (θ : 𝟙 a ≅ j) :
    leftZigzagIso (θ ≪≫ (λ_ j).symm) (ρ_ j ≪≫ θ.symm) = λ_ (𝟙 a) ≪≫ (ρ_ (𝟙 a)).symm := by
  refine Iso.ext ?_
  have h₁ : (λ_ j).inv ▷ 𝟙 a ≫ (α_ (𝟙 a) j (𝟙 a)).hom = (λ_ (j ≫ 𝟙 a)).inv :=
    (leftUnitor_comp_inv j (𝟙 a)).symm
  have h₂ : (λ_ (j ≫ 𝟙 a)).inv ≫ 𝟙 a ◁ (ρ_ j).hom = (ρ_ j).hom ≫ (λ_ j).inv :=
    (leftUnitor_inv_naturality (ρ_ j).hom).symm
  have h₃ : (λ_ j).inv ≫ 𝟙 a ◁ θ.inv = θ.inv ≫ (λ_ (𝟙 a)).inv :=
    (leftUnitor_inv_naturality θ.inv).symm
  have h₄ : θ.hom ▷ 𝟙 a ≫ (ρ_ j).hom = (ρ_ (𝟙 a)).hom ≫ θ.hom := rightUnitor_naturality θ.hom
  calc (leftZigzagIso (θ ≪≫ (λ_ j).symm) (ρ_ j ≪≫ θ.symm)).hom
      = θ.hom ▷ 𝟙 a ≫ ((λ_ j).inv ▷ 𝟙 a ≫ (α_ (𝟙 a) j (𝟙 a)).hom) ≫ 𝟙 a ◁ (ρ_ j).hom ≫
          𝟙 a ◁ θ.inv := by
        simp [leftZigzag, bicategoricalComp]
    _ = (θ.hom ▷ 𝟙 a ≫ (ρ_ j).hom) ≫ (λ_ j).inv ≫ 𝟙 a ◁ θ.inv := by
        rw [h₁, reassoc_of% h₂, Category.assoc]
    _ = (λ_ (𝟙 a) ≪≫ (ρ_ (𝟙 a)).symm).hom := by
        rw [h₄, h₃, Category.assoc, Iso.hom_inv_id_assoc, Iso.trans_hom, Iso.symm_hom,
          unitors_equal, unitors_inv_equal]

namespace SymmetricMonoidalPresentation

namespace Model

open SymmetricMonoidalComputad

attribute [local implicit_reducible] Cells Carrier

variable {P : SymmetricMonoidalPresentation.{u}} {N : SymMonBicat.{w, v, u₁}} {φ : P.Model N}
  {h₁ : Laws₁ φ.ker}

section Swap

variable {h₂ : Laws₂ h₁} {X Y Z : Carrier φ.ker h₁ × Carrier φ.ker h₁}

/-- The values of a pair of words. -/
abbrev wordPair (φ : P.Model N) {h₁ : Laws₁ φ.ker} (X : Carrier φ.ker h₁ × Carrier φ.ker h₁) :
    N.carrier × N.carrier :=
  (φ.word X.1, φ.word X.2)

/-- The values of a pair of sentences. -/
abbrev sentencePair (φ : P.Model N) {h₁ : Laws₁ φ.ker}
    {X Y : Carrier φ.ker h₁ × Carrier φ.ker h₁} (f : X ⟶ Y) : φ.wordPair X ⟶ φ.wordPair Y :=
  φ.sentence f.1 ×ₘ φ.sentence f.2

/-- The values of a pair of classes of paragraphs. -/
abbrev kerValPair (φ : P.Model N) {h₁ : Laws₁ φ.ker}
    {X Y : Carrier φ.ker h₁ × Carrier φ.ker h₁} {f g : X ⟶ Y} (η : f ⟶ g) :
    φ.sentencePair f ⟶ φ.sentencePair g :=
  φ.kerVal η.1 ×ₘ φ.kerVal η.2

/-- The value of a tensor product of 2-cells taken in the opposite order. -/
theorem kerVal_swap_tensor_map₂ {f g : X ⟶ Y} (η : f ⟶ g) :
    φ.kerVal (((Prod.swap (Carrier φ.ker h₁) (Carrier φ.ker h₁)).toPseudofunctor.comp
      (tensor h₂)).map₂ η) = tensorMap₂ N.monoidal.tensor (φ.kerVal η.2) (φ.kerVal η.1) :=
  φ.kerVal_tensor h₁.fst η.2 η.1

end Swap

/-- The classes of the symbols `β`, with their formal inverses, units, counits and the classes
of the symbols `β_{f,g}`, form an adjoint equivalence in the kernel of a model. -/
theorem laws₃_ker_braid (h₂ : Laws₂ h₁) :
    SymbolEquivLaws (F := tensor h₂)
      (K := (Prod.swap (Carrier φ.ker h₁) (Carrier φ.ker h₁)).toPseudofunctor.comp (tensor h₂))
      (fun X => BinaryWord₁.Symbol.braid X.1 X.2)
      (fun _ _ f => Iso.symm (symIso h₁ (BinaryWord₂.Symbol.braidNat f.1 f.2))) := by
  have hN := N.symmetric.braiding.adjointEquivalenceLaws
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a b f g η
    apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom, kerValIso_symm,
      kerVal_tensor_map₂, kerVal_swap_tensor_map₂]
    exact hN.1.1 (φ.kerValPair η)
  · intro a
    apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom, kerVal_inv,
      kerValIso_symm, kerValIso_leftUnitor, kerValIso_rightUnitor]
    exact hN.1.2.1 (φ.wordPair a)
  · intro a b c f g
    apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom, kerVal_inv,
      kerValIso_symm, kerValIso_associator]
    exact hN.1.2.2 (φ.sentencePair f) (φ.sentencePair g)
  · intro a b f g η
    apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom, kerValIso_mateNat,
      kerVal_tensor_map₂, kerVal_swap_tensor_map₂]
    have key := hN.2.1.1 (φ.kerValPair η)
    simp only [Equivalence.inv_naturality_eq_mateNatIso] at key
    exact key
  · intro a
    apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom, kerVal_inv,
      kerValIso_mateNat, kerValIso_leftUnitor, kerValIso_rightUnitor]
    have key := hN.2.1.2.1 (φ.wordPair a)
    simp only [Equivalence.inv_naturality_eq_mateNatIso] at key
    exact key
  · intro a b c f g
    apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom, kerVal_inv,
      kerValIso_mateNat, kerValIso_associator]
    have key := hN.2.1.2.2 (φ.sentencePair f) (φ.sentencePair g)
    simp only [Equivalence.inv_naturality_eq_mateNatIso] at key
    exact key
  · intro a b f
    apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom, kerValIso_mateNat,
      kerValIso_pasteNat, kerValIso_idNat]
    have key := hN.2.2.1 (φ.sentencePair f)
    simp only [Equivalence.inv_naturality_eq_mateNatIso] at key
    exact key
  · intro a b f
    apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom, kerValIso_mateNat,
      kerValIso_pasteNat, kerValIso_idNat]
    have key := hN.2.2.2.1 (φ.sentencePair f)
    simp only [Equivalence.inv_naturality_eq_mateNatIso] at key
    exact key
  · intro a
    apply φ.kerValIso_injective
    simp only [kerValIso_leftZigzagIso, kerValIso_trans, kerValIso_symm, kerValIso_leftUnitor,
      kerValIso_rightUnitor]
    exact hN.2.2.2.2 (φ.wordPair a)

/-- In the kernel of a model, the formal inverse of an identity symbol, with the classes of its
unit and counit symbols, is an adjoint inverse of the identity. -/
theorem laws₃_ker_idTriangle (a : Carrier φ.ker h₁) :
    leftZigzagIso (symIso h₁ (.unit (.id a))) (symIso h₁ (.counit (.id a))) =
      λ_ (𝟙 a) ≪≫ (ρ_ (𝟙 a)).symm := by
  apply φ.kerValIso_injective
  simp only [kerValIso_leftZigzagIso, kerValIso_trans, kerValIso_symm, kerValIso_leftUnitor,
    kerValIso_rightUnitor]
  exact leftZigzagIso_of_iso_id (Iso.refl (𝟙 (φ.word a)))

section Braiding

variable {h₂ : Laws₂ h₁} {h₃ : Laws₃ h₂} {A B A' B' : Carrier φ.ker h₁}

/-- The value of the braiding 1-cell. -/
@[simp]
theorem sentence_bApp (A B : Carrier φ.ker h₁) :
    φ.sentence ((braiding h₃).bApp A B) = N.symmetric.braiding.bApp (φ.word A) (φ.word B) :=
  rfl

/-- The value of the inverse braiding 1-cell. -/
@[simp]
theorem sentence_bInvApp (A B : Carrier φ.ker h₁) :
    φ.sentence ((braiding h₃).bInvApp A B) = N.symmetric.braiding.bInvApp (φ.word A) (φ.word B) :=
  rfl

/-- The value of the naturality cell of the braiding. -/
@[simp]
theorem kerValIso_bNat (f : A ⟶ A') (g : B ⟶ B') :
    φ.kerValIso ((braiding h₃).bNat f g) =
      N.symmetric.braiding.bNat (φ.sentence f) (φ.sentence g) :=
  rfl

/-- The value of the counit of the braiding. -/
@[simp]
theorem kerValIso_bCounitIso (A B : Carrier φ.ker h₁) :
    φ.kerValIso ((braiding h₃).bCounitIso A B) =
      N.symmetric.braiding.bCounitIso (φ.word A) (φ.word B) :=
  rfl

/-- The value of the naturality cell of the inverse braiding. -/
@[simp]
theorem kerValIso_bInvNat (f : A ⟶ A') (g : B ⟶ B') :
    φ.kerValIso ((braiding h₃).bInvNat f g) =
      N.symmetric.braiding.bInvNat (φ.sentence f) (φ.sentence g) := by
  refine Eq.trans ?_ (Equivalence.inv_naturality_eq_mateNatIso N.symmetric.braiding
    (φ.sentencePair (f ×ₘ g : (A, B) ⟶ (A', B')))).symm
  exact kerValIso_mateNat _ _ _ _

/-- The value of the component of the syllepsis. -/
@[simp]
theorem kerValIso_syllepsisApp (A B : Carrier φ.ker h₁) :
    φ.kerValIso (syllepsisApp h₃ A B) = N.symmetric.syllepsis.app (φ.word A) (φ.word B) :=
  (kerValIso_isoOfRightInverse _ _).trans
    (N.isoOfRightInverse_fullTwistIso (φ.word A) (φ.word B))

end Braiding

section Modifications

variable {h₂ : Laws₂ h₁}

/-- The classes of the symbols `R` and `S` are the components of hexagonators in the kernel of a
model. -/
theorem laws₄_ker_hex (h₃ : Laws₃ h₂) :
    ∃ H : Hexagonators (braiding h₃), H.hexR = (fun a b c => symIso h₁ (.hexR a b c)) ∧
      H.hexS = fun a b c => symIso h₁ (.hexS a b c) := by
  refine ⟨⟨fun a b c => symIso h₁ (.hexR a b c), ?_, fun a b c => symIso h₁ (.hexS a b c), ?_⟩,
    rfl, rfl⟩
  · intro A B C A' B' C' f g h
    apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom, kerValIso_pasteNat,
      kerValIso_tensorNat, kerValIso_idNat, kerValIso_bNat, kerValIso_assocNat]
    exact N.symmetric.hexagonators.hexR_naturality (φ.sentence f) (φ.sentence g) (φ.sentence h)
  · intro A B C A' B' C' f g h
    apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom, kerValIso_pasteNat,
      kerValIso_tensorNat, kerValIso_idNat, kerValIso_bNat, kerValIso_assocInvNat]
    exact N.symmetric.hexagonators.hexS_naturality (φ.sentence f) (φ.sentence g) (φ.sentence h)

/-- The mates of the classes of the symbols `σ` are the components of a syllepsis in the kernel
of a model. -/
theorem laws₄_ker_syllepsis (h₃ : Laws₃ h₂) :
    ∃ σ : Syllepsis (braiding h₃), σ.app = syllepsisApp h₃ := by
  refine ⟨⟨syllepsisApp h₃, ?_⟩, rfl⟩
  intro A B A' B' f g
  apply φ.kerVal_injective
  simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom,
    kerValIso_syllepsisApp, kerValIso_bNat, kerValIso_bInvNat]
  exact N.symmetric.syllepsis.naturality (φ.sentence f) (φ.sentence g)

end Modifications

section Symmetric

variable {h₂ : Laws₂ h₁} {h₃ : Laws₃ h₂} {h₄ : Laws₄ h₃}

/-- The value of the adjunction between the braiding and its inverse. -/
@[simp]
theorem kerValAdj_bAdjunction (A B : Carrier φ.ker h₁) :
    φ.kerValAdj ((braiding h₃).bAdjunction A B) =
      N.symmetric.braiding.bAdjunction (φ.word A) (φ.word B) :=
  Adjunction.ext rfl rfl

/-- The value of the hexagonator `R`. -/
@[simp]
theorem kerValIso_hexR (A B C : Carrier φ.ker h₁) :
    φ.kerValIso ((hexagonators h₄).hexR A B C) =
      N.symmetric.hexagonators.hexR (φ.word A) (φ.word B) (φ.word C) :=
  rfl

/-- The value of the hexagonator `S`. -/
@[simp]
theorem kerValIso_hexS (A B C : Carrier φ.ker h₁) :
    φ.kerValIso ((hexagonators h₄).hexS A B C) =
      N.symmetric.hexagonators.hexS (φ.word A) (φ.word B) (φ.word C) :=
  rfl

/-- The value of the syllepsis. -/
@[simp]
theorem kerValIso_syllepsis_app (A B : Carrier φ.ker h₁) :
    φ.kerValIso ((syllepsis h₄).app A B) = N.symmetric.syllepsis.app (φ.word A) (φ.word B) :=
  kerValIso_syllepsisApp A B

/-- The value of the conjugate of the hexagonator `R`. -/
@[simp]
theorem kerValIso_hexRConj (A B C : Carrier φ.ker h₁) :
    φ.kerValIso ((hexagonators h₄).hexRConj A B C) =
      N.symmetric.hexagonators.hexRConj (φ.word A) (φ.word B) (φ.word C) := by
  simp only [Hexagonators.hexRConj, kerValIso_conjugateIsoEquiv, kerValAdj_comp,
    kerValAdj_tensorAdjunction, kerValAdj_assocAdjunction, kerValAdj_bAdjunction, kerValAdj_id,
    kerValIso_hexR]
  rfl

/-- The value of the conjugate of the hexagonator `S`. -/
@[simp]
theorem kerValIso_hexSConj (A B C : Carrier φ.ker h₁) :
    φ.kerValIso ((hexagonators h₄).hexSConj A B C) =
      N.symmetric.hexagonators.hexSConj (φ.word A) (φ.word B) (φ.word C) := by
  simp only [Hexagonators.hexSConj, kerValIso_conjugateIsoEquiv, kerValAdj_comp,
    kerValAdj_tensorAdjunction, kerValAdj_assocInvAdjunction, kerValAdj_bAdjunction, kerValAdj_id,
    kerValIso_hexS]
  rfl

/-- The hexagonators of the kernel of a model satisfy the first shuffle axiom. -/
theorem laws₅_ker_shuffleOneThree (h₄ : Laws₄ h₃) :
    (hexagonators h₄).ShuffleOneThree (pentagonator h₄) := by
  intro A B C D
  apply φ.kerVal_injective
  simp only [Hexagonators.shuffleOneThreeA, Hexagonators.shuffleOneThreeB, bicategoricalComp,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, kerVal_comp, kerVal_id, kerVal_whiskerLeft,
    kerVal_whiskerRight, kerVal_hom, kerVal_inv, kerValIso_trans, kerValIso_symm, kerValIso_refl,
    kerValIso_whiskerLeftIso, kerValIso_whiskerRightIso, kerValIso_associator, kerValIso_hexR,
    kerValIso_pentagonator_app, kerValIso_bNat, kerValIso_assocNat, kerValIso_tensorHomIso,
    kerValIso_tensorIdIso, TensorAssociator.tensorRightIso3, TensorAssociator.tensorLeftIso3,
    kerValIso_tensorator]
  simp only [sentence_comp, sentence_id, sentence_tensorHom, sentence_assocApp, sentence_bApp,
    word_tensorObj]
  exact N.symmetric.shuffleOneThree (φ.word A) (φ.word B) (φ.word C) (φ.word D)

/-- The hexagonators of the kernel of a model satisfy the second shuffle axiom. -/
theorem laws₅_ker_shuffleThreeOne (h₄ : Laws₄ h₃) :
    (hexagonators h₄).ShuffleThreeOne (pentagonator h₄) := by
  intro A B C D
  apply φ.kerVal_injective
  simp only [Hexagonators.shuffleThreeOneA, Hexagonators.shuffleThreeOneB, bicategoricalComp,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, kerVal_comp, kerVal_id, kerVal_whiskerLeft,
    kerVal_whiskerRight, kerVal_hom, kerVal_inv, kerValIso_trans, kerValIso_symm, kerValIso_refl,
    kerValIso_whiskerLeftIso, kerValIso_whiskerRightIso, kerValIso_associator, kerValIso_hexS,
    kerValIso_conjApp, kerValIso_bNat, kerValIso_assocInvNat, kerValIso_tensorHomIso,
    kerValIso_tensorIdIso, TensorAssociator.tensorRightIso3, TensorAssociator.tensorLeftIso3,
    kerValIso_tensorator]
  simp only [sentence_comp, sentence_id, sentence_tensorHom, sentence_assocInvApp, sentence_bApp,
    word_tensorObj]
  exact N.symmetric.shuffleThreeOne (φ.word A) (φ.word B) (φ.word C) (φ.word D)

/-- The hexagonators of the kernel of a model satisfy the third shuffle axiom. -/
theorem laws₅_ker_shuffleTwoTwo (h₄ : Laws₄ h₃) :
    (hexagonators h₄).ShuffleTwoTwo (pentagonator h₄) := by
  intro A B C D
  apply φ.kerVal_injective
  simp only [Hexagonators.shuffleTwoTwoA, Hexagonators.shuffleTwoTwoB, Pentagonator.leftMate,
    Pentagonator.rightMate, bicategoricalComp, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso, kerVal_comp, kerVal_id,
    kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom, kerVal_inv, kerValIso_trans,
    kerValIso_symm, kerValIso_refl, kerValIso_whiskerLeftIso, kerValIso_whiskerRightIso,
    kerValIso_associator, kerValIso_leftUnitor, kerValIso_rightUnitor, kerValIso_hexR,
    kerValIso_hexS, kerValIso_pentagonator_app, kerValIso_conjApp, kerValIso_assocNat,
    kerValIso_assocInvNat, kerValIso_assocUnitIso, kerValIso_assocCounitIso, kerValIso_tensorHomIso,
    kerValIso_tensorIdIso, TensorAssociator.tensorRightIso3, TensorAssociator.tensorLeftIso3,
    TensorAssociator.whiskerTensorRight, TensorAssociator.whiskerTensorLeft,
    TensorAssociator.tensorInterchange, kerValIso_tensorator]
  simp only [sentence_comp, sentence_id, sentence_tensorHom, sentence_assocApp,
    sentence_assocInvApp, sentence_bApp, word_tensorObj]
  exact N.symmetric.shuffleTwoTwo (φ.word A) (φ.word B) (φ.word C) (φ.word D)

/-- The hexagonators of the kernel of a model satisfy the axiom of the Breen polytope. -/
theorem laws₅_ker_breen (h₄ : Laws₄ h₃) : (hexagonators h₄).BreenPolytope := by
  intro A B C
  apply φ.kerVal_injective
  simp only [Hexagonators.breenA, Hexagonators.breenB, Hexagonators.hexR₁, bicategoricalComp,
    bicategoricalIsoComp, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.left_iso,
    BicategoricalCoherence.left'_iso, kerVal_comp, kerVal_id, kerVal_whiskerLeft,
    kerVal_whiskerRight, kerVal_hom, kerVal_inv, kerValIso_trans, kerValIso_symm, kerValIso_refl,
    kerValIso_whiskerLeftIso, kerValIso_whiskerRightIso, kerValIso_associator, kerValIso_leftUnitor,
    kerValIso_rightUnitor, kerValIso_hexR, kerValIso_hexS, kerValIso_bNat, kerValIso_assocUnitIso,
    kerValIso_assocCounitIso]
  simp only [sentence_comp, sentence_id, sentence_tensorHom, sentence_assocApp,
    sentence_assocInvApp, sentence_bApp, word_tensorObj]
  exact N.symmetric.breenPolytope (φ.word A) (φ.word B) (φ.word C)

/-- The syllepsis of the kernel of a model is compatible with the hexagonator `R`. -/
theorem laws₅_ker_compatR (h₄ : Laws₄ h₃) : (syllepsis h₄).CompatR (hexagonators h₄) := by
  intro A B C
  apply φ.kerVal_injective
  simp only [Syllepsis.compatRSide, bicategoricalComp, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerRight_iso, kerVal_comp, kerVal_id, kerVal_whiskerLeft,
    kerVal_whiskerRight, kerVal_hom, kerVal_inv, kerValIso_trans, kerValIso_symm, kerValIso_refl,
    kerValIso_whiskerRightIso, kerValIso_associator, kerValIso_hexR, kerValIso_hexSConj,
    kerValIso_syllepsis_app, kerValIso_tensorHomIso]
  simp only [sentence_comp, sentence_id, sentence_tensorHom, sentence_assocApp, sentence_bApp,
    sentence_bInvApp, word_tensorObj]
  exact N.symmetric.compatR (φ.word A) (φ.word B) (φ.word C)

/-- The syllepsis of the kernel of a model is compatible with the hexagonator `S`. -/
theorem laws₅_ker_compatS (h₄ : Laws₄ h₃) : (syllepsis h₄).CompatS (hexagonators h₄) := by
  intro A B C
  apply φ.kerVal_injective
  simp only [Syllepsis.compatSSide, bicategoricalComp, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerRight_iso, kerVal_comp, kerVal_id, kerVal_whiskerLeft,
    kerVal_whiskerRight, kerVal_hom, kerVal_inv, kerValIso_trans, kerValIso_symm, kerValIso_refl,
    kerValIso_whiskerRightIso, kerValIso_associator, kerValIso_hexS, kerValIso_hexRConj,
    kerValIso_syllepsis_app, kerValIso_tensorHomIso]
  simp only [sentence_comp, sentence_id, sentence_tensorHom, sentence_assocInvApp, sentence_bApp,
    sentence_bInvApp, word_tensorObj]
  exact N.symmetric.compatS (φ.word A) (φ.word B) (φ.word C)

/-- The syllepsis of the kernel of a model is symmetric. -/
theorem laws₅_ker_symmetric (h₄ : Laws₄ h₃) : (syllepsis h₄).Symmetric := by
  intro A B
  apply φ.kerVal_injective
  simp only [kerVal_leftZigzag, Syllepsis.fullTwistIso, kerVal_comp, kerVal_hom, kerVal_inv,
    kerValIso_trans, kerValIso_whiskerRightIso, kerValIso_leftUnitor, kerValIso_rightUnitor,
    kerValIso_syllepsis_app, kerValIso_bCounitIso]
  simp only [sentence_comp, sentence_id, sentence_bApp, sentence_bInvApp, word_tensorObj]
  exact N.symmetric.symmetric (φ.word A) (φ.word B)

end Symmetric

end Model

end SymmetricMonoidalPresentation

end CategoryTheory.Bicategory
