/-
The kernel of a model of a symmetric monoidal presentation: the classes of the associator and
unitor symbols are adjoint equivalences.
-/
import Canon.Lemmas.Bicategory.FreeSymmetric.Kernel

/-!
# The third layer of laws for the kernel of a model
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

section

variable {M : Type*} [Bicategory M] (T : M × M ⥤ᵖ M)

/-- The comparison cell of `- ⊗ (- ⊗ -)` at composites is that of `⊗ ∘ (1 × ⊗)` at the
reassociated 1-cells. -/
theorem tensorRightAssoc_mapComp {X Y Z : (M × M) × M} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (tensorRightAssoc T).mapComp f g =
      (((Pseudofunctor.id M).prod T).comp T).mapComp (f.1.1 ×ₘ (f.1.2 ×ₘ f.2))
        (g.1.1 ×ₘ (g.1.2 ×ₘ g.2)) := by
  have h : ((Prod.reassoc M M M).mapComp f g).hom = 𝟙 _ :=
    congrArg Iso.hom (((Prod.reassoc M M M).mapComp_eq_eqToIso f g).trans (eqToIso_refl _))
  refine Iso.ext ?_
  change (((Pseudofunctor.id M).prod T).comp T).map₂ ((Prod.reassoc M M M).mapComp f g).hom ≫
    _ = _
  rw [h]
  erw [PrelaxFunctor.map₂_id, Category.id_comp]
  rfl

/-- The comparison cell of `- ⊗ (- ⊗ -)` at identities is that of `⊗ ∘ (1 × ⊗)` at the
reassociated object. -/
theorem tensorRightAssoc_mapId (X : (M × M) × M) :
    (tensorRightAssoc T).mapId X =
      (((Pseudofunctor.id M).prod T).comp T).mapId (X.1.1, (X.1.2, X.2)) := by
  have h : ((Prod.reassoc M M M).mapId X).hom = 𝟙 _ :=
    congrArg Iso.hom (((Prod.reassoc M M M).mapId_eq_eqToIso X).trans (eqToIso_refl _))
  refine Iso.ext ?_
  change (((Pseudofunctor.id M).prod T).comp T).map₂ ((Prod.reassoc M M M).mapId X).hom ≫
    _ = _
  rw [h]
  erw [PrelaxFunctor.map₂_id, Category.id_comp]
  rfl

end

namespace SymmetricMonoidalPresentation

namespace Model

open SymmetricMonoidalComputad

attribute [local implicit_reducible] Carrier

variable {P : SymmetricMonoidalPresentation.{u}} {N : SymMonBicat.{w, v, u₁}} {φ : P.Model N}
  {h₁ : Laws₁ φ.ker} {h₂ : Laws₂ h₁}

section Triple

variable {X Y Z : (Carrier φ.ker h₁ × Carrier φ.ker h₁) × Carrier φ.ker h₁}

/-- The values of a triple of words. -/
abbrev word₃ (φ : P.Model N) {h₁ : Laws₁ φ.ker}
    (X : (Carrier φ.ker h₁ × Carrier φ.ker h₁) × Carrier φ.ker h₁) :
    (N.carrier × N.carrier) × N.carrier :=
  ((φ.word X.1.1, φ.word X.1.2), φ.word X.2)

/-- The values of a triple of sentences. -/
abbrev sentence₃ (φ : P.Model N) {h₁ : Laws₁ φ.ker}
    {X Y : (Carrier φ.ker h₁ × Carrier φ.ker h₁) × Carrier φ.ker h₁} (f : X ⟶ Y) :
    φ.word₃ X ⟶ φ.word₃ Y :=
  (φ.sentence f.1.1 ×ₘ φ.sentence f.1.2) ×ₘ φ.sentence f.2

/-- The values of a triple of classes of paragraphs. -/
abbrev kerVal₃ (φ : P.Model N) {h₁ : Laws₁ φ.ker}
    {X Y : (Carrier φ.ker h₁ × Carrier φ.ker h₁) × Carrier φ.ker h₁} {f g : X ⟶ Y} (η : f ⟶ g) :
    φ.sentence₃ f ⟶ φ.sentence₃ g :=
  (φ.kerVal η.1.1 ×ₘ φ.kerVal η.1.2) ×ₘ φ.kerVal η.2

/-- The value of `(f ⊗ g) ⊗ h`. -/
@[simp]
theorem sentence_tensorLeftAssoc_map (f : X ⟶ Y) :
    φ.sentence ((tensorLeftAssoc (tensor h₂)).map f) =
      (tensorLeftAssoc N.monoidal.tensor).map (φ.sentence₃ f) :=
  rfl

/-- The value of `f ⊗ (g ⊗ h)`. -/
@[simp]
theorem sentence_tensorRightAssoc_map (f : X ⟶ Y) :
    φ.sentence ((tensorRightAssoc (tensor h₂)).map f) =
      (tensorRightAssoc N.monoidal.tensor).map (φ.sentence₃ f) :=
  rfl

/-- The value of `(η ⊗ θ) ⊗ ζ`. -/
@[simp]
theorem kerVal_tensorLeftAssoc_map₂ {f g : X ⟶ Y} (η : f ⟶ g) :
    φ.kerVal ((tensorLeftAssoc (tensor h₂)).map₂ η) =
      (tensorLeftAssoc N.monoidal.tensor).map₂ (φ.kerVal₃ η) := by
  obtain ⟨⟨⟨p⟩, ⟨q⟩⟩, ⟨r⟩⟩ := η
  rfl

/-- The value of `η ⊗ (θ ⊗ ζ)`. -/
@[simp]
theorem kerVal_tensorRightAssoc_map₂ {f g : X ⟶ Y} (η : f ⟶ g) :
    φ.kerVal ((tensorRightAssoc (tensor h₂)).map₂ η) =
      (tensorRightAssoc N.monoidal.tensor).map₂ (φ.kerVal₃ η) := by
  obtain ⟨⟨⟨p⟩, ⟨q⟩⟩, ⟨r⟩⟩ := η
  rfl

/-- The value of the comparison cell of `(- ⊗ -) ⊗ -` at identities. -/
@[simp]
theorem kerValIso_tensorLeftAssoc_mapId
    (X : (Carrier φ.ker h₁ × Carrier φ.ker h₁) × Carrier φ.ker h₁) :
    φ.kerValIso ((tensorLeftAssoc (tensor h₂)).mapId X) =
      (tensorLeftAssoc N.monoidal.tensor).mapId (φ.word₃ X) :=
  Iso.ext rfl

/-- The value of the comparison cell of `- ⊗ (- ⊗ -)` at identities. -/
@[simp]
theorem kerValIso_tensorRightAssoc_mapId
    (X : (Carrier φ.ker h₁ × Carrier φ.ker h₁) × Carrier φ.ker h₁) :
    φ.kerValIso ((tensorRightAssoc (tensor h₂)).mapId X) =
      (tensorRightAssoc N.monoidal.tensor).mapId (φ.word₃ X) := by
  rw [tensorRightAssoc_mapId, tensorRightAssoc_mapId]
  exact Iso.ext rfl

/-- The value of the comparison cell of `(- ⊗ -) ⊗ -` at composites. -/
@[simp]
theorem kerValIso_tensorLeftAssoc_mapComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    φ.kerValIso ((tensorLeftAssoc (tensor h₂)).mapComp f g) =
      (tensorLeftAssoc N.monoidal.tensor).mapComp (φ.sentence₃ f) (φ.sentence₃ g) :=
  Iso.ext rfl

/-- The value of the comparison cell of `- ⊗ (- ⊗ -)` at composites. -/
@[simp]
theorem kerValIso_tensorRightAssoc_mapComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    φ.kerValIso ((tensorRightAssoc (tensor h₂)).mapComp f g) =
      (tensorRightAssoc N.monoidal.tensor).mapComp (φ.sentence₃ f) (φ.sentence₃ g) := by
  rw [tensorRightAssoc_mapComp, tensorRightAssoc_mapComp]
  exact Iso.ext rfl

end Triple

section Associator

variable {X Y Z : (Carrier φ.ker h₁ × Carrier φ.ker h₁) × Carrier φ.ker h₁}

set_option maxHeartbeats 6400000 in
/-- The classes of the symbols `α`, with their formal inverses, units, counits and the classes
of the symbols `α_{f,g,h}`, form an adjoint equivalence in the kernel of a model. -/
theorem laws₃_ker_assoc (h₂ : Laws₂ h₁) :
    SymbolEquivLaws (F := tensorLeftAssoc (tensor h₂)) (K := tensorRightAssoc (tensor h₂))
      (fun X => BinaryWord₁.Symbol.assoc X.1.1 X.1.2 X.2)
      (fun _ _ f => Iso.symm (symIso h₁ (BinaryWord₂.Symbol.assocNat f.1.1 f.1.2 f.2))) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro X Y f g η
    apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom,
      kerVal_tensorLeftAssoc_map₂, kerVal_tensorRightAssoc_map₂]
    exact N.monoidal.associator.hom.naturality_naturality (φ.kerVal₃ η)
  · intro X
    apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom, kerVal_inv,
      kerValIso_leftUnitor, kerValIso_rightUnitor, kerValIso_tensorLeftAssoc_mapId,
      kerValIso_tensorRightAssoc_mapId]
    exact N.monoidal.associator.hom.naturality_id (φ.word₃ X)
  · intro X Y Z f g
    apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom, kerVal_inv,
      kerValIso_associator, kerValIso_tensorLeftAssoc_mapComp,
      kerValIso_tensorRightAssoc_mapComp]
    exact N.monoidal.associator.hom.naturality_comp (φ.sentence₃ f) (φ.sentence₃ g)
  · intro X Y f g η
    apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom,
      kerVal_tensorLeftAssoc_map₂, kerVal_tensorRightAssoc_map₂, kerValIso_mateNat]
    have h := N.monoidal.associator.inv.naturality_naturality (φ.kerVal₃ η)
    simp only [Equivalence.inv_naturality_eq_mateNatIso] at h
    exact h
  · intro X
    apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom, kerVal_inv,
      kerValIso_leftUnitor, kerValIso_rightUnitor, kerValIso_tensorLeftAssoc_mapId,
      kerValIso_tensorRightAssoc_mapId, kerValIso_mateNat]
    have h := N.monoidal.associator.inv.naturality_id (φ.word₃ X)
    simp only [Equivalence.inv_naturality_eq_mateNatIso] at h
    exact h
  · intro X Y Z f g
    apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom, kerVal_inv,
      kerValIso_associator, kerValIso_tensorLeftAssoc_mapComp,
      kerValIso_tensorRightAssoc_mapComp, kerValIso_mateNat]
    have h := N.monoidal.associator.inv.naturality_comp (φ.sentence₃ f) (φ.sentence₃ g)
    simp only [Equivalence.inv_naturality_eq_mateNatIso] at h
    exact h
  · intro X Y f
    apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom,
      kerValIso_pasteNat, kerValIso_idNat, kerValIso_mateNat]
    have h := N.monoidal.associator.adjointEquivalenceLaws.2.2.1 (φ.sentence₃ f)
    simp only [Equivalence.inv_naturality_eq_mateNatIso] at h
    exact h
  · intro X Y f
    apply φ.kerVal_injective
    simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom,
      kerValIso_pasteNat, kerValIso_idNat, kerValIso_mateNat]
    have h := N.monoidal.associator.adjointEquivalenceLaws.2.2.2.1 (φ.sentence₃ f)
    simp only [Equivalence.inv_naturality_eq_mateNatIso] at h
    exact h
  · intro X
    apply φ.kerValIso_injective
    simp only [kerValIso_leftZigzagIso, kerValIso_trans, kerValIso_symm, kerValIso_leftUnitor,
      kerValIso_rightUnitor]
    exact N.monoidal.associator.adjointEquivalenceLaws.2.2.2.2 (φ.word₃ X)

end Associator

end Model

end SymmetricMonoidalPresentation

end CategoryTheory.Bicategory
