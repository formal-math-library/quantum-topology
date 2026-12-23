/-
The kernel of a model of a symmetric monoidal presentation: the values of adjunctions and of
conjugates in the bicategory of classes.
-/
import Canon.Lemmas.Bicategory.FreeSymmetric.KernelStructure

/-!
# Values of adjunctions in the bicategory of classes

Let `φ` be a model of a symmetric monoidal presentation in a symmetric monoidal bicategory `N`.
An adjunction between classes of sentences under the kernel of `φ` has a value, an adjunction
between the values of the sentences in `N`, and taking values commutes with the composition of
adjunctions, with conjugation of 2-cells along adjunctions, with the tensor product of
adjunctions and with the adjunctions carried by the associator.

## Main definitions and results

* `SymmetricMonoidalPresentation.Model.kerValAdj`: the value of an adjunction.
* `SymmetricMonoidalPresentation.Model.kerValIso_conjugateIsoEquiv`: the value of a conjugate.
* `SymmetricMonoidalPresentation.Model.kerValIso_conjApp`,
  `SymmetricMonoidalPresentation.Model.kerVal_leftMate`,
  `SymmetricMonoidalPresentation.Model.kerVal_rightMate`: the values of the mates of the
  pentagonator.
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

section Adjunction

variable {a b c d : Carrier φ.ker h₁}

/-- The value of a left zigzag. -/
@[simp]
theorem kerVal_leftZigzag {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    φ.kerVal (leftZigzag η ε) = leftZigzag (φ.kerVal η) (φ.kerVal ε) := by
  simp only [leftZigzag, bicategoricalComp, kerVal_comp, kerVal_hom, kerVal_whiskerLeft,
    kerVal_whiskerRight, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, kerValIso_trans, kerValIso_refl, kerValIso_whiskerRightIso,
    kerValIso_associator, sentence_comp, sentence_id]

/-- The value of a right zigzag. -/
@[simp]
theorem kerVal_rightZigzag {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    φ.kerVal (rightZigzag η ε) = rightZigzag (φ.kerVal η) (φ.kerVal ε) := by
  simp only [rightZigzag, bicategoricalComp, kerVal_comp, kerVal_hom, kerVal_whiskerLeft,
    kerVal_whiskerRight, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, kerValIso_trans, kerValIso_symm, kerValIso_refl,
    kerValIso_whiskerRightIso, kerValIso_associator, sentence_comp, sentence_id]

/-- The value of an adjunction between classes of sentences: the adjunction between the values
of the sentences whose unit and counit are the values of the unit and of the counit. -/
def kerValAdj (φ : P.Model N) {h₁ : Laws₁ φ.ker} {a b : Carrier φ.ker h₁} {f : a ⟶ b}
    {g : b ⟶ a} (adj : f ⊣ g) : φ.sentence f ⊣ φ.sentence g where
  unit := φ.kerVal adj.unit
  counit := φ.kerVal adj.counit
  left_triangle := (kerVal_leftZigzag _ _).symm.trans ((congrArg φ.kerVal adj.left_triangle).trans
    (by simp only [kerVal_comp, kerVal_hom, kerVal_inv, kerValIso_leftUnitor,
      kerValIso_rightUnitor]; rfl))
  right_triangle := (kerVal_rightZigzag _ _).symm.trans
    ((congrArg φ.kerVal adj.right_triangle).trans
      (by simp only [kerVal_comp, kerVal_hom, kerVal_inv, kerValIso_leftUnitor,
        kerValIso_rightUnitor]; rfl))

/-- The unit of the value of an adjunction. -/
@[simp]
theorem kerValAdj_unit {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    (φ.kerValAdj adj).unit = φ.kerVal adj.unit :=
  rfl

/-- The counit of the value of an adjunction. -/
@[simp]
theorem kerValAdj_counit {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    (φ.kerValAdj adj).counit = φ.kerVal adj.counit :=
  rfl

/-- The value of the identity adjunction. -/
@[simp]
theorem kerValAdj_id (a : Carrier φ.ker h₁) :
    φ.kerValAdj (Adjunction.id a) = Adjunction.id (φ.word a) :=
  Adjunction.ext rfl rfl

/-- The value of a composite of adjunctions. -/
@[simp]
theorem kerValAdj_comp {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b} (adj₁ : f₁ ⊣ g₁)
    (adj₂ : f₂ ⊣ g₂) :
    φ.kerValAdj (adj₁.comp adj₂) = (φ.kerValAdj adj₁).comp (φ.kerValAdj adj₂) := by
  refine Adjunction.ext ?_ ?_
  · simp only [kerValAdj_unit, Adjunction.comp, Adjunction.compUnit, kerVal_comp,
      bicategoricalComp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_id, kerVal_hom,
      BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
      BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
      BicategoricalCoherence.refl_iso, 
      BicategoricalCoherence.left'_iso, 
      
      kerValIso_trans, kerValIso_symm, kerValIso_refl,
      kerValIso_whiskerLeftIso, kerValIso_whiskerRightIso, kerValIso_associator,
      kerValIso_leftUnitor, sentence_comp, sentence_id]
  · simp only [kerValAdj_counit, Adjunction.comp, Adjunction.compCounit,
      kerVal_comp, bicategoricalComp, kerVal_whiskerLeft, kerVal_whiskerRight,
      kerVal_id, kerVal_hom, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
      BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.left_iso,
      
      
      kerValIso_trans, kerValIso_symm, kerValIso_refl,
      kerValIso_whiskerLeftIso, kerValIso_whiskerRightIso, kerValIso_associator,
      kerValIso_leftUnitor, sentence_comp, sentence_id]

/-- The value of the conjugate of a 2-cell along two adjunctions. -/
@[simp]
theorem kerVal_conjugateEquiv {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (α : l₂ ⟶ l₁) :
    φ.kerVal (conjugateEquiv adj₁ adj₂ α) =
      conjugateEquiv (φ.kerValAdj adj₁) (φ.kerValAdj adj₂) (φ.kerVal α) := by
  rw [conjugateEquiv_apply', conjugateEquiv_apply']
  simp only [kerVal_comp, kerVal_whiskerLeft, kerVal_whiskerRight, kerVal_hom, kerVal_inv,
    kerValIso_associator, kerValIso_leftUnitor, kerValIso_rightUnitor, kerValAdj_unit,
    kerValAdj_counit, sentence_comp, sentence_id]

/-- The value of the conjugate of an invertible 2-cell along two adjunctions. -/
@[simp]
theorem kerValIso_conjugateIsoEquiv {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a} (adj₁ : l₁ ⊣ r₁)
    (adj₂ : l₂ ⊣ r₂) (e : l₂ ≅ l₁) :
    φ.kerValIso (conjugateIsoEquiv adj₁ adj₂ e) =
      conjugateIsoEquiv (φ.kerValAdj adj₁) (φ.kerValAdj adj₂) (φ.kerValIso e) :=
  Iso.ext (kerVal_conjugateEquiv adj₁ adj₂ e.hom)

end Adjunction

section Structure

variable {a b a' b' : Carrier φ.ker h₁}

/-- The value of a tensor product of adjunctions. -/
@[simp]
theorem kerValAdj_tensorAdjunction {f : a ⟶ b} {g : b ⟶ a} {f' : a' ⟶ b'} {g' : b' ⟶ a'}
    (adj : f ⊣ g) (adj' : f' ⊣ g') :
    φ.kerValAdj ((tensorAssociator h₃).tensorAdjunction adj adj') =
      N.monoidal.tensorAdjunction (φ.kerValAdj adj) (φ.kerValAdj adj') := by
  refine Adjunction.ext ?_ ?_
  · change φ.kerVal (((tensor h₂).mapId (a, a')).inv ≫ (tensor h₂).map₂ (adj.unit ×ₘ adj'.unit) ≫
      ((tensor h₂).mapComp (f ×ₘ f') (g ×ₘ g')).hom) = _
    simp only [kerVal_comp, kerVal_inv, kerVal_hom, kerValIso_tensor_mapId, kerVal_tensor_map₂,
      kerValIso_tensor_mapComp]
    rfl
  · change φ.kerVal (((tensor h₂).mapComp (g ×ₘ g') (f ×ₘ f')).inv ≫
      (tensor h₂).map₂ (adj.counit ×ₘ adj'.counit) ≫ ((tensor h₂).mapId (b, b')).hom) = _
    simp only [kerVal_comp, kerVal_inv, kerVal_hom, kerValIso_tensor_mapId, kerVal_tensor_map₂,
      kerValIso_tensor_mapComp]
    rfl

/-- The value of the adjunction between a component of the associator and its inverse. -/
@[simp]
theorem kerValAdj_assocAdjunction (a b c : Carrier φ.ker h₁) :
    φ.kerValAdj ((tensorAssociator h₃).assocAdjunction a b c) =
      N.monoidal.assocAdjunction (φ.word a) (φ.word b) (φ.word c) :=
  Adjunction.ext rfl rfl

/-- The value of the adjunction between the inverse of a component of the associator and the
component. -/
@[simp]
theorem kerValAdj_assocInvAdjunction (a b c : Carrier φ.ker h₁) :
    φ.kerValAdj ((tensorAssociator h₃).assocInvAdjunction a b c) =
      N.monoidal.assocInvAdjunction (φ.word a) (φ.word b) (φ.word c) :=
  Adjunction.ext rfl rfl

end Structure

section Pentagonator

variable {h₄ : Laws₄ h₃}

/-- The value of the conjugate of the pentagonator. -/
@[simp]
theorem kerValIso_conjApp (a b c d : Carrier φ.ker h₁) :
    φ.kerValIso ((pentagonator h₄).conjApp a b c d) =
      N.monoidal.pentagonator.conjApp (φ.word a) (φ.word b) (φ.word c) (φ.word d) := by
  simp only [Pentagonator.conjApp, kerValIso_symm, kerValIso_conjugateIsoEquiv, kerValAdj_comp,
    kerValAdj_tensorAdjunction, kerValAdj_assocAdjunction, kerValAdj_id, kerValIso_pentagonator_app,
    word_tensorObj]
  rfl

/-- The value of the left mate of the pentagonator. -/
@[simp]
theorem kerVal_leftMate (a b c d : Carrier φ.ker h₁) :
    φ.kerVal ((pentagonator h₄).leftMate a b c d) =
      N.monoidal.pentagonator.leftMate (φ.word a) (φ.word b) (φ.word c) (φ.word d) := by
  simp only [Pentagonator.leftMate, bicategoricalComp, kerVal_comp, kerVal_whiskerLeft,
    kerVal_whiskerRight, kerVal_hom, kerVal_inv, kerVal_id, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.right'_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, kerValIso_trans,
    kerValIso_symm, kerValIso_refl, kerValIso_whiskerLeftIso, kerValIso_whiskerRightIso,
    kerValIso_associator, kerValIso_leftUnitor, kerValIso_rightUnitor, kerValIso_assocUnitIso,
    kerValIso_assocCounitIso, kerValIso_whiskerTensorRight, kerValIso_pentagonator_app,
    sentence_comp, sentence_id, sentence_tensorHom, sentence_assocApp, sentence_assocInvApp,
    word_tensorObj]
  rfl

/-- The value of the right mate of the pentagonator. -/
@[simp]
theorem kerVal_rightMate (c d a b : Carrier φ.ker h₁) :
    φ.kerVal ((pentagonator h₄).rightMate c d a b) =
      N.monoidal.pentagonator.rightMate (φ.word c) (φ.word d) (φ.word a) (φ.word b) := by
  simp only [Pentagonator.rightMate, bicategoricalComp, kerVal_comp, kerVal_whiskerLeft,
    kerVal_whiskerRight, kerVal_hom, kerVal_inv, kerVal_id, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, kerValIso_trans,
    kerValIso_symm, kerValIso_refl, kerValIso_whiskerLeftIso, kerValIso_whiskerRightIso,
    kerValIso_associator, kerValIso_leftUnitor, kerValIso_rightUnitor, kerValIso_assocUnitIso,
    kerValIso_assocCounitIso, kerValIso_whiskerTensorLeft, kerValIso_pentagonator_app,
    sentence_comp, sentence_id, sentence_tensorHom, sentence_assocApp, sentence_assocInvApp,
    word_tensorObj]
  rfl

end Pentagonator

end Model

end SymmetricMonoidalPresentation

end CategoryTheory.Bicategory
