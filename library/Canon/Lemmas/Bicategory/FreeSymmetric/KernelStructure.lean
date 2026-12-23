/-
The kernel of a model of a symmetric monoidal presentation: the values of the structure cells of
the bicategory of classes.
-/
import Canon.Lemmas.Bicategory.FreeSymmetric.Kernel
import Canon.Lemmas.Bicategory.FreeSymmetric.RoundTrip

/-!
# Values of the structure cells of the bicategory of classes

Let `φ` be a model of a symmetric monoidal presentation in a symmetric monoidal bicategory `N`,
and suppose that the classes of paragraphs under the kernel of `φ` satisfy the first three
layers of laws, so that they carry a tensor product with an associator and a unit with unitors.
Each structure cell of the bicategory of classes has for value the structure cell of `N` of the
same name: the tensor product of 1-cells and 2-cells, the tensorator, the components of the
associator and of the unitors with their naturality cells, units and counits, the pentagonator
and the 2-unitors. These rules reduce a law of the bicategory of classes to the same law of `N`.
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

section Tensor

variable {a b c d a' b' c' d' : Carrier φ.ker h₁}

/-- The value of a tensor product of objects. -/
@[simp]
theorem word_tensorObj (a b : Carrier φ.ker h₁) :
    φ.word ((tensorAssociator h₃).tensorObj a b) =
      N.monoidal.tensorObj (φ.word a) (φ.word b) :=
  rfl

/-- The value of the unit object. -/
@[simp]
theorem word_unit : φ.word (tensorUnit h₃).unit = N.monoidal.tensorUnit.unit :=
  rfl

/-- The value of a tensor product of 1-cells. -/
@[simp]
theorem sentence_tensorHom (f : a ⟶ b) (g : a' ⟶ b') :
    φ.sentence ((tensorAssociator h₃).tensorHom f g) =
      N.monoidal.tensorHom (φ.sentence f) (φ.sentence g) :=
  rfl

/-- The value of a tensor product of 2-cells. -/
@[simp]
theorem kerVal_tensorMap₂ {f g : a ⟶ b} {f' g' : a' ⟶ b'} (η : f ⟶ g) (η' : f' ⟶ g') :
    φ.kerVal (tensorMap₂ (tensorAssociator h₃).tensor η η') =
      tensorMap₂ N.monoidal.tensor (φ.kerVal η) (φ.kerVal η') :=
  kerVal_tensor_map₂ (h₂ := h₂) (X := (a, a')) (Y := (b, b')) (f := (f, f')) (g := (g, g'))
    (η, η')

/-- The value of the tensorator. -/
@[simp]
theorem kerValIso_tensorator (f : a ⟶ b) (f' : b ⟶ c) (g : a' ⟶ b') (g' : b' ⟶ c') :
    φ.kerValIso (tensorator (tensorAssociator h₃).tensor f f' g g') =
      tensorator N.monoidal.tensor (φ.sentence f) (φ.sentence f') (φ.sentence g)
        (φ.sentence g') :=
  rfl

/-- The value of a tensor product of invertible 2-cells. -/
@[simp]
theorem kerValIso_tensorHomIso {f g : a ⟶ b} {f' g' : a' ⟶ b'} (e : f ≅ g) (e' : f' ≅ g') :
    φ.kerValIso ((tensorAssociator h₃).tensorHomIso e e') =
      N.monoidal.tensorHomIso (φ.kerValIso e) (φ.kerValIso e') :=
  Iso.ext (kerVal_tensorMap₂ e.hom e'.hom)

/-- The value of the comparison `𝟙 ⊗ 𝟙 ≅ 𝟙`. -/
@[simp]
theorem kerValIso_tensorIdIso (a b : Carrier φ.ker h₁) :
    φ.kerValIso ((tensorAssociator h₃).tensorIdIso a b) =
      N.monoidal.tensorIdIso (φ.word a) (φ.word b) :=
  rfl

/-- The value of a tensor product of naturality squares. -/
@[simp]
theorem kerValIso_tensorNat {u : a ⟶ a'} {u' : b ⟶ b'} {x : a ⟶ b} {x' : a' ⟶ b'} {v : c ⟶ c'}
    {v' : d ⟶ d'} {y : c ⟶ d} {y' : c' ⟶ d'} (σ : u ≫ x' ≅ x ≫ u') (τ : v ≫ y' ≅ y ≫ v') :
    φ.kerValIso ((tensorAssociator h₃).tensorNat σ τ) =
      N.monoidal.tensorNat (φ.kerValIso σ) (φ.kerValIso τ) := by
  simp only [TensorAssociator.tensorNat, kerValIso_trans, kerValIso_symm, kerValIso_tensorator,
    kerValIso_tensorHomIso, sentence_comp]
  rfl

/-- The value of the identity tensored with a unit of an adjunction. -/
@[simp]
theorem kerValIso_whiskerTensorLeft (x : Carrier φ.ker h₁) {f : a ⟶ b} {g : b ⟶ a}
    (e : 𝟙 a ≅ f ≫ g) :
    φ.kerValIso ((tensorAssociator h₃).whiskerTensorLeft x e) =
      N.monoidal.whiskerTensorLeft (φ.word x) (φ.kerValIso e) := by
  simp only [TensorAssociator.whiskerTensorLeft, kerValIso_trans, kerValIso_symm,
    kerValIso_tensorator, kerValIso_tensorHomIso, kerValIso_tensorIdIso, kerValIso_leftUnitor,
    sentence_comp, sentence_id]
  rfl

/-- The value of a unit of an adjunction tensored with the identity. -/
@[simp]
theorem kerValIso_whiskerTensorRight {f : a ⟶ b} {g : b ⟶ a} (e : 𝟙 a ≅ f ≫ g)
    (z : Carrier φ.ker h₁) :
    φ.kerValIso ((tensorAssociator h₃).whiskerTensorRight e z) =
      N.monoidal.whiskerTensorRight (φ.kerValIso e) (φ.word z) := by
  simp only [TensorAssociator.whiskerTensorRight, kerValIso_trans, kerValIso_symm,
    kerValIso_tensorator, kerValIso_tensorHomIso, kerValIso_tensorIdIso, kerValIso_leftUnitor,
    sentence_comp, sentence_id]
  rfl

/-- The value of a tensor product of two pentagon-shaped 2-isomorphisms. -/
@[simp]
theorem kerValIso_tensorIso3 {b' e e' f g : Carrier φ.ker h₁} {x₁ : a ⟶ b} {x₂ : b ⟶ c}
    {x₃ : c ⟶ d} {y₁ : a ⟶ b'} {y₂ : b' ⟶ d} {z₁ : a' ⟶ e} {z₂ : e ⟶ f} {z₃ : f ⟶ g}
    {w₁ : a' ⟶ e'} {w₂ : e' ⟶ g} (π₁ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂) (π₂ : z₁ ≫ z₂ ≫ z₃ ≅ w₁ ≫ w₂) :
    φ.kerValIso ((tensorAssociator h₃).tensorIso3 π₁ π₂) =
      N.monoidal.tensorIso3 (φ.kerValIso π₁) (φ.kerValIso π₂) := by
  simp only [TensorAssociator.tensorIso3, kerValIso_trans, kerValIso_symm, kerValIso_tensorator,
    kerValIso_tensorHomIso, kerValIso_whiskerLeftIso, sentence_comp, sentence_tensorHom]
  rfl

/-- The value of a 2-isomorphism of three-fold composites tensored with an identity. -/
@[simp]
theorem kerValIso_tensorRightIso3 {b' c' : Carrier φ.ker h₁} {x₁ : a ⟶ b} {x₂ : b ⟶ c}
    {x₃ : c ⟶ d} {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'} {y₃ : c' ⟶ d}
    (e : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃) (z : Carrier φ.ker h₁) :
    φ.kerValIso ((tensorAssociator h₃).tensorRightIso3 e z) =
      N.monoidal.tensorRightIso3 (φ.kerValIso e) (φ.word z) := by
  simp only [TensorAssociator.tensorRightIso3, kerValIso_trans, kerValIso_symm,
    kerValIso_tensorator, kerValIso_tensorHomIso, kerValIso_whiskerLeftIso, kerValIso_refl,
    sentence_comp, sentence_id, sentence_tensorHom]
  rfl

/-- The value of an identity tensored with a 2-isomorphism of three-fold composites. -/
@[simp]
theorem kerValIso_tensorLeftIso3 (x : Carrier φ.ker h₁) {b' c' : Carrier φ.ker h₁} {x₁ : a ⟶ b}
    {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'} {y₃ : c' ⟶ d}
    (e : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃) :
    φ.kerValIso ((tensorAssociator h₃).tensorLeftIso3 x e) =
      N.monoidal.tensorLeftIso3 (φ.word x) (φ.kerValIso e) := by
  simp only [TensorAssociator.tensorLeftIso3, kerValIso_trans, kerValIso_symm,
    kerValIso_tensorator, kerValIso_tensorHomIso, kerValIso_whiskerLeftIso, kerValIso_refl,
    sentence_comp, sentence_id, sentence_tensorHom]
  rfl

/-- The value of the interchange of two 1-cells tensored with identities. -/
@[simp]
theorem kerValIso_tensorInterchange (f : a ⟶ b) (g : a' ⟶ b') :
    φ.kerValIso ((tensorAssociator h₃).tensorInterchange f g) =
      N.monoidal.tensorInterchange (φ.sentence f) (φ.sentence g) := by
  simp only [TensorAssociator.tensorInterchange, kerValIso_trans, kerValIso_symm,
    kerValIso_tensorator, kerValIso_tensorHomIso, kerValIso_leftUnitor, kerValIso_rightUnitor,
    sentence_id]
  rfl

end Tensor

section Associator

variable {a b c d a' b' c' d' : Carrier φ.ker h₁}

/-- The value of the component of the associator. -/
@[simp]
theorem sentence_assocApp (a b c : Carrier φ.ker h₁) :
    φ.sentence ((tensorAssociator h₃).assocApp a b c) =
      N.monoidal.assocApp (φ.word a) (φ.word b) (φ.word c) :=
  rfl

/-- The value of the component of the inverse of the associator. -/
@[simp]
theorem sentence_assocInvApp (a b c : Carrier φ.ker h₁) :
    φ.sentence ((tensorAssociator h₃).assocInvApp a b c) =
      N.monoidal.assocInvApp (φ.word a) (φ.word b) (φ.word c) :=
  rfl

/-- The value of the naturality cell of the associator. -/
@[simp]
theorem kerValIso_assocNat (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    φ.kerValIso ((tensorAssociator h₃).assocNat f g h) =
      N.monoidal.assocNat (φ.sentence f) (φ.sentence g) (φ.sentence h) :=
  rfl

/-- The value of the naturality cell of the inverse of the associator. -/
@[simp]
theorem kerValIso_assocInvNat (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    φ.kerValIso ((tensorAssociator h₃).assocInvNat f g h) =
      N.monoidal.assocInvNat (φ.sentence f) (φ.sentence g) (φ.sentence h) :=
  (kerValIso_mateNat _ _ _ _).trans
    (N.monoidal.associator.inv_naturality_eq_mateNatIso
      ((φ.sentence f ×ₘ φ.sentence g) ×ₘ φ.sentence h)).symm

/-- The value of the unit of the associator. -/
@[simp]
theorem kerValIso_assocUnitIso (a b c : Carrier φ.ker h₁) :
    φ.kerValIso ((tensorAssociator h₃).assocUnitIso a b c) =
      N.monoidal.assocUnitIso (φ.word a) (φ.word b) (φ.word c) :=
  Iso.ext rfl

/-- The value of the counit of the associator. -/
@[simp]
theorem kerValIso_assocCounitIso (a b c : Carrier φ.ker h₁) :
    φ.kerValIso ((tensorAssociator h₃).assocCounitIso a b c) =
      N.monoidal.assocCounitIso (φ.word a) (φ.word b) (φ.word c) :=
  Iso.ext rfl

/-- The value of the naturality cell of the long side of the pentagon. -/
@[simp]
theorem kerValIso_pentagonSourceNat (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') (k : d ⟶ d') :
    φ.kerValIso ((tensorAssociator h₃).pentagonSourceNat f g h k) =
      N.monoidal.pentagonSourceNat (φ.sentence f) (φ.sentence g) (φ.sentence h)
        (φ.sentence k) := by
  simp only [TensorAssociator.pentagonSourceNat, kerValIso_pasteNat, kerValIso_tensorNat,
    kerValIso_assocNat, kerValIso_idNat, sentence_tensorHom]
  rfl

/-- The value of the naturality cell of the short side of the pentagon. -/
@[simp]
theorem kerValIso_pentagonTargetNat (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') (k : d ⟶ d') :
    φ.kerValIso ((tensorAssociator h₃).pentagonTargetNat f g h k) =
      N.monoidal.pentagonTargetNat (φ.sentence f) (φ.sentence g) (φ.sentence h)
        (φ.sentence k) := by
  simp only [TensorAssociator.pentagonTargetNat, kerValIso_pasteNat, kerValIso_assocNat,
    sentence_tensorHom]
  rfl

end Associator

section Unit

variable {a b : Carrier φ.ker h₁}

/-- The value of the component of the left unitor. -/
@[simp]
theorem sentence_lApp (a : Carrier φ.ker h₁) :
    φ.sentence ((tensorUnit h₃).lApp a) = N.monoidal.tensorUnit.lApp (φ.word a) :=
  rfl

/-- The value of the component of the right unitor. -/
@[simp]
theorem sentence_rApp (a : Carrier φ.ker h₁) :
    φ.sentence ((tensorUnit h₃).rApp a) = N.monoidal.tensorUnit.rApp (φ.word a) :=
  rfl

/-- The value of the naturality cell of the left unitor. -/
@[simp]
theorem kerValIso_lNat (f : a ⟶ b) :
    φ.kerValIso ((tensorUnit h₃).lNat f) = N.monoidal.tensorUnit.lNat (φ.sentence f) :=
  rfl

/-- The value of the naturality cell of the right unitor. -/
@[simp]
theorem kerValIso_rNat (f : a ⟶ b) :
    φ.kerValIso ((tensorUnit h₃).rNat f) = N.monoidal.tensorUnit.rNat (φ.sentence f) :=
  (kerValIso_mateNat _ _ _ _).trans
    (N.monoidal.tensorUnit.rightUnitor.hom_naturality_eq_mateNatIso (φ.sentence f)).symm

end Unit

section TwoCells

/-- The value of the mate `μ_{a,b}` of the class of the symbol `μ`. -/
@[simp]
theorem kerValIso_middleApp (a b : Carrier φ.ker h₁) :
    φ.kerValIso (middleApp h₃ a b) = N.monoidal.twoUnitors.middleApp (φ.word a) (φ.word b) := by
  have h := kerValIso_whiskerTensorRight (h₃ := h₃)
    (Iso.symm (symIso h₁ (.counit (.rightUnitor a)))) b
  exact (kerValIso_isoOfLeftInverse _ _).trans
    ((congrArg _ h).trans (N.isoOfLeftInverse_middleUnitorIso _ _))

/-- The value of the mate `ρ_{a,b}` of the class of the symbol `ρ`. -/
@[simp]
theorem kerValIso_rightApp (a b : Carrier φ.ker h₁) :
    φ.kerValIso (rightApp h₃ a b) = N.monoidal.twoUnitors.rightApp (φ.word a) (φ.word b) := by
  have h := kerValIso_whiskerTensorLeft (h₃ := h₃) a (symIso h₁ (.unit (.rightUnitor b)))
  refine (kerValIso_isoOfLeftInverse _ _).trans ?_
  refine (congrArg (fun e => isoOfLeftInverse e _) ((kerValIso_trans _ _).trans
    (congrArg₂ Iso.trans
      ((kerValIso_symm _).trans (congrArg Iso.symm (kerValIso_associator _ _ _)))
      ((kerValIso_trans _ _).trans (congrArg₂ Iso.trans (kerValIso_whiskerRightIso _ _)
        ((kerValIso_symm _).trans (congrArg Iso.symm h))))))).trans ?_
  exact N.isoOfLeftInverse_rightUnitorIso₂ _ _

variable {h₄ : Laws₄ h₃}

/-- The value of the pentagonator. -/
@[simp]
theorem kerValIso_pentagonator_app (a b c d : Carrier φ.ker h₁) :
    φ.kerValIso ((pentagonator h₄).app a b c d) =
      N.monoidal.pentagonator.app (φ.word a) (φ.word b) (φ.word c) (φ.word d) :=
  rfl

/-- The value of the 2-unitor `λ`. -/
@[simp]
theorem kerValIso_twoUnitors_leftApp (a b : Carrier φ.ker h₁) :
    φ.kerValIso ((twoUnitors h₄).leftApp a b) =
      N.monoidal.twoUnitors.leftApp (φ.word a) (φ.word b) :=
  rfl

/-- The value of the 2-unitor `μ`. -/
@[simp]
theorem kerValIso_twoUnitors_middleApp (a b : Carrier φ.ker h₁) :
    φ.kerValIso ((twoUnitors h₄).middleApp a b) =
      N.monoidal.twoUnitors.middleApp (φ.word a) (φ.word b) :=
  kerValIso_middleApp a b

/-- The value of the 2-unitor `ρ`. -/
@[simp]
theorem kerValIso_twoUnitors_rightApp (a b : Carrier φ.ker h₁) :
    φ.kerValIso ((twoUnitors h₄).rightApp a b) =
      N.monoidal.twoUnitors.rightApp (φ.word a) (φ.word b) :=
  kerValIso_rightApp a b

end TwoCells

end Model

end SymmetricMonoidalPresentation

end CategoryTheory.Bicategory
