/-
Degrees of conjugate 2-cells.
-/
import Canon.Lemmas.ComplementaryLemmas.UnitCoherence.Constants

/-!
# Degrees of conjugates and mates

The units and counits of the adjunctions between the structure 1-cells and their inverses have
degree one, so a 2-cell between structure 1-cells and its conjugate have the same degree.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace ComplementaryLemmas.UnitCoherence

variable {M : Type u} [Bicategory.{w, v} M]

section Plain

variable {I P Q R : M} [Pointed I P] [Pointed I Q] [Pointed I R]

theorem deg_conjugateEquiv {l₁ l₂ : P ⟶ Q} {r₁ r₂ : Q ⟶ P} [Marked I l₁] [Marked I l₂]
    [Marked I r₁] [Marked I r₂] (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : l₂ ⟶ l₁) :
    deg I (Bicategory.conjugateEquiv adj₁ adj₂ α) =
      deg I adj₂.unit * deg I α * deg I adj₁.counit := by
  rw [Bicategory.conjugateEquiv_apply']
  simp [mul_assoc]

@[simp] theorem deg_comp_unit {f₁ : P ⟶ Q} {g₁ : Q ⟶ P} {f₂ : Q ⟶ R} {g₂ : R ⟶ Q} [Marked I f₁]
    [Marked I f₂] [Marked I g₁] [Marked I g₂] (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    deg I (adj₁.comp adj₂).unit = deg I adj₁.unit * deg I adj₂.unit := by
  change deg I (adj₁.unit ⊗≫ f₁ ◁ adj₂.unit ▷ g₁ ⊗≫ 𝟙 _) = _
  simp

@[simp] theorem deg_comp_counit {f₁ : P ⟶ Q} {g₁ : Q ⟶ P} {f₂ : Q ⟶ R} {g₂ : R ⟶ Q} [Marked I f₁]
    [Marked I f₂] [Marked I g₁] [Marked I g₂] (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    deg I (adj₁.comp adj₂).counit = deg I adj₁.counit * deg I adj₂.counit := by
  change deg I (𝟙 _ ⊗≫ g₂ ◁ adj₁.counit ▷ f₂ ⊗≫ adj₂.counit) = _
  simp

@[simp] theorem deg_id_unit : deg I (Adjunction.id P).unit = 1 :=
  deg_rightUnitor_inv (𝟙 P)

@[simp] theorem deg_id_counit : deg I (Adjunction.id P).counit = 1 :=
  deg_rightUnitor_hom (𝟙 P)

end Plain

variable {S : TensorAssociator M} {U : TensorUnit S} [UnitorMark U]

section Tensor

variable {X X' Y Y' : M} [Pointed U.unit X] [Pointed U.unit X'] [Pointed U.unit Y]
  [Pointed U.unit Y'] {f : X ⟶ X'} {g : X' ⟶ X} {f' : Y ⟶ Y'} {g' : Y' ⟶ Y} [Marked U.unit f]
  [Marked U.unit g] [Marked U.unit f'] [Marked U.unit g']

@[simp] theorem deg_tensorAdjunction_unit (adj : f ⊣ g) (adj' : f' ⊣ g') :
    deg U.unit (S.tensorAdjunction adj adj').unit = deg U.unit adj.unit * deg U.unit adj'.unit := by
  change deg U.unit ((S.tensorIdIso X Y).inv ≫ tensorMap₂ S.tensor adj.unit adj'.unit ≫
    (tensorator S.tensor f g f' g').inv) = _
  simp

@[simp] theorem deg_tensorAdjunction_counit (adj : f ⊣ g) (adj' : f' ⊣ g') :
    deg U.unit (S.tensorAdjunction adj adj').counit =
      deg U.unit adj.counit * deg U.unit adj'.counit := by
  change deg U.unit ((tensorator S.tensor g f g' f').hom ≫ tensorMap₂ S.tensor adj.counit
    adj'.counit ≫ (S.tensorIdIso X' Y').hom) = _
  simp

end Tensor

section Structure

variable [AssocMark U] (A B C D : M) [Pointed U.unit A] [Pointed U.unit B] [Pointed U.unit C]
  [Pointed U.unit D]

omit [UnitorMark U] in
@[simp] theorem deg_assocAdjunction_unit : deg U.unit (S.assocAdjunction A B C).unit = 1 :=
  deg_assocUnitIso_hom A B C

omit [UnitorMark U] in
@[simp] theorem deg_assocAdjunction_counit : deg U.unit (S.assocAdjunction A B C).counit = 1 :=
  deg_assocCounitIso_hom A B C

omit [UnitorMark U] in
@[simp] theorem deg_assocInvAdjunction_unit : deg U.unit (S.assocInvAdjunction A B C).unit = 1 :=
  deg_assocCounitIso_inv A B C

omit [UnitorMark U] in
@[simp] theorem deg_assocInvAdjunction_counit :
    deg U.unit (S.assocInvAdjunction A B C).counit = 1 :=
  deg_assocUnitIso_inv A B C

@[simp] theorem deg_leftMate (π : Pentagonator S) :
    deg U.unit (π.leftMate A B C D) = ((degπ U π)⁻¹ : (Scalar U.unit)ˣ) := by
  simp [Pentagonator.leftMate]

@[simp] theorem deg_rightMate (π : Pentagonator S) :
    deg U.unit (π.rightMate A B C D) = ((degπ U π)⁻¹ : (Scalar U.unit)ˣ) := by
  simp [Pentagonator.rightMate]

@[simp] theorem deg_conjApp_inv (π : Pentagonator S) :
    deg U.unit (π.conjApp A B C D).inv = degπ U π := by
  refine (deg_conjugateEquiv _ _ (π.app A B C D).hom).trans ?_
  simp

variable {β : Braiding S} [BraidMark U β]

omit [AssocMark U] [UnitorMark U] in
@[simp] theorem deg_bAdjunction_counit : deg U.unit (β.bAdjunction A B).counit = 1 :=
  deg_bCounitIso_hom A B

@[simp] theorem deg_hexSConj_hom (H : Hexagonators β) :
    deg U.unit (H.hexSConj A B C).hom = degS U H := by
  refine (deg_conjugateEquiv _ _ (H.hexS A B C).hom).trans ?_
  simp

end Structure

end ComplementaryLemmas.UnitCoherence
