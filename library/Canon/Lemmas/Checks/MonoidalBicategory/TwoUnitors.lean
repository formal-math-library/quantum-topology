/-
The 2-unitors of a monoidal bicategory are three invertible modifications.
-/
import Canon.Lemmas.Checks.MonoidalBicategory.Homomorphisms
import Canon.Lemmas.StatementNotions.CentralTransformation

/-!
# The 2-unitors as modifications

For a tensor product with an associator `a` and a unit `I` with unitors `l` and `r`, the source
(Schommer-Pries, Definition C.1, 2-unitors) asks for three invertible modifications `λ`, `μ` and
`ρ`.  The transformations that they relate are whiskerings of `a`, `l` and `r` by homomorphisms, and
products with an identity transformation followed by `⊗`; they are pseudonatural in `A` and `B`.

* `Checks.MonoidalBicategory.twoUnitorsEquiv`: the 2-unitors of the library are the triples of
  invertible modifications `l_A ⊗ B ≅ a_{I,A,B} ≫ l_{A⊗B}`, `r_A ⊗ B ≅ a_{A,I,B} ≫ (A ⊗ l_B)` and
  `r_{A⊗B} ≅ a_{A,B,I} ≫ (A ⊗ r_B)`.
-/

universe w v u

open CategoryTheory Bicategory Pseudofunctor.StrongTrans
open StatementNotions.CentralTransformation (appIso)
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace Checks.MonoidalBicategory

variable {M : Type u} [Bicategory.{w, v} M]

section Homomorphisms

variable (T : M × M ⥤ᵖ M) (I : M)

/-- The homomorphism `(A, B) ↦ (I ⊗ A) ⊗ B`. -/
abbrev unitFirst : M × M ⥤ᵖ M :=
  (((Prod.sectR I M).toPseudofunctor.comp T).prod (Pseudofunctor.id M)).comp T

/-- The homomorphism `(A, B) ↦ I ⊗ (A ⊗ B)`. -/
abbrev unitOuterLeft : M × M ⥤ᵖ M :=
  T.comp ((Prod.sectR I M).toPseudofunctor.comp T)

/-- The homomorphism `(A, B) ↦ (A ⊗ I) ⊗ B`. -/
abbrev unitMiddleLeft : M × M ⥤ᵖ M :=
  (((Prod.sectL M I).toPseudofunctor.comp T).prod (Pseudofunctor.id M)).comp T

/-- The homomorphism `(A, B) ↦ A ⊗ (I ⊗ B)`. -/
abbrev unitMiddleRight : M × M ⥤ᵖ M :=
  ((Pseudofunctor.id M).prod ((Prod.sectR I M).toPseudofunctor.comp T)).comp T

/-- The homomorphism `(A, B) ↦ (A ⊗ B) ⊗ I`. -/
abbrev unitOuterRight : M × M ⥤ᵖ M :=
  T.comp ((Prod.sectL M I).toPseudofunctor.comp T)

/-- The homomorphism `(A, B) ↦ A ⊗ (B ⊗ I)`. -/
abbrev unitLast : M × M ⥤ᵖ M :=
  ((Pseudofunctor.id M).prod ((Prod.sectL M I).toPseudofunctor.comp T)).comp T

/-- The bracketing `(I ⊗ A) ⊗ B` as a composite with the product bracketed on the left. -/
theorem unitFirst_eq : ((Prod.sectR I M).toPseudofunctor.prod (Pseudofunctor.id M)).comp
    (tensorLeftAssoc T) = unitFirst T I := by
  rw [tensorLeftAssoc, ← comp_assoc, prod_comp_prod, comp_id]

/-- The bracketing `I ⊗ (A ⊗ B)` as a composite with the product bracketed on the right. -/
theorem unitOuterLeft_eq : ((Prod.sectR I M).toPseudofunctor.prod (Pseudofunctor.id M)).comp
    (tensorRightAssoc T) = unitOuterLeft T I := by
  rw [tensorRightAssoc, ← comp_assoc, sectR_prod_reassoc, ← comp_assoc, sectR_comp_prod, comp_assoc]

/-- The bracketing `(A ⊗ I) ⊗ B` as a composite with the product bracketed on the left. -/
theorem unitMiddleLeft_eq : ((Prod.sectL M I).toPseudofunctor.prod (Pseudofunctor.id M)).comp
    (tensorLeftAssoc T) = unitMiddleLeft T I := by
  rw [tensorLeftAssoc, ← comp_assoc, prod_comp_prod, comp_id]

/-- The bracketing `A ⊗ (I ⊗ B)` as a composite with the product bracketed on the right. -/
theorem unitMiddleRight_eq : ((Prod.sectL M I).toPseudofunctor.prod (Pseudofunctor.id M)).comp
    (tensorRightAssoc T) = unitMiddleRight T I := by
  rw [tensorRightAssoc, ← comp_assoc, sectL_prod_reassoc, ← comp_assoc, prod_comp_prod, comp_id]

/-- The bracketing `(A ⊗ B) ⊗ I` as a composite with the product bracketed on the left. -/
theorem unitOuterRight_eq : (Prod.sectL (M × M) I).toPseudofunctor.comp (tensorLeftAssoc T) =
    unitOuterRight T I := by
  rw [tensorLeftAssoc, ← comp_assoc, sectL_comp_prod, comp_assoc]

/-- The bracketing `A ⊗ (B ⊗ I)` as a composite with the product bracketed on the right. -/
theorem unitLast_eq : (Prod.sectL (M × M) I).toPseudofunctor.comp (tensorRightAssoc T) =
    unitLast T I := by
  rw [tensorRightAssoc, ← comp_assoc, sectL_reassoc, ← comp_assoc, prod_comp_prod, comp_id]

/-- The homomorphism `(A, B) ↦ A ⊗ B`, with identity homomorphisms on both factors. -/
abbrev plain : M × M ⥤ᵖ M :=
  ((Pseudofunctor.id M).prod (Pseudofunctor.id M)).comp T

/-- The tensor product followed by the identity is the tensor product after identities on both
factors. -/
theorem comp_id_eq_plain : T.comp (Pseudofunctor.id M) = plain T :=
  (comp_id T).trans (id_comp T).symm

end Homomorphisms

variable {S : TensorAssociator M} (U : TensorUnit S)

/-- The transformation `l_A ⊗ B : (I ⊗ A) ⊗ B ⟶ A ⊗ B`. -/
def leftTensor : unitFirst S.tensor U.unit ⟶ plain S.tensor :=
  postWhisker (prodTransformation U.leftUnitor.hom (𝟙 (Pseudofunctor.id M))) S.tensor

/-- The transformation `r_A ⊗ B : (A ⊗ I) ⊗ B ⟶ A ⊗ B`. -/
def rightTensor : unitMiddleLeft S.tensor U.unit ⟶ plain S.tensor :=
  postWhisker (prodTransformation U.rightUnitor.hom (𝟙 (Pseudofunctor.id M))) S.tensor

/-- The transformation `A ⊗ l_B : A ⊗ (I ⊗ B) ⟶ A ⊗ B`. -/
def tensorLeft : unitMiddleRight S.tensor U.unit ⟶ plain S.tensor :=
  postWhisker (prodTransformation (𝟙 (Pseudofunctor.id M)) U.leftUnitor.hom) S.tensor

/-- The transformation `A ⊗ r_B : A ⊗ (B ⊗ I) ⟶ A ⊗ B`. -/
def tensorRight : unitLast S.tensor U.unit ⟶ plain S.tensor :=
  postWhisker (prodTransformation (𝟙 (Pseudofunctor.id M)) U.rightUnitor.hom) S.tensor

/-- The transformation `l_{A⊗B} : I ⊗ (A ⊗ B) ⟶ A ⊗ B`. -/
def leftOfTensor : unitOuterLeft S.tensor U.unit ⟶ plain S.tensor :=
  recast (preWhisker S.tensor U.leftUnitor.hom) rfl (comp_id_eq_plain _)
    (fun X => U.lApp (S.tensorObj X.1 X.2)) (fun f => U.lNat (S.tensorHom f.1 f.2)) HEq.rfl HEq.rfl

/-- The transformation `r_{A⊗B} : (A ⊗ B) ⊗ I ⟶ A ⊗ B`. -/
def rightOfTensor : unitOuterRight S.tensor U.unit ⟶ plain S.tensor :=
  recast (preWhisker S.tensor U.rightUnitor.hom) rfl (comp_id_eq_plain _)
    (fun X => U.rApp (S.tensorObj X.1 X.2)) (fun f => U.rNat (S.tensorHom f.1 f.2)) HEq.rfl HEq.rfl

/-- The transformation `a_{I,A,B}`. -/
def assocUnitFirst : unitFirst S.tensor U.unit ⟶ unitOuterLeft S.tensor U.unit :=
  recast (preWhisker ((Prod.sectR U.unit M).toPseudofunctor.prod (Pseudofunctor.id M))
      S.associator.hom) (unitFirst_eq _ _) (unitOuterLeft_eq _ _)
    (fun X => S.assocApp U.unit X.1 X.2) (fun f => S.assocNat (𝟙 U.unit) f.1 f.2) HEq.rfl HEq.rfl

/-- The transformation `a_{A,I,B}`. -/
def assocUnitMiddle : unitMiddleLeft S.tensor U.unit ⟶ unitMiddleRight S.tensor U.unit :=
  recast (preWhisker ((Prod.sectL M U.unit).toPseudofunctor.prod (Pseudofunctor.id M))
      S.associator.hom) (unitMiddleLeft_eq _ _) (unitMiddleRight_eq _ _)
    (fun X => S.assocApp X.1 U.unit X.2) (fun f => S.assocNat f.1 (𝟙 U.unit) f.2) HEq.rfl HEq.rfl

/-- The transformation `a_{A,B,I}`. -/
def assocUnitLast : unitOuterRight S.tensor U.unit ⟶ unitLast S.tensor U.unit :=
  recast (preWhisker (Prod.sectL (M × M) U.unit).toPseudofunctor S.associator.hom)
    (unitOuterRight_eq _ _) (unitLast_eq _ _) (fun X => S.assocApp X.1 X.2 U.unit)
    (fun f => S.assocNat f.1 f.2 (𝟙 U.unit)) HEq.rfl HEq.rfl

section Naturality

variable {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B')

/-- The naturality cells of `l_A ⊗ B` are tensor products of those of `l` with identity squares. -/
theorem leftTensor_naturality :
    (leftTensor U).naturality (f ×ₘ g) = S.tensorNat (U.lNat f) (idNat g) :=
  rfl

/-- The naturality cells of `a_{I,A,B}` followed by `l_{A⊗B}` are those of `a` and `l`, pasted. -/
theorem assocUnitFirst_naturality : (assocUnitFirst U ≫ leftOfTensor U).naturality (f ×ₘ g) =
    pasteNat (S.assocNat (𝟙 U.unit) f g) (U.lNat (S.tensorHom f g)) :=
  rfl

/-- The naturality cells of `r_A ⊗ B` are tensor products of those of `r` with identity squares. -/
theorem rightTensor_naturality :
    (rightTensor U).naturality (f ×ₘ g) = S.tensorNat (U.rNat f) (idNat g) :=
  rfl

/-- The naturality cells of `a_{A,I,B}` followed by `A ⊗ l_B` are those of `a`, pasted with tensor
products of identity squares with those of `l`. -/
theorem assocUnitMiddle_naturality : (assocUnitMiddle U ≫ tensorLeft U).naturality (f ×ₘ g) =
    pasteNat (S.assocNat f (𝟙 U.unit) g) (S.tensorNat (idNat f) (U.lNat g)) :=
  rfl

/-- The naturality cells of `r_{A⊗B}` are those of `r` at the tensor products of 1-morphisms. -/
theorem rightOfTensor_naturality :
    (rightOfTensor U).naturality (f ×ₘ g) = U.rNat (S.tensorHom f g) :=
  rfl

/-- The naturality cells of `a_{A,B,I}` followed by `A ⊗ r_B` are those of `a`, pasted with tensor
products of identity squares with those of `r`. -/
theorem assocUnitLast_naturality : (assocUnitLast U ≫ tensorRight U).naturality (f ×ₘ g) =
    pasteNat (S.assocNat f g (𝟙 U.unit)) (S.tensorNat (idNat f) (U.rNat g)) :=
  rfl

end Naturality

/-- **The 2-unitors are the triples of invertible modifications `λ`, `μ`, `ρ`.** -/
def twoUnitorsEquiv : TwoUnitors U ≃ (leftTensor U ≅ assocUnitFirst U ≫ leftOfTensor U) ×
    (rightTensor U ≅ assocUnitMiddle U ≫ tensorLeft U) ×
      (rightOfTensor U ≅ assocUnitLast U ≫ tensorRight U) where
  toFun ν :=
    (isoMk (fun X => (ν.lambda X.1 X.2 :
        (leftTensor U).app X ≅ (assocUnitFirst U ≫ leftOfTensor U).app X)) fun f => by
      have h := ν.lambda_naturality f.1 f.2
      rw [← leftTensor_naturality, ← assocUnitFirst_naturality] at h
      exact h,
    isoMk (fun X => (ν.mu X.1 X.2 :
        (rightTensor U).app X ≅ (assocUnitMiddle U ≫ tensorLeft U).app X)) fun f => by
      have h := ν.mu_naturality f.1 f.2
      rw [← rightTensor_naturality, ← assocUnitMiddle_naturality] at h
      exact h,
    isoMk (fun X => (ν.rho X.1 X.2 :
        (rightOfTensor U).app X ≅ (assocUnitLast U ≫ tensorRight U).app X)) fun f => by
      have h := ν.rho_naturality f.1 f.2
      rw [← rightOfTensor_naturality, ← assocUnitLast_naturality] at h
      exact h)
  invFun e :=
    { lambda A B := appIso e.1 (A, B)
      lambda_naturality f g := by
        have h := e.1.hom.as.naturality (f ×ₘ g)
        rw [leftTensor_naturality, assocUnitFirst_naturality] at h
        exact h
      mu A B := appIso e.2.1 (A, B)
      mu_naturality f g := by
        have h := e.2.1.hom.as.naturality (f ×ₘ g)
        rw [rightTensor_naturality, assocUnitMiddle_naturality] at h
        exact h
      rho A B := appIso e.2.2 (A, B)
      rho_naturality f g := by
        have h := e.2.2.hom.as.naturality (f ×ₘ g)
        rw [rightOfTensor_naturality, assocUnitLast_naturality] at h
        exact h }
  left_inv _ := rfl
  right_inv _ := rfl

end Checks.MonoidalBicategory
