/-
Pentagonators are the invertible modifications between the two sides of the pentagon.
-/
import Canon.Lemmas.Checks.MonoidalBicategory.Homomorphisms
import Canon.Lemmas.StatementNotions.CentralTransformation

/-!
# Pentagonators as modifications

For a tensor product on a bicategory `M` with an associator `a`, the source (Schommer-Pries,
Definition C.1, item 4) asks for an invertible modification that relates the two ways of moving the
parentheses from `((A ⊗ B) ⊗ C) ⊗ D` to `A ⊗ (B ⊗ (C ⊗ D))`.  Here the two ways are composites in
the bicategory of homomorphisms `M⁴ ⥤ᵖ M`: each edge of the pentagon is the transformation `a`
whiskered by homomorphisms, after a product with an identity transformation where the edge leaves
one factor untouched.

The library gives the components of the modification and the squares at four 1-morphisms, which it
pastes by `pasteNat` from the squares of `a`, `idNat` and `tensorNat`.

* `Checks.MonoidalBicategory.longSide_naturality`, `Checks.MonoidalBicategory.shortSide_naturality`:
  the pasted squares are the naturality cells of the two composite transformations.
* `Checks.MonoidalBicategory.pentagonatorEquiv`: pentagonators are the invertible modifications
  between them.
-/

universe w v u

open CategoryTheory Bicategory Pseudofunctor.StrongTrans
open StatementNotions.CentralTransformation (appIso)
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace Checks.MonoidalBicategory

variable {M : Type u} [Bicategory.{w, v} M]

section Bracketings

variable (T : M × M ⥤ᵖ M)

/-- The homomorphism `(((A, B), C), D) ↦ ((A ⊗ B, C), D)`. -/
abbrev tensorFirst : ((M × M) × M) × M ⥤ᵖ (M × M) × M :=
  (T.prod (Pseudofunctor.id M)).prod (Pseudofunctor.id M)

/-- The homomorphism `(((A, B), C), D) ↦ ((A, B ⊗ C), D)`. -/
def tensorMiddle : ((M × M) × M) × M ⥤ᵖ (M × M) × M :=
  ((Prod.reassoc M M M).toPseudofunctor.comp ((Pseudofunctor.id M).prod T)).prod
    (Pseudofunctor.id M)

/-- The homomorphism `(((A, B), C), D) ↦ ((A, B), C ⊗ D)`. -/
def tensorLast : ((M × M) × M) × M ⥤ᵖ (M × M) × M :=
  (Prod.reassoc (M × M) M M).toPseudofunctor.comp ((Pseudofunctor.id (M × M)).prod T)

variable (M) in
/-- The reassociation `(((A, B), C), D) ↦ (A, ((B, C), D))`. -/
def shift : ((M × M) × M) × M ⥤ᵖ M × ((M × M) × M) :=
  ((Prod.reassoc M M M).toPseudofunctor.prod (Pseudofunctor.id M)).comp
    (Prod.reassoc M (M × M) M).toPseudofunctor

/-- The bracketing `((A ⊗ B) ⊗ C) ⊗ D`. -/
def bracketing₁ : ((M × M) × M) × M ⥤ᵖ M :=
  ((tensorLeftAssoc T).prod (Pseudofunctor.id M)).comp T

/-- The bracketing `(A ⊗ (B ⊗ C)) ⊗ D`. -/
def bracketing₂ : ((M × M) × M) × M ⥤ᵖ M :=
  ((tensorRightAssoc T).prod (Pseudofunctor.id M)).comp T

/-- The bracketing `A ⊗ ((B ⊗ C) ⊗ D)`. -/
def bracketing₃ : ((M × M) × M) × M ⥤ᵖ M :=
  (shift M).comp (((Pseudofunctor.id M).prod (tensorLeftAssoc T)).comp T)

/-- The bracketing `A ⊗ (B ⊗ (C ⊗ D))`. -/
def bracketing₄ : ((M × M) × M) × M ⥤ᵖ M :=
  (shift M).comp (((Pseudofunctor.id M).prod (tensorRightAssoc T)).comp T)

/-- The bracketing `(A ⊗ B) ⊗ (C ⊗ D)`. -/
def bracketing₅ : ((M × M) × M) × M ⥤ᵖ M :=
  (tensorLast T).comp (tensorLeftAssoc T)

/-- The product of `A ⊗ B`, `C` and `D` with the brackets on the left is `((A ⊗ B) ⊗ C) ⊗ D`. -/
theorem tensorFirst_comp_left : (tensorFirst T).comp (tensorLeftAssoc T) = bracketing₁ T := by
  rw [tensorLeftAssoc, ← comp_assoc, prod_comp_prod, comp_id]; rfl

/-- The product of `A`, `B ⊗ C` and `D` with the brackets on the left is `(A ⊗ (B ⊗ C)) ⊗ D`. -/
theorem tensorMiddle_comp_left : (tensorMiddle T).comp (tensorLeftAssoc T) = bracketing₂ T := by
  rw [tensorLeftAssoc, ← comp_assoc, tensorMiddle, prod_comp_prod, comp_assoc, comp_id]; rfl

/-- The product of `A`, `B ⊗ C` and `D` with the brackets on the right is `A ⊗ ((B ⊗ C) ⊗ D)`. -/
theorem tensorMiddle_comp_right : (tensorMiddle T).comp (tensorRightAssoc T) = bracketing₃ T := by
  have h : tensorMiddle T = ((Prod.reassoc M M M).toPseudofunctor.prod (Pseudofunctor.id M)).comp
      (((Pseudofunctor.id M).prod T).prod (Pseudofunctor.id M)) := by
    rw [prod_comp_prod, comp_id]; rfl
  rw [tensorRightAssoc, ← comp_assoc, h, comp_assoc _ _ (Prod.reassoc M M M).toPseudofunctor,
    reassoc_natural, ← comp_assoc, ← comp_assoc,
    comp_assoc _ ((Pseudofunctor.id M).prod (T.prod (Pseudofunctor.id M)))
      ((Pseudofunctor.id M).prod T), prod_comp_prod, comp_id, comp_assoc]
  rfl

/-- The product of `A ⊗ B`, `C` and `D` with the brackets on the right is `(A ⊗ B) ⊗ (C ⊗ D)`. -/
theorem tensorFirst_comp_right : (tensorFirst T).comp (tensorRightAssoc T) = bracketing₅ T := by
  rw [bracketing₅, tensorRightAssoc, ← comp_assoc, reassoc_natural, tensorLast, tensorLeftAssoc,
    comp_assoc, comp_assoc]
  congr 1
  rw [← comp_assoc, ← comp_assoc, prod_comp_prod, prod_comp_prod, id_comp, comp_id]
  exact congrArg (fun F => (T.prod F).comp T) (id_comp T)

/-- The product of `A`, `B` and `C ⊗ D` with the brackets on the right is `A ⊗ (B ⊗ (C ⊗ D))`. -/
theorem tensorLast_comp_right : (tensorLast T).comp (tensorRightAssoc T) = bracketing₄ T := by
  have h : ((Pseudofunctor.id (M × M)).prod T).comp (Prod.reassoc M M M).toPseudofunctor =
      (Prod.reassoc M M (M × M)).toPseudofunctor.comp
        ((Pseudofunctor.id M).prod ((Pseudofunctor.id M).prod T)) :=
    reassoc_natural (Pseudofunctor.id M) (Pseudofunctor.id M) T
  have h' : (Pseudofunctor.id M).prod (tensorRightAssoc T) =
      ((Pseudofunctor.id M).prod (Prod.reassoc M M M).toPseudofunctor).comp
        (((Pseudofunctor.id M).prod ((Pseudofunctor.id M).prod T)).comp
          ((Pseudofunctor.id M).prod T)) := by
    rw [prod_comp_prod, prod_comp_prod, comp_id, comp_id]; rfl
  rw [tensorRightAssoc, ← comp_assoc, tensorLast,
    comp_assoc _ _ (Prod.reassoc M M M).toPseudofunctor, h,
    ← comp_assoc (Prod.reassoc (M × M) M M).toPseudofunctor, reassoc_pentagon, comp_assoc,
    comp_assoc, comp_assoc, bracketing₄, h', shift, comp_assoc, comp_assoc, comp_assoc]

end Bracketings

variable (S : TensorAssociator M)

/-- The edge `a_{A,B,C} ⊗ D` of the pentagon: the product of `a` with the identity transformation,
followed by `⊗`. -/
def edge₁ : bracketing₁ S.tensor ⟶ bracketing₂ S.tensor :=
  postWhisker (prodTransformation S.associator.hom (𝟙 (Pseudofunctor.id M))) S.tensor

/-- The edge `a_{A,B⊗C,D}` of the pentagon: the transformation `a` along `tensorMiddle`. -/
def edge₂ : bracketing₂ S.tensor ⟶ bracketing₃ S.tensor :=
  recast (preWhisker (tensorMiddle S.tensor) S.associator.hom) (tensorMiddle_comp_left _)
    (tensorMiddle_comp_right _) (fun X => S.assocApp X.1.1.1 (S.tensorObj X.1.1.2 X.1.2) X.2)
    (fun f => S.assocNat f.1.1.1 (S.tensorHom f.1.1.2 f.1.2) f.2) HEq.rfl HEq.rfl

/-- The edge `A ⊗ a_{B,C,D}` of the pentagon: the product of the identity transformation with `a`,
followed by `⊗`. -/
def edge₃ : bracketing₃ S.tensor ⟶ bracketing₄ S.tensor :=
  preWhisker (shift M)
    (postWhisker (prodTransformation (𝟙 (Pseudofunctor.id M)) S.associator.hom) S.tensor)

/-- The edge `a_{A⊗B,C,D}` of the pentagon: the transformation `a` along `tensorFirst`. -/
def edge₄ : bracketing₁ S.tensor ⟶ bracketing₅ S.tensor :=
  recast (preWhisker (tensorFirst S.tensor) S.associator.hom) (tensorFirst_comp_left _)
    (tensorFirst_comp_right _) (fun X => S.assocApp (S.tensorObj X.1.1.1 X.1.1.2) X.1.2 X.2)
    (fun f => S.assocNat (S.tensorHom f.1.1.1 f.1.1.2) f.1.2 f.2) HEq.rfl HEq.rfl

/-- The edge `a_{A,B,C⊗D}` of the pentagon: the transformation `a` along `tensorLast`. -/
def edge₅ : bracketing₅ S.tensor ⟶ bracketing₄ S.tensor :=
  recast (preWhisker (tensorLast S.tensor) S.associator.hom) rfl (tensorLast_comp_right _)
    (fun X => S.assocApp X.1.1.1 X.1.1.2 (S.tensorObj X.1.2 X.2))
    (fun f => S.assocNat f.1.1.1 f.1.1.2 (S.tensorHom f.1.2 f.2)) HEq.rfl HEq.rfl

variable {A B C D A' B' C' D' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') (k : D ⟶ D')

/-- The naturality cells of the composite of the three edges are the squares of the library. -/
theorem longSide_naturality :
    (edge₁ S ≫ edge₂ S ≫ edge₃ S).naturality (((f ×ₘ g) ×ₘ h) ×ₘ k) =
      S.pentagonSourceNat f g h k :=
  rfl

/-- The naturality cells of the composite of the two edges are the squares of the library. -/
theorem shortSide_naturality :
    (edge₄ S ≫ edge₅ S).naturality (((f ×ₘ g) ×ₘ h) ×ₘ k) = S.pentagonTargetNat f g h k :=
  rfl

/-- **Pentagonators are the invertible modifications between the two sides of the pentagon.** -/
def pentagonatorEquiv : Pentagonator S ≃ (edge₁ S ≫ edge₂ S ≫ edge₃ S ≅ edge₄ S ≫ edge₅ S) where
  toFun π := isoMk (fun X => (π.app X.1.1.1 X.1.1.2 X.1.2 X.2 :
      (edge₁ S ≫ edge₂ S ≫ edge₃ S).app X ≅ (edge₄ S ≫ edge₅ S).app X)) fun f => by
    have h := π.naturality f.1.1.1 f.1.1.2 f.1.2 f.2
    rw [← longSide_naturality, ← shortSide_naturality] at h
    exact h
  invFun e :=
    { app A B C D := appIso e (((A, B), C), D)
      naturality f g h k := by
        have h' := e.hom.as.naturality (((f ×ₘ g) ×ₘ h) ×ₘ k)
        rw [longSide_naturality, shortSide_naturality] at h'
        exact h' }
  left_inv _ := rfl
  right_inv _ := rfl

end Checks.MonoidalBicategory
