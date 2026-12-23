import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.Lemmas.Bicategory.LocallyDiscreteCells

/-!
# The locally discrete bicategory of a monoidal category

For a monoidal category `C`, the locally discrete bicategory `LocallyDiscrete C` (the objects and
morphisms of `C`, and only identity 2-cells) is a monoidal bicategory: the tensor product, unit,
associator and unitors are those of `C`, and every structure 2-cell is one of the coherence
identities of `C`.
-/

universe v u

open CategoryTheory Bicategory MonoidalCategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.LocallyDiscrete

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The tensor homomorphism with the associator of `C` as its associator equivalence. -/
def tensorAssociator : TensorAssociator (LocallyDiscrete C) where
  tensor := tensorPseudofunctor C
  associator := equivOfNatIso (fun X => α_ X.1.1.as X.1.2.as X.2.as) (fun f => by
    exact associator_naturality f.1.1.as f.1.2.as f.2.as)

/-- The pentagonator of `LocallyDiscrete C`: the pentagon identity of `C`. -/
def pentagonator : Pentagonator (tensorAssociator C) where
  app A B D E := isoOfEq (by
    show ((α_ A.as B.as D.as).hom ⊗ₘ 𝟙 E.as) ≫ (α_ A.as (B.as ⊗ D.as) E.as).hom ≫
      (𝟙 A.as ⊗ₘ (α_ B.as D.as E.as).hom) = (α_ (A.as ⊗ B.as) D.as E.as).hom ≫
        (α_ A.as B.as (D.as ⊗ E.as)).hom
    rw [tensorHom_id, id_tensorHom, MonoidalCategory.pentagon])
  naturality := by intros; exact Subsingleton.elim _ _

/-- The pentagonator of `LocallyDiscrete C` satisfies the associahedron axiom. -/
theorem pentagonator_associahedron : (pentagonator C).Associahedron := by
  intro _ _ _ _ _
  exact Subsingleton.elim _ _

/-- The unit of `LocallyDiscrete C`: the unit object of `C` with its two unitors. -/
def tensorUnit : TensorUnit (tensorAssociator C) where
  unit := ⟨𝟙_ C⟩
  leftUnitor := equivOfNatIso (fun X => λ_ X.as) (fun {a b} f => by
    show (𝟙 (𝟙_ C) ⊗ₘ f.as) ≫ (λ_ b.as).hom = (λ_ a.as).hom ≫ f.as
    rw [id_tensorHom, MonoidalCategory.leftUnitor_naturality])
  rightUnitor := equivOfNatIso (fun X => ρ_ X.as) (fun {a b} f => by
    show (f.as ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ b.as).hom = (ρ_ a.as).hom ≫ f.as
    rw [tensorHom_id, MonoidalCategory.rightUnitor_naturality])

/-- The 2-unitors of `LocallyDiscrete C`: the three triangle identities of `C`. -/
def twoUnitors : TwoUnitors (tensorUnit C) :=
  TwoUnitors.ofInverse
    (leftApp := fun A B => isoOfEq (by
      show (α_ (𝟙_ C) A.as B.as).hom ≫ (λ_ (A.as ⊗ B.as)).hom = (λ_ A.as).hom ⊗ₘ 𝟙 B.as
      rw [tensorHom_id, MonoidalCategory.leftUnitor_tensor_hom, Iso.hom_inv_id_assoc]))
    (left_naturality := by intros; exact Subsingleton.elim _ _)
    (middleApp := fun A B => isoOfEq (by
      show (α_ A.as (𝟙_ C) B.as).hom ≫ (𝟙 A.as ⊗ₘ (λ_ B.as).hom) = (ρ_ A.as).hom ⊗ₘ 𝟙 B.as
      rw [tensorHom_id, id_tensorHom, MonoidalCategory.triangle]))
    (middle_naturality := by intros; exact Subsingleton.elim _ _)
    (rightApp := fun A B => isoOfEq (by
      show (α_ A.as B.as (𝟙_ C)).hom ≫ (𝟙 A.as ⊗ₘ (ρ_ B.as).hom) = (ρ_ (A.as ⊗ B.as)).hom
      rw [id_tensorHom, MonoidalCategory.rightUnitor_tensor_hom]))
    (right_naturality := by intros; exact Subsingleton.elim _ _)

/-- The monoidal bicategory `LocallyDiscrete C` of a monoidal category `C`. -/
def monoidalBicategory : MonoidalBicategory (LocallyDiscrete C) where
  toTensorAssociator := tensorAssociator C
  pentagonator := pentagonator C
  associahedron := pentagonator_associahedron C
  tensorUnit := tensorUnit C
  twoUnitors := twoUnitors C
  unitPrism₂ := by intro _ _ _; exact Subsingleton.elim _ _
  unitPrism₃ := by intro _ _ _; exact Subsingleton.elim _ _

end CategoryTheory.LocallyDiscrete
