import Canon.Lemmas.CategoryTheory.KaroubiRigid

/-!
# Left duals in the Karoubi envelope

Let `C` be a monoidal category in which every object has a left dual. An object `(X, p)` of the
Karoubi envelope of `C`, for its monoidal structure `Karoubi.monoidalCategory`, has the left dual
`(ᘁX, ᘁp)`, where `ᘁp` is the left mate of the idempotent `p`: the object `ᘁX` has the right
dual `X`, the right mate of `ᘁp` is `p`, and the exact pairing is the one of
`Canon.Lemmas.CategoryTheory.KaroubiRigid` for `(ᘁX, ᘁp)`.

## Main definitions

* `CategoryTheory.rightAdjointMate_leftAdjointMate`: the right mate of the left mate of a
  morphism is the morphism.
* `CategoryTheory.Idempotents.Karoubi.leftDualObj P`: the object `(ᘁX, ᘁp)` for `P = (X, p)`.
* `CategoryTheory.Idempotents.Karoubi.exactPairingLeft P`: the exact pairing of
  `leftDualObj P` and `P`.
* `CategoryTheory.Idempotents.Karoubi.leftRigidCategory`,
  `CategoryTheory.Idempotents.Karoubi.rigidCategory`: the Karoubi envelope of a left rigid
  monoidal category is left rigid, and that of a rigid one is rigid. They are definitions and not
  instances, as the monoidal structure of the envelope.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The right mate of the left mate of a morphism is the morphism: a morphism is recovered
from its left mate by a coevaluation and an evaluation. -/
theorem rightAdjointMate_leftAdjointMate {X Y : C} [HasLeftDual X] [HasLeftDual Y]
    (f : X ⟶ Y) : ((ᘁf)ᘁ : X ⟶ Y) = f := by
  unfold rightAdjointMate
  change (ρ_ X).inv ≫ X ◁ η_ (ᘁY) Y ≫ X ◁ (ᘁf) ▷ Y ≫ (α_ X (ᘁX) Y).inv ≫ ε_ (ᘁX) X ▷ Y ≫
    (λ_ Y).hom = f
  rw [← whiskerLeft_comp_assoc, coevaluation_comp_leftAdjointMate, whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality,
    ExactPairing.coevaluation_evaluation_assoc]
  simp

namespace Idempotents.Karoubi

attribute [local instance] monoidalCategoryStruct monoidalCategory

/-- The left mate of an idempotent is an idempotent. -/
theorem leftAdjointMate_idem {X : C} [HasLeftDual X] {p : X ⟶ X} (hp : p ≫ p = p) :
    (ᘁp) ≫ (ᘁp) = ᘁp := by
  rw [← comp_leftAdjointMate, hp]

variable [LeftRigidCategory C]

/-- The left dual of an object `(X, p)` of the Karoubi envelope of a left rigid monoidal
category: the left dual of `X` with the left mate of the idempotent `p`. -/
@[simps]
def leftDualObj (P : Karoubi C) : Karoubi C where
  X := ᘁP.X
  p := ᘁP.p
  idem := leftAdjointMate_idem P.idem

/-- The exact pairing of `(ᘁX, ᘁp)` and an object `(X, p)` of the Karoubi envelope: the
coevaluation is `η_ (ᘁX) X ≫ (ᘁp ⊗ₘ p)` and the evaluation is `(p ⊗ₘ ᘁp) ≫ ε_ (ᘁX) X`. -/
@[instance_reducible]
def exactPairingLeft (P : Karoubi C) : ExactPairing (leftDualObj P) P where
  coevaluation' :=
    { f := η_ (ᘁP.X) P.X ≫ ((ᘁP.p) ⊗ₘ P.p)
      comm := by
        change 𝟙 (𝟙_ C) ≫ (η_ (ᘁP.X) P.X ≫ ((ᘁP.p) ⊗ₘ P.p)) ≫ ((ᘁP.p) ⊗ₘ P.p) =
          η_ (ᘁP.X) P.X ≫ ((ᘁP.p) ⊗ₘ P.p)
        rw [Category.id_comp, Category.assoc, tensorHom_comp_tensorHom, P.idem,
          leftAdjointMate_idem P.idem] }
  evaluation' :=
    { f := (P.p ⊗ₘ (ᘁP.p)) ≫ ε_ (ᘁP.X) P.X
      comm := by
        change (P.p ⊗ₘ (ᘁP.p)) ≫ ((P.p ⊗ₘ (ᘁP.p)) ≫ ε_ (ᘁP.X) P.X) ≫ 𝟙 (𝟙_ C) =
          (P.p ⊗ₘ (ᘁP.p)) ≫ ε_ (ᘁP.X) P.X
        rw [Category.comp_id, tensorHom_comp_tensorHom_assoc, P.idem,
          leftAdjointMate_idem P.idem] }
  coevaluation_evaluation' := by
    have h := mate_zigzag (X := ᘁP.X) (p := ᘁP.p) (leftAdjointMate_idem P.idem)
    rw [rightAdjointMate_leftAdjointMate] at h
    exact Hom.ext h
  evaluation_coevaluation' := by
    have h := zigzag_of_idem (X := ᘁP.X) (p := ᘁP.p) (leftAdjointMate_idem P.idem)
    rw [rightAdjointMate_leftAdjointMate] at h
    exact Hom.ext h

/-- The Karoubi envelope of a left rigid monoidal category is left rigid. -/
@[instance_reducible]
noncomputable def leftRigidCategory : LeftRigidCategory (Karoubi C) where
  leftDual P := { leftDual := leftDualObj P, exact := exactPairingLeft P }

/-- The Karoubi envelope of a rigid monoidal category is rigid. -/
@[instance_reducible]
noncomputable def rigidCategory {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] : RigidCategory (Karoubi C) :=
  { rightRigidCategory, leftRigidCategory with }

end Idempotents.Karoubi

end CategoryTheory
