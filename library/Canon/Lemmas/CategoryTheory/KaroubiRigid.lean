/-
The Karoubi envelope of a right rigid monoidal category is right rigid.
-/
import Canon.Lemmas.CategoryTheory.KaroubiMonoidal
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Duals in the Karoubi envelope

Let `C` be a monoidal category in which every object has a right dual. An object `(X, p)` of the
Karoubi envelope of `C`, for its monoidal structure `Karoubi.monoidalCategory`, has the right dual
`(Xᘁ, pᘁ)`, where `pᘁ` is the mate of the idempotent `p`. The coevaluation is
`η_ X Xᘁ ≫ (p ⊗ₘ pᘁ)` and the evaluation is `(pᘁ ⊗ₘ p) ≫ ε_ X Xᘁ`.

## Main definitions

* `CategoryTheory.Idempotents.Karoubi.rightDualObj P`: the object `(Xᘁ, pᘁ)` for `P = (X, p)`.
* `CategoryTheory.Idempotents.Karoubi.exactPairing P`: the exact pairing of `P` and
  `rightDualObj P`.
* `CategoryTheory.Idempotents.Karoubi.rightRigidCategory`: the Karoubi envelope of a right rigid
  monoidal category is right rigid. It is a definition and not an instance, as the monoidal
  structure of the envelope.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory.Idempotents.Karoubi

attribute [local instance] monoidalCategoryStruct monoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Mate

variable {X : C} [HasRightDual X] {p : X ⟶ X}

/-- The mate of an idempotent is an idempotent. -/
theorem rightAdjointMate_idem (hp : p ≫ p = p) : pᘁ ≫ pᘁ = pᘁ := by
  rw [← comp_rightAdjointMate, hp]

/-- The coevaluation cut down by an idempotent and its mate is the coevaluation followed by the
mate alone. -/
theorem coevaluation_comp_tensorHom_mate (hp : p ≫ p = p) :
    η_ X Xᘁ ≫ (p ⊗ₘ pᘁ) = η_ X Xᘁ ≫ X ◁ pᘁ := by
  rw [tensorHom_def, ← coevaluation_comp_rightAdjointMate_assoc, ← whiskerLeft_comp,
    rightAdjointMate_idem hp]

/-- The coevaluation cut down by an idempotent and its mate is the coevaluation followed by the
idempotent alone. -/
theorem coevaluation_comp_tensorHom_mate' (hp : p ≫ p = p) :
    η_ X Xᘁ ≫ (p ⊗ₘ pᘁ) = η_ X Xᘁ ≫ p ▷ Xᘁ := by
  rw [coevaluation_comp_tensorHom_mate hp, coevaluation_comp_rightAdjointMate]

/-- The evaluation cut down by an idempotent and its mate is the mate alone followed by the
evaluation. -/
theorem mate_tensorHom_comp_evaluation (hp : p ≫ p = p) :
    (pᘁ ⊗ₘ p) ≫ ε_ X Xᘁ = pᘁ ▷ X ≫ ε_ X Xᘁ := by
  rw [tensorHom_def, Category.assoc, ← rightAdjointMate_comp_evaluation, ← comp_whiskerRight_assoc,
    rightAdjointMate_idem hp]

/-- The evaluation cut down by an idempotent and its mate is the idempotent alone followed by the
evaluation. -/
theorem mate_tensorHom_comp_evaluation' (hp : p ≫ p = p) :
    (pᘁ ⊗ₘ p) ≫ ε_ X Xᘁ = Xᘁ ◁ p ≫ ε_ X Xᘁ := by
  rw [mate_tensorHom_comp_evaluation hp, rightAdjointMate_comp_evaluation]

/-- The zigzag identity on the dual, cut down by the mate of an idempotent. -/
theorem mate_zigzag (hp : p ≫ p = p) :
    (pᘁ ⊗ₘ (η_ X Xᘁ ≫ (p ⊗ₘ pᘁ))) ≫ ((pᘁ ⊗ₘ (p ⊗ₘ pᘁ)) ≫ (α_ Xᘁ X Xᘁ).inv) ≫
        (((pᘁ ⊗ₘ p) ≫ ε_ X Xᘁ) ⊗ₘ pᘁ) =
      (pᘁ ▷ 𝟙_ C ≫ (ρ_ Xᘁ).hom) ≫ pᘁ ≫ (λ_ Xᘁ).inv := by
  have hq := rightAdjointMate_idem hp
  have h1 : (pᘁ ⊗ₘ (η_ X Xᘁ ≫ (p ⊗ₘ pᘁ))) ≫ (pᘁ ⊗ₘ (p ⊗ₘ pᘁ)) =
      pᘁ ⊗ₘ (η_ X Xᘁ ≫ X ◁ pᘁ) := by
    rw [tensorHom_comp_tensorHom, hq, Category.assoc, tensorHom_comp_tensorHom, hp, hq,
      coevaluation_comp_tensorHom_mate hp]
  calc (pᘁ ⊗ₘ (η_ X Xᘁ ≫ (p ⊗ₘ pᘁ))) ≫ ((pᘁ ⊗ₘ (p ⊗ₘ pᘁ)) ≫ (α_ Xᘁ X Xᘁ).inv) ≫
        (((pᘁ ⊗ₘ p) ≫ ε_ X Xᘁ) ⊗ₘ pᘁ)
      = ((pᘁ ⊗ₘ (η_ X Xᘁ ≫ (p ⊗ₘ pᘁ))) ≫ (pᘁ ⊗ₘ (p ⊗ₘ pᘁ))) ≫ (α_ Xᘁ X Xᘁ).inv ≫
          (((pᘁ ⊗ₘ p) ≫ ε_ X Xᘁ) ⊗ₘ pᘁ) := by
        simp only [Category.assoc]
    _ = (pᘁ ⊗ₘ (η_ X Xᘁ ≫ X ◁ pᘁ)) ≫ (α_ Xᘁ X Xᘁ).inv ≫ ((pᘁ ▷ X ≫ ε_ X Xᘁ) ⊗ₘ pᘁ) := by
        rw [h1, mate_tensorHom_comp_evaluation hp]
    _ = 𝟙 _ ⊗≫ pᘁ ▷ 𝟙_ C ≫ Xᘁ ◁ η_ X Xᘁ ⊗≫ (Xᘁ ◁ X ◁ pᘁ ≫ pᘁ ▷ (X ⊗ Xᘁ)) ⊗≫
          ε_ X Xᘁ ▷ Xᘁ ≫ 𝟙_ C ◁ pᘁ ⊗≫ 𝟙 _ := by
        rw [tensorHom_def, tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ pᘁ ▷ 𝟙_ C ≫ Xᘁ ◁ η_ X Xᘁ ⊗≫ (pᘁ ▷ (X ⊗ Xᘁ) ≫ Xᘁ ◁ X ◁ pᘁ) ⊗≫
          ε_ X Xᘁ ▷ Xᘁ ≫ 𝟙_ C ◁ pᘁ ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ pᘁ ▷ 𝟙_ C ≫ (Xᘁ ◁ η_ X Xᘁ ≫ pᘁ ▷ (X ⊗ Xᘁ)) ⊗≫
          ((Xᘁ ⊗ X) ◁ pᘁ ≫ ε_ X Xᘁ ▷ Xᘁ) ≫ 𝟙_ C ◁ pᘁ ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ pᘁ ▷ 𝟙_ C ≫ (pᘁ ▷ 𝟙_ C ≫ Xᘁ ◁ η_ X Xᘁ) ⊗≫
          (ε_ X Xᘁ ▷ Xᘁ ≫ 𝟙_ C ◁ pᘁ) ≫ 𝟙_ C ◁ pᘁ ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, whisker_exchange]
    _ = (pᘁ ≫ pᘁ) ▷ 𝟙_ C ≫ (Xᘁ ◁ η_ X Xᘁ ≫ (α_ Xᘁ X Xᘁ).inv ≫ ε_ X Xᘁ ▷ Xᘁ) ≫
          𝟙_ C ◁ (pᘁ ≫ pᘁ) := by
        monoidal
    _ = (pᘁ ▷ 𝟙_ C ≫ (ρ_ Xᘁ).hom) ≫ pᘁ ≫ (λ_ Xᘁ).inv := by
        rw [hq, ExactPairing.coevaluation_evaluation]
        monoidal

/-- The zigzag identity on the object, cut down by an idempotent. -/
theorem zigzag_of_idem (hp : p ≫ p = p) :
    ((η_ X Xᘁ ≫ (p ⊗ₘ pᘁ)) ⊗ₘ p) ≫ (((p ⊗ₘ pᘁ) ⊗ₘ p) ≫ (α_ X Xᘁ X).hom) ≫
        (p ⊗ₘ ((pᘁ ⊗ₘ p) ≫ ε_ X Xᘁ)) =
      (𝟙_ C ◁ p ≫ (λ_ X).hom) ≫ p ≫ (ρ_ X).inv := by
  have hq := rightAdjointMate_idem hp
  have h1 : ((η_ X Xᘁ ≫ (p ⊗ₘ pᘁ)) ⊗ₘ p) ≫ ((p ⊗ₘ pᘁ) ⊗ₘ p) =
      (η_ X Xᘁ ≫ p ▷ Xᘁ) ⊗ₘ p := by
    rw [tensorHom_comp_tensorHom, hp, Category.assoc, tensorHom_comp_tensorHom, hp, hq,
      coevaluation_comp_tensorHom_mate' hp]
  calc ((η_ X Xᘁ ≫ (p ⊗ₘ pᘁ)) ⊗ₘ p) ≫ (((p ⊗ₘ pᘁ) ⊗ₘ p) ≫ (α_ X Xᘁ X).hom) ≫
        (p ⊗ₘ ((pᘁ ⊗ₘ p) ≫ ε_ X Xᘁ))
      = (((η_ X Xᘁ ≫ (p ⊗ₘ pᘁ)) ⊗ₘ p) ≫ ((p ⊗ₘ pᘁ) ⊗ₘ p)) ≫ (α_ X Xᘁ X).hom ≫
          (p ⊗ₘ ((pᘁ ⊗ₘ p) ≫ ε_ X Xᘁ)) := by
        simp only [Category.assoc]
    _ = ((η_ X Xᘁ ≫ p ▷ Xᘁ) ⊗ₘ p) ≫ (α_ X Xᘁ X).hom ≫ (p ⊗ₘ (Xᘁ ◁ p ≫ ε_ X Xᘁ)) := by
        rw [h1, mate_tensorHom_comp_evaluation' hp]
    _ = 𝟙 _ ⊗≫ 𝟙_ C ◁ p ≫ η_ X Xᘁ ▷ X ⊗≫ (p ▷ (Xᘁ ⊗ X) ≫ X ◁ Xᘁ ◁ p) ⊗≫
          X ◁ ε_ X Xᘁ ≫ p ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
        rw [tensorHom_def', tensorHom_def']
        monoidal
    _ = 𝟙 _ ⊗≫ 𝟙_ C ◁ p ≫ η_ X Xᘁ ▷ X ⊗≫ (X ◁ Xᘁ ◁ p ≫ p ▷ (Xᘁ ⊗ X)) ⊗≫
          X ◁ ε_ X Xᘁ ≫ p ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ 𝟙_ C ◁ p ≫ (η_ X Xᘁ ▷ X ≫ (X ⊗ Xᘁ) ◁ p) ⊗≫
          (p ▷ (Xᘁ ⊗ X) ≫ X ◁ ε_ X Xᘁ) ≫ p ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ 𝟙_ C ◁ p ≫ (𝟙_ C ◁ p ≫ η_ X Xᘁ ▷ X) ⊗≫
          (X ◁ ε_ X Xᘁ ≫ p ▷ 𝟙_ C) ≫ p ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, ← whisker_exchange]
    _ = 𝟙_ C ◁ (p ≫ p) ≫ (η_ X Xᘁ ▷ X ≫ (α_ X Xᘁ X).hom ≫ X ◁ ε_ X Xᘁ) ≫
          (p ≫ p) ▷ 𝟙_ C := by
        monoidal
    _ = (𝟙_ C ◁ p ≫ (λ_ X).hom) ≫ p ≫ (ρ_ X).inv := by
        rw [hp, ExactPairing.evaluation_coevaluation]
        monoidal

end Mate

variable [RightRigidCategory C]

/-- The right dual of an object `(X, p)` of the Karoubi envelope of a right rigid monoidal
category: the right dual of `X` with the mate of the idempotent `p`. -/
@[simps]
def rightDualObj (P : Karoubi C) : Karoubi C where
  X := P.Xᘁ
  p := P.pᘁ
  idem := rightAdjointMate_idem P.idem

/-- The exact pairing of an object `(X, p)` of the Karoubi envelope and `(Xᘁ, pᘁ)`: the
coevaluation is `η_ X Xᘁ ≫ (p ⊗ₘ pᘁ)` and the evaluation is `(pᘁ ⊗ₘ p) ≫ ε_ X Xᘁ`. -/
@[instance_reducible]
def exactPairing (P : Karoubi C) : ExactPairing P (rightDualObj P) where
  coevaluation' :=
    { f := η_ P.X P.Xᘁ ≫ (P.p ⊗ₘ P.pᘁ)
      comm := by
        change 𝟙 (𝟙_ C) ≫ (η_ P.X P.Xᘁ ≫ (P.p ⊗ₘ P.pᘁ)) ≫ (P.p ⊗ₘ P.pᘁ) =
          η_ P.X P.Xᘁ ≫ (P.p ⊗ₘ P.pᘁ)
        rw [Category.id_comp, Category.assoc, tensorHom_comp_tensorHom, P.idem,
          rightAdjointMate_idem P.idem] }
  evaluation' :=
    { f := (P.pᘁ ⊗ₘ P.p) ≫ ε_ P.X P.Xᘁ
      comm := by
        change (P.pᘁ ⊗ₘ P.p) ≫ ((P.pᘁ ⊗ₘ P.p) ≫ ε_ P.X P.Xᘁ) ≫ 𝟙 (𝟙_ C) =
          (P.pᘁ ⊗ₘ P.p) ≫ ε_ P.X P.Xᘁ
        rw [Category.comp_id, tensorHom_comp_tensorHom_assoc, P.idem,
          rightAdjointMate_idem P.idem] }
  coevaluation_evaluation' := Hom.ext (mate_zigzag P.idem)
  evaluation_coevaluation' := Hom.ext (zigzag_of_idem P.idem)

/-- The Karoubi envelope of a right rigid monoidal category is right rigid. -/
@[instance_reducible]
noncomputable def rightRigidCategory : RightRigidCategory (Karoubi C) where
  rightDual P := { rightDual := rightDualObj P, exact := exactPairing P }

end CategoryTheory.Idempotents.Karoubi
