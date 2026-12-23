/-
Markings of the structure 1-cells of a monoidal bicategory at pointed objects.
-/
import Canon.Lemmas.ComplementaryLemmas.UnitCoherence.Naturality

/-!
# The structure 1-cells at pointed objects

The associator, the unitors and the braiding at the unit object, once marked, mark all their
components at pointed objects, and their naturality squares have degree one.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace ComplementaryLemmas.UnitCoherence

open Pointed (point)
open Marked (mark)

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M}

/-- A marking of the associator at the unit object. -/
class AssocMark (U : TensorUnit S) where
  /-- The marking. -/
  marked (U) : Marked U.unit (S.assocApp U.unit U.unit U.unit)

variable {U : TensorUnit S} {X X' Y Y' Z Z' : M} [Pointed U.unit X] [Pointed U.unit X']
  [Pointed U.unit Y] [Pointed U.unit Y'] [Pointed U.unit Z] [Pointed U.unit Z'] [UnitorMark U]

section Associator

variable [AssocMark U]

/-- The components of the associator are marked. -/
instance markedAssoc (X Y Z : M) [Pointed U.unit X] [Pointed U.unit Y] [Pointed U.unit Z] :
    Marked U.unit (S.assocApp X Y Z) :=
  letI := AssocMark.marked U
  markOfSquare (S.assocNat (point U.unit X) (point U.unit Y) (point U.unit Z))

/-- The naturality squares of the associator have degree one. -/
@[simp] theorem deg_assocNat_hom (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') [Marked U.unit f]
    [Marked U.unit g] [Marked U.unit h] : deg U.unit (S.assocNat f g h).hom = 1 := by
  have n (X Y Z : M) [Pointed U.unit X] [Pointed U.unit Y] [Pointed U.unit Z] :
      letI := AssocMark.marked U
      deg U.unit (S.assocNat (point U.unit X) (point U.unit Y) (point U.unit Z)).hom = 1 :=
    letI := AssocMark.marked U
    deg_markOfSquare (S.assocNat (point U.unit X) (point U.unit Y) (point U.unit Z))
  have e := naturality_triangle S.associator.hom
    (show ((X, Y), Z) ⟶ ((X', Y'), Z') from (f ×ₘ g) ×ₘ h)
    (t := (point U.unit X ×ₘ point U.unit Y) ×ₘ point U.unit Z)
    (t' := (point U.unit X' ×ₘ point U.unit Y') ×ₘ point U.unit Z')
    (((mark U.unit f).hom ×ₘ (mark U.unit g).hom) ×ₘ (mark U.unit h).hom)
  let _ := AssocMark.marked U
  refine deg_square (n₁ := S.assocNat (point U.unit X) (point U.unit Y) (point U.unit Z))
    (n₂ := S.assocNat (point U.unit X') (point U.unit Y') (point U.unit Z'))
    (φ := ((tensorator S.tensor (S.tensorHom f g) (S.tensorHom (point U.unit X')
      (point U.unit Y')) h (point U.unit Z')).hom ≫ tensorMap₂ S.tensor
        (tensorator S.tensor f (point U.unit X') g (point U.unit Y')).hom (𝟙 _)) ≫
        tensorMap₂ S.tensor (tensorMap₂ S.tensor (mark U.unit f).hom (mark U.unit g).hom)
          (mark U.unit h).hom)
    (ψ := (((tensorator S.tensor f (point U.unit X') (S.tensorHom g h) (S.tensorHom
      (point U.unit Y') (point U.unit Z'))).hom ≫ tensorMap₂ S.tensor (𝟙 _)
        (tensorator S.tensor g (point U.unit Y') h (point U.unit Z')).hom) ≫
        tensorMap₂ S.tensor (𝟙 _) (tensorMap₂ S.tensor (𝟙 _) (𝟙 _))) ≫
        tensorMap₂ S.tensor (mark U.unit f).hom
          (tensorMap₂ S.tensor (mark U.unit g).hom (mark U.unit h).hom))
    e (n X Y Z) (n X' Y' Z') ?_ ?_ <;> simp

end Associator

section Unitors

variable (U) in
/-- The marking of the left unitor at the unit object. -/
@[reducible] def markedLeftUnit : Marked U.unit (U.lApp U.unit) :=
  ⟨ρ_ _ ≪≫ (λ_ _).symm ≪≫ whiskerRightIso (S.tensorIdIso U.unit U.unit).symm _⟩

variable (U) in
/-- The marking of the right unitor at the unit object. -/
@[reducible] def markedRightUnit : Marked U.unit (U.rApp U.unit) :=
  ⟨ρ_ _ ≪≫ UnitorMark.iso U ≪≫ (λ_ _).symm ≪≫
    whiskerRightIso (S.tensorIdIso U.unit U.unit).symm _⟩

/-- The components of the left unitor are marked. -/
instance markedLeftUnitor (X : M) [Pointed U.unit X] : Marked U.unit (U.lApp X) :=
  letI := markedLeftUnit U
  markOfSquare (U.lNat (point U.unit X))

/-- The components of the right unitor are marked. -/
instance markedRightUnitor (X : M) [Pointed U.unit X] : Marked U.unit (U.rApp X) :=
  letI := markedRightUnit U
  markOfSquare (U.rNat (point U.unit X))

/-- The naturality squares of the left unitor have degree one. -/
@[simp] theorem deg_lNat_hom (f : X ⟶ X') [Marked U.unit f] : deg U.unit (U.lNat f).hom = 1 := by
  have n (X : M) [Pointed U.unit X] : letI := markedLeftUnit U
      deg U.unit (U.lNat (point U.unit X)).hom = 1 :=
    letI := markedLeftUnit U
    deg_markOfSquare (U.lNat (point U.unit X))
  have e := naturality_triangle U.leftUnitor.hom f (mark U.unit f).hom
  let _ := markedLeftUnit U
  refine deg_square (n₁ := U.lNat (point U.unit X)) (n₂ := U.lNat (point U.unit X'))
    (φ := ((tensorator S.tensor (𝟙 U.unit) (𝟙 U.unit) f (point U.unit X')).hom ≫
      tensorMap₂ S.tensor (ρ_ (𝟙 U.unit)).hom (𝟙 _)) ≫
        tensorMap₂ S.tensor (𝟙 _) (mark U.unit f).hom)
    (ψ := 𝟙 _ ≫ (mark U.unit f).hom) e (n X) (n X') ?_ ?_ <;> simp

/-- The naturality squares of the right unitor have degree one. -/
@[simp] theorem deg_rNat_hom (f : X ⟶ X') [Marked U.unit f] : deg U.unit (U.rNat f).hom = 1 := by
  have n (X : M) [Pointed U.unit X] : letI := markedRightUnit U
      deg U.unit (U.rNat (point U.unit X)).hom = 1 :=
    letI := markedRightUnit U
    deg_markOfSquare (U.rNat (point U.unit X))
  have e := naturality_triangle U.rightUnitor.hom f (mark U.unit f).hom
  let _ := markedRightUnit U
  refine deg_square (n₁ := U.rNat (point U.unit X)) (n₂ := U.rNat (point U.unit X'))
    (φ := ((tensorator S.tensor f (point U.unit X') (𝟙 U.unit) (𝟙 U.unit)).hom ≫
      tensorMap₂ S.tensor (𝟙 _) (λ_ (𝟙 U.unit)).hom) ≫
        tensorMap₂ S.tensor (mark U.unit f).hom (𝟙 _))
    (ψ := 𝟙 _ ≫ (mark U.unit f).hom) e (n X) (n X') ?_ ?_ <;> simp

end Unitors

section Braiding

variable {β : Braiding S}

/-- A marking of a braiding at the unit object. -/
class BraidMark (U : TensorUnit S) (β : Braiding S) where
  /-- The marking. -/
  marked (U β) : Marked U.unit (β.bApp U.unit U.unit)

variable [BraidMark U β]

/-- The components of the braiding are marked. -/
instance markedBraiding (X Y : M) [Pointed U.unit X] [Pointed U.unit Y] :
    Marked U.unit (β.bApp X Y) :=
  letI := BraidMark.marked U β
  markOfSquare (β.bNat (point U.unit X) (point U.unit Y))

/-- The naturality squares of the braiding have degree one. -/
@[simp] theorem deg_bNat_hom (f : X ⟶ X') (g : Y ⟶ Y') [Marked U.unit f] [Marked U.unit g] :
    deg U.unit (β.bNat f g).hom = 1 := by
  have n (X Y : M) [Pointed U.unit X] [Pointed U.unit Y] : letI := BraidMark.marked U β
      deg U.unit (β.bNat (point U.unit X) (point U.unit Y)).hom = 1 :=
    letI := BraidMark.marked U β
    deg_markOfSquare (β.bNat (point U.unit X) (point U.unit Y))
  have e := naturality_triangle β.hom (show (X, Y) ⟶ (X', Y') from f ×ₘ g)
    (t := point U.unit X ×ₘ point U.unit Y) (t' := point U.unit X' ×ₘ point U.unit Y')
    ((mark U.unit f).hom ×ₘ (mark U.unit g).hom)
  let _ := BraidMark.marked U β
  refine deg_square (n₁ := β.bNat (point U.unit X) (point U.unit Y))
    (n₂ := β.bNat (point U.unit X') (point U.unit Y'))
    (φ := (tensorator S.tensor f (point U.unit X') g (point U.unit Y')).hom ≫
        tensorMap₂ S.tensor (mark U.unit f).hom (mark U.unit g).hom)
    (ψ := ((tensorator S.tensor g (point U.unit Y') f (point U.unit X')).hom ≫
        tensorMap₂ S.tensor (𝟙 _) (𝟙 _)) ≫
        tensorMap₂ S.tensor (mark U.unit g).hom (mark U.unit f).hom)
    e (n X Y) (n X' Y') ?_ ?_ <;> simp

end Braiding

end ComplementaryLemmas.UnitCoherence
