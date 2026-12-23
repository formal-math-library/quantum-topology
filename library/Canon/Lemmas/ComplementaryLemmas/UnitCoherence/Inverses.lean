/-
Markings of the adjoint inverses of the structure 1-cells of a monoidal bicategory.
-/
import Canon.Lemmas.ComplementaryLemmas.UnitCoherence.Structure

/-!
# The inverse structure 1-cells at pointed objects

The adjoint inverses of the associator, the unitors and the braiding are marked by the counits of
the adjoint equivalences. Then the units, the counits and the naturality squares of the inverses
have degree one.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace ComplementaryLemmas.UnitCoherence

variable {M : Type u} [Bicategory.{w, v} M]

section Adjunction

variable {I P Q : M} [Pointed I P] [Pointed I Q]

/-- The degrees of the unit and the counit of an adjunction are inverse to each other. -/
theorem deg_unit_mul_deg_counit {x : P ⟶ Q} {y : Q ⟶ P} [Marked I x] [Marked I y]
    {η : 𝟙 P ⟶ x ≫ y} {ε : y ≫ x ⟶ 𝟙 Q} (h : leftZigzag η ε = (λ_ x).hom ≫ (ρ_ x).inv) :
    deg I η * deg I ε = 1 := by
  simpa [leftZigzag] using congrArg (deg I) h

/-- A naturality square of the inverse 1-cells of an adjoint equivalence has degree one. -/
theorem deg_inverse_square {P' Q' : M} [Pointed I P'] [Pointed I Q'] {u : P ⟶ P'} {v : Q ⟶ Q'}
    {x : P ⟶ Q} {x' : P' ⟶ Q'} {y : Q ⟶ P} {y' : Q' ⟶ P'} [Marked I u] [Marked I v] [Marked I x]
    [Marked I x'] [Marked I y] [Marked I y'] {n : u ≫ x' ≅ x ≫ v} {n' : v ≫ y' ≅ y ≫ u}
    {ε : y ≫ x ⟶ 𝟙 Q} {ε' : y' ≫ x' ⟶ 𝟙 Q'}
    (h : v ◁ ε' ≫ (ρ_ _).hom ≫ (λ_ _).inv = ((α_ _ _ _).inv ≫ n'.hom ▷ x' ≫ (α_ _ _ _).hom ≫
      y ◁ n.hom ≫ (α_ _ _ _).inv) ≫ ε ▷ v)
    (hn : deg I n.hom = 1) (hε : deg I ε = 1) (hε' : deg I ε' = 1) : deg I n'.hom = 1 := by
  simpa [hn, hε, hε'] using (congrArg (deg I) h).symm

end Adjunction

variable {S : TensorAssociator M} {U : TensorUnit S} (X Y Z : M) [Pointed U.unit X]
  [Pointed U.unit Y] [Pointed U.unit Z]

section Associator

variable [AssocMark U]

/-- The inverse associators are marked. -/
instance markedAssocInv : Marked U.unit (S.assocInvApp X Y Z) :=
  markOfCounit (S.assocCounitIso X Y Z)

@[simp] theorem deg_assocCounitIso_hom : deg U.unit (S.assocCounitIso X Y Z).hom = 1 :=
  deg_markOfCounit (S.assocCounitIso X Y Z)

@[simp] theorem deg_assocCounitIso_inv : deg U.unit (S.assocCounitIso X Y Z).inv = 1 :=
  deg_inv_eq_one (deg_assocCounitIso_hom X Y Z)

@[simp] theorem deg_assocUnitIso_hom : deg U.unit (S.assocUnitIso X Y Z).hom = 1 := by
  have h : deg U.unit (S.assocUnitIso X Y Z).hom * deg U.unit (S.assocCounitIso X Y Z).hom = 1 :=
    deg_unit_mul_deg_counit (S.assocAdjunction X Y Z).left_triangle
  simpa using h

@[simp] theorem deg_assocUnitIso_inv : deg U.unit (S.assocUnitIso X Y Z).inv = 1 :=
  deg_inv_eq_one (deg_assocUnitIso_hom X Y Z)

variable {X Y Z} {X' Y' Z' : M} [Pointed U.unit X'] [Pointed U.unit Y'] [Pointed U.unit Z']
  [UnitorMark U]

/-- The naturality squares of the inverse associators have degree one. -/
@[simp] theorem deg_assocInvNat_hom (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') [Marked U.unit f]
    [Marked U.unit g] [Marked U.unit h] : deg U.unit (S.assocInvNat f g h).hom = 1 :=
  deg_inverse_square (n := S.assocNat f g h) (ε := (S.assocCounitIso X Y Z).hom)
    (ε' := (S.assocCounitIso X' Y' Z').hom)
    (S.associator.counit.hom.as.naturality ((f ×ₘ g) ×ₘ h)) (by simp) (by simp) (by simp)

end Associator

section Braiding

variable {β : Braiding S} [BraidMark U β]

/-- The inverse braidings are marked. -/
instance markedBraidInv : Marked U.unit (β.bInvApp X Y) :=
  markOfCounit (β.bCounitIso X Y)

@[simp] theorem deg_bCounitIso_hom : deg U.unit (β.bCounitIso X Y).hom = 1 :=
  deg_markOfCounit (β.bCounitIso X Y)

@[simp] theorem deg_bCounitIso_inv : deg U.unit (β.bCounitIso X Y).inv = 1 :=
  deg_inv_eq_one (deg_bCounitIso_hom X Y)

@[simp] theorem deg_bAdjunction_unit : deg U.unit (β.bAdjunction X Y).unit = 1 := by
  have h : deg U.unit (β.bAdjunction X Y).unit * deg U.unit (β.bCounitIso X Y).hom = 1 :=
    deg_unit_mul_deg_counit (β.bAdjunction X Y).left_triangle
  simpa using h

variable {X Y} {X' Y' : M} [Pointed U.unit X'] [Pointed U.unit Y'] [UnitorMark U]

/-- The naturality squares of the inverse braidings have degree one. -/
@[simp] theorem deg_bInvNat_hom (f : X ⟶ X') (g : Y ⟶ Y') [Marked U.unit f] [Marked U.unit g] :
    deg U.unit (β.bInvNat f g).hom = 1 :=
  deg_inverse_square (n := β.bNat f g) (ε := (β.bCounitIso X Y).hom)
    (ε' := (β.bCounitIso X' Y').hom) (β.counit.hom.as.naturality (f ×ₘ g)) (by simp) (by simp)
    (by simp)

end Braiding

section Unitors

variable (U) in
/-- The component `X ⟶ 1 ⊗ X` of the inverse left unitor. -/
abbrev lInvApp (X : M) : X ⟶ S.tensorObj U.unit X := U.leftUnitor.inv.app X

variable (U) in
/-- The counit of the left unitor at `X`. -/
abbrev lCounitIso (X : M) : lInvApp U X ≫ U.lApp X ≅ 𝟙 X := U.leftUnitor.counitAppIso X

/-- The inverse left unitors are marked. -/
instance markedLeftInv : Marked U.unit (lInvApp U X) :=
  markOfCounit (lCounitIso U X)

/-- The counits of the left unitor have degree one. -/
theorem deg_lCounitIso_hom : deg U.unit (lCounitIso U X).hom = 1 :=
  deg_markOfCounit (lCounitIso U X)

/-- The units of the left unitor have degree one. -/
theorem deg_lUnitIso_hom :
    deg U.unit (f := 𝟙 (S.tensorObj U.unit X)) (g := U.lApp X ≫ lInvApp U X)
      (U.lUnitIso X).hom = 1 := by
  have h : deg U.unit (f := 𝟙 (S.tensorObj U.unit X)) (g := U.lApp X ≫ lInvApp U X)
      (U.lUnitIso X).hom * deg U.unit (lCounitIso U X).hom = 1 :=
    deg_unit_mul_deg_counit (U.leftUnitor.appAdjunction X).left_triangle
  rwa [deg_lCounitIso_hom, mul_one] at h

variable [UnitorMark U]

/-- The inverse right unitors are marked. -/
instance markedRightInv :
    Marked U.unit (X := X) (Y := S.tensorObj X U.unit) (U.rInvApp X) :=
  markOfCounit (x := U.rApp X) (y := U.rInvApp X) (U.rCounitIso X)

/-- The counits of the right unitor have degree one. -/
@[simp] theorem deg_rCounitIso_hom : deg U.unit (X := X) (Y := X) (U.rCounitIso X).hom = 1 :=
  deg_markOfCounit (x := U.rApp X) (y := U.rInvApp X) (U.rCounitIso X)

/-- The units of the right unitor have degree one. -/
@[simp] theorem deg_rUnitIso_inv : deg U.unit (U.rUnitIso X).inv = 1 := by
  have h : deg U.unit (U.rUnitIso X).inv * deg U.unit (X := X) (Y := X) (U.rCounitIso X).hom = 1 :=
    deg_unit_mul_deg_counit (x := U.rApp X) (y := U.rInvApp X)
      (U.rightUnitor.appAdjunction X).left_triangle
  rwa [deg_rCounitIso_hom, mul_one] at h

@[simp] theorem deg_rUnitIso_hom : deg U.unit (U.rUnitIso X).hom = 1 :=
  deg_inv_eq_one (e := (U.rUnitIso X).symm) (deg_rUnitIso_inv X)

variable {X} {X' : M} [Pointed U.unit X']

/-- The naturality squares of the inverse right unitors have degree one. -/
theorem deg_rInvNat_hom (f : X ⟶ X') [Marked U.unit f] :
    deg U.unit (X := X) (Y := S.tensorObj X' U.unit)
      (f := f ≫ U.rInvApp X') (g := U.rInvApp X ≫ S.tensorHom f (𝟙 U.unit))
      (U.rightUnitor.inv.naturality f).hom = 1 :=
  deg_inverse_square (n := U.rNat f) (n' := U.rightUnitor.inv.naturality f)
    (ε := (U.rCounitIso X).hom) (ε' := (U.rCounitIso X').hom)
    (U.rightUnitor.counit.hom.as.naturality f) (by simp) (by simp) (by simp)

end Unitors

end ComplementaryLemmas.UnitCoherence
