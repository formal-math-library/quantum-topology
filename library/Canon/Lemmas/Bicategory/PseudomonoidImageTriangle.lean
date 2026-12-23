/-
The triangle equation of the image of a pseudomonoid.
-/
import Canon.Lemmas.Bicategory.PseudomonoidImageSquares
import Canon.Lemmas.Bicategory.UnitTriangle

/-!
# The triangle equation of the image of a pseudomonoid

The square of the triangle equation of the image is the pasting of the triangle of squares of a
monoidal homomorphism, its axiom (HTA2), with the image of the square of the triangle equation of
the pseudomonoid.

## Main results

* `MonoidalHomomorphismData.triangleLaw_image`: for components that satisfy (HTA2).
* `MonoidalHomomorphism.triangleLaw_image`: for a monoidal homomorphism.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {C : MonoidalBicategory M} {C' : MonoidalBicategory M'}

namespace PseudomonoidImage

open PseudomonoidSquares MonoidalHomomorphismData

variable (K : MonoidalHomomorphismData C.tensorUnit C'.tensorUnit) (P : Pseudomonoid C)

/-- A square to the unit end, pasted with the image of a square to the unit end of `m`, compared
with a square to the unit end of the image. -/
theorem unitEndSquare_image {Q : M'} {A' : M}
    {p : Q ⟶ C'.tensorObj (K.obj P.carrier) (K.obj P.carrier)}
    {q : A' ⟶ C.tensorObj P.carrier P.carrier} {x : Q ⟶ K.obj A'} {y : A' ⟶ P.carrier}
    {z : Q ⟶ K.obj P.carrier} {n : p ≫ K.tensorEnd (𝟙 _) (𝟙 _) ≅ x ≫ K.map q}
    {m : q ≫ mulEnd P.mul (𝟙 _) (𝟙 _) ≅ y ≫ 𝟙 P.carrier}
    {n' : p ≫ mulEnd (mul K P) (𝟙 _) (𝟙 _) ≅ z ≫ 𝟙 (K.obj P.carrier)} {e : x ≫ K.map y ≅ z}
    (h : SquareComm (unitLeg K.toPseudofunctor (pasteNat n (K.mapSquare m))) n' e.hom
      (imageEnd (idEnd K P) (idEnd K P)).hom) :
    SquareComm
      (unitLeg K.toPseudofunctor
        (pasteNat (conjSquare n (Iso.refl x) (K.unitEnd P.carrier P.carrier))
          (K.mapSquare (conjSquare m (Iso.refl y) (mulUnitEnd P.mul)))))
      (conjSquare n' (Iso.refl z) (mulUnitEnd (mul K P))) e.hom (𝟙 _) := by
  have hc := ((SquareComm.inv _ _ (SquareComm.pasteNat_conjSquare K.toPseudofunctor n m
      (Iso.refl x) (K.unitEnd P.carrier P.carrier) (Iso.refl y) (mulUnitEnd P.mul))).unitLeg
        K.toPseudofunctor).comp
    (h.comp (conjSquare_squareComm n' (Iso.refl z) (mulUnitEnd (mul K P))))
  have hr := (Iso.inv_comp_eq _).2 ((imageEnd_unitEnd K P).symm.trans (Category.comp_id _).symm)
  have hl : (whiskerRightIso (Iso.refl x) (K.map y) ≪≫
      whiskerLeftIso x (K.map₂Iso (Iso.refl y))).inv ≫ e.hom ≫ (Iso.refl z).hom = e.hom := by
    simp [whiskerLeftIso]
    erw [whiskerLeft_id, Category.id_comp]
  exact (congrArg₂ (SquareComm _ _) hl hr).mp hc

/-- The square of `1 ⊗ l` of the image is the pasting of that of `1 ⊗ γ` with the image of that
of `1 ⊗ l`. -/
theorem triangleLast_image :
    SquareComm
      (unitLeg K.toPseudofunctor
        (pasteNat (K.unitLast P.carrier P.carrier) (K.mapSquare (triangleLast P.mul P.leftUnit))))
      (triangleLast (mul K P) (TensorComparison.mapLeftUnit K.χ.hom P K.γ))
      (imageEnd (idEnd K P)
        (imageEnd (X₁ := K.ι.hom) (Y₁ := P.one) (Iso.refl _) (idEnd K P))).hom (𝟙 _) := by
  refine unitEndSquare_image K P ?_
  have h := mulSquare_image K P (idSquare_image K P) (leftUnitSquare_image K P)
  rw [unitLeg_imageLeg, unitLeg_imageLeg] at h
  exact h

/-- The square of `r ⊗ 1` of the image is the pasting of that of `δ ⊗ 1` with the image of that
of `r ⊗ 1`. -/
theorem triangleRight_image :
    SquareComm
      (unitLeg K.toPseudofunctor
        (pasteNat (K.unitRight P.carrier P.carrier)
          (K.mapSquare (triangleRight P.mul P.rightUnit))))
      (triangleRight (mul K P) (TensorComparison.mapRightUnit K.χ.hom P K.δ))
      (imageEnd (imageEnd (X₂ := K.ι.hom) (Y₂ := P.one) (idEnd K P) (Iso.refl _))
        (idEnd K P)).hom (𝟙 _) := by
  refine unitEndSquare_image K P ?_
  have h := mulSquare_image K P (rightUnitSquare_image K P) (idSquare_image K P)
  rw [unitLeg_imageLeg, unitLeg_imageLeg] at h
  exact h

end PseudomonoidImage

open PseudomonoidImage PseudomonoidSquares

/-- The image of a pseudomonoid under components with (HTA2) satisfies the triangle equation. -/
theorem MonoidalHomomorphismData.triangleLaw_image
    (K : MonoidalHomomorphismData C.tensorUnit C'.tensorUnit) (hK : K.HTA2 C C')
    (P : Pseudomonoid C) :
    Pseudomonoid.TriangleLaw C'.twoUnitors (TensorComparison.mapMul K.χ.hom P)
      (TensorComparison.mapOne P K.ι.hom) (TensorComparison.mapAssoc K.χ.hom P K.ω)
      (TensorComparison.mapLeftUnit K.χ.hom P K.γ)
      (TensorComparison.mapRightUnit K.χ.hom P K.δ) := by
  refine (triangleLaw_iff_legsComm _ _ _ _ _).2 ?_
  have hH := K.hta2_triangle hK P.carrier P.carrier
  have hP := (triangleLaw_iff_legsComm _ _ _ _ _).1 P.triangle
  have hM := (K.toPseudofunctor.mapSquare_sqVPaste _ _).comp
    (K.toPseudofunctor.mapSquare_legsComm hP)
  have hp : LegsComm _ _ _ _ := SymBicatComp.core_pasteNat_natural _ _ _ hH hM
  rw [pasteNat_sqVPaste] at hp
  have hu := LegsComm.unitLegs K.toPseudofunctor rfl hp
  exact hu.congr_ends
    (imageEnd (imageEnd (X₂ := K.ι.hom) (Y₂ := P.one) (idEnd K P) (Iso.refl _)) (idEnd K P))
    (Iso.refl _)
    ((assocSquareAt_image K P (idEnd K P) (Iso.refl _) (idEnd K P)).sqVPaste
      (triangleLast_image K P))
    (triangleRight_image K P)

/-- The image of a pseudomonoid under a monoidal homomorphism satisfies the triangle equation. -/
theorem MonoidalHomomorphism.triangleLaw_image (H : MonoidalHomomorphism C C')
    (P : Pseudomonoid C) :
    Pseudomonoid.TriangleLaw C'.twoUnitors (H.mapMul P) (H.mapOne P) (H.mapAssoc P)
      (H.mapLeftUnit P) (H.mapRightUnit P) :=
  H.toMonoidalHomomorphismData.triangleLaw_image H.hta2 P

end CategoryTheory.Bicategory
