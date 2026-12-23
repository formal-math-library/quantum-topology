import Canon.Lemmas.AndersonMooreVafa.HomDecomposition
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The double braiding with a tensor product

For objects `X Y Z` of a braided monoidal category, the hexagon identities express the double
braiding of `X ⊗ Y` with `Z` as a conjugate of the composite of the double braiding of `X` with
`Z` (tensored with `Y`) and the double braiding of `Z` with `Y` (tensored with `X`).  In a
`k`-linear braided category this gives the multiplicativity of determinants of the operators of
post-composition on `R ⟶ (X ⊗ Y) ⊗ Z` used in the proof of the Anderson–Moore–Vafa equation
(Etingof–Gelaki–Nikshych–Ostrik, Section 8.18).
-/

namespace AndersonMooreVafa

open CategoryTheory MonoidalCategory BraidedCategory Module

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The hexagon identities: the double braiding of `X ⊗ Y` with `Z` is conjugate, under
`(X ⊗ Y) ⊗ Z ≅ (X ⊗ Z) ⊗ Y`, to the double braiding of `X` and `Z` followed by that of `Z`
and `Y`. -/
theorem braiding_braiding_tensor_left (X Y Z : C) :
    (β_ (X ⊗ Y) Z).hom ≫ (β_ Z (X ⊗ Y)).hom =
      ((α_ X Y Z).hom ≫ X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv) ≫
        (((β_ X Z).hom ≫ (β_ Z X).hom) ▷ Y ≫
          (α_ X Z Y).hom ≫ X ◁ ((β_ Z Y).hom ≫ (β_ Y Z).hom) ≫ (α_ X Z Y).inv) ≫
            ((α_ X Z Y).hom ≫ X ◁ (β_ Y Z).inv ≫ (α_ X Y Z).inv) := by
  simp

section Linear

variable {k : Type*} [Field k] [Preadditive C] [Linear k C]

/-- Determinant form of the hexagon identities: on `R ⟶ (X ⊗ Y) ⊗ Z`, the determinant of
post-composition with the double braiding of `X ⊗ Y` and `Z` is the product of the determinants
of post-composition with the double braiding of `X` and `Z` on `R ⟶ (X ⊗ Z) ⊗ Y` and with the
double braiding of `Z` and `Y` on `R ⟶ X ⊗ (Z ⊗ Y)`. -/
theorem det_rightComp_braiding_braiding_tensor_left (R X Y Z : C) :
    LinearMap.det (Linear.rightComp k R ((β_ (X ⊗ Y) Z).hom ≫ (β_ Z (X ⊗ Y)).hom))
      = LinearMap.det (Linear.rightComp k R (((β_ X Z).hom ≫ (β_ Z X).hom) ▷ Y))
        * LinearMap.det (Linear.rightComp k R (X ◁ ((β_ Z Y).hom ≫ (β_ Y Z).hom))) := by
  let φ : (X ⊗ Z) ⊗ Y ≅ (X ⊗ Y) ⊗ Z :=
    α_ X Z Y ≪≫ whiskerLeftIso X (β_ Y Z).symm ≪≫ (α_ X Y Z).symm
  have h : (β_ (X ⊗ Y) Z).hom ≫ (β_ Z (X ⊗ Y)).hom =
      φ.inv ≫ (((β_ X Z).hom ≫ (β_ Z X).hom) ▷ Y ≫
          (α_ X Z Y).symm.inv ≫ X ◁ ((β_ Z Y).hom ≫ (β_ Y Z).hom) ≫ (α_ X Z Y).symm.hom) ≫
        φ.hom := by
    rw [braiding_braiding_tensor_left]
    simp [φ]
  rw [h, det_rightComp_conj, det_rightComp_comp, det_rightComp_conj]

end Linear

end AndersonMooreVafa
