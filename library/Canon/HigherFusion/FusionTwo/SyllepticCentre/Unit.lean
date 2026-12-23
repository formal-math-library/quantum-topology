import Canon.HigherFusion.FusionTwo.SyllepticCentre

/-!
# The unit object of the sylleptic centre

In a braided monoidal category the braiding of the unit object `I` with `y`, followed by a unitor,
is the other unitor. In a braided monoidal bicategory there are canonical invertible 2-morphisms
`β_{I,y} ≫ r_y ≅ l_y` and `β_{y,I} ≫ l_y ≅ r_y`, each determined by a hexagonator with `I` in two
places. Together they trivialise the double braiding of `I` with `y`, and `I` with this
trivialisation is the unit object of the sylleptic centre.

## Main definitions

* `Supplements.SyllepticCentre.IsUnitObject`: the unit object of the sylleptic centre.
-/

universe w v u

open CategoryTheory Bicategory Checks.MonoidalBicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace Supplements

variable {M : Type u} [Bicategory.{w, v} M]

namespace UnitCentre

/-- The triangle at the inverse of an equivalence that belongs to a triangle at the equivalence. -/
def invTri {a b t : M} (E : a ≌ b) {p : a ⟶ t} {q : b ⟶ t} (φ : E.hom ≫ q ≅ p) : E.inv ≫ p ≅ q :=
  whiskerLeftIso E.inv φ.symm ≪≫ (α_ E.inv E.hom q).symm ≪≫ whiskerRightIso E.counit q ≪≫ λ_ q

/-- The associator at three objects, as an equivalence. -/
abbrev assocE (S : TensorAssociator M) (A B C : M) :
    S.tensorObj (S.tensorObj A B) C ≌ S.tensorObj A (S.tensorObj B C) where
  hom := S.assocApp A B C
  inv := S.assocInvApp A B C
  unit := S.assocUnitIso A B C
  counit := S.assocCounitIso A B C
  left_triangle := Iso.ext (S.assocAdjunction A B C).left_triangle

variable {S : TensorAssociator M} {β : Braiding S} {U : TensorUnit S} {y : M}

/-- An invertible 2-morphism `u : β_{I,y} ≫ r_y ≅ l_y` is canonical if the hexagonator `S` at `I`,
`I`, `y` respects the triangles over `y ⊗ I` that consist of `u`, the 2-unitors and the naturality
of the braiding and of the right unitor. -/
def IsLeft (H : Hexagonators β) (ν : TwoUnitors U) (u : β.bApp U.unit y ≫ U.rApp y ≅ U.lApp y) :
    Prop :=
  Respects
    (triComp (triPost (invTri (assocE S U.unit U.unit y) (ν.middleApp U.unit y)) (β.bApp U.unit y))
      (triComp (β.bNat (U.rApp U.unit) (𝟙 y)).symm
        (invTri (assocE S y U.unit U.unit) (ν.rightApp y U.unit))))
    (triComp (triPost (tensorTri S (λ_ (𝟙 U.unit)) u) (β.bApp U.unit y))
      (triComp (triPost (invTri (assocE S U.unit y U.unit) (ν.rightApp U.unit y))
        (β.bApp U.unit y)) (U.rNat (β.bApp U.unit y))))
    (H.hexS U.unit U.unit y).hom

/-- An invertible 2-morphism `v : β_{y,I} ≫ l_y ≅ r_y` is canonical if the hexagonator `R` at `y`,
`I`, `I` respects the triangles over `I ⊗ y` that consist of `v`, the 2-unitors and the naturality
of the braiding and of the right unitor. -/
def IsRight (H : Hexagonators β) (ν : TwoUnitors U) (v : β.bApp y U.unit ≫ U.lApp y ≅ U.rApp y) :
    Prop :=
  Respects
    (triComp (triPost (ν.rightApp y U.unit) (β.bApp y U.unit))
      (triComp (β.bNat (𝟙 y) (U.rApp U.unit)).symm (ν.middleApp U.unit y)))
    (triComp (U.rNat (β.bApp y U.unit))
      (triComp (ν.rightApp U.unit y) (tensorTri S (λ_ (𝟙 U.unit)) v)))
    (H.hexR y U.unit U.unit).hom

/-- A trivialisation `τ` of `β_{I,y} ≫ β_{y,I}` is unital if, followed by the left unitor `l_y`, it
is the composite of the canonical 2-morphisms `β_{I,y} ≫ r_y ≅ l_y` and `β_{y,I} ≫ l_y ≅ r_y`. -/
def IsUnital (H : Hexagonators β) (ν : TwoUnitors U)
    (τ : β.bApp U.unit y ≫ β.bApp y U.unit ≅ 𝟙 (S.tensorObj U.unit y)) : Prop :=
  ∃ (u : β.bApp U.unit y ≫ U.rApp y ≅ U.lApp y) (v : β.bApp y U.unit ≫ U.lApp y ≅ U.rApp y),
    IsLeft H ν u ∧ IsRight H ν v ∧ Respects (triComp u v) (λ_ (U.lApp y)) τ.hom

end UnitCentre

variable {MB : MonoidalBicategory M} {Br : BraidedMonoidalBicategory MB.toTensorAssociator
  MB.pentagonator MB.associahedron (monoidalUnit MB).toTensorUnit (monoidalUnit MB).twoUnitors}

/-- An object of the sylleptic centre of a braided monoidal bicategory `B` is the **unit object**
if it is the unit `I` of `B` with the trivialisation of `β_{I,y} ≫ β_{y,I}` that consists of the
canonical 2-morphisms `β_{I,y} ≫ r_y ≅ l_y` and `β_{y,I} ≫ l_y ≅ r_y`.

See more: standard textbooks
Convention: the unit object itself, not every object equivalent to it; there is exactly one. -/
def SyllepticCentre.IsUnitObject (a : SyllepticCentre Br) : Prop :=
  a.obj = MB.tensorUnit.unit ∧ ∃ τ : ∀ y, Br.braiding.bApp MB.tensorUnit.unit y ≫
      Br.braiding.bApp y MB.tensorUnit.unit ≅ 𝟙 (MB.tensorObj MB.tensorUnit.unit y),
    HEq a.trivialisation τ ∧
      ∀ y, UnitCentre.IsUnital Br.hexagonators (monoidalUnit MB).twoUnitors (τ y)

end Supplements
