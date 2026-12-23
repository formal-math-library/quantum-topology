/-
The constant homomorphism at the unit of a symmetric monoidal bicategory.
-/
import Canon.Lemmas.ComplementaryLemmas.UnbiasedPoint.GrayIdentities

/-!
# The constant homomorphism at the unit

A symmetric monoidal bicategory on a Gray monoid in which the unit braids trivially with itself
(`HasStrictUnit`) receives from every other one the homomorphism that sends every object to the unit
and every 1-cell and 2-cell to an identity. All its cells are identities, and its laws hold because
parallel identities are equal.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas.UnbiasedPoint

/-- The monoidal part of `N` is a Gray monoid, and the braiding and the full twist of the unit with
itself are identities. -/
class HasStrictUnit (N : SymMonBicat.{w, v, u}) [Bicategory.Strict N.carrier] : Prop extends
    IsGray N where
  /-- The braiding of the unit with itself is an identity. -/
  braid : IsId₁ (N.symmetric.braiding.bApp N.monoidal.tensorUnit.unit N.monoidal.tensorUnit.unit)
  /-- The full twist of the unit with itself is an identity. -/
  twist : IsId₂ (N.symmetric.syllepsis.fullTwistIso N.monoidal.tensorUnit.unit
    N.monoidal.tensorUnit.unit).hom

variable (M : SymMonBicat.{w₁, v₁, u₁}) (N : SymMonBicat.{w, v, u}) [Bicategory.Strict N.carrier]
  [hN : HasStrictUnit N]

/-- The constant pseudofunctor at the unit. -/
def unitFunctor (M : SymMonBicat.{w₁, v₁, u₁}) (N : SymMonBicat.{w, v, u})
    [Bicategory.Strict N.carrier] : M.carrier ⥤ᵖ N.carrier where
  obj _ := N.monoidal.tensorUnit.unit
  map _ := 𝟙 _
  map₂ _ := 𝟙 _
  mapId _ := Iso.refl _
  mapComp _ _ := (λ_ _).symm
  map₂_whisker_left _ _ _ _ := IsId₂.eq _ _
  map₂_whisker_right _ _ := IsId₂.eq _ _
  map₂_associator _ _ _ := IsId₂.eq _ _
  map₂_left_unitor _ := IsId₂.eq _ _
  map₂_right_unitor _ := IsId₂.eq _ _

instance : IsConst (unitFunctor M N) where
  map _ := inferInstanceAs (IsId₁ (𝟙 _))
  map₂ _ := inferInstanceAs (IsId₂ (𝟙 _))
  mapId _ := inferInstanceAs (IsId₂ (Iso.refl _).hom)
  mapComp _ _ := inferInstanceAs (IsId₂ (λ_ _).symm.hom)

instance {B : Type*} [Bicategory B] (F : B ⥤ᵖ M.carrier) :
    IsConst (F.comp (unitFunctor M N)) where
  map f := inferInstanceAs (IsId₁ ((unitFunctor M N).map (F.map f)))
  map₂ η := inferInstanceAs (IsId₂ ((unitFunctor M N).map₂ (F.map₂ η)))
  mapId a := inferInstanceAs (IsId₂ ((unitFunctor M N).map₂ (F.mapId a).hom ≫
    ((unitFunctor M N).mapId (F.obj a)).hom))
  mapComp f g := inferInstanceAs (IsId₂ ((unitFunctor M N).map₂ (F.mapComp f g).hom ≫
    ((unitFunctor M N).mapComp (F.map f) (F.map g)).hom))

instance : IsConst (((unitFunctor M N).prod (unitFunctor M N)).comp
    N.monoidal.tensor) where
  map f := inferInstanceAs (IsId₁ (N.monoidal.tensorHom
    ((unitFunctor M N).map f.1) ((unitFunctor M N).map f.2)))
  map₂ _ := inferInstanceAs (IsId₂ (N.monoidal.tensorHomIso
    (Iso.refl (𝟙 _)) (Iso.refl (𝟙 _))).hom)
  mapId a := inferInstanceAs (IsId₂ ((N.monoidal.tensorHomIso
    ((unitFunctor M N).mapId a.1) ((unitFunctor M N).mapId a.2)).hom ≫
      (N.monoidal.tensorIdIso _ _).hom))
  mapComp f g := inferInstanceAs (IsId₂ ((N.monoidal.tensorHomIso
    ((unitFunctor M N).mapComp f.1 g.1) ((unitFunctor M N).mapComp f.2 g.2)).hom ≫
      (N.monoidal.tensor.mapComp ((unitFunctor M N).map f.1 ×ₘ
        (unitFunctor M N).map f.2) ((unitFunctor M N).map g.1 ×ₘ (unitFunctor M N).map g.2)).hom))

/-- `I ⊗ I = I`, for the values of the constant homomorphism. -/
theorem unitFunctor_tensor (X : M.carrier × M.carrier) :
    (((unitFunctor M N).prod (unitFunctor M N)).comp N.monoidal.tensor).obj X =
      (M.monoidal.tensor.comp (unitFunctor M N)).obj X :=
  hN.out.tensorObj_unit_left _

/-- The tensor comparison. -/
def unitChi : Bicategory.Equivalence (((unitFunctor M N).prod (unitFunctor M N)).comp
    N.monoidal.tensor) (M.monoidal.tensor.comp (unitFunctor M N)) :=
  equivOfEq (unitFunctor_tensor M N)

instance : IsIdTrans (unitChi M N).hom := by unfold unitChi; infer_instance

/-- The unit comparison. -/
def unitIota : Bicategory.Equivalence N.monoidal.tensorUnit.unit
    ((unitFunctor M N).obj M.monoidal.tensorUnit.unit) :=
  Bicategory.Equivalence.id _

instance : IsId₁ (unitIota M N).hom := inferInstanceAs (IsId₁ (𝟙 _))

instance {A B A' B' : M.carrier} (f : A ⟶ A') (g : B ⟶ B') :
    IsId₂ (tensorComparisonNat (unitChi M N).hom f g).hom :=
  inferInstanceAs (IsId₂ ((unitChi M N).hom.naturality (f ×ₘ g)).hom)

instance (A B : M.carrier) : IsId₁ (N.symmetric.braiding.bApp
    ((unitFunctor M N).obj A) ((unitFunctor M N).obj B)) :=
  hN.braid

instance (A B : M.carrier) :
    IsId₂ (N.symmetric.syllepsis.fullTwistIso
      ((unitFunctor M N).obj A) ((unitFunctor M N).obj B)).hom :=
  hN.twist

set_option backward.isDefEq.respectTransparency false

/-- The associativity cell. -/
def unitOmega (A B C : M.carrier) :
    TensorComparison.AssocCell (unitChi M N).hom A B C := eqToIso (IsId₁.eq _ _)

/-- The left unit cell. -/
def unitGamma (A : M.carrier) :
    TensorComparison.LeftUnitCell (unitChi M N).hom (unitIota M N).hom A := eqToIso (IsId₁.eq _ _)

/-- The right unit cell. -/
def unitDelta (A : M.carrier) :
    TensorComparison.RightUnitCell (unitChi M N).hom (unitIota M N).hom A := eqToIso (IsId₁.eq _ _)

/-- The braiding cell. -/
def unitU (A B : M.carrier) :
    TensorComparison.BraidingCell (unitChi M N).hom
      M.symmetric.toBraidedMonoidalBicategory
      N.symmetric.toBraidedMonoidalBicategory A B := eqToIso (IsId₁.eq _ _)

instance (A B C : M.carrier) : IsId₂ (unitOmega M N A B C).hom :=
  inferInstanceAs (IsId₂ (eqToIso _).hom)

instance (A : M.carrier) : IsId₂ (unitGamma M N A).hom :=
  inferInstanceAs (IsId₂ (eqToIso _).hom)

instance (A : M.carrier) : IsId₂ (unitDelta M N A).hom :=
  inferInstanceAs (IsId₂ (eqToIso _).hom)

instance (A B : M.carrier) : IsId₂ (unitU M N A B).hom :=
  inferInstanceAs (IsId₂ (eqToIso _).hom)

theorem unitOmega_naturality : TensorComparison.AssocCellNatural (unitChi M N).hom
    (unitOmega M N) := fun _ _ _ => IsId₂.eq _ _

theorem unitGamma_naturality : TensorComparison.LeftUnitCellNatural (unitChi M N).hom
    (unitIota M N).hom (unitGamma M N) := fun _ => IsId₂.eq _ _

theorem unitDelta_naturality : TensorComparison.RightUnitCellNatural (unitChi M N).hom
    (unitIota M N).hom (unitDelta M N) := fun _ => IsId₂.eq _ _

theorem unitU_naturality : TensorComparison.BraidingCellNatural (unitChi M N).hom
    (unitU M N) := fun _ _ => IsId₂.eq _ _

/-- The constant homomorphism at the unit. -/
abbrev unitHom : SymmetricMonoidalHomomorphismData M.symmetric
    N.symmetric where
  toPseudofunctor := unitFunctor M N
  χ := unitChi M N
  ι := unitIota M N
  ω := unitOmega M N
  ω_naturality := unitOmega_naturality M N
  γ := unitGamma M N
  γ_naturality := unitGamma_naturality M N
  δ := unitDelta M N
  δ_naturality := unitDelta_naturality M N
  u := unitU M N
  u_naturality := unitU_naturality M N
  sha1 _ _ := IsId₂.eq _ _

end ComplementaryLemmas.UnbiasedPoint
