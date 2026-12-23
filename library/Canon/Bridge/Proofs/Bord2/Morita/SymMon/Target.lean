/-
The symmetric monoidal Morita bicategory as unbundled data, on named generators.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Data
import Canon.Lemmas.Morita.SymmetricNames

/-!
# Symmetric monoidal structures of the Morita bicategory as unbundled data

The unbundled data of `(_root_.Morita.Alg2.symMonBicat k)`, with every field written through the cells of
`Morita.Alg2.SymmetricMonoidal`, so that their descriptions on named generators apply to it.

## Main definitions

* `Canon.Bridge.moritaData k`: the data; `Canon.Bridge.moritaData_eq` identifies it with
  `Canon.Bridge.symMonData (_root_.Morita.Alg2.symMonBicat k)`.
-/

universe u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace Canon.Bridge

open _root_.Morita.Alg2 (assocData unitData NameIso Names assocEquivalence leftEquivalence
  rightEquivalence braidingData pentagonatorData twoUnitorsData hexagonatorsData syllepsisData
  rightInvApp rightInvNat rightUnitIso rightCounitIso)

variable {k : Type u} [CommRing k]

/-- The middle 2-unitor with the inverse right unitor. -/
def middleCell (a b : _root_.Morita.Alg2.{u} k) :
    (assocData (assocEquivalence k)).tensorHom (rightInvApp a) (𝟙 b) ≫
        (assocData (assocEquivalence k)).assocApp a (unitData (assocEquivalence k) (leftEquivalence k) (rightEquivalence k)).unit
            b ≫
          (assocData (assocEquivalence k)).tensorHom (𝟙 a)
            ((unitData (assocEquivalence k) (leftEquivalence k) (rightEquivalence k)).lApp b) ≅
      𝟙 ((assocData (assocEquivalence k)).tensorObj a b) :=
  whiskerLeftIso _ ((twoUnitorsData k).middleApp a b) ≪≫
    tensorator (assocData (assocEquivalence k)).tensor (rightInvApp a)
      ((unitData (assocEquivalence k) (leftEquivalence k) (rightEquivalence k)).rApp a) (𝟙 b) (𝟙 b) ≪≫
    (assocData (assocEquivalence k)).tensorHomIso (rightCounitIso a) (λ_ (𝟙 b)) ≪≫
    (assocData (assocEquivalence k)).tensorIdIso a b

/-- The right 2-unitor with the inverse right unitor. -/
def rightCell (a b : _root_.Morita.Alg2.{u} k) :
    (assocData (assocEquivalence k)).tensorHom (𝟙 a) (rightInvApp b) ≅
      rightInvApp ((assocData (assocEquivalence k)).tensorObj a b) ≫
        (assocData (assocEquivalence k)).assocApp a b
          (unitData (assocEquivalence k) (leftEquivalence k) (rightEquivalence k)).unit :=
  (λ_ _).symm ≪≫
    whiskerRightIso (rightCounitIso ((assocData (assocEquivalence k)).tensorObj a b)).symm _ ≪≫
    whiskerRightIso (whiskerLeftIso (rightInvApp ((assocData (assocEquivalence k)).tensorObj a b))
      ((twoUnitorsData k).rightApp a b).symm) _ ≪≫
    α_ _ _ _ ≪≫
    whiskerLeftIso _ (α_ _ _ _ ≪≫
      whiskerLeftIso _ (tensorator (assocData (assocEquivalence k)).tensor (𝟙 a) (𝟙 a)
          ((unitData (assocEquivalence k) (leftEquivalence k) (rightEquivalence k)).rApp b) (rightInvApp b) ≪≫
        (assocData (assocEquivalence k)).tensorHomIso (λ_ (𝟙 a)) (rightUnitIso b).symm ≪≫
        (assocData (assocEquivalence k)).tensorIdIso a ((assocData (assocEquivalence k)).tensorObj b
          (unitData (assocEquivalence k) (leftEquivalence k) (rightEquivalence k)).unit)) ≪≫
      ρ_ _)

instance nameIsoMiddleCell (a b : _root_.Morita.Alg2.{u} k) : NameIso (middleCell a b) := by
  delta middleCell; infer_instance

/-- The associator at three algebras, as an adjoint equivalence. -/
@[reducible]
def assocAdjEquiv (a b c : _root_.Morita.Alg2.{u} k) :
    (assocData (assocEquivalence k)).tensorObj ((assocData (assocEquivalence k)).tensorObj a b) c ≌
      (assocData (assocEquivalence k)).tensorObj a ((assocData (assocEquivalence k)).tensorObj b c) where
  hom := (assocData (assocEquivalence k)).assocApp a b c
  inv := (assocData (assocEquivalence k)).assocInvApp a b c
  unit := (assocData (assocEquivalence k)).assocUnitIso a b c
  counit := (assocData (assocEquivalence k)).assocCounitIso a b c
  left_triangle := (appEquiv (assocEquivalence k) ((a, b), c)).left_triangle

/-- The component of the inverse left unitor. -/
def leftInvApp (a : _root_.Morita.Alg2.{u} k) : a ⟶ (assocData (assocEquivalence k)).tensorObj
    (unitData (assocEquivalence k) (leftEquivalence k) (rightEquivalence k)).unit a :=
  (leftEquivalence k).inv.app a

/-- The left unitor at an algebra, as an adjoint equivalence. -/
@[reducible]
def leftAdjEquiv (a : _root_.Morita.Alg2.{u} k) :
    (assocData (assocEquivalence k)).tensorObj (unitData (assocEquivalence k) (leftEquivalence k) (rightEquivalence k)).unit a ≌
      a where
  hom := (unitData (assocEquivalence k) (leftEquivalence k) (rightEquivalence k)).lApp a
  inv := leftInvApp a
  unit := (appEquiv (leftEquivalence k) a).unit
  counit := (appEquiv (leftEquivalence k) a).counit
  left_triangle := (appEquiv (leftEquivalence k) a).left_triangle

/-- The right unitor at an algebra, read from `a` to `a ⊗ k`, as an adjoint equivalence. -/
@[reducible]
def rightAdjEquiv (a : _root_.Morita.Alg2.{u} k) :
    a ≌ (assocData (assocEquivalence k)).tensorObj a
      (unitData (assocEquivalence k) (leftEquivalence k) (rightEquivalence k)).unit where
  hom := rightInvApp a
  inv := (unitData (assocEquivalence k) (leftEquivalence k) (rightEquivalence k)).rApp a
  unit := (rightCounitIso a).symm
  counit := (rightUnitIso a).symm
  left_triangle := (symmEquiv (appEquiv (rightEquivalence k) a)).left_triangle

/-- The data of the symmetric monoidal Morita bicategory. -/
@[reducible]
def moritaData (k : Type u) [CommRing k] : SymmetricMonoidalBicategoryData (_root_.Morita.Alg2.{u} k) where
  unit := (unitData (assocEquivalence k) (leftEquivalence k) (rightEquivalence k)).unit
  tensor := (assocData (assocEquivalence k)).tensor
  associator a b c := assocAdjEquiv a b c
  associatorNat f g h := (assocData (assocEquivalence k)).assocNat f g h
  leftUnitor a := leftAdjEquiv a
  leftUnitorNat f := (unitData (assocEquivalence k) (leftEquivalence k) (rightEquivalence k)).lNat f
  rightUnitor a := rightAdjEquiv a
  rightUnitorNat f := rightInvNat f
  braiding a b := (braidingData k).bApp a b
  braidingNat f g := (braidingData k).bNat f g
  pentagonator a b c d := (pentagonatorData k).app a b c d
  middleUnit a b := middleCell a b
  leftUnit a b := ((twoUnitorsData k).leftApp a b).symm
  rightUnit a b := rightCell a b
  hexagonatorForward a b c := (hexagonatorsData k).hexR a b c
  hexagonatorReverse a b c := (hexagonatorsData k).hexS a b c
  syllepsis a b := ((syllepsisData k).fullTwistIso a b).symm

/-- It is the data of the bundled symmetric monoidal bicategory. -/
theorem moritaData_eq (k : Type u) [CommRing k] :
    moritaData k = symMonData (_root_.Morita.Alg2.symMonBicat k) :=
  rfl

end Canon.Bridge
