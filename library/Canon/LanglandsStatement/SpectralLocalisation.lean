import Canon.LanglandsStatement.RestrictionFamily

/-!
# The maps of families behind spectral localisation

Restriction of local systems to tuples and pullback from `Maps(X_dR, W)` are maps between the
families of the `QCoh (W_{X^I})`, of the `QCoh (Maps(X_dR, W) × (X^I)_dR)` and the constant one.

## Main definitions

* `LanglandsStatement.evaluationPullback X W`, `LanglandsStatement.forgetPullback X W`: the maps
  of families `ev^*` and `pr^*`.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite DerivedGeometry InfinityCat
open MonoidalCategory CartesianMonoidalCategory SSet

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [CommRing k] [Algebra ℚ k] (X : Over (Spec (CommRingCat.of k)))
  (W : Prestack k)

/-- The pullbacks `ev_I^*` along restriction to tuples, as a natural transformation. -/
def evaluationTransformation : spreadSheaves X W ⟶ sheavesWithTuples X W where
  app I := Prestack.underlyingPullback (restrictToTuple X W (ULift.down I).carrier)
  naturality I J f := by
    change Prestack.underlyingPullback (spreadDiagonal X W (ULift.down f).toFun) ≫ _ =
      _ ≫ Prestack.underlyingPullback (tupleChange X W (ULift.down f).toFun)
    rw [← underlyingPullback_comp, ← underlyingPullback_comp, restrictToTuple_spreadDiagonal]

/-- The pullbacks `pr^*` from `Maps(X_dR, W)`, as a cone. -/
def forgetConeTransformation :
    (Functor.const _).obj (Prestack.QCoh (localSystems X W) : SSet.{u + 1}) ⟶
      sheavesWithTuples X W where
  app I := Prestack.underlyingPullback (forgetTuple X W (ULift.down I).carrier)
  naturality I J f := by
    change 𝟙 _ ≫ _ = _ ≫ Prestack.underlyingPullback (tupleChange X W (ULift.down f).toFun)
    rw [Category.id_comp, ← underlyingPullback_comp, tupleChange_forgetTuple]

/-- The map of families `ev^*`: on the term of `I` it is pullback along the restriction
`Maps(X_dR, W) × (X^I)_dR ⟶ W_{X^I}`.  Here `W` is any prestack and `X` any scheme over any
commutative `ℚ`-algebra; the source has `pt/Ǧ` and a smooth curve.

See more: gaitsgory-outline-gl2 p.33 ; gaitsgory-outline-gl2 p.31
Convention: the source's ev^* on the terms at the finite sets of the presentation Ran(X) = colim (X^I)_dR, as a map of the families of these terms. -/
def evaluationPullback :
    restrictionFamily (spreadSheaves X W) ⟶ restrictionFamily (sheavesWithTuples X W) :=
  restrictionFamilyMap (evaluationTransformation X W)

/-- The map of families `pr^*` from the constant family at `QCoh (Maps(X_dR, W))`: on the term of
`I` it is pullback along the projection from `Maps(X_dR, W) × (X^I)_dR`.  Here `W` is any prestack
and `X` any scheme over any commutative `ℚ`-algebra; the source has `pt/Ǧ` and a smooth curve.

See more: gaitsgory-outline-gl2 p.33 ; gaitsgory-outline-gl2 p.31
Convention: the source's (id × p)^* on the terms at the finite sets of the presentation Ran(X) = colim (X^I)_dR, as a map from the constant family. -/
def forgetPullback :
    (Prestack.QCoh (localSystems X W) : SSet.{u + 1}) ⊗ surjectionBase.{u} ⟶
      restrictionFamily (sheavesWithTuples X W) :=
  restrictionFamilyCone (forgetConeTransformation X W)

/-- `ev^*` lies over the base. -/
theorem evaluationPullback_proj :
    evaluationPullback X W ≫ restrictionFamily.proj (sheavesWithTuples X W) =
      restrictionFamily.proj (spreadSheaves X W) :=
  restrictionFamilyMap_proj _

/-- `pr^*` lies over the base. -/
theorem forgetPullback_proj :
    forgetPullback X W ≫ restrictionFamily.proj (sheavesWithTuples X W) =
      snd _ surjectionBase.{u} :=
  restrictionFamilyCone_proj _

end LanglandsStatement

end
