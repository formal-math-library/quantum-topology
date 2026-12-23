import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Segal
import Canon.Lemmas.ClassicalLanglands.Mukai.LinearPullback
import Canon.Lemmas.InfinityCat.CutBaseChange
import Canon.Lemmas.InfinityCat.RelativeLocalization.Strict

/-!
# The localised family of derived categories of quasi-coherent sheaves

The localisation of the tuples of K-flat complexes relative to the base is a family of derived
categories of quasi-coherent sheaves.  In every family the value at a scheme, as tensored over the
value at another scheme, has itself as its underlying infinity-category.

## Main results

* `AlgebraicGeometry.Scheme.isDerivedQCohFamily_relativeLocalization`
* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.isEquivalence_underlying`
-/

universe u

open CategoryTheory Limits SSet InfinityCat

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)}

variable (P) in
/-- **The localisation of the tuples of K-flat complexes relative to the base is a family of derived
categories of quasi-coherent sheaves.** -/
theorem isDerivedQCohFamily_relativeLocalization :
    IsDerivedQCohFamily P
      (relativeLocalization.unit (nerveMap (KFlatTuple.proj.{u} (P := P)))
        {e | KFlatTuple.quasiIso P (e : ComposableArrows _ 1).hom})
      (relativeLocalization.toBase (nerveMap (KFlatTuple.proj.{u} (P := P)))
        {e | KFlatTuple.quasiIso P (e : ComposableArrows _ 1).hom}) := by
  have := @quasicategory_of_innerFibration _ (operatorBase P)
    (relativeLocalization.toBase (nerveMap (KFlatTuple.proj.{u} (P := P)))
      {e | KFlatTuple.quasiIso P (e : ComposableArrows _ 1).hom})
    ⟨(relativeLocalizationData _ _).hp⟩ _
  refine ⟨(Category.assoc _ _ _).trans ((congrArg _ (relativeLocalizationData _ _).fac).trans
    (pushout.inl_desc _ _ _)), isLocalization_of_isLocalizationAt_mem
      (isLocalizationAt_of_generated (isLocalizationAt_relativeLocalization_unit _ _)
        (fun _ he => he.1) fun _ _ G hG e he => KFlatTuple.isInvertibleEdge_of_quasiIso _ G
          (fun e he => hG e ⟨KFlatTuple.quasiIso_of_verticalQuasiIso he, ?_⟩) e he)⟩
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  cases he
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {E : SSet.{u + 1}} {L : nerve (KFlatTuple P) ⟶ E} {q : E ⟶ operatorBase P}
  (h : IsDerivedQCohFamily P L q) {X Z : P.FullSubcategory}

include h

/-- The monoidal categories over the schemes of a family are monoidal. -/
theorem IsDerivedQCohFamily.isDeltaMonoidal (W : P.FullSubcategory) :
    IsDeltaMonoidal 1 (monoidalQCoh.proj q W) :=
  isDeltaMonoidal_of_isPullback_cut (IsPullback.of_hasPullback _ _)
    (h.isSymmetricMonoidal_schemeFibreProj W)

/-- In a family the value at a scheme underlies the same value as tensored over another. -/
theorem IsDerivedQCohFamily.isEquivalence_underlying {F : monoidalQCoh q Z ⟶ monoidalQCoh q X}
    (hF : F ≫ monoidalQCoh.proj q X = monoidalQCoh.proj q Z)
    {U : (tensoredUnderlying (monoidalQCoh.proj q Z)
      (leftModuleOfFunctor.toAlgebra (monoidalQCoh.proj q X) F) : SSet.{u + 1}) ⟶ familyValue q X}
    (hU : U ≫ (familyValue q X).ι = (Subcomplex.ι _) ≫
      leftModuleOfFunctor.source (monoidalQCoh.proj q X) F ≫ monoidalQCoh.incl q X) :
    InfinityCat.IsEquivalence U := by
  obtain ⟨j, hj⟩ := exists_deltaUnderlyingIso q X
  have := (h.isDeltaMonoidal X).isCoCartesianFibration.1
  rw [(cancel_mono (familyValue q X).ι).1 (hU.trans (fibreSource_comp_ι hF hj).symm)]
  exact (FurtherTheory.ModuleAlong.isEquivalence_fibreSource_zero (h.isDeltaMonoidal Z)
    (h.isDeltaMonoidal X) hF).comp (isEquivalence_of_isIso j.hom)

end AlgebraicGeometry.Scheme
