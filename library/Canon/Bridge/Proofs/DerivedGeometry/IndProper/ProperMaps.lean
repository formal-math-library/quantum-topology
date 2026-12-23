import Canon.Bridge.Proofs.DerivedGeometry.IndProper.ClosedImmersionAdjointable
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PullbackUniversal
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Lemmas.DerivedGeometry.IndProper.IndDescent
import Canon.Lemmas.DerivedGeometry.IndProper.LineProjection
import Canon.Lemmas.DerivedGeometry.IndProper.Proofs.SurjectionConservative

/-!
# Ind-proper maps give universally left adjointable maps of de Rham prestacks

Over a field of characteristic zero the homotopy categories of sheaves are triangulated with
coproducts, and pullback along jointly surjective families of schemes detects zero sheaves.  So
the de Rham map of every ind-proper map between prestacks locally almost of finite type is
universally left adjointable, closed immersions giving such maps and these being left adjointable
at every map into their targets, as soon as the projective line gives one.

## Main results

* `DerivedGeometry.Prestack.isUniversallyLeftAdjointable_deRhamMap_indProper`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet AlgebraicGeometry

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- **De Rham maps of ind-proper maps**, from the projective line. -/
theorem isUniversallyLeftAdjointable_deRhamMap_indProper
    (hP : IsUniversallyLeftAdjointable ((schemeDeRham k).map
      (Over.homMk (projectiveLine k).hom (Category.comp_id _) :
        Over.mk (projectiveLine k).hom ⟶
        Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))))))
    {Y Z : Prestack k} {f : Y ⟶ Z} (hf : IsIndProperOnReduced f)
    (hY : IsLocallyAlmostOfFiniteType Y) (hZ : IsLocallyAlmostOfFiniteType Z) :
    IsUniversallyLeftAdjointable (deRhamMap f) := by
  have := quasicategory_dgAlgebra k
  have hfam := isCoCartesianFamily_moduleFamilyProj k
  have : InnerFibration (moduleFamilyProj k) := hfam.1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨_, _, _, _, _, _, _, _, _, _, -⟩ := exists_triangulated_qcohHo (k := k)
  refine hf.isUniversallyLeftAdjointable_deRhamMap hfam (fun _ _ φ hφ _ g => hφ.isLeftAdjointableAt_field g)
    (isUniversallyLeftAdjointable_of_isProper_algSpec
      (fun φ hY' _ => ClosedSupport.isUniversallyLeftAdjointable_schemeDeRham_of_isClosedImmersion φ
        hY') hP (fun φ hφ g => hφ.isLeftAdjointableAt_field g)
      fun {X} hX {ι} _ W g hg {V} m A t M hM => ?_) hY hZ
  have := hX.2.1
  have : LocallyOfFinitePresentation X.hom := inferInstance
  exact isZero_of_pullback_mapLeft_schemeDeRham g hg m t (fun T => isStableCategory_qcoh T)
    (fun T => (qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
      exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
      exists_adjunction_baseChange T).2.2) M hM

end DerivedGeometry.Prestack

end
