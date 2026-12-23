import Canon.DerivedGeometry.QCoh
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.LeftFibrationLocality

/-!
# Quasi-coherent sheaves through a family over animated algebras

When dg algebras model animated algebras, any family over animated algebras equivalent to the
module family over dg algebras computes quasi-coherent sheaves: they are the coCartesian sections
of it over the points of the prestack, as symmetric monoidal infinity-categories and compatibly
with the evaluations.

## Main results

* `DerivedGeometry.Prestack.isEquivalence_dgPoints_fst`: the dg points model the points.
* `DerivedGeometry.Prestack.exists_qcohTensor_model`: sheaves through an equivalent family.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- When dg algebras model animated algebras, the dg points model the points. -/
theorem isEquivalence_dgPoints_fst (hT : InfinityCat.IsEquivalence (toAnimated k))
    (Y : Prestack k) : InfinityCat.IsEquivalence ((dgPoints Y).ι ≫ fst _ _) := by
  obtain ⟨-, -, G, -, hG⟩ := id hT
  have := animatedAlgebras.quasicategory k
  exact ((leftFibrations.isCoCartesianFibration Y.2).exists_isEquivalence_lift_of_isPullback
    (isPullback_dgPoints Y) hT hG.symm).1

/-- Quasi-coherent sheaves are the coCartesian sections over the points of any family over
animated algebras that is equivalent to the module family, compatibly with evaluations. -/
theorem exists_qcohTensor_model [Algebra ℚ k] (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hM : IsCoCartesianFibration (moduleFamilyProj k)) (Y : Prestack k) {X : SSet.{u + 1}}
    {q : X ⟶ (animatedAlgebras k : SSet.{u + 1}) ⊗ NFin.{u + 1}} {j : moduleFamily k ⟶ X}
    (hq : IsCoCartesianFibration q) (hj : InfinityCat.IsEquivalence j)
    (hw : j ≫ q = moduleFamilyProj k ≫ toAnimated k ▷ NFin.{u + 1}) :
    ∃ Φ : (QCohTensor Y : SSet.{u + 1}) ⟶
        (coCartesianSections q (Y.proj ▷ NFin.{u + 1}) : SSet.{u + 1}),
      InfinityCat.IsEquivalence Φ ∧
      IsSymMonFunctor (qcohProj Y) (coCartesianSectionsProj q (Y.proj ▷ NFin.{u + 1})) Φ ∧
      ∀ y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌,
        AreNaturallyEquivalentOver q (evaluation Y y ≫ (Mod _).ι ≫ j)
          (Φ ≫ coCartesianSectionsEval q (Y.proj ▷ NFin.{u + 1}) y.1.1) := by
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  obtain ⟨Φ, hΦ, hp, hc, he⟩ := exists_coCartesianSections_transport hM hq
    (hT.whiskerRight NFin.{u + 1}) hj hw (g := dgPoints.algebra Y ▷ NFin.{u + 1})
    (g' := Y.proj ▷ NFin.{u + 1}) (isEquivalence_dgPoints_fst hT Y)
    (by rw [← comp_whiskerRight, (isPullback_dgPoints Y).w, ← comp_whiskerRight])
  refine ⟨Φ, hΦ, ⟨hp, hc⟩, fun y => ?_⟩
  exact (congrArg (fun w => AreNaturallyEquivalentOver q w _)
    (Subcomplex.lift_ι_assoc _ _ j)).mpr (he y)

end DerivedGeometry.Prestack
