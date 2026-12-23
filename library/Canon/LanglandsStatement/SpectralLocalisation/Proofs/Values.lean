import Canon.DerivedGeometry.QCoh.Proofs
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.LanglandsStatement.Proofs.SpectralLocalisationAssembly
import Canon.Lemmas.LanglandsStatement.Proofs.RestrictionFamilyColimit

/-!
# Formal inputs of spectral localisation

The sheaves on the prestacks of the families form quasicategories, pullback of sheaves preserves
small colimits, and the family of the `Rep(G)_I` has a colimit in presentable infinity-categories
as soon as its values are presentable and the restrictions to diagonals have left adjoints.

## Main results

* `LanglandsStatement.quasicategory_spreadSheaves`
* `LanglandsStatement.quasicategory_sheavesWithTuples`
* `LanglandsStatement.preservesSmallColimits_forgetConeTransformation`
* `LanglandsStatement.exists_isFamilyColimit_spreadSheaves`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat SSet Simplicial Opposite

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The sheaves on `W_{X^I}` form a quasicategory. -/
theorem quasicategory_spreadSheaves (I : SurjectionIndex.{u}) :
    Quasicategory ((spreadSheaves X W).obj I) :=
  Prestack.quasicategory_qcoh _

/-- The sheaves on the local systems with tuples form a quasicategory. -/
theorem quasicategory_sheavesWithTuples (I : SurjectionIndex.{u}) :
    Quasicategory ((sheavesWithTuples X W).obj I) :=
  Prestack.quasicategory_qcoh _

/-- Pullback along forgetting the points preserves small colimits. -/
theorem preservesSmallColimits_forgetConeTransformation (I : SurjectionIndex.{u}) :
    SSet.PreservesSmallColimits.{u}
      ((forgetConeTransformation X W).app I :
        (Prestack.QCoh (localSystems X W) : SSet.{u + 1}) ⟶ (sheavesWithTuples X W).obj I) :=
  ((qcoh_is_limit_over_points_proved k).2.2.2.1 _ _
    (forgetTuple X W (ULift.down I).carrier)).2

/-- The colimit in `Pr^L` of presentable `Rep(G)_I` along left adjoints of restriction. -/
theorem exists_isFamilyColimit_spreadSheaves
    (hp : ∀ I, @InfinityCat.IsPresentable.{u} ((spreadSheaves X W).obj I)
      (quasicategory_spreadSheaves X W I))
    (hl : ∀ {I J : SurjectionIndex.{u}} (f : I ⟶ J),
      ∃ l : (⟨(spreadSheaves X W).obj J, quasicategory_spreadSheaves X W J⟩ : SSet.QCat.{u + 1}) ⟶
          ⟨(spreadSheaves X W).obj I, quasicategory_spreadSheaves X W I⟩,
        Nonempty (InfinityCat.Adjunction l (ObjectProperty.homMk ((spreadSheaves X W).map f) :
          (⟨(spreadSheaves X W).obj I, quasicategory_spreadSheaves X W I⟩ : SSet.QCat.{u + 1}) ⟶
            ⟨(spreadSheaves X W).obj J, quasicategory_spreadSheaves X W J⟩))) :
    ∃ (C : SSet.QCat.{u + 1}) (j : restrictionFamily (spreadSheaves X W) ⟶ C.obj),
      IsFamilyColimit.{u} (restrictionFamily.proj (spreadSheaves X W)) j :=
  exists_isFamilyColimit_restrictionFamily _ hp hl

end LanglandsStatement

end
