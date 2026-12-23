import Canon.Lemmas.DerivedGeometry.PullbackHomotopyComp
import Canon.Lemmas.DerivedGeometry.QCohPullbackColimits
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.PointsInOpen
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Forgetful.Proofs.LiftedFiniteType
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Forgetful.Proofs.LiftedRestriction
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Forgetful.ReducedTargets
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Points.Proofs.CrystalFamily
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Proofs.ExtendedFamilies
import Canon.Lemmas.InfinityCat.CoCartesianSectionsConservative
import Canon.Lemmas.InfinityCat.MappingSimplexDescent
import Canon.Lemmas.InfinityCat.PresentableTensor.Reflects
import Canon.Lemmas.SSet.SliceSeparated

/-!
# Pullback along the map to the de Rham prestack is conservative

For the derived stack `Y` of a smooth separated scheme of finite type, D-modules are sections over
the points of the scheme in reduced algebras of finite type.  Such a point lifts to the algebra,
and is then joined to the image of a point of `Y`.  So a map of D-modules whose pullback to
quasi-coherent sheaves on `Y` is invertible is invertible.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, Lemma 2.2.6.

## Main results

* `DerivedGeometry.exists_toReductionPoint_obj_eq`: classical points come from points of finite
  type of the scheme.
* `DerivedGeometry.isConservative_underlyingPullback_toDeRham`: the theorem.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.diagramMappingSimplex AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

open Prestack
open DeRhamLine (finiteTypeAlgebras)

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- The classical points of a smooth separated scheme come from its points of finite type. -/
theorem exists_toReductionPoint_obj_eq {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [IsSeparated X.hom] (z : ReductionPoint X) :
    ∃ y, (toReductionPoint X).obj y = z := by
  obtain ⟨l, hl⟩ := ReductionPoint.exists_lift z
  exact ⟨⟨z.1, l⟩, Sigma.ext rfl (heq_of_eq hl)⟩

variable {F : (smoothSeparatedFiniteType k).FullSubcategory ⥤ Prestack k}
  (η : (smoothSeparatedFiniteType k).ι ⋙ schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _)

/-- **Pullback from D-modules to quasi-coherent sheaves is conservative** on the derived stack of
a smooth separated scheme of finite type. -/
theorem isConservative_underlyingPullback_toDeRham
    (X : (smoothSeparatedFiniteType k).FullSubcategory)
    (hη : IsUniversalMapTo IsDerivedStack (η.app X)) {q : F.obj X ⟶ deRham (F.obj X)}
    (hq : IsToDeRham q) : IsConservative (underlyingPullback q) := by
  intro s t e he
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensor_NFin _
  have hM := isCoCartesianFibration_moduleFamilyProj (k := k)
  have := hM.1
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  have : LocallyOfFinitePresentation X.obj.hom := inferInstance
  have : Smooth ((smoothSeparatedFiniteType k).ι.obj X).hom := inferInstanceAs (Smooth X.obj.hom)
  have : IsSeparated ((smoothSeparatedFiniteType k).ι.obj X).hom :=
    inferInstanceAs (IsSeparated X.obj.hom)
  have : LocallyOfFiniteType ((smoothSeparatedFiniteType k).ι.obj X).hom :=
    inferInstanceAs (LocallyOfFiniteType X.obj.hom)
  obtain ⟨D⟩ := DiscreteHomotopy.nonempty (k := k)
  obtain ⟨j, hjs, -⟩ := liftedPoints.exists_finiteTypeLifts D F η X
    (isEquivalence_restrict_toDgPointsAt_smooth η D X hη)
  obtain ⟨W, hW₀, hW₁, -⟩ := exists_homotopy_reductionPoints D F η hq
    (isEquivalence_schemeOnClassicalPoints (isEquivalence_toAnimated k) _ hη) hjs
  have hp : IsCoCartesianFibration (qcohProj (deRham (F.obj X))) :=
    hM.isCoCartesianFibration_familiesProj
  have := hp.1
  let gD : (dgPoints (deRham (F.obj X)) : SSet.{u + 1}) ⊗ NFin.{u + 1} ⟶
      DGAlgebra k ⊗ NFin.{u + 1} := dgPoints.algebra (deRham (F.obj X)) ▷ NFin.{u + 1}
  let ε := e.map (DMod (F.obj X)).ι
  have hε : (coCartesianSectionsProj (moduleFamilyProj k) gD).app _ ε.edge =
      NFin.σ 0 (NFin.pt.{u + 1} 1) :=
    (congrArg (fun φ : (DMod (F.obj X) : SSet.{u + 1}) ⟶ NFin.{u + 1} => φ.app (op ⦋1⦌) e.edge)
      (fibre_ι_comp (qcohProj (deRham (F.obj X))) (NFin.pt.{u + 1} 1))).trans
        (SSet.const_app_one _ _)
  -- values at images of lifted points
  have himage : ∀ y : (dgPoints (F.obj X) : SSet.{u + 1}) _⦋0⦌,
      (moduleFamily k).IsInvertibleEdge ((coCartesianSectionsEval (moduleFamilyProj k) gD
        ((dgPointsMap q).app _ y)).app _ ε.edge) := by
    intro y
    have h := (isInvertibleEdge_iff_edge _).1
      ((he.map (QCoh (F.obj X)).ι).map (evaluation (F.obj X) y ≫ (Mod _).ι))
    refine (congrArg (moduleFamily k).IsInvertibleEdge ?_).mp h
    refine (congrArg (fun φ => φ.app (op ⦋1⦌) e.edge)
      (show underlyingPullback q ≫ (QCoh (F.obj X)).ι ≫ evaluation (F.obj X) y ≫ (Mod _).ι =
        (QCoh (deRham (F.obj X))).ι ≫ coCartesianSectionsEval (moduleFamilyProj k) gD
          ((dgPointsMap q).app _ y) by
        rw [underlyingPullback, Subcomplex.lift_ι_assoc, Category.assoc, pullback_evaluation_ι]
        exact congrArg ((QCoh (deRham (F.obj X))).ι ≫ ·) (Subcomplex.lift_ι _ _)))
  have hεR : (coCartesianSections (moduleFamilyProj k)
      (ReductionPoint.toDgPoints (η.app X) ▷ NFin.{u + 1} ≫ gD) : SSet.{u + 1}).IsInvertibleEdge
      ((coCartesianSectionsRestrict (moduleFamilyProj k) gD
        (ReductionPoint.toDgPoints (η.app X))).app _ ε.edge) := by
    refine isInvertibleEdge_coCartesianFamilies_of_forall
      (ε.map (coCartesianSectionsRestrict (moduleFamilyProj k) gD
        (ReductionPoint.toDgPoints (η.app X)))) (z := NFin.pt.{u + 1} 1) ?_ fun x => ?_
    · exact (congrArg (fun φ => φ.app (op ⦋1⦌) ε.edge) (coCartesianSectionsRestrict_proj
        (moduleFamilyProj k) gD (ReductionPoint.toDgPoints (η.app X)))).trans hε
    obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := exists_toReductionPoint_obj_eq z
    let E := MapEdge.component W hW₀ hW₁ (nerveEquiv.symm y)
    have hy : (nerveMap (toReductionPoint X.obj)).app (op ⦋0⦌) (nerveEquiv.symm y) =
        nerveEquiv.symm ((toReductionPoint X.obj).obj y) :=
      ComposableArrows.ext₀ rfl
    refine (congrArg (moduleFamily k).IsInvertibleEdge ?_).mpr
      (isInvertibleEdge_eval_of_edge ε hε E (himage _))
    refine ((congrArg (fun φ => φ.app (op ⦋1⦌) ε.edge) (coCartesianSectionsRestrict_eval
      (moduleFamilyProj k) gD (ReductionPoint.toDgPoints (η.app X)) _))).trans ?_
    exact congrArg (fun v => (coCartesianSectionsEval (moduleFamilyProj k) gD v).app _ ε.edge)
      (congrArg ((ReductionPoint.toDgPoints (η.app X)).app _) hy.symm)
  have hR : InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k) gD
      (ReductionPoint.toDgPoints (η.app X))) :=
    ReductionPoint.isEquivalence_restrict_of_isUniversalMapTo (η.app X) hη
  exact isInvertibleEdge_of_edge_eq (f := Edge.mk' e.edge) rfl
    (Straightening.isInvertibleEdge_fibre hp e.edge
      (isCoCartesianEdge_of_isInvertibleEdge inferInstance (Edge.mk' _)
        (hR.isInvertibleEdge_of_app hεR)))

end DerivedGeometry

end
