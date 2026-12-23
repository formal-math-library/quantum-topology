import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.MapOfAlgebraEdge
import Canon.Lemmas.DerivedGeometry.QCohPullbackColimits
import Canon.Lemmas.IntegralTransform.TotalisationConservative
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique
import Canon.Lemmas.Quasicategory.NerveArrows

/-!
# Pullbacks to affine points detect isomorphisms of sheaves

Every dg point of a prestack is the image of a dg point of an affine prestack under a map to it,
and evaluations at dg points detect invertibility.  So a map of quasi-coherent sheaves is
invertible once its pullbacks along all maps from affine prestacks are.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.1.1.

## Main results

* `DerivedGeometry.Prestack.exists_dgPoint_spec`: every dg point comes from an affine one.
* `DerivedGeometry.Prestack.isIso_of_forall_pullback`: maps covering all dg points.
* `DerivedGeometry.Prestack.isIso_of_forall_pullback_spec`: the criterion.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- Every dg point of a prestack is the image of a dg point of an affine prestack. -/
theorem exists_dgPoint_spec {W : Prestack k} (y : (dgPoints W : SSet.{u + 1}) _⦋0⦌) :
    ∃ (A : (animatedAlgebras k) _⦋0⦌) (t : Spec A ⟶ W)
      (y' : (dgPoints (Spec A) : SSet.{u + 1}) _⦋0⦌), (dgPointsMap t).app _ y' = y := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨⟨x, R⟩, hy⟩ := y
  let A := (toAnimated k).app _ R
  obtain ⟨f, hf, hfx⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial W.property
    (Spec A).proj (InfinityCat.HomInitial.isStronglyInitial_identity A) x
    (hy.trans (Spec.proj_identityPoint A).symm)
  exact ⟨A, ObjectProperty.homMk (Over.homMk f hf),
    ⟨(Spec.identityPoint A, R), Spec.proj_identityPoint A⟩, Subtype.ext (Prod.ext hfx rfl)⟩

variable [Algebra ℚ k] [SSet.Quasicategory (DGAlgebra k)]

/-- **Pullbacks along maps jointly surjective on dg points detect isomorphisms of sheaves.** -/
theorem isIso_of_forall_pullback (hq : IsCoCartesianFamily (moduleFamilyProj k))
    {W : Prestack k} {ι : Type*} {V : ι → Prestack k} (t : ∀ i, V i ⟶ W)
    (ht : ∀ y : (dgPoints W : SSet.{u + 1}) _⦋0⦌, ∃ i y', (dgPointsMap (t i)).app _ y' = y)
    {M N : qcohHo.obj (op W)} (d : M ⟶ N)
    (h : ∀ i, IsIso ((qcohHo.map (t i).op).toFunctor.map d)) : IsIso d := by
  have := quasicategory_qcoh W
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have : InnerFibration (moduleFamilyProj k) := hq.1.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (QCohTensor W : SSet.{u + 1}) :=
    quasicategory_coCartesianSections_of_innerFibration _ _
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective M
  obtain ⟨x', rfl⟩ := Truncated.HomotopyCategory.mk_surjective N
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq (E := (QCoh W : SSet.{u + 1})) d
  refine (isInvertibleEdge_iff_isIso_class e).1 ?_
  suffices he : (QCohTensor W : SSet.{u + 1}).IsInvertibleEdge (e.edge).1 by
    exact isInvertibleEdge_of_edge_eq (f := Edge.mk' e.edge) rfl
      (Straightening.isInvertibleEdge_fibre
        (isSymmetricMonoidal_qcohProj hq W).isCoCartesianFibration _
        (isCoCartesianEdge_of_isInvertibleEdge
          (isSymmetricMonoidal_qcohProj hq W).isCoCartesianFibration.1 (Edge.mk' _) he))
  refine isInvertibleEdge_coCartesianSections_of_forall (Edge.mk' e.edge.1)
    (z := NFin.pt.{u + 1} 1) ?_ fun y => ?_
  · exact (congrArg (fun φ : (QCoh W : SSet.{u + 1}) ⟶ NFin.{u + 1} => φ.app _ e.edge)
      (InfinityCat.fibre_ι_comp (qcohProj W) (NFin.pt.{u + 1} 1))).trans
        (SSet.const_app_one_eq_σ _ _)
  obtain ⟨i, y', rfl⟩ := ht y
  have := quasicategory_qcoh (V i)
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  let F := (QCoh (V i)).ι ≫ evaluation (V i) y' ≫ (Mod _).ι
  have hI := (isInvertibleEdge_iff_edge _).1
    ((isInvertibleEdge_iff_isIso_class ((e.map (underlyingPullback (t i))).map F)).2
      (@Functor.map_isIso _ _ _ _ _ _ (SSet.hoFunctor.map F).toFunctor _ (h i)))
  refine (congrArg _ ?_).mp hI
  refine Eq.trans (congrArg (fun φ => φ.app _ e.edge)
    (show underlyingPullback (t i) ≫ (QCoh (V i)).ι ≫ evaluation (V i) y' ≫ (Mod _).ι =
      (QCoh W).ι ≫ evaluation W ((dgPointsMap (t i)).app _ y') ≫ (Mod _).ι by
        rw [underlyingPullback, Subcomplex.lift_ι_assoc, Category.assoc, pullback_evaluation_ι]))
    ?_
  exact congrArg (fun φ : (QCohTensor W : SSet.{u + 1}) ⟶ moduleFamily k =>
    φ.app _ ((QCoh W).ι.app _ e.edge))
    (show evaluation W ((dgPointsMap (t i)).app _ y') ≫ (Mod _).ι =
      coCartesianSectionsEval (moduleFamilyProj k) (dgPoints.algebra W ▷ NFin.{u + 1})
        ((dgPointsMap (t i)).app _ y') from Subcomplex.lift_ι _ _)

/-- **Pullbacks to affine points detect isomorphisms of sheaves.** -/
theorem isIso_of_forall_pullback_spec (hq : IsCoCartesianFamily (moduleFamilyProj k))
    {W : Prestack k} {M N : qcohHo.obj (op W)} (d : M ⟶ N)
    (h : ∀ (A : (animatedAlgebras k) _⦋0⦌) (t : Spec A ⟶ W),
      IsIso ((qcohHo.map t.op).toFunctor.map d)) : IsIso d :=
  isIso_of_forall_pullback hq (fun i : Σ A, (Spec A ⟶ W) => i.2) (fun y =>
    let ⟨A, t, y', hy⟩ := exists_dgPoint_spec y
    ⟨⟨A, t⟩, y', hy⟩) d fun i => h i.1 i.2

end DerivedGeometry.Prestack
