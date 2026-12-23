import Canon.DerivedGeometry.QCohFunctor
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.InfinityCat.FunctorModule.Start
import Canon.Lemmas.InfinityCat.Limits.PreservesSmallLimitsCalculus
import Canon.Lemmas.InfinityCat.SectionsFunctor.Adjunction
import Canon.Lemmas.InfinityCat.SectionsFunctor.Change
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# The infinity-categories under the DG categories of sheaves

The infinity-category under the DG category of sheaves on a prestack is that of the sheaves,
naturally in the prestack.  So `QCoh`, with the action of the complexes forgotten, is the functor
that sends a prestack to its coCartesian sections and a map of prestacks to the pullback along it.

These sections over the dg points are the sections over the points of an equivalent family over
animated algebras, which are a right adjoint on the left fibrations.  So this functor carries
colimits of prestacks to limits of infinity-categories.

## Main results

* `DerivedGeometry.sheavesFunctor`: the functor of sheaves and pullback.
* `DerivedGeometry.areNaturallyEquivalent_qcohFunctor_underlying`
* `DerivedGeometry.preservesSmallLimits_qcohFunctor_underlying`
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open SimplicialCategory (sHom)
open InfinityCat.SectionsFunctor (IsInvariant sectionsAt sectionsFunctor)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

variable (k) in
/-- The dg points as a simplicial functor of the prestack. -/
abbrev dgPointsFunctor : EnrichedFunctor SSet.{u + 1} (Prestack k) SSet.{u + 1} where
  obj Y := (Prestack.dgPoints Y : SSet.{u + 1})
  map := Prestack.dgPointsSHom
  map_id Y := by
    apply (SSet.unitHomEquiv _).injective
    apply Functor.functorHom_ext
    intro m f
    ext x
    rfl
  map_comp X Y Z := by
    ext d ⟨a, b⟩
    apply Functor.functorHom_ext
    intro m f
    ext x
    rfl

/-- The dg algebras of the points are invariant under the maps of prestacks. -/
theorem isInvariant_algebra : IsInvariant (dgPointsFunctor k)
    fun Y => Prestack.dgPoints.algebra Y ▷ NFin.{u + 1} :=
  fun _ _ _ _ _ _ _ _ => rfl

variable [Algebra ℚ k]

variable (k) in
/-- Quasi-coherent sheaves, with pullback, as a simplicial functor to infinity-categories. -/
abbrev sheavesFunctor : EnrichedFunctor SSet.{u + 1} (Prestack k)ᵒᵖ CatObj.{u + 1} :=
  sectionsFunctor (moduleFamilyProj k) (NFin.pt.{u + 1} 1) (isInvariant_algebra (k := k))
    fun Y => (LinearSheaves.isStableCategory_qcoh Y).quasicategory

variable (k) in
/-- The sheaf under an object of the DG category of sheaves. -/
def underlyingSheaf (Y : (Prestack k)ᵒᵖ) :
    ((sheafFunctor k).comp SSet DGCatCont.underlyingFunctor).obj Y ⟶ (sheavesFunctor k).obj Y :=
  FurtherNotions.functorModuleFamily (Prestack.qcohProj Y.unop)
    (Prestack.pullback (Prestack.toPoint Y.unop)) 0

/-- Pullback in the DG categories of sheaves is pullback of the sheaves. -/
theorem isNatural_underlyingSheaf : CoherentNerve.IsNatural (underlyingSheaf k) := by
  intro X Y d σ
  apply Subtype.ext
  apply Functor.functorHom_ext
  intro m f
  ext s
  apply Subtype.ext
  refine Eq.trans (b := (Prestack.pullbackAction Y.unop X.unop).app m
    (((FurtherNotions.functorModuleFamily (Prestack.qcohProj X.unop)
      (Prestack.pullback (Prestack.toPoint X.unop)) 0).app m s).1,
      (sHom Y.unop X.unop).map f σ)) rfl ?_
  refine (congrArg (fun t => (Prestack.pullbackAction Y.unop X.unop).app m
    (t, (sHom Y.unop X.unop).map f σ)) (FurtherNotions.functorModuleFamily_app _ _ s)).trans ?_
  let a := (((sheafFunctor k).comp SSet DGCatCont.underlyingFunctor).map X Y).app d σ
  let s' : (fibre (functorModule.toBase (Prestack.qcohProj Y.unop)
      (Prestack.pullback (Prestack.toPoint Y.unop))) (NMarked.pt 0) : SSet.{u + 1}).obj m :=
    a.1.app m f s
  let τ := (Subcomplex.lift (LinearSheaves.pullbackTuples Y.unop X.unop)
    (LinearSheaves.range_pullbackTuples_le Y.unop X.unop)).app m ((sHom Y.unop X.unop).map f σ)
  refine Eq.trans ?_ (Eq.trans (b := ((FurtherNotions.functorModuleFamily (Prestack.qcohProj Y.unop)
      (Prestack.pullback (Prestack.toPoint Y.unop)) 0).app m s').1)
    (FurtherNotions.functorModuleFamily_app _ _ s').symm rfl)
  exact congrArg ((arrowEnd _ 0).app m) (functorModule.arrow_action s.1 τ).symm

/-- **`QCoh` without the action of the complexes** is the functor of sheaves and pullback. -/
theorem areNaturallyEquivalent_qcohFunctor_underlying
    (h : ∀ Y : Prestack k, Quasicategory (Prestack.QCoh Y : SSet.{u + 1})) :
    AreNaturallyEquivalent (qcohFunctor h ≫ DGCatCont.underlying k)
      ((CoherentNerve.opNerveIso (Prestack k)).inv ≫
        CoherentNerve.mapOfEnriched (sheavesFunctor k)) := by
  have hn := (areNaturallyEquivalent_mapOfEnriched _ _ (underlyingSheaf k) isNatural_underlyingSheaf
    fun Y => LinearSheaves.isEquivalence_functorModuleFamily Y.unop).comp_left
      (CoherentNerve.opNerveIso (Prestack k)).inv
  rw [CoherentNerve.mapOfEnriched_comp, ← Category.assoc] at hn
  exact hn

/-- **`QCoh` without the action of the complexes** carries colimits of prestacks to limits of
infinity-categories. -/
theorem preservesSmallLimits_qcohFunctor_underlying
    (h : ∀ Y : Prestack k, Quasicategory (Prestack.QCoh Y : SSet.{u + 1})) :
    InfinityCat.PreservesSmallLimits.{w} (qcohFunctor h ≫ DGCatCont.underlying k) := by
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  have hA := animatedAlgebras.quasicategory k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory ((animatedAlgebras k : SSet.{u + 1}) ⊗ NFin.{u + 1}) :=
    quasicategory_tensorObj _ _
  have : Quasicategory CatInfty.{u + 1} := Straightening.quasicategory_catInfty
  have hC : Quasicategory (SimplicialNerve CatObj.{u + 1}) := this
  have hP : Quasicategory (SimplicialNerve (Prestack k)) := LFib.quasicategory_nerve _
  have : Quasicategory (SimplicialNerve (Prestack k)).op := JoyalHorn.quasicategory_op
  obtain ⟨X, q, j, hq, hj, hw⟩ :=
    IsCoCartesianFamily.exists_replacement (isCoCartesianFamily_moduleFamilyProj k) hT
  let v : NFin.{u + 1} _⦋0⦌ := NFin.pt.{u + 1} 1
  have hM := isCoCartesianFibration_moduleFamilyProj k
  let a := fun Y : Prestack k => Prestack.dgPoints.algebra Y ▷ NFin.{u + 1}
  have hra : ∀ Y : Prestack k, ((Prestack.dgPoints Y).ι ≫ fst _ _) ▷ NFin.{u + 1} ≫
      Y.proj ▷ NFin.{u + 1} = a Y ≫ toAnimated k ▷ NFin.{u + 1} := fun Y => by
    rw [← comp_whiskerRight, (Prestack.isPullback_dgPoints Y).w, ← comp_whiskerRight]
  have hinv : IsInvariant (dgPointsFunctor k) fun Y => a Y ≫ toAnimated k ▷ NFin.{u + 1} :=
    fun _ _ _ _ _ _ _ _ => rfl
  have hQ : ∀ Y : Prestack k, Quasicategory
      (sectionsAt (dgPointsFunctor k) q (fun Y => a Y ≫ toAnimated k ▷ NFin.{u + 1}) v Y :
        SSet.{u + 1}) := fun Y => by
    have := innerFibration_familiesProj (g := a Y ≫ toAnimated k ▷ NFin.{u + 1}) hq.1.1
    exact quasicategory_fibre _ v
  have h₁ := SectionsFunctor.areNaturallyEquivalent_postcomp v
    (isInvariant_algebra (k := k)) hinv hM hq.1 (hT.whiskerRight NFin.{u + 1}) hj hw
    (fun Y => (LinearSheaves.isStableCategory_qcoh Y).quasicategory) hQ
  have h₂ := SectionsFunctor.areNaturallyEquivalent_restrict v
    (P := dgPointsFunctor k) (P' := SectionsFunctor.leftForget _)
    (fun Y : Prestack k => (Prestack.dgPoints Y).ι ≫ fst _ _) (fun _ _ _ _ _ _ _ => rfl)
    hinv SectionsFunctor.isInvariant_overBase hra hq.1
    (Prestack.isEquivalence_dgPoints_fst hT) hQ
    (SectionsFunctor.quasicategory_sectionsAt hq.1 v)
  have : Quasicategory (SimplicialNerve (Prestack k)ᵒᵖ) :=
    quasicategory_of_iso (CoherentNerve.opNerveIso (Prestack k)).symm
  have hG := SectionsFunctor.preservesSmallLimits_mapOfEnriched.{w} hq.1 v
  have hQ' : InfinityCat.PreservesSmallLimits.{w}
      (CoherentNerve.mapOfEnriched (sheavesFunctor k)) :=
    (hG.of_areNaturallyEquivalent h₂).of_areNaturallyEquivalent h₁.symm
  exact (hQ'.iso_comp (CoherentNerve.opNerveIso (Prestack k)).symm).of_areNaturallyEquivalent
    (areNaturallyEquivalent_qcohFunctor_underlying h).symm

end DerivedGeometry
