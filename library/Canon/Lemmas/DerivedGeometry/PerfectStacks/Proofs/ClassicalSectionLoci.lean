import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.ClassicalValues
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.InvertibleSections

/-!
# Where a section of a power of a line bundle on the classical points is invertible

The values at a classical point of sections over the classical points are modules over its
algebra, and along an edge they change by base change.  So near each prime of a classical point
there are functions `c` and `a` such that a section of a power of a line bundle over the classical
points is, where `c` is invertible, invertible exactly where `a` is.

See more: Ben-Zvi–Francis–Nadler, Corollary 3.22.

## Main results

* `DerivedGeometry.PerfectStacks.classicalPointFunctor`: the module at a classical point.
* `DerivedGeometry.PerfectStacks.exists_forall_isIso_classicalEvaluation_iff`: the functions.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory
  CartesianMonoidalCategory InfinityCat InfinityCat.Operators

noncomputable section

namespace DerivedGeometry.PerfectStacks

open Prestack

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Prestack k}
  {y z : (classicalDGPoints X : SSet.{u + 1}) _⦋0⦌}
  {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (hR : (classicalDGPoints.algebra X).app _ y = algebraVertex R)
  (hS : (classicalDGPoints.algebra X).app _ z = algebraVertex S)

/-- The module at a classical point over `R`, out of the monoidal homotopy category of the
sections over the classical points. -/
def classicalPointFunctor : HomotopyClassical X ⥤ hoFunctor.obj (moduleCategory R) :=
  haveI := isEquivalence_underlyingToColours (classicalTensorCategory X)
  (underlyingToColours (classicalTensorCategory X)).inv ⋙
    (hoFunctor.map (sectionPointValue (K := (classicalDGPoints X : SSet.{u + 1}))
      (a := classicalDGPoints.algebra X) (g := classicalBase X) (comp_whiskerRight _ _ _)
      hR)).toFunctor

/-- The values at a classical point, in the modules of all algebras. -/
theorem underlyingMap_classicalEvaluation_incl :
    haveI := quasicategory_dgAlgebra k
    InfinityCat.underlyingMap (classicalEvaluationMap y)
        (isSymmetricMonoidalFunctor_classicalEvaluation y).1 ≫
      (underlying (modProj ((dgPoints.algebra X).app _ y.1))).ι ≫ (Mod _).ι =
        sectionPointValue (K := (classicalDGPoints X : SSet.{u + 1}))
          (a := classicalDGPoints.algebra X) (g := classicalBase X) (comp_whiskerRight _ _ _) hR ≫
          moduleCategoryIncl R := by
  rw [sectionPointValue_incl, ← Category.assoc, InfinityCat.underlyingMap_ι, Category.assoc]
  refine (congrArg ((underlying (classicalTensorCategory X).proj).ι ≫ ·)
    (show classicalEvaluationMap y ≫ (Mod _).ι = coCartesianSectionsEval (moduleFamilyProj k)
      (classicalBase X) y from Subcomplex.lift_ι _ _)).trans ?_
  ext d w
  rfl

/-- A monoidal functor into the modules over `R` with the modules at a classical point as values
gives, followed by the comparison of homotopy categories, the module at the point. -/
theorem nonempty_colourMap_iso_classicalPointFunctor
    (F : (classicalTensorCategory X).total ⟶ Mod (algebraVertex R))
    (hF : IsSymMonFunctor (classicalTensorCategory X).proj (modProj (algebraVertex R)) F)
    (h : InfinityCat.underlyingMap F hF.1 ≫ (underlying (modProj (algebraVertex R))).ι ≫
      (Mod (algebraVertex R)).ι = sectionPointValue (K := (classicalDGPoints X : SSet.{u + 1}))
          (a := classicalDGPoints.algebra X) (g := classicalBase X) (comp_whiskerRight _ _ _) hR ≫
          moduleCategoryIncl R) :
    haveI := isEquivalence_underlyingToColours (modTensorCategory R)
    Nonempty (colourMap (C := classicalTensorCategory X) (D := modTensorCategory R) hF ⋙
      (underlyingToColours (modTensorCategory R)).inv ≅ classicalPointFunctor hR) := by
  let C := classicalTensorCategory X
  let D := modTensorCategory R
  let LC := underlyingToColours C
  let LD := underlyingToColours D
  have : LC.IsEquivalence := isEquivalence_underlyingToColours C
  have : LD.IsEquivalence := isEquivalence_underlyingToColours D
  have hP : InfinityCat.underlyingMap F hF.1 = sectionPointValue
      (K := (classicalDGPoints X : SSet.{u + 1})) (a := classicalDGPoints.algebra X)
      (g := classicalBase X) (comp_whiskerRight _ _ _) hR :=
    (cancel_mono (moduleCategoryIncl R)).1 h
  refine ⟨?_⟩
  refine Functor.isoWhiskerRight ((Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight LC.asEquivalence.counitIso.symm _ ≪≫ Functor.associator _ _ _) _ ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft LC.inv
      (underlyingColoursIso (C := C) (D := D) hF).symm) LD.inv ≪≫ ?_
  exact Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft LC.inv
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ LD.asEquivalence.unitIso.symm ≪≫
      Functor.rightUnitor _ ≪≫ eqToIso (by rw [hP]))

/-- The module at a classical point inverts what evaluation does, and takes the unit to the
algebra. -/
theorem classicalPointFunctor_spec :
    (∀ {P Q : HomotopyClassical X} (f : P ⟶ Q),
      IsIso ((classicalEvaluation y).map f) ↔ IsIso ((classicalPointFunctor hR).map f)) ∧
      Nonempty ((classicalPointFunctor hR).obj (𝟙_ _) ≅ hoObj (unitObject R)) := by
  have := quasicategory_dgAlgebra k
  suffices key : ∀ (v : (DGAlgebra k) _⦋0⦌) (_ : v = algebraVertex R)
      (F : (classicalTensorCategory X).total ⟶ Mod v)
      (hF : IsSymMonFunctor (classicalTensorCategory X).proj (modProj v) F),
      InfinityCat.underlyingMap F hF.1 ≫ (underlying (modProj v)).ι ≫ (Mod v).ι =
          sectionPointValue (K := (classicalDGPoints X : SSet.{u + 1}))
            (a := classicalDGPoints.algebra X) (g := classicalBase X) (comp_whiskerRight _ _ _)
            hR ≫ moduleCategoryIncl R →
        (∀ {P Q : HomotopyClassical X} (f : P ⟶ Q),
          IsIso ((colourMap (C := classicalTensorCategory X) (D := moduleTensorCategoryAt v)
            hF).map f) ↔ IsIso ((classicalPointFunctor hR).map f)) ∧
          Nonempty ((classicalPointFunctor hR).obj (𝟙_ _) ≅ hoObj (unitObject R)) from
    key _ hR (classicalEvaluationMap y) (isSymmetricMonoidalFunctor_classicalEvaluation y)
      (underlyingMap_classicalEvaluation_incl hR)
  rintro v rfl F hF h
  let D := modTensorCategory R
  let LD := underlyingToColours D
  have : LD.IsEquivalence := isEquivalence_underlyingToColours D
  let E := colourMap (C := classicalTensorCategory X) (D := D) hF
  obtain ⟨i⟩ := nonempty_colourMap_iso_classicalPointFunctor hR F hF h
  obtain ⟨j⟩ := nonempty_objColour_iso_unit (C := D) (x := unitObject R)
    (isUnitObject_unitObject R D.isSymmetricMonoidal)
  refine ⟨fun f => ((isIso_iff_of_reflects_iso (E.map f) LD.inv).symm.trans
    (NatIso.isIso_map_iff i f)), ⟨(i.app _).symm ≪≫
      LD.inv.mapIso ((Functor.Monoidal.εIso E).symm ≪≫ j.symm) ≪≫
        (LD.asEquivalence.unitIso.app _).symm⟩⟩

/-- **Along an edge over `φ` the module at the end is the base change of that at the start.** -/
theorem nonempty_classicalPointFunctor_edgeIso (φ : R.1 ⟶ S.1) (e : SSet.Edge y z)
    (he : (classicalDGPoints.algebra X).app _ e.edge = (algebraEdge φ).edge) :
    Nonempty (classicalPointFunctor hS ≅
      classicalPointFunctor hR ⋙ (hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor) := by
  have := quasicategory_moduleCategory S
  have := quasicategory_dgAlgebra k
  have := isEquivalence_underlyingToColours (classicalTensorCategory X)
  have := (classicalTensorCategory X).isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory (MarkedPair.sectionsAt (moduleFamilyProj k) (classicalBase X)
      (NFin.pt.{u + 1} 1) : SSet.{u + 1}) :=
    quasicategory_fibre (classicalTensorCategory X).proj (NFin.pt.{u + 1} 1)
  obtain ⟨i⟩ := (areNaturallyEquivalent_sectionPointValue
    (K := (classicalDGPoints X : SSet.{u + 1})) (a := classicalDGPoints.algebra X)
    (g := classicalBase X) (comp_whiskerRight _ _ _) φ hR hS e he).nonempty_iso_hoFunctor
  let sv := sectionPointValue (K := (classicalDGPoints X : SSet.{u + 1}))
    (a := classicalDGPoints.algebra X) (g := classicalBase X) (comp_whiskerRight _ _ _) hR
  let i' := i ≪≫ eqToIso (congrArg Cat.Hom.toFunctor
    (hoFunctor.map_comp sv (moduleCategoryBaseChange φ)))
  unfold classicalPointFunctor
  exact ⟨Functor.isoWhiskerLeft (underlyingToColours (classicalTensorCategory X)).inv i' ≪≫
    (Functor.associator _ _ _).symm⟩

variable (hY : IsSymmetricMonoidal (qcohProj X))

include hR in
/-- **The locus of a section near a prime**: a function `c` outside the prime and a function `a`
such that at the classical points under `y` where `c` is invertible the section is invertible
exactly where `a` is. -/
theorem exists_forall_isIso_classicalEvaluation_iff {L : (QCoh X : SSet.{u + 1}) _⦋0⦌}
    (hL : IsLineBundle X L) {n : ℕ}
    (σ : 𝟙_ (HomotopyClassical X) ⟶ linePower ((classicalColours hY).obj (homotopyClass hY L)) n)
    (p : Ideal R.1.zeroHomology) [p.IsPrime] :
    ∃ c a : R.1.zeroHomology, c ∉ p ∧
      ∀ {z : (classicalDGPoints X : SSet.{u + 1}) _⦋0⦌}
        {S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
        (_ : (classicalDGPoints.algebra X).app _ z = algebraVertex S) (φ : R.1 ⟶ S.1)
        (e : SSet.Edge y z),
        (classicalDGPoints.algebra X).app _ e.edge = (algebraEdge φ).edge →
        IsUnit (CommDGAlgCat.zeroHomologyMap φ c) →
          (IsIso ((classicalEvaluation z).map σ) ↔ IsUnit (CommDGAlgCat.zeroHomologyMap φ a)) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨hconn, L', hconn', t, h, h₁⟩ := hL
  let C := qcohTensorCategory X hY
  have ht : (homotopyIndex C.proj).obj (Truncated.HomotopyCategory.mk t) = FinPtd.of 1 := by
    obtain ⟨w, -, e, he, hpe⟩ := id h₁
    have := (isStronglyCocartesian_edgeClass (C := C) (FinPtd.fold.{u + 1} 0) e he hpe).toIsHomLift
    exact IsHomLift.codomain_eq (homotopyIndex C.proj) (FinPtd.fold.{u + 1} 0) (edgeClass C e)
  obtain ⟨a₂⟩ := nonempty_iso_tensor_of_isTensorOf (C := C) (x := L) (y := L') h ht
  obtain ⟨a₀⟩ := nonempty_iso_unit_of_isTensorOf (C := C) h₁ ht
  -- the values as connective invertible modules over `R`
  obtain ⟨c, a, hc, hca⟩ :=
    have key : ∀ (v : (DGAlgebra k) _⦋0⦌) (_ : v = algebraVertex R)
        (F : (classicalTensorCategory X).total ⟶ Mod v)
        (hF : IsSymMonFunctor (classicalTensorCategory X).proj (modProj v) F)
        (G : (QCohTensor X : SSet.{u + 1}) ⟶ Mod v)
        (hG : IsSymMonFunctor (qcohProj X) (modProj v) G),
        classicalRestriction X ≫ F = G →
        InfinityCat.underlyingMap F hF.1 ≫ (underlying (modProj v)).ι ≫ (Mod v).ι =
          sectionPointValue (K := (classicalDGPoints X : SSet.{u + 1}))
            (a := classicalDGPoints.algebra X) (g := classicalBase X) (comp_whiskerRight _ _ _)
            hR ≫ moduleCategoryIncl R →
        InfinityCat.underlyingMap G hG.1 ≫ (underlying (modProj v)).ι ≫ (Mod v).ι =
          Prestack.pointValue (y := y.1) hR ≫ moduleCategoryIncl R →
        (∀ x ∈ ({L, L'} : Set ((QCoh X : SSet.{u + 1}) _⦋0⦌)), ∀ a, ∀ i : ℤ, i < 0 →
          ((tupleOf ((G ≫ (Mod v).ι).app _ x.1)).obj a).toDGModule.HomologyVanishes i) →
        ∃ c a : R.1.zeroHomology, c ∉ p ∧
          ∀ {S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1),
            Nonempty ((hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.obj
              ((classicalPointFunctor hR).obj (𝟙_ _)) ≅ hoObj (unitObject S)) →
            IsUnit (CommDGAlgCat.zeroHomologyMap φ c) →
              (IsIso ((hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.map
                  ((classicalPointFunctor hR).map σ)) ↔
                IsUnit (CommDGAlgCat.zeroHomologyMap φ a)) := by
      rintro v rfl F hF G hG hFG hFv hGv hconnG
      let D := modTensorCategory R
      let LD := underlyingToColours D
      have : LD.IsEquivalence := isEquivalence_underlyingToColours D
      let E := colourMap (C := classicalTensorCategory X) (D := D) hF
      let A := fun x => E.obj ((classicalColours hY).obj (homotopyClass hY x))
      obtain ⟨i⟩ := nonempty_colourMap_iso_classicalPointFunctor hR F hF hFv
      have hval : ∀ x ∈ ({L, L'} : Set ((QCoh X : SSet.{u + 1}) _⦋0⦌)),
          ∃ M : SemifreeModule R.1.obj, (∀ m < 0, M.toDGModule.HomologyVanishes m) ∧
            Nonempty (A x ≅ moduleColour R M) := by
        intro x hx
        obtain ⟨M, hM⟩ := exists_eq_moduleObject ((InfinityCat.underlyingMap G hG.1).app _ x)
        refine ⟨M, fun m hm => ?_, ⟨(colourMapComp (C := qcohTensorCategory X hY)
          (D := classicalTensorCategory X) (E := D)
          (isSymmetricMonoidalFunctor_classicalRestriction hY) hF hG hFG).app _ ≪≫
          ((underlyingColoursIso (C := qcohTensorCategory X hY) (D := D)
            hG).app (Truncated.HomotopyCategory.mk x)).symm ≪≫
            eqToIso ((congrArg (fun z => LD.obj (Truncated.HomotopyCategory.mk z)) hM).trans
              (colour_moduleObject M))⟩⟩
        have hx' : tupleOf ((G ≫ (Mod (algebraVertex R)).ι).app _ x.1) = oneTuple R M := by
          refine Eq.trans ?_ ((congrArg (fun z => tupleOf ((moduleCategoryIncl R).app _ z))
            hM).trans ((tupleOf_moduleCategoryIncl R _).trans
              (congrArg (oneTuple R) (moduleOf_moduleObject M))))
          rfl
        have h' := hconnG x hx
        rw [hx'] at h'
        exact h' (⟨0, Nat.one_pos⟩ : Fin 1) m hm
      obtain ⟨M, hM, ⟨e⟩⟩ := hval L (Set.mem_insert _ _)
      obtain ⟨M', hM', ⟨e'⟩⟩ := hval L' (Set.mem_insert_of_mem _ rfl)
      let Ψ := classicalColours hY ⋙ E
      obtain ⟨c, a, hc, hca⟩ := exists_forall_isIso_baseChange_iff hM hM' e e'
        (Functor.Monoidal.μIso Ψ _ _ ≪≫ Ψ.mapIso (a₂.symm ≪≫ a₀) ≪≫
          (Functor.Monoidal.εIso Ψ).symm) n
        (linePowerIso E _ n) (valueAt E σ) p
      refine ⟨c, a, hc, fun {S} φ ⟨iS⟩ hu => ?_⟩
      let B := (hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor
      refine Iff.trans ?_ (hca φ ⟨B.mapIso (LD.inv.mapIso (Functor.Monoidal.εIso E) ≪≫
        i.app _) ≪≫ iS⟩ hu)
      refine (NatIso.isIso_map_iff (Functor.isoWhiskerRight i B) σ).symm.trans ?_
      change IsIso (B.map (LD.inv.map (E.map σ))) ↔ IsIso (B.map (LD.inv.map (valueAt E σ)))
      have hε : IsIso (B.map (LD.inv.map (Functor.LaxMonoidal.ε E))) :=
        inferInstanceAs (IsIso ((LD.inv ⋙ B).map (Functor.LaxMonoidal.ε E)))
      refine (isIso_comp_left_iff (B.map (LD.inv.map (Functor.LaxMonoidal.ε E))) _).symm.trans
        (Iff.of_eq (congrArg (fun f => IsIso f) ?_))
      exact (B.map_comp _ _).symm.trans (congrArg B.map (LD.inv.map_comp _ _).symm)
    key _ hR (classicalEvaluationMap y) (isSymmetricMonoidalFunctor_classicalEvaluation y)
      (evaluation X y.1) (isSymMonFunctor_evaluation (isCoCartesianFamily_moduleFamilyProj k) X y.1)
      (classicalRestriction_comp_classicalEvaluationMap y)
      (underlyingMap_classicalEvaluation_incl hR) (underlyingMap_evaluation_incl hR)
      fun x hx => by
        rcases hx with rfl | rfl
        exacts [hconn y.1, hconn' y.1]
  refine ⟨c, a, hc, fun {z S} hS φ e he hu => ?_⟩
  obtain ⟨j⟩ := nonempty_classicalPointFunctor_edgeIso hR hS φ e he
  obtain ⟨hz, ⟨iz⟩⟩ := classicalPointFunctor_spec hS
  exact (hz σ).trans ((NatIso.isIso_map_iff j σ).trans
    (hca φ ⟨(j.app _).symm ≪≫ iz⟩ hu))

end DerivedGeometry.PerfectStacks

end
