import Canon.Lemmas.DerivedGeometry.FormsComplexes.GroundRing
import Canon.Lemmas.DerivedGeometry.FormsComplexes.Proofs.Comparison
import Canon.Lemmas.InfinityCat.LocalizedFibreMap

/-!
# Modules over dg algebras and over simplicial algebras: the ground ring

Over the ground ring both the modules over dg algebras and the modules over simplicial algebras are
the localisation of the semifree modules at the quasi-isomorphisms.  So the map between them is an
equivalence there.

## Main results

* `DerivedGeometry.SemifreePair.isLocalizationAt_toFiber_fibreLift_ground`: the simplicial modules.
* `DerivedGeometry.SemifreePair.isEquivalence_fibreMap_ground`: the equivalence.
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  InfinityCat.RelativeLocalization DerivedGeometry.SimplicialModuleTuple
open InfinityCat.FamilySheaves (isPullback_oneProj isCoCartesianFibration_oneProj)

namespace DerivedGeometry.SemifreePair

variable {k : Type u} [CommRing k]

/-- The simplicial modules of the modules over one algebra, in the family of modules. -/
theorem toFiber_toSimplicialFamily (R : SemifreeAlgebraMaps k) :
    nerveMap (toFiber R) ≫ nerveMap Functor.Fiber.fiberInclusion ≫ toSimplicialFamily k =
      nerveMap (simplicialModule R) ≫ fibreUnit (cycleAlgebra R.1) ≫
        (fibre (simplicialModuleFamilyProj k) (fibreVertex (cycleAlgebra R.1))).ι := by
  have h₁ : nerveMap (toFiber R) ≫ nerveMap Functor.Fiber.fiberInclusion ≫
      nerveMap (toSimplicial k) =
        nerveMap (simplicialModule R) ≫ nerveMap Functor.Fiber.fiberInclusion :=
    (congrArg nerveMap (simplicialModule_comp R)).symm
  have h₂ : nerveMap Functor.Fiber.fiberInclusion ≫
      relativeLocalization.unit (proj k) (quasiIsoEdges k) = fibreUnit (cycleAlgebra R.1) ≫
        (fibre (simplicialModuleFamilyProj k) (fibreVertex (cycleAlgebra R.1))).ι :=
    (Subcomplex.lift_ι _ _).symm
  have h₃ : nerveMap (toFiber R) ≫ nerveMap Functor.Fiber.fiberInclusion ≫ toSimplicialFamily k =
      (nerveMap (toFiber R) ≫ nerveMap Functor.Fiber.fiberInclusion ≫ nerveMap (toSimplicial k)) ≫
        relativeLocalization.unit (proj k) (quasiIsoEdges k) := rfl
  rw [h₃, h₁, Category.assoc, h₂]
  rfl

variable [Algebra ℚ k] {F : SSet.{u + 1}}
  {ρ : F ⟶ (InfinityCat.fibre (simplicialModuleFamilyProj k ≫ snd _ _)
    (NFin.pt.{u + 1} 1) : SSet.{u + 1})} {r : F ⟶ nerve (SemifreeAlgebraMaps k)}
  {T : nerve (SemifreePair k) ⟶ F}

/-- Over the ground ring the simplicial modules are a localisation of the semifree modules. -/
theorem isLocalizationAt_toFiber_fibreLift_ground
    (sq' : IsPullback ρ r (modulesProj k) (nerveMap (cyclesFunctor k)))
    (hρ : T ≫ ρ = toSimplicialModules k) (hr : T ≫ r = nerveMap (toAlgebra k)) :
    IsLocalizationAt (nerveEdges (SemifreeModuleCat.quasiIsomorphisms (groundAlgebra k).obj))
      (nerveMap (toFiber (groundSemifree k)) ≫ fibreLift hr (groundSemifree k)) := by
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback (sq'.paste_horiz isPullback_oneProj)
    (s := nerveEquiv.symm (groundSemifree k)) (v := fibreVertex (cycleAlgebra (groundAlgebra k)))
    (Prod.ext (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl))
  have := (isCoCartesianFamily_simplicialModuleFamilyProj k).1.1
  have := quasicategory_fibre (simplicialModuleFamilyProj k)
    (fibreVertex (cycleAlgebra (groundAlgebra k)))
  have h := isLocalizationAt_comp_of_isEquivalence (isLocalizationAt_simplicialModule_ground k)
    (isEquivalence_of_isIso e.inv)
  refine cast (congrArg (IsLocalizationAt _) ?_) h
  rw [Iso.comp_inv_eq, ← cancel_mono (fibre (simplicialModuleFamilyProj k)
    (fibreVertex (cycleAlgebra (groundAlgebra k)))).ι, Category.assoc, Category.assoc,
    Category.assoc, he, fibreLift_ι_assoc, reassoc_of% hρ]
  exact (toFiber_toSimplicialFamily (groundSemifree k)).symm.trans
    (congrArg (nerveMap (toFiber (groundSemifree k)) ≫ nerveMap Functor.Fiber.fiberInclusion ≫ ·)
      (Subcomplex.lift_ι _ _).symm)

variable {E : SSet.{u + 1}} {π : E ⟶ (singleModules k : SSet.{u + 1})}
  {q : E ⟶ nerve (SemifreeAlgebraMaps k)} {L : nerve (SemifreePair k) ⟶ E}

/-- **Modules over dg algebras and over simplicial algebras agree over the ground ring.** -/
theorem isEquivalence_fibreMap_ground
    (sq : IsPullback π q (moduleOneProj k)
      (nerveMap (algebraConstantForms k) ≫ CoherentNerve.ofNerve (semifreeAlgebras k).Obj))
    (sq' : IsPullback ρ r (modulesProj k) (nerveMap (cyclesFunctor k)))
    (hπ : L ≫ π = toSingle k) (hq : L ≫ q = nerveMap (toAlgebra k))
    (hρ : T ≫ ρ = toSimplicialModules k) (hr : T ≫ r = nerveMap (toAlgebra k))
    {J : E ⟶ F} (hJ : J ≫ r = q) (h : AreNaturallyEquivalentOver r (L ≫ J) T) :
    IsEquivalence (fibreMap J hJ (nerveEquiv.symm (groundSemifree k))) := by
  have := ((isCoCartesianFibration_oneProj
    (isCoCartesianFibration_moduleFamilyProj k)).of_isPullback sq).1
  have := ((isCoCartesianFibration_oneProj
    (isCoCartesianFamily_simplicialModuleFamilyProj k).1).of_isPullback sq').1
  exact isEquivalence_fibreMap_of_isLocalizationAt hq hr hJ h _
    (j := nerveMap (toFiber (groundSemifree k)) ≫ nerveFiberLift (toAlgebra k) (groundSemifree k))
    (isLocalizationAt_toFiber_fibreLift sq hπ hq (groundSemifree k))
    (isLocalizationAt_toFiber_fibreLift_ground sq' hρ hr)

end DerivedGeometry.SemifreePair
