import Canon.Lemmas.DerivedGeometry.EmptySchemeFibre
import Canon.Lemmas.DerivedGeometry.EmptySchemeTuples
import Canon.Lemmas.DerivedGeometry.EmptyStackTuples
import Canon.Lemmas.DerivedGeometry.QCohFibration.Fibres
import Canon.Lemmas.InfinityCat.NerveTrivialFibration

/-!
# Families of trivial categories of sheaves

If the categories `QCoh (G c)` are pointed finite sets up to equivalence, the family of them is its
base up to equivalence.  This holds for the de Rham prestacks of the derived stacks of schemes
without points, so every functor over the base exhibits it as the family of the derived
infinity-categories of D-modules on these schemes.

## Main results

* `DerivedGeometry.QCohFibration.trivialFibrations_proj`: the criterion.
* `DerivedGeometry.EmptySchemeTuples.isLocalization_crystals`: schemes without points.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

/-- If the categories `QCoh (G c)` are pointed finite sets up to equivalence, the family of them is
its base up to equivalence. -/
theorem QCohFibration.trivialFibrations_proj {k : Type u} [CommRing k] [Algebra ℚ k]
    {C : Type (u + 1)} [Category.{u} C] {G : C ⥤ Prestack k}
    (h : ∀ c, trivialFibrations (Prestack.qcohProj (G.obj c))) :
    trivialFibrations (proj G ≫ toPairs C) := by
  have sq : IsPullback (𝟙 _) (proj G ≫ toPairs C) (proj G) (inv (toPairs C)) :=
    .of_horiz_isIso ⟨by simp⟩
  refine (IsCoCartesianFibration.of_isPullback sq
    (isCoCartesianFibration_proj G)).trivialFibrations_of_contractible fun y => ?_
  have key (c : C) (s : NFin.{u + 1} _⦋0⦌) : trivialFibrations
      (toUnit (fibre (proj G ≫ toPairs C) ((atObject c).app _ s) : SSet.{u + 1})) := by
    have e := MorphismProperty.comp_mem (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (fibreIsoOfIsPullback (isPullback_inclusion G c) s).inv _
      (MorphismProperty.rlp_of_isIso _ _) (trivialFibrations_toUnit_fibre (h c) s)
    rwa [comp_toUnit] at e
  have hy : (atObject (nerveEquiv y).1.unop).app (op ⦋0⦌) (nerveEquiv.symm (nerveEquiv y).2) = y :=
    ComposableArrows.ext₀ rfl
  exact hy ▸ key _ _

namespace EmptySchemeTuples

variable {k : Type u} [Field k] [CharZero k] {F : (emptySchemes k).FullSubcategory ⥤ Prestack k}
  {η : (emptySchemes k).ι ⋙ schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _}

/-- The family of the categories of D-modules on the derived stacks of schemes without points is
its base up to equivalence. -/
theorem trivialFibrations_crystals (hη : ∀ X, IsUniversalMapTo IsDerivedStack (η.app X)) :
    trivialFibrations (QCohFibration.proj (F ⋙ Prestack.deRhamFunctor k) ≫
      QCohFibration.toPairs _) :=
  QCohFibration.trivialFibrations_proj fun X =>
    have : IsEmpty X.obj.left := X.property
    Prestack.trivialFibrations_qcohProj_of_zero (Prestack.subsingleton_piZero_deRham
      (subsingleton_piZero_of_isUniversalMapTo (X := X.obj) (hη X)))

/-- Every functor over the base from the tuples of complexes of D-modules to this family is a
localisation at the quasi-isomorphisms. -/
theorem isLocalization_crystals (hη : ∀ X, IsUniversalMapTo IsDerivedStack (η.app X))
    {Φ : nerve (DModuleTuple (emptySchemes k)) ⟶
      QCohFibration.total (F ⋙ Prestack.deRhamFunctor k)}
    (hΦ : Φ ≫ QCohFibration.proj _ ≫ QCohFibration.toPairs _ =
      nerveMap (DModuleTuple.proj.{u} (P := emptySchemes k))) :
    IsLocalization Φ {f | DModuleTuple.quasiIso (emptySchemes k)
      (show ComposableArrows (DModuleTuple (emptySchemes k)) 1 from f).hom} := by
  have := (proj_full_faithful (k := k)).1
  have := (proj_full_faithful (k := k)).2
  refine isLocalization_of_trivialFibrations (trivialFibrations_nerveMap
    (DModuleTuple.proj (P := emptySchemes k)) fun b => ⟨_, Functor.congr_obj dModuleSection_proj b⟩)
    (trivialFibrations_crystals hη) hΦ fun e he => ?_
  let x : ComposableArrows ((emptySchemes k).FullSubcategoryᵒᵖ × FinPtd.{u + 1}) 1 :=
    (e : ComposableArrows (DModuleTuple (emptySchemes k)) 1) ⋙ DModuleTuple.proj
  have : IsIso x.hom := isIso_kFlatProj_map he
  have h' := isInvertibleEdge_nerve_mk₁ x.hom
  rw [ComposableArrows.mk₁_hom] at h'
  exact h'

end EmptySchemeTuples

end DerivedGeometry

end
