import Canon.Lemmas.ClassicalLanglands.Mukai.MonoidalTensor
import Canon.Lemmas.FurtherTheory.ModuleAlong.ActionFormula
import Canon.Lemmas.InfinityCat.LinearTransform.ModuleMap

/-!
# Derived pullback is linear over a base

In a coCartesian family of derived categories of quasi-coherent sheaves, monoidal pullback along a
morphism `f : Y ⟶ X` of schemes over `B` is a functor of infinity-categories tensored over `D(B)`,
and the functor that underlies it is derived pullback along `f`.

## Main results

* `AlgebraicGeometry.Scheme.IsFamilyPullback.isBaseLinear`: derived pullback along a morphism of
  schemes over `B` is linear over `B`.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat InfinityCat.leftModuleOfFunctor
open FurtherTheory.ModuleAlong (fibreSource fibreSource_ι)

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {E : SSet.{u + 1}}
  {q : E ⟶ operatorBase P} {B X Y : P.FullSubcategory}

/-- The marked objects of `D(X)`, as tensored over `D(B)`, are the objects of `D(X)`. -/
theorem fibreSource_comp_ι {F : monoidalQCoh q B ⟶ monoidalQCoh q X}
    (hF : F ≫ monoidalQCoh.proj q X = monoidalQCoh.proj q B)
    {j : (deltaUnderlying 1 (monoidalQCoh.proj q X) : SSet.{u + 1}) ⟶ familyValue q X}
    (hj : j ≫ (familyValue q X).ι =
      (deltaUnderlying 1 (monoidalQCoh.proj q X)).ι ≫ monoidalQCoh.incl q X) :
    (fibreSource hF 0 ≫ j) ≫ (familyValue q X).ι =
      (tensoredUnderlying (monoidalQCoh.proj q B) (toAlgebra (monoidalQCoh.proj q X) F)).ι ≫
        source (monoidalQCoh.proj q X) F ≫ monoidalQCoh.incl q X :=
  ((Category.assoc _ _ _).trans (congrArg (fibreSource hF 0 ≫ ·) hj)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ monoidalQCoh.incl q X)
      (fibreSource_ι hF 0)).trans (Category.assoc _ _ _)))

/-- Derived pullback along a morphism of schemes over `B` is linear over `B`. -/
theorem IsFamilyPullback.isBaseLinear (hq : IsCoCartesianFibration q) (a : X ⟶ B) {f : Y ⟶ X}
    {F : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q Y} (hF : IsFamilyPullback q f F) :
    IsFamilyLinear q a (f ≫ a) F := by
  obtain ⟨A, hA⟩ := exists_isMonoidalPullback hq a
  obtain ⟨G, hG⟩ := exists_isMonoidalPullback hq f
  obtain ⟨jX, hX⟩ := exists_deltaUnderlyingIso q X
  obtain ⟨jY, hY⟩ := exists_deltaUnderlyingIso q Y
  have hAG := hA.comp hq (g := f) rfl hG
  have mG := hG.isMonoidalFunctor hq
  have hc := isCoCartesianFibration_monoidalQCoh hq
  obtain ⟨φ, hφ, hφa⟩ := IsMonoidalFunctor.exists_moduleMap (f := A) mG
  have hL : IsLinearFunctor (monoidalQCoh.proj q B) (toAlgebra (monoidalQCoh.proj q X) A)
      (toAlgebra (monoidalQCoh.proj q Y) (A ≫ G)) φ :=
    ⟨hφ, fun _ he => IsMonoidalFunctor.isCoCartesianEdge_moduleMap hφ hφa mG
      (hA.isMonoidalFunctor hq) (hc B) (hc X) (hc Y) he⟩
  refine ⟨A, A ≫ G, hA, hAG, φ, hL, fibreSource hA.1 0 ≫ jX.hom, fibreSource hAG.1 0 ≫ jY.hom,
    fibreSource_comp_ι hA.1 hX, fibreSource_comp_ι hAG.1 hY, ?_⟩
  have h := ((hG.isDerivedPullback hX hY).areNaturallyEquivalent hq rfl hF).comp_left
    (fibreSource hA.1 0 ≫ jX.hom)
  refine Eq.subst (motive := fun K => InfinityCat.AreNaturallyEquivalent K _) ?_ h
  have hW : fibreSource hA.1 0 ≫ (deltaUnderlying 1 (monoidalQCoh.proj q X)).ι =
      (tensoredUnderlying _ (toAlgebra _ A)).ι ≫ source _ A := fibreSource_ι hA.1 0
  have h₁ : hL.underlying ≫ (tensoredUnderlying _ (toAlgebra _ (A ≫ G))).ι =
      (tensoredUnderlying _ (toAlgebra _ A)).ι ≫ φ := by
    rw [IsLinearFunctor.underlying, fibreMap, Subcomplex.lift_ι]
  have h₂ : fibreMap G hG.1 (NDelta.corolla 1) ≫ (deltaUnderlying 1 (monoidalQCoh.proj q Y)).ι =
      (deltaUnderlying 1 (monoidalQCoh.proj q X)).ι ≫ G := by
    rw [fibreMap, Subcomplex.lift_ι]
  rw [← cancel_mono (familyValue q Y).ι, Category.assoc hL.underlying, fibreSource_comp_ι hAG.1 hY,
    reassoc_of% h₁, reassoc_of% IsMonoidalFunctor.moduleMap_source hφa, ← reassoc_of% hW]
  simp only [Category.assoc, hY, reassoc_of% h₂]
  exact (Category.assoc _ _ _).trans ((congrArg (fibreSource hA.1 0 ≫ ·)
    (Iso.hom_inv_id_assoc jX _)).trans (Category.assoc _ _ _).symm)

end AlgebraicGeometry.Scheme
