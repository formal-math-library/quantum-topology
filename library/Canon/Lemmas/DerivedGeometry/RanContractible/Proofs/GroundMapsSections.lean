import Canon.Lemmas.DerivedGeometry.RanContractible.MapConstantsEquivalence
import Canon.Lemmas.DerivedGeometry.RanContractible.Proofs.MapComparisonEquivalence

/-!
# Maps over the ground field as maps between sections over the points

For `V` with zero differential the maps over the ground field from `V` to `W` are weakly
equivalent to the sections, over the nerve of the points, of the arrows between the base changes
of `V` and `W` along the resolutions.

## Main results

* `DerivedGeometry.RanContractible.isWeakEquivalence_constants_comparison`
-/

universe u

open CategoryTheory Opposite Simplicial

noncomputable section

namespace DerivedGeometry.RanContractible

variable {k : Type u} [Field k]

attribute [local instance 2000] CommRing.toRing Functor.hasLimits_moduleCat_succ

variable [Algebra ℚ k] {G : Algebras k ⥤ Type u} {V W : SemifreeModule (groundAlgebra k).obj}

/-- The resolutions of the algebras of the points are semifree. -/
theorem isSemifree_pointResolution (G : Algebras k ⥤ Type u) (a : Points G) :
    IsSemifree ((pointResolution G).obj a) :=
  (resolutionObj a.1).2

/-- **The constants, compared with the arrows between the sections, are a weak equivalence.** -/
theorem isWeakEquivalence_constants_comparison
    {m : Export.relativeNerve (mapDiagram V W (pointResolution G)) ⟶
      InfinityCat.sectionArrows (moduleFamilyProj k)
        (familySection V (pointResolution G) (isSemifree_pointResolution G))
        (familySection W (pointResolution G) (isSemifree_pointResolution G))}
    (hm : m ≫ InfinityCat.sectionArrows.proj _ _ _ = Export.relativeNerve.proj _)
    (hm' : InfinityCat.sectionArrows.arrow m =
      (mapArrows V W (pointResolution G) (isSemifree_pointResolution G)).cylinder)
    (hV : ∀ i, V.differential i = 0) (hG : HasConstantFamilies G) (a₀ : Points G)
    [Nontrivial a₀.1.1]
    (hvanish : ∀ (M : ModuleCat.{u + 1} k) (q : ℕ), Subsingleton (Cohomology G M (q + 1))) :
    HigherCat.IsWeakEquivalence
      (InfinityCat.RelativeNerve.constantsOver (mapConstants V W (pointResolution G)) ≫
        InfinityCat.mapOver.postcomp (𝟙 _) m hm) :=
  (isWeakEquivalence_constantsOver_mapConstants W hV hG a₀ hvanish).comp
    (isWeakEquivalence_postcomp_comparison V W (pointResolution G)
      (isSemifree_pointResolution G) hm hm' (𝟙 _) (isCoCartesianFibration_moduleFamilyProj k))

end DerivedGeometry.RanContractible

end
