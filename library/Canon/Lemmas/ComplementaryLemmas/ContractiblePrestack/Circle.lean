import Canon.Lemmas.ComplementaryLemmas.ContractiblePrestack.Monodromy
import Canon.Lemmas.ComplementaryLemmas.ContractiblePrestack.Shear
import Canon.Lemmas.FurtherTheory.IntegralKernel.ClassifyingPrestack
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting
import Canon.Lemmas.InfinityCat.SectionsRestrictionMaps

/-!
# The pullback of D-modules from the point to a circle is not fully faithful

The D-modules on the classifying prestack of a discrete group are the families of D-modules on the
point over the nerve of the group.  A character of the group with values in the integers gives an
extension of the unit by itself, on which the group acts by shears.  If the constant families were
fully faithful, this extension would be constant; but the shears are not homotopic to the identity.
The circle is the case of the group of integers.

## Main results

* `ComplementaryLemmas.ContractiblePrestack.not_isFullyFaithful_classifyingPrestack`: groups with a
  nontrivial character.
* `ComplementaryLemmas.ContractiblePrestack.not_isFullyFaithful_circle`
-/

universe u

open CategoryTheory SSet MonoidalCategory Opposite InfinityCat
open DerivedGeometry DerivedGeometry.SemifreeModule DerivedGeometry.Prestack
open FurtherNotions.PerfectModules FurtherTheory.IntegralKernel

attribute [local instance 2000] Preorder.smallCategory

noncomputable section

namespace ComplementaryLemmas.ContractiblePrestack

/-- Whether constant maps are fully faithful depends on the target only up to equivalence. -/
theorem isFullyFaithful_constFunctor_of_isEquivalence {K D D' : SSet.{u}} {e : D' ⟶ D}
    (he : InfinityCat.IsEquivalence e) (h : InfinityCat.IsFullyFaithful (constFunctor K D)) :
    InfinityCat.IsFullyFaithful (constFunctor K D') := by
  have := he.1
  have := he.2.1
  have := (he.ihom_map K).1
  have := (he.ihom_map K).2.1
  have hc : constFunctor K D' ≫ (ihom K).map e = e ≫ constFunctor K D := by
    simp [constFunctor, ← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_right]
  exact isFullyFaithful_of_comp_right (he.ihom_map K).isFullyFaithful_mapSpace
    (hc ▸ isFullyFaithful_comp_of_quasicategory he.isFullyFaithful_mapSpace h)

variable {k : Type u} [CommRing k] [Algebra ℚ k] {G : Type (u + 1)} [Group G]

section Modules

variable (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- The coherent nerve of the modules over a semifree algebra is stable. -/
theorem isStableCategory_simplicialNerve :
    IsStableCategory (SimplicialNerve (semifreeModules R).Obj) :=
  isStableCategory_of_iso (moduleNerveIso R).symm (isStableCategory_moduleCategory R)

/-- If constant families of modules over the nerve of a group are fully faithful, the values of its
characters act as zero on homology. -/
theorem homologyMap_eq_of_isFullyFaithful (h : InfinityCat.IsFullyFaithful
      (constFunctor (nerve (SingleObj G)) (SimplicialNerve (semifreeModules R).Obj)))
    (χ : G →* Multiplicative ℤ) (g : G) (L : (semifreeModules R).Obj) :
    DGModule.homologyMap ((χ g).toAdd • 𝟙 (toDGModule (L : SemifreeModule R.1.obj))) =
      DGModule.homologyMap (0 : toDGModule (L : SemifreeModule R.1.obj) ⟶ _) := by
  obtain ⟨Z, _⟩ := exists_isEmpty_basis R
  exact homologyMap_eq_of_homMk_shear (homMk_nerveEdge_eq_id (shearFunctor L Z χ)
    (isStableCategory_simplicialNerve R) h (isZeroVertex_of_isEmpty Z _ rfl)
    (isPullbackSquare_nullSquare Z (isCellQuotient_sumBicone _ _)) (fun _ => rfl) (fun _ => rfl) g)

end Modules

variable (k)

/-- The D-modules on the point are the modules over the ground ring. -/
theorem exists_isEquivalence_simplicialNerve_dmod_point :
    ∃ e : SimplicialNerve (semifreeModules (groundSemifree k)).Obj ⟶
      (DMod (point k) : SSet.{u + 1}), InfinityCat.IsEquivalence e := by
  obtain ⟨-, -, e, ⟨hA, hB, F, h₁, h₂⟩, -⟩ :=
    exists_isEquivalence_dmod_point (isCoCartesianFibration_moduleFamilyProj k)
  have hF : InfinityCat.IsEquivalence F := ⟨hB, hA, _, h₂.symm, h₁.symm⟩
  have := quasicategory_moduleCategory (groundSemifree k)
  have := (isStableCategory_simplicialNerve (groundSemifree k)).quasicategory
  exact ⟨_, (isEquivalence_of_isIso (moduleNerveIso (groundSemifree k)).hom).comp hF⟩

variable [Nontrivial k]

/-- **The pullback from the point to the classifying prestack of a discrete group is not fully
faithful** if the group has a nontrivial character with values in the integers. -/
theorem not_isFullyFaithful_classifyingPrestack (χ : G →* Multiplicative ℤ) {g : G}
    (hg : χ g ≠ 1) : ¬ InfinityCat.IsFullyFaithful
      (underlyingPullback (deRhamMap (toPoint (classifyingPrestack k G)))) := fun h => by
  have := HigherCat.kanComplex_nerve_of_groupoid (SingleObj G)
  obtain ⟨e, he⟩ := exists_isEquivalence_simplicialNerve_dmod_point k
  exact hg (eq_zero_of_homologyMap_unit (homologyMap_eq_of_isFullyFaithful (groundSemifree k)
    (isFullyFaithful_constFunctor_of_isEquivalence he
      (isFullyFaithful_constFunctor_dmod k (nerve (SingleObj G)) h)) χ g
        (SemifreeModule.unit (groundAlgebra k).obj)))

/-- **The pullback from the point to the circle is not fully faithful.**  The circle is the constant
prestack with the nerve of the group of integers as value. -/
theorem not_isFullyFaithful_circle : ¬ InfinityCat.IsFullyFaithful (underlyingPullback
    (deRhamMap (toPoint (classifyingPrestack k (ULift.{u + 1} (Multiplicative ℤ)))))) :=
  not_isFullyFaithful_classifyingPrestack k MulEquiv.ulift.toMonoidHom
    (g := ⟨Multiplicative.ofAdd 1⟩) (by decide)

end ComplementaryLemmas.ContractiblePrestack

end
