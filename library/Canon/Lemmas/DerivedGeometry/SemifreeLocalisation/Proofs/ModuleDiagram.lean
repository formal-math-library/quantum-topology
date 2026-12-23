import Canon.Lemmas.DerivedGeometry.Proofs.DGQCohLimit
import Canon.Lemmas.DerivedGeometry.Proofs.QCohLimit
import Canon.Lemmas.DerivedGeometry.SemifreeLocalisation.CycleAlgebras
import Canon.Lemmas.DerivedGeometry.SemifreeLocalisation.Proofs.Localisation
import Canon.Lemmas.InfinityCat.CatElements.ClassifiedDescent

/-!
# One diagram of modules over animated algebras

A semifree dg algebra `R` over a `ℚ`-algebra has its modules and those over the simplicial algebra
of cycles of `R ⊗ Ω(Δ^•)`.  If these two families are equivalent over semifree algebras, then one
functor from animated algebras to infinity-categories gives both the modules over simplicial and
those over dg algebras.

## Main results

* `DerivedGeometry.exists_commonModuleDiagram`: the functor.
-/

universe u

open CategoryTheory Simplicial InfinityCat
open InfinityCat.FamilySheaves (isCoCartesianFibration_oneProj)

namespace DerivedGeometry

variable (k : Type u) [CommRing k] [Algebra ℚ k]

/-- **One diagram of modules.**  An equivalence, over semifree algebras, from the modules over them
to the modules over their simplicial algebras of cycles gives a functor `D` from animated algebras to
infinity-categories that is `A ↦ Mod_A` on simplicial algebras and `R ↦ Mod_R` on dg algebras. -/
theorem exists_commonModuleDiagram {X Z : SSet.{u + 1}} {t : X ⟶ _}
    {r : X ⟶ nerve (SemifreeAlgebraMaps k)}
    (sq : IsPullback t r (dgModulesProj k)
      (nerveMap (algebraConstantForms k) ≫ CoherentNerve.ofNerve (semifreeAlgebras k).Obj))
    {t' : Z ⟶ _} {r' : Z ⟶ nerve (SemifreeAlgebraMaps k)}
    (sq' : IsPullback t' r' (modulesProj k) (nerveMap (inducedFunctor _ ⋙ cycleAlgebras k)))
    {J : X ⟶ Z} (hJ : IsEquivalenceOver r r' J) :
    ∃ (D : SSet.uliftFunctor.{u + 2, u + 1}.obj (animatedAlgebras k) ⟶ CatInfty.{u + 1})
      (e : catElements (onSimplicialAlgebras k D) ⟶ _) (e' : catElements (onDGAlgebras k D) ⟶ _),
      IsClassifyingEquivalence (onSimplicialAlgebras k D) (modulesProj k) e ∧
        IsClassifyingEquivalence (onDGAlgebras k D) (dgModulesProj k) e' := by
  have := quasicategory_dgAlgebra k
  obtain ⟨D, e, he⟩ := exists_moduleDiagram k
  have hp := isCoCartesianFibration_oneProj (isCoCartesianFamily_moduleFamilyProj k).1
  have hr := hp.of_isPullback sq
  obtain ⟨a, -, ha⟩ := he.2.exists_baseChange (isCoCartesianFibration_catElementsProj _) he.1
    (isPullback_elementsPull CatObj.forget _ (onSimplicialAlgebras k D)) sq'
  obtain ⟨g, hg, -⟩ := hJ.exists_inverse hr
  obtain ⟨H, h₀, h₁, hH⟩ :=
    (areNaturallyEquivalent_cycleAlgebras_toAnimated k).symm.uliftMap.comp_right D
  obtain ⟨b, hb, -⟩ := IsClassifyingEquivalence.exists_of_transformation
    ⟨hr, ha.comp hg (isCoCartesianFibration_catElementsProj _)⟩ H h₀ h₁ hH
  obtain ⟨e', he'⟩ := exists_isClassifyingEquivalence_of_isLocalizationAt
    (isLocalizationAt_algebraConstantForms k) hp sq (p := onDGAlgebras k D) hb
  exact ⟨D, e, e', he, he'⟩

end DerivedGeometry
