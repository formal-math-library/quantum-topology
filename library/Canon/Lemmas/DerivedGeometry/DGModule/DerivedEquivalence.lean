import Canon.Lemmas.DerivedGeometry.DGModule.DerivedBaseChange
import Canon.Lemmas.InfinityCat.LocalizationInverse

/-!
# Localised semifree modules and localised complexes over homology in degree zero

For a commutative dg algebra `R` without negative degrees whose homology is that in degree zero,
base change induces an equivalence between any localisation of semifree `R`-modules at
quasi-isomorphisms and any localisation of complexes of `H₀(R)`-modules at quasi-isomorphisms.

## Main results

* `DerivedGeometry.exists_isEquivalence_zeroBaseChange`.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat CobordismGeneral.Localisation

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}

/-- Localisations of semifree modules and of complexes over `H₀(R)` are equivalent along base
change. -/
theorem exists_isEquivalence_zeroBaseChange (hA : ∀ m < 0, R.obj.deg m = ⊥)
    (hR : ∀ i : ℤ, i ≠ 0 → (DGModule.self R.obj).HomologyVanishes i)
    {L D : SSet.{u + 1}} [Quasicategory L] [Quasicategory D]
    {i : nerve (SemifreeModuleCat R.obj) ⟶ L}
    (hi : IsLocalizationAt (nerveEdges (SemifreeModuleCat.quasiIsomorphisms R.obj)) i)
    {loc : nerve (ChainComplex (ModuleCat.{u} (CommDGAlgCat.zeroHomology R)) ℤ) ⟶ D}
    (hloc : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso
      (ModuleCat.{u} (CommDGAlgCat.zeroHomology R)) (ComplexShape.down ℤ))) loc) :
    ∃ e : L ⟶ D, InfinityCat.IsEquivalence e ∧
      NatEquiv (i ≫ e) (nerveMap (zeroBaseChange hA) ≫ loc) := by
  refine exists_isEquivalence_of_inverse_functors hi hloc (zeroBaseChange hA) (zeroResolution hA)
    (fun _ _ f hf => quasiIso_zeroBaseChange_map hA hR hf)
    (fun _ _ f (hf : QuasiIso f) => quasiIsomorphisms_zeroResolution_map hA f) ?_ ?_
  · have h₁ := natEquiv_nerveMap_comp_of_app (loc := i) hi.1 (toResolvedBaseChange hA)
      (quasiIsomorphisms_toResolvedBaseChange_app hA hR)
    have h₂ := natEquiv_nerveMap_comp_of_app (loc := i) hi.1 (resolvedCounit R)
      quasiIsomorphisms_resolvedCounit_app
    have h₃ := natEquiv_trans (natEquiv_symm h₁) h₂
    have e : nerveMap (𝟭 (SemifreeModuleCat R.obj)) = 𝟙 _ := rfl
    rwa [e, Category.id_comp] at h₃
  · have h₁ := natEquiv_nerveMap_comp_of_app (loc := loc) hloc.1 (zeroResolutionCounit hA)
      (quasiIso_zeroResolutionCounit_app hA hR)
    have e : nerveMap (𝟭 (ChainComplex (ModuleCat.{u} (CommDGAlgCat.zeroHomology R)) ℤ)) = 𝟙 _ :=
      rfl
    rwa [e, Category.id_comp] at h₁

end DerivedGeometry
