import Canon.Lemmas.DerivedGeometry.FormsComplexes.PairComplexes
import Canon.Lemmas.DerivedGeometry.FormsComplexes.TotalQuasiIso
import Canon.Lemmas.DerivedGeometry.ModulePairs.Forms
import Canon.Lemmas.DerivedGeometry.SemifreeLocalisation.ConstantForms
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.HomotopicRestriction

/-!
# Semifree modules over semifree algebras as simplicial modules

A semifree module `M` over a semifree algebra `R` gives the complex `[n] ↦ M ⊗ Ω(Δⁿ)` of modules
over the simplicial algebra `[n] ↦ Z₀(R ⊗ Ω(Δⁿ))`, and its resolution is a simplicial module tuple.
Maps that are quasi-isomorphisms of modules, over any map of algebras, go to total
quasi-isomorphisms.

## Main definitions and results

* `DerivedGeometry.SemifreePair.toComplexes k`, `DerivedGeometry.SemifreePair.toSimplicial k`.
* `DerivedGeometry.SemifreePair.isTotalQuasiIso_toSimplicial_map`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat SimplicialDifferential

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The second of two semilinear maps is a quasi-isomorphism of modules when the first and the
composite are. -/
theorem DGModuleOver.quasiIsomorphisms_map_of_precomp {X Y Z : DGModuleOver.{u} k} (f : X ⟶ Y)
    (g : Y ⟶ Z) (hf : DGModule.quasiIsomorphisms X.alg (Hom.map f))
    (hfg : DGModule.quasiIsomorphisms X.alg (Hom.map (f ≫ g))) :
    DGModule.quasiIsomorphisms Y.alg (Hom.map g) :=
  DGModule.of_quasiIsomorphisms_restrictHom (Hom.algHom f)
    ((DGModule.quasiIsomorphisms X.alg).of_precomp (Hom.map f)
      (DGModule.restrictHom (Hom.algHom f) (Hom.map g)) hf hfg)

/-- The composite of quasi-isomorphisms of modules is one. -/
theorem DGModuleOver.quasiIsomorphisms_map_comp {X Y Z : DGModuleOver.{u} k} (f : X ⟶ Y)
    (g : Y ⟶ Z) (hf : DGModule.quasiIsomorphisms X.alg (Hom.map f))
    (hg : DGModule.quasiIsomorphisms Y.alg (Hom.map g)) :
    DGModule.quasiIsomorphisms X.alg (Hom.map (f ≫ g)) :=
  (DGModule.quasiIsomorphisms X.alg).comp_mem (Hom.map f)
    (DGModule.restrictHom (Hom.algHom f) (Hom.map g)) hf
      (DGModule.quasiIsomorphisms_restrictHom (Hom.algHom f) hg)

namespace SemifreePair

variable (k) in
/-- The forms with values in a pair, as a complex over a simplicial algebra. -/
noncomputable abbrev toComplexes : SemifreePair k ⥤ ComplexOver k :=
  formsFunctor k ⋙ ModulePair.toComplexOver k

variable (k) in
/-- **The simplicial module of a pair**, resolved at every level. -/
noncomputable abbrev toSimplicial : SemifreePair k ⥤ SimplicialModuleTuple k :=
  toComplexes k ⋙ ComplexOver.toTuples k

variable [Algebra ℚ k] {X Y : SemifreePair k}

/-- The constants are a quasi-isomorphism of modules. -/
theorem quasiIsomorphisms_toLevel (X : SemifreePair k) (m : SimplexCategoryᵒᵖ) :
    DGModule.quasiIsomorphisms X.alg.1.obj (DGModuleOver.Hom.map (X.toLevel m)) :=
  DGModule.quasiIsomorphisms_toBaseChangeHom_of_isHomologyBijective
    (isHomologyBijective_constants X.alg.1 m.unop.len) X.module

/-- A quasi-isomorphism of modules gives one of the forms at every level. -/
theorem quasiIsomorphisms_levelHom (f : X ⟶ Y)
    (hf : DGModule.quasiIsomorphisms X.alg.1.obj (DGModuleOver.Hom.map f)) (m : SimplexCategoryᵒᵖ) :
    DGModule.quasiIsomorphisms (X.level m).alg.obj (DGModuleOver.Hom.map (levelHom f m)) := by
  refine DGModuleOver.quasiIsomorphisms_map_of_precomp (X.toLevel m) (levelHom f m)
    (X.quasiIsomorphisms_toLevel m) ?_
  have h := DGModuleOver.quasiIsomorphisms_map_comp ((ModulePair.ofSemifree k).map f) (Y.toLevel m)
    hf (Y.quasiIsomorphisms_toLevel m)
  exact (toLevel_levelHom f m) ▸ h

/-- **Quasi-isomorphisms of modules give total quasi-isomorphisms**, over any map of algebras. -/
theorem isTotalQuasiIso_toSimplicial_map (f : X ⟶ Y)
    (hf : DGModule.quasiIsomorphisms X.alg.1.obj (DGModuleOver.Hom.map f)) :
    SimplicialModuleTuple.IsTotalQuasiIso ((toSimplicial k).map f) := by
  have := ModulePair.quasiIso_degreeMap ((formsFunctor k).map f) (quasiIsomorphisms_levelHom f hf)
  exact ComplexOver.isTotalQuasiIso_toTuples_map ((toComplexes k).map f)
    (quasiIso_le_totalQuasiIsos _ this)

end SemifreePair

end DerivedGeometry
