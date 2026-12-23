import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
import Mathlib.Algebra.DirectSum.Module

/-!
# Sums of families of presheaves of modules

The sum of a small family of presheaves of modules is levelwise the direct sum, so the maps out
of it and its elements are known from the terms.

## Main definitions

* `PresheafOfModules.familySum M`, with `familyInclusion`, `familyDesc` `familyAddDesc` and `familySum_hom_ext`.
-/

universe u v₁ u₁

open CategoryTheory DirectSum

namespace PresheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {R : Cᵒᵖ ⥤ RingCat.{u}} {ι : Type u}
  (M : ι → PresheafOfModules.{u} R)

/-- The presheaf of abelian groups of the sum of a family. -/
noncomputable def familyGroups : Cᵒᵖ ⥤ Ab.{u} where
  obj X := AddCommGrpCat.of (⨁ i, (M i).obj X)
  map f := AddCommGrpCat.ofHom (DirectSum.map fun i => ((M i).presheaf.map f).hom)
  map_id X := AddCommGrpCat.ext fun x => DFinsupp.ext fun i =>
    (DirectSum.map_apply _ _ _).trans (ConcreteCategory.congr_hom ((M i).presheaf.map_id X) (x i))
  map_comp {X Y Z} f g := AddCommGrpCat.ext fun x => DFinsupp.ext fun i => by
    let mf := DirectSum.map fun i => ((M i).presheaf.map f).hom
    let mg := DirectSum.map fun i => ((M i).presheaf.map g).hom
    change DirectSum.map (fun i => ((M i).presheaf.map (f ≫ g)).hom) x i = mg (mf x) i
    simp only [mg, mf, DirectSum.map_apply]
    exact ConcreteCategory.congr_hom ((M i).presheaf.map_comp f g) _

noncomputable instance (X : Cᵒᵖ) : Module (R.obj X) ((familyGroups M).obj X) :=
  inferInstanceAs (Module (R.obj X) (⨁ i, (M i).obj X))

/-- The sum of a family of presheaves of modules. -/
noncomputable def familySum : PresheafOfModules.{u} R :=
  PresheafOfModules.ofPresheaf (familyGroups M) fun X Y f r x => DFinsupp.ext fun i => by
    refine (DirectSum.map_apply _ _ _).trans ((((M i).map_smul f r
      ((show ⨁ i, (M i).obj X from x) i)).trans ?_))
    exact (congrArg _ (DirectSum.map_apply
      (fun i => ((M i).presheaf.map f).hom) i x).symm).trans (DFinsupp.smul_apply _ _ _).symm

/-- The inclusion of a term of the sum. -/
noncomputable def familyInclusion (i : ι) : M i ⟶ familySum M where
  app X := by
    classical
    exact ModuleCat.ofHom (Y := (familySum M).obj X)
      (DirectSum.lof (R.obj X) ι (fun i => (M i).obj X) i)
  naturality {X Y} f := ModuleCat.hom_ext (LinearMap.ext fun v => by
    classical
    exact (DirectSum.map_of (fun i => ((M i).presheaf.map f).hom) i v).symm)

variable {M} {N : PresheafOfModules.{u} R}

/-- The map out of the sum given by maps out of the terms. -/
noncomputable def familyDesc (φ : ∀ i, M i ⟶ N) : familySum M ⟶ N where
  app X := by
    classical
    exact ModuleCat.ofHom (X := (familySum M).obj X)
      (DirectSum.toModule (R.obj X) ι (N.obj X) fun i => ((φ i).app X).hom)
  naturality {X Y} f := by
    classical
    refine ModuleCat.hom_ext (DirectSum.linearMap_ext _ fun i => LinearMap.ext fun v => ?_)
    change DirectSum.toModule (R.obj Y) ι (N.obj Y) (fun i => ((φ i).app Y).hom)
        (DirectSum.map (fun i => ((M i).presheaf.map f).hom) (DirectSum.of _ i v)) =
      N.map f (DirectSum.toModule (R.obj X) ι (N.obj X) (fun i => ((φ i).app X).hom)
        (DirectSum.lof (R.obj X) ι (fun i => (M i).obj X) i v))
    refine (congrArg _ (DirectSum.map_of (fun i => ((M i).presheaf.map f).hom) i v)).trans
      ((DirectSum.toModule_lof (R.obj Y) (M := fun i => (M i).obj Y)
        (φ := fun i => ((φ i).app Y).hom) i _).trans ?_)
    exact (PresheafOfModules.naturality_apply (φ i) f v).trans
      (congrArg _ (DirectSum.toModule_lof (R.obj X) (M := fun i => (M i).obj X)
        (φ := fun i => ((φ i).app X).hom) i v).symm)

@[reassoc (attr := simp)]
theorem familyInclusion_desc (φ : ∀ i, M i ⟶ N) (i : ι) :
    familyInclusion M i ≫ familyDesc φ = φ i :=
  PresheafOfModules.hom_ext fun X => ModuleCat.hom_ext (LinearMap.ext fun v => by
    classical
    exact DirectSum.toModule_lof (R.obj X) (M := fun i => (M i).obj X)
      (φ := fun i => ((φ i).app X).hom) i v)

/-- The map out of the sum on an element of one term. -/
theorem familyDesc_inclusion_apply (φ : ∀ i, M i ⟶ N) (X : Cᵒᵖ) (i : ι) (v : (M i).obj X) :
    (familyDesc φ).app X ((familyInclusion M i).app X v) = (φ i).app X v :=
  congrArg (fun η : M i ⟶ N => η.app X v) (familyInclusion_desc φ i)

/-- Maps out of the sum agree when they agree on the terms. -/
theorem familySum_hom_ext {φ ψ : familySum M ⟶ N}
    (h : ∀ i, familyInclusion M i ≫ φ = familyInclusion M i ≫ ψ) : φ = ψ := by
  classical
  exact PresheafOfModules.hom_ext fun X => ModuleCat.hom_ext (DirectSum.linearMap_ext (R.obj X)
    fun i => LinearMap.ext fun v => congrArg (fun η : M i ⟶ N => η.app X v) (h i))

/-- The additive map out of a level of the sum given by maps out of the terms. -/
noncomputable def familyAddDesc {G : Type u} [AddCommGroup G] (X : Cᵒᵖ)
    (φ : ∀ i, (M i).obj X →+ G) : (familySum M).obj X →+ G := by
  classical
  exact DirectSum.toAddMonoid φ

/-- The additive map out of a level on an element of one term. -/
theorem familyAddDesc_inclusion_apply {G : Type u} [AddCommGroup G] {X : Cᵒᵖ}
    (φ : ∀ i, (M i).obj X →+ G) (i : ι) (v : (M i).obj X) :
    familyAddDesc X φ ((familyInclusion M i).app X v) = φ i v := by
  classical
  exact DirectSum.toAddMonoid_of φ i v

/-- Additive maps out of a level of the sum agree when they agree on the terms. -/
theorem familySum_addHom_ext {G : Type u} [AddCommGroup G] {X : Cᵒᵖ}
    {φ ψ : (familySum M).obj X →+ G}
    (h : ∀ i v, φ ((familyInclusion M i).app X v) = ψ ((familyInclusion M i).app X v)) : φ = ψ := by
  classical
  exact DirectSum.addHom_ext (f := φ) (g := ψ) h

end PresheafOfModules
