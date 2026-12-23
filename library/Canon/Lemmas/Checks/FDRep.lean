/-
Representations of a finite-dimensional algebra and its finitely generated modules.
-/
import Canon.Hopf.FDRep
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Representations and finitely generated modules

Over a finite-dimensional algebra `A` a module is a finitely generated left `A`-module.  The
category of these modules is equivalent to `Hopf.FDRep k A`: a representation `ρ : A → End_k V` is
sent to `V` with `a • v = ρ a v`, and a morphism to the same map.

## Main definition and statement

* `Checks.FDRep.toFGModule`, `Checks.FDRep.isEquivalence_toFGModule`
-/

universe u v

open CategoryTheory

namespace Checks.FDRep

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A]

/-- The left `A`-module of a representation `ρ`, with `a • v = ρ a v`. -/
abbrev moduleOf (M : Hopf.FDRep k A) : Module A M.V := Module.compHom M.V M.ρ.toRingHom

/-- The module of a representation is finitely generated, already over the field. -/
theorem finite_moduleOf (M : Hopf.FDRep k A) : @Module.Finite A M.V _ _ (moduleOf M) := by
  let _ := moduleOf M
  have : IsScalarTower k A M.V := ⟨fun c a v => by
    change M.ρ (c • a) v = c • M.ρ a v
    rw [map_smul, LinearMap.smul_apply]⟩
  exact Module.Finite.of_restrictScalars_finite k A M.V

variable (k A) in
/-- The functor that views a representation of `A` as a finitely generated left `A`-module. -/
def toFGModule : Hopf.FDRep k A ⥤ FGModuleCat.{u} A where
  obj M := ⟨@ModuleCat.of A _ M.V _ (moduleOf M), finite_moduleOf M⟩
  map {M N} f := ObjectProperty.homMk (@ModuleCat.ofHom A _ M.V N.V _ (moduleOf M) _ (moduleOf N)
    (letI := moduleOf M
     letI := moduleOf N
     { toFun := f.1
       map_add' := f.1.map_add
       map_smul' := fun a v => LinearMap.congr_fun (f.2 a) v }))

/-- The map under the image of a morphism is the map of the morphism. -/
theorem toFGModule_map_apply {M N : Hopf.FDRep k A} (f : M ⟶ N) (v : M.V) :
    ((toFGModule k A).map f).hom.hom v = f.1 v := rfl

/-- The functor is fully faithful: a map that is linear over `A` is linear over the field. -/
theorem bijective_map (M N : Hopf.FDRep k A) :
    Function.Bijective ((toFGModule k A).map : (M ⟶ N) → _) := by
  refine ⟨fun f g h => Hopf.FDRep.hom_ext (LinearMap.ext fun v => ?_), fun g => ?_⟩
  · rw [← toFGModule_map_apply, h, toFGModule_map_apply]
  · have hk : ∀ (L : Hopf.FDRep k A) (c : k) (v : L.V), L.ρ (algebraMap k A c) v = c • v :=
      fun L c v => by rw [AlgHom.commutes, Module.algebraMap_end_apply]
    refine ⟨⟨{ toFun := fun v => g.hom.hom v
               map_add' := g.hom.hom.map_add
               map_smul' := fun c v => ?_ }, fun a => ?_⟩, rfl⟩
    · have h := g.hom.hom.map_smul (algebraMap k A c) v
      exact (congrArg (fun w : M.V => (g.hom.hom w : N.V)) (hk M c v)).symm.trans
        (h.trans (hk N c _))
    · exact LinearMap.ext fun v => g.hom.hom.map_smul a v

/-- The functor is an equivalence of categories when the algebra is finite-dimensional. -/
theorem isEquivalence_toFGModule [Module.Finite k A] : (toFGModule k A).IsEquivalence where
  faithful := ⟨fun h => (bijective_map _ _).1 h⟩
  full := ⟨fun g => (bijective_map _ _).2 g⟩
  essSurj := ⟨fun X => by
    let _ : Module k X := Module.compHom X (algebraMap k A)
    have : IsScalarTower k A X := ⟨fun c a v => by
      change (c • a) • v = algebraMap k A c • a • v
      rw [Algebra.smul_def, mul_smul]⟩
    have : SMulCommClass A k X := IsScalarTower.to_smulCommClass'
    have : Module.Finite k X := Module.Finite.trans A X
    exact ⟨⟨X, Algebra.lsmul k k X⟩, ⟨Iso.refl _⟩⟩⟩

end Checks.FDRep
