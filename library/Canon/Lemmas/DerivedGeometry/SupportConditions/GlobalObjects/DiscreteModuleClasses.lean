import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyLinear
import Canon.Lemmas.DerivedGeometry.DGModule.PairEdges
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.DiscreteModuleDiagram
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.TwistValues
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Ordinary modules in the homotopy category of modules over a model

The resolved pairs of the modules over one value of a diagram of rings are semifree modules over
the model, and the resolved maps are maps over the model; their classes are additive, as a map
into a resolved module is determined up to homotopy by its composite to the module.

## Main definitions and results

* `DerivedGeometry.IndexedModule.resolvedHom`, `resolvedMap_ofModuleAt`: the maps over the model.
* `DerivedGeometry.IndexedModule.resolvedClassFunctor`: the functor to the homotopy category.
* `DerivedGeometry.IndexedModule.additive_resolvedClassFunctor`: it is additive.
-/

universe u

open CategoryTheory Limits InfinityCat DerivedGeometry.DGModule

noncomputable section

namespace DerivedGeometry.IndexedModule

variable {k : Type u} [CommRing k] {J : Type (u + 1)} [SmallCategory J]
  {r : J ⥤ CommAlgCat.{u} k} {F : J ⥤ SemifreeAlgebraMaps k}
  (π : F ⋙ inducedFunctor _ ⟶ r ⋙ degreeZeroAlgebras k) (j : J)

/-- The semifree module over the model of a module over the value. -/
abbrev resolvedModule (M : ModuleCat.{u} (r.obj j)) : SemifreeModule (F.obj j).1.obj :=
  (resolved π ((ofModuleAt j).obj M)).module

variable {j} {M N : ModuleCat.{u} (r.obj j)}

/-- The resolved map over an identity lies over the identity of the model. -/
theorem algHom_resolvedMap_ofModuleAt (f : M ⟶ N) :
    DGModuleOver.Hom.algHom (resolvedMap π ((ofModuleAt j).map f)) = 𝟙 (F.obj j).1.obj :=
  congrArg (fun φ : F.obj j ⟶ F.obj j => φ.hom.hom) (F.map_id j)

/-- The resolved map over an identity, between pairs over the model. -/
abbrev resolvedOver (f : M ⟶ N) :
    (⟨(F.obj j).1.obj, (resolvedModule π j M).toDGModule⟩ : DGModuleOver.{u} k) ⟶
      ⟨(F.obj j).1.obj, (resolvedModule π j N).toDGModule⟩ :=
  resolvedMap π ((ofModuleAt j).map f)

/-- The map over the model of a map of modules. -/
def resolvedHom (f : M ⟶ N) :
    (resolvedModule π j M).toDGModule ⟶ (resolvedModule π j N).toDGModule where
  toLinearMap :=
    { toFun := DGModuleOver.Hom.apply (resolvedOver π f)
      map_add' := fun x y => DGModuleOver.Hom.apply_add (resolvedOver π f) x y
      map_smul' := fun a x => by
        rw [DGModuleOver.Hom.apply_smul (resolvedOver π f) a x,
          show (resolvedOver π f).algHom = 𝟙 _ from algHom_resolvedMap_ofModuleAt π f]
        rfl }
  map_mem := fun {_ _} h => DGModuleOver.Hom.apply_mem (resolvedOver π f) h
  map_d := fun x => DGModuleOver.Hom.apply_d (resolvedOver π f) x

/-- The resolved map is the pair of the map over the model. -/
theorem resolvedMap_ofModuleAt (f : M ⟶ N) :
    resolvedMap π ((ofModuleAt j).map f) = SemifreePair.ofHom (resolvedHom π f) :=
  DGModuleOver.hom_ext (algHom_resolvedMap_ofModuleAt π f) fun _ => rfl

/-- The maps over the model are functorial. -/
theorem resolvedHom_id (M : ModuleCat.{u} (r.obj j)) :
    resolvedHom π (𝟙 M) = 𝟙 (resolvedModule π j M).toDGModule :=
  DGModule.Hom.ext (LinearMap.ext fun x => congrArg
    (fun g : resolved π ((ofModuleAt j).obj M) ⟶ resolved π ((ofModuleAt j).obj M) =>
      DGModuleOver.Hom.apply g x)
    ((congrArg (fun g => (DGModulePair.resolution k).map ((toPair π).map g))
      ((ofModuleAt j).map_id M)).trans
        ((congrArg _ ((toPair π).map_id _)).trans ((DGModulePair.resolution k).map_id _))))

theorem resolvedHom_comp {P : ModuleCat.{u} (r.obj j)} (f : M ⟶ N) (g : N ⟶ P) :
    resolvedHom π (f ≫ g) = resolvedHom π f ≫ resolvedHom π g :=
  DGModule.Hom.ext (LinearMap.ext fun x => congrArg
    (fun h : resolved π ((ofModuleAt j).obj M) ⟶ resolved π ((ofModuleAt j).obj P) =>
      DGModuleOver.Hom.apply h x)
    ((congrArg (fun h => (DGModulePair.resolution k).map ((toPair π).map h))
      ((ofModuleAt j).map_comp f g)).trans
        ((congrArg _ ((toPair π).map_comp _ _)).trans ((DGModulePair.resolution k).map_comp _ _))))

/-- The map from the resolved module to the module, over the model. -/
abbrev resolvedProjection (M : ModuleCat.{u} (r.obj j)) :
    homCycles (resolvedModule π j M).toDGModule
      ((DGModule.ofModule M).restrictScalars (modelHom π ((ofModuleAt j).obj M)).hom) 0 :=
  homCycleOfHom (P := (resolvedModule π j M).toDGModule)
    (Q := (DGModule.ofModule M).restrictScalars (modelHom π ((ofModuleAt j).obj M)).hom)
    (DGModuleOver.resolutionMap (pairObj π ((ofModuleAt j).obj M)).toDGModuleOver).map

/-- The maps to the modules are natural. -/
theorem resolvedProjection_resolvedHom (f : M ⟶ N) (x : (resolvedModule π j M).toDGModule.carrier) :
    (resolvedProjection π N).1 ((resolvedHom π f).toLinearMap x) =
      f.hom ((resolvedProjection π M).1 x) :=
  congrFun (congrArg DGModuleOver.Hom.apply
    (DGModuleOver.resolutionMap_naturality ((toPair π).map ((ofModuleAt j).map f)))) x

/-- The classes of the maps over the model add up. -/
theorem homClass_resolvedHom_add (f g : M ⟶ N) :
    homClass (homCycleOfHom (resolvedHom π (f + g))) =
      homClass (homCycleOfHom (resolvedHom π f)) + homClass (homCycleOfHom (resolvedHom π g)) := by
  have hq : IsQuasiIsoMap (resolvedProjection π N) :=
    have h := (DGModuleOver.isAcyclicSurjection_resolutionMap
      (pairObj π ((ofModuleAt j).obj N)).toDGModuleOver).quasiIsomorphisms
    isQuasiIsoMap_of_homology _ (fun n => (h n).1) fun n => (h n).2
  refine (SemifreeModule.homComp_bijective (F := resolvedModule π j M) hq 0).1 ?_
  rw [map_add]
  refine congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x => ?_))
  change (resolvedProjection π N).1 ((resolvedHom π (f + g)).toLinearMap x) =
    (resolvedProjection π N).1 ((resolvedHom π f).toLinearMap x) +
      (resolvedProjection π N).1 ((resolvedHom π g).toLinearMap x)
  rw [resolvedProjection_resolvedHom, resolvedProjection_resolvedHom,
    resolvedProjection_resolvedHom]
  rfl

variable [Algebra ℚ k]

variable (j) in
/-- The modules over the value, in the homotopy category of modules over the model. -/
def resolvedClassFunctor :
    ModuleCat.{u} (r.obj j) ⥤ SSet.hoFunctor.obj (moduleCategory (F.obj j)) where
  obj M := SSet.hoObj (moduleObject (F.obj j) (resolvedModule π j M))
  map f := hoClass (homClass (homCycleOfHom (resolvedHom π f)))
  map_id M := by
    rw [resolvedHom_id]
    exact (congrArg hoClass (congrArg homClass (Subtype.ext rfl))).trans hoClass_homId
  map_comp f g := by
    rw [resolvedHom_comp, ← hoClass_homComp]
    exact congrArg hoClass (congrArg homClass (Subtype.ext rfl))

variable [Preadditive (SSet.hoFunctor.obj (moduleCategory (F.obj j)))]
  [HasBinaryBiproducts (SSet.hoFunctor.obj (moduleCategory (F.obj j)))]

/-- **It is additive.** -/
theorem additive_resolvedClassFunctor : (resolvedClassFunctor π j).Additive :=
  ⟨fun {M N f g} => by
    change hoClass (homClass (homCycleOfHom (resolvedHom π (f + g)))) = _
    rw [homClass_resolvedHom_add, hoClass_add]
    rfl⟩

end DerivedGeometry.IndexedModule
