/-
The modules of families of modules; the families over the point are the modules.
-/
import Canon.Lemmas.ComplementaryLemmas.HarishChandraModules.Family

/-!
# Families over the point

A family of modules over an algebra `U` over `Spec R` is a `U`-module with an action of `R`.  A
family over the point, that is over `Spec k`, is a `U`-module.  So the value of the functor
`families` at `k` is equivalent to the category of `U`-modules.

## Main results

All names are in `ComplementaryLemmas.HarishChandraModules`.

* `Family.toModuleFunctor`: the `U`-module of a family.
* `familiesAtPoint`: the equivalence.
-/

noncomputable section

open CategoryTheory TensorProduct

universe u

namespace ComplementaryLemmas.HarishChandraModules

variable (k : Type u) [CommRing k] (U : Type u) [Ring U] [Algebra k U]

namespace Family

variable {k U} {R : Type u} [CommRing R] [Algebra k R]

/-- The `U`-module of a family. -/
def toModule (X : Family k U R) : ModuleCat.{u} U :=
  letI := Module.compHom (R ⊗[k] X.carrier) X.act.toRingHom
  ModuleCat.of U (R ⊗[k] X.carrier)

/-- The action on the module of a family. -/
theorem smul_toModule (X : Family k U R) (x : U) (v : R ⊗[k] X.carrier) :
    (x • (show X.toModule from v) : X.toModule) = X.act x v :=
  rfl

/-- The module of a family, as a functor. -/
def toModuleFunctor : Family k U R ⥤ ModuleCat.{u} U where
  obj := toModule
  map {X Y} φ := ModuleCat.ofHom (X := X.toModule) (Y := Y.toModule)
    { toFun := Hom.lin φ
      map_add' := map_add (Hom.lin φ)
      map_smul' := fun x v ↦ LinearMap.congr_fun (φ.comm x) v }

/-- A scalar acts on the module of a family as the scalar of the ground ring. -/
theorem algebraMap_smul_toModule (X : Family k U R) (c : k) (v : R ⊗[k] X.carrier) :
    X.act (algebraMap k U c) v = c • v := by
  rw [AlgHom.commutes]
  rfl

instance : (toModuleFunctor : Family k U R ⥤ ModuleCat.{u} U).Faithful where
  map_injective {X _} _ _ h := hom_ext <| LinearMap.ext fun v ↦
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (show X.toModule from v)

instance : (toModuleFunctor : Family k U k ⥤ ModuleCat.{u} U).Full where
  map_surjective {X Y} ψ := by
    let f : k ⊗[k] X.carrier →ₗ[k] k ⊗[k] Y.carrier :=
      { toFun := fun v ↦ ψ.hom (show X.toModule from v)
        map_add' := fun v w ↦ map_add ψ.hom (show X.toModule from v) (show X.toModule from w)
        map_smul' := fun c v ↦ by
          have h := map_smul ψ.hom (algebraMap k U c) (show X.toModule from v)
          rw [smul_toModule, algebraMap_smul_toModule] at h
          exact h.trans (Y.algebraMap_smul_toModule c (ψ.hom (show X.toModule from v))) }
    exact ⟨⟨f, fun x ↦ LinearMap.ext fun v ↦ map_smul ψ.hom x (show X.toModule from v)⟩, rfl⟩

instance : (toModuleFunctor : Family k U k ⥤ ModuleCat.{u} U).EssSurj where
  mem_essImage M := by
    let _ : Module k M := Module.compHom M (algebraMap k U)
    have : IsScalarTower k U M := ⟨fun c x m ↦ by
      rw [Algebra.smul_def, mul_smul]
      rfl⟩
    let X : Family k U k := ⟨ModuleCat.of k M,
      ((TensorProduct.lid k M).symm.conjAlgEquiv k).toAlgHom.comp (Algebra.lsmul k k M)⟩
    let e : X.toModule ≃ₗ[U] M :=
      { (TensorProduct.lid k M : k ⊗[k] M ≃+ M) with
        map_smul' := fun x v ↦ (TensorProduct.lid k M).apply_symm_apply
          (x • TensorProduct.lid k M (show k ⊗[k] M from v)) }
    exact ⟨X, ⟨e.toModuleIso⟩⟩

instance : (toModuleFunctor : Family k U k ⥤ ModuleCat.{u} U).IsEquivalence where

end Family

/-- The families of `U`-modules over the point are the `U`-modules. -/
def familiesAtPoint : (families k U).obj (CommAlgCat.of k k) ≌ ModuleCat.{u} U :=
  (Family.toModuleFunctor : Family k U k ⥤ ModuleCat.{u} U).asEquivalence

end ComplementaryLemmas.HarishChandraModules
