/-
Topologically free modules over an h-adic algebra as modules over that algebra.
-/
import Canon.Hadic.ModuleCategory
import Canon.Lemmas.FormalHom.SeriesCompletedTensor
import Canon.Lemmas.Hadic.ModuleAction
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.EssentialImage

/-!
# Topologically free modules as modules

Let `A` be an algebra over `k⟦X⟧`, `h = X`.  The objects of `Hadic.TopologicallyFreeModule k A` are
given by a free `k`-module `V` and an action of `A` by series of endomorphisms of `V`.  They are
the `A`-modules, in the usual sense, whose underlying module over `k⟦X⟧` is isomorphic to `V[[h]]`
for a free module `V`.

## Main definitions

* `Checks.HadicModules.SeriesModule M`: the `A`-module `V[[h]]` of an object.
* `Checks.HadicModules.toModuleCat`: the functor to the category of `A`-modules.

## Main results

* `Checks.HadicModules.toModuleCat` is full and faithful, and
  `Checks.HadicModules.essImage_toModuleCat_iff` gives its essential image.
* `Checks.HadicModules.exists_topologicallyFreeModule_iff`: which modules come from objects.
* `Checks.HadicModules.exists_linearEquiv_tensorObj`: the tensor product of two objects is their
  completed tensor product over `k⟦X⟧`, with `A` acting through the coproduct.
* `Checks.HadicModules.associator_tmul`, `leftUnitor_tmul`, `rightUnitor_tmul`: the constraints.
-/

universe u v

open PowerSeries Hadic CategoryTheory TensorProduct

namespace Checks.HadicModules

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A]

/-- The module `V[[h]]` of formal series with coefficients in the module `V` of an object. -/
def SeriesModule (M : TopologicallyFreeModule k A) : Type u :=
  FormalHom.Series M.V

namespace SeriesModule

variable (M : TopologicallyFreeModule k A)

instance : AddCommGroup (SeriesModule M) :=
  inferInstanceAs (AddCommGroup (FormalHom.Series M.V))

noncomputable instance : Module k⟦X⟧ (SeriesModule M) :=
  inferInstanceAs (Module k⟦X⟧ (FormalHom.Series M.V))

/-- The action of `A` on `V[[h]]` by endomorphisms over `k⟦X⟧`. -/
noncomputable def action : A →ₐ[k⟦X⟧] Module.End k⟦X⟧ (SeriesModule M) :=
  (FormalHom.Series.endAlgEquiv (k := k) (V := M.V)).toAlgHom.comp M.ρ

noncomputable instance : Module A (SeriesModule M) :=
  Module.compHom (SeriesModule M) (action M).toRingHom

/-- The algebra acts on the module `V[[h]]` by the endomorphisms of the object. -/
theorem smul_def (a : A) (x : SeriesModule M) : a • x = action M a x :=
  rfl

instance : IsScalarTower k⟦X⟧ A (SeriesModule M) :=
  ⟨fun r a x => by rw [smul_def, smul_def, map_smul, LinearMap.smul_apply]⟩

end SeriesModule

/-- The linear map `V[[h]] → W[[h]]` of a morphism. -/
noncomputable def homMap {M N : TopologicallyFreeModule k A} (f : M ⟶ N) :
    SeriesModule M →ₗ[A] SeriesModule N where
  toFun := FormalHom.Series.ofHom f.1
  map_add' := map_add (FormalHom.Series.ofHom f.1)
  map_smul' a x := by
    have h := congrArg FormalHom.Series.ofHom (f.2 a)
    rw [FormalHom.Series.ofHom_comp, FormalHom.Series.ofHom_comp] at h
    exact LinearMap.congr_fun h x

/-- A morphism is determined by its linear map `V[[h]] → W[[h]]`. -/
theorem homMap_injective {M N : TopologicallyFreeModule k A} :
    Function.Injective (homMap : (M ⟶ N) → _) := fun _ _ h =>
  Subtype.ext (FormalHom.Series.ofHom_injective (LinearMap.ext fun x => LinearMap.congr_fun h x))

/-- Every linear map `V[[h]] → W[[h]]` over the algebra comes from a morphism. -/
theorem homMap_surjective {M N : TopologicallyFreeModule k A} :
    Function.Surjective (homMap : (M ⟶ N) → _) := fun F => by
  obtain ⟨φ, hφ⟩ := FormalHom.Series.ofHom_surjective (F.restrictScalars k⟦X⟧)
  refine ⟨⟨φ, fun a => FormalHom.Series.ofHom_injective ?_⟩, LinearMap.ext fun x =>
    LinearMap.congr_fun hφ x⟩
  rw [FormalHom.Series.ofHom_comp, FormalHom.Series.ofHom_comp, hφ]
  exact LinearMap.ext fun x => F.map_smul a x

variable (k A) in
/-- The functor that sends an object to the `A`-module `V[[h]]`. -/
noncomputable def toModuleCat : TopologicallyFreeModule k A ⥤ ModuleCat.{u} A where
  obj M := ModuleCat.of A (SeriesModule M)
  map f := ModuleCat.ofHom (homMap f)
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun x =>
    LinearMap.congr_fun FormalHom.Series.ofHom_const_id x)
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun x =>
    LinearMap.congr_fun (FormalHom.Series.ofHom_comp g.1 f.1) x)

instance : (toModuleCat k A).Faithful where
  map_injective h := homMap_injective (congrArg ModuleCat.Hom.hom h)

instance : (toModuleCat k A).Full where
  map_surjective F := by
    obtain ⟨f, hf⟩ := homMap_surjective F.hom
    exact ⟨f, ModuleCat.hom_ext hf⟩

/-- An `A`-module is isomorphic to the module of an object exactly when its underlying module over
`k⟦X⟧` is isomorphic to `V[[h]]` for a free `k`-module `V`. -/
theorem essImage_toModuleCat_iff (N : Type u) [AddCommGroup N] [Module k⟦X⟧ N] [Module A N]
    [IsScalarTower k⟦X⟧ A N] :
    (toModuleCat k A).essImage (ModuleCat.of A N) ↔
      ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V), Module.Free k V ∧
        Nonempty (FormalHom.Series V ≃ₗ[k⟦X⟧] N) := by
  constructor
  · rintro ⟨M, ⟨e⟩⟩
    let f : SeriesModule M ≃ₗ[A] N := e.toLinearEquiv
    exact ⟨M.V, inferInstance, inferInstance, inferInstance, ⟨f.restrictScalars k⟦X⟧⟩⟩
  · rintro ⟨V, _, _, _, ⟨e⟩⟩
    let M : TopologicallyFreeModule k A :=
      ⟨V, (FormalHom.Series.endAlgEquiv (k := k) (V := V)).symm.toAlgHom.comp
        ((e.symm.conjAlgEquiv k⟦X⟧).toAlgHom.comp (Algebra.lsmul k⟦X⟧ k⟦X⟧ N))⟩
    let f : SeriesModule M ≃ₗ[A] N :=
      { e with
        map_smul' := fun a x => by
          have h : SeriesModule.action M a =
              e.symm.conjAlgEquiv k⟦X⟧ (Algebra.lsmul k⟦X⟧ k⟦X⟧ N a) :=
            (FormalHom.Series.endAlgEquiv (k := k) (V := V)).apply_symm_apply _
          rw [SeriesModule.smul_def, h]
          exact e.apply_symm_apply _ }
    exact ⟨M, ⟨f.toModuleIso⟩⟩

/-- **The topologically free modules over `A`** are the `A`-modules which are topologically free
over `k⟦X⟧`, that is isomorphic to `V[[h]]` for a free `k`-module `V`. -/
theorem exists_topologicallyFreeModule_iff (N : Type u) [AddCommGroup N] [Module k⟦X⟧ N]
    [Module A N] [IsScalarTower k⟦X⟧ A N] :
    (∃ M : TopologicallyFreeModule k A, Nonempty (SeriesModule M ≃ₗ[A] N)) ↔
      ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V), Module.Free k V ∧
        Nonempty (FormalHom.Series V ≃ₗ[k⟦X⟧] N) :=
  ⟨fun ⟨M, ⟨e⟩⟩ => (essImage_toModuleCat_iff N).1 ⟨M, ⟨e.toModuleIso⟩⟩,
    fun h => ((essImage_toModuleCat_iff N).2 h).imp fun _ ⟨e⟩ => ⟨e.toLinearEquiv⟩⟩

section Tensor

variable (Δ : A →ₐ[k⟦X⟧] completedTensor k A A)

/-- The module of the tensor product of two objects is the completed tensor product over `k⟦X⟧` of
their modules, and an element `a` acts on it as `Δ a` does. -/
theorem exists_linearEquiv_tensorObj (M N : TopologicallyFreeModule k A) :
    ∃ e : moduleCompletedTensor k (SeriesModule M) (SeriesModule N) ≃ₗ[k⟦X⟧]
        SeriesModule (TopologicallyFreeModule.tensorObj Δ M N),
      (∀ (v : SeriesModule M) (w : SeriesModule N),
        e (toModuleCompletion k _ (v ⊗ₜ[k⟦X⟧] w)) = FormalHom.Series.tmul k v w) ∧
      ∀ (a : A) (x : moduleCompletedTensor k (SeriesModule M) (SeriesModule N)),
        e (completedTensorAction k (SeriesModule M) (SeriesModule N) (Δ a) x) = a • e x := by
  let e : moduleCompletedTensor k (SeriesModule M) (SeriesModule N) ≃ₗ[k⟦X⟧]
      FormalHom.Series (M.V ⊗[k] N.V) :=
    LinearEquiv.ofBijective (FormalHom.Series.completedTensorLift k M.V N.V)
      (FormalHom.Series.completedTensorLift_bijective k M.V N.V)
  have he (v : SeriesModule M) (w : SeriesModule N) :
      e (toModuleCompletion k _ (v ⊗ₜ[k⟦X⟧] w)) = FormalHom.Series.tmul k v w :=
    FormalHom.Series.completedTensorLift_tmul k v w
  have h := completedTensorAction_unique k (SeriesModule M) (SeriesModule N)
    ((e.symm.conjAlgEquiv k⟦X⟧).toAlgHom.comp
      ((FormalHom.Series.endAlgEquiv (k := k) (V := M.V ⊗[k] N.V)).toAlgHom.comp
        (TopologicallyFreeModule.tensorAction M N))) fun a b v w => by
    refine (congrArg (fun z => e.symm (FormalHom.Series.endAlgEquiv
      (TopologicallyFreeModule.tensorAction M N (tmul k a b)) z)) (he v w)).trans ?_
    rw [TopologicallyFreeModule.tensorAction_tmul, LinearEquiv.symm_apply_eq, he]
    exact FormalHom.Series.endEquiv_rTensor_mul_lTensor_tmul _ _ v w
  refine ⟨e, he, fun a x => ?_⟩
  rw [← h]
  exact e.apply_symm_apply _

end Tensor

section Constraints

variable {V W Z : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z]

/-- The change of brackets of the coefficients sends the series `(x ⊗ y) ⊗ z` to `x ⊗ (y ⊗ z)`. -/
theorem ofHom_const_assoc_tmul (x : FormalHom.Series V) (y : FormalHom.Series W)
    (z : FormalHom.Series Z) :
    FormalHom.Series.ofHom (FormalHom.const (TensorProduct.assoc k V W Z).toLinearMap)
        (FormalHom.Series.tmul k (FormalHom.Series.tmul k x y) z) =
      FormalHom.Series.tmul k x (FormalHom.Series.tmul k y z) := by
  rw [FormalHom.Series.tmul_eq_ofHom_mk (FormalHom.Series.tmul k x y) z,
    FormalHom.Series.tmul_eq_ofHom_mk x (FormalHom.Series.tmul k y z),
    FormalHom.Series.tmul_eq_ofHom_mk y z, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← FormalHom.Series.ofHom_comp, ← FormalHom.Series.ofHom_comp, FormalHom.const_comp]
  congr 2
  funext n
  refine LinearMap.ext fun w => ?_
  rw [FormalHom.comp_apply, FormalHom.Series.coeff_tmul]
  simp

/-- The isomorphism `k ⊗ V → V` of the coefficients sends the tensor of a power series `c` and a
series `x` to `c x`. -/
theorem ofHom_const_lid_tmul (c : k⟦X⟧) (x : FormalHom.Series V) :
    FormalHom.Series.ofHom (FormalHom.const (TensorProduct.lid k V).toLinearMap)
        (FormalHom.Series.tmul k (FormalHom.Series.mk fun n => coeff n c) x) = c • x :=
  FormalHom.Series.ext (funext fun n => by
    rw [FormalHom.Series.coeff_ofHom, FormalHom.applySeries_const,
      FormalHom.Series.coeff_smul_apply]
    simp [FormalHom.Series.coeff_tmul])

/-- The isomorphism `V ⊗ k → V` of the coefficients sends the tensor of a series `x` and a power
series `c` to `c x`. -/
theorem ofHom_const_rid_tmul (c : k⟦X⟧) (x : FormalHom.Series V) :
    FormalHom.Series.ofHom (FormalHom.const (TensorProduct.rid k V).toLinearMap)
        (FormalHom.Series.tmul k x (FormalHom.Series.mk fun n => coeff n c)) = c • x :=
  FormalHom.Series.ext (funext fun n => by
    rw [FormalHom.Series.coeff_ofHom, FormalHom.applySeries_const,
      FormalHom.Series.coeff_smul_apply, ← Finset.Nat.sum_antidiagonal_swap]
    simp [FormalHom.Series.coeff_tmul])

end Constraints

variable {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} (h : IsBialgebra k Δ ε)

/-- The associativity constraint sends `(x ⊗ y) ⊗ z` to `x ⊗ (y ⊗ z)`. -/
theorem associator_tmul (M N P : TopologicallyFreeModule k A) (x : SeriesModule M)
    (y : SeriesModule N) (z : SeriesModule P) :
    homMap ((TopologicallyFreeModule.monoidalStruct h).associator M N P).hom
        (FormalHom.Series.tmul k (FormalHom.Series.tmul k x y) z) =
      FormalHom.Series.tmul k x (FormalHom.Series.tmul k y z) :=
  ofHom_const_assoc_tmul x y z

/-- The left unit constraint sends `c ⊗ x` to `c x`. -/
theorem leftUnitor_tmul (M : TopologicallyFreeModule k A) (c : k⟦X⟧) (x : SeriesModule M) :
    homMap ((TopologicallyFreeModule.monoidalStruct h).leftUnitor M).hom
        (FormalHom.Series.tmul k (FormalHom.Series.mk fun n => coeff n c : FormalHom.Series k) x) =
      c • x :=
  ofHom_const_lid_tmul c x

/-- The right unit constraint sends `x ⊗ c` to `c x`. -/
theorem rightUnitor_tmul (M : TopologicallyFreeModule k A) (c : k⟦X⟧) (x : SeriesModule M) :
    homMap ((TopologicallyFreeModule.monoidalStruct h).rightUnitor M).hom
        (FormalHom.Series.tmul k x (FormalHom.Series.mk fun n => coeff n c : FormalHom.Series k)) =
      c • x :=
  ofHom_const_rid_tmul c x

end Checks.HadicModules
