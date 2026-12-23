import Canon.Comodule.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Coalgebra.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The coend coalgebra of a functor to vector spaces

For a functor `F` to finite-dimensional vector spaces over a field `k`, the coend
`∫^X (F X)* ⊗ F X` is a coalgebra, `CoendCoalgebra F`: the classes `coendMk F X (ξ ⊗ v)` are the
matrix coefficients, and every `F X` is a comodule over it by `coendCoact F X`. This gives a
functor `toComodule F` from the source of `F` to the finite-dimensional comodules.
-/

universe w v u

open CategoryTheory TensorProduct

namespace CategoryTheory.FibreFunctor

open scoped Classical DirectSum

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} k)

/-- The direct sum of the spaces `(F X)* ⊗ F X` is a group, being a module over a field. -/
@[instance_reducible]
noncomputable def coendSumAddCommGroup :
    AddCommGroup (⨁ X : C, Module.Dual k (F.obj X) ⊗[k] F.obj X) :=
  Module.addCommMonoidToAddCommGroup k

attribute [local instance] coendSumAddCommGroup

/-- The relations `(η ∘ F f) ⊗ v = η ⊗ F f v` of the coend. -/
noncomputable def coendRelations :
    Submodule k (⨁ X : C, Module.Dual k (F.obj X) ⊗[k] F.obj X) :=
  Submodule.span k {z | ∃ (X Y : C) (f : X ⟶ Y) (η : Module.Dual k (F.obj Y)) (v : F.obj X),
    z = DirectSum.lof k C (fun X => Module.Dual k (F.obj X) ⊗[k] F.obj X) X
          ((η ∘ₗ (F.map f).hom) ⊗ₜ v) -
        DirectSum.lof k C (fun X => Module.Dual k (F.obj X) ⊗[k] F.obj X) Y
          (η ⊗ₜ (F.map f).hom v)}

/-- The coend of `(F X)* ⊗ F X`. -/
def CoendCoalgebra : Type (max u w) :=
  (⨁ X : C, Module.Dual k (F.obj X) ⊗[k] F.obj X) ⧸ coendRelations F

noncomputable instance : AddCommGroup (CoendCoalgebra F) :=
  inferInstanceAs (AddCommGroup ((⨁ X : C, Module.Dual k (F.obj X) ⊗[k] F.obj X) ⧸
    coendRelations F))

noncomputable instance : Module k (CoendCoalgebra F) :=
  inferInstanceAs (Module k ((⨁ X : C, Module.Dual k (F.obj X) ⊗[k] F.obj X) ⧸ coendRelations F))

/-- The class of an element of `(F X)* ⊗ F X` in the coend. -/
noncomputable def coendMk (X : C) :
    Module.Dual k (F.obj X) ⊗[k] F.obj X →ₗ[k] CoendCoalgebra F :=
  (coendRelations F).mkQ ∘ₗ DirectSum.lof k C (fun X => Module.Dual k (F.obj X) ⊗[k] F.obj X) X

/-- The matrix coefficient of a functional, as a function of the vector. -/
noncomputable def coendCoeff (X : C) :
    Module.Dual k (F.obj X) →ₗ[k] F.obj X →ₗ[k] CoendCoalgebra F :=
  (TensorProduct.mk k _ _).compr₂ (coendMk F X)

theorem coendCoeff_apply (X : C) (ξ : Module.Dual k (F.obj X)) (v : F.obj X) :
    coendCoeff F X ξ v = coendMk F X (ξ ⊗ₜ v) := rfl

/-- The defining relation of the coend. -/
theorem coendMk_map {X Y : C} (f : X ⟶ Y) (η : Module.Dual k (F.obj Y)) (v : F.obj X) :
    coendMk F X ((η ∘ₗ (F.map f).hom) ⊗ₜ v) = coendMk F Y (η ⊗ₜ (F.map f).hom v) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨X, Y, f, η, v, rfl⟩)

variable {F} in
/-- Linear maps out of the coend agree if they agree on matrix coefficients. -/
theorem coend_linearMap_ext {M : Type*} [AddCommGroup M] [Module k M]
    {g h : CoendCoalgebra F →ₗ[k] M}
    (H : ∀ (X : C) (ξ : Module.Dual k (F.obj X)) (v : F.obj X),
      g (coendMk F X (ξ ⊗ₜ v)) = h (coendMk F X (ξ ⊗ₜ v))) : g = h :=
  Submodule.linearMap_qext _ (DirectSum.linearMap_ext k fun X => TensorProduct.ext' (H X))

/-- The map out of the coend of a family compatible with the functor. -/
noncomputable def coendLift {M : Type*} [AddCommGroup M] [Module k M]
    (g : ∀ X : C, Module.Dual k (F.obj X) →ₗ[k] F.obj X →ₗ[k] M)
    (hg : ∀ (X Y : C) (f : X ⟶ Y) (η : Module.Dual k (F.obj Y)) (v : F.obj X),
      g X (η ∘ₗ (F.map f).hom) v = g Y η ((F.map f).hom v)) :
    CoendCoalgebra F →ₗ[k] M :=
  (coendRelations F).liftQ (DirectSum.toModule k C M fun X => TensorProduct.lift (g X)) (by
    rw [coendRelations, Submodule.span_le]
    rintro _ ⟨X, Y, f, η, v, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, DirectSum.toModule_lof,
      DirectSum.toModule_lof, TensorProduct.lift.tmul, TensorProduct.lift.tmul, hg X Y f η v, sub_self])

theorem coendLift_coendMk {M : Type*} [AddCommGroup M] [Module k M]
    (g : ∀ X : C, Module.Dual k (F.obj X) →ₗ[k] F.obj X →ₗ[k] M)
    (hg : ∀ (X Y : C) (f : X ⟶ Y) (η : Module.Dual k (F.obj Y)) (v : F.obj X),
      g X (η ∘ₗ (F.map f).hom) v = g Y η ((F.map f).hom v))
    (X : C) (ξ : Module.Dual k (F.obj X)) (v : F.obj X) :
    coendLift F g hg (coendMk F X (ξ ⊗ₜ v)) = g X ξ v := by
  change DirectSum.toModule k C M (fun X => TensorProduct.lift (g X)) (DirectSum.lof k C _ X _) = _
  rw [DirectSum.toModule_lof, TensorProduct.lift.tmul]

variable [∀ X, Module.Finite k (F.obj X)]

omit [Category.{v} C] in
/-- Elements of `V ⊗ M`, `V` finite-dimensional, are told apart by functionals on `V`. -/
theorem tensor_ext_of_dual {V M : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup M] [Module k M] {s t : V ⊗[k] M}
    (h : ∀ ξ : Module.Dual k V,
      TensorProduct.lid k M (ξ.rTensor M s) = TensorProduct.lid k M (ξ.rTensor M t)) : s = t := by
  have hrec : ∀ z : V ⊗[k] M, z = ∑ i, Module.finBasis k V i ⊗ₜ
      TensorProduct.lid k M (((Module.finBasis k V).coord i).rTensor M z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x m =>
      simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, ← TensorProduct.smul_tmul,
        ← TensorProduct.sum_tmul, Module.Basis.coord_apply, Module.Basis.sum_repr]
    | add a b ha hb =>
      simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, ← ha, ← hb]
  rw [hrec s, hrec t]
  exact Finset.sum_congr rfl fun i _ => by rw [h]

/-- The coaction of the coend on `F X`. -/
noncomputable def coendCoact (X : C) : F.obj X →ₗ[k] F.obj X ⊗[k] CoendCoalgebra F :=
  ∑ i, TensorProduct.mk k (F.obj X) (CoendCoalgebra F) (Module.finBasis k (F.obj X) i) ∘ₗ
    coendCoeff F X ((Module.finBasis k (F.obj X)).coord i)

/-- The coefficients of the coaction are the classes of the coend. -/
theorem lid_rTensor_coendCoact (X : C) (ξ : Module.Dual k (F.obj X)) (v : F.obj X) :
    TensorProduct.lid k _ (ξ.rTensor _ (coendCoact F X v)) = coendMk F X (ξ ⊗ₜ v) := by
  have hξ : ∑ i, ξ (Module.finBasis k (F.obj X) i) • (Module.finBasis k (F.obj X)).coord i = ξ :=
    (Module.finBasis k (F.obj X)).sum_dual_apply_smul_coord ξ
  simp only [coendCoact, LinearMap.sum_apply, map_sum, LinearMap.comp_apply,
    TensorProduct.mk_apply, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, coendCoeff_apply,
    ← map_smul, TensorProduct.smul_tmul']
  rw [← map_sum, ← TensorProduct.sum_tmul, hξ]

/-- Morphisms commute with the coactions. -/
theorem coendCoact_map {X Y : C} (f : X ⟶ Y) (v : F.obj X) :
    coendCoact F Y ((F.map f).hom v) = (F.map f).hom.rTensor _ (coendCoact F X v) := by
  refine tensor_ext_of_dual fun η => ?_
  rw [lid_rTensor_coendCoact, ← LinearMap.rTensor_comp_apply, lid_rTensor_coendCoact, coendMk_map]

/-- The comultiplication of the coend. -/
noncomputable def coendComul :
    CoendCoalgebra F →ₗ[k] CoendCoalgebra F ⊗[k] CoendCoalgebra F :=
  coendLift F (fun X => LinearMap.lcomp k _ (coendCoact F X) ∘ₗ
      LinearMap.rTensorHom (CoendCoalgebra F) ∘ₗ coendCoeff F X) fun X Y f η v => by
    change (coendCoeff F X (η ∘ₗ (F.map f).hom)).rTensor _ (coendCoact F X v) =
      (coendCoeff F Y η).rTensor _ (coendCoact F Y ((F.map f).hom v))
    have h : coendCoeff F X (η ∘ₗ (F.map f).hom) = coendCoeff F Y η ∘ₗ (F.map f).hom :=
      LinearMap.ext fun x => coendMk_map F f η x
    rw [coendCoact_map, h, LinearMap.rTensor_comp_apply]

omit [∀ X, Module.Finite k (F.obj X)] in
/-- The counit of the coend evaluates the functional on the vector. -/
noncomputable def coendCounit : CoendCoalgebra F →ₗ[k] k :=
  coendLift F (fun _ => LinearMap.id) fun _ _ _ _ _ => rfl

theorem coendComul_coendMk (X : C) (ξ : Module.Dual k (F.obj X)) (v : F.obj X) :
    coendComul F (coendMk F X (ξ ⊗ₜ v)) =
      (coendCoeff F X ξ).rTensor _ (coendCoact F X v) := by
  rw [coendComul, coendLift_coendMk]
  rfl

omit [∀ X, Module.Finite k (F.obj X)] in
theorem coendCounit_coendMk (X : C) (ξ : Module.Dual k (F.obj X)) (v : F.obj X) :
    coendCounit F (coendMk F X (ξ ⊗ₜ v)) = ξ v := by
  rw [coendCounit, coendLift_coendMk]
  rfl

omit [Category.{v} C] [∀ X, Module.Finite k (F.obj X)] in
/-- Moving a functional through the associator. -/
theorem lid_rTensor_assoc {V A B : Type*} [AddCommGroup V] [Module k V] [AddCommGroup A]
    [Module k A] [AddCommGroup B] [Module k B] (ξ : Module.Dual k V) (g : V →ₗ[k] V ⊗[k] A)
    (z : V ⊗[k] B) :
    TensorProduct.lid k _ (ξ.rTensor _ (TensorProduct.assoc k V A B (g.rTensor B z))) =
      ((TensorProduct.lid k A).toLinearMap ∘ₗ ξ.rTensor A ∘ₗ g).rTensor B z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x b =>
    simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe]
    induction g x using TensorProduct.induction_on with
    | zero => simp
    | tmul y a => simp [TensorProduct.smul_tmul']
    | add p q hp hq => simp only [TensorProduct.add_tmul, map_add, hp, hq]
  | add p q hp hq => simp only [map_add, hp, hq]

omit [Category.{v} C] [∀ X, Module.Finite k (F.obj X)] in
/-- Moving a functional past a map on the second factor. -/
theorem lid_rTensor_lTensor {V A B : Type*} [AddCommGroup V] [Module k V] [AddCommGroup A]
    [Module k A] [AddCommGroup B] [Module k B] (ξ : Module.Dual k V) (g : A →ₗ[k] B)
    (z : V ⊗[k] A) :
    TensorProduct.lid k B (ξ.rTensor B (g.lTensor V z)) =
      g (TensorProduct.lid k A (ξ.rTensor A z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x a => simp
  | add p q hp hq => simp only [map_add, hp, hq]

/-- The coaction is coassociative. -/
theorem coendCoact_coassoc (X : C) (v : F.obj X) :
    TensorProduct.assoc k _ _ _ ((coendCoact F X).rTensor _ (coendCoact F X v)) =
      (coendComul F).lTensor _ (coendCoact F X v) := by
  refine tensor_ext_of_dual fun ξ => ?_
  rw [lid_rTensor_assoc, lid_rTensor_lTensor, lid_rTensor_coendCoact, coendComul_coendMk]
  have h : (TensorProduct.lid k (CoendCoalgebra F)).toLinearMap ∘ₗ ξ.rTensor _ ∘ₗ coendCoact F X =
      coendCoeff F X ξ :=
    LinearMap.ext fun x => lid_rTensor_coendCoact F X ξ x
  rw [h]

/-- The coaction is counital. -/
theorem coendCoact_counit (X : C) (v : F.obj X) :
    (coendCounit F).lTensor _ (coendCoact F X v) = v ⊗ₜ (1 : k) := by
  refine tensor_ext_of_dual fun ξ => ?_
  rw [lid_rTensor_lTensor, lid_rTensor_coendCoact, coendCounit_coendMk, LinearMap.rTensor_tmul,
    TensorProduct.lid_tmul, smul_eq_mul, mul_one]

omit [Category.{v} C] [∀ X, Module.Finite k (F.obj X)] in
/-- A map on the first factor commutes with the associator. -/
theorem assoc_comp_rTensor {V A B E : Type*} [AddCommGroup V] [Module k V] [AddCommGroup A]
    [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup E] [Module k E]
    (f : V →ₗ[k] E) (g : V →ₗ[k] V ⊗[k] A) (z : V ⊗[k] B) :
    TensorProduct.assoc k E A B ((f.rTensor A ∘ₗ g).rTensor B z) =
      f.rTensor (A ⊗[k] B) (TensorProduct.assoc k V A B (g.rTensor B z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x b =>
    simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply]
    induction g x using TensorProduct.induction_on with
    | zero => simp
    | tmul y a => simp
    | add p q hp hq => simp only [TensorProduct.add_tmul, map_add, hp, hq]
  | add p q hp hq => simp only [map_add, hp, hq]

/-- The coend of a functor to finite-dimensional vector spaces is a coalgebra. -/
noncomputable instance : Coalgebra k (CoendCoalgebra F) where
  comul := coendComul F
  counit := coendCounit F
  coassoc := coend_linearMap_ext fun X ξ v => by
    have h₁ : coendComul F ∘ₗ coendCoeff F X ξ =
        (coendCoeff F X ξ).rTensor _ ∘ₗ coendCoact F X :=
      LinearMap.ext fun x => coendComul_coendMk F X ξ x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, coendComul_coendMk,
      ← LinearMap.rTensor_comp_apply, h₁, assoc_comp_rTensor, coendCoact_coassoc]
    rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
      LinearMap.comp_apply]
  rTensor_counit_comp_comul := coend_linearMap_ext fun X ξ v => by
    have h₁ : coendCounit F ∘ₗ coendCoeff F X ξ = ξ :=
      LinearMap.ext fun x => coendCounit_coendMk F X ξ x
    simp only [LinearMap.comp_apply, coendComul_coendMk, ← LinearMap.rTensor_comp_apply, h₁,
      TensorProduct.mk_apply]
    rw [← lid_rTensor_coendCoact F X ξ v, ← TensorProduct.lid_symm_apply,
      LinearEquiv.symm_apply_apply]
  lTensor_counit_comp_comul := coend_linearMap_ext fun X ξ v => by
    simp only [LinearMap.comp_apply, coendComul_coendMk, LinearMap.flip_apply,
      TensorProduct.mk_apply]
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
      LinearMap.comp_apply, coendCoact_counit, LinearMap.rTensor_tmul, coendCoeff_apply]

/-- `F X` with its coaction, as a comodule over the coend. -/
noncomputable def comoduleObj (X : C) : FDComod k (CoendCoalgebra F) where
  carrier := F.obj X
  coact := coendCoact F X
  coassoc := LinearMap.ext (coendCoact_coassoc F X)
  counit := LinearMap.ext (coendCoact_counit F X)

/-- The functor from the source of `F` to the comodules over its coend. -/
noncomputable def toComodule : C ⥤ FDComod k (CoendCoalgebra F) where
  obj := comoduleObj F
  map f := FDComod.ofHom (M := comoduleObj F _) (N := comoduleObj F _) (F.map f).hom
    (LinearMap.ext (coendCoact_map F f))
  map_id X := FDComod.hom_ext (congrArg ModuleCat.Hom.hom (F.map_id X))
  map_comp f g := FDComod.hom_ext (congrArg ModuleCat.Hom.hom (F.map_comp f g))

end CategoryTheory.FibreFunctor
