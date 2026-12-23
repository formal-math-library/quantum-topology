/-
Finite semisimple categories as the categories of modules over semisimple algebras.
-/
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.Lemmas.Checks.TensorCat.ModuleProduct
import Canon.Lemmas.DeligneProduct.Equivalences
import Canon.Lemmas.Morita.EilenbergWatts
import Canon.Lemmas.Semisimple.FiniteAbelian
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.Morita.Monoidal
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-!
# Semisimple algebras in the 2-category of finite semisimple categories

The finite-dimensional right modules over a finite-dimensional semisimple algebra form a finite
semisimple category, and every finite semisimple category is equivalent to one of these.  The linear
functors between two of them are the relative tensor products with bimodules.  If the algebra
`A ⊗ B` is semisimple, its modules are the Deligne product of those over `A` and over `B`, through
the tensor product of modules over the field.

## Main definitions

* `CategoryTheory.FinSemisimpleLinCat.modules A`: the right modules over `A`.
* `CategoryTheory.FinSemisimpleLinCat.tensorBimodule M`: the functor `N ↦ N ⊗_A M`.
* `CategoryTheory.FinSemisimpleLinCat.outerTensor A B`: the functor `(X, Y) ↦ X ⊗[k] Y`.

## Main results

* `CategoryTheory.FinSemisimpleLinCat.exists_equivalence_modules`: every finite semisimple category
  is the category of modules over a semisimple algebra.
* `CategoryTheory.FinSemisimpleLinCat.exists_iso_tensorBimodule`: every linear functor between two
  of these is the tensor product with a bimodule.
* `CategoryTheory.FinSemisimpleLinCat.isKaroubiDeligneProduct_outerTensor`: the product.
* `CategoryTheory.FinSemisimpleLinCat.outerTensorIso`: the product of bimodules.
-/

noncomputable section

universe u

open Morita Morita.FinAlg MulOpposite TensorProduct

namespace TensorCat.FiniteModules

open CategoryTheory ModuleCat

variable {R S : Type u} [Ring R] [Ring S]

/-- Restriction of scalars along an isomorphism of rings, on finitely generated modules. -/
def restrictEquivalence (φ : R ≃+* S) : FGModuleCat.{u} S ≌ FGModuleCat.{u} R :=
  have : (ModuleCat.isFG.{u} R).IsClosedUnderIsomorphisms :=
    ⟨fun {X _} i (_ : Module.Finite _ X) => Module.Finite.equiv i.toLinearEquiv⟩
  have : RingHomSurjective φ.toRingHom := ⟨φ.surjective⟩
  (restrictScalarsEquivalenceOfRingEquiv.{u} φ).congrFullSubcategory
    (funext fun M => propext (LinearMap.finite_iff_of_bijective (σ := φ.toRingHom)
      (M := (restrictScalars φ.toRingHom).obj M) (P := M)
      { toFun := fun x => x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      Function.bijective_id))

end TensorCat.FiniteModules

namespace CategoryTheory.FinSemisimpleLinCat

open TensorCat.FiniteModules

variable {k : Type u} [Field k]

/-- The category of finite-dimensional right modules over a finite-dimensional semisimple algebra,
as an object of the 2-category of finite semisimple categories. -/
def modules (A : FinAlg k) [IsSemisimpleRing A.toAlg2.carrier] :
    FinSemisimpleLinCat.{u, u, u + 1} k where
  carrier := RightMod A
  homFinite := ⟨(isFiniteAbelian_rightMod A).finite_hom⟩
  finiteSemisimple := by
    have := isEquivalence_fromModuleFunctor A
    have : TensorCat.IsSemisimple (FGModuleCat.{u} (A.toAlg2.carrier)ᵐᵒᵖ) :=
      isSemisimple_iff_isSemisimpleRing.2 inferInstance
    exact isFiniteSemisimpleCategory_iff_isFiniteAbelian_and_isSemisimple.2
      ⟨isFiniteAbelian_rightMod A, TensorCat.IsSemisimple.of_isEquivalence (fromModuleFunctor A)⟩

section FromModules

variable {A : FinAlg k} {R : Type u} [Ring R] [Algebra k R] (φ : (A.toAlg2.carrier)ᵐᵒᵖ ≃ₐ[k] R)

/-- The finitely generated left modules over an algebra isomorphic to the opposite of `A`, as right
modules over `A`. -/
def ofLeftModules : FGModuleCat.{u} R ⥤ RightMod A :=
  (restrictEquivalence φ.toRingEquiv).functor ⋙ fromModuleFunctor A

instance isEquivalence_ofLeftModules : (ofLeftModules φ).IsEquivalence :=
  have := isEquivalence_fromModuleFunctor A
  inferInstanceAs ((restrictEquivalence φ.toRingEquiv).functor ⋙ fromModuleFunctor A).IsEquivalence

instance additive_ofLeftModules : (ofLeftModules φ).Additive :=
  ⟨fun {_ _ _ _} => ObjectProperty.hom_ext _ (BimoduleCat.Hom.ext (LinearMap.ext fun _ => rfl))⟩

instance linear_ofLeftModules : (ofLeftModules φ).Linear k :=
  ⟨fun {_ _} f c => ObjectProperty.hom_ext _ (BimoduleCat.Hom.ext (LinearMap.ext fun x =>
    (congrArg (· • f.hom.hom x) (φ.commutes c).symm :)))⟩

end FromModules

/-- **Every finite semisimple category is the category of finite-dimensional modules over a
finite-dimensional semisimple algebra**, up to a linear equivalence. -/
theorem exists_equivalence_modules (C : FinSemisimpleLinCat.{u, u, u + 1} k) :
    ∃ (A : FinAlg k) (_ : IsSemisimpleRing A.toAlg2.carrier) (F : C ⟶ modules A),
      F.functor.IsEquivalence := by
  obtain ⟨_, _⟩ := isFiniteSemisimpleCategory_iff_isFiniteAbelian_and_isSemisimple.1
    C.finiteSemisimple
  obtain ⟨R, _, _, _, e, _, _⟩ :=
    TensorCat.IsFiniteAbelian.exists_equivalence_fgModuleCat k C.carrier
  have : IsNoetherianRing R := IsNoetherianRing.of_finite k R
  have hR : IsSemisimpleRing R :=
    isSemisimple_iff_isSemisimpleRing.1 (TensorCat.IsSemisimple.of_isEquivalence e.functor)
  let F : C.carrier ⥤ RightMod ⟨Alg2.of k Rᵐᵒᵖ⟩ :=
    e.functor ⋙ ofLeftModules (AlgEquiv.opOp k R).symm
  exact ⟨⟨Alg2.of k Rᵐᵒᵖ⟩, inferInstanceAs (IsSemisimpleRing Rᵐᵒᵖ),
    { functor := F
      additive := inferInstanceAs F.Additive
      linear := inferInstanceAs (F.Linear k) }, inferInstanceAs F.IsEquivalence⟩

section Bimodules

variable {A B : FinAlg k} [IsSemisimpleRing A.toAlg2.carrier] [IsSemisimpleRing B.toAlg2.carrier]

/-- The relative tensor product `N ↦ N ⊗_A M` with a finite-dimensional bimodule `M`, as a
1-morphism of finite semisimple categories. -/
def tensorBimodule (M : A ⟶ B) : modules A ⟶ modules B where
  functor := postcomp M
  additive := additive_postcomp M
  linear := linear_postcomp M

/-- Every linear functor between the modules over two semisimple algebras is the relative tensor
product with a bimodule. -/
theorem exists_iso_tensorBimodule (F : modules A ⟶ modules B) :
    ∃ M : A ⟶ B, Nonempty (tensorBimodule M ≅ F) := by
  obtain ⟨_, _⟩ := isFiniteSemisimpleCategory_iff_isFiniteAbelian_and_isSemisimple.1
    (modules A).finiteSemisimple
  obtain ⟨_, _⟩ := isFiniteSemisimpleCategory_iff_isFiniteAbelian_and_isSemisimple.1
    (modules B).finiteSemisimple
  obtain ⟨M, ⟨e⟩⟩ := exists_iso_postcomp (A := A) (B := B) F.functor ⟨F.additive, F.linear,
    TensorCat.preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k F.functor⟩
  exact ⟨M, ⟨Hom.isoMk e⟩⟩

end Bimodules

section Product

/-- The tensor product over the field of two finite-dimensional algebras. -/
abbrev tensorAlgebra (A B : FinAlg k) : FinAlg k :=
  ⟨Alg2.tensorObj A.toAlg2 B.toAlg2⟩

/-- The tensor product over the field `(X, Y) ↦ X ⊗[k] Y` of right modules over two algebras, with
values in the right modules over the tensor product of the algebras. -/
def outerTensor (A B : FinAlg k) : RightMod A × RightMod B ⥤ RightMod (tensorAlgebra A B) where
  obj p := ⟨BimoduleCat.of
    { lsmul := Algebra.lsmul k k (p.1.obj.carrier ⊗[k] p.2.obj.carrier)
      rsmul := (p.1.obj.str.extTensor p.2.obj.str).rsmul
      lsmul_rsmul := fun c _ _ => (map_smul _ c _).symm }, by
    have h₁ : Module.Finite k p.1.obj.carrier := p.1.property
    have h₂ : Module.Finite k p.2.obj.carrier := p.2.property
    exact Module.Finite.tensorProduct k _ _⟩
  map f := ObjectProperty.homMk (BimoduleCat.Hom.mk'
    (TensorProduct.map f.1.hom.toLinearMap f.2.hom.toLinearMap)
    ⟨fun c x => map_smul _ c x, (Bimodule.extTensor_map_isHom f.1.hom.2 f.2.hom.2).2⟩)
  map_id _ := ObjectProperty.hom_ext _ (BimoduleCat.Hom.ext (TensorProduct.ext' fun _ _ => rfl))
  map_comp _ _ := ObjectProperty.hom_ext _ (BimoduleCat.Hom.ext (TensorProduct.ext' fun _ _ => rfl))

section Bimodules

variable {A B A' B' : FinAlg k}

/-- The tensor product over the field of two finite-dimensional bimodules. -/
abbrev outerTensorBimodule (M : A ⟶ A') (N : B ⟶ B') : tensorAlgebra A B ⟶ tensorAlgebra A' B' :=
  ⟨Alg2.tensorHom M.obj N.obj, by
    have h₁ : Module.Finite k M.obj.carrier := M.property
    have h₂ : Module.Finite k N.obj.carrier := N.property
    exact Module.Finite.tensorProduct k _ _⟩

/-- The relative tensor products with two bimodules `M` and `N` become that with `M ⊗[k] N` on
tensor products over the field: `(X ⊗_A M) ⊗[k] (Y ⊗_B N) ≅ (X ⊗[k] Y) ⊗_{A ⊗ B} (M ⊗[k] N)`. -/
def outerTensorIso (M : A ⟶ A') (N : B ⟶ B') :
    (postcomp M).prod (postcomp N) ⋙ outerTensor A' B' ≅
      outerTensor A B ⋙ postcomp (outerTensorBimodule M N) :=
  NatIso.ofComponents (fun p => ObjectProperty.isoMk _ (BimoduleCat.isoMk
    (Bimodule.Tensor.tensorComm p.1.obj.str p.2.obj.str M.obj.str N.obj.str).symm
    ⟨fun c z => (map_smul _ c z).trans (lsmul_unit _ c _).symm,
      (Bimodule.Tensor.tensorComm_isHom p.1.obj.str p.2.obj.str M.obj.str N.obj.str).symm.2⟩))
    fun f => ObjectProperty.hom_ext _ (BimoduleCat.Hom.ext (by
      have h := Alg2.tensorHom₂_whiskerRight f.1.hom M.obj f.2.hom N.obj
      rw [← Category.assoc, Iso.eq_comp_inv] at h
      exact (congrArg BimoduleCat.Hom.toLinearMap h :)))

end Bimodules

variable (A B : FinAlg k)

open ModuleCat in
/-- The tensor product of a module over the opposite of `A` and one over the opposite of `B` is a
module over the opposite of `A ⊗ B`. -/
def outerTensorEquiv (X : FGModuleCat.{u} A.toAlg2.carrierᵐᵒᵖ)
    (Y : FGModuleCat.{u} B.toAlg2.carrierᵐᵒᵖ) :
    ((fromModuleFunctor A).obj X).obj.carrier ⊗[k] ((fromModuleFunctor B).obj Y).obj.carrier ≃ₗ[k]
      ((ofLeftModules (A := tensorAlgebra A B) (Algebra.TensorProduct.opAlgEquiv k k
        A.toAlg2.carrier B.toAlg2.carrier).symm).obj
          (TensorCat.FiniteModules.tensorObj k X Y)).obj.carrier where
  toFun := fun x => x
  invFun := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl
  map_smul' := fun c x => by
    let φ := (Algebra.TensorProduct.opAlgEquiv k k A.toAlg2.carrier B.toAlg2.carrier).symm
    let t := tensorAction k (A := A.toAlg2.carrierᵐᵒᵖ) (B := B.toAlg2.carrierᵐᵒᵖ) X Y
    have h : t (φ (algebraMap k _ c)) x = c • x := by
      rw [φ.commutes, t.commutes]
      rfl
    exact h.symm

/-- The tensor product of right modules is that of left modules over the opposite algebras. -/
def outerTensorComparison :
    (fromModuleFunctor A).prod (fromModuleFunctor B) ⋙ outerTensor A B ≅
      Functor.uncurry.obj (tensorFunctor k (A := A.toAlg2.carrierᵐᵒᵖ) (B := B.toAlg2.carrierᵐᵒᵖ)) ⋙
        ofLeftModules (A := tensorAlgebra A B)
          (Algebra.TensorProduct.opAlgEquiv k k A.toAlg2.carrier B.toAlg2.carrier).symm :=
  NatIso.ofComponents (fun p => ObjectProperty.isoMk _ (BimoduleCat.isoMk
    (outerTensorEquiv A B p.1 p.2)
    ⟨fun c x => ((outerTensorEquiv A B p.1 p.2).map_smul c x).trans (lsmul_unit _ c _).symm,
      fun _ _ => rfl⟩))
    fun _ => ObjectProperty.hom_ext _ (BimoduleCat.Hom.ext (TensorProduct.ext' fun _ _ => rfl))

/-- For algebras with semisimple tensor product, the tensor product over the field exhibits the
modules over `A ⊗ B` as the idempotent complete Deligne product of those over `A` and over `B`. -/
theorem isKaroubiDeligneProduct_outerTensor [IsSemisimpleRing (tensorAlgebra A B).toAlg2.carrier] :
    TensorCat.IsKaroubiDeligneProduct k (outerTensor A B) := by
  have hadd : ∀ A : FinAlg k, (fromModuleFunctor A).Additive := fun A => ⟨fun {_ _ _ _} =>
    ObjectProperty.hom_ext _ (BimoduleCat.Hom.ext (LinearMap.ext fun _ => rfl))⟩
  have hlin : ∀ A : FinAlg k, (fromModuleFunctor A).Linear k := fun A => ⟨fun {_ _} _ _ =>
    ObjectProperty.hom_ext _ (BimoduleCat.Hom.ext (LinearMap.ext fun _ => rfl))⟩
  have hA := isEquivalence_fromModuleFunctor A
  have hB := isEquivalence_fromModuleFunctor B
  have h₁ : Limits.HasFiniteBiproducts (RightMod (tensorAlgebra A B)) :=
    (modules (tensorAlgebra A B)).finiteSemisimple.toHasFiniteBiproducts
  have h₂ : IsIdempotentComplete (RightMod (tensorAlgebra A B)) :=
    (modules (tensorAlgebra A B)).finiteSemisimple.toIsIdempotentComplete
  have h₃ : IsSemisimpleRing (A.toAlg2.carrierᵐᵒᵖ ⊗[k] B.toAlg2.carrierᵐᵒᵖ) :=
    (Algebra.TensorProduct.opAlgEquiv k k A.toAlg2.carrier
      B.toAlg2.carrier).symm.toRingEquiv.isSemisimpleRing
  have h := Checks.ModuleProduct.isKaroubiDeligneProduct_tensorFunctor k
    (A := A.toAlg2.carrierᵐᵒᵖ) (B := B.toAlg2.carrierᵐᵒᵖ)
  exact h.of_equivalences (fromModuleFunctor A) (fromModuleFunctor B)
    (ofLeftModules (A := tensorAlgebra A B)
      (Algebra.TensorProduct.opAlgEquiv k k A.toAlg2.carrier B.toAlg2.carrier).symm)
    (outerTensorComparison A B)

end Product

end CategoryTheory.FinSemisimpleLinCat

end
