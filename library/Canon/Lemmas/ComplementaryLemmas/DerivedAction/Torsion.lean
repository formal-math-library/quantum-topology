/-
The torsion submodule as a functor.
-/
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The torsion functor

For an algebra `A` over `k`, the torsion elements of `A`-modules are an additive functor to
`k`-modules.  Over the functions of the multiplicative group it kills the free module of rank one
and keeps the functions at the unit.  So it is not exact.

## Main definitions

* `ComplementaryLemmas.DerivedAction.torsionFunctor`: the torsion elements, as a `k`-module.

## Main results

* `ComplementaryLemmas.DerivedAction.isZero_torsionFunctor_laurent`: it kills `k[T;T⁻¹]`.
* `ComplementaryLemmas.DerivedAction.torsionFunctorUnitIso`: it keeps the module `k` with `T` acting
  by `1`.
-/

noncomputable section

universe u v w

open CategoryTheory Limits LaurentPolynomial

namespace ComplementaryLemmas.DerivedAction

variable (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A]

/-- **The torsion elements** of `A`-modules, as a functor to `k`-modules. -/
def torsionFunctor : ModuleCat.{w} A ⥤ ModuleCat.{w} k where
  obj M := (ModuleCat.restrictScalars (algebraMap k A)).obj (ModuleCat.of A (Submodule.torsion A M))
  map f := (ModuleCat.restrictScalars (algebraMap k A)).map (ModuleCat.ofHom
    (f.hom.restrict fun x hx => by
      obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).1 hx
      exact (Submodule.mem_torsion_iff _).2 ⟨a, (f.hom.map_smul_of_tower a x).symm.trans (by rw [ha, map_zero])⟩))

instance : (torsionFunctor.{u, v, w} k A).Additive where

variable {A}

/-- The functor kills torsion-free modules. -/
theorem isZero_torsionFunctor_obj [IsDomain A] (M : ModuleCat.{w} A) [h : Module.IsTorsionFree A M] :
    IsZero ((torsionFunctor k A).obj M) :=
  have : Subsingleton (Submodule.torsion A M) :=
    (Submodule.subsingleton_iff_eq_bot).2 (Submodule.isTorsionFree_iff_torsion_eq_bot.1 h)
  (ModuleCat.restrictScalars (algebraMap k A)).map_isZero
    (ModuleCat.isZero_of_subsingleton (ModuleCat.of A (Submodule.torsion A M)))

/-- The functor keeps torsion modules. -/
def torsionFunctorObjIso {M : ModuleCat.{w} A} (h : Module.IsTorsion A M) :
    (torsionFunctor k A).obj M ≅ (ModuleCat.restrictScalars (algebraMap k A)).obj M :=
  (ModuleCat.restrictScalars (algebraMap k A)).mapIso (LinearEquiv.toModuleIso
    (LinearEquiv.ofTop (Submodule.torsion A M) ((Submodule.isTorsion'_iff_torsion'_eq_top _).1 h)))

/-- The quotient of a domain by an ideal other than zero is torsion. -/
theorem isTorsion_quotient [IsDomain A] {I : Ideal A} (hI : I ≠ ⊥) : Module.IsTorsion A (A ⧸ I) := by
  obtain ⟨a, ha, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  refine fun {x} => ⟨⟨a, mem_nonZeroDivisors_of_ne_zero h0⟩, ?_⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq_zero_iff_mem.2 (I.mul_mem_right b ha)

section Laurent

variable (k : Type u) [Field k]

/-- **The functor kills the functions on the multiplicative group.** -/
theorem isZero_torsionFunctor_laurent :
    IsZero ((torsionFunctor k k[T;T⁻¹]).obj (ModuleCat.of k[T;T⁻¹] k[T;T⁻¹])) :=
  isZero_torsionFunctor_obj k _

/-- The augmentation ideal is not zero: it contains `T - 1`. -/
theorem ker_counit_ne_bot : RingHom.ker (Bialgebra.counitAlgHom k k[T;T⁻¹]) ≠ ⊥ := by
  intro h
  have h1 : (T 1 - 1 : k[T;T⁻¹]) ∈ RingHom.ker (Bialgebra.counitAlgHom k k[T;T⁻¹]) := by
    simp [RingHom.mem_ker]
  rw [h, Ideal.mem_bot, sub_eq_zero, ← T_zero] at h1
  exact one_ne_zero (AddMonoidAlgebra.single_left_injective (one_ne_zero (α := k)) h1)

/-- The functions at the unit are the module `k`. -/
def unitEquiv : (ModuleCat.restrictScalars (algebraMap k k[T;T⁻¹])).obj (ModuleCat.of k[T;T⁻¹]
    (k[T;T⁻¹] ⧸ RingHom.ker (Bialgebra.counitAlgHom k k[T;T⁻¹]))) ≃ₗ[k] k :=
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := Bialgebra.counitAlgHom k k[T;T⁻¹])
    fun r => ⟨algebraMap k _ r, by simp⟩
  { toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_add' := e.map_add
    map_smul' := fun c x => (congrArg e (algebraMap_smul k[T;T⁻¹] c
      (show k[T;T⁻¹] ⧸ RingHom.ker (Bialgebra.counitAlgHom k k[T;T⁻¹]) from x))).trans
        (e.toLinearMap.map_smul c x) }

/-- **The functor keeps the functions at the unit**: the module `k` with `T` acting by `1`, written
as the quotient of `k[T;T⁻¹]` by the augmentation ideal. -/
def torsionFunctorUnitIso : (torsionFunctor k k[T;T⁻¹]).obj (ModuleCat.of k[T;T⁻¹]
    (k[T;T⁻¹] ⧸ RingHom.ker (Bialgebra.counitAlgHom k k[T;T⁻¹]))) ≅ ModuleCat.of k k :=
  torsionFunctorObjIso k (isTorsion_quotient (ker_counit_ne_bot k)) ≪≫ (unitEquiv k).toModuleIso

end Laurent

end ComplementaryLemmas.DerivedAction
