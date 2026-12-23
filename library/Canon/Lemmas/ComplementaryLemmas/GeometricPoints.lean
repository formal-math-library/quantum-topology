import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Lifting geometric points

Let `B` be an `A`-algebra of finite type and `z` a point of `Spec A` in an algebraically closed
field.  If some prime of `B` lies over the image of `z`, then `z` lifts to a point of `Spec B` in
this field.

## Main result

* `ComplementaryLemmas.exists_lift_of_mem_range_comap`
-/

open TensorProduct

namespace ComplementaryLemmas

variable {A B k : Type*} [CommRing A] [CommRing B] [Field k]

/-- The fibre of `B` over a point `z` is not zero if a prime of `B` lies over the kernel of `z`. -/
theorem nontrivial_tensorProduct_of_mem_range_comap [Algebra A B] [Algebra A k]
    (h : (⟨RingHom.ker (algebraMap A k), RingHom.ker_isPrime _⟩ : PrimeSpectrum A) ∈
      Set.range (PrimeSpectrum.comap (algebraMap A B))) : Nontrivial (k ⊗[A] B) := by
  have hp : (RingHom.ker (algebraMap A k)).IsPrime := RingHom.ker_isPrime _
  let g : (RingHom.ker (algebraMap A k)).ResidueField →+* k :=
    Ideal.ResidueField.lift _ (algebraMap A k) le_rfl
      fun x hx => isUnit_iff_ne_zero.2 fun h0 => hx (RingHom.mem_ker.2 h0)
  have : Nontrivial ((RingHom.ker (algebraMap A k)).ResidueField ⊗[A] B) :=
    (PrimeSpectrum.nontrivial_iff_mem_rangeComap (S := B) ⟨_, hp⟩).2 h
  let _ := g.toAlgebra
  have : IsScalarTower A (RingHom.ker (algebraMap A k)).ResidueField k :=
    IsScalarTower.of_algebraMap_eq fun a => (Ideal.ResidueField.lift_algebraMap _ _ _ _ _).symm
  exact (Algebra.TensorProduct.cancelBaseChange A (RingHom.ker (algebraMap A k)).ResidueField k k
    B).symm.toEquiv.nontrivial

/-- A geometric point lifts along an algebra of finite type as soon as its image does. -/
theorem exists_lift_of_mem_range_comap [IsAlgClosed k] {f : A →+* B} (hf : f.FiniteType)
    (z : A →+* k) (h : (⟨RingHom.ker z, RingHom.ker_isPrime _⟩ : PrimeSpectrum A) ∈
      Set.range (PrimeSpectrum.comap f)) : ∃ w : B →+* k, w.comp f = z := by
  algebraize [f]
  let _ := z.toAlgebra
  have : Nontrivial (k ⊗[A] B) := nontrivial_tensorProduct_of_mem_range_comap h
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (k ⊗[A] B)
  let _ := Ideal.Quotient.field m
  have : Algebra.FiniteType k ((k ⊗[A] B) ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m) Ideal.Quotient.mk_surjective
  have := finite_of_finite_type_of_isJacobsonRing k ((k ⊗[A] B) ⧸ m)
  let e : k ≃ₐ[k] (k ⊗[A] B) ⧸ m := AlgEquiv.ofBijective (Algebra.ofId _ _)
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := (k ⊗[A] B) ⧸ m))
  refine ⟨((e.symm : (k ⊗[A] B) ⧸ m →ₐ[k] k).restrictScalars A).toRingHom.comp
    (((Ideal.Quotient.mkₐ k m).restrictScalars A).comp
      (Algebra.TensorProduct.includeRight : B →ₐ[A] k ⊗[A] B)).toRingHom, RingHom.ext fun a => ?_⟩
  exact (((e.symm : (k ⊗[A] B) ⧸ m →ₐ[k] k).restrictScalars A).comp
    (((Ideal.Quotient.mkₐ k m).restrictScalars A).comp
      (Algebra.TensorProduct.includeRight : B →ₐ[A] k ⊗[A] B))).commutes a

end ComplementaryLemmas
