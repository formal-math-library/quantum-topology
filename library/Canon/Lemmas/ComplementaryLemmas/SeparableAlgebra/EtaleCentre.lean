import Canon.Algebra.Central.Involution
import Canon.Lemmas.Frobenius.SeparableCenter
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.FieldTheory.JacobsonNoether
import Mathlib.RingTheory.Etale.Field

/-!
# Separable algebras over a field and their centres

An algebra over a field has a separability idempotent exactly if it is finite-dimensional and
semisimple and its centre is étale: `Frobenius.IsSeparableAlgebra` and `Algebra.IsSeparableAlgebra`
are the same notion.

If the centre of the semisimple algebra `A` is étale, then the central elements of its base change
to the separable closure are roots of polynomials that split. So the division algebras of this base
change have no other central elements than the scalars, and by the theorem of Jacobson and Noether
no other elements. The base change is a product of matrix algebras, and separability descends.

## Main results

* `ComplementaryLemmas.SeparableAlgebra.isSeparableAlgebra_iff_etale_center`: the two notions agree.
* `ComplementaryLemmas.SeparableAlgebra.isSeparableAlgebra_of_isSepClosed`: over a separably closed field
  it is enough that the central elements are roots of polynomials that split.
-/

open Polynomial
open scoped TensorProduct

namespace ComplementaryLemmas.SeparableAlgebra

/-- A commutative algebra over a field with a separability idempotent is étale. -/
theorem etale_of_isSeparableAlgebra {k C : Type*} [Field k] [CommRing C] [Algebra k C]
    (h : Frobenius.IsSeparableAlgebra k C) : Algebra.Etale k C := by
  have : Module.Finite k C := h.finite_of_projective
  have : Algebra.FormallyUnramified k C := by
    obtain ⟨e, he, he'⟩ := h
    refine Algebra.FormallyUnramified.iff_exists_tensorProduct.2 ⟨e, fun s => ?_, he'⟩
    rw [sub_mul, sub_eq_zero, mul_comm _ e]
    exact (he s).symm
  exact ⟨.of_formallyUnramified_of_field k C,
    Algebra.FinitePresentation.of_finiteType.1 inferInstance⟩

section Splits

variable {K : Type*} [Field K]

/-- An element of a finite étale algebra over a separably closed field is a root of a polynomial
that splits. -/
theorem exists_aeval_eq_zero {C : Type*} [IsSepClosed K] [CommRing C] [Algebra K C]
    [Module.Finite K C] [Algebra.Etale K C] (x : C) :
    ∃ p : K[X], p ≠ 0 ∧ p.Splits ∧ aeval x p = 0 := by
  have : IsArtinianRing C := .of_finite K C
  have := Fintype.ofFinite (PrimeSpectrum C)
  let e := Algebra.FormallyEtale.equivPiOfIsSepClosed K C
  refine ⟨∏ q, (X - Polynomial.C (e x q)), Finset.prod_ne_zero_iff.2 fun q _ => X_sub_C_ne_zero _,
    Splits.prod fun q _ => Splits.X_sub_C _, e.injective (funext fun q => ?_)⟩
  refine (aeval_algHom_apply ((Pi.evalAlgHom K (fun _ => K) q).comp e.toAlgHom) x _).symm.trans ?_
  rw [map_prod, map_zero]
  refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
  rw [map_sub, aeval_X, aeval_C]
  exact sub_self _

/-- An element of a division algebra is a scalar if its minimal polynomial splits. -/
theorem mem_bot_of_splits {D : Type*} [DivisionRing D] [Algebra K D] {x : D} (hx : IsIntegral K x)
    (h : (minpoly K x).Splits) : x ∈ (⊥ : Subalgebra K D) :=
  Algebra.mem_bot.2 (minpoly.mem_range_of_degree_eq_one K x
    (h.degree_eq_one_of_irreducible (minpoly.irreducible hx)))

/-- A finite-dimensional division algebra over a separably closed field consists of scalars if its
centre does. -/
theorem bot_eq_top_of_isCentral (D : Type*) [IsSepClosed K] [DivisionRing D] [Algebra K D]
    [Module.Finite K D] [Algebra.IsCentral K D] : (⊥ : Subalgebra K D) = ⊤ := by
  by_contra h
  obtain ⟨x, hx, hs⟩ := JacobsonNoether.exists_separable_and_not_isCentral' h
  exact hx (mem_bot_of_splits (.of_finite K x) (IsSepClosed.splits_of_separable _ hs))

/-- A finite-dimensional semisimple algebra over a separably closed field is separable if its
central elements are roots of polynomials that split. -/
theorem isSeparableAlgebra_of_isSepClosed {B : Type*} [IsSepClosed K] [Ring B] [Algebra K B]
    [Module.Finite K B] [IsSemisimpleRing B]
    (h : ∀ b ∈ Subalgebra.center K B, ∃ p : K[X], p ≠ 0 ∧ p.Splits ∧ aeval b p = 0) :
    Frobenius.IsSeparableAlgebra K B := by
  obtain ⟨n, D, d, _, _, _, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite K B
  refine .of_algEquiv e.symm (.pi fun i => ?_)
  have : NeZero (d i) := hd i
  have : Algebra.IsCentral K (D i) := by
    refine ⟨fun z hz => ?_⟩
    have hb : e.symm (Pi.single i (Matrix.scalar (Fin (d i)) z)) ∈ Subalgebra.center K B := by
      refine Subalgebra.mem_center_iff.2 fun y => e.injective (funext fun j => ?_)
      rw [map_mul, map_mul, e.apply_symm_apply]
      obtain rfl | hj := eq_or_ne j i
      · rw [Pi.mul_apply, Pi.mul_apply, Pi.single_eq_same]
        exact (Matrix.scalar_commute z
          (fun w => (Subalgebra.mem_center_iff.1 hz w).symm) _).eq.symm
      · rw [Pi.mul_apply, Pi.mul_apply, Pi.single_eq_of_ne hj, mul_zero, zero_mul]
    obtain ⟨p, hp, hp', h0⟩ := h _ hb
    have h1 := (aeval_algHom_apply ((Pi.evalAlgHom K _ i).comp e.toAlgHom) _ p).trans
      ((congrArg _ h0).trans (map_zero _))
    have h2 : Matrix.scalarAlgHom (Fin (d i)) K (aeval z p) =
        Matrix.scalarAlgHom (Fin (d i)) K 0 := by
      rw [← aeval_algHom_apply, map_zero, ← h1]
      exact congrArg (fun b => aeval b p)
        ((congrFun (e.apply_symm_apply _) i).trans (Pi.single_eq_same _ _)).symm
    exact mem_bot_of_splits (.of_finite K z)
      (hp'.of_dvd hp (minpoly.dvd K z (Matrix.scalar_inj.1 h2)))
  refine .of_algEquiv (AlgEquiv.ofBijective (Algebra.ofId K (D i))
    ⟨(algebraMap K (D i)).injective, fun x =>
      Algebra.mem_bot.1 ((bot_eq_top_of_isCentral (D i)).ge trivial)⟩).mapMatrix
    ⟨Frobenius.MatrixWitness.sepElement K (Fin (d i)) 0,
      Frobenius.MatrixWitness.sepElement_central 0, Frobenius.MatrixWitness.mul'_sepElement 0⟩

end Splits

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

/-- **Separable algebras over a field** are the finite-dimensional semisimple algebras with étale
centre. -/
theorem isSeparableAlgebra_iff_etale_center :
    Frobenius.IsSeparableAlgebra k A ↔ Algebra.IsSeparableAlgebra k A := by
  refine ⟨fun h => ⟨h.finite_of_projective, h.isSemisimpleRing,
    etale_of_isSeparableAlgebra h.center⟩, fun ⟨_, _, _⟩ => ?_⟩
  have := Frobenius.isSemisimpleRing_tensorProduct_of_isGalois k (SeparableClosure k) A
  obtain ⟨ρ, hρ⟩ := (Algebra.linearMap k (SeparableClosure k)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap k (SeparableClosure k)).injective)
  refine .of_baseChange ρ (by simpa using LinearMap.congr_fun hρ 1)
    (isSeparableAlgebra_of_isSepClosed fun b hb => ?_)
  have hb' : b ∈ Subalgebra.centralizer k ((Algebra.TensorProduct.includeRight :
      A →ₐ[k] SeparableClosure k ⊗[k] A).range : Set (SeparableClosure k ⊗[k] A)) :=
    fun y _ => Subalgebra.mem_center_iff.1 hb y
  rw [Subalgebra.centralizer_range_includeRight_eq_center_tensorProduct] at hb'
  obtain ⟨c, rfl⟩ := hb'
  obtain ⟨p, hp, hp', h0⟩ := exists_aeval_eq_zero (K := SeparableClosure k) c
  refine ⟨p, hp, hp', ?_⟩
  refine (aeval_algHom_apply (Algebra.TensorProduct.map (AlgHom.id (SeparableClosure k) _)
    (Subalgebra.center k A).val) c p).trans ?_
  rw [h0, map_zero]

end ComplementaryLemmas.SeparableAlgebra
