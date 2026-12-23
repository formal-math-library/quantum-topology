/-
Irreducible components of an affine algebraic set and minimal primes of its algebra of functions.
-/
import Canon.Lemmas.AlgebraicSet.Nullstellensatz

/-!
# Irreducible components and minimal primes

Let `V` be a set with an algebra `A` of regular functions over an algebraically closed field that
is finitely generated and whose homomorphisms to the field are evaluations at points of `V`.  The
irreducible components of `V` are the zero loci of the minimal prime ideals of `A`.

## Main statements

* `AlgebraicSet.vanishingIdeal_isPrime_of_isIrreducible`: the vanishing ideal of an irreducible
  subset is prime.
* `AlgebraicSet.irreducibleComponents_eq_image_minimalPrimes`: the components are the zero loci
  of the minimal primes, and a minimal prime is determined by its component.
-/

open Topology

namespace AlgebraicSet

variable {k : Type*} [Field k] {V : Type*} (A : Subalgebra k (V → k))

/-- The vanishing ideal of an irreducible subset of an algebraic set is prime. -/
theorem vanishingIdeal_isPrime_of_isIrreducible {Z : Set V}
    (hZ : @IsIrreducible V (zariskiTopology A) Z) : (vanishingIdeal A Z).IsPrime := by
  let _ := zariskiTopology A
  refine Ideal.isPrime_iff.2 ⟨fun h => ?_, fun {f g} hfg => ?_⟩
  · obtain ⟨x, hx⟩ := hZ.1
    have h1 : (1 : A) ∈ vanishingIdeal A Z := h ▸ Submodule.mem_top
    exact one_ne_zero (h1 x hx)
  · by_contra hcon
    push Not at hcon
    have hsub : Z ⊆ zeroLocus A {f} ∪ zeroLocus A {g} := fun x hx => by
      have := hfg x hx
      simp only [MulMemClass.coe_mul, Pi.mul_apply, mul_eq_zero] at this
      rcases this with h | h
      · exact Or.inl fun _ hf => hf ▸ h
      · exact Or.inr fun _ hg => hg ▸ h
    rcases (isPreirreducible_iff_isClosed_union_isClosed.1 hZ.2) _ _ (isClosed_zeroLocus A _)
      (isClosed_zeroLocus A _) hsub with h | h
    · exact hcon.1 fun x hx => h hx f rfl
    · exact hcon.2 fun x hx => h hx g rfl

variable [IsAlgClosed k] [Algebra.FiniteType k A]
  (hsurj : ∀ φ : A →ₐ[k] k, ∃ x : V, ∀ f : A, φ f = (f : V → k) x)
include hsurj

/-- A minimal prime ideal is the vanishing ideal of its zero locus. -/
theorem vanishingIdeal_zeroLocus_of_mem_minimalPrimes {P : Ideal A} (hP : P ∈ minimalPrimes A) :
    vanishingIdeal A (zeroLocus A (P : Set A)) = P := by
  rw [minimalPrimes_eq_minimals] at hP
  exact vanishingIdeal_zeroLocus_of_isRadical A hsurj hP.prop.isRadical

/-- **The irreducible components are the zero loci of the minimal primes.** -/
theorem irreducibleComponents_eq_image_minimalPrimes :
    irreducibleComponents A =
      (fun P : Ideal A => zeroLocus A (P : Set A)) '' minimalPrimes A := by
  let _ := zariskiTopology A
  rw [minimalPrimes_eq_minimals]
  ext C
  constructor
  · intro hC
    have hclosed : IsClosed C := isClosed_of_mem_irreducibleComponents C hC
    have hirr : IsIrreducible C := hC.1
    have hZ := zeroLocus_vanishingIdeal_of_isClosed A hclosed
    have hprime := vanishingIdeal_isPrime_of_isIrreducible A hirr
    refine ⟨vanishingIdeal A C, ⟨hprime, fun Q hQ hle => ?_⟩, hZ⟩
    have hsub : C ⊆ zeroLocus A (Q : Set A) := hZ.ge.trans (zeroLocus_anti A hle)
    have hQirr := @isIrreducible_zeroLocus_of_isPrime k _ V A _ _ hsurj Q hQ
    have heq : zeroLocus A (Q : Set A) ⊆ C := hC.2 hQirr hsub
    exact (vanishingIdeal_anti A heq).trans
      (vanishingIdeal_zeroLocus_of_isRadical A hsurj hQ.isRadical).le
  · rintro ⟨P, hP, rfl⟩
    refine ⟨@isIrreducible_zeroLocus_of_isPrime k _ V A _ _ hsurj P hP.prop, fun S hS hle => ?_⟩
    have hP' := vanishingIdeal_zeroLocus_of_isRadical A hsurj hP.prop.isRadical
    have hprime := vanishingIdeal_isPrime_of_isIrreducible A hS.closure
    have hle' : vanishingIdeal A (closure S) ≤ P :=
      (vanishingIdeal_anti A (hle.trans subset_closure)).trans hP'.le
    have heq : vanishingIdeal A (closure S) = P := le_antisymm hle' (hP.2 hprime hle')
    calc S ⊆ closure S := subset_closure
      _ = zeroLocus A (vanishingIdeal A (closure S) : Set A) :=
        (zeroLocus_vanishingIdeal_of_isClosed A isClosed_closure).symm
      _ = zeroLocus A (P : Set A) := by rw [heq]

/-- A minimal prime ideal is determined by its component. -/
theorem zeroLocus_injOn_minimalPrimes :
    Set.InjOn (fun P : Ideal A => zeroLocus A (P : Set A)) (minimalPrimes A) := fun P hP Q hQ h => by
  rw [← vanishingIdeal_zeroLocus_of_mem_minimalPrimes A hsurj hP,
    ← vanishingIdeal_zeroLocus_of_mem_minimalPrimes A hsurj hQ]
  exact congrArg (vanishingIdeal A) h

/-- There are as many irreducible components as minimal primes. -/
theorem ncard_irreducibleComponents :
    (irreducibleComponents A).ncard = (minimalPrimes A).ncard := by
  rw [irreducibleComponents_eq_image_minimalPrimes A hsurj]
  exact (zeroLocus_injOn_minimalPrimes A hsurj).ncard_image

end AlgebraicSet
