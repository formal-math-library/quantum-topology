/-
The derivative of a quotient map of affine groups with smooth kernel is surjective.
-/
import Canon.Lemmas.ComplementaryLemmas.HopfQuotient.Derivative
import Canon.Lemmas.ComplementaryLemmas.HopfQuotient.Torsor
import Canon.Lemmas.RingTheory.SmoothReduced
import Canon.RingTheory.HopfAlgebra.Radical
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.LocalProperties.Reduced

/-!
# The derivative of a quotient map of affine groups

Let `q : A → H` be an injective map of commutative Hopf algebras over a field, so a quotient map
from the group `P = Spec H` to the group `M = Spec A`, and let its kernel `N` be smooth.  Then the
derivative from the Lie algebra of `P` to that of `M` is surjective, and its kernel is the Lie
algebra of `N`.

For the proof let `K` be a localization of `A` that is a field.  Over `K` the map `P → M` is smooth,
since its fibres are translates of `N` and smoothness descends from an extension of `K`.

## Main results

* `ComplementaryLemmas.map_eq_zero_iff`: the kernel of the derivative.
* `ComplementaryLemmas.surjective_map_of_smooth`: the derivative is surjective if the kernel is smooth.
* `ComplementaryLemmas.surjective_map_of_isUnipotentRadical`: the case of the quotient of a smooth group by
  its unipotent radical.
-/

namespace ComplementaryLemmas

open HopfAlgebra TensorProduct

/-- A reduced ring that is not zero has a localization that is a field. -/
theorem exists_isField_localization (A : Type*) [CommRing A] [IsReduced A] [Nontrivial A] :
    ∃ S : Submonoid A, IsField (Localization S) := by
  obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes (bot_ne_top (α := Ideal A))
  have := hp.1.1
  refine ⟨p.primeCompl, IsLocalRing.isField_iff_maximalIdeal_eq.mpr ?_⟩
  rw [← Localization.AtPrime.map_eq_maximalIdeal,
    ← IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes _ (q := p) (I := ⊥) hp,
    Ideal.map_bot]
  exact nilradical_eq_zero _

variable {k A H : Type*} [Field k] [CommRing A] [HopfAlgebra k A] [CommRing H] [HopfAlgebra k H]

/-- The derivative of a homomorphism of affine groups kills a tangent vector if and only if this is
a tangent vector of the kernel. -/
theorem map_eq_zero_iff (q : A →ₐc[k] H) (ξ : PointDerivation k H) :
    PointDerivation.map q ξ = 0 ↔ ∀ x ∈ kernelIdeal q, PointDerivation.toForm k H ξ x = 0 := by
  refine ⟨fun h => ?_, fun h => PointDerivation.ext fun a => ?_⟩
  · have h1 (x) (hx : x ∈ kernelIdeal q) (y : H) : PointDerivation.toForm k H ξ (y * x) = 0 := by
      induction hx using Submodule.span_induction generalizing y with
      | mem x hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        have h2 : PointDerivation.toForm k H ξ (q a) = 0 := by
          rw [← PointDerivation.toForm_map, h, map_zero, LinearMap.zero_apply]
        have h3 : Coalgebra.counit (R := k) a = 0 := ha
        rw [PointDerivation.toForm_mul, h2, CoalgHomClass.counit_comp_apply, h3, mul_zero, mul_zero,
          add_zero]
      | zero => rw [mul_zero, map_zero]
      | add x x' _ _ hx hx' => rw [mul_add, map_add, hx, hx', add_zero]
      | smul z x _ hx => rw [smul_eq_mul, ← mul_assoc, hx]
    exact fun x hx => one_mul x ▸ h1 x hx 1
  · have h1 : q (a - algebraMap k A (Coalgebra.counit a)) ∈ kernelIdeal q :=
      Ideal.mem_map_of_mem q (by simp)
    have h2 := h _ h1
    rw [map_sub, map_sub, AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one, map_smul,
      PointDerivation.toForm_one, smul_zero, sub_zero] at h2
    rw [PointDerivation.toForm_map, h2, map_zero, LinearMap.zero_apply]

/-- The fibre of a homomorphism of affine groups with smooth kernel over a field `K` is smooth. -/
theorem smooth_tensorProduct [Algebra A H] [IsScalarTower k A H] (K : Type*) [Field K] [Algebra k K]
    [Algebra A K] [IsScalarTower k A K] {q : A →ₐc[k] H} (hq : ∀ a, q a = algebraMap A H a)
    [Algebra.Smooth k (H ⧸ kernelIdeal q)] [Nontrivial (K ⊗[A] H)] :
    Algebra.Smooth K (K ⊗[A] H) := by
  let B := K ⊗[A] H
  let t : H →ₐ[k] B := (Algebra.TensorProduct.includeRight : H →ₐ[A] B).restrictScalars k
  have ht (a : A) : t (algebraMap A H a) = algebraMap A B a :=
    (Algebra.TensorProduct.includeRight : H →ₐ[A] B).commutes a
  let e : B ⊗[K] (K ⊗[A] H) ≃ₐ[B] B ⊗[k] (H ⧸ kernelIdeal q) :=
    (Algebra.TensorProduct.cancelBaseChange A K B B H).trans (fibreEquivKernel q hq t ht)
  have : Algebra.Smooth B (B ⊗[K] (K ⊗[A] H)) := .of_equiv e.symm
  exact .of_smooth_tensorProduct_of_faithfullyFlat B

/-- The derivative of a quotient map of affine groups is surjective if the kernel is smooth and the
source is reduced. -/
theorem surjective_map_of_smooth [IsReduced H] {q : A →ₐc[k] H} (hq : Function.Injective q)
    [Algebra.Smooth k (H ⧸ kernelIdeal q)] : Function.Surjective (PointDerivation.map q) := by
  have : IsReduced A := isReduced_of_injective q hq
  have : Nontrivial A := (Bialgebra.counitAlgHom k A).toRingHom.domain_nontrivial
  obtain ⟨S, hS⟩ := exists_isField_localization A
  let : Field (Localization S) := hS.toField
  let : Algebra A H := (q : A →+* H).toAlgebra
  have : IsScalarTower k A H := .of_algebraMap_eq fun c => (AlgHomClass.commutes q c).symm
  have : Module.Flat A (Localization S) := IsLocalization.flat _ S
  have : Nontrivial (Localization S ⊗[A] H) :=
    (Algebra.TensorProduct.includeLeft_injective (R := A) (S := A) (A := Localization S) (B := H)
      hq).nontrivial
  have := smooth_tensorProduct (Localization S) (q := q) fun _ => rfl
  have : Algebra.FormallySmooth A (Localization S) := .of_isLocalization S
  have : Algebra.FormallySmooth A (Localization S ⊗[A] H) := .comp A (Localization S) _
  exact surjective_map_of_formallySmooth q
    ((Algebra.TensorProduct.includeRight : H →ₐ[A] Localization S ⊗[A] H).restrictScalars k)
    fun a => (Algebra.TensorProduct.includeRight : H →ₐ[A] Localization S ⊗[A] H).commutes a

/-- Let `q` be the quotient map of a smooth affine group by its unipotent radical.  Then the
derivative of `q` is surjective. -/
theorem surjective_map_of_isUnipotentRadical [PerfectField k] [Algebra.Smooth k H] {q : A →ₐc[k] H}
    (hq : Function.Injective q)
    (h : IsUnipotentRadical k ((RingHom.ker (Bialgebra.counitAlgHom k A)).map q)) :
    Function.Surjective (PointDerivation.map q) :=
  have : IsReduced H := Algebra.Smooth.isReduced_of_field k
  have : Algebra.Smooth k (H ⧸ kernelIdeal q) := h.1.1.smooth
  surjective_map_of_smooth hq

end ComplementaryLemmas
