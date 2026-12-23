/-
Connections on the trivial torsor of an affine group scheme.
-/
import Canon.Lemmas.ComplementaryLemmas.TrivialTorsor.MinusOne
import Mathlib.Algebra.Polynomial.Derivation

/-!
# Connections on the trivial torsor

A connection on a torsor over a curve is a linear map from the vector fields on the curve to those
on the torsor.  On the trivial torsor a form on the curve with values in the Lie algebra gives one.
If the vector fields on the curve have a generator, a form is given by one element of the Lie
algebra with coefficients in the functions on the curve.

## Main definitions

* `ComplementaryLemmas.TrivialTorsor.connectionOf`: the connection of a linear map.
* `ComplementaryLemmas.TrivialTorsor.connection`: the connection of a form.
* `ComplementaryLemmas.TrivialTorsor.formOf`: the form with a given value at a generator.

## Main results

* `ComplementaryLemmas.TrivialTorsor.bijective_iff_isUnit`: the forms that vanish nowhere.
* `ComplementaryLemmas.TrivialTorsor.bijective_smul_derivative`: the affine line.
-/

noncomputable section

open TensorProduct HopfAlgebra

namespace ComplementaryLemmas.TrivialTorsor

section General

variable {k A P H : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing P] [Algebra k P]
  [Algebra A P] [IsScalarTower k A P] [CommRing H] [HopfAlgebra k H]
  [Module.Invertible A (Derivation k A A)]

/-- The connection of a linear map to the vector fields on a torsor. -/
def connectionOf (F : AlgebraicGeometry.AffineTorsor k A P H) (ℏ : k)
    (L : Derivation k A A →ₗ[A] Derivation k P P)
    (h₁ : ∀ ξ, L ξ ∈ atiyahModule F)
    (h₂ : ∀ ξ a, L ξ (algebraMap A P a) = algebraMap A P (algebraMap k A ℏ * ξ a)) :
    HConnection (atiyahModuleAnchor F) ℏ where
  toLinearMap := L.codRestrict _ h₁
  anchor_comp := LinearMap.ext fun ξ ↦ Derivation.ext fun a ↦ by
    have := F.faithfullyFlat
    refine FaithfulSMul.algebraMap_injective A P ?_
    exact (algebraMap_atiyahAnchor F ⟨L ξ, h₁ ξ⟩ a).trans (h₂ ξ a)

end General

variable {k A H : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing H] [HopfAlgebra k H]

/-- The connection on the trivial torsor of a form on the base with values in the Lie algebra. -/
def connection [Module.FaithfullyFlat k H] [Module.Invertible A (Derivation k A A)] (ℏ : k)
    (s : Derivation k A A →ₗ[A] A ⊗[k] PointDerivation k H) :=
  connectionOf (torsor k A H) ℏ (field ∘ₗ s.prod (algebraMap k A ℏ • LinearMap.id))
    (fun _ ↦ field_mem_atiyahModule _) fun _ a ↦ field_algebraMap _ _ a

section Generator

variable {V : Type*} [AddCommGroup V] [Module A V] {d : Derivation k A A}
  (hd : Function.Bijective fun a : A ↦ a • d)

/-- The vector fields on a curve with a generator. -/
def vectorEquiv : A ≃ₗ[A] Derivation k A A :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton A _ d) hd

/-- The form with a given value at a generator of the vector fields. -/
def formOf (x : V) : Derivation k A A →ₗ[A] V :=
  LinearMap.toSpanSingleton A V x ∘ₗ (vectorEquiv hd).symm.toLinearMap

theorem formOf_apply (x : V) : formOf hd x d = x := by
  have h : (vectorEquiv hd).symm d = 1 :=
    (vectorEquiv hd).symm_apply_eq.2 (one_smul A d).symm
  rw [formOf, LinearMap.comp_apply, LinearEquiv.coe_coe, h, LinearMap.toSpanSingleton_apply,
    one_smul]

include hd in
/-- A form that vanishes nowhere has an invertible value at a generator. -/
theorem bijective_iff_isUnit (f : Derivation k A A →ₗ[A] A) :
    Function.Bijective f ↔ IsUnit (f d) := by
  rw [← (vectorEquiv hd).bijective.of_comp_iff f, IsUnit.isUnit_iff_mulRight_bijective]
  exact iff_of_eq (congrArg _ (funext fun a ↦ map_smul f a d))

end Generator

open Polynomial in
/-- The vector fields on the affine line are multiples of the derivative. -/
theorem bijective_smul_derivative (k : Type*) [CommRing k] :
    Function.Bijective fun a : k[X] ↦ a • (derivative' : Derivation k k[X] k[X]) := by
  have h (a : k[X]) : (a • (derivative' : Derivation k k[X] k[X])) X = a := by simp
  exact ⟨fun a c hac ↦ (h a).symm.trans ((DFunLike.congr_fun hac X).trans (h c)),
    fun D ↦ ⟨D X, Polynomial.derivation_ext (h _)⟩⟩

end ComplementaryLemmas.TrivialTorsor
