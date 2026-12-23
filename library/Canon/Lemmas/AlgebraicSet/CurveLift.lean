/-
Lifting an irreducible curve, with a point of its smooth projective model, along a surjective
regular map of affine algebraic sets.
-/
import Canon.Lemmas.AlgebraicSet.Nullstellensatz
import Canon.Lemmas.RingTheory.FibrePrime
import Canon.Lemmas.RingTheory.ValuationExtension

/-!
# Lifting curves along a surjective regular map

Let `t : V → W` be a map of affine algebraic sets over an algebraically closed field `k` of
characteristic zero, with algebras of regular functions `A` on `V` and `B` on `W`, which is
regular: composition with `t` is a homomorphism `φ : B → A`. Suppose that `t` is onto. Then
every irreducible curve `C` in `W`, with a point `x` of its smooth projective model, is
dominated by an irreducible curve `D` in `V` with a point `y` of its smooth projective model
over `x`.

The curve `D` is the zero locus of a prime ideal `Q` of `A` that is maximal among the prime
ideals with contraction the ideal of `C`; such a prime exists because `t` is onto. By
Zariski's lemma the function field of `D` is a finite extension of the function field of `C`,
so `D` has dimension one, and the valuation ring of `x` extends to the finite extension.

Moreover, for every irreducible curve `D` in `V` whose image is dense in `C`, the function field
of `D` is finite over the function field of `C`, and every point of the smooth projective model
of `C` has a point of the smooth projective model of `D` above it.

## Main statements

* `AlgebraicSet.vanishingIdeal_image_eq_comap`: the vanishing ideal of an image.
* `AlgebraicSet.exists_curve_closure_image_eq`: a curve `D` whose image is dense in `C`.
* `AlgebraicSet.finite_residueField_map`: the function field of a curve over `C` is finite over
  the function field of `C`.
* `AlgebraicSet.exists_place_comap_eq`: the map of smooth projective models is onto.
* `AlgebraicSet.exists_curve_place_comap_eq`: the curve `D` and the point `y`.
-/

open Topology

namespace AlgebraicSet

variable {k : Type*} [Field k] {V W : Type*} (A : Subalgebra k (V → k))
  (B : Subalgebra k (W → k)) (φ : B →ₐ[k] A)

/-- A regular function vanishes on the image of a set under a regular map exactly when its
pull-back vanishes on the set. -/
theorem vanishingIdeal_image_eq_comap (t : V → W)
    (hφ : ∀ (f : B) (v : V), (φ f : V → k) v = (f : W → k) (t v)) (Z : Set V) :
    vanishingIdeal B (t '' Z) = (vanishingIdeal A Z).comap φ.toRingHom := by
  ext g
  rw [Ideal.mem_comap, mem_vanishingIdeal, mem_vanishingIdeal, Set.forall_mem_image]
  exact forall₂_congr fun v _ => by rw [← hφ]; rfl

/-- For a surjective regular map, the vanishing ideal of a subset of the target is the
contraction of its extension. -/
theorem comap_map_vanishingIdeal_le (t : V → W)
    (hφ : ∀ (f : B) (v : V), (φ f : V → k) v = (f : W → k) (t v))
    (ht : Function.Surjective t) (Z : Set W) :
    ((vanishingIdeal B Z).map φ.toRingHom).comap φ.toRingHom ≤ vanishingIdeal B Z := by
  intro g hg
  rw [Ideal.mem_comap] at hg
  have key : ∀ F ∈ (vanishingIdeal B Z).map φ.toRingHom, ∀ v : V, t v ∈ Z →
      (F : V → k) v = 0 := by
    intro F hF
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
    · rintro _ ⟨p, hp, rfl⟩ v hv
      exact (hφ p v).trans (hp _ hv)
    · intro v _
      rfl
    · intro F₁ F₂ _ _ h₁ h₂ v hv
      change (F₁ : V → k) v + (F₂ : V → k) v = 0
      rw [h₁ v hv, h₂ v hv, add_zero]
    · intro a F₁ _ h₁ v hv
      change (a : V → k) v * (F₁ : V → k) v = 0
      rw [h₁ v hv, mul_zero]
  intro w hw
  obtain ⟨v, rfl⟩ := ht w
  exact (hφ g v).symm.trans (key _ hg v hw)

variable [IsAlgClosed k] [Algebra.FiniteType k A]
  (hsepA : ∀ x y : V, (∀ f : A, (f : V → k) x = (f : V → k) y) → x = y)
  (hsurjA : ∀ ψ : A →ₐ[k] k, ∃ x : V, ∀ f : A, ψ f = (f : V → k) x)
  (hsepB : ∀ x y : W, (∀ f : B, (f : W → k) x = (f : W → k) y) → x = y)
include hsepA hsurjA hsepB

/-- Along a surjective regular map of affine algebraic sets, every irreducible curve `C` of the
target is the closure of the image of an irreducible curve `D` of the source. -/
theorem exists_curve_closure_image_eq [Algebra.FiniteType k B]
    (hsurjB : ∀ ψ : B →ₐ[k] k, ∃ x : W, ∀ f : B, ψ f = (f : W → k) x) (t : V → W)
    (hφ : ∀ (f : B) (v : V), (φ f : V → k) v = (f : W → k) (t v))
    (ht : Function.Surjective t) (C : Curve B) :
    ∃ D : Curve A,
      vanishingIdeal B C.carrier = (vanishingIdeal A D.carrier).comap φ.toRingHom ∧
        @closure W (zariskiTopology B) (t '' D.carrier) = C.carrier := by
  have hnoeth : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hft : φ.toRingHom.FiniteType := by
    refine RingHom.FiniteType.of_comp_finiteType (f := algebraMap k B) ?_
    have h : φ.toRingHom.comp (algebraMap k B) = algebraMap k A := φ.comp_algebraMap
    rw [h]
    exact RingHom.finiteType_algebraMap.2 inferInstance
  -- a prime ideal of `A` that is maximal in the fibre over the ideal of `C`
  obtain ⟨Q, hQ, hQC, hQmax⟩ :=
    Ideal.exists_isPrime_comap_eq_and_maximal φ.toRingHom (vanishingIdeal B C.carrier)
      (comap_map_vanishingIdeal_le A B φ t hφ ht C.carrier)
  have hfin :
      (Ideal.ResidueField.map (vanishingIdeal B C.carrier) Q φ.toRingHom hQC.symm).Finite :=
    Ideal.ResidueField.finite_map_of_maximal _ hft (vanishingIdeal B C.carrier) Q hQC.symm hQmax
  -- its quotient has dimension at most one
  have hdimC : Ring.KrullDimLE 1 (B ⧸ vanishingIdeal B C.carrier) :=
    Curve.krullDimLE_one_quotient_ideal B hsepB hsurjB C
  have hdimQ : Ring.KrullDimLE 1 (A ⧸ Q) :=
    Ideal.krullDimLE_one_quotient_of_finite_residueField φ (vanishingIdeal B C.carrier) Q
      hQC.symm hfin
  -- it is not maximal
  have hQnot : ¬ Q.IsMaximal := by
    intro hmax
    obtain ⟨v, hv⟩ := exists_vanishingIdeal_singleton_eq A hsurjA Q
    have h1 : vanishingIdeal B C.carrier = vanishingIdeal B {t v} := by
      rw [← hQC, ← hv, ← Set.image_singleton, vanishingIdeal_image_eq_comap A B φ t hφ]
    exact Curve.not_isMaximal_ideal B hsepB C (h1 ▸ vanishingIdeal_singleton_isMaximal B (t v))
  -- so its zero locus is a curve
  obtain ⟨D, hDcar, hDid⟩ := exists_curve_of_isPrime A hsurjA hsepA Q hQnot
    fun Q' hQ' hlt => Ideal.isMaximal_of_lt_of_krullDimLE_one_quotient Q hlt
  have hid : vanishingIdeal B C.carrier = (vanishingIdeal A D.carrier).comap φ.toRingHom := by
    rw [hDid, hQC]
  refine ⟨D, hid, ?_⟩
  rw [closure_eq_zeroLocus_vanishingIdeal, vanishingIdeal_image_eq_comap A B φ t hφ]
  rw [← hid]
  exact zeroLocus_vanishingIdeal_of_isClosed B C.isClosed

/-- If the pull-back of regular functions along a regular map of affine algebraic sets carries
the ideal of a curve `C` of the target onto the contraction of the ideal of a curve `D` of the
source, that is, if the image of `D` is dense in `C`, then the function field of `D` is a
finite extension of the function field of `C`. -/
theorem finite_residueField_map (D : Curve A) (C : Curve B)
    (hid : vanishingIdeal B C.carrier = (vanishingIdeal A D.carrier).comap φ.toRingHom) :
    (Ideal.ResidueField.map _ _ φ.toRingHom hid).Finite := by
  have hdim : Ring.KrullDimLE 1 (A ⧸ vanishingIdeal A D.carrier) :=
    Curve.krullDimLE_one_quotient_ideal A hsepA hsurjA D
  exact Ideal.ResidueField.finite_map_of_krullDimLE_one φ (vanishingIdeal B C.carrier)
    (vanishingIdeal A D.carrier) hid (Curve.not_isMaximal_ideal B hsepB C)

/-- **The map of smooth projective models is onto.** Over an algebraically closed field of
characteristic zero, if the image of a curve `D` under a regular map of affine algebraic sets is
dense in a curve `C`, every point `x` of the smooth projective model of `C` has a point `y` of
the smooth projective model of `D` over it: the rational functions on `C` regular at `x` are
those whose pull-back to `D` is regular at `y`. -/
theorem exists_place_comap_eq [CharZero k] (D : Curve A) (C : Curve B)
    (hid : vanishingIdeal B C.carrier = (vanishingIdeal A D.carrier).comap φ.toRingHom)
    (x : Place k C.functionField) :
    ∃ y : Place k D.functionField,
      x.ring = y.ring.comap (Ideal.ResidueField.map _ _ φ.toRingHom hid) := by
  have hchar : CharZero C.functionField :=
    charZero_of_injective_algebraMap (algebraMap k C.functionField).injective
  obtain ⟨O, hO, hOx⟩ := ValuationSubring.exists_isDiscreteValuationRing_comap_eq
    (Ideal.ResidueField.map _ _ φ.toRingHom hid)
    (finite_residueField_map A B φ hsepA hsurjA hsepB D C hid) x.ring
  refine ⟨⟨O, fun c => ?_, hO⟩, hOx.symm⟩
  have hc : Ideal.ResidueField.map _ _ φ.toRingHom hid
      (algebraMap k C.functionField c) = algebraMap k D.functionField c := by
    rw [IsScalarTower.algebraMap_apply k B C.functionField,
      IsScalarTower.algebraMap_apply k A D.functionField, Ideal.ResidueField.map_algebraMap]
    exact congrArg (algebraMap A D.functionField) (φ.commutes c)
  rw [← hc, ← ValuationSubring.mem_comap, hOx]
  exact x.algebraMap_mem c

/-- **Lifting curves and their points.** Along a surjective regular map `t` of affine algebraic
sets over an algebraically closed field of characteristic zero, every irreducible curve `C` of
the target with a point `x` of its smooth projective model has a lift: an irreducible curve `D`
of the source whose image is Zariski dense in `C`, with a point `y` of its smooth projective
model over `x`. -/
theorem exists_curve_place_comap_eq [CharZero k] [Algebra.FiniteType k B]
    (hsurjB : ∀ ψ : B →ₐ[k] k, ∃ x : W, ∀ f : B, ψ f = (f : W → k) x) (t : V → W)
    (hφ : ∀ (f : B) (v : V), (φ f : V → k) v = (f : W → k) (t v))
    (ht : Function.Surjective t) (C : Curve B) (x : Place k C.functionField) :
    ∃ (D : Curve A)
      (hid : vanishingIdeal B C.carrier = (vanishingIdeal A D.carrier).comap φ.toRingHom)
      (y : Place k D.functionField),
      @closure W (zariskiTopology B) (t '' D.carrier) = C.carrier ∧
        x.ring = y.ring.comap (Ideal.ResidueField.map _ _ φ.toRingHom hid) := by
  obtain ⟨D, hid, hcl⟩ :=
    exists_curve_closure_image_eq A B φ hsepA hsurjA hsepB hsurjB t hφ ht C
  obtain ⟨y, hy⟩ := exists_place_comap_eq A B φ hsepA hsurjA hsepB D C hid x
  exact ⟨D, hid, y, hcl, hy⟩

end AlgebraicSet
