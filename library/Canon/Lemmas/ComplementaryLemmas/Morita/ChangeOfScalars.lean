import Canon.Lemmas.DeligneMonoidal.LinearScalars
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Algebraic.MvPolynomial
import Mathlib.RingTheory.Localization.Integral

/-!
# A linear category with its scalars changed along an endomorphism of the field

A category that is linear over a field `k` is linear over `k` in a second way, through an
endomorphism `σ` of `k` (`CategoryTheory.FinSemisimpleLinCat.linearComp`). The category itself is
the same, so no condition that leaves the scalars out can tell the two apart; but if `k` has
infinite degree over `σ(k)`, then every space of morphisms that is not zero has infinite dimension
for the second structure.

## Main results

* `ComplementaryLemmas.Morita.exists_ringHom_not_finite`: a field with an endomorphism of infinite degree.
* `ComplementaryLemmas.Morita.not_finite_hom_linearComp`
-/

open CategoryTheory Polynomial

namespace ComplementaryLemmas.Morita

section Fields

variable {A B K L : Type*} [CommRing A] [IsDomain A] [CommRing B] [Field K] [Field L] [Algebra A K]
  [IsFractionRing A K] [Algebra B L] [IsFractionRing B L]

/-- A homomorphism of fraction fields `K → L` over a homomorphism of domains `ρ : A → B` is not
finite if `B` has an element that is transcendental over `A`. -/
theorem not_finite_of_transcendental {ρ : A →+* B} {σ : K →+* L}
    (h : σ.comp (algebraMap A K) = (algebraMap B L).comp ρ) {x : B}
    (hx : ∀ p : A[X], p.eval₂ ρ x = 0 → p = 0) : ¬ σ.Finite := by
  intro hσ
  let _ := σ.toAlgebra
  let _ : Algebra A L := (σ.comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K L := .of_algebraMap_eq fun _ => rfl
  have : Module.Finite K L := hσ
  obtain ⟨p, hp, h0⟩ := (IsFractionRing.isAlgebraic_iff A K L (x := algebraMap B L x)).2
    (Algebra.IsAlgebraic.isAlgebraic _)
  refine hp (hx p (IsFractionRing.injective B L ?_))
  rw [map_zero, ← h0, Polynomial.hom_eval₂, ← h]
  rfl

end Fields

/-- There is a field that has infinite degree over the image of one of its endomorphisms: the
rational functions in infinitely many variables with the shift of the variables. -/
theorem exists_ringHom_not_finite : ∃ (k : Type) (_ : Field k) (σ : k →+* k), ¬ σ.Finite := by
  let A := MvPolynomial ℕ ℚ
  let ρ : A →ₐ[ℚ] A := MvPolynomial.rename Nat.succ
  have hρ : Function.Injective ρ := MvPolynomial.rename_injective _ Nat.succ_injective
  refine ⟨FractionRing A, inferInstance, IsFractionRing.map (j := ρ.toRingHom) hρ,
    not_finite_of_transcendental (A := A) (B := A) (ρ := ρ.toRingHom) (x := MvPolynomial.X 0)
      (IsLocalization.map_comp _) fun p hp => ?_⟩
  let S := MvPolynomial.supported ℚ (Set.range Nat.succ)
  let ρ' : A →ₐ[ℚ] S := ρ.codRestrict S fun q => MvPolynomial.mem_supported.2 fun i hi => by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (MvPolynomial.vars_rename Nat.succ q hi)
    exact ⟨j, hj⟩
  have h0 : p.map ρ'.toRingHom = 0 := by
    refine (transcendental_iff.1 (MvPolynomial.transcendental_supported_X ℚ
      (s := Set.range Nat.succ) (i := 0) (by simp))) _ ?_
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hp
  exact (Polynomial.map_eq_zero_iff fun a b hab => hρ (congrArg Subtype.val hab)).1 h0

/-- A vector space that is not zero has infinite dimension over a field `k` that acts through a
homomorphism of infinite degree. -/
theorem not_finite_compHom {k L V : Type*} [Field k] [Field L] [AddCommGroup V] [Module L V]
    {σ : k →+* L} (hσ : ¬ σ.Finite) {v : V} (hv : v ≠ 0) :
    ¬ @Module.Finite k V _ _ (Module.compHom V σ) := by
  intro h
  let _ := σ.toAlgebra
  let _ := Module.compHom V σ
  exact hσ (FiniteDimensional.of_injective
    ({ toFun c := c • v, map_add' a b := add_smul a b v, map_smul' r c := mul_smul (σ r) c v } :
      L →ₗ[k] V) (smul_left_injective L hv))

/-- Along an endomorphism of infinite degree, a space of morphisms that is not zero has infinite
dimension. -/
theorem not_finite_hom_linearComp {k : Type*} [Field k] {σ : k →+* k} (hσ : ¬ σ.Finite) {C : Type*}
    [Category* C] [Preadditive C] [Linear k C] {X Y : C} {f : X ⟶ Y} (hf : f ≠ 0) :
    ¬ @Module.Finite k (X ⟶ Y) _ _ ((FinSemisimpleLinCat.linearComp σ C).homModule X Y) :=
  not_finite_compHom hσ hf

end ComplementaryLemmas.Morita
