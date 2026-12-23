import Canon.Lemmas.ComplementaryLemmas.PeriodRing.AdicDerivation
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.FieldTheory.Perfect
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Etale.Field
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Derivations of the `p`-adic integers

The ring of `p`-adic integers has derivations that are not zero. None of them is continuous: they
come from a transcendental `p`-adic integer `t` and the differential `dt` in the module of Kähler
differentials of `ℚ_[p]` over `ℚ`, which is not zero.

## Main results

* `ComplementaryLemmas.kaehlerDifferential_ne_zero`: the differential of a transcendental element of a
  field of characteristic zero is not zero.
* `ComplementaryLemmas.exists_derivation_adicCompletion`: a derivation of the `p`-adic completion of the
  integers that is not zero, with values in a module on which the positive integers are invertible.
-/

open TensorProduct

namespace ComplementaryLemmas

/-- The differential of a transcendental element of a field of characteristic zero is not zero. -/
theorem kaehlerDifferential_ne_zero {k K : Type*} [Field k] [CharZero k] [Field K] [Algebra k K]
    {t : K} (ht : Transcendental k t) : KaehlerDifferential.D k K t ≠ 0 := fun h0 => by
  obtain ⟨s, hts, hs⟩ := exists_isTranscendenceBasis_superset (R := k) (s := {t})
    ((algebraicIndependent_singleton_iff (⟨t, rfl⟩ : ({t} : Set K))).2 ht)
  let x : s → K := (↑)
  let _ : Algebra (MvPolynomial s k) K := (MvPolynomial.aeval (R := k) x).toRingHom.toAlgebra
  have hx : Function.Injective (algebraMap (MvPolynomial s k) K) := hs.1
  have : IsScalarTower k (MvPolynomial s k) K :=
    .of_algebraMap_eq' (MvPolynomial.aeval x).comp_algebraMap.symm
  have : FaithfulSMul (MvPolynomial s k) K := (faithfulSMul_iff_algebraMap_injective _ _).2 hx
  let _ : Algebra (FractionRing (MvPolynomial s k)) K := FractionRing.liftAlgebra _ K
  have : IsScalarTower (MvPolynomial s k) (FractionRing (MvPolynomial s k)) K :=
    FractionRing.isScalarTower_liftAlgebra _ K
  have := hs.isAlgebraic
  have : Algebra.IsAlgebraic (MvPolynomial s k) K :=
    Algebra.IsAlgebraic.of_ringHom_of_comp_eq (S := Algebra.adjoin k (Set.range x)) (B := K)
      (hs.1.aevalEquiv.toRingEquiv.toRingHom) (RingHom.id K) hs.1.aevalEquiv.surjective
      Function.injective_id rfl
  have : Algebra.IsAlgebraic (FractionRing (MvPolynomial s k)) K :=
    Algebra.IsAlgebraic.extendScalars (IsFractionRing.injective (MvPolynomial s k) _)
  have : Algebra.FormallyEtale (FractionRing (MvPolynomial s k)) K := .of_isSeparable _ _
  have : Algebra.FormallyEtale (MvPolynomial s k) (FractionRing (MvPolynomial s k)) :=
    .of_isLocalization (nonZeroDivisors _)
  have : Algebra.FormallyEtale (MvPolynomial s k) K :=
    .comp _ (FractionRing (MvPolynomial s k)) _
  let i : s := ⟨t, hts rfl⟩
  let D := etaleDerivation K (MvPolynomial.pderiv (R := k) i)
  have h1 : D t = 1 ⊗ₜ 1 := by
    have h2 : t = algebraMap (MvPolynomial s k) K (.X i) := (MvPolynomial.aeval_X x i).symm
    rw [h2, etaleDerivation_algebraMap, MvPolynomial.pderiv_X_self]
  have h2 : D t = 0 := by
    rw [← D.liftKaehlerDifferential_comp_D, h0, map_zero]
  have h3 := congrArg (TensorProduct.rid (MvPolynomial s k) K) (h1.symm.trans h2)
  rw [TensorProduct.rid_tmul, one_smul, map_zero] at h3
  exact one_ne_zero h3

/-- There are transcendental `p`-adic integers. -/
theorem exists_transcendental_padicInt (p : ℕ) [Fact p.Prime] :
    ∃ t : ℤ_[p], Transcendental ℚ (t : ℚ_[p]) := by
  obtain ⟨t, ht⟩ : ∃ t : ℚ_[p], Transcendental ℚ t := by
    by_contra! h
    have : Algebra.IsAlgebraic ℚ ℚ_[p] := ⟨fun t => not_not.1 (h t)⟩
    have h1 := (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans
      (Algebra.IsAlgebraic.cardinalMk_le_max ℚ ℚ_[p])
    rw [Cardinal.mk_eq_aleph0, max_self] at h1
    exact Cardinal.aleph0_lt_continuum.not_ge h1
  rcases le_total ‖t‖ 1 with h | h
  · exact ⟨⟨t, h⟩, ht⟩
  · refine ⟨⟨t⁻¹, ?_⟩, fun h1 => ht ?_⟩
    · rw [norm_inv]
      exact inv_le_one_of_one_le₀ h
    · simpa using h1.inv

/-- The completion of the integers maps onto the `p`-adic integers. -/
theorem adicLift_surjective (p : ℕ) [Fact p.Prime]
    [IsAdicComplete (Ideal.span {(p : ℤ_[p])}) ℤ_[p]] :
    Function.Surjective (adicLift p (Int.castRingHom ℤ_[p])) := fun x => by
  have hc (n : ℕ) : (x.appr n : ℤ) ≡ (x.appr (n + 1) : ℤ)
      [SMOD (Ideal.span {(p : ℤ)} ^ n • ⊤ : Submodule ℤ ℤ)] := by
    rw [SModEq.comm, SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, ← Nat.cast_sub (x.appr_mono n.le_succ)]
    exact_mod_cast x.dvd_appr_sub_appr n (n + 1) n.le_succ
  refine ⟨AdicCompletion.mk _ _ (.mk _ _ _ hc), ?_⟩
  refine (AdicCompletion.ofAlgEquiv (Ideal.span {(p : ℤ_[p])})).symm_apply_eq.2 ?_
  rw [AdicCompletion.ofAlgEquiv_apply]
  refine AdicCompletion.ext fun n => ?_
  change Submodule.Quotient.mk (((x.appr n : ℤ) : ℤ_[p])) = Submodule.Quotient.mk x
  rw [Submodule.Quotient.eq, ← neg_sub, neg_mem_iff, smul_eq_mul, Ideal.mul_top,
    Ideal.span_singleton_pow]
  exact_mod_cast x.appr_spec n

/-- A derivation of a field of characteristic zero restricts to every ring mapping to the field, and
the positive integers are invertible on its module of values. -/
theorem exists_derivation_comp {Z K M : Type*} [CommRing Z] [Field K] [CharZero K] [AddCommGroup M]
    [Module K M] (φ : Z →+* K) (d : Derivation ℤ K M) :
    ∃ (_ : Module Z M) (D : Derivation ℤ Z M),
      (∀ n : ℕ, n ≠ 0 → Function.Bijective fun m : M => (n : Z) • m) ∧ ∀ a, D a = d (φ a) := by
  let i : Module Z M := Module.compHom M φ
  refine ⟨i, .mk' (d.toLinearMap.toAddMonoidHom.comp φ.toAddMonoidHom).toIntLinearMap fun x y => ?_,
    fun n hn => ?_, fun a => rfl⟩
  · change d (φ (x * y)) = φ x • d (φ y) + φ y • d (φ x)
    rw [map_mul, Derivation.leibniz]
  · have h : (fun m : M => (n : Z) • m) = fun m => (n : K) • m := funext fun m => by
      change φ n • m = _
      rw [map_natCast]
    rw [h]
    exact MulAction.bijective₀ (Nat.cast_ne_zero.2 hn)

/-- The completion of the integers at a prime `p` has a derivation that is not zero, with values in
a module on which the positive integers are invertible. -/
theorem exists_derivation_adicCompletion (p : ℕ) [Fact p.Prime] :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module (AdicCompletion (Ideal.span {(p : ℤ)}) ℤ) M)
      (D : Derivation ℤ (AdicCompletion (Ideal.span {(p : ℤ)}) ℤ) M)
      (a : AdicCompletion (Ideal.span {(p : ℤ)}) ℤ),
      (∀ n : ℕ, n ≠ 0 → Function.Bijective fun m : M =>
        (n : AdicCompletion (Ideal.span {(p : ℤ)}) ℤ) • m) ∧ D a ≠ 0 := by
  have : IsAdicComplete (Ideal.span {(p : ℤ_[p])}) ℤ_[p] := by
    rw [← PadicInt.maximalIdeal_eq_span_p]
    infer_instance
  obtain ⟨t, ht⟩ := exists_transcendental_padicInt p
  obtain ⟨a, rfl⟩ := adicLift_surjective p t
  obtain ⟨_, D, hM, hD⟩ := exists_derivation_comp
    ((algebraMap ℤ_[p] ℚ_[p]).comp (adicLift p (Int.castRingHom ℤ_[p])))
    ((KaehlerDifferential.D ℚ ℚ_[p]).restrictScalars ℤ)
  exact ⟨_, _, _, D, a, hM, fun h => kaehlerDifferential_ne_zero ht ((hD a).symm.trans h)⟩

end ComplementaryLemmas
