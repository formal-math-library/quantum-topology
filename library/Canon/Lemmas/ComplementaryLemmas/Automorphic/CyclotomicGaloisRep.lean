import Canon.Lemmas.ComplementaryLemmas.Automorphic.SemisimpleMatrixRep
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.KrullTopology
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The sum of the trivial and the cyclotomic character

Let `F` be a number field, `ℓ` a prime number, `χ` the character of the absolute Galois group of `F`
on the `ℓ`-th roots of unity, and `k` an extension of `𝔽_ℓ`. The representation `1 ⊕ χ` on `k²` is
semisimple. At a prime that does not contain `ℓ` it is unramified, and a Frobenius element has the
characteristic polynomial `(X - 1)(X - q)`, where `q` is the norm of the prime.
-/

noncomputable section

open IsDedekindDomain NumberField Polynomial

namespace ComplementaryLemmas.CyclotomicGaloisRep

/-- Two `m`-th roots of unity that are congruent modulo a prime ideal without `m` are equal. -/
theorem eq_of_pow_eq_one {A : Type*} [CommRing A] [IsDomain A] {Q : Ideal A} {m : ℕ}
    (hm : (m : A) ∉ Q) {x y : A} (hx : x ^ m = 1) (hy : y ^ m = 1) (h : x - y ∈ Q) : x = y := by
  have h0 := (Commute.all x y).geom_sum₂_mul m
  rw [hx, hy, sub_self] at h0
  refine sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left fun h0 => hm ?_)
  have h1 := congrArg (Ideal.Quotient.mk Q) h0
  simp only [map_sum, map_mul, map_pow, Ideal.Quotient.eq.2 h, map_zero] at h1
  rw [Finset.sum_congr rfl fun i hi => by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.le_sub_one_of_lt (Finset.mem_range.1 hi))],
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) (by rintro rfl; simp at hm)
  have h2 := congrArg (· * Ideal.Quotient.mk Q y) h1
  simp only [mul_assoc, Nat.succ_eq_add_one, Nat.add_sub_cancel, ← pow_succ] at h2
  rwa [← map_pow, hy, map_one, mul_one, zero_mul, ← map_natCast (Ideal.Quotient.mk Q),
    Ideal.Quotient.eq_zero_iff_mem] at h2

variable (F : Type*) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime]

/-- A primitive `ℓ`-th root of unity. -/
def zeta : AlgebraicClosure F :=
  (HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure F) ℓ).choose

theorem zeta_spec : IsPrimitiveRoot (zeta F ℓ) ℓ :=
  (HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure F) ℓ).choose_spec

/-- `ζ` as an algebraic integer. -/
def zetaInt : 𝓞 (AlgebraicClosure F) :=
  ⟨zeta F ℓ, (zeta_spec F ℓ).isIntegral (Fact.out : ℓ.Prime).pos⟩

theorem zetaInt_pow : zetaInt F ℓ ^ ℓ = 1 :=
  RingOfIntegers.ext (zeta_spec F ℓ).pow_eq_one

/-- The cyclotomic character `χ` modulo `ℓ`: `σ(ζ) = ζ^{χ(σ)}`. -/
def chi : Gal(AlgebraicClosure F/F) →* (ZMod ℓ)ˣ :=
  (zeta_spec F ℓ).autToPow F

variable {F ℓ} in
theorem chi_eq_of_apply_eq {σ : Gal(AlgebraicClosure F/F)} {q : ℕ}
    (h : σ (zeta F ℓ) = zeta F ℓ ^ q) : (chi F ℓ σ : ZMod ℓ) = q := by
  have hspec := (zeta_spec F ℓ).autToPow_spec F σ
  rw [h, ((zeta_spec F ℓ).isOfFinOrder (NeZero.ne ℓ)).pow_eq_pow_iff_modEq,
    ← (zeta_spec F ℓ).eq_orderOf] at hspec
  rw [← ZMod.natCast_zmod_val (chi F ℓ σ : ZMod ℓ)]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hspec

variable (k : Type*) [Field k] [Algebra (ZMod ℓ) k]

/-- The representation `1 ⊕ χ` on `k²`. -/
def rep : Gal(AlgebraicClosure F/F) →* GL (Fin 2) k :=
  ((Units.map (Matrix.diagonalRingHom (Fin 2) k).toMonoidHom).comp
    MulEquiv.piUnits.symm.toMonoidHom).comp
    (MonoidHom.pi ![1, (Units.map (algebraMap (ZMod ℓ) k).toMonoidHom).comp (chi F ℓ)])

variable {F ℓ}

theorem coe_rep (σ : Gal(AlgebraicClosure F/F)) : (rep F ℓ k σ : Matrix (Fin 2) (Fin 2) k) =
    Matrix.diagonal ![1, algebraMap (ZMod ℓ) k (chi F ℓ σ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rep]

theorem rep_eq_one {σ : Gal(AlgebraicClosure F/F)} (h : σ (zeta F ℓ) = zeta F ℓ) :
    rep F ℓ k σ = 1 := by
  have h1 : (chi F ℓ σ : ZMod ℓ) = 1 := by
    simpa using chi_eq_of_apply_eq (σ := σ) (q := 1) (by simpa using h)
  refine Units.ext ?_
  rw [coe_rep, h1, map_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

variable (F ℓ) in
/-- The representation is continuous: it is trivial on the automorphisms that fix `F(ζ)`. -/
theorem isOpen_ker_rep : IsOpen ((rep F ℓ k).ker : Set Gal(AlgebraicClosure F/F)) := by
  have hint : IsIntegral F (zeta F ℓ) := (zetaInt F ℓ).isIntegral_coe.tower_top
  have : FiniteDimensional F (IntermediateField.adjoin F {zeta F ℓ}) :=
    IntermediateField.adjoin.finiteDimensional hint
  exact Subgroup.isOpen_mono (fun σ hσ => rep_eq_one k
    ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ (zeta F ℓ)
      (IntermediateField.mem_adjoin_simple_self F (zeta F ℓ))))
    (IntermediateField.fixingSubgroup_isOpen (IntermediateField.adjoin F {zeta F ℓ}))

variable (F ℓ) in
theorem isSemisimple_rep : Representation.IsSemisimpleRepresentation
    ((MonoidHomClass.toMonoidHom (Matrix.toLinAlgEquiv' (R := k))).comp
      ((Units.coeHom (Matrix (Fin 2) (Fin 2) k)).comp (rep F ℓ k))) :=
  isSemisimpleRepresentation_of_diagonal _ fun σ i =>
    ⟨![1, algebraMap (ZMod ℓ) k (chi F ℓ σ)] i, by
      refine (congrArg (Matrix.mulVec · (Pi.single i 1)) (coe_rep k σ)).trans ?_
      rw [Matrix.mulVec_single_one]
      ext j
      by_cases hij : j = i
      · subst hij
        simp
      · simp [hij]⟩

variable {Q : Ideal (𝓞 (AlgebraicClosure F))} (hQ : (ℓ : 𝓞 (AlgebraicClosure F)) ∉ Q)
  {σ : Gal(AlgebraicClosure F/F)}

include hQ

/-- The representation is unramified at the primes that do not contain `ℓ`. -/
theorem rep_eq_one_of_mem_inertia (hσ : σ ∈ Q.inertia Gal(AlgebraicClosure F/F)) :
    rep F ℓ k σ = 1 :=
  rep_eq_one k (congrArg (fun x : 𝓞 (AlgebraicClosure F) => (x : AlgebraicClosure F))
    (eq_of_pow_eq_one hQ (x := σ • zetaInt F ℓ) (by rw [← smul_pow', zetaInt_pow, smul_one])
      (zetaInt_pow F ℓ) (hσ (zetaInt F ℓ))))

/-- A Frobenius element at a prime that does not contain `ℓ` has the characteristic polynomial
`(X - 1)(X - q)`. -/
theorem charpoly_rep (hσ : (RingOfIntegers.mapAlgHom σ :
      𝓞 (AlgebraicClosure F) →ₐ[𝓞 F] 𝓞 (AlgebraicClosure F)).IsArithFrobAt Q) :
    (rep F ℓ k σ : Matrix (Fin 2) (Fin 2) k).charpoly =
      (X - 1) * (X - (Nat.card (𝓞 F ⧸ Q.under (𝓞 F)) : k[X])) := by
  have h1 := hσ.apply_of_pow_eq_one (zetaInt_pow F ℓ) hQ
  have h2 := chi_eq_of_apply_eq (congrArg (fun x : 𝓞 (AlgebraicClosure F) =>
    (x : AlgebraicClosure F)) h1)
  rw [coe_rep, Matrix.charpoly_diagonal, Fin.prod_univ_two, h2]
  simp

omit hQ

variable (F ℓ) in
/-- The places of `F` above `ℓ`. -/
def placesAbove : Finset (HeightOneSpectrum (𝓞 F)) :=
  (Ideal.finite_factors (I := Ideal.span {(ℓ : 𝓞 F)}) fun h =>
    (Fact.out : ℓ.Prime).ne_zero (Nat.cast_eq_zero.1 (Ideal.span_singleton_eq_bot.1 h))).toFinset

theorem mem_placesAbove_iff {v : HeightOneSpectrum (𝓞 F)} :
    v ∈ placesAbove F ℓ ↔ (ℓ : 𝓞 F) ∈ v.asIdeal := by
  rw [placesAbove, Set.Finite.mem_toFinset, ← Ideal.dvd_span_singleton]
  exact Iff.rfl

theorem natCast_notMem {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ placesAbove F ℓ)
    (hQ : Q.LiesOver v.asIdeal) : (ℓ : 𝓞 (AlgebraicClosure F)) ∉ Q := fun h =>
  hv (mem_placesAbove_iff.2 (by
    rw [hQ.over, Ideal.mem_comap, map_natCast]
    exact h))

end ComplementaryLemmas.CyclotomicGaloisRep
