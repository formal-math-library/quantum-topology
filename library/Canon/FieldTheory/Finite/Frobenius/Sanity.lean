import Canon.FieldTheory.Finite.Frobenius
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.Trace.Basic

open Polynomial

namespace FiniteField.Sanity

/-- In a finite field with `p ^ n` elements, `F_{p^n}` is the whole field.
Catalogue: rt-not-standing-fields-primes. -/
theorem fixedSubfield_eq_top_of_natCard (K : Type*) [Field K] [Finite K] (p n : ℕ) [Fact p.Prime]
    [CharP K p] [NeZero n] (h : Nat.card K = p ^ n) : fixedSubfield K p n = ⊤ := by
  have := Fintype.ofFinite K
  ext x
  simp only [mem_fixedSubfield, Subfield.mem_top, iff_true]
  rw [← h, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card x

/-- In an algebraically closed field of characteristic `p`, `F_q` has exactly
`q = p ^ n` elements.
Catalogue: rt-not-standing-fields-primes. -/
theorem natCard_fixedSubfield (K : Type*) [Field K] [IsAlgClosed K] (p n : ℕ) [hp : Fact p.Prime]
    [CharP K p] [NeZero n] : Nat.card (fixedSubfield K p n) = p ^ n := by
  classical
  have hn : n ≠ 0 := NeZero.ne n
  have hf : (X ^ p ^ n - X : K[X]) ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero K hn hp.out.one_lt
  have hset : ((fixedSubfield K p n : Subfield K) : Set K) = (X ^ p ^ n - X : K[X]).rootSet K := by
    ext x
    simp [mem_rootSet, hf, sub_eq_zero]
  have hsep : (X ^ p ^ n - X : K[X]).Separable := galois_poly_separable p (p ^ n) (dvd_pow_self p hn)
  calc Nat.card (fixedSubfield K p n) = Nat.card ((X ^ p ^ n - X : K[X]).rootSet K) := by
        rw [← hset]; rfl
    _ = Fintype.card ((X ^ p ^ n - X : K[X]).rootSet K) := Nat.card_eq_fintype_card
    _ = (X ^ p ^ n - X : K[X]).natDegree :=
        card_rootSet_eq_natDegree hsep (IsAlgClosed.splits_domain _)
    _ = p ^ n := FiniteField.X_pow_card_pow_sub_X_natDegree_eq K hn hp.out.one_lt

/-- Uniqueness: every subfield of `K` with `p ^ n` elements is contained in `F_{p^n}` (so equals
it when `K` is algebraically closed, by `natCard_fixedSubfield`).
Catalogue: rt-not-standing-fields-primes. -/
theorem le_fixedSubfield {K : Type*} [Field K] (p n : ℕ) [Fact p.Prime] [CharP K p] [NeZero n]
    (S : Subfield K) [Finite S] (h : Nat.card S = p ^ n) : S ≤ fixedSubfield K p n := by
  intro x hx
  have := Fintype.ofFinite S
  have h' : (⟨x, hx⟩ : S) ^ Fintype.card S = ⟨x, hx⟩ := FiniteField.pow_card _
  rw [mem_fixedSubfield, ← h, Nat.card_eq_fintype_card]
  simpa only [SubmonoidClass.coe_pow] using congrArg Subtype.val h'

/-- Inside a finite extension `L` of `F_q`, the Frobenius `x ↦ x ^ q` fixes exactly
`F_q`.
Catalogue: rt-def-frobenius-automorphism. -/
theorem frobeniusAlgEquivOfAlgebraic_apply_eq_self_iff (K L : Type*) [Field K] [Fintype K]
    [Field L] [Algebra K L] [Finite L] (x : L) :
    frobeniusAlgEquivOfAlgebraic K L x = x ↔ x ∈ Set.range (algebraMap K L) := by
  have : Module.Finite K L := .of_finite
  constructor
  · intro hx
    rw [IsGalois.mem_range_algebraMap_iff_fixed]
    intro f
    obtain ⟨m, rfl⟩ := (bijective_frobeniusAlgEquivOfAlgebraic_pow K L).2 f
    simp only [AlgEquiv.coe_pow]
    exact Function.iterate_fixed hx _
  · rintro ⟨a, rfl⟩
    show algebraMap K L a ^ Fintype.card K = _
    rw [← map_pow, FiniteField.pow_card]

/-- Test (`rt-def-frobenius-automorphism-2`, the case `n = 1`): the Frobenius `x ↦ x ^ p` of
`F_p` is the identity.
Catalogue: rt-def-frobenius-automorphism-2. -/
theorem frobeniusAlgEquivOfAlgebraic_zmod (p : ℕ) [Fact p.Prime] :
    frobeniusAlgEquivOfAlgebraic (ZMod p) (ZMod p) = 1 :=
  AlgEquiv.ext fun x ↦ FiniteField.pow_card x

/-- The Frobenius of `F_{p^2}` over `F_p` is not the identity: it has order `2`.
Catalogue: rt-def-frobenius-automorphism-2. -/
theorem frobeniusAlgEquivOfAlgebraic_galoisField_two_ne_one (p : ℕ) [Fact p.Prime] :
    frobeniusAlgEquivOfAlgebraic (ZMod p) (GaloisField p 2) ≠ 1 := by
  intro h
  have h2 := orderOf_frobeniusAlgEquivOfAlgebraic (ZMod p) (GaloisField p 2)
  rw [h, orderOf_one, GaloisField.finrank p two_ne_zero] at h2
  exact absurd h2 (by decide)

end FiniteField.Sanity

namespace AddChar.Sanity

/-- Degenerate case: the transfer of `ψ` to the trivial extension `K/K` is `ψ` itself.
Catalogue: rt-def-additive-character-finite-field. -/
theorem compTrace_self {K R : Type*} [Field K] [CommMonoid R] (ψ : AddChar K R) :
    ψ.compTrace K = ψ := by
  ext x
  simp

/-- The transfer of a nontrivial additive character of `F_q` to a finite extension is
nontrivial.
Catalogue: rt-def-additive-character-finite-field. -/
theorem compTrace_ne_one {K L R : Type*} [Field K] [Finite K] [Field L] [Algebra K L] [Finite L]
    [CommMonoid R] {ψ : AddChar K R} (hψ : ψ ≠ 1) : ψ.compTrace L ≠ 1 := by
  have : Module.Finite K L := .of_finite
  obtain ⟨a, ha⟩ := AddChar.ne_one_iff.1 hψ
  obtain ⟨x, rfl⟩ := Algebra.trace_surjective K L a
  exact AddChar.ne_one_iff.2 ⟨x, by simpa using ha⟩

/-- Test (uniqueness): for `ψ` nontrivial, `a ↦ (x ↦ ψ_L(a x))` is injective.
Catalogue: rt-def-additive-character-finite-field. -/
theorem compTrace_mulShift_injective {K L R : Type*} [Field K] [Finite K] [Field L] [Algebra K L]
    [Finite L] [CommMonoid R] {ψ : AddChar K R} (hψ : ψ ≠ 1) :
    Function.Injective (ψ.compTrace L).mulShift :=
  to_mulShift_inj_of_isPrimitive (IsPrimitive.of_ne_one (compTrace_ne_one hψ))

/-- Test (existence and uniqueness), with complex values (the source's `Q̄_ℓ` is isomorphic to
`ℂ`): for `ψ` nontrivial every additive character of `L` is `x ↦ ψ_L(a x)` for a unique `a`.
Catalogue: rt-def-additive-character-finite-field. -/
theorem compTrace_mulShift_bijective {K L : Type*} [Field K] [Finite K] [Field L] [Algebra K L]
    [Finite L] {ψ : AddChar K ℂ} (hψ : ψ ≠ 1) : Function.Bijective (ψ.compTrace L).mulShift := by
  have := Fintype.ofFinite L
  rw [Fintype.bijective_iff_injective_and_card, AddChar.card_eq]
  exact ⟨compTrace_mulShift_injective hψ, rfl⟩

end AddChar.Sanity
