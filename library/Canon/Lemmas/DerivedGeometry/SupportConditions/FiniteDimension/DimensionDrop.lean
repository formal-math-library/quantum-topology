/-
Bounds on dimension used in the induction on the dimension of the objects.
-/
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# Dropping the dimension

The dimension drops on passing to the quotient by an ideal in no minimal prime, the annihilator
of a finitely generated module which vanishes at a prime is not in that prime, and algebras of
finite type over a field have finite dimension.

## Main results

* `ringKrullDim_quotient_lt_of_forall_not_le`
* `Module.exists_annihilator_notMem`
* `Algebra.FiniteType.exists_ringKrullDim_lt`
* `Ideal.height_le_of_ringKrullDim_lt`
-/

universe u v

variable {A : Type u} [CommRing A]

/-- The dimension drops on the quotient by an ideal in no minimal prime. -/
theorem ringKrullDim_quotient_succ_le_of_forall_not_le {J : Ideal A}
    (hJ : ∀ p ∈ minimalPrimes A, ¬ J ≤ p) : ringKrullDim (A ⧸ J) + 1 ≤ ringKrullDim A := by
  by_cases hJ' : J = ⊤
  · rw [hJ', ringKrullDim_eq_bot_of_subsingleton]
    simp
  have : Nonempty (PrimeSpectrum.zeroLocus (R := A) J) := by
    rwa [Set.nonempty_coe_sort, Set.nonempty_iff_ne_empty, ne_eq,
      PrimeSpectrum.zeroLocus_empty_iff_eq_top]
  have := Ideal.Quotient.nontrivial_iff.mpr hJ'
  have := (Ideal.Quotient.mk J).domain_nontrivial
  rw [ringKrullDim_quotient, Order.krullDim_eq_iSup_length, ringKrullDim,
    Order.krullDim_eq_iSup_length, ← WithBot.coe_one, ← WithBot.coe_add,
    ENat.iSup_add, WithBot.coe_le_coe, iSup_le_iff]
  intro l
  obtain ⟨p, hp, hle⟩ := Ideal.exists_minimalPrimes_le (J := l.head.1.asIdeal) bot_le
  let q : PrimeSpectrum A := ⟨p, hp.1.1⟩
  have hlt : q < l.head := lt_of_le_of_ne hle fun h =>
    hJ p hp (by simpa [← h, q] using l.head.2)
  refine le_trans ?_ (le_iSup _ ((l.map Subtype.val (fun _ _ ↦ id)).cons q hlt))
  simp [RelSeries.cons, LTSeries.map]

/-- A ring of dimension less than `n + 1` has quotients of dimension less than `n` by ideals in
no minimal prime. -/
theorem ringKrullDim_quotient_lt_of_forall_not_le {J : Ideal A}
    (hJ : ∀ p ∈ minimalPrimes A, ¬ J ≤ p) {n : ℕ} (hA : ringKrullDim A < n + 1) :
    ringKrullDim (A ⧸ J) < n :=
  lt_of_add_lt_add_right ((ringKrullDim_quotient_succ_le_of_forall_not_le hJ).trans_lt hA)

/-- In a ring of dimension less than `n + 1` every prime has height at most `n`. -/
theorem Ideal.height_le_of_ringKrullDim_lt {n : ℕ} (hA : ringKrullDim A < n + 1) (q : Ideal A)
    [q.IsPrime] : q.height ≤ n := by
  have h := (Ideal.height_le_ringKrullDim_of_isPrime (I := q)).trans_lt hA
  have h' : q.height < (n : ℕ∞) + 1 := by exact_mod_cast h
  exact Order.le_of_lt_add_one h'

/-- If every element of a finite module is killed outside a prime, so is the whole module. -/
theorem Module.exists_annihilator_notMem {M : Type v} [AddCommGroup M] [Module A M]
    [Module.Finite A M] (q : Ideal A) [q.IsPrime] (h : ∀ x : M, ∃ a ∉ q, a • x = 0) :
    ∃ a ∈ Module.annihilator A M, a ∉ q := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := M)
  choose a ha hax using h
  refine ⟨∏ x ∈ s, a x, Module.mem_annihilator.2 fun m => ?_, fun hq => ?_⟩
  · have hm : m ∈ Submodule.span A (s : Set M) := hs ▸ Submodule.mem_top
    refine Submodule.span_induction (fun x hx => ?_) (smul_zero _)
      (fun x y _ _ hx hy => by rw [smul_add, hx, hy, add_zero])
      (fun c x _ hx => by rw [smul_comm, hx, smul_zero]) hm
    classical
    rw [← Finset.prod_erase_mul s a hx, mul_smul, hax, smul_zero]
  · obtain ⟨x, -, hx⟩ := (‹q.IsPrime›.prod_mem_iff).1 hq
    exact ha x hx

/-- An algebra of finite type over a field has finite dimension. -/
theorem Algebra.FiniteType.exists_ringKrullDim_lt (k : Type v) [Field k] [Algebra k A]
    [Algebra.FiniteType k A] : ∃ n : ℕ, ringKrullDim A < n := by
  obtain ⟨m, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 ‹Algebra.FiniteType k A›
  refine ⟨m + 1, (ringKrullDim_le_of_surjective f.toRingHom hf).trans_lt ?_⟩
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
    Nat.card_fin]
  exact_mod_cast Nat.lt_succ_self m
