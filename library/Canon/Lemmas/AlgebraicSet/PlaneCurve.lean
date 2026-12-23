import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Minimal primes and dimensions for algebraic subsets of the affine plane

Facts about `MvPolynomial.zeroLocus` and `MvPolynomial.vanishingIdeal` that identify the
irreducible components of points, of the whole space and of plane curves, together with the
Krull dimensions of their coordinate rings. Everything is stated over Mathlib alone.
-/

namespace MvPolynomial

variable {σ : Type*} {K : Type*} [Field K]

/-! ### Points -/

/-- The only common zero of the polynomials vanishing at `x` is `x`. -/
theorem zeroLocus_vanishingIdeal_singleton (x : σ → K) :
    zeroLocus K (vanishingIdeal K {x}) = {x} := by
  ext y
  simp only [mem_zeroLocus_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    funext i
    have h1 := h (X i - C (x i)) ((mem_vanishingIdeal_singleton_iff x _).2 (by simp))
    simpa [sub_eq_zero] using h1
  · rintro rfl p hp
    exact (mem_vanishingIdeal_singleton_iff y p).1 hp

/-- The ideal of a point is its own unique minimal prime. -/
theorem minimalPrimes_vanishingIdeal_singleton (x : σ → K) :
    (vanishingIdeal K {x}).minimalPrimes = {vanishingIdeal K {x}} :=
  Ideal.minimalPrimes_eq_subsingleton_self

/-- The coordinate ring of a point has Krull dimension zero. -/
theorem ringKrullDim_quotient_vanishingIdeal_singleton (x : σ → K) :
    ringKrullDim (MvPolynomial σ K ⧸ vanishingIdeal K {x}) = 0 :=
  ringKrullDim_eq_zero_of_isField
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 inferInstance)

/-- A point lies in the zero locus of an ideal exactly when the ideal is contained in the
ideal of the point. -/
theorem mem_zeroLocus_iff_le_vanishingIdeal_singleton {I : Ideal (MvPolynomial σ K)}
    {x : σ → K} : x ∈ zeroLocus K I ↔ I ≤ vanishingIdeal K {x} :=
  ⟨fun hx p hp => (mem_vanishingIdeal_singleton_iff x p).2 (hx p hp),
    fun h p hp => (mem_vanishingIdeal_singleton_iff x p).1 (h hp)⟩

/-! ### General ideals -/

/-- The zero locus of an ideal is the union of the zero loci of its minimal primes. -/
theorem zeroLocus_eq_iUnion_minimalPrimes (I : Ideal (MvPolynomial σ K)) :
    zeroLocus K I = ⋃ P ∈ I.minimalPrimes, zeroLocus K P := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · intro hx
    obtain ⟨P, hP, hPx⟩ :=
      Ideal.exists_minimalPrimes_le (mem_zeroLocus_iff_le_vanishingIdeal_singleton.1 hx)
    exact ⟨P, hP, mem_zeroLocus_iff_le_vanishingIdeal_singleton.2 hPx⟩
  · rintro ⟨P, hP, hx⟩
    exact zeroLocus_anti_mono hP.1.2 hx

/-- The vanishing ideal of a union is the intersection of the vanishing ideals. -/
theorem vanishingIdeal_union (V W : Set (σ → K)) :
    vanishingIdeal K (V ∪ W) = vanishingIdeal K V ⊓ vanishingIdeal K W := by
  ext p
  simp only [mem_vanishingIdeal_iff, Set.mem_union, Ideal.mem_inf]
  exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

/-- The zero locus of a product of two polynomials is the union of their zero loci. -/
theorem zeroLocus_span_mul (f g : MvPolynomial σ K) :
    zeroLocus K (Ideal.span {f * g}) =
      zeroLocus K (Ideal.span {f}) ∪ zeroLocus K (Ideal.span {g}) := by
  ext x
  simp [zeroLocus_span, mul_eq_zero]

/-- A minimal prime of an intersection is a minimal prime of one of the two ideals. -/
theorem mem_minimalPrimes_of_mem_minimalPrimes_inf {R : Type*} [CommRing R] {I J P : Ideal R}
    (hP : P ∈ (I ⊓ J).minimalPrimes) : P ∈ I.minimalPrimes ∨ P ∈ J.minimalPrimes := by
  have hprime : P.IsPrime := hP.1.1
  rcases (Ideal.IsPrime.inf_le hprime).1 hP.1.2 with h | h
  · exact Or.inl ⟨⟨hprime, h⟩, fun Q hQ hQP => hP.2 ⟨hQ.1, inf_le_left.trans hQ.2⟩ hQP⟩
  · exact Or.inr ⟨⟨hprime, h⟩, fun Q hQ hQP => hP.2 ⟨hQ.1, inf_le_right.trans hQ.2⟩ hQP⟩

/-- A minimal prime of `I` is a minimal prime of `I ⊓ J` as soon as no prime over `J` lies
strictly inside it. -/
theorem mem_minimalPrimes_inf_of_mem_minimalPrimes {R : Type*} [CommRing R] {I J P : Ideal R}
    (hP : P ∈ I.minimalPrimes) (hJ : ∀ Q : Ideal R, Q.IsPrime → J ≤ Q → Q ≤ P → P ≤ Q) :
    P ∈ (I ⊓ J).minimalPrimes := by
  refine ⟨⟨hP.1.1, inf_le_left.trans hP.1.2⟩, fun Q hQ hQP => ?_⟩
  rcases (Ideal.IsPrime.inf_le hQ.1).1 hQ.2 with h | h
  · exact hP.2 ⟨hQ.1, h⟩ hQP
  · exact hJ Q hQ.1 h hQP

/-! ### The whole space -/

/-- Over an infinite field only the zero polynomial vanishes everywhere. -/
theorem vanishingIdeal_univ [Infinite K] : vanishingIdeal K (Set.univ : Set (σ → K)) = ⊥ := by
  ext p
  simp only [mem_vanishingIdeal_iff, Set.mem_univ, forall_true_left, Ideal.mem_bot]
  constructor
  · intro h
    exact MvPolynomial.funext fun x => by simpa [coe_aeval_eq_eval] using h x
  · rintro rfl x
    simp

/-- The polynomial ring in two variables over a field has Krull dimension two. -/
theorem ringKrullDim_fin_two : ringKrullDim (MvPolynomial (Fin 2) K) = 2 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

/-- The quotient of the polynomial ring in two variables by the zero ideal has Krull
dimension two. -/
theorem ringKrullDim_fin_two_quotient_bot :
    ringKrullDim (MvPolynomial (Fin 2) K ⧸ (⊥ : Ideal (MvPolynomial (Fin 2) K))) = 2 := by
  rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _), ringKrullDim_fin_two]

/-! ### Plane curves -/

/-- The ideal of a point of the plane has height at least two: it strictly contains the prime
ideal of the vertical line through the point. -/
theorem two_le_height_vanishingIdeal_singleton (x : Fin 2 → K) :
    2 ≤ (vanishingIdeal K {x}).height := by
  classical
  let φ : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
    aeval ![Polynomial.C (x 0), Polynomial.X]
  have hφx : ∀ p : MvPolynomial (Fin 2) K, Polynomial.eval (x 1) (φ p) = aeval x p := by
    intro p
    have h : ((Polynomial.aeval (x 1) : Polynomial K →ₐ[K] K).comp φ) = aeval x := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [φ]
    have h2 := congrArg (fun ψ : MvPolynomial (Fin 2) K →ₐ[K] K => ψ p) h
    simpa [Polynomial.coe_aeval_eq_eval] using h2
  let Q : Ideal (MvPolynomial (Fin 2) K) := RingHom.ker (φ : MvPolynomial (Fin 2) K →+* Polynomial K)
  have hQ : Q.IsPrime := RingHom.ker_isPrime _
  have h0 : (⊥ : Ideal (MvPolynomial (Fin 2) K)) < Q := by
    refine lt_of_le_of_ne bot_le fun h => ?_
    have hmem : (X 0 - C (x 0) : MvPolynomial (Fin 2) K) ∈ Q := by
      simp [Q, RingHom.mem_ker, φ]
    rw [← h, Ideal.mem_bot, sub_eq_zero] at hmem
    have h3 := congrArg (eval (fun _ => x 0 + 1)) hmem
    simp at h3
  have h1 : Q < vanishingIdeal K {x} := by
    refine lt_of_le_of_ne (fun p hp => ?_) fun h => ?_
    · rw [mem_vanishingIdeal_singleton_iff, ← hφx]
      have : φ p = 0 := hp
      simp [this]
    · have hmem : (X 1 - C (x 1) : MvPolynomial (Fin 2) K) ∈ Q := by
        rw [h, mem_vanishingIdeal_singleton_iff]
        simp
      have h3 : φ (X 1 - C (x 1)) = 0 := hmem
      simp only [φ, map_sub, aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        algHom_C, Polynomial.algebraMap_eq] at h3
      have h4 := congrArg (Polynomial.eval (x 1 + 1)) h3
      simp at h4
  have e0 : (⊥ : Ideal (MvPolynomial (Fin 2) K)).height < Q.height :=
    Ideal.height_strict_mono_of_isPrime_of_isPrime h0
  have e1 : Q.height < (vanishingIdeal K {x}).height :=
    Ideal.height_strict_mono_of_isPrime_of_isPrime h1
  have e2 : (1 : ℕ∞) ≤ Q.height := Order.one_le_iff_pos.2 (lt_of_le_of_lt zero_le e0)
  calc (2 : ℕ∞) = 1 + 1 := by norm_num
    _ ≤ Q.height + 1 := by gcongr
    _ ≤ (vanishingIdeal K {x}).height := Order.add_one_le_of_lt e1

/-! ### Prime ideals of the plane by the dimension of the coordinate ring -/

/-- A prime ideal whose coordinate ring has Krull dimension zero is maximal: if it has a zero
`x`, it is the ideal of the point `x`. -/
theorem eq_vanishingIdeal_singleton_of_ringKrullDim_eq_zero {P : Ideal (MvPolynomial σ K)}
    (hP : P.IsPrime) (hdim : ringKrullDim (MvPolynomial σ K ⧸ P) = 0) {x : σ → K}
    (hx : x ∈ zeroLocus K P) : P = vanishingIdeal K {x} := by
  have h0 : Ring.KrullDimLE 0 (MvPolynomial σ K ⧸ P) :=
    ringKrullDimZero_iff_ringKrullDim_eq_zero.2 hdim
  have hmax : P.IsMaximal :=
    Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.1 h0 P
      (by rw [Ideal.minimalPrimes_eq_subsingleton_self]; rfl)
  have hle : P ≤ vanishingIdeal K {x} := (mem_zeroLocus_iff_le_vanishingIdeal_singleton).1 hx
  have hne : vanishingIdeal K {x} ≠ ⊤ := by
    intro h
    have h1 : (1 : MvPolynomial σ K) ∈ vanishingIdeal K {x} := by rw [h]; trivial
    rw [mem_vanishingIdeal_singleton_iff] at h1
    simp at h1
  exact hmax.eq_of_le hne hle

/-- A non-zero prime ideal of the polynomial ring in two variables has a coordinate ring of Krull
dimension at most one. -/
theorem ringKrullDim_quotient_add_one_le_two {P : Ideal (MvPolynomial (Fin 2) K)}
    (hP : P ≠ ⊥) : ringKrullDim (MvPolynomial (Fin 2) K ⧸ P) + 1 ≤ 2 := by
  obtain ⟨g, hgP, hg⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  rw [← ringKrullDim_fin_two (K := K)]
  exact ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
    (mem_nonZeroDivisors_of_ne_zero hg) (Ideal.Quotient.eq_zero_iff_mem.2 hgP)

/-- A prime ideal of the polynomial ring in two variables whose coordinate ring has Krull
dimension two is the zero ideal. -/
theorem eq_bot_of_ringKrullDim_eq_two {P : Ideal (MvPolynomial (Fin 2) K)}
    (hdim : ringKrullDim (MvPolynomial (Fin 2) K ⧸ P) = 2) : P = ⊥ := by
  by_contra hP
  have h := ringKrullDim_quotient_add_one_le_two hP
  rw [hdim] at h
  exact absurd h (by decide)

/-- A prime ideal of the polynomial ring in two variables whose coordinate ring has Krull
dimension one is generated by one prime polynomial: an irreducible plane curve has one
equation. -/
theorem exists_prime_span_singleton_eq_of_ringKrullDim_eq_one
    {P : Ideal (MvPolynomial (Fin 2) K)} (hP : P.IsPrime)
    (hdim : ringKrullDim (MvPolynomial (Fin 2) K ⧸ P) = 1) :
    ∃ p : MvPolynomial (Fin 2) K, Prime p ∧ P = Ideal.span {p} := by
  have hbot : P ≠ ⊥ := by
    rintro rfl
    rw [ringKrullDim_fin_two_quotient_bot] at hdim
    exact absurd hdim (by decide)
  obtain ⟨g, hgP, hg⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨s, hs, hprod⟩ := UniqueFactorizationMonoid.exists_prime_factors g hg
  have hsP : s.prod ∈ P := by
    obtain ⟨u, hu⟩ := hprod.symm
    rw [← hu]
    exact P.mul_mem_right _ hgP
  obtain ⟨p, hps, hpP⟩ := (Ideal.IsPrime.multiset_prod_mem_iff_exists_mem hP s).1 hsP
  have hp : Prime p := hs p hps
  have hle : Ideal.span {p} ≤ P := (Ideal.span_singleton_le_iff_mem P).2 hpP
  refine ⟨p, hp, le_antisymm ?_ hle⟩
  by_contra hnot
  obtain ⟨h, hhP, hh⟩ := Set.not_subset.1 hnot
  have hprime : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  have hdom : IsDomain (MvPolynomial (Fin 2) K ⧸ Ideal.span {p}) :=
    (Ideal.Quotient.isDomain_iff_prime _).2 hprime
  have hh0 : Ideal.Quotient.mk (Ideal.span {p}) h ≠ 0 := fun e =>
    hh (Ideal.Quotient.eq_zero_iff_mem.1 e)
  have h1 : ringKrullDim (MvPolynomial (Fin 2) K ⧸ P) + 1 ≤
      ringKrullDim (MvPolynomial (Fin 2) K ⧸ Ideal.span {p}) :=
    ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hle)
      (Ideal.Quotient.factor_surjective hle) (mem_nonZeroDivisors_of_ne_zero hh0)
      (by rw [Ideal.Quotient.factor_mk]; exact Ideal.Quotient.eq_zero_iff_mem.2 hhP)
  have h2 : ringKrullDim (MvPolynomial (Fin 2) K ⧸ Ideal.span {p}) + 1 ≤ 2 :=
    ringKrullDim_quotient_add_one_le_two (fun e => hp.ne_zero (by
      have : p ∈ (⊥ : Ideal (MvPolynomial (Fin 2) K)) := e ▸ Ideal.mem_span_singleton_self p
      simpa using this))
  rw [hdim] at h1
  have h3 : ((1 : WithBot ℕ∞) + 1) + 1 ≤ 2 := le_trans (by gcongr) h2
  exact absurd h3 (by decide)

/-- Two irreducible components through one point, one of which is that point, coincide. -/
theorem eq_of_mem_minimalPrimes_of_ringKrullDim_eq_zero {I P Q : Ideal (MvPolynomial σ K)}
    (hP : P ∈ I.minimalPrimes) (hQ : Q ∈ I.minimalPrimes)
    (hdim : ringKrullDim (MvPolynomial σ K ⧸ P) = 0) {x : σ → K} (hxP : x ∈ zeroLocus K P)
    (hxQ : x ∈ zeroLocus K Q) : P = Q := by
  have h1 := eq_vanishingIdeal_singleton_of_ringKrullDim_eq_zero hP.1.1 hdim hxP
  have h2 : Q ≤ P := h1 ▸ (mem_zeroLocus_iff_le_vanishingIdeal_singleton).1 hxQ
  exact le_antisymm (hP.2 hQ.1 h2) h2

/-- If the whole plane is an irreducible component, it is the only one. -/
theorem eq_of_mem_minimalPrimes_of_ringKrullDim_eq_two {I P Q : Ideal (MvPolynomial (Fin 2) K)}
    (hP : P ∈ I.minimalPrimes) (hQ : Q ∈ I.minimalPrimes)
    (hdim : ringKrullDim (MvPolynomial (Fin 2) K ⧸ P) = 2) : P = Q := by
  have h1 : P = ⊥ := eq_bot_of_ringKrullDim_eq_two hdim
  have h2 : P ≤ Q := h1 ▸ bot_le
  exact le_antisymm h2 (hQ.2 hP.1 h2)

/-- The zero set of a finite product of polynomials is the union of their zero sets. -/
theorem zeroLocus_span_prod {ι : Type*} (s : Finset ι) (g : ι → MvPolynomial σ K) :
    zeroLocus K (Ideal.span {∏ i ∈ s, g i}) = ⋃ i ∈ s, zeroLocus K (Ideal.span {g i}) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext x
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, zeroLocus_span_mul, ih, Finset.set_biUnion_insert]

/-! ### Curves over an algebraically closed field -/

variable [IsAlgClosed K]

/-- Over an algebraically closed field a proper ideal has a zero. -/
theorem zeroLocus_nonempty_of_ne_top [Finite σ] {I : Ideal (MvPolynomial σ K)} (hI : I ≠ ⊤) :
    (zeroLocus K I).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have h1 := vanishingIdeal_zeroLocus_eq_radical (K := K) I
  rw [h, vanishingIdeal_empty] at h1
  exact hI (Ideal.radical_eq_top.1 h1.symm)

/-- The coordinate ring of an irreducible plane curve has Krull dimension one. -/
theorem ringKrullDim_quotient_span_singleton_of_prime {p : MvPolynomial (Fin 2) K}
    (hp : Prime p) : ringKrullDim (MvPolynomial (Fin 2) K ⧸ Ideal.span {p}) = 1 := by
  have hle : ringKrullDim (MvPolynomial (Fin 2) K ⧸ Ideal.span {p}) + 1 ≤ 2 := by
    rw [← ringKrullDim_fin_two (K := K)]
    exact ringKrullDim_quotient_succ_le_of_nonZeroDivisor
      (mem_nonZeroDivisors_of_ne_zero hp.ne_zero)
  have hne : Ideal.span {p} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact hp.not_isUnit
  obtain ⟨x, hx⟩ := zeroLocus_nonempty_of_ne_top hne
  have hpx : p ∈ vanishingIdeal K {x} :=
    (mem_vanishingIdeal_singleton_iff x p).2 (hx p (Ideal.mem_span_singleton_self p))
  have hge : (2 : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin 2) K ⧸ Ideal.span {p}) + 1 := by
    refine le_trans ?_ (Ideal.height_le_ringKrullDim_quotient_add_one hpx)
    have h2 : ((2 : ℕ∞) : WithBot ℕ∞) ≤ ((vanishingIdeal K {x}).height : WithBot ℕ∞) :=
      WithBot.coe_le_coe.2 (two_le_height_vanishingIdeal_singleton x)
    exact h2
  have heq : ringKrullDim (MvPolynomial (Fin 2) K ⧸ Ideal.span {p}) + 1 = 2 :=
    le_antisymm hle hge
  generalize ringKrullDim (MvPolynomial (Fin 2) K ⧸ Ideal.span {p}) = d at heq
  induction d using WithBot.recBotCoe with
  | bot => simp at heq
  | coe e =>
    have h2 : e + 1 = 2 := by
      have h : ((e + 1 : ℕ∞) : WithBot ℕ∞) = ((2 : ℕ∞) : WithBot ℕ∞) := heq
      exact WithBot.coe_injective h
    have h3 : e = 1 := by
      induction e using ENat.recTopCoe with
      | top => simp at h2
      | coe n =>
        have h4 : n + 1 = 2 := by exact_mod_cast h2
        have h5 : n = 1 := by omega
        simp [h5]
    rw [h3]
    rfl

/-- Every minimal prime over a non-zero polynomial in two variables has a coordinate ring of
Krull dimension one: a plane curve is pure of dimension one. -/
theorem ringKrullDim_quotient_of_mem_minimalPrimes_span_singleton {f : MvPolynomial (Fin 2) K}
    (hf : f ≠ 0) {P : Ideal (MvPolynomial (Fin 2) K)}
    (hP : P ∈ (Ideal.span {f}).minimalPrimes) :
    ringKrullDim (MvPolynomial (Fin 2) K ⧸ P) = 1 := by
  obtain ⟨s, hs, hprod⟩ := UniqueFactorizationMonoid.exists_prime_factors f hf
  have hprime : P.IsPrime := hP.1.1
  have hfP : f ∈ P := hP.1.2 (Ideal.mem_span_singleton_self f)
  have hsP : s.prod ∈ P := by
    obtain ⟨u, hu⟩ := hprod.symm
    rw [← hu]
    exact P.mul_mem_right _ hfP
  obtain ⟨p, hps, hpP⟩ := (Ideal.IsPrime.multiset_prod_mem_iff_exists_mem hprime s).1 hsP
  have hpprime : Prime p := hs p hps
  have hspan : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hpprime.ne_zero).2 hpprime
  have hle : Ideal.span {f} ≤ Ideal.span {p} := by
    rw [Ideal.span_singleton_le_span_singleton]
    exact (Multiset.dvd_prod hps).trans hprod.dvd
  have hpP' : Ideal.span {p} ≤ P := (Ideal.span_singleton_le_iff_mem P).2 hpP
  have heq : P = Ideal.span {p} := le_antisymm (hP.2 ⟨hspan, hle⟩ hpP') hpP'
  rw [heq]
  exact ringKrullDim_quotient_span_singleton_of_prime hpprime

end MvPolynomial
