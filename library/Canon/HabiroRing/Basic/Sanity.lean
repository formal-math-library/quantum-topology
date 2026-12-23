/-
Tests for the Habiro ring and its evaluation maps.
-/
import Canon.HabiroRing.Basic
import Canon.Lemmas.HabiroRing.Basic
import Canon.Lemmas.HabiroRing.Injective
import Canon.NumberTheory.HabiroRing.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for `HabiroRingB` and `HabiroRingB.eval`

* The ring: the compatibility of components, the universal property of the inverse limit,
  `ℤ[q]` as a proper subring, the unit `q`, the series `∑ (q)_n`, the presentation of every
  element as `∑ aₙ (q)_n`, the absence of zero divisors, the embedding in `ℤ[[q - 1]]` and the
  injective expansions in powers of `q - ζ`.
* Evaluation: `f(q) ↦ f(ζ)` on polynomials, independence of the level, vanishing of `(q)_n`,
  surjectivity onto `ℤ[ζ]`, values of `∑ (q)_n` at `1`, `-1` and `i`, injectivity of the
  evaluation on sets of roots of unity with a limit point and its failure on finite sets.
* Agreement of both with `HabiroRing` and `HabiroRing.evalRootOfUnity`.
-/

namespace HabiroRingB

open Polynomial

/-! ### The ring -/

/-- The components of an element are compatible with the projections between the quotients. -/
theorem proj_compatible (x : HabiroRingB) {m n : ℕ} (h : m ≤ n) :
    Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.mpr h))) (proj n x) =
      proj m x :=
  factor_proj h x

/-- An element of the Habiro ring is determined by its components. -/
theorem eq_of_proj_eq {x y : HabiroRingB} (h : ∀ n, proj n x = proj n y) : x = y :=
  ext h

/-- Universal property of the inverse limit, on elements: every family of classes `g n` modulo
`(q)_n` such that any polynomial representing `g n` also represents `g m` for `m ≤ n` comes
from exactly one element of the Habiro ring. -/
theorem existsUnique_proj_eq (g : ∀ n : ℕ, ℤ[X] ⧸ Ideal.span {qPochhammer n})
    (hg : ∀ m n : ℕ, m ≤ n → ∀ p : ℤ[X], g n = Ideal.Quotient.mk _ p →
      g m = Ideal.Quotient.mk _ p) :
    ∃! x : HabiroRingB, ∀ n, proj n x = g n := by
  refine ⟨⟨g, fun m n h => ?_⟩, fun n => rfl, fun y hy => ext fun n => hy n⟩
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (g n)
  rw [← hp, Ideal.Quotient.factor_mk]
  exact (hg m n h p hp.symm).symm

/-- A family that is not compatible is not an element: no element has the class of `0` as its
component modulo `(q)_1 = 1 - q` and the class of `1` as its component modulo `(q)_2`. -/
theorem not_exists_proj_one_eq_zero_and_proj_two_eq_one :
    ¬ ∃ x : HabiroRingB, proj 1 x = 0 ∧ proj 2 x = 1 := by
  rintro ⟨x, h1, h2⟩
  have h := proj_eq_mk_of_le (m := 1) (n := 2) (by norm_num) (p := 1) (by rw [h2, map_one])
  rw [h1] at h
  have h' : (1 : ℤ[X]) ∈ Ideal.span {qPochhammer 1} :=
    Ideal.Quotient.eq_zero_iff_mem.mp h.symm
  have h'' := aeval_eq_zero_of_mem_span_qPochhammer (ζ := (1 : ℤ)) IsOfFinOrder.one (by simp) h'
  simp at h''

/-- Membership in the subring, in terms of representatives: a family of classes `f n` modulo
`(q)_n` belongs to the Habiro ring exactly when every polynomial representing `f n` also
represents `f m`, for all `m ≤ n`. -/
theorem mem_habiroRing_iff (f : ∀ n : ℕ, ℤ[X] ⧸ Ideal.span {qPochhammer n}) :
    f ∈ HabiroRingB ↔ ∀ m n : ℕ, m ≤ n → ∀ p : ℤ[X], f n = Ideal.Quotient.mk _ p →
      f m = Ideal.Quotient.mk _ p := by
  refine ⟨fun hf m n h p hp => ?_, fun hf m n h => ?_⟩
  · rw [← hf m n h, hp, Ideal.Quotient.factor_mk]
  · obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (f n)
    rw [← hp, Ideal.Quotient.factor_mk]
    exact (hf m n h p hp.symm).symm

/-- The family with the class of `1` modulo `(q)_2` and the class of `0` at every other level is
not compatible, so it is not in the Habiro ring. -/
theorem ite_not_mem_habiroRing :
    (fun n => if n = 2 then 1 else 0 : ∀ n : ℕ, ℤ[X] ⧸ Ideal.span {qPochhammer n}) ∉
      HabiroRingB :=
  fun h => not_exists_proj_one_eq_zero_and_proj_two_eq_one ⟨⟨_, h⟩, rfl, rfl⟩

/-- The family of the classes of one polynomial is in the Habiro ring, and it is the image of
that polynomial: the component of index `n` of `ofPolynomial p` is the class of `p` modulo
`(q)_n`. -/
theorem mk_mem_habiroRing_and_proj_ofPolynomial_eq (p : ℤ[X]) :
    (fun n => Ideal.Quotient.mk (Ideal.span {qPochhammer n}) p) ∈ HabiroRingB ∧
      ∀ n, proj n (ofPolynomial p) = Ideal.Quotient.mk (Ideal.span {qPochhammer n}) p :=
  ⟨(ofPolynomial p).2, fun n => proj_ofPolynomial n p⟩

/-- The ring operations are those of the product ring: the components of a sum and of a
product are the sum and the product of the components. -/
theorem proj_add_and_proj_mul (x y : HabiroRingB) (n : ℕ) :
    proj n (x + y) = proj n x + proj n y ∧ proj n (x * y) = proj n x * proj n y ∧
      proj n 1 = 1 :=
  ⟨map_add _ x y, map_mul _ x y, map_one _⟩

/-- The projections onto the quotients `ℤ[q]/((q)_n)` are surjective ring homomorphisms. -/
theorem proj_onto (n : ℕ) : Function.Surjective (proj n) :=
  proj_surjective n

/-- The level-zero quotient is the zero ring, since `(q)_0 = 1`. -/
theorem proj_zero_eq (x y : HabiroRingB) : proj 0 x = proj 0 y := by
  obtain ⟨p, hp⟩ := exists_proj_eq_mk x 0
  obtain ⟨r, hr⟩ := exists_proj_eq_mk y 0
  rw [hp, hr, Ideal.Quotient.eq]
  simp [qPochhammer_zero, Ideal.span_singleton_one]

/-- `ℤ[q]` is a subring of the Habiro ring: the canonical map is injective. -/
theorem ofPolynomial_inj : Function.Injective ofPolynomial :=
  ofPolynomial_injective

/-- The image of `(q)_n` is not zero, but all its components up to level `n` vanish:
`(q)_n → 0` in the Habiro ring. -/
theorem ofPolynomial_qPochhammer_ne_zero_and_proj_eq_zero (n : ℕ) :
    ofPolynomial (qPochhammer n) ≠ 0 ∧ ∀ m ≤ n, proj m (ofPolynomial (qPochhammer n)) = 0 := by
  refine ⟨fun h => ?_, fun m hm => proj_ofPolynomial_qPochhammer hm⟩
  have h0 : qPochhammer n = 0 := ofPolynomial_injective (by rw [h, map_zero])
  have h1 := coeff_zero_qPochhammer' n
  rw [h0] at h1
  simp at h1

/-- The partial sums of `∑ₖ aₖ (q)_k` represent its components. -/
theorem proj_ofSeries_eq (a : ℕ → ℤ[X]) (n : ℕ) :
    proj n (ofSeries a) = Ideal.Quotient.mk _ (∑ k ∈ Finset.range n, a k * qPochhammer k) :=
  rfl

/-- A series with finitely many terms is a polynomial: `∑ₖ aₖ (q)_k` with `aₖ = 0` for `k ≥ N`
is the image of the polynomial `∑_{k < N} aₖ (q)_k`. -/
theorem ofSeries_eq_ofPolynomial (a : ℕ → ℤ[X]) (N : ℕ) (ha : ∀ k, N ≤ k → a k = 0) :
    ofSeries a = ofPolynomial (∑ k ∈ Finset.range N, a k * qPochhammer k) := by
  refine ext fun n => ?_
  rw [proj_ofSeries, proj_ofPolynomial, Ideal.Quotient.eq]
  rcases le_total n N with h | h
  · rw [← Finset.sum_range_add_sum_Ico _ h, sub_add_cancel_left]
    exact neg_mem <| sum_mem fun k hk => Ideal.mul_mem_left _ _ <|
      Ideal.mem_span_singleton.mpr <| qPochhammer_dvd_qPochhammer (Finset.mem_Ico.mp hk).1
  · rw [← Finset.sum_range_add_sum_Ico _ h, add_sub_cancel_left]
    exact sum_mem fun k hk => by simp [ha k (Finset.mem_Ico.mp hk).1]

/-- Every element of the Habiro ring is a series `∑ₙ aₙ (q)_n` with polynomial coefficients. -/
theorem ofSeries_surjective : Function.Surjective ofSeries := fun x => by
  obtain ⟨a, rfl⟩ := exists_eq_ofSeries x
  exact ⟨a, rfl⟩

/-- The presentation as a series is not unique: `q^(n+1) (q)_n = (q)_n - (q)_{n+1}`, so the
series with the single term `q (q)_0` and the one with the two terms `(q)_0 - (q)_1` agree. -/
theorem ofSeries_not_injective : ¬ Function.Injective ofSeries := by
  intro h
  have key : ofSeries (fun k => if k = 0 then X else 0) =
      ofSeries (fun k => if k = 0 then 1 else if k = 1 then -1 else 0) := by
    rw [ofSeries_eq_ofPolynomial _ 2 (fun k hk => by simp [show k ≠ 0 by omega]),
      ofSeries_eq_ofPolynomial _ 2 (fun k hk => by
        simp [show k ≠ 0 by omega, show k ≠ 1 by omega])]
    congr 1
    simp [Finset.sum_range_succ, qPochhammer_succ]
  have := congrFun (h key) 0
  simp at this
  have h1 := congrArg (fun p : ℤ[X] => p.coeff 0) this
  simp at h1

/-- `q` is invertible in the Habiro ring, with inverse `∑ₙ qⁿ (q)_n`. -/
theorem ofPolynomial_X_mul_ofSeries : ofPolynomial X * ofSeries (fun n => X ^ n) = 1 :=
  ofPolynomial_X_mul_ofSeries_X_pow

/-- `q` is a unit of the Habiro ring, although it is not a unit of `ℤ[q]`. -/
theorem isUnit_ofPolynomial_X_and_not_isUnit_X : IsUnit (ofPolynomial X) ∧ ¬ IsUnit (X : ℤ[X]) :=
  ⟨isUnit_ofPolynomial_X, not_isUnit_X⟩

/-- The Habiro ring is strictly larger than `ℤ[q]`: the canonical map is not surjective. -/
theorem ofPolynomial_not_surjective : ¬ Function.Surjective ofPolynomial := by
  intro h
  obtain ⟨p, hp⟩ := h (ofSeries fun n => X ^ n)
  have h1 : ofPolynomial (X * p) = ofPolynomial 1 := by
    rw [map_mul, hp, ofPolynomial_X_mul_ofSeries_X_pow, map_one]
  exact not_isUnit_X (IsUnit.of_mul_eq_one p (ofPolynomial_injective h1))

/-- `1 - q` is not invertible in the Habiro ring (it vanishes at `q = 1`), so `1/(1 - q)` is
not an element. -/
theorem not_isUnit_ofPolynomial_one_sub_X : ¬ IsUnit (ofPolynomial (1 - X)) := by
  intro h
  have h1 := h.map (eval (1 : ℤ) IsOfFinOrder.one)
  rw [eval_ofPolynomial] at h1
  simp at h1

/-- The Habiro ring has no zero divisors. -/
theorem mul_eq_zero_iff_eq_zero_or_eq_zero (x y : HabiroRingB) :
    x * y = 0 ↔ x = 0 ∨ y = 0 :=
  mul_eq_zero

/-- The Habiro ring embeds in `ℤ[[q - 1]]`, compatibly with `f(q) ↦ f(1 + X)` on polynomials. -/
theorem exists_injective_ringHom_powerSeries :
    ∃ φ : HabiroRingB →+* PowerSeries ℤ, Function.Injective φ ∧
      ∀ p : ℤ[X], φ (ofPolynomial p) = ((p.comp (X + 1) : ℤ[X]) : PowerSeries ℤ) := by
  refine ⟨taylor (1 : ℤ) IsOfFinOrder.one, taylor_injective IsOfFinOrder.one, fun p => ?_⟩
  rw [taylor_ofPolynomial, Polynomial.taylor_apply]
  simp

/-- Every element of the Habiro ring has a power series expansion in `q - ζ` at each root of
unity `ζ` of an integral domain of characteristic zero, and the expansion determines the element:
there is an injective ring homomorphism to the power series over the domain which sends a
polynomial `f(q)` to `f(X + ζ)`. -/
theorem exists_injective_ringHom_powerSeries_of_isOfFinOrder {A : Type*} [CommRing A]
    [IsDomain A] [CharZero A] {ζ : A} (hζ : IsOfFinOrder ζ) :
    ∃ φ : HabiroRingB →+* PowerSeries A, Function.Injective φ ∧
      ∀ p : ℤ[X], φ (ofPolynomial p) =
        (((p.map (Int.castRingHom A)).comp (X + C ζ) : A[X]) : PowerSeries A) :=
  ⟨taylor ζ hζ, taylor_injective hζ, fun p => by
    rw [taylor_ofPolynomial, Polynomial.taylor_apply]⟩

/-- `2` is not invertible in the Habiro ring: it is not an algebra over `ℚ`. -/
theorem not_isUnit_two : ¬ IsUnit (2 : HabiroRingB) := by
  intro h
  have h1 := h.map (eval (1 : ℤ) IsOfFinOrder.one)
  rw [map_ofNat] at h1
  exact absurd (Int.isUnit_iff.mp h1) (by norm_num)

/-! ### Evaluation at roots of unity -/

section Eval

variable {A : Type*} [CommRing A] {ζ : A}

/-- On polynomials `ev_ζ` is the evaluation `f(q) ↦ f(ζ)`. -/
theorem eval_ofPolynomial_eq (hζ : IsOfFinOrder ζ) (p : ℤ[X]) :
    eval ζ hζ (ofPolynomial p) = aeval ζ p :=
  eval_ofPolynomial hζ p

/-- `ev_ζ` may be computed from any component of level `n ≥ ord(ζ)` and any polynomial
representing that component. -/
theorem eval_eq_aeval_of_le (hζ : IsOfFinOrder ζ) {n : ℕ} (hn : orderOf ζ ≤ n) {x : HabiroRingB}
    {p : ℤ[X]} (hp : proj n x = Ideal.Quotient.mk _ p) : eval ζ hζ x = aeval ζ p :=
  eval_eq_aeval hζ hn hp

/-- `ev_ζ((q)_n) = 0` for `n ≥ ord(ζ)`. -/
theorem eval_ofPolynomial_qPochhammer (hζ : IsOfFinOrder ζ) {n : ℕ} (hn : orderOf ζ ≤ n) :
    eval ζ hζ (ofPolynomial (qPochhammer n)) = 0 := by
  rw [eval_ofPolynomial]
  exact aeval_qPochhammer_eq_zero (orderOf_pos_iff.mpr hζ) hn (pow_orderOf_eq_one ζ)

/-- `ev_ζ(q) = ζ`. -/
theorem eval_ofPolynomial_X (hζ : IsOfFinOrder ζ) : eval ζ hζ (ofPolynomial X) = ζ := by
  simp

/-- `ev_ζ` of a series `∑ₙ aₙ (q)_n` is the finite sum `∑_{n < ord ζ} aₙ(ζ) (q)_n(ζ)`. -/
theorem eval_ofSeries_eq (hζ : IsOfFinOrder ζ) (a : ℕ → ℤ[X]) :
    eval ζ hζ (ofSeries a) =
      ∑ n ∈ Finset.range (orderOf ζ), aeval ζ (a n) * aeval ζ (qPochhammer n) :=
  eval_ofSeries hζ a

/-- The image of `ev_ζ` is the subring `ℤ[ζ]` generated by `ζ`: `ev_ζ` is a ring homomorphism
from the Habiro ring onto `ℤ[ζ]`. -/
theorem range_eval_eq_adjoin (hζ : IsOfFinOrder ζ) :
    Set.range (eval ζ hζ) = (Algebra.adjoin ℤ {ζ} : Set A) :=
  range_eval hζ

/-- Evaluation commutes with ring homomorphisms: `φ(ev_ζ(x)) = ev_{φ(ζ)}(x)`. In particular
the values at conjugate roots of unity are conjugate. -/
theorem map_eval_eq {B : Type*} [CommRing B] (φ : A →+* B) (hζ : IsOfFinOrder ζ)
    (hφζ : IsOfFinOrder (φ ζ)) (x : HabiroRingB) : φ (eval ζ hζ x) = eval (φ ζ) hφζ x :=
  map_eval φ hζ hφζ x

/-- The case `A = ℤ[ζ]`: at `ζ` as an element of the subring `ℤ[ζ]` of `A` that it generates,
`ev_ζ` is a homomorphism into `ℤ[ζ]`, and composing it with the inclusion of `ℤ[ζ]` in `A` gives
the evaluation valued in `A`. -/
theorem coe_eval_adjoin (hζ : IsOfFinOrder ζ)
    (hζ' : IsOfFinOrder (⟨ζ, Algebra.self_mem_adjoin_singleton ℤ ζ⟩ : Algebra.adjoin ℤ {ζ}))
    (x : HabiroRingB) :
    ((eval (⟨ζ, Algebra.self_mem_adjoin_singleton ℤ ζ⟩ : Algebra.adjoin ℤ {ζ}) hζ' x :
      Algebra.adjoin ℤ {ζ}) : A) = eval ζ hζ x :=
  map_eval (Algebra.adjoin ℤ {ζ}).val.toRingHom hζ' hζ x

/-- The value of `q⁻¹ = ∑ₙ qⁿ (q)_n` at `ζ` is the inverse of `ζ`. -/
theorem mul_eval_ofSeries_X_pow_eq_one (hζ : IsOfFinOrder ζ) :
    ζ * eval ζ hζ (ofSeries fun n => X ^ n) = 1 :=
  mul_eval_ofSeries_X_pow hζ

/-- An element vanishing at infinitely many roots of unity `ζ` adjacent to a root of unity
`ξ` (that is, with `ζ ξ⁻¹` of prime power order) of a field of characteristic zero is zero:
evaluation on a set of roots of unity with a limit point is injective. -/
theorem eq_zero_of_eval_eq_zero_of_infinite_adjacent {K : Type*} [Field K] [CharZero K]
    {Z' : Set K} {ξ : K} (hξ : IsOfFinOrder ξ)
    (hlim : {ζ | ζ ∈ Z' ∧ IsOfFinOrder ζ ∧
      ∃ p e : ℕ, p.Prime ∧ orderOf (ζ * ξ⁻¹) = p ^ e}.Infinite)
    {f : HabiroRingB} (h : ∀ ζ ∈ Z', ∀ hζ : IsOfFinOrder ζ, eval ζ hζ f = 0) : f = 0 :=
  eq_zero_of_forall_eval_eq_zero hξ hlim h

end Eval

/-- An element of the Habiro ring is determined by its values at infinitely many roots of unity
of prime order: one vanishing at all of them is zero. -/
theorem eq_zero_of_eval_eq_zero_of_infinite_prime_order {K : Type*} [Field K] [CharZero K]
    {Z' : Set K} (hZ : Z'.Infinite) (hprime : ∀ ζ ∈ Z', (orderOf ζ).Prime) {f : HabiroRingB}
    (h : ∀ ζ ∈ Z', ∀ hζ : IsOfFinOrder ζ, eval ζ hζ f = 0) : f = 0 := by
  refine eq_zero_of_forall_eval_eq_zero (ξ := 1) IsOfFinOrder.one (hZ.mono fun ζ hζ => ?_) h
  exact ⟨hζ, orderOf_pos_iff.mp (hprime ζ hζ).pos, orderOf ζ, 1, hprime ζ hζ, by simp⟩

/-- An element of the Habiro ring is determined by its values at the complex roots of unity:
the map `f ↦ (f(ζ))_ζ` is injective. -/
theorem eq_of_forall_eval_complex_eq {f g : HabiroRingB}
    (h : ∀ (ζ : ℂ) (hζ : IsOfFinOrder ζ), eval ζ hζ f = eval ζ hζ g) : f = g :=
  eq_of_forall_eval_eq h

/-- Finitely many roots of unity do not determine an element: the nonzero element `(q)_N`
vanishes at all complex roots of unity of order at most `N`. -/
theorem exists_ne_zero_forall_eval_eq_zero (N : ℕ) : ∃ f : HabiroRingB, f ≠ 0 ∧
    ∀ (ζ : ℂ) (hζ : IsOfFinOrder ζ), orderOf ζ ≤ N → eval ζ hζ f = 0 :=
  ⟨ofPolynomial (qPochhammer N), (ofPolynomial_qPochhammer_ne_zero_and_proj_eq_zero N).1,
    fun _ hζ hN => eval_ofPolynomial_qPochhammer hζ hN⟩

/-- The value of `∑ₙ (q)_n` at `q = 1` is `1`. -/
theorem eval_one_ofSeries_one :
    eval (1 : ℤ) IsOfFinOrder.one (ofSeries fun _ => 1) = 1 := by
  rw [eval_ofSeries]
  simp

/-- The value of `∑ₙ (q)_n` at `q = -1` is `1 + 2 = 3`. -/
theorem eval_neg_one_ofSeries_one :
    eval (-1 : ℤ) (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, by norm_num⟩)
      (ofSeries fun _ => 1) = 3 := by
  rw [eval_ofSeries_of_le _ _ (N := 2) (orderOf_le_of_pow_eq_one (by norm_num) (by norm_num))]
  simp [Finset.sum_range_succ, qPochhammer_succ]

/-- The value of `∑ₙ (q)_n` at the fourth root of unity `i` is `8 - 3i`. -/
theorem eval_I_ofSeries_one :
    eval Complex.I (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by norm_num, Complex.I_pow_four⟩)
      (ofSeries fun _ => 1) = 8 - 3 * Complex.I := by
  rw [eval_ofSeries_of_le _ _ (N := 4)
    (orderOf_le_of_pow_eq_one (by norm_num) Complex.I_pow_four)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, qPochhammer_succ, qPochhammer_zero,
    map_one, map_mul, map_sub, map_pow, aeval_X]
  have h2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, h2]; ring
  simp only [zero_add, pow_one, one_mul, h2, h3]
  ring_nf
  rw [h2]
  ring

/-- The values of `q` at `-1` and at `1` differ: evaluation depends on the root of unity. -/
theorem eval_neg_one_ofPolynomial_X_ne :
    eval (-1 : ℤ) (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, by norm_num⟩)
      (ofPolynomial X) ≠ eval (1 : ℤ) IsOfFinOrder.one (ofPolynomial X) := by
  simp

/-! ### Agreement with `HabiroRing` -/

/-- The ring is the cyclotomic completion `HabiroRing` of `ℤ[q]`: there is an isomorphism under
which corresponding elements have the same classes modulo every `(q)_n` and the same values at
complex roots of unity. -/
theorem exists_ringEquiv_habiroRing : ∃ e : HabiroRing ≃+* HabiroRingB,
    (∀ (f : HabiroRing) (n : ℕ) (p : ℤ[X]),
      f.component n = Ideal.Quotient.mk _ p ↔ proj n (e f) = Ideal.Quotient.mk _ p) ∧
    ∀ (f : HabiroRing) (ζ : CommGroup.torsion ℂˣ) (hζ : IsOfFinOrder ((ζ : ℂˣ) : ℂ)),
      (HabiroRing.evalRootOfUnity ζ f : ℂ) = eval ((ζ : ℂˣ) : ℂ) hζ (e f) := by
  refine ⟨RingEquiv.subringCongr (rfl : cyclotomicCompletionSubring ℤ = HabiroRingB),
    fun f n p => Iff.rfl, fun f ζ hζ => ?_⟩
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (f.1 (orderOf (ζ : ℂˣ)))
  refine .trans ?_ (eval_eq_aeval hζ (n := orderOf (ζ : ℂˣ)) orderOf_units.le hp.symm).symm
  refine .trans ?_ (aeval_algHom_apply (Algebra.adjoin ℤ {((ζ : ℂˣ) : ℂ)}).val
    ⟨_, Algebra.self_mem_adjoin_singleton ℤ _⟩ p).symm
  unfold HabiroRing.evalRootOfUnity
  rw [RingHom.comp_apply]
  exact congrArg Subtype.val ((congrArg _ hp.symm).trans (Ideal.Quotient.lift_mk _ _ _))

end HabiroRingB
