/-
The crystalline period ring of a perfect ring of characteristic `p`.
-/
import Canon.RingTheory.AdicCompletion.Map
import Canon.RingTheory.Perfectoid.PeriodRing
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.WittVector.Complete

/-!
# The crystalline period ring of a perfect ring of characteristic `p`

The ring `A_crys(R)` is made from a divided power envelope in which divided powers are adjoined
freely. When `pR = 0` this gives `p` new divided powers, next to the numbers `pⁿ/n!` that `W(R♭)`
already contains. Scholze and Weinstein point this out in the appendix to Lecture 17 of their
Berkeley lectures, p. 158, and note the two consequences proved here.

For a reduced ring `R` with `pR = 0`, for instance a perfect ring of characteristic `p`:

* `exists_ne_zero_natCast_mul_eq_zero`: the ring `A_crys(R)` has `p`-torsion;
* `exists_section`: it maps onto `W(R♭)`, the divided powers of `p` going to the usual ones;
* `algebraMap_acrysCompatible_bijective`: if one asks in the envelope that the divided powers of `p`
  be the usual ones, the result is `W(R♭)` itself.
-/

universe u v

open WittVector

noncomputable section

namespace ComplementaryLemmas.ACrysPerfect

/-! ### Homomorphisms from the envelope of an ideal of multiples of one element -/

section Principal

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B] {I : Ideal A} {π : A}

/-- The quotient by `π` of an element of an ideal whose elements are multiples of `π`. -/
def quot (hI : ∀ x ∈ I, π ∣ x) (x : I) : A :=
  (hI x x.2).choose

/-- An element of the ideal is `π` times its quotient by `π`. -/
theorem mul_quot (hI : ∀ x ∈ I, π ∣ x) (x : I) : π * quot hI x = x :=
  (hI x x.2).choose_spec.symm

/-- If `π` is not a zero divisor, the quotient by `π` is determined by its product with `π`. -/
theorem quot_eq (hπ : π ∈ nonZeroDivisors A) (hI : ∀ x ∈ I, π ∣ x) {x : I} {a : A}
    (h : π * a = x) : quot hI x = a :=
  (mul_cancel_left_mem_nonZeroDivisors hπ).1 ((mul_quot hI x).trans h.symm)

/-- The homomorphism of `A`-algebras from the divided power algebra of an ideal of multiples of `π`,
`π` not a zero divisor, that sends `γ_n(a π)` to `aⁿ c_n`, for a sequence `c` that obeys the rules
of the divided powers of one element. -/
def algebraLift (hπ : π ∈ nonZeroDivisors A) (hI : ∀ x ∈ I, π ∣ x) (c : ℕ → B) (h0 : c 0 = 1)
    (hc : ∀ n m, c n * c m = (n + m).choose n • c (n + m)) : DividedPowerAlgebra A I →ₐ[A] B :=
  DividedPowerAlgebra.lift' (f := fun nm : ℕ × I => quot hI nm.2 ^ nm.1 • c nm.1)
    (fun _ => by rw [pow_zero, h0, one_smul])
    (fun n r x => by
      have h : quot hI (r • x) = r * quot hI x := quot_eq hπ hI (by
        rw [mul_left_comm, mul_quot, Submodule.coe_smul, smul_eq_mul])
      rw [h, mul_pow, mul_smul])
    (fun n m x => by
      rw [smul_mul_smul_comm, ← pow_add, hc, smul_comm])
    (fun n x y => by
      have h : quot hI (x + y) = quot hI x + quot hI y := quot_eq hπ hI (by
        rw [mul_add, mul_quot, mul_quot, Submodule.coe_add])
      rw [h, add_pow, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_smul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k + (n - k) = n := by
        rw [Finset.mem_range] at hk
        omega
      change (quot hI x ^ k * quot hI y ^ (n - k) * (n.choose k : A)) • c n =
        quot hI x ^ k • c k * quot hI y ^ (n - k) • c (n - k)
      rw [smul_mul_smul_comm, hc, hk', mul_smul, Nat.cast_smul_eq_nsmul])

/-- The value of `algebraLift` on a divided power. -/
theorem algebraLift_dp (hπ : π ∈ nonZeroDivisors A) (hI : ∀ x ∈ I, π ∣ x) (c : ℕ → B)
    (h0 : c 0 = 1) (hc : ∀ n m, c n * c m = (n + m).choose n • c (n + m)) (n : ℕ) (x : I) :
    algebraLift hπ hI c h0 hc (DividedPowerAlgebra.dp A n x) = quot hI x ^ n • c n := by
  rw [algebraLift, DividedPowerAlgebra.lift'_apply_dp]

/-- The homomorphism of `A`-algebras from the divided power envelope of an ideal of multiples of
`π`, `π` not a zero divisor, that sends `γ_n(a π)` to `aⁿ c_n`, for a sequence `c` that obeys the
rules of the divided powers of the image of `π`. -/
def envelopeLift (hπ : π ∈ nonZeroDivisors A) (hI : ∀ x ∈ I, π ∣ x) (c : ℕ → B) (h0 : c 0 = 1)
    (h1 : c 1 = algebraMap A B π) (hc : ∀ n m, c n * c m = (n + m).choose n • c (n + m)) :
    DividedPowerEnvelope I →ₐ[A] B :=
  Ideal.Quotient.liftₐ _ (algebraLift hπ hI c h0 hc) fun r hr => by
    refine (Ideal.span_le (I := RingHom.ker (algebraLift hπ hI c h0 hc)).mpr ?_) hr
    rintro _ ⟨x, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, algebraLift_dp, AlgHom.commutes, pow_one, h1,
      Algebra.smul_def, ← map_mul, mul_comm, mul_quot, sub_self]

/-- The homomorphism `envelopeLift` sends `γ_n(a π)` to `aⁿ c_n`. -/
theorem envelopeLift_dpow (hπ : π ∈ nonZeroDivisors A) (hI : ∀ x ∈ I, π ∣ x) (c : ℕ → B)
    (h0 : c 0 = 1) (h1 : c 1 = algebraMap A B π)
    (hc : ∀ n m, c n * c m = (n + m).choose n • c (n + m)) (n : ℕ) {x : I} {a : A}
    (hx : π * a = x) :
    envelopeLift hπ hI c h0 h1 hc (DividedPowerEnvelope.dpow n x) = a ^ n • c n := by
  rw [← quot_eq hπ hI hx]
  exact algebraLift_dp hπ hI c h0 hc n x

/-- A quotient `B` of the divided power algebra of an ideal of multiples of its element `π` is a
quotient of `A`, if `A` maps onto a set that contains the divided powers of `π`. -/
theorem algebraMap_surjective (hI : ∀ x ∈ I, π ∣ x) (hπ : π ∈ I)
    (f : DividedPowerAlgebra A I →ₐ[A] B) (hf : Function.Surjective f)
    (h : ∀ n, ∃ a, algebraMap A B a = f (DividedPowerAlgebra.dp A n ⟨π, hπ⟩)) :
    Function.Surjective (algebraMap A B) := by
  intro y
  obtain ⟨x, rfl⟩ := hf y
  induction x using DividedPowerAlgebra.induction_on with
  | C a => exact ⟨a, (f.commutes a).symm⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
  | dp x n m hx =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := h n
    have hm : m = quot hI m • (⟨π, hπ⟩ : I) :=
      Subtype.ext ((mul_quot hI m).symm.trans (mul_comm _ _))
    refine ⟨a * (quot hI m ^ n * b), ?_⟩
    rw [hm, DividedPowerAlgebra.dp_smul, map_mul f, map_smul, ← hb, ← ha, ← hm, map_mul, map_mul,
      Algebra.smul_def]

/-- If `A` is `p`-adically complete and `A → B` is bijective, so is the map from `A` to the `p`-adic
completion of `B`. -/
theorem algebraMap_adicCompletion_bijective (p : ℕ) [IsAdicComplete (Ideal.span {(p : A)}) A]
    (h : Function.Bijective (algebraMap A B)) :
    Function.Bijective (algebraMap A (AdicCompletion (Ideal.span {(p : B)}) B)) := by
  have hc := (IsAdicComplete.congr_ringEquiv (Ideal.span {(p : A)}) (RingEquiv.ofBijective _ h)).2
    inferInstance
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at hc
  exact (AdicCompletion.of_bijective _ _).comp h

/-- In the divided power envelope `n! γ_n(x) = xⁿ`. -/
theorem natFactorial_mul_dpow (x : I) (n : ℕ) :
    (n.factorial : DividedPowerEnvelope I) * DividedPowerEnvelope.dpow n x =
      algebraMap A (DividedPowerEnvelope I) x ^ n := by
  have h : DividedPowerEnvelope.dpow 1 x = algebraMap A (DividedPowerEnvelope I) x := by
    rw [DividedPowerEnvelope.dpow, ← sub_eq_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨x, rfl⟩)
  rw [← h, DividedPowerEnvelope.dpow, DividedPowerEnvelope.dpow,
    ← map_natCast (Ideal.Quotient.mk _), ← map_mul, ← map_pow,
    DividedPowerAlgebra.natFactorial_mul_dp_eq]

/-- In the envelope compatible with the divided powers of `p`, the divided power `γ_n(p)` is the
image of an element of `A`, if the part of `n!` prime to `p` is a unit. -/
theorem exists_algebraMap_eq_dpow {p : ℕ} (hpI : (p : A) ∈ I) (n : ℕ)
    (hu : IsUnit ((n.factorial / p ^ padicValNat p n.factorial : ℕ) : A)) :
    ∃ a, algebraMap A (CompatibleDividedPowerEnvelope I p hpI) a =
      CompatibleDividedPowerEnvelope.dpow n ⟨(p : A), hpI⟩ := by
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  have hmem : ((n.factorial / p ^ padicValNat p n.factorial : ℕ) : DividedPowerAlgebra A I) *
        DividedPowerAlgebra.dp A n ⟨(p : A), hpI⟩ -
      (p : DividedPowerAlgebra A I) ^ (n - padicValNat p n.factorial) ∈
      (Ideal.span (Set.range fun n : ℕ =>
        ((n.factorial / p ^ padicValNat p n.factorial : ℕ) : DividedPowerEnvelope I) *
            DividedPowerEnvelope.dpow n (⟨p, hpI⟩ : I) -
          (p : DividedPowerEnvelope I) ^ (n - padicValNat p n.factorial))).comap
        (Ideal.Quotient.mk _) := by
    rw [Ideal.mem_comap, map_sub, map_mul, map_natCast, map_pow, map_natCast]
    exact Ideal.subset_span ⟨n, rfl⟩
  have h := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [map_sub, map_mul, map_natCast, map_pow, map_natCast, sub_eq_zero] at h
  refine ⟨v * (p : A) ^ (n - padicValNat p n.factorial), ?_⟩
  rw [map_mul, map_pow, map_natCast]
  refine (congrArg _ h.symm).trans ?_
  rw [← mul_assoc, ← map_natCast (algebraMap A (CompatibleDividedPowerEnvelope I p hpI)), ← map_mul,
    hv, map_one, one_mul]
  rfl

/-- In the divided power envelope of an ideal that contains the prime number `p`, the element
`(p - 1)! γ_p(p) - p^(p - 1)` is killed by `p`. -/
theorem natCast_mul_factorial_mul_dpow_sub {p : ℕ} (hp : p ≠ 0) (hpI : (p : A) ∈ I) :
    (p : DividedPowerEnvelope I) * (((p - 1).factorial : DividedPowerEnvelope I) *
      DividedPowerEnvelope.dpow p ⟨(p : A), hpI⟩ - (p : DividedPowerEnvelope I) ^ (p - 1)) = 0 := by
  have h := natFactorial_mul_dpow (I := I) ⟨(p : A), hpI⟩ p
  rw [map_natCast, ← Nat.mul_factorial_pred hp, Nat.cast_mul, mul_assoc] at h
  rw [mul_sub, h, mul_pow_sub_one hp, sub_self]

end Principal

/-! ### Perfect rings of characteristic `p` -/

variable (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R]

omit [IsAdicComplete (Ideal.span {(p : R)}) R] in
/-- `p` is not a zero divisor in the Witt vectors of the tilt. -/
theorem natCast_mem_nonZeroDivisors :
    (p : WittVector p (PreTilt R p)) ∈ nonZeroDivisors (WittVector p (PreTilt R p)) :=
  mem_nonZeroDivisors_iff_right.2 fun x hx => eq_zero_of_p_mul_eq_zero x hx

variable {p} in
/-- If `R` is a reduced ring with `pR = 0`, for instance a perfect ring of characteristic `p`, the
kernel of `θ : W(R♭) → R` consists of the multiples of `p`. -/
theorem dvd_of_mem_ker [IsReduced R] (hp : (p : R) = 0) :
    ∀ x ∈ RingHom.ker (fontaineTheta R p), (p : WittVector p (PreTilt R p)) ∣ x := by
  intro x hx
  have hbot : Ideal.span {(p : R)} = ⊥ := by rw [hp, Ideal.span_singleton_eq_bot]
  have hred : ∀ (a : ModP R p) (n : ℕ), a ^ n = 0 → a = 0 := by
    intro a n ha
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, hbot, Ideal.mem_bot] at ha
    rw [eq_zero_of_pow_eq_zero ha, map_zero]
  rw [← Ideal.mem_span_singleton, mem_span_p_iff_coeff_zero_eq_zero]
  have h := mk_fontaineTheta x
  rw [RingHom.mem_ker.1 hx, map_zero] at h
  have key : ∀ (y : Perfection (ModP R p) p), Perfection.coeff (ModP R p) p 0 y = 0 → y = 0 :=
    fun y hy => Perfection.ext fun n => by
      rw [map_zero]
      refine hred _ (p ^ n) ?_
      rw [← Perfection.coeffMonoidHom_eq_coeff, Perfection.coeffMonoidHom_pow_p_pow_self]
      exact hy
  exact key _ h.symm

/-! ### The extra divided powers of `p` -/

/-- A sequence of dual numbers over a ring of characteristic `p` that obeys the rules of the divided
powers of `0`, though its member of index `p` is not `0`. -/
def dualDivided (k : Type u) [CommRing k] (p n : ℕ) : DualNumber k :=
  if n = 0 then 1 else if n = p then DualNumber.eps else 0

variable {p} in
/-- The members of `dualDivided` multiply like divided powers. -/
theorem dualDivided_mul (k : Type u) [CommRing k] [CharP k p] (n m : ℕ) :
    dualDivided k p n * dualDivided k p m = (n + m).choose n • dualDivided k p (n + m) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [dualDivided]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [dualDivided]
  by_cases hp : n + m = p
  · have h1 : ((p.choose n : ℕ) : DualNumber k) = 0 := by
      rw [← map_natCast (TrivSqZeroExt.inlHom k k), (CharP.cast_eq_zero_iff k p _).2
        (Nat.Prime.dvd_choose_self Fact.out hn.ne' (by omega)), map_zero]
    rw [hp, nsmul_eq_mul, h1, zero_mul, dualDivided, if_neg hn.ne', if_neg (by omega), zero_mul]
  · have h2 : dualDivided k p (n + m) = 0 := by
      rw [dualDivided, if_neg (by omega), if_neg hp]
    rw [h2, smul_zero, dualDivided, dualDivided, if_neg hn.ne', if_neg hm.ne']
    split_ifs
    · exact DualNumber.eps_mul_eps
    all_goals simp

variable {p} in
/-- **The ring `A_crys(R)` is not `p`-torsion free when `pR = 0`**, for a reduced ring `R`: with
`γ_p(p)` the divided power that the envelope adjoins, `(p - 1)! γ_p(p) - p^(p - 1)` is not zero, but
`p` times it is. -/
theorem exists_ne_zero_natCast_mul_eq_zero [IsReduced R] (hp : (p : R) = 0) :
    ∃ x : ACrys R p, x ≠ 0 ∧ (p : ACrys R p) * x = 0 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hpI : (p : WittVector p (PreTilt R p)) ∈ RingHom.ker (fontaineTheta R p) :=
    RingHom.mem_ker.2 ((map_natCast _ p).trans hp)
  let D := DividedPowerEnvelope (RingHom.ker (fontaineTheta R p))
  let y : D := ((p - 1).factorial : D) * DividedPowerEnvelope.dpow p ⟨_, hpI⟩ - (p : D) ^ (p - 1)
  refine ⟨algebraMap D (ACrys R p) y, fun h0 => ?_, ?_⟩
  · let _ : Algebra (WittVector p (PreTilt R p)) (DualNumber (PreTilt R p)) :=
      ((TrivSqZeroExt.inlHom _ _).comp constantCoeff).toAlgebra
    have hpB : (p : DualNumber (PreTilt R p)) = 0 := by
      rw [← map_natCast (TrivSqZeroExt.inlHom (PreTilt R p) (PreTilt R p)), CharP.cast_eq_zero,
        map_zero]
    let g : D →ₐ[WittVector p (PreTilt R p)] DualNumber (PreTilt R p) :=
      envelopeLift (natCast_mem_nonZeroDivisors R p) (dvd_of_mem_ker R hp)
        (dualDivided (PreTilt R p) p) (if_pos rfl)
        (by
          rw [map_natCast, hpB, dualDivided, if_neg one_ne_zero,
            if_neg (Fact.out : p.Prime).one_lt.ne])
        (dualDivided_mul _)
    have hgy : g y = ((p - 1).factorial : DualNumber (PreTilt R p)) * DualNumber.eps := by
      rw [map_sub, map_mul, map_natCast, map_pow, map_natCast, hpB,
        zero_pow (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt), sub_zero]
      congr 1
      refine (envelopeLift_dpow _ _ _ _ _ _ _ (mul_one _)).trans ?_
      rw [one_pow, one_smul, dualDivided, if_neg hp0, if_pos rfl]
    have hyJ : y ∈ Ideal.span {(p : D)} := by
      have h1 := congrArg (AdicCompletion.evalₐ (Ideal.span {(p : D)}) 1) h0
      rw [map_zero, AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of,
        Ideal.Quotient.eq_zero_iff_mem, pow_one] at h1
      exact h1
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 hyJ
    rw [hz, map_mul, map_natCast, hpB, zero_mul] at hgy
    have h2 := congrArg TrivSqZeroExt.snd hgy
    simp only [TrivSqZeroExt.snd_zero, TrivSqZeroExt.snd_mul, DualNumber.snd_eps,
      DualNumber.fst_eps, TrivSqZeroExt.fst_natCast, TrivSqZeroExt.snd_natCast, smul_eq_mul,
      mul_one, smul_zero, add_zero] at h2
    have h3 := (CharP.cast_eq_zero_iff (PreTilt R p) p _).1 h2.symm
    have h4 := ((Fact.out : p.Prime).dvd_factorial).1 h3
    omega
  · rw [← map_natCast (algebraMap D (ACrys R p)), ← map_mul,
      natCast_mul_factorial_mul_dpow_sub hp0 hpI, map_zero]

/-! ### The usual divided powers of `p` in the Witt vectors -/

section Witt

variable {p} {k : Type u} [CommRing k] [CharP k p] [PerfectRing k p]

/-- A natural number that is not a multiple of `p` is a unit in the Witt vectors of a perfect ring
of characteristic `p`. -/
theorem isUnit_natCast {m : ℕ} (hm : p.Coprime m) : IsUnit (m : WittVector p k) := by
  have h := Int.gcd_eq_gcd_ab p m
  rw [Int.gcd_natCast_natCast, hm.gcd_eq_one, Nat.cast_one] at h
  have h1 := congrArg (Int.cast : ℤ → WittVector p k) h
  push_cast at h1
  have hJ := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot
    (Ideal.span {(p : WittVector p k)}) (Ideal.mem_span_singleton_self _))
    (-((Int.gcdA p m : ℤ) : WittVector p k))
  refine isUnit_of_mul_isUnit_left (y := ((Int.gcdB p m : ℤ) : WittVector p k)) ?_
  convert hJ using 1
  linear_combination -h1

/-- The factor of `n!` that is prime to `p` is a unit in the Witt vectors, and `n!` is its product
with a power of `p` of exponent at most `n`. -/
theorem natFactorial_eq (n : ℕ) : padicValNat p n.factorial ≤ n ∧
    IsUnit ((n.factorial / p ^ padicValNat p n.factorial : ℕ) : WittVector p k) ∧
    (n.factorial : WittVector p k) = (p : WittVector p k) ^ padicValNat p n.factorial *
      ((n.factorial / p ^ padicValNat p n.factorial : ℕ) : WittVector p k) := by
  have hp : p.Prime := Fact.out
  refine ⟨?_, isUnit_natCast ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (padicValNat_factorial_lt_of_ne_zero p hn.ne').le
  · rw [← Nat.factorization_def _ hp]
    exact Nat.coprime_ordCompl hp n.factorial_ne_zero
  · rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.mul_div_cancel' pow_padicValNat_dvd]

/-- The powers of `p` are no zero divisors in the Witt vectors. -/
theorem pow_mem_nonZeroDivisors (n : ℕ) :
    (p : WittVector p k) ^ n ∈ nonZeroDivisors (WittVector p k) :=
  pow_mem (mem_nonZeroDivisors_iff_right.2 fun x hx => eq_zero_of_p_mul_eq_zero x hx) n

/-- The factorials are no zero divisors in the Witt vectors. -/
theorem natFactorial_mem_nonZeroDivisors (n : ℕ) :
    (n.factorial : WittVector p k) ∈ nonZeroDivisors (WittVector p k) := by
  obtain ⟨-, hu, h⟩ := natFactorial_eq (p := p) (k := k) n
  rw [h]
  exact mul_mem (pow_mem_nonZeroDivisors _) hu.mem_nonZeroDivisors

/-- The usual divided power `pⁿ/n!` in the Witt vectors of a perfect ring of characteristic `p`. -/
theorem exists_natFactorial_mul_eq (n : ℕ) :
    ∃ c : WittVector p k, (n.factorial : WittVector p k) * c = (p : WittVector p k) ^ n := by
  obtain ⟨hle, hu, h⟩ := natFactorial_eq (p := p) (k := k) n
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  refine ⟨v * (p : WittVector p k) ^ (n - padicValNat p n.factorial), ?_⟩
  rw [h, ← pow_mul_pow_sub (p : WittVector p k) hle]
  linear_combination (p : WittVector p k) ^ padicValNat p n.factorial *
    (p : WittVector p k) ^ (n - padicValNat p n.factorial) * hv

variable (p k) in
/-- The usual divided power `pⁿ/n!` in the Witt vectors of a perfect ring of characteristic `p`. -/
def wittDivided (n : ℕ) : WittVector p k :=
  (exists_natFactorial_mul_eq n).choose

/-- The defining property of `wittDivided`. -/
theorem natFactorial_mul_wittDivided (n : ℕ) :
    (n.factorial : WittVector p k) * wittDivided p k n = (p : WittVector p k) ^ n :=
  (exists_natFactorial_mul_eq n).choose_spec

/-- The usual divided powers multiply like divided powers. -/
theorem wittDivided_mul (n m : ℕ) : wittDivided p k n * wittDivided p k m =
    (n + m).choose n • wittDivided p k (n + m) := by
  refine (mul_cancel_left_mem_nonZeroDivisors
    (mul_mem (natFactorial_mem_nonZeroDivisors (p := p) (k := k) n)
      (natFactorial_mem_nonZeroDivisors m))).1 ?_
  rw [mul_mul_mul_comm, natFactorial_mul_wittDivided, natFactorial_mul_wittDivided, ← pow_add,
    ← natFactorial_mul_wittDivided, ← Nat.add_choose_mul_factorial_mul_factorial,
    ← Nat.choose_symm_add, nsmul_eq_mul]
  push_cast
  ring

end Witt

/-! ### The section, and the envelope compatible with the divided powers of `p` -/

section Section

variable {p} [IsReduced R] (hp : (p : R) = 0)

/-- For a reduced ring `R` with `pR = 0`, the homomorphism of `W(R♭)`-algebras from the divided
power envelope of `ker θ` to `W(R♭)` that sends the divided powers of `p` to the usual ones. -/
def envelopeSection : DividedPowerEnvelope (RingHom.ker (fontaineTheta R p)) →ₐ[WittVector p
    (PreTilt R p)] WittVector p (PreTilt R p) :=
  envelopeLift (natCast_mem_nonZeroDivisors R p) (dvd_of_mem_ker R hp) (wittDivided p _)
    (by simpa using natFactorial_mul_wittDivided (p := p) (k := PreTilt R p) 0)
    (by simpa using natFactorial_mul_wittDivided (p := p) (k := PreTilt R p) 1)
    wittDivided_mul

/-- The homomorphism `envelopeSection` sends `γ_n(p)` to the usual divided power `pⁿ/n!`. -/
theorem envelopeSection_dpow (n : ℕ) {x : RingHom.ker (fontaineTheta R p)}
    (hx : (x : WittVector p (PreTilt R p)) = p) :
    envelopeSection R hp (DividedPowerEnvelope.dpow n x) = wittDivided p (PreTilt R p) n :=
  (envelopeLift_dpow _ _ _ _ _ _ n ((mul_one _).trans hx.symm)).trans (by
    rw [one_pow, one_smul])

/-- The map `envelopeSection` is continuous for the `p`-adic topologies. -/
theorem exists_pow_le_comap_envelopeSection (n : ℕ) :
    ∃ m, Ideal.span {(p : DividedPowerEnvelope (RingHom.ker (fontaineTheta R p)))} ^ m ≤
      (Ideal.span {(p : WittVector p (PreTilt R p))} ^ n).comap (envelopeSection R hp) := by
  refine ⟨n, ?_⟩
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem,
    Ideal.mem_comap, map_pow, map_natCast]
  exact Ideal.mem_span_singleton_self _

/-- For a reduced ring `R` with `pR = 0`, the homomorphism `A_crys(R) → A_inf(R) = W(R♭)` that sends
the divided powers of `p` to the usual ones. -/
def acrysSection : ACrys R p →ₐ[WittVector p (PreTilt R p)] WittVector p (PreTilt R p) :=
  ((AdicCompletion.ofAlgEquiv (Ideal.span {(p : WittVector p (PreTilt R p))})).symm :
    _ →ₐ[WittVector p (PreTilt R p)] _).comp
    (AdicCompletion.mapAlgHom (envelopeSection R hp) (exists_pow_le_comap_envelopeSection R hp))

/-- The map `acrysSection` extends `envelopeSection`. -/
theorem acrysSection_algebraMap (x : DividedPowerEnvelope (RingHom.ker (fontaineTheta R p))) :
    acrysSection R hp (algebraMap _ (ACrys R p) x) = envelopeSection R hp x :=
  (congrArg _ (AdicCompletion.mapAlgHom_of _ (exists_pow_le_comap_envelopeSection R hp) x)).trans
    (AdicCompletion.ofAlgEquiv_symm_of _ _)

include hp in
/-- **The section of the inclusion `A_inf(R) → A_crys(R)` when `pR = 0`**, for a reduced ring `R`:
it is the identity on `A_inf(R)` and sends the extra divided power `γ_n(p)` to the usual one, `c`
with `n! c = pⁿ`. -/
theorem exists_section : ∃ s : ACrys R p →ₐ[WittVector p (PreTilt R p)] WittVector p (PreTilt R p),
    ∀ (n : ℕ) (x : RingHom.ker (fontaineTheta R p)), (x : WittVector p (PreTilt R p)) = p →
      (n.factorial : WittVector p (PreTilt R p)) *
        s (algebraMap _ (ACrys R p) (DividedPowerEnvelope.dpow n x)) = p ^ n :=
  ⟨acrysSection R hp, fun n x hx => by
    rw [acrysSection_algebraMap, envelopeSection_dpow R hp n hx, natFactorial_mul_wittDivided]⟩

/-- For a reduced ring `R` with `pR = 0`, the homomorphism from the envelope compatible with the
divided powers of `p` to `W(R♭)`. -/
def compatibleSection :
    CompatibleDividedPowerEnvelope (RingHom.ker (fontaineTheta R p)) p
      (RingHom.mem_ker.mpr ((map_natCast _ p).trans hp)) →ₐ[WittVector p (PreTilt R p)]
        WittVector p (PreTilt R p) :=
  Ideal.Quotient.liftₐ _ ((envelopeSection R hp).comp (Ideal.Quotient.mkₐ _ _)) fun a ha => by
    refine (Ideal.span_le (I := RingHom.ker (envelopeSection R hp)).mpr ?_) (Ideal.mem_comap.1 ha)
    rintro _ ⟨n, rfl⟩
    obtain ⟨hle, -, h⟩ := natFactorial_eq (p := p) (k := PreTilt R p) n
    have hd := envelopeSection_dpow R hp n
      (x := ⟨p, RingHom.mem_ker.mpr ((map_natCast _ p).trans hp)⟩) rfl
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, hd, map_pow, map_natCast, map_natCast,
      sub_eq_zero]
    refine (mul_cancel_left_mem_nonZeroDivisors
      (pow_mem_nonZeroDivisors (padicValNat p n.factorial))).1 ?_
    rw [← mul_assoc, ← h, natFactorial_mul_wittDivided, pow_mul_pow_sub _ hle]

/-- For a reduced ring `R` with `pR = 0`, the envelope of `ker θ` compatible with the divided powers
of `p` is `W(R♭)`. -/
theorem algebraMap_compatible_bijective : Function.Bijective
    (algebraMap (WittVector p (PreTilt R p))
      (CompatibleDividedPowerEnvelope (RingHom.ker (fontaineTheta R p)) p
        (RingHom.mem_ker.mpr ((map_natCast _ p).trans hp)))) := by
  refine ⟨Function.LeftInverse.injective (g := compatibleSection R hp) fun a =>
    (compatibleSection R hp).commutes a, ?_⟩
  refine algebraMap_surjective (dvd_of_mem_ker R hp)
    (RingHom.mem_ker.mpr ((map_natCast _ p).trans hp)) (Ideal.Quotient.mkₐ _ _)
    (Ideal.Quotient.mkₐ_surjective _ _) fun n =>
      exists_algebraMap_eq_dpow _ n (natFactorial_eq n).2.1

/-- **For a reduced ring `R` with `pR = 0`, the ring `A_crys(R)` made with the usual divided powers
of `p` is `A_inf(R) = W(R♭)`**. -/
theorem algebraMap_acrysCompatible_bijective : Function.Bijective
    (algebraMap (WittVector p (PreTilt R p)) (ACrysCompatible R p hp)) :=
  algebraMap_adicCompletion_bijective p (algebraMap_compatible_bijective R hp)

end Section

end ComplementaryLemmas.ACrysPerfect
