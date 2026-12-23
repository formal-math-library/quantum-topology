import Canon.RingTheory.Perfectoid.PeriodRing
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.Domain

/-!
# The Frobenius of `A_cris`

Let `R` be the tilt of `O` and `D` the divided power envelope of the kernel of `θ : W(R) → O`. For
`x` in the kernel, `φ(x) = x ^ p + p δ(x)` is `p` times `y(x) = (p - 1)! γ_p(x) + δ(x) ∈ D`, so the
Frobenius of `W(R)` extends to `D` by `γ_n(x) ↦ (pⁿ/n!) y(x)ⁿ`, and to the `p`-adic completion
`A_cris` of `D`.
-/

universe u

noncomputable section

namespace ComplementaryLemmas.CrystallineFrobenius

open WittVector Finset

section Witt

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p]

/-- `W(R)` has no `p`-torsion for `R` perfect of characteristic `p`. -/
theorem natCast_mul_cancel {a b : WittVector p R} (h : (p : WittVector p R) * a = p * b) :
    a = b := by
  have hV (z : WittVector p R) (hz : verschiebung z = 0) : z = 0 := by
    ext n
    have := congrArg (fun w => w.coeff (n + 1)) hz
    simpa [verschiebung_coeff_succ] using this
  have h1 := hV (frobenius (a - b)) (by
    rw [verschiebung_frobenius, sub_mul, mul_comm a, mul_comm b, h, sub_self])
  exact sub_eq_zero.mp ((frobenius_bijective p R).injective (h1.trans (map_zero _).symm))

/-- `φ(w) ≡ w ^ p` modulo `p` in `W(R)`. -/
theorem exists_frobenius_eq (w : WittVector p R) :
    ∃ d : WittVector p R, frobenius w = w ^ p + p * d := by
  set z := frobenius w - w ^ p with hz
  have h0 : z.coeff 0 = 0 := by
    change constantCoeff z = 0
    rw [hz, map_sub, map_pow]
    simp [constantCoeff, coeff_frobenius_charP]
  have hs : verschiebung (z.shift 1) = z := by
    rw [verschiebung_shift z 0 (fun i hi => by rwa [Nat.lt_one_iff.mp hi])]
    ext n
    simp [shift_coeff]
  obtain ⟨y, hy⟩ := (frobenius_bijective p R).surjective (z.shift 1)
  refine ⟨y, ?_⟩
  have : z = y * p := by rw [← hs, ← hy, verschiebung_frobenius]
  rw [mul_comm (p : WittVector p R), ← this, hz, add_sub_cancel]

end Witt

section Coefficients

variable (p : ℕ) [hp : Fact p.Prime]

/-- The `p`-adic integer `pⁿ/n!`, written `p ^ (n - v) / u` for `n! = u p ^ v` with `u` prime
to `p`. -/
def divFactorial (n : ℕ) : ℤ_[p] :=
  (p : ℤ_[p]) ^ (n - padicValNat p n.factorial) *
    Ring.inverse ((n.factorial / p ^ padicValNat p n.factorial : ℕ) : ℤ_[p])

/-- `(pⁿ/n!) n! = pⁿ`. -/
theorem divFactorial_mul_factorial (n : ℕ) :
    divFactorial p n * n.factorial = (p : ℤ_[p]) ^ n := by
  have hv : padicValNat p n.factorial ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (padicValNat_factorial_lt_of_ne_zero p hn.ne').le
  have hu : IsUnit ((n.factorial / p ^ padicValNat p n.factorial : ℕ) : ℤ_[p]) := by
    by_contra h
    rw [PadicInt.not_isUnit_iff, ← Int.cast_natCast, PadicInt.norm_int_lt_one_iff_dvd,
      ← Nat.factorization_def _ hp.out] at h
    exact Nat.not_dvd_ordCompl hp.out (Nat.factorial_ne_zero n) (Int.natCast_dvd_natCast.mp h)
  have hm : ((n.factorial / p ^ padicValNat p n.factorial : ℕ) : ℤ_[p]) *
      (p : ℤ_[p]) ^ padicValNat p n.factorial = n.factorial := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.div_mul_cancel pow_padicValNat_dvd]
  rw [← hm, divFactorial, mul_assoc, ← mul_assoc (Ring.inverse _), Ring.inverse_mul_cancel _ hu,
    one_mul, ← pow_add, Nat.sub_add_cancel hv]

/-- `p⁰/0! = 1`. -/
theorem divFactorial_zero : divFactorial p 0 = 1 := by
  simpa using divFactorial_mul_factorial p 0

/-- `p¹/1! = p`. -/
theorem divFactorial_one : divFactorial p 1 = p := by
  simpa using divFactorial_mul_factorial p 1

/-- `(pᵐ/m!) (pⁿ/n!) = C(m + n, m) p ^ (m + n)/(m + n)!`. -/
theorem divFactorial_mul (m n : ℕ) :
    divFactorial p m * divFactorial p n =
      ((m + n).choose m : ℤ_[p]) * divFactorial p (m + n) := by
  have hne : ((m.factorial * n.factorial : ℕ) : ℤ_[p]) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero m) (Nat.factorial_ne_zero n))
  refine mul_right_cancel₀ hne ?_
  have e := congrArg (Nat.cast (R := ℤ_[p]))
    ((congrArg (· * m.factorial * n.factorial) Nat.choose_symm_add).trans
      (Nat.add_choose_mul_factorial_mul_factorial m n))
  have hm := divFactorial_mul_factorial p m
  have hn := divFactorial_mul_factorial p n
  have hmn := divFactorial_mul_factorial p (m + n)
  push_cast at e ⊢
  linear_combination (divFactorial p n * n.factorial) * hm + (p : ℤ_[p]) ^ m * hn - hmn -
    divFactorial p (m + n) * e

end Coefficients

section PrimePower

variable (p : ℕ) [hp : Fact p.Prime]

/-- `(a + b) ^ p = a ^ p + b ^ p + p ∑ (p - 1)!/(i! j!) aⁱ bʲ`, the sum over `i + j = p` with
`i, j > 0`, together with the integers `(p - 1)!/(i! j!)`. -/
theorem exists_coeff : ∃ k : ℕ × ℕ → ℕ,
    (∀ i j, i + j = p → i ≠ 0 → j ≠ 0 →
      k (i, j) * (i.factorial * j.factorial) = (p - 1).factorial ∧ p * k (i, j) = p.choose i) ∧
    k (0, p) = 0 ∧ k (p, 0) = 0 := by
  refine ⟨fun ij => if ij.1 = 0 ∨ ij.2 = 0 then 0 else p.choose ij.1 / p, fun i j h hi hj => ?_,
    by simp, by simp⟩
  obtain ⟨q, hq⟩ := Nat.Prime.dvd_choose_self hp.out hi (show i < p by omega)
  have e1 : p.choose i * (i.factorial * j.factorial) = p.factorial := by
    rw [← mul_assoc, ← h, Nat.choose_symm_add, Nat.add_choose_mul_factorial_mul_factorial]
  have e2 : p * (p - 1).factorial = p.factorial := Nat.mul_factorial_pred hp.out.ne_zero
  have e3 : q * (i.factorial * j.factorial) = (p - 1).factorial := by
    rw [hq, mul_assoc, ← e2] at e1
    exact Nat.eq_of_mul_eq_mul_left hp.out.pos e1
  simp only [hi, hj, or_self, if_false, hq, Nat.mul_div_cancel_left _ hp.out.pos]
  exact ⟨e3, trivial⟩

/-- A sum over `i + j = p` is the two terms at the ends and the rest. -/
theorem sum_antidiagonal_eq {T : Type*} [CommRing T] (f g : ℕ × ℕ → T)
    (h : ∀ i j, i + j = p → i ≠ 0 → j ≠ 0 → f (i, j) = g (i, j)) (h0 : g (0, p) = 0)
    (h1 : g (p, 0) = 0) :
    ∑ ij ∈ antidiagonal p, f ij = f (p, 0) + f (0, p) + ∑ ij ∈ antidiagonal p, g ij := by
  have hne : ((p, 0) : ℕ × ℕ) ≠ (0, p) := fun e => hp.out.ne_zero (congrArg Prod.fst e)
  have hterm : ∀ ij ∈ antidiagonal p, f ij =
      (if ij = (p, 0) then f (p, 0) else 0) + (if ij = (0, p) then f (0, p) else 0) + g ij := by
    rintro ⟨i, j⟩ hij
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · obtain rfl : j = p := by omega
      simp [hne.symm, h0]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · obtain rfl : i = p := by omega
      simp [hne, h1]
    have h2 : ((i, j) : ℕ × ℕ) ≠ (p, 0) := fun e => hj.ne' (congrArg Prod.snd e)
    have h3 : ((i, j) : ℕ × ℕ) ≠ (0, p) := fun e => hi.ne' (congrArg Prod.fst e)
    rw [if_neg h2, if_neg h3, add_zero, zero_add, h i j hij hi.ne' hj.ne']
  rw [sum_congr rfl hterm, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq']
  simp only [Finset.HasAntidiagonal.mem_antidiagonal, add_zero, zero_add, if_true]

end PrimePower

/-- A system of values `g n x` with the laws of divided powers over `f : A → S` is that of a ring
map from the divided power algebra. -/
theorem exists_lift {A S M : Type*} [CommRing A] [CommRing S] [AddCommGroup M] [Module A M]
    (f : A →+* S) (g : ℕ → M → S) (h0 : ∀ x, g 0 x = 1)
    (hs : ∀ n a x, g n (a • x) = f a ^ n * g n x)
    (hm : ∀ m n x, g m x * g n x = ((m + n).choose m : S) * g (m + n) x)
    (ha : ∀ n x y, g n (x + y) = ∑ kl ∈ antidiagonal n, g kl.1 x * g kl.2 y) :
    ∃ F : DividedPowerAlgebra A M →+* S, (∀ a, F (algebraMap A _ a) = f a) ∧
      ∀ n x, F (DividedPowerAlgebra.dp A n x) = g n x := by
  let _ : Algebra A S := f.toAlgebra
  let F : DividedPowerAlgebra A M →ₐ[A] S :=
    DividedPowerAlgebra.lift' (f := fun nm : ℕ × M => g nm.1 nm.2) h0
      (fun n a x => by rw [Algebra.smul_def, map_pow]; exact hs n a x)
      (fun m n x => by rw [nsmul_eq_mul]; exact hm m n x) ha
  exact ⟨F.toRingHom, F.commutes, fun n x => DividedPowerAlgebra.lift'_apply_dp _ _ _ _ n x⟩

/-- The endomorphism of the `J`-adic completion induced by `f` extends `f`. -/
theorem mapRingHom_algebraMap {D : Type u} [CommRing D] (J : Ideal D) (f : D →+* D)
    (hf : J.map f ≤ J) (x : D) :
    AdicCompletion.mapRingHom J f hf (algebraMap D (AdicCompletion J D) x) =
      algebraMap D (AdicCompletion J D) (f x) := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  rw [AdicCompletion.mapRingHom, AdicCompletion.evalₐ_liftRingHom]
  · rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes,
      AlgHom.commutes, Ideal.Quotient.algebraMap_eq, Ideal.quotientMap_mk]
  · intro m k hle
    ext y
    obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective J D y
    have h := SModEq.sub_mem.mp (s.property hle)
    rw [smul_eq_mul, Ideal.mul_top] at h
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk, Ideal.Quotient.factor_mk]
    rw [Ideal.Quotient.eq, ← map_sub]
    refine Ideal.map_le_iff_le_comap.mp ?_ (by rw [← neg_sub]; exact neg_mem h)
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono hf m

variable (O : Type u) [CommRing O] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O]

/-- The Witt vectors `W(R)` of the tilt `R` of `O`. -/
abbrev Witt : Type u := WittVector p (PreTilt O p)

/-- The kernel of `θ : W(R) → O`. -/
abbrev Ker : Ideal (Witt O p) := RingHom.ker (fontaineTheta O p)

/-- The divided power envelope `D` of the kernel of `θ`. -/
abbrev Env : Type u := DividedPowerEnvelope (Ker O p)

open DividedPowerEnvelope

/-- `δ(w) ∈ W(R)` with `φ(w) = w ^ p + p δ(w)`. -/
def delta (w : Witt O p) : Witt O p := (exists_frobenius_eq w).choose

omit [IsAdicComplete (Ideal.span {(p : O)}) O] in
/-- `φ(w) = w ^ p + p δ(w)`. -/
theorem frobenius_eq (w : Witt O p) : frobenius w = w ^ p + p * delta O p w :=
  (exists_frobenius_eq w).choose_spec

omit [IsAdicComplete (Ideal.span {(p : O)}) O] in
/-- `δ(w)` is determined by `φ(w) = w ^ p + p δ(w)`. -/
theorem delta_eq {w d : (Witt O p)} (h : frobenius w = w ^ p + p * d) : delta O p w = d :=
  natCast_mul_cancel (by linear_combination h - frobenius_eq O p w)

/-- `xⁿ = n! γ_n(x)` in `D`. -/
theorem algebraMap_pow (x : Ker O p) (n : ℕ) :
    algebraMap (Witt O p) (Env O p) x ^ n = (n.factorial : Env O p) * dpow n x := by
  have h1 : algebraMap (Witt O p) (Env O p) x = dpow 1 x := by
    rw [dpow, ← Ideal.Quotient.mk_algebraMap, eq_comm, Ideal.Quotient.eq]
    exact Ideal.subset_span ⟨x, rfl⟩
  rw [h1, dpow, dpow, ← map_pow, ← DividedPowerAlgebra.natFactorial_mul_dp_eq, map_mul,
    map_natCast]

/-- `p! = p (p - 1)!` in `D`. -/
theorem factorial_eq : ((p.factorial : ℕ) : Env O p) = (p : Env O p) * ((p - 1).factorial : ℕ) := by
  rw [← Nat.cast_mul, Nat.mul_factorial_pred (Fact.out : p.Prime).ne_zero]

/-- `y(x) = (p - 1)! γ_p(x) + δ(x) ∈ D`. -/
def divided (x : Ker O p) : Env O p :=
  ((p - 1).factorial : Env O p) * dpow p x + algebraMap (Witt O p) (Env O p) (delta O p x)

/-- `p y(x) = φ(x)`. -/
theorem natCast_mul_divided (x : Ker O p) :
    (p : Env O p) * divided O p x = algebraMap (Witt O p) (Env O p) (frobenius (x : Witt O p)) := by
  rw [frobenius_eq O p, map_add, map_mul, map_pow, map_natCast, divided]
  linear_combination -algebraMap_pow O p x p - dpow p x * factorial_eq O p

/-- `y(x + x') = y(x) + y(x')`. -/
theorem divided_add (x x' : Ker O p) : divided O p (x + x') = divided O p x + divided O p x' := by
  obtain ⟨k, hk, hk0, hk1⟩ := exists_coeff p
  set S : Witt O p := ∑ ij ∈ antidiagonal p,
    (k ij : Witt O p) * (x : Witt O p) ^ ij.1 * (x' : Witt O p) ^ ij.2 with hS
  have hpow : ((x : Witt O p) + x') ^ p = (x : Witt O p) ^ p + (x' : Witt O p) ^ p + p * S := by
    rw [(Commute.all (x : Witt O p) x').add_pow', hS, mul_sum,
      sum_antidiagonal_eq p _ (fun ij =>
        (p : Witt O p) * (k ij * (x : Witt O p) ^ ij.1 * (x' : Witt O p) ^ ij.2))
        (fun i j h hi hj => ?_) (by simp [hk0]) (by simp [hk1])]
    · simp
    · rw [nsmul_eq_mul, ← (hk i j h hi hj).2]
      push_cast
      ring
  have hδ : delta O p ((x + x' : Ker O p) : Witt O p) = delta O p x + delta O p x' - S := by
    refine delta_eq O p ?_
    rw [Submodule.coe_add, map_add, frobenius_eq O p x, frobenius_eq O p x', hpow]
    ring
  have hD : ((p - 1).factorial : Env O p) * dpow p (x + x') =
      ((p - 1).factorial : Env O p) * dpow p x + ((p - 1).factorial : Env O p) * dpow p x' +
        algebraMap (Witt O p) (Env O p) S := by
    have h0 (z : Ker O p) : (dpow 0 z : Env O p) = 1 := by
      rw [dpow, DividedPowerAlgebra.dp_zero, map_one]
    have hadd : (dpow p (x + x') : Env O p) =
        ∑ ij ∈ antidiagonal p, dpow ij.1 x * dpow ij.2 x' := by
      simp only [dpow, DividedPowerAlgebra.dp_add, map_sum, map_mul]
    rw [hadd, mul_sum, hS, map_sum,
      sum_antidiagonal_eq p _ (fun ij => algebraMap (Witt O p) (Env O p)
        ((k ij : Witt O p) * (x : Witt O p) ^ ij.1 * (x' : Witt O p) ^ ij.2))
        (fun i j h hi hj => ?_) (by simp [hk0]) (by simp [hk1]), h0, h0, mul_one, one_mul]
    simp only [map_mul, map_pow, map_natCast]
    rw [algebraMap_pow, algebraMap_pow, ← (hk i j h hi hj).1]
    push_cast
    ring
  rw [divided, divided, divided, hδ, hD, map_sub, map_add]
  ring

/-- `y(r x) = φ(r) y(x)` for `r ∈ W(R)`. -/
theorem divided_smul (r : Witt O p) (x : Ker O p) :
    divided O p (r • x) = algebraMap (Witt O p) (Env O p) (frobenius r) * divided O p x := by
  have hδ : delta O p ((r • x : Ker O p) : Witt O p) =
      delta O p r * (x : Witt O p) ^ p + frobenius r * delta O p x := by
    refine delta_eq O p ?_
    rw [Submodule.coe_smul, smul_eq_mul, map_mul, frobenius_eq O p x]
    linear_combination (x : Witt O p) ^ p * frobenius_eq O p r
  have hs : (dpow p (r • x) : Env O p) = algebraMap (Witt O p) (Env O p) r ^ p * dpow p x := by
    rw [dpow, DividedPowerAlgebra.dp_smul, Algebra.smul_def, map_mul, ← map_pow,
      Ideal.Quotient.mk_algebraMap]
    rfl
  have e2 : algebraMap (Witt O p) (Env O p) (frobenius r) =
      algebraMap (Witt O p) (Env O p) r ^ p +
        p * algebraMap (Witt O p) (Env O p) (delta O p r) := by
    rw [frobenius_eq O p r, map_add, map_mul, map_pow, map_natCast]
  rw [divided, divided, hδ, hs, map_add, map_mul, map_mul, map_pow, e2, algebraMap_pow]
  linear_combination algebraMap (Witt O p) (Env O p) (delta O p r) * dpow p x * factorial_eq O p

/-- The element `pⁿ/n!` of `D`, from `ℤ_p → W(𝔽_p) → W(R) → D`. -/
def coeff (n : ℕ) : Env O p :=
  algebraMap (Witt O p) (Env O p) (WittVector.map (ZMod.castHom dvd_rfl (PreTilt O p))
    (WittVector.fromPadicInt p (divFactorial p n)))

/-- `(pᵐ/m!) (pⁿ/n!) = C(m + n, m) p ^ (m + n)/(m + n)!` in `D`. -/
theorem coeff_mul (m n : ℕ) :
    coeff O p m * coeff O p n = ((m + n).choose m : Env O p) * coeff O p (m + n) := by
  rw [coeff, coeff, ← map_mul, ← map_mul, ← map_mul, divFactorial_mul, map_mul, map_mul, map_mul,
    map_natCast, map_natCast, map_natCast, coeff]

/-- The Frobenius of `D`: it extends the Frobenius of `W(R)` by `γ_n(x) ↦ (pⁿ/n!) y(x)ⁿ`. -/
theorem exists_envelope : ∃ φ : Env O p →+* Env O p,
    (∀ w : Witt O p, φ (algebraMap (Witt O p) (Env O p) w) =
        algebraMap (Witt O p) (Env O p) (frobenius w)) ∧
      ∀ (n : ℕ) (x : Ker O p), φ (dpow n x) = coeff O p n * divided O p x ^ n := by
  obtain ⟨F, hF, hF'⟩ := exists_lift ((algebraMap (Witt O p) (Env O p)).comp frobenius)
    (fun n (x : Ker O p) => coeff O p n * divided O p x ^ n)
    (fun x => by simp [coeff, divFactorial_zero])
    (fun n r x => by rw [divided_smul, RingHom.comp_apply]; ring)
    (fun m n x => by
      linear_combination divided O p x ^ (m + n) * coeff_mul O p m n)
    (fun n x y => by
      rw [divided_add, (Commute.all _ _).add_pow', mul_sum]
      refine sum_congr rfl fun kl hkl => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
      have h := coeff_mul O p kl.1 kl.2
      rw [hkl] at h
      rw [nsmul_eq_mul]
      linear_combination -(divided O p x ^ kl.1 * divided O p y ^ kl.2) * h)
  have hker : ∀ a ∈ Ideal.span (Set.range fun x : Ker O p =>
      DividedPowerAlgebra.dp (Witt O p) 1 x -
        algebraMap (Witt O p) (DividedPowerAlgebra (Witt O p) (Ker O p)) (x : Witt O p)),
      F a = 0 := fun a ha => by
    refine RingHom.mem_ker.mp ((Ideal.span_le (I := RingHom.ker F)).mpr ?_ ha)
    refine Set.range_subset_iff.mpr fun x => ?_
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, hF, hF', RingHom.comp_apply,
      ← natCast_mul_divided, coeff, divFactorial_one]
    simp
  exact ⟨Ideal.Quotient.lift _ F hker, hF, hF'⟩

/-- The Frobenius of `A_cris`: a ring endomorphism that extends the Frobenius of `W(R)`, with
`φ(γ_n(x)) = (pⁿ/n!) y(x)ⁿ` for `x` in the kernel of `θ`. -/
theorem exists_frobenius : ∃ φ : ACrys O p →+* ACrys O p,
    (∀ w : Witt O p, φ (algebraMap (Witt O p) (ACrys O p) w) =
        algebraMap (Witt O p) (ACrys O p) (frobenius w)) ∧
      ∀ (n : ℕ) (x : Ker O p), φ (algebraMap (Env O p) (ACrys O p) (dpow n x)) =
        algebraMap (Env O p) (ACrys O p) (coeff O p n * divided O p x ^ n) := by
  obtain ⟨ψ, hψ, hψ'⟩ := exists_envelope O p
  have hJ : (Ideal.span {(p : Env O p)}).map ψ ≤ Ideal.span {(p : Env O p)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  refine ⟨AdicCompletion.mapRingHom _ ψ hJ, fun w => ?_, fun n x => ?_⟩
  · rw [IsScalarTower.algebraMap_apply (Witt O p) (Env O p) (ACrys O p), mapRingHom_algebraMap, hψ,
      ← IsScalarTower.algebraMap_apply]
  · rw [mapRingHom_algebraMap, hψ']

end ComplementaryLemmas.CrystallineFrobenius
