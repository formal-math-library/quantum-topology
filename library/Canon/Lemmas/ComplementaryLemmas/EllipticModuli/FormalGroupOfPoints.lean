import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.FormalGroup.Basic
import Mathlib.RingTheory.MvPowerSeries.Trunc

/-!
# Formal group laws from operations on nilpotent elements

An operation on the nilpotent elements of all algebras over a ring `R` that is natural, associative
and has unit zero is the evaluation of a formal group law over `R`.  The value of a power series at
two elements with `n`-th power zero is that of its truncation below `(n, n)`.

## Main definitions

* `ComplementaryLemmas.FormalGroupOfPoints.value`: the value of a power series at two nilpotent elements.

## Main results

* `ComplementaryLemmas.FormalGroupOfPoints.exists_powerSeries`: every natural operation on nilpotent
  elements is the evaluation of a power series.
* `ComplementaryLemmas.FormalGroupOfPoints.exists_formalGroup`: if it is associative with unit zero, then
  the power series is a formal group law.
-/

universe u

noncomputable section

namespace ComplementaryLemmas.FormalGroupOfPoints

open MvPowerSeries

section Series

variable {σ : Type*} {R : Type*} [CommRing R]

/-- The power series without monomials all of whose exponents are below `n`. -/
def highIdeal (σ R : Type*) [CommRing R] (n : ℕ) : Ideal (MvPowerSeries σ R) where
  carrier := {f | ∀ d : σ →₀ ℕ, (∀ i, d i < n) → coeff d f = 0}
  zero_mem' := fun d _ => coeff_zero d
  add_mem' := fun {f g} hf hg d hd => by rw [map_add, hf d hd, hg d hd, add_zero]
  smul_mem' := fun c f hf d hd => by
    classical
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    rw [hf x.2 fun i => lt_of_le_of_lt ?_ (hd i), mul_zero]
    rw [← hx]
    exact Nat.le_add_left _ _

theorem X_pow_mem_highIdeal (i : σ) (n : ℕ) : (X i ^ n : MvPowerSeries σ R) ∈ highIdeal σ R n :=
  fun d hd => by
    classical
    rw [coeff_X_pow, if_neg]
    rintro rfl
    exact (hd i).ne (Finsupp.single_eq_same)

theorem pow_mem_highIdeal [Finite σ] {f : MvPowerSeries σ R} (hf : constantCoeff f = 0) (n : ℕ) :
    f ^ (1 + Nat.card σ * n) ∈ highIdeal σ R n := by
  have := Fintype.ofFinite σ
  intro d hd
  refine coeff_eq_zero_of_constantCoeff_nilpotent (m := 1) (by rw [hf, pow_one]) ?_
  rw [Finsupp.degree_eq_sum, Nat.card_eq_fintype_card]
  refine Nat.add_le_add_left ?_ _
  refine (Finset.sum_le_card_nsmul _ _ n fun i _ => (hd i).le).trans ?_
  rw [smul_eq_mul, Finset.card_univ]

/-- A power series that lies in all the ideals `highIdeal` is zero. -/
theorem eq_zero_of_mem_highIdeal [Finite σ] {f : MvPowerSeries σ R}
    (h : ∀ n, f ∈ highIdeal σ R n) : f = 0 := by
  have := Fintype.ofFinite σ
  ext d
  refine h (Finset.univ.sup d + 1) d fun i => ?_
  exact Nat.lt_succ_of_le (Finset.le_sup (f := d) (Finset.mem_univ i))

/-- Substitution of series whose `N`-th powers lie in an ideal. -/
theorem subst_mem_of_mem_highIdeal {τ : Type*} {N : ℕ} {f : MvPowerSeries (Fin 2) R}
    (hf : f ∈ highIdeal (Fin 2) R N) {a : Fin 2 → MvPowerSeries τ R} (ha : HasSubst a)
    {I : Ideal (MvPowerSeries τ R)} (hI : ∀ i, a i ^ N ∈ I) : f.subst a ∈ I := by
  let u : MvPowerSeries (Fin 2) R := fun d => if N ≤ d 0 then coeff d f else 0
  have hu (d : Fin 2 →₀ ℕ) : coeff d u = if N ≤ d 0 then coeff d f else 0 := rfl
  obtain ⟨v, hv⟩ : X 0 ^ N ∣ u := X_pow_dvd_iff.2 fun d hd => by rw [hu, if_neg (not_le.2 hd)]
  obtain ⟨w, hw⟩ : X 1 ^ N ∣ f - u := X_pow_dvd_iff.2 fun d hd => by
    rw [map_sub, hu]
    split_ifs with h
    · exact sub_self _
    · rw [sub_zero]
      refine hf d fun i => ?_
      fin_cases i
      · exact not_le.1 h
      · exact hd
  rw [← add_sub_cancel u f, hw, hv, subst_add ha, subst_mul ha, subst_mul ha, subst_pow ha,
    subst_pow ha, subst_X ha, subst_X ha]
  exact I.add_mem (I.mul_mem_right _ (hI 0)) (I.mul_mem_right _ (hI 1))

/-- The value of a polynomial at elements whose `n`-th powers are zero depends only on the
coefficients of the monomials with exponents below `n`. -/
theorem eval₂_eq_of_coeff {B : Type*} [CommRing B] (φ : R →+* B) {a : σ → B} {n : ℕ}
    (ha : ∀ i, a i ^ n = 0) {p q : MvPolynomial σ R}
    (h : ∀ d : σ →₀ ℕ, (∀ i, d i < n) → p.coeff d = q.coeff d) :
    MvPolynomial.eval₂ φ a p = MvPolynomial.eval₂ φ a q := by
  rw [← sub_eq_zero, ← MvPolynomial.eval₂_sub, MvPolynomial.eval₂_eq]
  refine Finset.sum_eq_zero fun d _ => ?_
  by_cases hd : ∀ i, d i < n
  · rw [MvPolynomial.coeff_sub, h d hd, sub_self, map_zero, zero_mul]
  · obtain ⟨i, hi⟩ := not_forall.1 hd
    rw [not_lt] at hi
    by_cases h0 : d i = 0
    · have hn : n = 0 := by omega
      have h1 : (1 : B) = 0 := by rw [← ha i, hn, pow_zero]
      exact (subsingleton_of_zero_eq_one h1.symm).elim _ _
    · have hi0 : a i ^ d i = 0 := pow_eq_zero_of_le hi (ha i)
      rw [Finset.prod_eq_zero (Finsupp.mem_support_iff.2 h0) hi0, mul_zero]

/-- The linear coefficients of a polynomial are its values at the dual number `ε`. -/
theorem snd_eval₂_single [DecidableEq σ] (i : σ) (p : MvPolynomial σ R) :
    (MvPolynomial.eval₂ (algebraMap R (DualNumber R)) (Pi.single i DualNumber.eps) p).snd =
      p.coeff (Finsupp.single i 1) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [MvPolynomial.eval₂_monomial, MvPolynomial.coeff_monomial]
    by_cases hd : ∀ j, j ≠ i → d j = 0
    · obtain ⟨k, rfl⟩ : ∃ k, d = Finsupp.single i k := ⟨d i, by
        ext j
        by_cases h : j = i
        · rw [h, Finsupp.single_eq_same]
        · rw [hd j h, Finsupp.single_eq_of_ne h]⟩
      rw [Finsupp.prod_single_index (by exact pow_zero _), Pi.single_eq_same]
      match k with
      | 0 =>
        rw [if_neg (fun h => one_ne_zero (Finsupp.single_injective i h).symm), pow_zero, mul_one]
        rfl
      | 1 =>
        rw [if_pos rfl, pow_one, ← Algebra.smul_def, TrivSqZeroExt.snd_smul, DualNumber.snd_eps,
          smul_eq_mul, mul_one]
      | k + 2 =>
        rw [if_neg (fun h => (by omega : k + 2 ≠ 1) (Finsupp.single_injective i h)), pow_add, sq,
          DualNumber.eps_mul_eps, mul_zero, mul_zero, TrivSqZeroExt.snd_zero]
    · obtain ⟨j, hj⟩ := not_forall.1 hd
      obtain ⟨hji, hj0⟩ := Classical.not_imp.1 hj
      rw [if_neg, Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hj0), mul_zero]
      · rfl
      · rw [Pi.single_eq_of_ne hji, zero_pow hj0]
      · rintro rfl
        exact hj0 (Finsupp.single_eq_of_ne hji)
  | add p q hp hq =>
    rw [MvPolynomial.eval₂_add, TrivSqZeroExt.snd_add, hp, hq, MvPolynomial.coeff_add]

theorem eval₂_map_eq {S A : Type*} [CommRing S] [Algebra R S] [CommRing A] [Algebra R A]
    (π : S →ₐ[R] A) (a b : S) (p : MvPolynomial (Fin 2) R) :
    MvPolynomial.eval₂ (algebraMap R A) ![π a, π b] p = π (MvPolynomial.aeval ![a, b] p) := by
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_def]
  congr 1
  funext i
  fin_cases i <;> rfl

end Series

section Law

variable {R : Type u} [CommRing R]

/-- The evaluation of a formal group law at nilpotent elements: for `aⁿ = bⁿ = 0` it is the value
of the truncation of the law below `(n, n)`. -/
def value (F : MvPowerSeries (Fin 2) R) {B : Type u} [CommRing B] [Algebra R B] (n : ℕ)
    (x y : B) : B :=
  MvPolynomial.eval₂ (algebraMap R B) ![x, y]
    (trunc R (Finsupp.equivFunOnFinite.symm fun _ => n) F)

variable (m : ∀ (B : Type u) [CommRing B] [Algebra R B],
  {b : B // IsNilpotent b} → {b : B // IsNilpotent b} → {b : B // IsNilpotent b})

variable {m} in
/-- A natural operation on nilpotent elements is given by polynomials. -/
theorem exists_polynomial (hm : ∀ ⦃B C : Type u⦄ [CommRing B] [Algebra R B] [CommRing C]
    [Algebra R C] (f : B →ₐ[R] C) x y,
      (m C ⟨f x.1, x.2.map f⟩ ⟨f y.1, y.2.map f⟩ : C) = f (m B x y)) (n : ℕ) :
    ∃ g : MvPolynomial (Fin 2) R, ∀ (B : Type u) [CommRing B] [Algebra R B]
      (x y : {b : B // IsNilpotent b}), x.1 ^ n = 0 → y.1 ^ n = 0 →
        (m B x y : B) = MvPolynomial.eval₂ (algebraMap R B) ![x.1, y.1] g := by
  let I : Ideal (MvPolynomial (Fin 2) R) := Ideal.span (Set.range fun i => MvPolynomial.X i ^ n)
  have hX (i : Fin 2) : Ideal.Quotient.mk I (MvPolynomial.X i) ^ n = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective
    (m (MvPolynomial (Fin 2) R ⧸ I) ⟨_, n, hX 0⟩ ⟨_, n, hX 1⟩).1
  refine ⟨g, fun B _ _ x y hx hy => ?_⟩
  let f : MvPolynomial (Fin 2) R ⧸ I →ₐ[R] B := Ideal.Quotient.liftₐ I
    (MvPolynomial.aeval ![x.1, y.1]) fun p hp => by
      refine (Ideal.span_le (I := RingHom.ker (MvPolynomial.aeval ![x.1, y.1]))).2 ?_ hp
      rintro _ ⟨i, rfl⟩
      change MvPolynomial.aeval ![x.1, y.1] _ = 0
      rw [map_pow, MvPolynomial.aeval_X]
      fin_cases i
      · exact hx
      · exact hy
  have hf (p : MvPolynomial (Fin 2) R) : f (Ideal.Quotient.mk I p) =
      MvPolynomial.eval₂ (algebraMap R B) ![x.1, y.1] p := rfl
  have h0 := (hf _).trans (MvPolynomial.eval₂_X (algebraMap R B) ![x.1, y.1] 0)
  have h1 := (hf _).trans (MvPolynomial.eval₂_X (algebraMap R B) ![x.1, y.1] 1)
  rw [← hf, hg, ← hm f]
  congr 2
  · exact Subtype.ext h0.symm
  · exact Subtype.ext h1.symm

variable {m} in
/-- A natural operation on nilpotent elements is the evaluation of a power series. -/
theorem exists_powerSeries (hm : ∀ ⦃B C : Type u⦄ [CommRing B] [Algebra R B] [CommRing C]
    [Algebra R C] (f : B →ₐ[R] C) x y,
      (m C ⟨f x.1, x.2.map f⟩ ⟨f y.1, y.2.map f⟩ : C) = f (m B x y)) :
    ∃ F : MvPowerSeries (Fin 2) R, ∀ (B : Type u) [CommRing B] [Algebra R B]
      (x y : {b : B // IsNilpotent b}) (n : ℕ), x.1 ^ n = 0 → y.1 ^ n = 0 →
        (m B x y : B) = value F n x.1 y.1 := by
  choose g hg using exists_polynomial hm
  have hgg {n k : ℕ} (hkn : k ≤ n) {d : Fin 2 →₀ ℕ} (hd : ∀ i, d i < k) :
      (g n).coeff d = (g k).coeff d := by
    let I := highIdeal (Fin 2) R k
    let π := Ideal.Quotient.mkₐ R I
    have hX (i : Fin 2) : π (X i) ^ k = 0 := by
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (X_pow_mem_highIdeal i k)
    have he (p : MvPolynomial (Fin 2) R) :
        MvPolynomial.eval₂ (algebraMap R (MvPowerSeries (Fin 2) R ⧸ I)) ![π (X 0), π (X 1)] p =
          π p := by
      rw [eval₂_map_eq, ← subst_coe]
      congr 1
      refine Eq.trans ?_ (congrFun subst_self (p : MvPowerSeries (Fin 2) R))
      congr 1
      funext i
      fin_cases i <;> rfl
    have h := hg n _ ⟨π (X 0), k, hX 0⟩ ⟨π (X 1), k, hX 1⟩ (pow_eq_zero_of_le hkn (hX 0))
      (pow_eq_zero_of_le hkn (hX 1))
    rw [hg k _ _ _ (hX 0) (hX 1), he, he] at h
    have := (Ideal.Quotient.eq.1 h.symm) d hd
    rwa [map_sub, MvPolynomial.coeff_coe, MvPolynomial.coeff_coe, sub_eq_zero] at this
  let F : MvPowerSeries (Fin 2) R := fun d => (g (max (d 0) (d 1) + 1)).coeff d
  refine ⟨F, fun B _ _ x y n hx hy => ?_⟩
  rw [hg n B x y hx hy, value]
  refine eval₂_eq_of_coeff _ (n := n) (fun i => ?_) fun d hd => ?_
  · fin_cases i
    · exact hx
    · exact hy
  · rw [coeff_trunc, if_pos]
    · exact hgg (by have := hd 0; have := hd 1; omega) fun i => by fin_cases i <;> simp
    · refine lt_of_le_of_ne (fun i => (hd i).le) fun h => ?_
      exact (hd 0).ne (congrArg (fun e : Fin 2 →₀ ℕ => e 0) h)

/-- The value of the power series of a natural operation, as a substitution. -/
theorem mk_subst_eq {F : MvPowerSeries (Fin 2) R} (hF : ∀ (B : Type u) [CommRing B] [Algebra R B]
      (x y : {b : B // IsNilpotent b}) (n : ℕ), x.1 ^ n = 0 → y.1 ^ n = 0 →
        (m B x y : B) = value F n x.1 y.1) (n : ℕ) {a b : MvPowerSeries (Fin 3) R}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0)
    (ha' : IsNilpotent (Ideal.Quotient.mk (highIdeal (Fin 3) R n) a))
    (hb' : IsNilpotent (Ideal.Quotient.mk (highIdeal (Fin 3) R n) b)) :
    (m _ ⟨_, ha'⟩ ⟨_, hb'⟩).1 = Ideal.Quotient.mk (highIdeal (Fin 3) R n) (F.subst ![a, b]) := by
  let π := Ideal.Quotient.mkₐ R (highIdeal (Fin 3) R n)
  let N := 1 + Nat.card (Fin 3) * n
  have hπ {c : MvPowerSeries (Fin 3) R} (hc : constantCoeff c = 0) : π c ^ N = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (pow_mem_highIdeal hc n)
  have hs : HasSubst ![a, b] := hasSubst_of_constantCoeff_zero fun i => by
    fin_cases i
    · exact ha
    · exact hb
  rw [hF _ _ _ N (hπ ha) (hπ hb), value]
  refine (eval₂_map_eq π a b _).trans ?_
  rw [← subst_coe]
  refine Ideal.Quotient.eq.2 ?_
  rw [← subst_sub hs]
  refine subst_mem_of_mem_highIdeal (N := N) (fun d hd => ?_) hs fun i => ?_
  · rw [map_sub, MvPolynomial.coeff_coe, coeff_trunc, if_pos, sub_self]
    refine lt_of_le_of_ne (fun i => (hd i).le) fun h => ?_
    exact (hd 0).ne (congrArg (fun e : Fin 2 →₀ ℕ => e 0) h)
  · fin_cases i
    · exact pow_mem_highIdeal ha n
    · exact pow_mem_highIdeal hb n

variable {m} in
/-- A natural associative operation on nilpotent elements with unit zero is given by a formal group
law. -/
theorem exists_formalGroup (hm : ∀ ⦃B C : Type u⦄ [CommRing B] [Algebra R B] [CommRing C]
      [Algebra R C] (f : B →ₐ[R] C) x y,
        (m C ⟨f x.1, x.2.map f⟩ ⟨f y.1, y.2.map f⟩ : C) = f (m B x y))
    (h₁ : ∀ (B : Type u) [CommRing B] [Algebra R B] x, m B ⟨0, .zero⟩ x = x)
    (h₂ : ∀ (B : Type u) [CommRing B] [Algebra R B] x, m B x ⟨0, .zero⟩ = x)
    (h : ∀ (B : Type u) [CommRing B] [Algebra R B] x y z, m B (m B x y) z = m B x (m B y z)) :
    ∃ F : FormalGroup R, ∀ (B : Type u) [CommRing B] [Algebra R B] (x y : {b : B // IsNilpotent b})
      (n : ℕ), x.1 ^ n = 0 → y.1 ^ n = 0 → (m B x y : B) = value F.toPowerSeries n x.1 y.1 := by
  obtain ⟨F, hF⟩ := exists_powerSeries hm
  have hε : DualNumber.eps (R := R) ^ 2 = 0 := (sq _).trans DualNumber.eps_mul_eps
  have h0 : (0 : DualNumber R) ^ 2 = 0 := zero_pow two_ne_zero
  have ht (d : Fin 2 →₀ ℕ) (hd : ∀ i, d i < 2) :
      (trunc R (Finsupp.equivFunOnFinite.symm fun _ => 2) F).coeff d = coeff d F := by
    rw [coeff_trunc, if_pos]
    refine lt_of_le_of_ne (fun i => (hd i).le) fun h => ?_
    exact (hd 0).ne (congrArg (fun e : Fin 2 →₀ ℕ => e 0) h)
  have hF0 : constantCoeff F = 0 := by
    have := hF R ⟨0, .zero⟩ ⟨0, .zero⟩ 2 (zero_pow two_ne_zero) (zero_pow two_ne_zero)
    rw [h₁, value, show (![0, 0] : Fin 2 → R) = 0 by funext i; fin_cases i <;> rfl,
      ← MvPolynomial.aeval_def, MvPolynomial.aeval_zero, MvPolynomial.constantCoeff_eq,
      ht 0 fun i => two_pos] at this
    exact this.symm
  have hs {a b : MvPowerSeries (Fin 3) R} (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
      constantCoeff (F.subst ![a, b]) = 0 := by
    have h' : ∀ i, constantCoeff ((![a, b] : Fin 2 → MvPowerSeries (Fin 3) R) i) = 0 := fun i => by
      fin_cases i
      · exact ha
      · exact hb
    exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero h') h' hF0
  have hl (i j : Fin 2) : Finsupp.single i 1 j < 2 := by
    rw [Finsupp.single_apply]
    split_ifs <;> omega
  have hv {x y : DualNumber R} (i : Fin 2)
      (hx : x = (Pi.single i DualNumber.eps : Fin 2 → DualNumber R) 0)
      (hy : y = (Pi.single i DualNumber.eps : Fin 2 → DualNumber R) 1) :
      ![x, y] = Pi.single i DualNumber.eps := by
    funext j
    fin_cases j
    · exact hx
    · exact hy
  refine ⟨⟨F, hF0, ?_, ?_, ?_⟩, hF⟩
  · have := congrArg TrivSqZeroExt.snd (hF (DualNumber R) ⟨_, 2, hε⟩ ⟨0, .zero⟩ 2 hε h0)
    rw [h₂, value, hv 0 (by rfl) (by rfl), snd_eval₂_single, ht _ (hl 0)] at this
    exact this.symm
  · have := congrArg TrivSqZeroExt.snd (hF (DualNumber R) ⟨0, .zero⟩ ⟨_, 2, hε⟩ 2 h0 hε)
    rw [h₁, value, hv 1 (by rfl) (by rfl), snd_eval₂_single, ht _ (hl 1)] at this
    exact this.symm
  · have hX (i : Fin 3) : constantCoeff (X i : MvPowerSeries (Fin 3) R) = 0 := constantCoeff_X i
    refine sub_eq_zero.1 (eq_zero_of_mem_highIdeal fun n => Ideal.Quotient.eq.1 ?_)
    have hn {a : MvPowerSeries (Fin 3) R} (ha : constantCoeff a = 0) :
        IsNilpotent (Ideal.Quotient.mk (highIdeal (Fin 3) R n) a) :=
      ⟨_, (map_pow _ _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (pow_mem_highIdeal ha n))⟩
    have h01 := hs (hX 0) (hX 1)
    have h12 := hs (hX 1) (hX 2)
    rw [← mk_subst_eq m hF n h01 (hX 2) (hn h01) (hn (hX 2)),
      ← mk_subst_eq m hF n (hX 0) h12 (hn (hX 0)) (hn h12)]
    have e01 : m _ ⟨_, hn (hX 0)⟩ ⟨_, hn (hX 1)⟩ = ⟨_, hn h01⟩ :=
      Subtype.ext (mk_subst_eq m hF n (hX 0) (hX 1) (hn (hX 0)) (hn (hX 1)))
    have e12 : m _ ⟨_, hn (hX 1)⟩ ⟨_, hn (hX 2)⟩ = ⟨_, hn h12⟩ :=
      Subtype.ext (mk_subst_eq m hF n (hX 1) (hX 2) (hn (hX 1)) (hn (hX 2)))
    rw [← e01, ← e12, h]

end Law

end ComplementaryLemmas.FormalGroupOfPoints
