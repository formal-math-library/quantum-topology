/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Positivity.Elementary
import Canon.Lemmas.Cluster.Scattering.ConsistentFamily
import Canon.Lemmas.Cluster.Scattering.TruncSeries

/-!
# Wall functions as products of binomials

A series with constant term one over a binomial ring is, to each degree, a product of powers of
the binomials `1 + X ^ (i + 1)` with exponents in the ring. Hence a crossing of a wall at the parameter `1` is a
product of elementary maps, and a composite of crossings is the product of all of them.

## Main definitions

* `Cluster.Positivity.eulerExponent`, `Cluster.Positivity.eulerProduct`;
* `Cluster.Positivity.classicalForm`: the skew form of an exchange matrix;
* `Cluster.Positivity.wallList`: the elementary maps of a wall function.

## Main statements

* `Cluster.Positivity.coeff_nonneg_of_eulerExponent_nonneg`;
* `Cluster.Positivity.coeff_eventProduct_eq_prodMap`.
-/

namespace Cluster.Positivity

open Matrix Finset

/-! ### Exponents of a series -/

/-- The degree `i + 1` of one variable is not zero. -/
theorem unitDegree_ne_zero (i : ℕ) : Finsupp.single () (i + 1) ≠ 0 := by simp

/-- The power `(1 + X ^ (i + 1)) ^ e`. -/
noncomputable def binomialPower {R : Type*} [CommRing R] [BinomialRing R] (i : ℕ) (e : R) :
    PowerSeries R :=
  rayHom (unitDegree_ne_zero i) (PowerSeries.binomialSeries R e)

section Binomial

variable {R : Type*} [CommRing R] [BinomialRing R] (i : ℕ)

/-- The coefficient at a multiple of `i + 1`. -/
theorem coeff_binomialPower_mul (e : R) (k : ℕ) :
    PowerSeries.coeff (k * (i + 1)) (binomialPower i e) = Ring.choose e k := by
  have h := coeff_rayHom (unitDegree_ne_zero i) (PowerSeries.binomialSeries R e) k
  rw [Finsupp.smul_single, smul_eq_mul, PowerSeries.binomialSeries_coeff, smul_eq_mul,
    mul_one] at h
  exact h

/-- No coefficient off the multiples of `i + 1`. -/
theorem coeff_binomialPower_of_not_dvd (e : R) {k : ℕ} (hk : ¬ i + 1 ∣ k) :
    PowerSeries.coeff k (binomialPower i e) = 0 := by
  refine coeff_rayHom_of_forall_ne (unitDegree_ne_zero i) _ fun j hj => hk ⟨j, ?_⟩
  have := congrArg (fun w : Unit →₀ ℕ => w ()) hj
  simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul] at this
  rw [this, mul_comm]

/-- The constant term of a power of a binomial. -/
theorem constantCoeff_binomialPower (e : R) : PowerSeries.constantCoeff (binomialPower i e) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← zero_mul (i + 1),
    coeff_binomialPower_mul, Ring.choose_zero_right]

/-- Exponents add. -/
theorem binomialPower_add (a b : R) :
    binomialPower i (a + b) = binomialPower i a * binomialPower i b := by
  rw [binomialPower, PowerSeries.binomialSeries_add, map_mul]
  rfl

/-- The exponent zero gives one. -/
theorem binomialPower_zero : binomialPower i (0 : R) = 1 := by
  rw [binomialPower, PowerSeries.binomialSeries_zero, map_one]

/-- Powers multiply the exponent. -/
theorem binomialPower_pow (a : R) (n : ℕ) : binomialPower i a ^ n = binomialPower i (n * a) := by
  induction n with
  | zero => simp [binomialPower_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← binomialPower_add]
    push_cast
    ring_nf

end Binomial

/-- The product of the first `J` powers of binomials of a series. -/
noncomputable def eulerProduct {R : Type*} [CommRing R] [BinomialRing R] (f : PowerSeries R) :
    ℕ → PowerSeries R
  | 0 => 1
  | J + 1 => eulerProduct f J *
      binomialPower J (PowerSeries.coeff (J + 1) f - PowerSeries.coeff (J + 1) (eulerProduct f J))

/-- The exponent of `1 + X ^ (i + 1)` in the product of binomials equal to `f`. -/
noncomputable def eulerExponent {R : Type*} [CommRing R] [BinomialRing R] (f : PowerSeries R)
    (i : ℕ) : R :=
  PowerSeries.coeff (i + 1) f - PowerSeries.coeff (i + 1) (eulerProduct f i)

/-- The product has the exponents of the series. -/
theorem eulerProduct_eq_prod {R : Type*} [CommRing R] [BinomialRing R] (f : PowerSeries R) (J : ℕ) :
    eulerProduct f J = ∏ i ∈ Finset.range J, binomialPower i (eulerExponent f i) := by
  induction J with
  | zero => rfl
  | succ J ih => rw [Finset.prod_range_succ, ← ih]; rfl

/-- The product has constant term one. -/
theorem constantCoeff_eulerProduct {R : Type*} [CommRing R] [BinomialRing R] (f : PowerSeries R)
    (J : ℕ) :
    PowerSeries.constantCoeff (eulerProduct f J) = 1 := by
  rw [eulerProduct_eq_prod, map_prod]
  exact Finset.prod_eq_one fun i _ => constantCoeff_binomialPower i _

/-- The product has the coefficients of the series up to its length. -/
theorem coeff_eulerProduct {R : Type*} [CommRing R] [BinomialRing R] {f : PowerSeries R} (hf : PowerSeries.constantCoeff f = 1) :
    ∀ J k, k ≤ J → PowerSeries.coeff k (eulerProduct f J) = PowerSeries.coeff k f := by
  intro J
  induction J with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := Nat.le_zero.1 hk
    simp [eulerProduct, hf]
  | succ J ih =>
    intro k hk
    rw [eulerProduct, PowerSeries.coeff_mul]
    set e := PowerSeries.coeff (J + 1) f - PowerSeries.coeff (J + 1) (eulerProduct f J)
    have hb : ∀ b ≤ k, b ≠ 0 → b ≠ J + 1 → PowerSeries.coeff b (binomialPower J e) = 0 :=
      fun b hb h0 h1 => coeff_binomialPower_of_not_dvd J e fun hd =>
        h1 (le_antisymm (hb.trans hk) (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd))
    rcases hk.lt_or_eq with hlt | rfl
    · rw [Finset.sum_eq_single (k, 0)]
      · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_binomialPower, mul_one,
          ih k (Nat.lt_succ_iff.1 hlt)]
      · rintro ⟨a, b⟩ hab hne
        rw [mem_antidiagonal] at hab
        rw [hb b (by omega) (fun h0 => hne (Prod.ext (by dsimp; omega) h0)) (by omega), mul_zero]
      · exact fun h => absurd (mem_antidiagonal.2 (add_zero k)) h
    · rw [← Finset.sum_subset (s₁ := {(J + 1, 0), (0, J + 1)}) ?_ ?_,
        Finset.sum_pair (by simp), PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_binomialPower,
        constantCoeff_eulerProduct]
      · have h1 := coeff_binomialPower_mul J e 1
        rw [one_mul, Ring.choose_one_right] at h1
        rw [h1]
        ring
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> simp
      · rintro ⟨a, b⟩ hp hnot
        rw [mem_antidiagonal] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hnot
        rw [hb b (by omega) (fun h0 => hnot.1 ⟨by omega, h0⟩) (fun h0 => hnot.2 ⟨by omega, h0⟩),
          mul_zero]

/-- The exponents up to a degree depend on the coefficients up to it only. -/
theorem eulerExponent_congr {R : Type*} [CommRing R] [BinomialRing R] {f f' : PowerSeries R} : ∀ {J : ℕ},
    (∀ k ≤ J, PowerSeries.coeff k f = PowerSeries.coeff k f') →
      eulerProduct f J = eulerProduct f' J ∧
        ∀ i < J, eulerExponent f i = eulerExponent f' i
  | 0, _ => ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | J + 1, h => by
    obtain ⟨h1, h2⟩ := eulerExponent_congr (J := J) fun k hk => h k (Nat.le_succ_of_le hk)
    have he : eulerExponent f J = eulerExponent f' J := by
      rw [eulerExponent, eulerExponent, h1, h (J + 1) le_rfl]
    refine ⟨?_, fun i hi => ?_⟩
    · rw [eulerProduct, eulerProduct, ← h1, h (J + 1) le_rfl]
    · rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hlt | rfl
      · exact h2 i hlt
      · exact he

/-- The series `1` has no exponents. -/
theorem eulerExponent_of_eq_one {R : Type*} [CommRing R] [BinomialRing R] {f : PowerSeries R}
    {i : ℕ} (h : ∀ k ≤ i + 1, PowerSeries.coeff k f = PowerSeries.coeff k (1 : PowerSeries R)) :
    eulerExponent f i = 0 := by
  rw [(eulerExponent_congr h).2 i (Nat.lt_succ_self i)]
  have h1 : ∀ J, eulerProduct (1 : PowerSeries R) J = 1 := fun J => by
    induction J with
    | zero => rfl
    | succ J ih => rw [eulerProduct, ih, sub_self, binomialPower_zero, mul_one]
  rw [eulerExponent, h1, sub_self]

/-- A power of `1 + X` has its exponent at `X` and no other. -/
theorem eulerExponent_binomialPower_zero {R : Type*} [CommRing R] [BinomialRing R] (e : R)
    (i : ℕ) : eulerExponent (binomialPower 0 e) i = if i = 0 then e else 0 := by
  have hb : PowerSeries.coeff 1 (binomialPower 0 e) = e := by
    simpa [Ring.choose_one_right] using coeff_binomialPower_mul 0 e 1
  have h1 : ∀ J, eulerProduct (binomialPower 0 e) (J + 1) = binomialPower 0 e := fun J => by
    induction J with
    | zero => simp [eulerProduct, hb]
    | succ J ih => rw [eulerProduct, ih, sub_self, binomialPower_zero, mul_one]
  rcases i with - | i
  · simp [eulerExponent, eulerProduct, hb]
  · rw [eulerExponent, h1, sub_self, if_neg (by omega)]

/-- The power `1` of a binomial is the binomial. -/
theorem binomialPower_zero_one {R : Type*} [CommRing R] [BinomialRing R] :
    binomialPower 0 (1 : R) = 1 + PowerSeries.X := by
  ext k
  have hk := coeff_binomialPower_mul 0 (1 : R) k
  rw [zero_add, mul_one] at hk
  rw [hk, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X, ← Nat.cast_one,
    Ring.choose_natCast]
  rcases k with - | - | k <;> simp [Nat.choose_eq_zero_of_lt]

/-- A series with non-negative exponents up to a degree has non-negative coefficients there. -/
theorem coeff_nonneg_of_eulerExponent_nonneg {f : PowerSeries ℤ}
    (hf : PowerSeries.constantCoeff f = 1) {J : ℕ} (h : ∀ i < J, 0 ≤ eulerExponent f i) :
    0 ≤ PowerSeries.coeff J f := by
  rw [← coeff_eulerProduct hf J J le_rfl, eulerProduct_eq_prod]
  refine (Finset.prod_induction _ (fun g : PowerSeries ℤ => ∀ k, 0 ≤ PowerSeries.coeff k g)
    (fun a b ha hb k => ?_) (fun k => ?_) fun i hi k => ?_) J
  · rw [PowerSeries.coeff_mul]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (ha _) (hb _)
  · rw [PowerSeries.coeff_one]
    split_ifs <;> norm_num
  · by_cases hk : i + 1 ∣ k
    · obtain ⟨c, rfl⟩ := hk
      obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le (h i (Finset.mem_range.1 hi))
      rw [mul_comm (i + 1) c, coeff_binomialPower_mul, he, Ring.choose_natCast]
      exact Nat.cast_nonneg _
    · rw [coeff_binomialPower_of_not_dvd _ _ hk]

/-! ### Crossings at the parameter one -/

/-- The crossing series of a product. -/
theorem crossingSeries_prod {R κ : Type*} [CommRing R] (q : Rˣ) (s : Finset κ)
    (f : κ → PowerSeries R) (hf : ∀ i ∈ s, PowerSeries.constantCoeff (f i) = 1) (h : ℤ)
    (σ : SignType) :
    crossingSeries q (∏ i ∈ s, f i) h σ = ∏ i ∈ s, crossingSeries q (f i) h σ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [crossingSeries_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      crossingSeries_mul q (hf a (Finset.mem_insert_self a s)) (by
        rw [map_prod]
        exact Finset.prod_eq_one fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Crossing a power of a binomial downwards multiplies the exponent by the height. -/
theorem crossingSeries_binomialPower {R : Type*} [CommRing R] [BinomialRing R] (i : ℕ) (e : R)
    (s : ℤ) : crossingSeries 1 (binomialPower i e) s (-1) = binomialPower i (e * s) := by
  have hw : wallFactor 1 (binomialPower i e) s = binomialPower i (s.natAbs * e) := by
    simp [wallFactor, binomialPower_pow]
  rw [crossingSeries, hw]
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [sign_neg hs, if_pos rfl]
    refine left_inv_eq_right_inv (PowerSeries.invOfUnit_mul _ 1
      (by rw [constantCoeff_binomialPower, Units.val_one])) ?_
    rw [← binomialPower_add, ← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hs.le, Int.cast_neg]
    ring_nf
    exact binomialPower_zero i
  · simp
  · rw [sign_pos hs, if_neg (by decide), ← Int.cast_natCast, Int.natAbs_of_nonneg hs.le,
      mul_comm]

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ}

/-- The skew form of an exchange matrix: the exponents `p*(v)` and the heights. -/
noncomputable def classicalForm (hB : ∀ i j : ex, B i j = -B j i) : SkewForm ex (ι → ℤ) where
  expo := ⟨⟨wallExponent B, wallExponent_zero B⟩, wallExponent_add B⟩
  normal :=
    { toFun := fun v =>
        { toFun := fun m => (wallHeight v m : ℚ)
          map_zero' := by simp [wallHeight_zero_right]
          map_add' := fun a b => by simp [wallHeight_add_right] }
      map_zero' := by
        refine AddMonoidHom.ext fun m => ?_
        simp [wallHeight_zero]
      map_add' := fun a b => by
        refine AddMonoidHom.ext fun m => ?_
        simp [wallHeight_add] }
  normal_expo u v := by
    have h := degreePairing_comm hB u v
    simp only [degreePairing] at h
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, h, Int.cast_neg]

/-- The exponent of a degree. -/
theorem classicalForm_expo (hB : ∀ i j : ex, B i j = -B j i) (v : ex →₀ ℕ) :
    (classicalForm hB).expo v = wallExponent B v := rfl

/-- The linear form of a degree. -/
theorem classicalForm_normal (hB : ∀ i j : ex, B i j = -B j i) (v : ex →₀ ℕ) (m : ι → ℤ) :
    (classicalForm hB).normal v m = wallHeight v m := rfl

omit [Fintype ι] in
/-- The maps of a wall function up to a length: at `(i + 1) • n` the exponent over `i + 1`. -/
noncomputable def wallList (n : ex →₀ ℕ) (f : PowerSeries ℚ) (J : ℕ) :
    List ((ex →₀ ℕ) × ℚ) :=
  (List.range J).map fun i => ((i + 1) • n, eulerExponent f i / (i + 1))

/-- A composite of multiples of one degree multiplies the series. -/
theorem prodMap_toFun_of_pairing_eq_zero {σ V : Type*} [AddCommGroup V] (S : SkewForm σ V)
    {l : List ((σ →₀ ℕ) × ℚ)}
    (h : l.Pairwise fun e e' => S.normal e'.1 (S.expo e.1) = 0) (m : V) :
    (S.prodMap l).toFun m = (l.map fun e => (S.elem e).toFun m).prod := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨he, hl⟩ := List.pairwise_cons.1 h
    have hfix : (S.prodMap l).act ((S.elem e).toFun m) = (S.elem e).toFun m := by
      clear h hl ih
      induction l with
      | nil => rw [SkewForm.prodMap_nil, MonomialMap.act_one]
      | cons x l ihl =>
        obtain ⟨v, a⟩ := e
        obtain ⟨u, c⟩ := x
        rw [SkewForm.prodMap_cons, MonomialMap.act_mul,
          S.act_elem_elem_of_pairing_eq_zero a c (he (u, c) List.mem_cons_self),
          ihl fun y hy => he y (List.mem_cons_of_mem _ hy)]
    rw [SkewForm.prodMap_cons, MonomialMap.mul_toFun, hfix, ih hl, List.map_cons, List.prod_cons,
      mul_comm]

/-- The coefficients of a composite of monomial maps. -/
theorem MonomialMap.coeff_mul_toFun {σ V : Type*} [DecidableEq σ] [AddCommGroup V]
    {S : SkewForm σ V} (F G : MonomialMap S) (m : V) (ν : σ →₀ ℕ) :
    MvPowerSeries.coeff ν ((F * G).toFun m) = ∑ p ∈ antidiagonal ν,
      MvPowerSeries.coeff p.1 (F.toFun m) *
        MvPowerSeries.coeff p.2 (G.toFun (m + S.expo p.1)) := by
  rw [MonomialMap.mul_toFun, mul_comm, MvPowerSeries.coeff_mul]
  simp only [MonomialMap.coeff_act, Finset.sum_mul, G.map_add', MvPowerSeries.coeff_mul,
    Finset.mul_sum, mul_assoc]
  rw [sum_antidiagonal_assoc (fun a b c => MvPowerSeries.coeff a (F.toFun m) *
    (MvPowerSeries.coeff b (G.toFun (S.expo a)) * MvPowerSeries.coeff c (G.toFun m))) ν]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Finset.sum_equiv (Equiv.prodComm _ _) (fun r => by simp [add_comm]) fun r _ => ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  ring

/-- The coefficients of a crossing are those of the product of its elementary maps. -/
theorem coeff_wallAutomorphism_eq_prodMap [DecidableEq ι] (hB : ∀ i j : ex, B i j = -B j i)
    {n : ex →₀ ℕ} (hn : n ≠ 0) {f : PowerSeries ℚ} (hf : PowerSeries.constantCoeff f = 1)
    {J : ℕ} (m : ι → ℤ) {ν : ex →₀ ℕ} (hν : ν.degree < (J + 1) * n.degree) :
    MvPowerSeries.coeff ν (wallAutomorphism (1 : ℚˣ) n f (-1) m) =
      MvPowerSeries.coeff ν (((classicalForm hB).prodMap (wallList n f J)).toFun m) := by
  classical
  set s := wallHeight n m with hs
  have hpair : (wallList n f J).Pairwise
      fun e e' => (classicalForm hB).normal e'.1 ((classicalForm hB).expo e.1) = 0 := by
    refine List.pairwise_map.2 (List.Pairwise.imp (fun {a b} _ => ?_) (List.pairwise_lt_range))
    rw [map_nsmul, AddMonoidHom.map_nsmul, map_nsmul, AddMonoidHom.smul_apply,
      SkewForm.normal_expo_self, smul_zero, smul_zero]
  set P : PowerSeries ℚ := ∏ i ∈ Finset.range J, binomialPower i (eulerExponent f i * s)
  have hprod : ((classicalForm hB).prodMap (wallList n f J)).toFun m = rayHom hn P := by
    rw [prodMap_toFun_of_pairing_eq_zero _ hpair, map_prod, wallList, List.map_map,
      ← List.prod_toFinset _ List.nodup_range, List.toFinset_range]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hin : (i + 1) • n ≠ 0 := smul_ne_zero (Nat.succ_ne_zero i) hn
    have hexp : eulerExponent f i / (i + 1) * (classicalForm hB).normal ((i + 1) • n) m =
        eulerExponent f i * s := by
      rw [map_nsmul, AddMonoidHom.smul_apply, classicalForm_normal, nsmul_eq_mul, ← hs]
      push_cast
      field_simp
    rw [Function.comp_apply, SkewForm.elem_toFun _ hin, hexp]
    ext μ
    by_cases hμ : ∃ j : ℕ, μ = j • ((i + 1) • n)
    · obtain ⟨j, rfl⟩ := hμ
      rw [coeff_rayHom hin, smul_smul, coeff_rayHom hn, coeff_binomialPower_mul,
        PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one]
    · push Not at hμ
      rw [coeff_rayHom_of_forall_ne hin _ hμ]
      by_cases hμ' : ∃ j : ℕ, μ = j • n
      · obtain ⟨j, rfl⟩ := hμ'
        rw [coeff_rayHom hn, coeff_binomialPower_of_not_dvd]
        rintro ⟨c, rfl⟩
        exact hμ c (by rw [smul_smul, mul_comm])
      · push Not at hμ'
        rw [coeff_rayHom_of_forall_ne hn _ hμ']
  rw [hprod, wallAutomorphism]
  by_cases hν' : ∃ j : ℕ, ν = j • n
  · obtain ⟨j, rfl⟩ := hν'
    rw [map_nsmul, smul_eq_mul] at hν
    have hjJ : j ≤ J := Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_right hν)
    rw [coeff_monomialAutomorphism_nsmul _ hn, coeff_rayHom hn, one_zpow, Units.val_one, one_mul,
      coeff_crossingSeries_congr _ hf (constantCoeff_eulerProduct f J) (J := j)
        (fun k hk => (coeff_eulerProduct hf J k (hk.trans hjJ)).symm), eulerProduct_eq_prod,
      crossingSeries_prod _ _ _ fun i _ => constantCoeff_binomialPower i _]
    simp only [crossingSeries_binomialPower, P, s]
  · push Not at hν'
    rw [coeff_monomialAutomorphism_eq_zero _ _ _ _ hν', coeff_rayHom_of_forall_ne hn _ hν']

/-- The coefficients of a composite of downward crossings are those of all their elementary
maps, the first crossing first. -/
theorem coeff_eventProduct_eq_prodMap [DecidableEq ι] (hB : ∀ i j : ex, B i j = -B j i) {N : ℕ}
    {l : List ((ex →₀ ℕ) × PowerSeries ℚ × SignType)} (hl : IsEventSeq l)
    (hσ : ∀ e ∈ l, e.2.2 = -1) (m : ι → ℤ) {ν : ex →₀ ℕ} (hν : ν.degree ≤ N) :
    MvPowerSeries.coeff ν (eventProduct B (1 : ℚˣ) l m) =
      MvPowerSeries.coeff ν (((classicalForm hB).prodMap
        (l.flatMap fun e => wallList e.1 e.2.1 N)).toFun m) := by
  classical
  induction l generalizing m ν with
  | nil => simp [eventProduct, SkewForm.prodMap_nil, MonomialMap.one_toFun]
  | cons e l ih =>
    obtain ⟨hn, hf⟩ := hl e List.mem_cons_self
    rw [List.flatMap_cons, SkewForm.prodMap_append, MonomialMap.coeff_mul_toFun, eventProduct,
      coeff_crossingComp]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hd : p.1.degree + p.2.degree = ν.degree := by rw [← map_add, mem_antidiagonal.1 hp]
    have hlt : p.1.degree < (N + 1) * e.1.degree :=
      lt_of_lt_of_le (show p.1.degree < (N + 1) * 1 by omega) (Nat.mul_le_mul_left _
        (Nat.pos_of_ne_zero fun h0 => hn ((Finsupp.degree_eq_zero_iff _).1 h0)))
    rw [hσ e List.mem_cons_self, coeff_wallAutomorphism_eq_prodMap hB hn hf _ hlt,
      ih (fun x hx => hl x (List.mem_cons_of_mem e hx))
        (fun x hx => hσ x (List.mem_cons_of_mem e hx)) _ (by omega), classicalForm_expo]

end Cluster.Positivity
