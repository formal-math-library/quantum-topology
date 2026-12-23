import Canon.Lemmas.Cluster.Scattering.Generic
import Mathlib.Tactic.LinearCombination

/-!
# Products of wall-crossing automorphisms

The wall-crossing automorphism of a normal and a wall function, without a wall to carry them: it
is the crossing of a wall, it turns products of series into composites, it commutes with ring
maps, and its coefficient in the top degree is linear in the top coefficient of the series. The
path-ordered product of a list of crossings is the product over the times of the list of the
automorphisms of the products of the series that are crossed at each time.

## Main definitions

* `Cluster.monomialAutomorphism`, `Cluster.wallAutomorphism`;
* `Cluster.eventProduct`: the composite along a list of times, each with a normal, a series and
  a sign.

## Main statements

* `Cluster.crossingComp_monomialAutomorphism`;
* `Cluster.coeff_eventProduct_top`;
* `Cluster.pathOrderedProduct_eq_eventProduct`;
* `Cluster.agreeTo_eventProduct`.
-/

namespace Cluster

open Matrix Finset

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {k : Type*} [CommRing k]

/-- The map of monomials that sends `z ^ m` to `z ^ m * F s`, with `F s` a series in the monomial
of exponent `p*(n)` for the height `s` of `m`. -/
noncomputable def monomialAutomorphism [DecidableEq ι] (q : kˣ) (n : ex →₀ ℕ)
    (F : ℤ → PowerSeries k) (m : ι → ℤ) : MvPowerSeries ex k :=
  fun ν => ∑ j ∈ Finset.range (ν.degree + 1),
    if ν = j • n then
      ((q ^ ((j : ℤ) * wallHeight n m) : kˣ) : k) * PowerSeries.coeff j (F (wallHeight n m))
    else 0

/-- The wall-crossing automorphism of the normal `n` and the series `f` for a crossing with
velocity of sign `σ`. -/
noncomputable def wallAutomorphism [DecidableEq ι] (q : kˣ) (n : ex →₀ ℕ) (f : PowerSeries k)
    (σ : SignType) : (ι → ℤ) → MvPowerSeries ex k :=
  monomialAutomorphism q n fun s => crossingSeries q f s σ

omit [Fintype ι] in
/-- A primitive vector is not zero. -/
theorem ne_zero_of_gcd_eq_one {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) : n ≠ 0 := by
  intro h
  rw [h, Finsupp.coe_zero] at hn
  have h0 : (Finset.univ : Finset ex).gcd (0 : ex → ℕ) = 0 :=
    Finset.gcd_eq_zero_iff.2 fun _ _ => rfl
  omega

omit [Fintype ι] in
/-- Distinct multiples of a non-zero vector are distinct. -/
theorem nsmul_injective_of_ne_zero {n : ex →₀ ℕ} (hn : n ≠ 0) :
    Function.Injective fun j : ℕ => j • n := by
  intro a b hab
  have h := congrArg Finsupp.degree hab
  simp only [map_nsmul, smul_eq_mul] at h
  exact Nat.eq_of_mul_eq_mul_right
    (Nat.pos_of_ne_zero fun h0 => hn ((Finsupp.degree_eq_zero_iff n).1 h0)) h

/-- The product of the series crossed in two directions. -/
theorem crossingSeries_mul (q : kˣ) {f g : PowerSeries k}
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1) (s : ℤ)
    (σ : SignType) :
    crossingSeries q (f * g) s σ = crossingSeries q f s σ * crossingSeries q g s σ := by
  have hw : wallFactor q (f * g) s = wallFactor q f s * wallFactor q g s := by
    simp only [wallFactor, map_mul, Finset.prod_mul_distrib]
  unfold crossingSeries
  split_ifs
  · have h1 := PowerSeries.mul_invOfUnit (wallFactor q f s) 1
      (by rw [constantCoeff_wallFactor q hf, Units.val_one])
    have h2 := PowerSeries.mul_invOfUnit (wallFactor q g s) 1
      (by rw [constantCoeff_wallFactor q hg, Units.val_one])
    have h3 := PowerSeries.invOfUnit_mul (wallFactor q (f * g) s) 1
      (by rw [constantCoeff_wallFactor q (by rw [map_mul, hf, hg, mul_one]), Units.val_one])
    rw [hw] at h3 ⊢
    refine left_inv_eq_right_inv h3 ?_
    linear_combination wallFactor q g s * PowerSeries.invOfUnit (wallFactor q g s) 1 * h1 + h2
  · exact hw

/-- The series of the wall function `1` is `1`. -/
theorem crossingSeries_one (q : kˣ) (s : ℤ) (σ : SignType) :
    crossingSeries q (1 : PowerSeries k) s σ = 1 := by
  have h1 : wallFactor q (1 : PowerSeries k) s = 1 := by simp [wallFactor]
  unfold crossingSeries
  split_ifs
  · rw [h1]
    simpa using PowerSeries.invOfUnit_mul (1 : PowerSeries k) 1 (by simp)
  · exact h1

/-- The constant term of a crossing series. -/
theorem crossingSeries_constantCoeff (q : kˣ) {f : PowerSeries k}
    (hf : PowerSeries.constantCoeff f = 1) (s : ℤ) (σ : SignType) :
    PowerSeries.constantCoeff (crossingSeries q f s σ) = 1 := by
  unfold crossingSeries
  split_ifs
  · simp [PowerSeries.constantCoeff_invOfUnit]
  · exact constantCoeff_wallFactor q hf s

/-- The coefficients up to the degree `J` of a crossing series depend only on those of the
series. -/
theorem coeff_crossingSeries_congr (q : kˣ) {f g : PowerSeries k}
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1) {J : ℕ}
    (h : ∀ j ≤ J, PowerSeries.coeff j f = PowerSeries.coeff j g) (s : ℤ) (σ : SignType) :
    PowerSeries.coeff J (crossingSeries q f s σ) = PowerSeries.coeff J (crossingSeries q g s σ) := by
  set i := PowerSeries.invOfUnit g 1
  have hgi : g * i = 1 := PowerSeries.mul_invOfUnit g 1 (by rw [hg, Units.val_one])
  have hfg : g * (f * i) = f := by rw [mul_left_comm, hgi, mul_one]
  have hc : PowerSeries.constantCoeff (f * i) = 1 := by
    simp [i, hf, PowerSeries.constantCoeff_invOfUnit]
  have hdvd : PowerSeries.X ^ (J + 1) ∣ f * i - 1 := by
    have h1 : PowerSeries.X ^ (J + 1) ∣ f - g := PowerSeries.X_pow_dvd_iff.2 fun j hj => by
      rw [map_sub, h j (Nat.lt_succ_iff.1 hj), sub_self]
    rw [← hgi, ← sub_mul]
    exact Dvd.dvd.mul_right h1 i
  have h2 := X_pow_dvd_crossingSeries_sub_one q hc hdvd s σ
  have h3 : PowerSeries.X ^ (J + 1) ∣
      crossingSeries q f s σ - crossingSeries q g s σ := by
    rw [← hfg, crossingSeries_mul q hg hc, ← mul_sub_one]
    exact Dvd.dvd.mul_left h2 _
  have := PowerSeries.X_pow_dvd_iff.1 h3 J (Nat.lt_succ_self J)
  rwa [map_sub, sub_eq_zero] at this

variable [DecidableEq ι] {B : Matrix ι ex ℤ}

/-- The crossing of a wall is the automorphism of its normal and its function. -/
theorem Wall.crossing_eq_wallAutomorphism (W : Wall B k) (q : kˣ) (σ : SignType) :
    W.crossing q σ = wallAutomorphism q W.normal W.series σ :=
  rfl

/-- The coefficient at a multiple of the normal. -/
theorem coeff_monomialAutomorphism_nsmul (q : kˣ) {n : ex →₀ ℕ} (hn : n ≠ 0)
    (F : ℤ → PowerSeries k) (m : ι → ℤ) (j : ℕ) :
    MvPowerSeries.coeff (j • n) (monomialAutomorphism q n F m) =
      ((q ^ ((j : ℤ) * wallHeight n m) : kˣ) : k) *
        PowerSeries.coeff j (F (wallHeight n m)) := by
  change (∑ i ∈ Finset.range ((j • n).degree + 1), if j • n = i • n then _ else 0) = _
  rw [Finset.sum_eq_single j]
  · rw [if_pos rfl]
  · exact fun i _ hij => if_neg fun h => hij (nsmul_injective_of_ne_zero hn h).symm
  · refine fun h => (h ?_).elim
    rw [Finset.mem_range, map_nsmul, smul_eq_mul, Nat.lt_succ_iff]
    exact Nat.le_mul_of_pos_right j
      (Nat.pos_of_ne_zero fun h0 => hn ((Finsupp.degree_eq_zero_iff n).1 h0))

/-- There is no coefficient off the multiples of the normal. -/
theorem coeff_monomialAutomorphism_eq_zero (q : kˣ) (n : ex →₀ ℕ) (F : ℤ → PowerSeries k)
    (m : ι → ℤ) {ν : ex →₀ ℕ} (hν : ∀ j : ℕ, ν ≠ j • n) :
    MvPowerSeries.coeff ν (monomialAutomorphism q n F m) = 0 := by
  change (∑ i ∈ Finset.range (ν.degree + 1), if ν = i • n then _ else 0) = 0
  exact Finset.sum_eq_zero fun i _ => if_neg (hν i)

/-- A series map with constant term one gives an automorphism with constant term one. -/
theorem coeff_monomialAutomorphism_zero (q : kˣ) {n : ex →₀ ℕ} (hn : n ≠ 0)
    {F : ℤ → PowerSeries k} (hF : ∀ s, PowerSeries.constantCoeff (F s) = 1) (m : ι → ℤ) :
    MvPowerSeries.coeff 0 (monomialAutomorphism q n F m) = 1 := by
  have h := coeff_monomialAutomorphism_nsmul q hn F m 0
  rw [zero_smul] at h
  rw [h]
  simp [hF]

/-- The series `1` gives the identity. -/
theorem monomialAutomorphism_one (q : kˣ) {n : ex →₀ ℕ} (hn : n ≠ 0) :
    monomialAutomorphism q n (fun _ => (1 : PowerSeries k)) =
      fun _ : ι → ℤ => (1 : MvPowerSeries ex k) := by
  funext m
  ext ν
  by_cases h : ∃ j : ℕ, ν = j • n
  · obtain ⟨j, rfl⟩ := h
    rw [coeff_monomialAutomorphism_nsmul q hn, PowerSeries.coeff_one, MvPowerSeries.coeff_one]
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · have hne : j • n ≠ 0 := fun h0 => hj
        (nsmul_injective_of_ne_zero hn (by simp [h0] : (fun i : ℕ => i • n) j = (fun i => i • n) 0))
      rw [if_neg hj, if_neg hne, mul_zero]
  · push Not at h
    rw [coeff_monomialAutomorphism_eq_zero q n _ m h, MvPowerSeries.coeff_one,
      if_neg fun h0 => h 0 (by rw [h0, zero_smul])]

/-- Composites of automorphisms of one normal multiply their series. -/
theorem crossingComp_monomialAutomorphism (hB : ∀ i j : ex, B i j = -B j i) (q : kˣ)
    {n : ex →₀ ℕ} (hn : n ≠ 0) (F G : ℤ → PowerSeries k) :
    crossingComp B (monomialAutomorphism q n G) (monomialAutomorphism q n F) =
      monomialAutomorphism q n fun s => F s * G s := by
  funext m
  ext ν
  rw [coeff_crossingComp]
  have hsplit : ∀ p : (ex →₀ ℕ) × (ex →₀ ℕ),
      MvPowerSeries.coeff p.1 (monomialAutomorphism q n F m) *
        MvPowerSeries.coeff p.2 (monomialAutomorphism q n G (m + wallExponent B p.1)) ≠ 0 →
      ∃ a b : ℕ, p = (a • n, b • n) := by
    intro p hp
    obtain ⟨a, ha⟩ : ∃ a : ℕ, p.1 = a • n := by
      by_contra! hc
      exact left_ne_zero_of_mul hp (coeff_monomialAutomorphism_eq_zero q n F m hc)
    obtain ⟨b, hb⟩ : ∃ b : ℕ, p.2 = b • n := by
      by_contra! hc
      exact right_ne_zero_of_mul hp (coeff_monomialAutomorphism_eq_zero q n G _ hc)
    exact ⟨a, b, Prod.ext ha hb⟩
  by_cases hν : ∃ c : ℕ, ν = c • n
  · obtain ⟨c, rfl⟩ := hν
    have hinj := nsmul_injective_of_ne_zero hn
    rw [← Finset.sum_subset (s₁ := (antidiagonal c).image fun p => (p.1 • n, p.2 • n)),
      Finset.sum_image fun x _ y _ h => Prod.ext (hinj (congrArg Prod.fst h))
        (hinj (congrArg Prod.snd h))]
    · rw [coeff_monomialAutomorphism_nsmul q hn, PowerSeries.coeff_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [coeff_monomialAutomorphism_nsmul q hn, coeff_monomialAutomorphism_nsmul q hn,
        wallHeight_add_nsmul hB, ← mem_antidiagonal.1 hp]
      push_cast
      rw [add_mul, zpow_add, Units.val_mul]
      ring
    · intro p hp
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hp
      rw [mem_antidiagonal] at hr ⊢
      rw [← add_smul, hr]
    · intro p hp hnot
      by_contra hne
      obtain ⟨a, b, rfl⟩ := hsplit p hne
      rw [mem_antidiagonal, ← add_smul] at hp
      exact hnot (Finset.mem_image.2 ⟨(a, b), mem_antidiagonal.2 (hinj hp), rfl⟩)
  · push Not at hν
    rw [coeff_monomialAutomorphism_eq_zero q n _ m hν]
    refine Finset.sum_eq_zero fun p hp => ?_
    by_contra hne
    obtain ⟨a, b, rfl⟩ := hsplit p hne
    rw [mem_antidiagonal, ← add_smul] at hp
    exact hν (a + b) hp.symm

/-- Crossings of one normal in one direction multiply their series. -/
theorem crossingComp_wallAutomorphism (hB : ∀ i j : ex, B i j = -B j i) (q : kˣ)
    {n : ex →₀ ℕ} (hn : n ≠ 0) {f g : PowerSeries k} (hf : PowerSeries.constantCoeff f = 1)
    (hg : PowerSeries.constantCoeff g = 1) (σ : SignType) :
    crossingComp B (wallAutomorphism q n g σ) (wallAutomorphism q n f σ) =
      wallAutomorphism q n (f * g) σ := by
  rw [wallAutomorphism, wallAutomorphism, crossingComp_monomialAutomorphism hB q hn]
  exact congrArg _ (funext fun s => (crossingSeries_mul q hf hg s σ).symm)

/-- Crossing the series `1` is the identity. -/
theorem wallAutomorphism_one (q : kˣ) {n : ex →₀ ℕ} (hn : n ≠ 0) (σ : SignType) :
    wallAutomorphism q n (1 : PowerSeries k) σ = fun _ : ι → ℤ => 1 := by
  simp only [wallAutomorphism, crossingSeries_one, monomialAutomorphism_one q hn]

/-- Crossing and crossing back is the identity. -/
theorem crossingComp_wallAutomorphism_neg (hB : ∀ i j : ex, B i j = -B j i) (q : kˣ)
    {n : ex →₀ ℕ} (hn : n ≠ 0) {f : PowerSeries k} (hf : PowerSeries.constantCoeff f = 1)
    {σ : SignType} (hσ : σ ≠ 0) :
    crossingComp B (wallAutomorphism q n f (-σ)) (wallAutomorphism q n f σ) =
      fun _ : ι → ℤ => 1 := by
  rw [wallAutomorphism, wallAutomorphism, crossingComp_monomialAutomorphism hB q hn]
  simp only [crossingSeries_mul_neg q hf _ hσ, monomialAutomorphism_one q hn]

/-- The constant term of a crossing. -/
theorem coeff_wallAutomorphism_zero (q : kˣ) {n : ex →₀ ℕ} (hn : n ≠ 0) {f : PowerSeries k}
    (hf : PowerSeries.constantCoeff f = 1) (σ : SignType) (m : ι → ℤ) :
    MvPowerSeries.coeff 0 (wallAutomorphism q n f σ m) = 1 :=
  coeff_monomialAutomorphism_zero q hn (fun s => crossingSeries_constantCoeff q hf s σ) m

/-- A coefficient of a crossing depends only on the coefficients of the series up to it. -/
theorem coeff_wallAutomorphism_congr (q : kˣ) {n : ex →₀ ℕ} (hn : n ≠ 0) {f g : PowerSeries k}
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1) (σ : SignType)
    (m : ι → ℤ) {ν : ex →₀ ℕ}
    (h : ∀ j : ℕ, j * n.degree ≤ ν.degree → PowerSeries.coeff j f = PowerSeries.coeff j g) :
    MvPowerSeries.coeff ν (wallAutomorphism q n f σ m) =
      MvPowerSeries.coeff ν (wallAutomorphism q n g σ m) := by
  by_cases hν : ∃ j : ℕ, ν = j • n
  · obtain ⟨j, rfl⟩ := hν
    rw [wallAutomorphism, wallAutomorphism, coeff_monomialAutomorphism_nsmul q hn,
      coeff_monomialAutomorphism_nsmul q hn, coeff_crossingSeries_congr q hf hg fun i hi => ?_]
    refine h i ?_
    rw [map_nsmul, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hi
  · push Not at hν
    rw [wallAutomorphism, wallAutomorphism, coeff_monomialAutomorphism_eq_zero q n _ m hν,
      coeff_monomialAutomorphism_eq_zero q n _ m hν]

omit [Fintype ι] [DecidableEq ι] in
/-- The series of a ring map applied to a family. -/
theorem map_invOfUnit {l : Type*} [CommRing l] (φ : k →+* l) {f : PowerSeries k}
    (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.map φ (PowerSeries.invOfUnit f 1) =
      PowerSeries.invOfUnit (PowerSeries.map φ f) 1 := by
  refine left_inv_eq_right_inv (a := PowerSeries.map φ f) ?_ ?_
  · rw [← map_mul, PowerSeries.invOfUnit_mul f 1 (by rw [hf, Units.val_one]), map_one]
  · exact PowerSeries.mul_invOfUnit _ 1
      (by rw [Units.val_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, hf, map_one])

omit [Fintype ι] [DecidableEq ι] in
/-- A rescaling commutes with a ring map. -/
theorem map_rescale {l : Type*} [CommRing l] (φ : k →+* l) (a : k) (f : PowerSeries k) :
    PowerSeries.map φ (PowerSeries.rescale a f) =
      PowerSeries.rescale (φ a) (PowerSeries.map φ f) := by
  ext j
  simp [PowerSeries.coeff_rescale]

/-- Crossings commute with ring maps. -/
theorem map_coeff_wallAutomorphism {l : Type*} [CommRing l] (φ : k →+* l) (q : kˣ)
    (n : ex →₀ ℕ) {f : PowerSeries k} (hf : PowerSeries.constantCoeff f = 1) (σ : SignType)
    (m : ι → ℤ) (ν : ex →₀ ℕ) :
    φ (MvPowerSeries.coeff ν (wallAutomorphism q n f σ m)) =
      MvPowerSeries.coeff ν
        (wallAutomorphism (Units.map φ.toMonoidHom q) n (PowerSeries.map φ f) σ m) := by
  have hpow : ∀ e : ℤ, φ ((q ^ e : kˣ) : k) = ((Units.map φ.toMonoidHom q ^ e : lˣ) : l) := by
    intro e
    rw [← map_zpow]
    rfl
  have hc : PowerSeries.map φ (crossingSeries q f (wallHeight n m) σ) =
      crossingSeries (Units.map φ.toMonoidHom q) (PowerSeries.map φ f) (wallHeight n m) σ := by
    have hw : PowerSeries.map φ (wallFactor q f (wallHeight n m)) =
        wallFactor (Units.map φ.toMonoidHom q) (PowerSeries.map φ f) (wallHeight n m) := by
      simp only [wallFactor, map_prod, map_rescale, hpow]
    unfold crossingSeries
    split_ifs
    · rw [map_invOfUnit φ (constantCoeff_wallFactor q hf _), hw]
    · exact hw
  change φ (∑ j ∈ Finset.range (ν.degree + 1), if ν = j • n then _ else 0) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · dsimp only
    rw [map_mul, hpow, ← hc, PowerSeries.coeff_map]
  · exact map_zero φ

omit [Fintype ι] in
/-- A coefficient of a composite where the factors have constant term one. -/
theorem coeff_crossingComp_top (Θ₂ Θ₁ : (ι → ℤ) → MvPowerSeries ex k) (m : ι → ℤ)
    {ν : ex →₀ ℕ} (hν : ν ≠ 0) (h₁ : MvPowerSeries.coeff 0 (Θ₁ m) = 1)
    (h₂ : ∀ m', MvPowerSeries.coeff 0 (Θ₂ m') = 1) :
    MvPowerSeries.coeff ν (crossingComp B Θ₂ Θ₁ m) =
      MvPowerSeries.coeff ν (Θ₁ m) + MvPowerSeries.coeff ν (Θ₂ m) +
        ∑ p ∈ (antidiagonal ν).filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0),
          MvPowerSeries.coeff p.1 (Θ₁ m) * MvPowerSeries.coeff p.2
            (Θ₂ (m + wallExponent B p.1)) := by
  rw [coeff_crossingComp, ← Finset.sum_filter_add_sum_filter_not (antidiagonal ν)
    fun p => p.1 ≠ 0 ∧ p.2 ≠ 0, add_comm]
  congr 1
  rw [show ((antidiagonal ν).filter fun p : (ex →₀ ℕ) × (ex →₀ ℕ) => ¬(p.1 ≠ 0 ∧ p.2 ≠ 0)) =
      {(ν, 0), (0, ν)} by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_antidiagonal, mem_insert, mem_singleton, Prod.mk.injEq, not_and_or,
      not_not]
    constructor
    · rintro ⟨h, rfl | rfl⟩
      · exact Or.inr ⟨rfl, by simpa using h⟩
      · exact Or.inl ⟨by simpa using h, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp,
    Finset.sum_pair (by simp [hν])]
  simp [h₁, h₂, wallExponent_zero]

/-- The composite along a list of times, each with a normal, a series and a sign; the first
time acts first. -/
noncomputable def eventProduct (B : Matrix ι ex ℤ) (q : kˣ) :
    List ((ex →₀ ℕ) × PowerSeries k × SignType) → (ι → ℤ) → MvPowerSeries ex k
  | [] => fun _ => 1
  | e :: l => crossingComp B (eventProduct B q l) (wallAutomorphism q e.1 e.2.1 e.2.2)

/-- A list of events with non-zero normals and series of constant term one. -/
def IsEventSeq (l : List ((ex →₀ ℕ) × PowerSeries k × SignType)) : Prop :=
  ∀ e ∈ l, e.1 ≠ 0 ∧ PowerSeries.constantCoeff e.2.1 = 1

/-- The constant term of a composite of crossings. -/
theorem coeff_eventProduct_zero (q : kˣ) {l : List ((ex →₀ ℕ) × PowerSeries k × SignType)}
    (hl : IsEventSeq l) (m : ι → ℤ) :
    MvPowerSeries.coeff 0 (eventProduct B q l m) = 1 := by
  induction l generalizing m with
  | nil => simp [eventProduct]
  | cons e l ih =>
    obtain ⟨hn, hc⟩ := hl e List.mem_cons_self
    rw [eventProduct, coeff_crossingComp, Finset.HasAntidiagonal.antidiagonal_zero,
      Finset.sum_singleton, coeff_wallAutomorphism_zero q hn hc,
      ih fun x hx => hl x (List.mem_cons_of_mem e hx), one_mul]

/-- A composite of crossings commutes with ring maps. -/
theorem map_coeff_eventProduct {l : Type*} [CommRing l] (φ : k →+* l) (q : kˣ)
    {L : List ((ex →₀ ℕ) × PowerSeries k × SignType)} (hL : IsEventSeq L) (m : ι → ℤ)
    (ν : ex →₀ ℕ) :
    φ (MvPowerSeries.coeff ν (eventProduct B q L m)) =
      MvPowerSeries.coeff ν (eventProduct B (Units.map φ.toMonoidHom q)
        (L.map fun e => (e.1, PowerSeries.map φ e.2.1, e.2.2)) m) := by
  induction L generalizing m ν with
  | nil =>
    simp only [eventProduct, List.map_nil, MvPowerSeries.coeff_one]
    split_ifs <;> simp
  | cons e L ih =>
    simp only [eventProduct, List.map_cons, coeff_crossingComp, map_sum, map_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_coeff_wallAutomorphism φ q e.1 (hL e List.mem_cons_self).2,
      ih fun x hx => hL x (List.mem_cons_of_mem e hx)]

/-- A coefficient of a composite of crossings does not change when the series change above its
degree. -/
theorem coeff_eventProduct_congr (q : kˣ) {l : List ((ex →₀ ℕ) × PowerSeries k × SignType)}
    (hl : IsEventSeq l) (T : (ex →₀ ℕ) → PowerSeries k → PowerSeries k)
    (hT : ∀ e ∈ l, PowerSeries.constantCoeff (T e.1 e.2.1) = 1) {N : ℕ}
    (h : ∀ e ∈ l, ∀ j : ℕ, j * e.1.degree ≤ N →
      PowerSeries.coeff j (T e.1 e.2.1) = PowerSeries.coeff j e.2.1)
    (m : ι → ℤ) {ν : ex →₀ ℕ} (hν : ν.degree ≤ N) :
    MvPowerSeries.coeff ν (eventProduct B q l m) =
      MvPowerSeries.coeff ν
        (eventProduct B q (l.map fun e => (e.1, T e.1 e.2.1, e.2.2)) m) := by
  induction l generalizing m ν with
  | nil => rfl
  | cons e l ih =>
    simp only [List.map_cons, eventProduct, coeff_crossingComp]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hd : p.1.degree + p.2.degree = ν.degree := by rw [← map_add, mem_antidiagonal.1 hp]
    rw [ih (fun x hx => hl x (List.mem_cons_of_mem e hx))
      (fun x hx => hT x (List.mem_cons_of_mem e hx))
      (fun x hx => h x (List.mem_cons_of_mem e hx)) _ (by omega),
      coeff_wallAutomorphism_congr q (hl e List.mem_cons_self).1 (hl e List.mem_cons_self).2
        (hT e List.mem_cons_self) _ m fun j hj =>
          (h e List.mem_cons_self j (by omega)).symm]

/-- In the top degree `c • n₀` a composite of crossings, on a monomial of height one, is the
composite for the series without their top coefficients plus the top coefficients at `n₀`. -/
theorem coeff_eventProduct_top (q : kˣ) {n₀ : ex →₀ ℕ} (hn₀ : Finset.univ.gcd n₀ = 1) {c : ℕ}
    (hc : c ≠ 0) {l : List ((ex →₀ ℕ) × PowerSeries k × SignType)} (hl : IsEventSeq l)
    (hprim : ∀ e ∈ l, Finset.univ.gcd e.1 = 1) (hσ : ∀ e ∈ l, e.1 = n₀ → e.2.2 = -1)
    (T : (ex →₀ ℕ) → PowerSeries k → PowerSeries k)
    (hT : ∀ e ∈ l, PowerSeries.constantCoeff (T e.1 e.2.1) = 1)
    (hlow : ∀ e ∈ l, ∀ j : ℕ, j * e.1.degree < c * n₀.degree →
      PowerSeries.coeff j (T e.1 e.2.1) = PowerSeries.coeff j e.2.1)
    (htop : ∀ e ∈ l, e.1 = n₀ → PowerSeries.coeff c (T e.1 e.2.1) = 0)
    (m : ι → ℤ) (hm : wallHeight n₀ m = 1) :
    MvPowerSeries.coeff (c • n₀) (eventProduct B q l m) =
      MvPowerSeries.coeff (c • n₀)
          (eventProduct B q (l.map fun e => (e.1, T e.1 e.2.1, e.2.2)) m) +
        ((l.filter fun e => e.1 = n₀).map fun e => PowerSeries.coeff c e.2.1).sum := by
  have hn0 := ne_zero_of_gcd_eq_one hn₀
  have hν : c • n₀ ≠ 0 := fun h => hc (nsmul_injective_of_ne_zero hn0
    (by simp [h] : (fun i : ℕ => i • n₀) c = (fun i => i • n₀) 0))
  induction l with
  | nil => simp [eventProduct]
  | cons e l ih =>
    obtain ⟨he1, he2⟩ := hl e List.mem_cons_self
    have hl' : IsEventSeq l := fun x hx => hl x (List.mem_cons_of_mem e hx)
    have hlT : IsEventSeq (l.map fun e => (e.1, T e.1 e.2.1, e.2.2)) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact ⟨(hl' y hy).1, hT y (List.mem_cons_of_mem e hy)⟩
    have ih' := ih hl' (fun x hx => hprim x (List.mem_cons_of_mem e hx))
      (fun x hx => hσ x (List.mem_cons_of_mem e hx))
      (fun x hx => hT x (List.mem_cons_of_mem e hx))
      (fun x hx => hlow x (List.mem_cons_of_mem e hx))
      (fun x hx => htop x (List.mem_cons_of_mem e hx))
    simp only [List.map_cons, eventProduct]
    rw [coeff_crossingComp_top _ _ m hν (coeff_wallAutomorphism_zero q he1 he2 _ m)
        (coeff_eventProduct_zero q hl'),
      coeff_crossingComp_top _ _ m hν
        (coeff_wallAutomorphism_zero q he1 (hT e List.mem_cons_self) _ m)
        (coeff_eventProduct_zero q hlT)]
    have hcross : ∀ p ∈ (antidiagonal (c • n₀)).filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0),
        MvPowerSeries.coeff p.1 (wallAutomorphism q e.1 e.2.1 e.2.2 m) *
            MvPowerSeries.coeff p.2 (eventProduct B q l (m + wallExponent B p.1)) =
          MvPowerSeries.coeff p.1 (wallAutomorphism q e.1 (T e.1 e.2.1) e.2.2 m) *
            MvPowerSeries.coeff p.2 (eventProduct B q (l.map fun e => (e.1, T e.1 e.2.1, e.2.2))
              (m + wallExponent B p.1)) := by
      intro p hp
      obtain ⟨hp, hp1, hp2⟩ := Finset.mem_filter.1 hp
      have hd : p.1.degree + p.2.degree = c * n₀.degree := by
        rw [← map_add, mem_antidiagonal.1 hp, map_nsmul, smul_eq_mul]
      have hd1 : 0 < p.1.degree :=
        Nat.pos_of_ne_zero fun h => hp1 ((Finsupp.degree_eq_zero_iff _).1 h)
      have hd2 : 0 < p.2.degree :=
        Nat.pos_of_ne_zero fun h => hp2 ((Finsupp.degree_eq_zero_iff _).1 h)
      rw [coeff_wallAutomorphism_congr q he1 he2 (hT e List.mem_cons_self) _ m fun j hj =>
          (hlow e List.mem_cons_self j (by omega)).symm,
        coeff_eventProduct_congr q hl' T (fun x hx => hT x (List.mem_cons_of_mem e hx))
          (N := p.2.degree) (fun x hx j hj => hlow x (List.mem_cons_of_mem e hx) j (by omega)) _
          le_rfl]
    rw [Finset.sum_congr rfl hcross, ih']
    have hhead : MvPowerSeries.coeff (c • n₀) (wallAutomorphism q e.1 e.2.1 e.2.2 m) =
        MvPowerSeries.coeff (c • n₀) (wallAutomorphism q e.1 (T e.1 e.2.1) e.2.2 m) +
          if e.1 = n₀ then PowerSeries.coeff c e.2.1 else 0 := by
      split_ifs with hen
      · have hz := htop e List.mem_cons_self hen
        have hcs : ∀ g : PowerSeries k,
            MvPowerSeries.coeff (c • n₀) (wallAutomorphism q n₀ g (-1) m) =
              PowerSeries.coeff c g := by
          intro g
          rw [wallAutomorphism, coeff_monomialAutomorphism_nsmul q hn0, hm, crossingSeries,
            if_neg (by decide), wallFactor]
          have e1 : ((q ^ ((c : ℤ) * 1) : kˣ) : k) *
              (((q⁻¹ : kˣ) : k) ^ c * PowerSeries.coeff c g) = PowerSeries.coeff c g := by
            rw [mul_one, zpow_natCast, ← mul_assoc, Units.val_pow_eq_pow_val, ← mul_pow,
              Units.mul_inv, one_pow, one_mul]
          simpa [PowerSeries.coeff_rescale] using e1
        rw [hσ e List.mem_cons_self hen, hen, hcs, hcs, ← hen, hz, zero_add]
      · have hno : ∀ j : ℕ, c • n₀ ≠ j • e.1 := by
          intro j hj
          have h1 := congrArg (wallNormal (ι := ι) (ex := ex)) hj
          rw [wallNormal_nsmul, wallNormal_nsmul] at h1
          exact hen (eq_of_zsmul_wallNormal (hprim e List.mem_cons_self) hn₀
            (Int.natCast_ne_zero.2 hc) h1).symm
        rw [wallAutomorphism, wallAutomorphism, coeff_monomialAutomorphism_eq_zero q _ _ m hno,
          coeff_monomialAutomorphism_eq_zero q _ _ m hno, add_zero]
    rw [hhead, List.filter_cons]
    by_cases hen : e.1 = n₀
    · simp [hen]
      ring
    · simp [hen]
      ring

/-! ### Blocks of crossings -/

/-- The composite of crossings of one normal in one direction is the crossing of the product of
the series. -/
theorem pathOrderedProduct_of_forall_eq (q : kˣ) (γ : ℝ → ι → ℝ) (t : ℝ) (n : ex →₀ ℕ)
    (hn : n ≠ 0) (hB : ∀ i j : ex, B i j = -B j i) (l : List (ℝ × Wall B k))
    (hl : ∀ x ∈ l, x.1 = t ∧ x.2.normal = n) :
    pathOrderedProduct q γ l = wallAutomorphism q n ((l.map fun x => x.2.series).prod)
        (SignType.sign (intPairing (wallNormal n) (deriv γ t))) ∧
      PowerSeries.constantCoeff ((l.map fun x => x.2.series).prod) = 1 := by
  induction l with
  | nil => exact ⟨by simp [pathOrderedProduct_nil, wallAutomorphism_one q hn], by simp⟩
  | cons x l ih =>
    obtain ⟨hxt, hxn⟩ := hl x List.mem_cons_self
    obtain ⟨ih1, ih2⟩ := ih fun y hy => hl y (List.mem_cons_of_mem x hy)
    refine ⟨?_, by simp [List.map_cons, List.prod_cons, x.2.series_constantCoeff, ih2]⟩
    rw [pathOrderedProduct_cons, ih1, Wall.crossing_eq_wallAutomorphism, hxn, hxt,
      crossingComp_wallAutomorphism hB q hn x.2.series_constantCoeff ih2, List.map_cons,
      List.prod_cons]

/-- The path-ordered product of a concatenation. -/
theorem pathOrderedProduct_append (q : kˣ) (γ : ℝ → ι → ℝ) (l l' : List (ℝ × Wall B k)) :
    pathOrderedProduct q γ (l ++ l') =
      crossingComp B (pathOrderedProduct q γ l') (pathOrderedProduct q γ l) := by
  induction l with
  | nil => rw [List.nil_append, pathOrderedProduct_nil, crossingComp_one_right]
  | cons x l ih =>
    rw [List.cons_append, pathOrderedProduct_cons, ih, pathOrderedProduct_cons,
      crossingComp_assoc]

open Classical in
/-- The events of a list of crossings at the times of `ts`: at each time, the given normal, the
product of the series crossed then and the sign of the velocity. -/
noncomputable def blockEvents (γ : ℝ → ι → ℝ) (n : ℝ → ex →₀ ℕ) (ts : List ℝ)
    (l : List (ℝ × Wall B k)) : List ((ex →₀ ℕ) × PowerSeries k × SignType) :=
  ts.map fun t => (n t, ((l.filter fun x => x.1 = t).map fun x => x.2.series).prod,
    SignType.sign (intPairing (wallNormal (n t)) (deriv γ t)))

omit [DecidableEq ι] in
/-- The events of a list of crossings have constant term one. -/
theorem isEventSeq_blockEvents (γ : ℝ → ι → ℝ) {n : ℝ → ex →₀ ℕ} {ts : List ℝ}
    (hn : ∀ t ∈ ts, n t ≠ 0) (l : List (ℝ × Wall B k)) :
    IsEventSeq (blockEvents γ n ts l) := by
  intro e he
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
  refine ⟨hn t ht, ?_⟩
  rw [map_list_prod, List.map_map]
  exact List.prod_eq_one fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact y.2.series_constantCoeff

open Classical in
/-- A path-ordered product is the product over the times of the crossings of the products of
the series crossed at each time. -/
theorem pathOrderedProduct_eq_eventProduct (hB : ∀ i j : ex, B i j = -B j i) (q : kˣ)
    (γ : ℝ → ι → ℝ) {n : ℝ → ex →₀ ℕ} {ts : List ℝ} (hts : ts.Pairwise (· < ·))
    (hn : ∀ t ∈ ts, n t ≠ 0) {l : List (ℝ × Wall B k)} (hsort : l.Pairwise (fun x y => x.1 ≤ y.1))
    (hl : ∀ x ∈ l, x.1 ∈ ts ∧ x.2.normal = n x.1) :
    pathOrderedProduct q γ l = eventProduct B q (blockEvents γ n ts l) := by
  induction ts generalizing l with
  | nil =>
    cases l with
    | nil => rfl
    | cons x l => exact absurd (hl x List.mem_cons_self).1 List.not_mem_nil
  | cons t ts ih =>
    obtain ⟨hlt, hts'⟩ := List.pairwise_cons.1 hts
    set l₁ := l.filter fun x => x.1 = t with hl₁
    set l₂ := l.filter fun x => ¬ x.1 = t with hl₂
    have hsplit : l = l₁ ++ l₂ := by
      clear ih
      induction l with
      | nil => rfl
      | cons x l ihl =>
        obtain ⟨hx, hsort'⟩ := List.pairwise_cons.1 hsort
        have hrest := ihl hsort' (fun y hy => hl y (List.mem_cons_of_mem x hy)) rfl rfl
        by_cases hxt : x.1 = t
        · simp only [hl₁, hl₂, List.filter_cons, hxt, decide_true, decide_not, Bool.not_true,
            ite_true, List.cons_append]
          simpa using hrest
        · have hnot : ∀ y ∈ l, ¬ y.1 = t := by
            intro y hy hyt
            have h1 := hx y hy
            have h2 : t ≤ x.1 := by
              rcases List.mem_cons.1 (hl x List.mem_cons_self).1 with h | h
              · exact h.ge
              · exact (hlt _ h).le
            exact hxt (le_antisymm (hyt ▸ h1) h2)
          rw [hl₁, hl₂, List.filter_eq_nil_iff.2 (by simpa [hxt] using hnot),
            List.filter_eq_self.2 (by simpa [hxt] using hnot), List.nil_append]
    obtain ⟨h1, -⟩ := pathOrderedProduct_of_forall_eq q γ t (n t) (hn t List.mem_cons_self) hB l₁
      fun x hx => by
        obtain ⟨hx, hxt⟩ := List.mem_filter.1 hx
        simp only [decide_eq_true_eq] at hxt
        exact ⟨hxt, hxt ▸ (hl x hx).2⟩
    have h2 := ih hts' (fun s hs => hn s (List.mem_cons_of_mem t hs))
      (l := l₂) (hsort.filter _) fun x hx => by
        obtain ⟨hx, hxt⟩ := List.mem_filter.1 hx
        simp only [decide_eq_true_eq] at hxt
        exact ⟨(List.mem_cons.1 (hl x hx).1).resolve_left hxt, (hl x hx).2⟩
    have h3 : blockEvents γ n ts l₂ = blockEvents γ n ts l := by
      refine List.map_congr_left fun s hs => ?_
      have hst : ¬ s = t := (hlt s hs).ne'
      simp only [hl₂, List.filter_filter]
      congr 4
      refine List.filter_congr fun x _ => ?_
      by_cases hx : x.1 = s <;> simp [hx, hst]
    rw [hsplit, pathOrderedProduct_append, h1, h2, h3, ← hsplit]
    rfl

/-- Let `G` attach to the times of `[0, 1]` families of series that, up to the degree `N`, are
constant where there is no event and change by the crossing of the event at each event. Then the
composite of the events carries the value of `G` at `0` to its value at `1`. -/
theorem agreeTo_eventProduct (q : kˣ) (N : ℕ) (G : ℝ → (ι → ℤ) → MvPowerSeries ex k)
    (E : ℝ → (ex →₀ ℕ) × PowerSeries k × SignType) {ts : List ℝ} (hts : ts.Pairwise (· < ·))
    {a : ℝ} (ha : a ≤ 1) (hmem : ∀ t ∈ ts, a < t ∧ t < 1)
    (hconst : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ 1 → (∀ t ∈ Set.Icc u v, t ∉ ts) →
      AgreeTo N (G u) (G v))
    (hjump : ∀ t ∈ ts, ∃ δ > 0, ∀ u v : ℝ, t - δ < u → u < t → t < v → v < t + δ →
      AgreeTo N (G v) (crossingComp B (wallAutomorphism q (E t).1 (E t).2.1 (E t).2.2) (G u))) :
    AgreeTo N (G 1) (crossingComp B (eventProduct B q (ts.map E)) (G a)) := by
  induction ts generalizing a with
  | nil =>
    simp only [List.map_nil, eventProduct, crossingComp_one_left]
    exact (hconst a 1 le_rfl ha le_rfl (by simp)).symm
  | cons t ts ih =>
    obtain ⟨hlt, hts'⟩ := List.pairwise_cons.1 hts
    obtain ⟨hat, ht1⟩ := hmem t List.mem_cons_self
    obtain ⟨δ, hδ, hj⟩ := hjump t List.mem_cons_self
    obtain ⟨s, hs1, hs2⟩ := exists_between (max_lt hat (sub_lt_self t hδ))
    obtain ⟨has, hsδ⟩ := max_lt_iff.1 hs1
    obtain ⟨s', hs'1, hs'2, hs'3⟩ := exists_between_forall_lt
      (show t < min (t + δ) 1 from lt_min (by linarith) ht1) (ts.map fun u => (u, ()))
      (fun x hx => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
        exact hlt u hu)
    have hs'δ : s' < t + δ := hs'2.trans_le (min_le_left _ _)
    have hs'one : s' ≤ 1 := hs'2.le.trans (min_le_right _ _)
    have hA : AgreeTo N (G a) (G s) := by
      refine hconst a s le_rfl has.le (hs2.trans ht1).le fun u hu hmem' => ?_
      rcases List.mem_cons.1 hmem' with rfl | hmem'
      · linarith [hu.2]
      · linarith [hu.2, hlt u hmem']
    have hB' := ih hts' hs'one (fun u hu => ⟨hs'3 (u, ()) (List.mem_map.2 ⟨u, hu, rfl⟩),
        (hmem u (List.mem_cons_of_mem t hu)).2⟩)
      (fun u v hu huv hv hno => hconst u v (hat.le.trans (hs'1.le.trans hu)) huv hv
        fun w hw hw' => by
          rcases List.mem_cons.1 hw' with rfl | hw'
          · linarith [hw.1]
          · exact hno w hw hw')
      fun u hu => hjump u (List.mem_cons_of_mem t hu)
    simp only [List.map_cons, eventProduct]
    rw [← crossingComp_assoc]
    exact hB'.trans (AgreeTo.crossingComp (AgreeTo.refl N _)
      ((hj s s' hsδ hs2 hs'1 hs'δ).trans (AgreeTo.crossingComp (AgreeTo.refl N _) hA.symm)))

end Cluster
