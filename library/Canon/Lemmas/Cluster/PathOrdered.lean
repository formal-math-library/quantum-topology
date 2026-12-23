import Canon.Cluster.Scattering.Consistent
import Canon.Lemmas.Cluster.TransversalZeros
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Path-ordered products of scattering diagrams

Lemmas on the wall-crossing automorphisms and the path-ordered products of
`Canon.Cluster.Scattering.Consistent`: the composition `Cluster.crossingComp` is associative
with unit, the two crossings of a wall are inverse to each other, and a scattering diagram
whose chambers carry a potential is consistent. For the quantum parameter `v = 1` the
wall-crossing automorphism is the rule `z ^ m ↦ z ^ m * f ^ (-σ * s)` of the commutative
theory, and the composite with a multiplicative map is a substitution.
-/

open scoped ContDiff

namespace Cluster

open Matrix Finset

variable {ι : Type*} {ex : Finset ι}

/-- The exponent of the zero vector is zero. -/
theorem wallExponent_zero (B : Matrix ι ex ℤ) : wallExponent B 0 = 0 := by
  ext i
  simp [wallExponent, Matrix.mulVec, dotProduct]

/-- The exponent is additive. -/
theorem wallExponent_add (B : Matrix ι ex ℤ) (n n' : ex →₀ ℕ) :
    wallExponent B (n + n') = wallExponent B n + wallExponent B n' := by
  ext i
  simp [wallExponent, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]

/-- The exponent of a multiple. -/
theorem wallExponent_nsmul (B : Matrix ι ex ℤ) (j : ℕ) (n : ex →₀ ℕ) :
    wallExponent B (j • n) = j • wallExponent B n := by
  induction j with
  | zero => simp [wallExponent_zero]
  | succ j ih => rw [succ_nsmul, wallExponent_add, ih, succ_nsmul]

section Comp

variable [DecidableEq ι] {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

/-- The coefficients of a composite. -/
theorem coeff_crossingComp (Θ₂ Θ₁ : (ι → ℤ) → MvPowerSeries ex k) (m : ι → ℤ) (ν : ex →₀ ℕ) :
    MvPowerSeries.coeff ν (crossingComp B Θ₂ Θ₁ m) =
      ∑ p ∈ antidiagonal ν, MvPowerSeries.coeff p.1 (Θ₁ m) *
        MvPowerSeries.coeff p.2 (Θ₂ (m + wallExponent B p.1)) :=
  rfl

/-- The identity is a left unit for the composition. -/
theorem crossingComp_one_left (Θ : (ι → ℤ) → MvPowerSeries ex k) :
    crossingComp B (fun _ => 1) Θ = Θ := by
  funext m
  ext ν
  rw [coeff_crossingComp]
  classical
  simp only [MvPowerSeries.coeff_one, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (ν, 0)]
  · simp
  · rintro ⟨a, b⟩ hab hne
    rw [mem_antidiagonal] at hab
    have hb : b ≠ 0 := by
      rintro rfl
      exact hne (by simpa using hab)
    simp [hb]
  · intro h
    exact absurd (mem_antidiagonal.2 (add_zero ν)) h

/-- The identity is a right unit for the composition. -/
theorem crossingComp_one_right (Θ : (ι → ℤ) → MvPowerSeries ex k) :
    crossingComp B Θ (fun _ => 1) = Θ := by
  funext m
  ext ν
  rw [coeff_crossingComp]
  classical
  simp only [MvPowerSeries.coeff_one, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (0, ν)]
  · simp [wallExponent_zero]
  · rintro ⟨a, b⟩ hab hne
    rw [mem_antidiagonal] at hab
    have ha : a ≠ 0 := by
      rintro rfl
      exact hne (by simpa using hab)
    simp [ha]
  · intro h
    exact absurd (mem_antidiagonal.2 (zero_add ν)) h

/-- The composition is associative. -/
theorem crossingComp_assoc (Θ₃ Θ₂ Θ₁ : (ι → ℤ) → MvPowerSeries ex k) :
    crossingComp B Θ₃ (crossingComp B Θ₂ Θ₁) = crossingComp B (crossingComp B Θ₃ Θ₂) Θ₁ := by
  funext m
  ext ν
  simp only [coeff_crossingComp, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun t => ⟨(t.2.1, t.2.2 + t.1.2), (t.2.2, t.1.2)⟩)
    (fun t => ⟨(t.1.1 + t.2.1, t.2.2), (t.1.1, t.2.1)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨p, q⟩, ⟨a, b⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h ⊢
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, trivial⟩
    rw [← h1, ← h2, add_assoc]
  · rintro ⟨⟨a, r⟩, ⟨b, q⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h ⊢
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, trivial⟩
    rw [← h1, ← h2, add_assoc]
  · rintro ⟨⟨p, q⟩, ⟨a, b⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    obtain ⟨-, h2⟩ := h
    subst h2
    rfl
  · rintro ⟨⟨a, r⟩, ⟨b, q⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    obtain ⟨-, h2⟩ := h
    subst h2
    rfl
  · rintro ⟨⟨p, q⟩, ⟨a, b⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    obtain ⟨-, h2⟩ := h
    subst h2
    simp only [wallExponent_add, add_assoc, mul_assoc]

end Comp

section Series

variable {k : Type*} [CommRing k]

/-- The constant term of the series `wallFactor` of a wall function with constant term `1`. -/
theorem constantCoeff_wallFactor (v : kˣ) {f : PowerSeries k}
    (hf : PowerSeries.constantCoeff f = 1) (s : ℤ) :
    PowerSeries.constantCoeff (wallFactor v f s) = 1 := by
  rw [wallFactor, map_prod]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
    one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, hf]

/-- The series of the two crossings of a wall are inverse to each other. -/
theorem crossingSeries_mul_neg (v : kˣ) {f : PowerSeries k}
    (hf : PowerSeries.constantCoeff f = 1) (s : ℤ) {σ : SignType} (hσ : σ ≠ 0) :
    crossingSeries v f s σ * crossingSeries v f s (-σ) = 1 := by
  have hc : PowerSeries.constantCoeff (wallFactor v f s) = ((1 : kˣ) : k) := by
    rw [constantCoeff_wallFactor v hf, Units.val_one]
  have hne : -σ ≠ σ := by
    cases σ <;> simp_all
  unfold crossingSeries
  by_cases h1 : σ = SignType.sign s
  · have h2 : ¬ -σ = SignType.sign s := fun h => hne (h.trans h1.symm)
    rw [if_pos h1, if_neg h2]
    exact PowerSeries.invOfUnit_mul _ 1 hc
  · rw [if_neg h1]
    by_cases h2 : -σ = SignType.sign s
    · rw [if_pos h2]
      exact PowerSeries.mul_invOfUnit _ 1 hc
    · rw [if_neg h2]
      have hs : s = 0 := by
        rcases lt_trichotomy s 0 with h | h | h
        · rw [sign_neg h] at h1 h2
          cases σ <;> simp_all
        · exact h
        · rw [sign_pos h] at h1 h2
          cases σ <;> simp_all
      simp [wallFactor, hs]

/-- A power series that is `1` modulo `X ^ n` stays so after a rescaling. -/
theorem X_pow_dvd_rescale_sub_one {n : ℕ} {f : PowerSeries k} (h : PowerSeries.X ^ n ∣ f - 1)
    (a : k) : PowerSeries.X ^ n ∣ PowerSeries.rescale a f - 1 := by
  have h1 : PowerSeries.rescale a f - 1 = PowerSeries.rescale a (f - 1) := by
    rw [map_sub, map_one]
  rw [h1, PowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [PowerSeries.coeff_rescale, (PowerSeries.X_pow_dvd_iff.1 h) m hm, mul_zero]

/-- The product of two power series that are `1` modulo `X ^ n` is `1` modulo `X ^ n`. -/
theorem X_pow_dvd_mul_sub_one {n : ℕ} {f g : PowerSeries k} (hf : PowerSeries.X ^ n ∣ f - 1)
    (hg : PowerSeries.X ^ n ∣ g - 1) : PowerSeries.X ^ n ∣ f * g - 1 := by
  have h1 : f * g - 1 = f * (g - 1) + (f - 1) := by ring
  rw [h1]
  exact dvd_add (Dvd.dvd.mul_left hg f) hf

/-- The series `wallFactor` of a wall function that is `1` modulo `X ^ n` is `1` modulo
`X ^ n`. -/
theorem X_pow_dvd_wallFactor_sub_one (v : kˣ) {n : ℕ} {f : PowerSeries k}
    (h : PowerSeries.X ^ n ∣ f - 1) (s : ℤ) : PowerSeries.X ^ n ∣ wallFactor v f s - 1 := by
  unfold wallFactor
  refine Finset.prod_induction _ (fun g => PowerSeries.X ^ n ∣ g - 1)
    (fun a b ha hb => X_pow_dvd_mul_sub_one ha hb) (by simp) fun j _ => ?_
  exact X_pow_dvd_rescale_sub_one h _

/-- The series `crossingSeries` of a wall function that is `1` modulo `X ^ n` and has constant
term `1` is `1` modulo `X ^ n`. -/
theorem X_pow_dvd_crossingSeries_sub_one (v : kˣ) {n : ℕ} {f : PowerSeries k}
    (hf : PowerSeries.constantCoeff f = 1) (h : PowerSeries.X ^ n ∣ f - 1) (s : ℤ)
    (σ : SignType) : PowerSeries.X ^ n ∣ crossingSeries v f s σ - 1 := by
  have hw := X_pow_dvd_wallFactor_sub_one v h s
  unfold crossingSeries
  split_ifs
  · have hc : PowerSeries.constantCoeff (wallFactor v f s) = ((1 : kˣ) : k) := by
      rw [constantCoeff_wallFactor v hf, Units.val_one]
    have h1 : PowerSeries.invOfUnit (wallFactor v f s) 1 - 1 =
        -(PowerSeries.invOfUnit (wallFactor v f s) 1 * (wallFactor v f s - 1)) := by
      rw [mul_sub, PowerSeries.invOfUnit_mul _ 1 hc]
      ring
    rw [h1]
    exact (Dvd.dvd.mul_left hw _).neg_right
  · exact hw

end Series

section Crossing

variable [Fintype ι] [DecidableEq ι] {B : Matrix ι ex ℤ} {k : Type*}
  [CommRing k]

omit [DecidableEq ι] in
/-- The normal of a wall is not zero. -/
theorem Wall.normal_ne_zero' (W : Wall B k) : W.normal ≠ 0 := by
  intro h
  have h1 := W.normal_primitive
  rw [h, Finsupp.coe_zero] at h1
  have h2 : (Finset.univ : Finset ex).gcd (0 : ex → ℕ) = 0 :=
    Finset.gcd_eq_zero_iff.2 fun _ _ => rfl
  omega

omit [DecidableEq ι] in
/-- The degree of the normal of a wall is positive. -/
theorem Wall.normal_degree_pos (W : Wall B k) : 0 < W.normal.degree := by
  rw [Nat.pos_iff_ne_zero, Ne, Finsupp.degree_eq_zero_iff]
  exact W.normal_ne_zero'

omit [DecidableEq ι] in
/-- Distinct multiples of the normal of a wall are distinct. -/
theorem Wall.nsmul_normal_injective (W : Wall B k) :
    Function.Injective fun j : ℕ => j • W.normal := by
  intro a b hab
  have h := congrArg Finsupp.degree hab
  simp only [map_nsmul, smul_eq_mul] at h
  exact Nat.eq_of_mul_eq_mul_right W.normal_degree_pos h

/-- The coefficient of the wall-crossing automorphism at a multiple of the normal. -/
theorem Wall.coeff_crossing_nsmul (W : Wall B k) (v : kˣ) (σ : SignType) (m : ι → ℤ) (j : ℕ) :
    MvPowerSeries.coeff (j • W.normal) (W.crossing v σ m) =
      ((v ^ ((j : ℤ) * wallHeight W.normal m) : kˣ) : k) *
        PowerSeries.coeff j (crossingSeries v W.series (wallHeight W.normal m) σ) := by
  change (∑ i ∈ Finset.range ((j • W.normal).degree + 1), if j • W.normal = i • W.normal then _
    else 0) = _
  rw [Finset.sum_eq_single j]
  · rw [if_pos rfl]
  · intro i _ hij
    rw [if_neg fun h => hij (W.nsmul_normal_injective h).symm]
  · intro h
    exfalso
    apply h
    rw [Finset.mem_range, map_nsmul, smul_eq_mul, Nat.lt_succ_iff]
    exact Nat.le_mul_of_pos_right j W.normal_degree_pos

/-- The wall-crossing automorphism of a wall has no coefficient off the multiples of the
normal. -/
theorem Wall.coeff_crossing_eq_zero (W : Wall B k) (v : kˣ) (σ : SignType) (m : ι → ℤ)
    {ν : ex →₀ ℕ} (hν : ∀ j : ℕ, ν ≠ j • W.normal) :
    MvPowerSeries.coeff ν (W.crossing v σ m) = 0 := by
  change (∑ i ∈ Finset.range (ν.degree + 1), if ν = i • W.normal then _ else 0) = 0
  exact Finset.sum_eq_zero fun i _ => if_neg (hν i)

/-- A non-zero coefficient of a wall-crossing automorphism sits at a multiple of the
normal. -/
theorem Wall.exists_eq_nsmul_of_coeff_crossing_ne_zero (W : Wall B k) (v : kˣ) (σ : SignType)
    (m : ι → ℤ) {ν : ex →₀ ℕ} (h : MvPowerSeries.coeff ν (W.crossing v σ m) ≠ 0) :
    ∃ j : ℕ, ν = j • W.normal := by
  by_contra hne
  exact h (W.coeff_crossing_eq_zero v σ m fun j hj => hne ⟨j, hj⟩)

omit [Fintype ι] [DecidableEq ι] in
/-- The covector of `n` has the coordinate `n j` at an exchangeable index `j`. -/
theorem wallNormal_coe (n : ex →₀ ℕ) (j : ex) : wallNormal n j = n j :=
  Subtype.val_injective.extend_apply _ _ j

omit [Fintype ι] [DecidableEq ι] in
/-- The covector of `n` has the coordinate `0` at an index that is not exchangeable. -/
theorem wallNormal_of_notMem (n : ex →₀ ℕ) {i : ι} (hi : i ∉ ex) : wallNormal n i = 0 :=
  Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hi (hj ▸ j.2)

omit [DecidableEq ι] in
/-- The value `⟨n, m⟩` of `n` on an exponent `m` is the sum of the `m j * n j` over the
exchangeable indices `j`. -/
theorem dotProduct_wallNormal_eq (n : ex →₀ ℕ) (m : ι → ℤ) :
    m ⬝ᵥ wallNormal n = ∑ j : ex, m j * (n j : ℤ) := by
  rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ ex)]
  · rw [← Finset.sum_coe_sort ex]
    exact Finset.sum_congr rfl fun j _ => by rw [wallNormal_coe]
  · intro i _ hi
    rw [wallNormal_of_notMem n hi, mul_zero]

omit [DecidableEq ι] in
/-- The value of `n` on the exponent `p*(n)` is zero, when the rows of `B` at the exchangeable
indices form a skew-symmetric matrix. -/
theorem wallExponent_dotProduct_wallNormal (hB : ∀ i j : ex, B i j = -B j i) (n : ex →₀ ℕ) :
    wallExponent B n ⬝ᵥ wallNormal n = 0 := by
  rw [dotProduct_wallNormal_eq]
  have h1 : ∀ i : ex, wallExponent B n i * (n i : ℤ) = ∑ j : ex, (n i : ℤ) * B i j * n j := by
    intro i
    simp only [wallExponent, Matrix.mulVec, dotProduct, Function.comp_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [h1]
  have h2 : (∑ i : ex, ∑ j : ex, (n i : ℤ) * B i j * n j) =
      -∑ i : ex, ∑ j : ex, (n i : ℤ) * B i j * n j := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hB j i]
    ring
  omega

omit [DecidableEq ι] in
/-- The height of a monomial with respect to a wall does not change when multiples of the
exponent of the wall are added, the form being skew-symmetric. -/
theorem wallHeight_add_nsmul (hB : ∀ i j : ex, B i j = -B j i) (n : ex →₀ ℕ) (m : ι → ℤ)
    (j : ℕ) : wallHeight n (m + wallExponent B (j • n)) = wallHeight n m := by
  unfold wallHeight
  rw [wallExponent_nsmul, add_dotProduct, smul_dotProduct,
    wallExponent_dotProduct_wallNormal hB, smul_zero, add_zero]

/-- Crossing a wall and crossing it back is the identity. -/
theorem Wall.crossingComp_crossing_neg (W : Wall B k) (v : kˣ) {σ : SignType}
    (hσ : σ ≠ 0) : crossingComp B (W.crossing v (-σ)) (W.crossing v σ) = fun _ => 1 := by
  funext m
  ext ν
  rw [coeff_crossingComp]
  by_cases hν : ∃ c : ℕ, ν = c • W.normal
  · obtain ⟨c, rfl⟩ := hν
    have hinj : Function.Injective fun q : ℕ × ℕ => (q.1 • W.normal, q.2 • W.normal) := by
      intro q q' h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (W.nsmul_normal_injective h.1) (W.nsmul_normal_injective h.2)
    have hsub : (antidiagonal c).image (fun q : ℕ × ℕ => (q.1 • W.normal, q.2 • W.normal)) ⊆
        antidiagonal (c • W.normal) := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      rw [mem_antidiagonal] at hq ⊢
      rw [← hq, add_smul]
    rw [← Finset.sum_subset hsub, Finset.sum_image fun x _ y _ h => hinj h]
    · have hterm : ∀ q ∈ antidiagonal c,
          MvPowerSeries.coeff (q.1 • W.normal) (W.crossing v σ m) *
            MvPowerSeries.coeff (q.2 • W.normal)
              (W.crossing v (-σ) (m + wallExponent B (q.1 • W.normal))) =
          ((v ^ ((c : ℤ) * wallHeight W.normal m) : kˣ) : k) *
            (PowerSeries.coeff q.1 (crossingSeries v W.series (wallHeight W.normal m) σ) *
              PowerSeries.coeff q.2 (crossingSeries v W.series (wallHeight W.normal m) (-σ))) := by
        intro q hq
        rw [mem_antidiagonal] at hq
        rw [W.coeff_crossing_nsmul, W.coeff_crossing_nsmul, wallHeight_add_nsmul W.skew,
          ← hq]
        push_cast
        rw [add_mul, zpow_add, Units.val_mul]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← PowerSeries.coeff_mul,
        crossingSeries_mul_neg v W.series_constantCoeff _ hσ, PowerSeries.coeff_one,
        MvPowerSeries.coeff_one]
      by_cases hc : c = 0
      · subst hc
        simp
      · have hne : c • W.normal ≠ 0 := by
          intro h
          have h2 : c • W.normal = 0 • W.normal := by rw [h, zero_smul]
          exact hc (W.nsmul_normal_injective h2)
        rw [if_neg hc, if_neg hne, mul_zero]
    · intro p hp hnot
      by_contra hne
      obtain ⟨h1, h2⟩ := ne_zero_and_ne_zero_of_mul hne
      obtain ⟨a, ha⟩ := W.exists_eq_nsmul_of_coeff_crossing_ne_zero v σ m h1
      obtain ⟨b, hb⟩ := W.exists_eq_nsmul_of_coeff_crossing_ne_zero v (-σ) _ h2
      apply hnot
      rw [Finset.mem_image]
      refine ⟨(a, b), ?_, ?_⟩
      · rw [mem_antidiagonal] at hp ⊢
        rw [ha, hb, ← add_smul] at hp
        exact W.nsmul_normal_injective hp
      · exact Prod.ext ha.symm hb.symm
  · have hν0 : ν ≠ 0 := fun h => hν ⟨0, by rw [h, zero_smul]⟩
    rw [MvPowerSeries.coeff_one, if_neg hν0]
    refine Finset.sum_eq_zero fun p hp => ?_
    by_contra hne
    obtain ⟨h1, h2⟩ := ne_zero_and_ne_zero_of_mul hne
    obtain ⟨a, ha⟩ := W.exists_eq_nsmul_of_coeff_crossing_ne_zero v σ m h1
    obtain ⟨b, hb⟩ := W.exists_eq_nsmul_of_coeff_crossing_ne_zero v (-σ) _ h2
    rw [mem_antidiagonal, ha, hb, ← add_smul] at hp
    exact hν ⟨a + b, hp.symm⟩

/-- The wall-crossing automorphism of a wall whose function is trivial to the order `N` is the
identity up to the degree `N`. -/
theorem Wall.coeff_crossing_of_not_nontrivialAt (W : Wall B k) (v : kˣ) (σ : SignType)
    (m : ι → ℤ) {N : ℕ} (hW : ¬ W.NontrivialAt N) {ν : ex →₀ ℕ} (hν : ν.degree ≤ N) :
    MvPowerSeries.coeff ν (W.crossing v σ m) = MvPowerSeries.coeff ν 1 := by
  by_cases h : ∃ c : ℕ, ν = c • W.normal
  · obtain ⟨c, rfl⟩ := h
    rw [W.coeff_crossing_nsmul, MvPowerSeries.coeff_one]
    by_cases hc : c = 0
    · subst hc
      have h0 : PowerSeries.coeff 0 (crossingSeries v W.series (wallHeight W.normal m) σ) = 1 := by
        have := X_pow_dvd_crossingSeries_sub_one v (n := 1) W.series_constantCoeff
          (by
            rw [pow_one, PowerSeries.X_dvd_iff, map_sub, W.series_constantCoeff, map_one,
              sub_self])
          (wallHeight W.normal m) σ
        rw [pow_one, PowerSeries.X_dvd_iff, map_sub, map_one, sub_eq_zero] at this
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, this]
      simp [h0]
    · have hne : c • W.normal ≠ 0 := by
        intro h
        have h2 : c • W.normal = 0 • W.normal := by rw [h, zero_smul]
        exact hc (W.nsmul_normal_injective h2)
      rw [if_neg hne]
      have hdvd : PowerSeries.X ^ (c + 1) ∣ W.series - 1 := by
        rw [PowerSeries.X_pow_dvd_iff]
        intro j hj
        rw [map_sub, PowerSeries.coeff_one]
        by_cases hj0 : j = 0
        · subst hj0
          rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, W.series_constantCoeff]
          simp
        · rw [if_neg hj0, sub_zero]
          by_contra hcoeff
          refine hW ⟨j, Nat.pos_of_ne_zero hj0, ?_, hcoeff⟩
          rw [map_nsmul, smul_eq_mul] at hν
          exact (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 hj)).trans hν
      have h1 := X_pow_dvd_crossingSeries_sub_one v W.series_constantCoeff hdvd
        (wallHeight W.normal m) σ
      have h2 := (PowerSeries.X_pow_dvd_iff.1 h1) c (Nat.lt_succ_self c)
      rw [map_sub, PowerSeries.coeff_one, if_neg hc, sub_zero] at h2
      rw [h2, mul_zero]
  · have hν0 : ν ≠ 0 := fun h0 => h ⟨0, by rw [h0, zero_smul]⟩
    rw [W.coeff_crossing_eq_zero v σ m fun j hj => h ⟨j, hj⟩, MvPowerSeries.coeff_one,
      if_neg hν0]

end Crossing

section Agree

variable [DecidableEq ι] {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

/-- Two families of power series, indexed by the exponents, agree up to the degree `N`. -/
def AgreeTo (N : ℕ) (Θ Θ' : (ι → ℤ) → MvPowerSeries ex k) : Prop :=
  ∀ (m : ι → ℤ) (ν : ex →₀ ℕ), ν.degree ≤ N →
    MvPowerSeries.coeff ν (Θ m) = MvPowerSeries.coeff ν (Θ' m)

omit [DecidableEq ι] in
/-- Agreement up to a degree is reflexive. -/
theorem AgreeTo.refl (N : ℕ) (Θ : (ι → ℤ) → MvPowerSeries ex k) : AgreeTo N Θ Θ :=
  fun _ _ _ => rfl

omit [DecidableEq ι] in
/-- Agreement up to a degree is symmetric. -/
theorem AgreeTo.symm {N : ℕ} {Θ Θ' : (ι → ℤ) → MvPowerSeries ex k} (h : AgreeTo N Θ Θ') :
    AgreeTo N Θ' Θ :=
  fun m ν hν => (h m ν hν).symm

omit [DecidableEq ι] in
/-- Agreement up to a degree is transitive. -/
theorem AgreeTo.trans {N : ℕ} {Θ Θ' Θ'' : (ι → ℤ) → MvPowerSeries ex k} (h : AgreeTo N Θ Θ')
    (h' : AgreeTo N Θ' Θ'') : AgreeTo N Θ Θ'' :=
  fun m ν hν => (h m ν hν).trans (h' m ν hν)

/-- Composition respects agreement up to a degree. -/
theorem AgreeTo.crossingComp {N : ℕ} {Θ₁ Θ₁' Θ₂ Θ₂' : (ι → ℤ) → MvPowerSeries ex k}
    (h₂ : AgreeTo N Θ₂ Θ₂') (h₁ : AgreeTo N Θ₁ Θ₁') :
    AgreeTo N (crossingComp B Θ₂ Θ₁) (crossingComp B Θ₂' Θ₁') := by
  intro m ν hν
  rw [coeff_crossingComp, coeff_crossingComp]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [mem_antidiagonal] at hp
  have hdeg : p.1.degree + p.2.degree = ν.degree := by rw [← map_add, hp]
  rw [h₁ m p.1 (by omega), h₂ _ p.2 (by omega)]

end Agree

section Potential

variable [Fintype ι] [DecidableEq ι] {B : Matrix ι ex ℤ} {k : Type*}
  [CommRing k]

/-- The path-ordered product of the empty list of crossings is the identity. -/
theorem pathOrderedProduct_nil (v : kˣ) (γ : ℝ → ι → ℝ) :
    pathOrderedProduct v γ ([] : List (ℝ × Wall B k)) = fun _ => 1 :=
  rfl

/-- The path-ordered product of a list of crossings applies the first crossing first. -/
theorem pathOrderedProduct_cons (v : kˣ) (γ : ℝ → ι → ℝ) (x : ℝ × Wall B k)
    (l : List (ℝ × Wall B k)) :
    pathOrderedProduct v γ (x :: l) = crossingComp B (pathOrderedProduct v γ l)
      (x.2.crossing v (SignType.sign (intPairing (wallNormal x.2.normal) (deriv γ x.1)))) :=
  rfl

omit [DecidableEq ι] in
/-- The derivative of the value of an integer covector along a differentiable path. -/
theorem hasDerivAt_intPairing_comp (c : ι → ℤ) {γ : ℝ → ι → ℝ} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) :
    HasDerivAt (fun s => intPairing c (γ s)) (intPairing c (deriv γ t)) t := by
  have h := hγ.hasDerivAt
  rw [hasDerivAt_pi] at h
  unfold intPairing dotProduct
  exact HasDerivAt.fun_sum fun i _ => (h i).const_mul _

omit [DecidableEq ι] in
/-- The value of an integer covector along a differentiable path is continuous. -/
theorem continuous_intPairing_comp (c : ι → ℤ) {γ : ℝ → ι → ℝ} (hγ : Differentiable ℝ γ) :
    Continuous fun s => intPairing c (γ s) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_intPairing_comp c (hγ t)).continuousAt

/-- Properties that hold just before and just after a time hold on both sides within some
distance of it. -/
theorem exists_delta_of_eventually {t : ℝ} {P Q : ℝ → Prop}
    (hP : ∀ᶠ s in nhdsWithin t (Set.Iio t), P s) (hQ : ∀ᶠ s in nhdsWithin t (Set.Ioi t), Q s) :
    ∃ δ > 0, (∀ s, t - δ < s → s < t → P s) ∧ ∀ s, t < s → s < t + δ → Q s := by
  obtain ⟨l, hl, hlP⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hP
  obtain ⟨u, hu, huQ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hQ
  rw [Set.mem_Iio] at hl
  rw [Set.mem_Ioi] at hu
  refine ⟨min (t - l) (u - t), lt_min (by linarith) (by linarith), fun s h1 h2 => ?_,
    fun s h1 h2 => ?_⟩
  · exact hlP ⟨by linarith [min_le_left (t - l) (u - t)], h2⟩
  · exact huQ ⟨h1, by linarith [min_le_right (t - l) (u - t)]⟩

/-- A time after `t`, before `u` and before every time of a list of times after `t`. -/
theorem exists_between_forall_lt {t u : ℝ} (htu : t < u) {α : Type*} (l : List (ℝ × α))
    (h : ∀ x ∈ l, t < x.1) : ∃ s, t < s ∧ s < u ∧ ∀ x ∈ l, s < x.1 := by
  induction l with
  | nil => exact ⟨(t + u) / 2, by linarith, by linarith, by simp⟩
  | cons y l ih =>
    obtain ⟨s, h1, h2, h3⟩ := ih fun x hx => h x (List.mem_cons_of_mem y hx)
    have hy := h y List.mem_cons_self
    refine ⟨(t + min s y.1) / 2, ?_, ?_, ?_⟩
    · have := lt_min h1 hy
      linarith
    · have := min_le_left s y.1
      have := lt_min h1 hy
      linarith
    · intro x hx
      have hmin := lt_min h1 hy
      rcases List.mem_cons.1 hx with rfl | hx
      · have := min_le_right s x.1
        linarith
      · have := h3 x hx
        have := min_le_left s y.1
        linarith

omit [DecidableEq ι] in
/-- The velocity of the path that starts at `P` and moves with the constant velocity `w`. -/
theorem hasDerivAt_add_smul (P w : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => P + s • w) w t := by
  have h : HasDerivAt (fun s : ℝ => s • w) ((1 : ℝ) • w) t := (hasDerivAt_id t).smul_const w
  simpa using h.const_add P

omit [DecidableEq ι] in
/-- The velocity of the path `s ↦ P + s • w + (s * (1 - s)) • u`, which has the end points of
the straight path from `P` to `P + w` and is pushed aside by `u`. -/
theorem hasDerivAt_add_smul_add_smul (P w u : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => P + s • w + (s * (1 - s)) • u) (w + (1 - 2 * t) • u) t := by
  have h1 : HasDerivAt (fun s : ℝ => s * (1 - s)) (1 - 2 * t) t := by
    have h := (hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_sub 1)
    have e : 1 * (1 - t) + t * -1 = 1 - 2 * t := by ring
    rw [e] at h
    exact h
  exact (hasDerivAt_add_smul P w t).add (h1.smul_const u)

omit [DecidableEq ι] in
/-- A path with constant velocity is smooth. -/
theorem contDiff_add_smul (P w : ι → ℝ) : ContDiff ℝ ∞ fun s : ℝ => P + s • w :=
  ContDiff.add contDiff_const (ContDiff.smul contDiff_id contDiff_const)

omit [DecidableEq ι] in
/-- The path `s ↦ P + s • w + (s * (1 - s)) • u` is smooth. -/
theorem contDiff_add_smul_add_smul (P w u : ι → ℝ) :
    ContDiff ℝ ∞ fun s : ℝ => P + s • w + (s * (1 - s)) • u :=
  ContDiff.add (contDiff_add_smul P w)
    (ContDiff.smul (ContDiff.mul contDiff_id (ContDiff.sub contDiff_const contDiff_id))
      contDiff_const)

namespace ScatteringDiagram

omit [DecidableEq ι] in
/-- A smooth path with a given velocity is admissible when the velocity does not vanish, the
path avoids the singular locus, its end points are off the walls and it crosses the walls
transversally. -/
theorem isAdmissiblePath_of_hasDerivAt (𝔇 : ScatteringDiagram B k) {γ γ' : ℝ → ι → ℝ}
    (hsmooth : ContDiff ℝ ∞ γ) (hd : ∀ t, HasDerivAt γ (γ' t) t)
    (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ' t ≠ 0)
    (hsing : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∉ 𝔇.singularLocus) (h0 : γ 0 ∉ 𝔇.support)
    (h1 : γ 1 ∉ 𝔇.support)
    (htrans : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ W ∈ 𝔇.walls, γ t ∈ W.support →
      intPairing (wallNormal W.normal) (γ' t) ≠ 0) : 𝔇.IsAdmissiblePath γ := by
  refine ⟨hsmooth, fun t ht => ?_, hsing, h0, h1, fun t ht W hW hsupp => ?_⟩
  · rw [(hd t).deriv]
    exact hne t ht
  · rw [(hd t).deriv]
    exact htrans t ht W hW hsupp

/-- The induction behind `agreeTo_potential`, for the crossings after the time `a`. -/
theorem agreeTo_potential_aux (𝔇 : ScatteringDiagram B k) (v : kˣ) (N : ℕ)
    (G : (ι → ℝ) → (ι → ℤ) → MvPowerSeries ex k) {γ : ℝ → ι → ℝ}
    (h1 : ∀ W ∈ 𝔇.walls, W.NontrivialAt N → γ 1 ∉ W.support)
    (hconst : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      (∀ t ∈ Set.Icc a b, ∀ W ∈ 𝔇.walls, W.NontrivialAt N → γ t ∉ W.support) →
      AgreeTo N (G (γ a)) (G (γ b)))
    (hjump : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ W ∈ 𝔇.walls, W.NontrivialAt N → γ t ∈ W.support →
      ∃ δ > 0, ∀ s s' : ℝ, t - δ < s → s < t → t < s' → s' < t + δ →
        AgreeTo N (G (γ s')) (crossingComp B (W.crossing v (SignType.sign
          (intPairing (wallNormal W.normal) (deriv γ t)))) (G (γ s))))
    (l : List (ℝ × Wall B k)) : ∀ a : ℝ, 0 ≤ a → a < 1 →
      (∀ W ∈ 𝔇.walls, W.NontrivialAt N → γ a ∉ W.support) →
      l.Pairwise (fun x y => x.1 < y.1) →
      (∀ x : ℝ × Wall B k, x ∈ l ↔
        a < x.1 ∧ x.1 < 1 ∧ x.2 ∈ 𝔇.walls ∧ x.2.NontrivialAt N ∧ γ x.1 ∈ x.2.support) →
      AgreeTo N (G (γ 1)) (crossingComp B (pathOrderedProduct v γ l) (G (γ a))) := by
  induction l with
  | nil =>
    intro a ha0 ha1 haW _ hmem
    rw [pathOrderedProduct_nil, crossingComp_one_left]
    refine (hconst a 1 ha0 ha1.le le_rfl fun t ht W hW hN hsupp => ?_).symm
    rcases eq_or_lt_of_le ht.1 with rfl | hat
    · exact haW W hW hN hsupp
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · exact h1 W hW hN hsupp
    · exact List.not_mem_nil ((hmem (t, W)).2 ⟨hat, ht1, hW, hN, hsupp⟩)
  | cons x l ih =>
    intro a ha0 ha1 haW hsorted hmem
    obtain ⟨hax, hx1, hxW, hxN, hxsupp⟩ := (hmem x).1 List.mem_cons_self
    have hlt : ∀ y ∈ l, x.1 < y.1 := (List.pairwise_cons.1 hsorted).1
    obtain ⟨δ, hδ, hjump'⟩ := hjump x.1 ⟨ha0.trans_lt hax, hx1⟩ x.2 hxW hxN hxsupp
    -- a time just before the crossing
    obtain ⟨s, hs1, hs2⟩ : ∃ s, max a (x.1 - δ) < s ∧ s < x.1 :=
      ⟨(max a (x.1 - δ) + x.1) / 2, by
        have : max a (x.1 - δ) < x.1 := max_lt hax (by linarith)
        linarith, by
        have : max a (x.1 - δ) < x.1 := max_lt hax (by linarith)
        linarith⟩
    have has : a < s := lt_of_le_of_lt (le_max_left _ _) hs1
    have hδs : x.1 - δ < s := lt_of_le_of_lt (le_max_right _ _) hs1
    -- a time just after the crossing
    obtain ⟨s', hs'1, hs'2, hs'3⟩ := exists_between_forall_lt
      (show x.1 < min (x.1 + δ) 1 from lt_min (by linarith) hx1) l hlt
    have hs'δ : s' < x.1 + δ := lt_of_lt_of_le hs'2 (min_le_left _ _)
    have hs'one : s' < 1 := lt_of_lt_of_le hs'2 (min_le_right _ _)
    -- no crossing between `a` and `s`
    have hA : AgreeTo N (G (γ a)) (G (γ s)) := by
      refine hconst a s ha0 has.le (hs2.trans hx1).le fun t ht W hW hN hsupp => ?_
      rcases eq_or_lt_of_le ht.1 with rfl | hat
      · exact haW W hW hN hsupp
      · have hmem' := (hmem (t, W)).2 ⟨hat, lt_of_le_of_lt ht.2 (hs2.trans hx1), hW, hN, hsupp⟩
        rcases List.mem_cons.1 hmem' with h | h
        · have : t = x.1 := congrArg Prod.fst h
          linarith [ht.2]
        · have := hlt _ h
          simp only at this
          linarith [ht.2]
    -- the crossings after `s'`
    have hB := ih s' (ha0.trans (hax.le.trans hs'1.le)) hs'one
      (fun W hW hN hsupp => by
        have hmem' := (hmem (s', W)).2 ⟨hax.trans hs'1, hs'one, hW, hN, hsupp⟩
        rcases List.mem_cons.1 hmem' with h | h
        · have : s' = x.1 := congrArg Prod.fst h
          linarith
        · have := hs'3 _ h
          simp only at this
          linarith)
      (List.pairwise_cons.1 hsorted).2
      (fun y => by
        constructor
        · intro hy
          have := (hmem y).1 (List.mem_cons_of_mem x hy)
          exact ⟨hs'3 y hy, this.2⟩
        · rintro ⟨hy1, hy2⟩
          rcases List.mem_cons.1 ((hmem y).2 ⟨(hax.trans hs'1).trans hy1, hy2⟩) with h | h
          · rw [h] at hy1
            linarith
          · exact h)
    have hJ := hjump' s s' hδs hs2 hs'1 hs'δ
    rw [pathOrderedProduct_cons, ← crossingComp_assoc]
    refine hB.trans (AgreeTo.crossingComp (AgreeTo.refl N _) ?_)
    exact hJ.trans (AgreeTo.crossingComp (AgreeTo.refl N _) hA.symm)

omit [DecidableEq ι] in
/-- The times of a crossing list of an admissible path increase strictly, when distinct walls
meet only in the singular locus. -/
theorem IsCrossingList.pairwise_lt {𝔇 : ScatteringDiagram B k} {γ : ℝ → ι → ℝ} {N : ℕ}
    {l : List (ℝ × Wall B k)} (hl : 𝔇.IsCrossingList γ N l) (hγ : 𝔇.IsAdmissiblePath γ)
    (hsep : ∀ W ∈ 𝔇.walls, ∀ W' ∈ 𝔇.walls, W ≠ W' →
      W.support ∩ W'.support ⊆ 𝔇.singularLocus) :
    l.Pairwise (fun x y => x.1 < y.1) := by
  refine (hl.1.and hl.2.1).imp_of_mem ?_
  intro x y hx hy hxy
  obtain ⟨hne, hle⟩ := hxy
  rcases eq_or_lt_of_le hle with heq | hlt
  · exfalso
    obtain ⟨hx0, hx1, hxW, -, hxs⟩ := (hl.2.2 x).1 hx
    obtain ⟨-, -, hyW, -, hys⟩ := (hl.2.2 y).1 hy
    have hW : x.2 ≠ y.2 := fun h => hne (Prod.ext heq h)
    rw [Set.mem_preimage] at hxs hys
    rw [← heq] at hys
    exact hγ.2.2.1 x.1 ⟨hx0.le, hx1.le⟩ (hsep x.2 hxW y.2 hyW hW ⟨hxs, hys⟩)
  · exact hlt

/-- Let `G` attach to the points of `M_ℝ` a family of series that, up to the degree `N`, is
constant along the parts of the admissible path `γ` that avoid the walls and changes by the
wall-crossing automorphism where `γ` crosses a wall. Then the path-ordered product along `γ`
carries the value of `G` at the initial point to its value at the end point, up to the degree
`N`. -/
theorem agreeTo_potential (𝔇 : ScatteringDiagram B k) (v : kˣ) (N : ℕ)
    (G : (ι → ℝ) → (ι → ℤ) → MvPowerSeries ex k) {γ : ℝ → ι → ℝ} (hγ : 𝔇.IsAdmissiblePath γ)
    (hsep : ∀ W ∈ 𝔇.walls, ∀ W' ∈ 𝔇.walls, W ≠ W' →
      W.support ∩ W'.support ⊆ 𝔇.singularLocus)
    (hconst : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      (∀ t ∈ Set.Icc a b, ∀ W ∈ 𝔇.walls, W.NontrivialAt N → γ t ∉ W.support) →
      AgreeTo N (G (γ a)) (G (γ b)))
    (hjump : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ W ∈ 𝔇.walls, W.NontrivialAt N → γ t ∈ W.support →
      ∃ δ > 0, ∀ s s' : ℝ, t - δ < s → s < t → t < s' → s' < t + δ →
        AgreeTo N (G (γ s')) (crossingComp B (W.crossing v (SignType.sign
          (intPairing (wallNormal W.normal) (deriv γ t)))) (G (γ s))))
    {l : List (ℝ × Wall B k)} (hl : 𝔇.IsCrossingList γ N l) :
    AgreeTo N (G (γ 1)) (crossingComp B (pathOrderedProduct v γ l) (G (γ 0))) := by
  have hoff : ∀ t : ℝ, γ t ∉ 𝔇.support → ∀ W ∈ 𝔇.walls, W.NontrivialAt N → γ t ∉ W.support :=
    fun t ht W hW _ hsupp => ht (Set.mem_biUnion hW hsupp)
  exact 𝔇.agreeTo_potential_aux v N G (hoff 1 hγ.2.2.2.2.1) hconst hjump l 0 le_rfl one_pos
    (hoff 0 hγ.2.2.2.1) (hl.pairwise_lt hγ hsep) hl.2.2

/-- A scattering diagram is consistent when, for every order `N`, the points of `M_ℝ` carry
invertible families of series that, up to the degree `N`, are constant along the parts of
every admissible path that avoid the walls and change by the wall-crossing automorphism at
every crossing. -/
theorem isQuantumConsistent_of_potential (𝔇 : ScatteringDiagram B k) (v : kˣ)
    (hsep : ∀ W ∈ 𝔇.walls, ∀ W' ∈ 𝔇.walls, W ≠ W' →
      W.support ∩ W'.support ⊆ 𝔇.singularLocus)
    (h : ∀ N : ℕ, ∃ G : (ι → ℝ) → (ι → ℤ) → MvPowerSeries ex k,
      (∀ x, ∃ G' : (ι → ℤ) → MvPowerSeries ex k, crossingComp B (G x) G' = fun _ => 1) ∧
      ∀ γ : ℝ → ι → ℝ, 𝔇.IsAdmissiblePath γ →
        (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
          (∀ t ∈ Set.Icc a b, ∀ W ∈ 𝔇.walls, W.NontrivialAt N → γ t ∉ W.support) →
          AgreeTo N (G (γ a)) (G (γ b))) ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ W ∈ 𝔇.walls, W.NontrivialAt N → γ t ∈ W.support →
          ∃ δ > 0, ∀ s s' : ℝ, t - δ < s → s < t → t < s' → s' < t + δ →
            AgreeTo N (G (γ s')) (crossingComp B (W.crossing v (SignType.sign
              (intPairing (wallNormal W.normal) (deriv γ t)))) (G (γ s)))) :
    𝔇.IsQuantumConsistent v := by
  intro γ γ' hγ hγ' h0 h1 ν l l' hl hl' m
  obtain ⟨G, hinv, hG⟩ := h ν.degree
  obtain ⟨G', hG'⟩ := hinv (γ 0)
  have hA := 𝔇.agreeTo_potential v ν.degree G hγ hsep (hG γ hγ).1 (hG γ hγ).2 hl
  have hA' := 𝔇.agreeTo_potential v ν.degree G hγ' hsep (hG γ' hγ').1 (hG γ' hγ').2 hl'
  rw [← h0, ← h1] at hA'
  have key : ∀ P : (ι → ℤ) → MvPowerSeries ex k,
      AgreeTo ν.degree (G (γ 1)) (crossingComp B P (G (γ 0))) →
      MvPowerSeries.coeff ν (P m) = MvPowerSeries.coeff ν (crossingComp B (G (γ 1)) G' m) := by
    intro P hP
    have h2 : crossingComp B (crossingComp B P (G (γ 0))) G' = P := by
      rw [← crossingComp_assoc, hG', crossingComp_one_right]
    have h3 := AgreeTo.crossingComp (B := B) hP (AgreeTo.refl ν.degree G')
    rw [h2] at h3
    exact (h3 m ν le_rfl).symm
  rw [key _ hA, key _ hA']

/-- A scattering diagram with a single wall, supported on the whole hyperplane of its normal,
is consistent. -/
theorem isQuantumConsistent_of_walls_eq_singleton (𝔇 : ScatteringDiagram B k) (v : kˣ)
    {W : Wall B k} (h𝔇 : 𝔇.walls = {W}) (hsupp : W.support = wallHyperplane W.normal) :
    𝔇.IsQuantumConsistent v := by
  classical
  refine 𝔇.isQuantumConsistent_of_potential v ?_ fun N => ?_
  · intro W₁ hW₁ W₂ hW₂ hne
    rw [h𝔇, Set.mem_singleton_iff] at hW₁ hW₂
    exact absurd (hW₁.trans hW₂.symm) hne
  · let G : (ι → ℝ) → (ι → ℤ) → MvPowerSeries ex k := fun x =>
      if 0 < intPairing (wallNormal W.normal) x then W.crossing v 1 else fun _ => 1
    have hGpos : ∀ x, 0 < intPairing (wallNormal W.normal) x → G x = W.crossing v 1 :=
      fun x hx => if_pos hx
    have hGneg : ∀ x, ¬ 0 < intPairing (wallNormal W.normal) x → G x = fun _ => 1 :=
      fun x hx => if_neg hx
    have hinv1 : crossingComp B (W.crossing v 1) (W.crossing v (-1)) = fun _ => 1 := by
      have := W.crossingComp_crossing_neg v (σ := -1) (by decide)
      rwa [neg_neg] at this
    have hinv2 : crossingComp B (W.crossing v (-1)) (W.crossing v 1) = fun _ => 1 :=
      W.crossingComp_crossing_neg v (σ := 1) (by decide)
    refine ⟨G, fun x => ?_, fun γ hγ => ⟨?_, ?_⟩⟩
    · by_cases hx : 0 < intPairing (wallNormal W.normal) x
      · exact ⟨W.crossing v (-1), by rw [hGpos x hx, hinv1]⟩
      · exact ⟨fun _ => 1, by rw [hGneg x hx, crossingComp_one_left]⟩
    · intro a b _ hab _ hoff
      by_cases hN : W.NontrivialAt N
      · have hcont : Continuous fun s => intPairing (wallNormal W.normal) (γ s) :=
          continuous_intPairing_comp _ (hγ.1.differentiable (by simp))
        have hne : ∀ w ∈ Set.uIcc a b, intPairing (wallNormal W.normal) (γ w) ≠ 0 := by
          intro w hw h0
          rw [Set.uIcc_of_le hab] at hw
          refine hoff w hw W (by rw [h𝔇]; rfl) hN ?_
          rw [hsupp]
          exact h0
        have hsign := TransversalZeros.sign_eq_of_forall_ne_zero hcont.continuousOn hne
        have hiff : 0 < intPairing (wallNormal W.normal) (γ a) ↔
            0 < intPairing (wallNormal W.normal) (γ b) := by
          rw [← sign_eq_one_iff, ← sign_eq_one_iff, hsign]
        by_cases ha : 0 < intPairing (wallNormal W.normal) (γ a)
        · rw [hGpos _ ha, hGpos _ (hiff.1 ha)]
          exact AgreeTo.refl N _
        · rw [hGneg _ ha, hGneg _ fun hb => ha (hiff.2 hb)]
          exact AgreeTo.refl N _
      · have htriv : ∀ x, AgreeTo N (G x) fun _ => 1 := by
          intro x
          by_cases hx : 0 < intPairing (wallNormal W.normal) x
          · rw [hGpos x hx]
            exact fun m ν hν => W.coeff_crossing_of_not_nontrivialAt v 1 m hN hν
          · rw [hGneg x hx]
            exact AgreeTo.refl N _
        exact (htriv _).trans (htriv _).symm
    · intro t ht W' hW' _ htsupp
      rw [h𝔇, Set.mem_singleton_iff] at hW'
      subst hW'
      have hzero : intPairing (wallNormal W'.normal) (γ t) = 0 := by
        rw [hsupp] at htsupp
        exact htsupp
      have hd := hasDerivAt_intPairing_comp (wallNormal W'.normal)
        (hγ.1.differentiable (by simp) t)
      have hne : intPairing (wallNormal W'.normal) (deriv γ t) ≠ 0 :=
        hγ.2.2.2.2.2 t ⟨ht.1.le, ht.2.le⟩ W' (by rw [h𝔇]; rfl) htsupp
      obtain ⟨δ, hδ, hleft, hright⟩ := exists_delta_of_eventually
        (TransversalZeros.eventually_sign_eq_left hd hzero hne)
        (TransversalZeros.eventually_sign_eq_right hd hzero hne)
      refine ⟨δ, hδ, fun s s' hs1 hs2 hs'1 hs'2 => ?_⟩
      have hl := hleft s hs1 hs2
      have hr := hright s' hs'1 hs'2
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · rw [sign_neg hneg] at hl hr ⊢
        rw [neg_neg, sign_eq_one_iff] at hl
        rw [sign_eq_neg_one_iff] at hr
        rw [hGpos _ hl, hGneg _ (not_lt.2 hr.le), hinv2]
        exact AgreeTo.refl N _
      · rw [sign_pos hpos] at hl hr ⊢
        rw [sign_eq_neg_one_iff] at hl
        rw [sign_eq_one_iff] at hr
        rw [hGpos _ hr, hGneg _ (not_lt.2 hl.le), crossingComp_one_right]
        exact AgreeTo.refl N _

end ScatteringDiagram

end Potential

section Commutative

variable [DecidableEq ι] {k : Type*} [CommRing k]

/-- A sum over the antidiagonal of `ν`, as a sum over the `d ≤ ν`. -/
theorem sum_antidiagonal_eq_finsum (ν : ex →₀ ℕ) (F : (ex →₀ ℕ) → (ex →₀ ℕ) → k) :
    ∑ p ∈ antidiagonal ν, F p.1 p.2 = ∑ᶠ d, if d ≤ ν then F d (ν - d) else 0 := by
  classical
  rw [finsum_eq_sum_of_support_subset (s := (antidiagonal ν).image Prod.fst)]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [mem_antidiagonal] at hp
      have h1 : p.1 ≤ ν := hp ▸ le_self_add
      rw [if_pos h1]
      congr 1
      rw [← hp, add_tsub_cancel_left]
    · intro p hp q hq h
      rw [Finset.mem_coe, mem_antidiagonal] at hp hq
      refine Prod.ext h ?_
      have h1 : p.2 = ν - p.1 := by rw [← hp, add_tsub_cancel_left]
      have h2 : q.2 = ν - q.1 := by rw [← hq, add_tsub_cancel_left]
      rw [h1, h2, h]
  · intro d hd
    rw [Function.mem_support] at hd
    have hle : d ≤ ν := by
      by_contra h
      exact hd (if_neg h)
    rw [Finset.coe_image]
    exact ⟨(d, ν - d), by simp [add_tsub_cancel_of_le hle], rfl⟩

/-- The coefficients of the substitution `X j ↦ X j * w j`. -/
theorem coeff_subst_X_mul (w : ex → MvPowerSeries ex k) (f : MvPowerSeries ex k)
    (e : ex →₀ ℕ) :
    MvPowerSeries.coeff e (MvPowerSeries.subst (fun j => MvPowerSeries.X j * w j) f) =
      ∑ p ∈ antidiagonal e, MvPowerSeries.coeff p.1 f *
        MvPowerSeries.coeff p.2 (p.1.prod fun j n => w j ^ n) := by
  classical
  have ha : MvPowerSeries.HasSubst fun j => MvPowerSeries.X j * w j :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun j => by simp
  rw [MvPowerSeries.coeff_subst ha, sum_antidiagonal_eq_finsum e fun d q =>
    MvPowerSeries.coeff d f * MvPowerSeries.coeff q (d.prod fun j n => w j ^ n)]
  refine finsum_congr fun d => ?_
  have hprod : (d.prod fun j n => (MvPowerSeries.X j * w j) ^ n) =
      MvPowerSeries.monomial d 1 * d.prod fun j n => w j ^ n := by
    simp_rw [mul_pow]
    rw [Finsupp.prod_mul, MvPowerSeries.monomial_one_eq]
  rw [hprod, MvPowerSeries.coeff_monomial_mul, smul_eq_mul]
  split_ifs <;> simp

variable {B : Matrix ι ex ℤ}

/-- The composite with a map that is multiplicative along the exponents of `N⁺`: if `Θ₂` maps
`z ^ (m + p*(n))` to the image of `z ^ m` times `∏ j, w j ^ n j`, then the composite of `Θ₁`
and `Θ₂` is obtained from `Θ₁` by the substitution `X j ↦ X j * w j`. -/
theorem crossingComp_eq_mul_subst {Θ₂ : (ι → ℤ) → MvPowerSeries ex k}
    (w : ex → MvPowerSeries ex k)
    (hΘ₂ : ∀ (m : ι → ℤ) (p : ex →₀ ℕ),
      Θ₂ (m + wallExponent B p) = Θ₂ m * p.prod fun j n => w j ^ n)
    (Θ₁ : (ι → ℤ) → MvPowerSeries ex k) (m : ι → ℤ) :
    crossingComp B Θ₂ Θ₁ m =
      Θ₂ m * MvPowerSeries.subst (fun j => MvPowerSeries.X j * w j) (Θ₁ m) := by
  ext ν
  rw [coeff_crossingComp, MvPowerSeries.coeff_mul]
  simp only [hΘ₂, coeff_subst_X_mul, MvPowerSeries.coeff_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun t => ⟨(t.2.1, t.1.1 + t.2.2), (t.1.1, t.2.2)⟩)
    (fun t => ⟨(t.2.1, t.1.1 + t.2.2), (t.1.1, t.2.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨p, q⟩, ⟨a, b⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h ⊢
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, trivial⟩
    rw [← h1, ← h2, add_left_comm]
  · rintro ⟨⟨p, q⟩, ⟨a, b⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h ⊢
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, trivial⟩
    rw [← h1, ← h2, add_left_comm]
  · rintro ⟨⟨p, q⟩, ⟨a, b⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    obtain ⟨-, h2⟩ := h
    subst h2
    rfl
  · rintro ⟨⟨p, q⟩, ⟨a, b⟩⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    obtain ⟨-, h2⟩ := h
    subst h2
    rfl
  · rintro ⟨⟨p, q⟩, ⟨a, b⟩⟩ h
    exact mul_left_comm _ _ _

end Commutative

section CrossingOne

variable {k : Type*} [CommRing k]

/-- For `v = 1` the product of a wall is a power of its function. -/
theorem wallFactor_one_eq_pow (f : PowerSeries k) (s : ℤ) :
    wallFactor (1 : kˣ) f s = f ^ s.natAbs := by
  simp [wallFactor, PowerSeries.rescale_one]

/-- For `v = 1` a crossing with velocity of sign `σ` multiplies a monomial of height `s` by
the power `f ^ (-σ * s)` of the wall function. -/
theorem crossingSeries_one_eq_zpow {f : PowerSeries k} (u : (PowerSeries k)ˣ)
    (hu : (u : PowerSeries k) = f) (hf : PowerSeries.constantCoeff f = 1) (s : ℤ)
    {σ : SignType} (hσ : σ ≠ 0) :
    crossingSeries (1 : kˣ) f s σ =
      ((u ^ (-(σ : ℤ) * s) : (PowerSeries k)ˣ) : PowerSeries k) := by
  unfold crossingSeries
  rw [wallFactor_one_eq_pow]
  have hpow : f ^ s.natAbs = ((u ^ (s.natAbs : ℤ) : (PowerSeries k)ˣ) : PowerSeries k) := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val, hu]
  split_ifs with h
  · have h1 : PowerSeries.invOfUnit (f ^ s.natAbs) 1 * f ^ s.natAbs = 1 :=
      PowerSeries.invOfUnit_mul _ 1 (by simp [hf])
    have hexp : -(σ : ℤ) * s = -(s.natAbs : ℤ) := by
      rw [h]
      rcases lt_trichotomy s 0 with hs | rfl | hs
      · rw [sign_neg hs]
        have := abs_of_neg hs
        simp
        omega
      · simp
      · rw [sign_pos hs]
        have := abs_of_pos hs
        simp
        omega
    rw [hexp, zpow_neg]
    rw [hpow] at h1 ⊢
    exact Units.eq_inv_of_mul_eq_one_right h1
  · have hexp : -(σ : ℤ) * s = (s.natAbs : ℤ) := by
      rcases lt_trichotomy s 0 with hs | rfl | hs
      · rw [sign_neg hs] at h
        have := abs_of_neg hs
        cases σ
        · exact absurd rfl hσ
        · exact absurd rfl h
        · simp
          omega
      · simp
      · rw [sign_pos hs] at h
        have := abs_of_pos hs
        cases σ
        · exact absurd rfl hσ
        · simp
          omega
        · exact absurd rfl h
    rw [hexp, hpow]

variable [Fintype ι] [DecidableEq ι] {B : Matrix ι ex ℤ}

/-- For `v = 1` the wall-crossing automorphism of a wall multiplies `z ^ m` by the series
`crossingSeries`, evaluated at the monomial of the wall. -/
theorem Wall.crossing_one (W : Wall B k) (σ : SignType) (m : ι → ℤ) :
    W.crossing 1 σ m = PowerSeries.subst (MvPowerSeries.monomial W.normal (1 : k))
      (crossingSeries 1 W.series (wallHeight W.normal m) σ) := by
  classical
  have ha : PowerSeries.HasSubst (MvPowerSeries.monomial W.normal (1 : k)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_monomial,
        if_neg W.normal_ne_zero'.symm])
  ext ν
  rw [PowerSeries.coeff_subst ha]
  simp only [MvPowerSeries.monomial_pow, one_pow, MvPowerSeries.coeff_monomial, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  by_cases hν : ∃ j : ℕ, ν = j • W.normal
  · obtain ⟨j, rfl⟩ := hν
    rw [W.coeff_crossing_nsmul, one_zpow, Units.val_one, one_mul, finsum_eq_single _ j]
    · rw [if_pos rfl]
    · intro i hi
      rw [if_neg fun h => hi (W.nsmul_normal_injective h).symm]
  · rw [W.coeff_crossing_eq_zero 1 σ m fun j hj => hν ⟨j, hj⟩]
    symm
    exact finsum_eq_zero_of_forall_eq_zero fun d => if_neg fun h => hν ⟨d, h⟩

/-- For `v = 1` the wall-crossing automorphism of a wall with function `f` multiplies `z ^ m`
by the power `f ^ (-σ * s)`, where `s` is the height of `m` and `f` is evaluated at the
monomial of the wall: the rule of the commutative theory. -/
theorem Wall.crossing_one_eq_zpow (W : Wall B k) {U : (MvPowerSeries ex k)ˣ}
    (hU : (U : MvPowerSeries ex k) =
      PowerSeries.subst (MvPowerSeries.monomial W.normal (1 : k)) W.series)
    {σ : SignType} (hσ : σ ≠ 0) (m : ι → ℤ) :
    W.crossing 1 σ m =
      ((U ^ (-(σ : ℤ) * wallHeight W.normal m) : (MvPowerSeries ex k)ˣ) :
        MvPowerSeries ex k) := by
  classical
  have ha : PowerSeries.HasSubst (MvPowerSeries.monomial W.normal (1 : k)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_monomial,
        if_neg W.normal_ne_zero'.symm])
  have hunit : IsUnit W.series :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by rw [W.series_constantCoeff]; exact isUnit_one)
  have hmap : Units.map (PowerSeries.substAlgHom (R := k) ha : PowerSeries k →* _) hunit.unit
      = U :=
    Units.ext (by rw [Units.coe_map, hU]; simp [PowerSeries.coe_substAlgHom])
  rw [W.crossing_one, crossingSeries_one_eq_zpow hunit.unit hunit.unit_spec
    W.series_constantCoeff _ hσ, ← hmap, ← map_zpow, Units.coe_map]
  simp [PowerSeries.coe_substAlgHom]

/-- For `v = 1` the wall-crossing automorphism of a wall with function `1 + X` multiplies
`z ^ m` by the power `(1 + z ^ p*(n₀)) ^ (-σ * s)`, where `s` is the height of `m`. -/
theorem Wall.crossing_one_of_series_eq (W : Wall B k) (hW : W.series = 1 + PowerSeries.X)
    {U : (MvPowerSeries ex k)ˣ}
    (hU : (U : MvPowerSeries ex k) = 1 + MvPowerSeries.monomial W.normal 1)
    {σ : SignType} (hσ : σ ≠ 0) (m : ι → ℤ) :
    W.crossing 1 σ m =
      ((U ^ (-(σ : ℤ) * wallHeight W.normal m) : (MvPowerSeries ex k)ˣ) :
        MvPowerSeries ex k) := by
  classical
  have ha : PowerSeries.HasSubst (MvPowerSeries.monomial W.normal (1 : k)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_monomial,
        if_neg W.normal_ne_zero'.symm])
  refine W.crossing_one_eq_zpow ?_ hσ m
  rw [hU, hW, PowerSeries.subst_add ha, PowerSeries.subst_X ha, ← PowerSeries.coe_substAlgHom ha,
    map_one (PowerSeries.substAlgHom (R := k) ha)]

end CrossingOne

end Cluster
