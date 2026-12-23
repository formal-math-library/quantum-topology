/-
Vassiliev invariants of order at most three separate the torus knots.
-/
import Canon.Knot.FiniteType.Separation.Proofs.JonesConsequences
import Canon.Knot.Torus.Witnesses.Isotopies
import Canon.Knot.Torus.Witnesses.Mirror
import Canon.Lemmas.ColoredJones.TorusKnotLimit
import Canon.Lemmas.Knot.HomCountLimit
import Canon.Lemmas.Vassiliev.JonesSeries

/-!
# Vassiliev invariants and torus knots

The Jones polynomial `V` of the torus knot `T(p, q)` satisfies
`(1 - t²) V = t ^ ((p - 1) (q - 1) / 2) (1 - t ^ (p + 1) - t ^ (q + 1) + t ^ (p + q))`, for all
coprime integers `p` and `q`.  Its expansion at `t = e ^ h` begins with
`1 - (p² - 1) (q² - 1) h² / 8 - p q (p² - 1) (q² - 1) h³ / 24`, and the coefficients of `h²` and
`h³` are Vassiliev invariants of order two and three.  They determine the torus knot, so that
Vassiliev's conjecture holds among the torus knots.  This is a partial result, not a proof of the
conjecture.

* `ConjectureProofs.Separation.exists_isDiagramOfSphere_one_sub_mul_jones_torusKnot`: the Jones
  polynomial of a torus knot.
* `ConjectureProofs.Separation.isotopic_of_forall_isVassilievOfOrderLE_three_of_torusKnot`:
  torus knots with the same Vassiliev invariants of order at most three are isotopic.
-/

open scoped Manifold
open Metric

namespace ConjectureProofs.Separation

open Knot Diagram LinkPoly LaurentPolynomial ColoredJones Braid

/- The links of `ℝ³` in the statements carry the charts of a normed space on itself. -/
attribute [local instance 2000] chartedSpaceSelf

variable {K₁ K₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The Jones polynomial of a braid word whose closure is a torus knot `T(a, b)` with
`a, b ≥ 2`, in the variable `T` with `t = T⁴`: the formula of Rosso and Jones for the
two-dimensional representation. -/
theorem one_sub_mul_normalized_two_of_two_le {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : Int.gcd (a : ℤ) (b : ℤ) = 1) {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.toSphere.IsotopicB (torusKnot a b h)) {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (hw : IsClosure (BraidGroup.mk m (FreeGroup.mk w)) K) :
    (1 - T 8) * normalized 2 m w =
      T (2 * ((a - 1) * (b - 1))) *
        (1 - T (4 * (a + 1)) - T (4 * (b + 1)) + T (4 * (a + b)) : ℤ[T;T⁻¹]) := by
  obtain ⟨K₀, hK₀, hsph⟩ := exists_isClosure_torusBraid b a hb (by omega) h
  have hiso : K.IsotopicB K₀ := Link.isotopic_toSphere_iff.1 (hsph ▸ hK)
  obtain ⟨g, hg⟩ := BraidGroup.mk_surjective b (torusBraid b a)
  obtain ⟨w₀, rfl⟩ : ∃ w₀, FreeGroup.mk w₀ = g := Quot.exists_rep g
  have hab : Nat.Coprime a b := by simpa [Int.gcd_natCast_natCast] using h
  rw [normalized_eq_of_isClosure_of_isotopic hiso w w₀ hw (hg ▸ hK₀)]
  have key := unnormalized_torusBraid 2 b hb a (Nat.isCoprime_iff_coprime.2 hab.symm) w₀ hg
  rw [unnormalized_of_ne_zero 2 (by omega), Finset.sum_range_succ, Finset.sum_range_one] at key
  have hq : ∀ n : ℤ, (T 2 - T (-2)) * QuantumGroup.qInt v n = T (2 * n) - T (-(2 * n)) := by
    intro n
    have h := QuantumGroup.sub_inv_mul_qInt v n
    rw [val_v_zpow, val_v_zpow, mul_neg] at h
    exact h
  -- the three quantum integers of the formula
  have h2 := hq (2 : ℕ)
  have h3 := hq (b * (2 * ((0 : ℕ) : ℤ) - (((2 : ℕ) : ℤ) - 1)) + 1)
  have h4 := hq (b * (2 * ((1 : ℕ) : ℤ) - (((2 : ℕ) : ℤ) - 1)) + 1)
  generalize QuantumGroup.qInt v (2 : ℕ) = q2 at *
  generalize QuantumGroup.qInt v (b * (2 * ((0 : ℕ) : ℤ) - (((2 : ℕ) : ℤ) - 1)) + 1) = q3 at *
  generalize QuantumGroup.qInt v (b * (2 * ((1 : ℕ) : ℤ) - (((2 : ℕ) : ℤ) - 1)) + 1) = q4 at *
  generalize normalized 2 b w₀ = V at *
  have e1 : (1 - T 8 : ℤ[T;T⁻¹]) = -T 4 * (T (2 * ((2 : ℕ) : ℤ)) - T (-(2 * ((2 : ℕ) : ℤ)))) := by
    rw [mul_sub, neg_mul, neg_mul, ← T_add, ← T_add]
    norm_num
    ring
  have e2 : (1 - T 8 : ℤ[T;T⁻¹]) * V = -T 4 * ((T 2 - T (-2)) * (q2 * V)) := by
    rw [e1, ← h2]
    ring
  have e3 : ∀ x y z : ℤ[T;T⁻¹], -T 4 * ((T 2 - T (-2)) * (x * (y * q3 + z * q4))) =
      -T 4 * x * (y * ((T 2 - T (-2)) * q3) + z * ((T 2 - T (-2)) * q4)) := fun _ _ _ => by ring
  rw [e2, key, e3, h3, h4]
  simp only [mul_sub, mul_add, neg_mul, ← T_add, mul_one]
  push_cast
  ring_nf

/-- The formula for the Jones polynomial of a braid word passes from the closures of the mirror
image of a knot, with the integers `a` and `b`, to the closures of the knot, with `a` and `-b`. -/
theorem one_sub_mul_normalized_two_of_mirror {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (a b : ℤ)
    (hab : ∀ {m : ℕ} (w : List (Fin (m - 1) × Bool)),
      IsClosure (BraidGroup.mk m (FreeGroup.mk w)) K.mirror →
      (1 - T 8) * normalized 2 m w =
        T (2 * ((a - 1) * (b - 1))) *
          (1 - T (4 * (a + 1)) - T (4 * (b + 1)) + T (4 * (a + b)) : ℤ[T;T⁻¹]))
    {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (hw : IsClosure (BraidGroup.mk m (FreeGroup.mk w)) K) :
    (1 - T 8) * normalized 2 m w =
      T (2 * ((a - 1) * (-b - 1))) *
        (1 - T (4 * (a + 1)) - T (4 * (-b + 1)) + T (4 * (a + -b)) : ℤ[T;T⁻¹]) := by
  obtain ⟨w₂, L₂, heq, hL₂, hiso⟩ := hw
  have hm : 1 ≤ m := by
    obtain ⟨f, -⟩ := hL₂
    exact (f 0).pos
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h1 := hab (w₂.map fun x => (x.1, !x.2)) ⟨_, L₂.mirror, rfl, hL₂.mirror, hiso.mirror⟩
  rw [normalized_mirror, normalized_congr 2 (m + 1) heq] at h1
  have h2 := congrArg invert h1
  simp only [map_mul, map_sub, map_add, map_one, invert_T] at h2
  rw [show invert (invert (normalized 2 (m + 1) w)) = normalized 2 (m + 1) w from
    involutive_invert _] at h2
  have e : (1 - T 8 : ℤ[T;T⁻¹]) = -T 8 * (1 - T (-8)) := by
    rw [mul_sub, neg_mul, neg_mul, ← T_add]
    norm_num
    ring
  rw [e, mul_assoc, h2]
  simp only [mul_sub, mul_add, neg_mul, ← T_add, mul_one]
  ring_nf

/-- The Jones polynomial of a braid word whose closure is a torus knot `T(p, q)`, for all
coprime integers `p` and `q`, in the variable `T` with `t = T⁴`. -/
theorem one_sub_mul_normalized_two_torusKnot (p q : ℤ) (h : Int.gcd p q = 1)
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.toSphere.IsotopicB (torusKnot p q h))
    {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (hw : IsClosure (BraidGroup.mk m (FreeGroup.mk w)) K) :
    (1 - T 8) * normalized 2 m w =
      T (2 * ((p - 1) * (q - 1))) *
        (1 - T (4 * (p + 1)) - T (4 * (q + 1)) + T (4 * (p + q)) : ℤ[T;T⁻¹]) := by
  by_cases hd : p ∣ q ∨ q ∣ p
  · -- the unknots
    have hu := Link.isotopic_toSphere_iff.1 (hK.trans (torusKnot_isotopic_unknot_of_dvd p q h hd))
    rw [normalized_eq_of_isClosure_of_isotopic hu w [] hw isClosure_mk_nil_unknot,
      normalized_one_nil 2 one_le_two]
    have hpq : (p = 1 ∨ p = -1) ∨ (q = 1 ∨ q = -1) := by
      have h1 : p ∣ ((Int.gcd p q : ℕ) : ℤ) ∨ q ∣ ((Int.gcd p q : ℕ) : ℤ) :=
        hd.imp (fun hd => Int.dvd_coe_gcd dvd_rfl hd) fun hd => Int.dvd_coe_gcd hd dvd_rfl
      rw [h, Nat.cast_one] at h1
      exact h1.imp (fun h1 => Int.isUnit_iff.1 (isUnit_of_dvd_one h1))
        fun h1 => Int.isUnit_iff.1 (isUnit_of_dvd_one h1)
    rcases hpq with (rfl | rfl) | (rfl | rfl) <;>
    · simp only [mul_sub, mul_add, ← T_add, mul_one]
      ring_nf
      rw [T_zero]
      ring
  · obtain ⟨a, rfl | rfl⟩ := Int.eq_nat_or_neg p <;>
      obtain ⟨b, rfl | rfl⟩ := Int.eq_nat_or_neg q
    all_goals
      have ha : 2 ≤ a := by
        by_contra hlt
        obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
        · exact hd (Or.inr (by simp))
        · exact hd (Or.inl (by simp))
      have hb : 2 ≤ b := by
        by_contra hlt
        obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
        · exact hd (Or.inl (by simp))
        · exact hd (Or.inr (by simp))
      have h0 : Int.gcd (a : ℤ) (b : ℤ) = 1 := by simpa using h
    · exact one_sub_mul_normalized_two_of_two_le ha hb h0 hK w hw
    · refine one_sub_mul_normalized_two_of_mirror a b (fun w' hw' => ?_) w hw
      have hm := mirror_toSphere_isotopic_torusKnot_neg a (-b) h (by simpa using h0) K hK
      have e : torusKnot (a : ℤ) (- -(b : ℤ)) (by simpa using h0) = torusKnot a b h0 := by
        congr 1
        exact neg_neg _
      rw [e] at hm
      exact one_sub_mul_normalized_two_of_two_le ha hb h0 hm w' hw'
    · rw [one_sub_mul_normalized_two_of_mirror b a (fun w' hw' => ?_) w hw]
      · ring_nf
      · have hm := mirror_toSphere_isotopic_torusKnot_neg (-a) b h (by simpa using h0) K hK
        rw [torusKnot_neg_neg a b h0] at hm
        rw [one_sub_mul_normalized_two_of_two_le ha hb h0
          (hm.trans (torusKnot_isotopic_reverse a b h0).symm) w' hw']
        ring_nf
    · rw [torusKnot_neg_neg a b h0] at hK
      rw [one_sub_mul_normalized_two_of_two_le ha hb h0
        (hK.trans (torusKnot_isotopic_reverse a b h0).symm) w hw]
      simp only [mul_sub, mul_add, ← T_add, mul_one]
      ring_nf

/-- **The Jones polynomial of a torus knot.**  A knot of the 3-sphere that is isotopic to
`T(p, q)` has a diagram whose Jones polynomial `V` satisfies
`(1 - t²) V = t ^ ((p - 1) (q - 1) / 2) (1 - t ^ (p + 1) - t ^ (q + 1) + t ^ (p + q))`; the
variable `T` of the Laurent polynomials stands for `t ^ (1 / 2)`. -/
theorem exists_isDiagramOfSphere_one_sub_mul_jones_torusKnot (p q : ℤ) (h : Int.gcd p q = 1)
    (hK : K₁.IsotopicB (torusKnot p q h)) :
    ∃ (P : PD) (o : P.Orientation), P.IsDiagramOfSphere o K₁ ∧
      (1 - T 4) * jones P o = T ((p - 1) * (q - 1)) *
        (1 - T (2 * (p + 1)) - T (2 * (q + 1)) + T (2 * (p + q)) : ℤ[T;T⁻¹]) := by
  obtain ⟨K₀, hK₀⟩ := Link.exists_isotopic_toSphere K₁
  obtain ⟨m, w, hw⟩ := exists_isClosure_mk K₀
  refine ⟨_, _, ⟨K₀, hK₀, (PD.exists_isDiagramOf_link K₀).choose_spec.choose_spec⟩, ?_⟩
  have h1 := Link.expExpansion_jonesPolynomial_of_isClosure hw 2
  rw [div_self two_ne_zero] at h1
  refine expExpansion_injective (c := 2) two_ne_zero ?_
  have h2 := congrArg (expExpansion 1)
    (one_sub_mul_normalized_two_torusKnot p q h (hK₀.symm.trans hK) w hw)
  have hT : ∀ k l : ℤ, l = 2 * k → expExpansion 2 (T k) = expExpansion 1 (T l) := by
    rintro k _ rfl
    rw [expExpansion_T_eq_expUnit, expExpansion_T_eq_expUnit]
    push_cast
    ring_nf
  rw [map_mul, map_mul] at h2 ⊢
  change _ * expExpansion 2 K₀.jonesPolynomial = _
  rw [h1]
  simp only [map_sub, map_add, map_one] at h2 ⊢
  rw [hT 4 8 rfl, h2, hT _ (2 * ((p - 1) * (q - 1))) rfl, hT _ (4 * (p + 1)) (by ring),
    hT _ (4 * (q + 1)) (by ring), hT _ (4 * (p + q)) (by ring)]

/-- The coefficients of `h²` and `h³` in the expansion at `t = e ^ h` of the Jones polynomial of
the torus knot `T(p, q)`. -/
theorem coeff_expExpansion_of_one_sub_mul_eq {V : ℤ[T;T⁻¹]} {p q : ℤ}
    (hV : (1 - T 4) * V = T ((p - 1) * (q - 1)) *
      (1 - T (2 * (p + 1)) - T (2 * (q + 1)) + T (2 * (p + q)))) :
    PowerSeries.coeff 2 (expExpansion (1 / 2) V) = -((p ^ 2 - 1) * (q ^ 2 - 1)) / 8 ∧
      PowerSeries.coeff 3 (expExpansion (1 / 2) V) =
        -(p * q * ((p ^ 2 - 1) * (q ^ 2 - 1))) / 24 := by
  have e : T ((p - 1) * (q - 1)) *
      (1 - T (2 * (p + 1)) - T (2 * (q + 1)) + T (2 * (p + q)) : ℤ[T;T⁻¹]) =
      T ((p - 1) * (q - 1)) - T ((p - 1) * (q - 1) + 2 * (p + 1)) -
        T ((p - 1) * (q - 1) + 2 * (q + 1)) + T ((p - 1) * (q - 1) + 2 * (p + q)) := by
    simp only [mul_sub, mul_add, ← T_add, mul_one]
  rw [e] at hV
  have h := congrArg (expExpansion (1 / 2)) hV
  simp only [map_mul, map_sub, map_add, map_one, expExpansion_T_eq_expUnit] at h
  generalize expExpansion (1 / 2) V = J at *
  have h1 := congrArg (PowerSeries.coeff 1) h
  have h2 := congrArg (PowerSeries.coeff 2) h
  have h3 := congrArg (PowerSeries.coeff 3) h
  have h4 := congrArg (PowerSeries.coeff 4) h
  simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, PowerSeries.coeff_coe_expUnit, PowerSeries.coeff_one,
    Nat.factorial] at h1 h2 h3 h4
  have j0 : PowerSeries.constantCoeff J = 1 := by linear_combination (-1 / 2) * h1
  have j1 : PowerSeries.coeff 1 J = 0 := by linear_combination (-1 / 2) * h2 - j0
  have j2 : PowerSeries.coeff 2 J = -(((p : ℚ) ^ 2 - 1) * (q ^ 2 - 1)) / 8 := by
    linear_combination (-1 / 2) * h3 - j1 - 2 / 3 * j0
  exact ⟨j2, by linear_combination (-1 / 2) * h4 - j2 - 2 / 3 * j1 - 1 / 3 * j0⟩

/-- The integers `(p² - 1) (q² - 1)` and `p q (p² - 1) (q² - 1)` determine the torus knot
`T(p, q)`. -/
theorem torusKnot_isotopic_of_eq {p q p' q' : ℤ} (h : Int.gcd p q = 1) (h' : Int.gcd p' q' = 1)
    (h2 : (p ^ 2 - 1) * (q ^ 2 - 1) = (p' ^ 2 - 1) * (q' ^ 2 - 1))
    (h3 : p * q * ((p ^ 2 - 1) * (q ^ 2 - 1)) = p' * q' * ((p' ^ 2 - 1) * (q' ^ 2 - 1))) :
    (torusKnot p q h).IsotopicB (torusKnot p' q' h') := by
  have hu : ∀ a b : ℤ, (a ^ 2 - 1) * (b ^ 2 - 1) = 0 → a ∣ b ∨ b ∣ a := by
    intro a b hab
    rcases mul_eq_zero.1 hab with hab | hab
    · exact Or.inl (Int.isUnit_iff.2 (sq_eq_one_iff.1 (sub_eq_zero.1 hab))).dvd
    · exact Or.inr (Int.isUnit_iff.2 (sq_eq_one_iff.1 (sub_eq_zero.1 hab))).dvd
  by_cases h0 : (p ^ 2 - 1) * (q ^ 2 - 1) = 0
  · exact (torusKnot_isotopic_unknot_of_dvd p q h (hu p q h0)).trans
      (torusKnot_isotopic_unknot_of_dvd p' q' h' (hu p' q' (h2 ▸ h0))).symm
  · have g : p' * q' = p * q := by
      rw [← h2] at h3
      exact (mul_right_cancel₀ h0 h3).symm
    have hs : (p' + q' - (p + q)) * (p' + q' + (p + q)) = 0 := by
      linear_combination h2 + (p' * q' + p * q + 2) * g
    have hd : (p' - q' - (p - q)) * (p' - q' + (p - q)) = 0 := by
      linear_combination h2 + (p' * q' + p * q - 2) * g
    rcases mul_eq_zero.1 hs with hs | hs <;> rcases mul_eq_zero.1 hd with hd | hd
    · obtain ⟨rfl, rfl⟩ : p' = p ∧ q' = q := ⟨by omega, by omega⟩
      exact Link.IsotopicB.refl _
    · obtain ⟨rfl, rfl⟩ : p' = q ∧ q' = p := ⟨by omega, by omega⟩
      exact torusKnot_isotopic_swap _ _ _ _
    · obtain ⟨rfl, rfl⟩ : p' = -q ∧ q' = -p := ⟨by omega, by omega⟩
      have hqp : Int.gcd q p = 1 := by rwa [Int.gcd_comm]
      rw [torusKnot_neg_neg q p hqp]
      exact (torusKnot_isotopic_swap p q h hqp).trans (torusKnot_isotopic_reverse q p hqp)
    · obtain ⟨rfl, rfl⟩ : p' = -p ∧ q' = -q := ⟨by omega, by omega⟩
      rw [torusKnot_neg_neg p q h]
      exact torusKnot_isotopic_reverse p q h

/-- **Vassiliev invariants of order at most three separate the torus knots.**  Two knots of the
3-sphere that are isotopic to torus knots and have the same rational Vassiliev invariants of order
at most three are isotopic. -/
theorem isotopic_of_forall_isVassilievOfOrderLE_three_of_torusKnot {p q p' q' : ℤ}
    (hpq : Int.gcd p q = 1) (hpq' : Int.gcd p' q' = 1) (h₁ : K₁.IsotopicB (torusKnot p q hpq))
    (h₂ : K₂.IsotopicB (torusKnot p' q' hpq'))
    (h : ∀ v : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → ℚ,
      Link.IsVassilievOfOrderLE 3 v → v K₁ = v K₂) : K₁.IsotopicB K₂ := by
  obtain ⟨P₁, o₁, hP₁, hV₁⟩ := exists_isDiagramOfSphere_one_sub_mul_jones_torusKnot p q hpq h₁
  obtain ⟨P₂, o₂, hP₂, hV₂⟩ := exists_isDiagramOfSphere_one_sub_mul_jones_torusKnot p' q' hpq' h₂
  obtain ⟨v₂, hv₂, hval₂⟩ := exists_isVassilievOfOrderLE_coeff_jones_sphere 2
  obtain ⟨v₃, hv₃, hval₃⟩ := exists_isVassilievOfOrderLE_coeff_jones_sphere 3
  have e2 := h v₂ (hv₂.mono (by norm_num))
  have e3 := h v₃ hv₃
  rw [hval₂ K₁ P₁ o₁ hP₁, hval₂ K₂ P₂ o₂ hP₂, (coeff_expExpansion_of_one_sub_mul_eq hV₁).1,
    (coeff_expExpansion_of_one_sub_mul_eq hV₂).1] at e2
  rw [hval₃ K₁ P₁ o₁ hP₁, hval₃ K₂ P₂ o₂ hP₂, (coeff_expExpansion_of_one_sub_mul_eq hV₁).2,
    (coeff_expExpansion_of_one_sub_mul_eq hV₂).2] at e3
  refine (h₁.trans (torusKnot_isotopic_of_eq hpq hpq' ?_ ?_)).trans h₂.symm
  · have : (((p ^ 2 - 1) * (q ^ 2 - 1) : ℤ) : ℚ) = ((p' ^ 2 - 1) * (q' ^ 2 - 1) : ℤ) := by
      push_cast
      linear_combination -8 * e2
    exact_mod_cast this
  · have : ((p * q * ((p ^ 2 - 1) * (q ^ 2 - 1)) : ℤ) : ℚ) =
        (p' * q' * ((p' ^ 2 - 1) * (q' ^ 2 - 1)) : ℤ) := by
      push_cast
      linear_combination -24 * e3
    exact_mod_cast this

end ConjectureProofs.Separation
