/-
The zeroth limit of a centred state sum.
-/
import Canon.Lemmas.ColoredJones.Tail.CentredStability

/-!
# The zeroth limit of a centred state sum

When the weight of every centred state is at least its load at every crossing, the centred state
sums `∑_{loads ≤ n} ± X ^ ω * ∏ (q)_{n - u e} / (q)_{u e} * ∏ 1 / (q)_{n - load}` agree modulo
`X ^ (n + 1)` with `(q)_∞ ^ c` times the sum over all states of `± X ^ ω / ∏ (q)_{u e}`, where `c`
is the number of crossings (`exists_zeroLimit`).
-/

open Finset PowerSeries

namespace ColoredJones.Tail.Centred

variable {V : Type*} [Fintype V] {succ : Equiv.Perm (V × Fin 2)}

/-- The product of the `q`-factors of a state, as a power series. -/
noncomputable def weightPowerSeries (n : ℕ) (u : V × Fin 2 → ℕ) : PowerSeries ℤ :=
  (∏ e, qPochhammerSelf X (n - u e) * invOfUnit (qPochhammerSelf X (u e)) 1) *
    ∏ v, invOfUnit (qPochhammerSelf X (n - load u v)) 1

/-- The product of the `q`-factors as a Laurent series. -/
theorem ofPowerSeries_weightPowerSeries (n : ℕ) (u : V × Fin 2 → ℕ) :
    HahnSeries.ofPowerSeries ℤ ℤ (weightPowerSeries n u) = weightSeries n u := by
  simp [weightPowerSeries, weightSeries, qp, qpInv, map_mul, map_prod]

/-- A product changes by a multiple of `d` when each factor does. -/
theorem dvd_prod_sub_prod {R α : Type*} [CommRing R] (s : Finset α) {f g : α → R} {d : R}
    (h : ∀ a ∈ s, d ∣ f a - g a) : d ∣ ∏ a ∈ s, f a - ∏ a ∈ s, g a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, show f a * ∏ x ∈ s, f x - g a * ∏ x ∈ s, g x
      = (f a - g a) * ∏ x ∈ s, f x + g a * (∏ x ∈ s, f x - ∏ x ∈ s, g x) by ring]
    exact dvd_add ((h a (Finset.mem_insert_self a s)).mul_right _)
      ((ih fun b hb => h b (Finset.mem_insert_of_mem hb)).mul_left _)

variable {ω : (V × Fin 2 → ℕ) → ℤ} {Q : PowerSeries ℤ}

/-- The factors of a state with loads at most `L` agree with their limits modulo
`X ^ (n + 1 - L)`. -/
theorem dvd_weightPowerSeries_sub (hQ : ∀ a, X ^ (a + 1) ∣ Q - qPochhammerSelf X a)
    {n L : ℕ} {u : V × Fin 2 → ℕ} (hL : ∀ v, load u v ≤ L) :
    X ^ (n + 1 - L) ∣ weightPowerSeries n u -
      Q ^ Fintype.card V * ∏ e, invOfUnit (qPochhammerSelf X (u e)) 1 := by
  have hP1 : ∀ a, constantCoeff (qPochhammerSelf (X : PowerSeries ℤ) a) = 1 := fun a => by
    rw [qPochhammerSelf, map_prod]
    exact prod_eq_one fun i hi => by
      have hi' : i ≠ 0 := by have := (mem_Icc.1 hi).1; omega
      simp [hi']
  have hQ1 : constantCoeff Q = 1 := by
    obtain ⟨g, hg⟩ := hQ 0
    have := congrArg constantCoeff hg
    simp [hP1] at this
    linarith
  set Q' := invOfUnit Q 1
  have hQQ : Q * Q' = 1 := mul_invOfUnit Q 1 (by simp [hQ1])
  have hu : ∀ e, u e ≤ L := fun e => by have := load_eq u e; have := hL e.1; omega
  have hp : ∀ e, X ^ (n + 1 - L) ∣ qPochhammerSelf X (n - u e) *
      invOfUnit (qPochhammerSelf X (u e)) 1 - Q * invOfUnit (qPochhammerSelf X (u e)) 1 := by
    intro e
    rw [← sub_mul, ← dvd_neg, ← neg_mul, neg_sub]
    exact ((pow_dvd_pow X (by have := hu e; omega)).trans (hQ (n - u e))).mul_right _
  have hv : ∀ v, X ^ (n + 1 - L) ∣ invOfUnit (qPochhammerSelf X (n - load u v)) 1 - Q' := by
    intro v
    set P := qPochhammerSelf (X : PowerSeries ℤ) (n - load u v)
    have hPP : P * invOfUnit P 1 = 1 := mul_invOfUnit P 1 (by simp [P, hP1])
    have e : invOfUnit P 1 - Q' = invOfUnit P 1 * Q' * (Q - P) := by
      linear_combination (-invOfUnit P 1) * hQQ + Q' * hPP
    rw [e]
    exact ((pow_dvd_pow X (by have := hL v; omega)).trans (hQ _)).mul_left _
  have h1 := dvd_prod_sub_prod Finset.univ fun e _ => hp e
  have h2 := dvd_prod_sub_prod Finset.univ fun v _ => hv v
  have hc : Q ^ Fintype.card V * ∏ e, invOfUnit (qPochhammerSelf X (u e)) 1 =
      (∏ e, Q * invOfUnit (qPochhammerSelf X (u e)) 1) * ∏ _v : V, Q' := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_univ,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, mul_comm (Fintype.card V) 2, two_mul,
      pow_add]
    have := congrArg (· ^ Fintype.card V) hQQ
    simp only [mul_pow, one_pow] at this
    linear_combination (-(Q ^ Fintype.card V * ∏ e, invOfUnit (qPochhammerSelf X (u e)) 1)) * this
  rw [hc, weightPowerSeries]
  set a := ∏ e, qPochhammerSelf (X : PowerSeries ℤ) (n - u e) * invOfUnit (qPochhammerSelf X (u e)) 1
  set b := ∏ v, invOfUnit (qPochhammerSelf (X : PowerSeries ℤ) (n - load u v)) 1
  set a' := ∏ e, Q * invOfUnit (qPochhammerSelf (X : PowerSeries ℤ) (u e)) 1
  rw [show a * b - a' * ∏ _v : V, Q' = (a - a') * b + a' * (b - ∏ _v : V, Q') by ring]
  exact dvd_add (h1.mul_right _) (h2.mul_left _)

/-- The term of a state in the zeroth limit. -/
noncomputable def limitTerm (sgn : (V × Fin 2 → ℕ) → ℤ) (ω : (V × Fin 2 → ℕ) → ℤ)
    (u : V × Fin 2 → ℕ) : PowerSeries ℤ :=
  PowerSeries.C (sgn u) * (X ^ (ω u).toNat * ∏ e, invOfUnit (qPochhammerSelf X (u e)) 1)

/-- **The zeroth limit.** There is a series `S`, each coefficient of which is a finite sum over
states, with the centred sums congruent to `Q ^ c * S` modulo `X ^ (n + 1)`. -/
theorem exists_zeroLimit (hQ : ∀ a, X ^ (a + 1) ∣ Q - qPochhammerSelf X a)
    (sgn : (V × Fin 2 → ℕ) → ℤ) (hpos : ∀ u, IsState succ u → ∀ v, (load u v : ℤ) ≤ ω u) :
    ∃ S : PowerSeries ℤ,
      (∀ d n, d ≤ n → coeff d S = ∑ u ∈ box succ n, coeff d (limitTerm sgn ω u)) ∧
      ∀ n, X ^ (n + 1) ∣ (∑ u ∈ box succ n,
        PowerSeries.C (sgn u) * (X ^ (ω u).toNat * weightPowerSeries n u)) -
          Q ^ Fintype.card V * S := by
  have hvan : ∀ d u, IsState succ u → (∃ v, d < load u v) → coeff d (limitTerm sgn ω u) = 0 := by
    rintro d u hu ⟨v, hv⟩
    have := hpos u hu v
    have hlt : d < (ω u).toNat := by omega
    rw [limitTerm, coeff_C_mul, coeff_X_pow_mul', if_neg (by omega), mul_zero]
  have hstab : ∀ d n, d ≤ n → ∑ u ∈ box succ n, coeff d (limitTerm sgn ω u) =
      ∑ u ∈ box succ d, coeff d (limitTerm sgn ω u) := fun d n hdn => by
    refine (Finset.sum_subset (fun u hu => ?_) fun u hu hu' => ?_).symm
    · obtain ⟨h1, h2⟩ := mem_box.1 hu
      exact mem_box.2 ⟨h1, fun v => (h2 v).trans hdn⟩
    · obtain ⟨h1, -⟩ := mem_box.1 hu
      refine hvan d u h1 ?_
      by_contra h
      push Not at h
      exact hu' (mem_box.2 ⟨h1, h⟩)
  refine ⟨mk fun d => ∑ u ∈ box succ d, coeff d (limitTerm sgn ω u),
    fun d n hdn => by rw [coeff_mk, hstab d n hdn], fun n => ?_⟩
  have hS : X ^ (n + 1) ∣ (∑ u ∈ box succ n, limitTerm sgn ω u) -
      mk fun d => ∑ u ∈ box succ d, coeff d (limitTerm sgn ω u) := by
    rw [X_pow_dvd_iff]
    intro d hd
    rw [map_sub, map_sum, coeff_mk, hstab d n (by omega), sub_self]
  have h1 : X ^ (n + 1) ∣ ∑ u ∈ box succ n, (PowerSeries.C (sgn u) *
      (X ^ (ω u).toNat * weightPowerSeries n u) - Q ^ Fintype.card V * limitTerm sgn ω u) := by
    refine Finset.dvd_sum fun u hu => ?_
    obtain ⟨hus, -⟩ := mem_box.1 hu
    have hle : ∀ v, load u v ≤ (ω u).toNat := fun v => by have := hpos u hus v; omega
    rw [limitTerm, show PowerSeries.C (sgn u) * (X ^ (ω u).toNat * weightPowerSeries n u) -
        Q ^ Fintype.card V * (PowerSeries.C (sgn u) *
          (X ^ (ω u).toNat * ∏ e, invOfUnit (qPochhammerSelf X (u e)) 1)) =
        PowerSeries.C (sgn u) * (X ^ (ω u).toNat * (weightPowerSeries n u -
          Q ^ Fintype.card V * ∏ e, invOfUnit (qPochhammerSelf X (u e)) 1)) by ring]
    refine Dvd.dvd.mul_left ?_ _
    refine (pow_dvd_pow X (show n + 1 ≤ (ω u).toNat + (n + 1 - (ω u).toNat) by omega)).trans ?_
    rw [pow_add]
    exact mul_dvd_mul_left _ (dvd_weightPowerSeries_sub hQ hle)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
  have h2 := h1.add (hS.mul_left (Q ^ Fintype.card V))
  rwa [mul_sub, sub_add_sub_cancel] at h2

end ColoredJones.Tail.Centred
