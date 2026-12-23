import Canon.Lemmas.Cluster.Scattering.LineSum
import Canon.Lemmas.Cluster.Scattering.WallProduct

/-!
# Non-negativity of sums over broken lines

Let a ring homomorphism to the integers send the parameter of a scattering diagram to `1` and give
non-negative coefficients to the products of the wall functions at generic points of hyperplanes.
Then it gives a non-negative value to every sum over broken lines: a bend multiplies by a
coefficient of a power of such a product with natural exponent.

## Main statements

* `Cluster.wallFactor_map`;
* `Cluster.ScatteringDiagram.map_lineSum_nonneg`.
-/

open Matrix Finset

namespace Cluster

variable {k : Type*} [CommRing k]

/-- A ring map that sends the parameter to `1` sends a wall factor to a power. -/
theorem wallFactor_map {l : Type*} [CommRing l] (φ : k →+* l) {q : kˣ} (hq : φ q = 1)
    (f : PowerSeries k) (s : ℤ) :
    PowerSeries.map φ (wallFactor q f s) = PowerSeries.map φ f ^ s.natAbs := by
  have hu : Units.map φ.toMonoidHom q = 1 := Units.ext hq
  have hpow : ∀ e : ℤ, φ ((q ^ e : kˣ) : k) = 1 := fun e => by
    change ((Units.map φ.toMonoidHom (q ^ e) : lˣ) : l) = 1
    rw [map_zpow, hu, one_zpow, Units.val_one]
  simp only [wallFactor, map_prod]
  refine (Finset.prod_congr rfl fun j _ => ?_).trans
    ((Finset.prod_const _).trans (by rw [Finset.card_range]))
  ext i
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_rescale, map_mul, map_pow,
    hpow, one_pow, one_mul]

/-- The coefficients of a power of a series with non-negative coefficients up to a degree are
non-negative up to that degree. -/
theorem coeff_pow_nonneg {f : PowerSeries ℤ} {J : ℕ}
    (hf : ∀ j ≤ J, 0 ≤ PowerSeries.coeff j f) (e : ℕ) :
    ∀ j ≤ J, 0 ≤ PowerSeries.coeff j (f ^ e) := by
  induction e with
  | zero => intro j _; rw [pow_zero, PowerSeries.coeff_one]; split_ifs <;> norm_num
  | succ e ih =>
    intro j hj
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_nonneg fun p hp => mul_nonneg (ih _ ?_) (hf _ ?_) <;>
      · have := mem_antidiagonal.1 hp
        omega

namespace ScatteringDiagram

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}

/-- Sums over broken lines have non-negative values where the wall functions at generic points
have non-negative values. -/
theorem map_lineSum_nonneg (hB : ∀ i j : ex, B i j = -B j i) (𝔇 : ScatteringDiagram B k)
    (φ : k →+* ℤ) {q : kˣ} (hq : φ q = 1)
    (hwall : ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ x : ι → ℝ,
      IsGenericOn (wallNormal n) x → ∀ N j : ℕ, j * n.degree ≤ N →
        0 ≤ φ (PowerSeries.coeff j (𝔇.wallProductAt N x)))
    (m₀ : ι → ℤ) :
    ∀ (ν : ex →₀ ℕ) (y : ι → ℝ), IsArrivalPoint y (m₀ + wallExponent B ν) →
      0 ≤ φ (𝔇.lineSum q m₀ y ν) := by
  intro ν
  induction hN : ν.degree using Nat.strong_induction_on generalizing ν with
  | _ N ih =>
    subst hN
    intro y hy
    rw [lineSum, map_add, map_sum]
    refine add_nonneg (by split_ifs <;> simp) (Finset.sum_nonneg fun p _ => ?_)
    obtain ⟨⟨n, j⟩, hp⟩ := p
    dsimp only
    split_ifs with hc
    swap; · simp
    obtain ⟨hh, -⟩ := hc
    obtain ⟨hj, hn, hle⟩ := mem_bendDegrees.1 hp
    set r := m₀ + wallExponent B ν with hr
    set x := bendPoint y r n with hx
    have hx0 : intPairing (wallNormal n) x = 0 := by
      rw [hx, bendPoint, intPairing_add_right, intPairing_smul_right, intPairing_intCast,
        dotProduct_comm]
      change intPairing (wallNormal n) y + _ * ((wallHeight n r : ℤ) : ℝ) = 0
      rw [div_mul_cancel₀ _ (Int.cast_ne_zero.2 hh)]
      ring
    obtain ⟨a, ha, hna⟩ := hy
    have hgen : IsGenericOn (wallNormal n) x :=
      ha.add_smul hna (wallNormal_ne_zero fun h0 => (degree_pos_of_gcd_eq_one hn).ne' (by rw [h0, map_zero])) hx0
    have hheight : wallHeight n (m₀ + wallExponent B (ν - j • n)) = wallHeight n r := by
      rw [hr]
      conv_rhs => rw [← tsub_add_cancel_of_le hle, wallExponent_add, ← add_assoc,
        wallHeight_add_nsmul hB]
    have hy' : IsArrivalPoint x (m₀ + wallExponent B (ν - j • n)) := by
      refine IsArrivalPoint.add_smul (e := r) ⟨a, ha, hna⟩ hx0 ?_
      rw [dotProduct_comm]
      exact (hheight ▸ hh : wallHeight n (m₀ + wallExponent B (ν - j • n)) ≠ 0)
    rw [map_mul]
    refine mul_nonneg (ih _ (degree_sub_lt_of_mem_bendDegrees hp) _ rfl x hy') ?_
    have hq' : ∀ e : ℤ, φ ((q ^ e : kˣ) : k) = 1 := fun e => by
      change ((Units.map φ.toMonoidHom (q ^ e) : ℤˣ) : ℤ) = 1
      rw [map_zpow, show Units.map φ.toMonoidHom q = 1 from Units.ext hq, one_zpow, Units.val_one]
    rw [bendCoeff_eq_wallProductAt, map_mul, hq', one_mul, ← PowerSeries.coeff_map,
      wallFactor_map φ hq]
    refine coeff_pow_nonneg (J := j) (fun i hi => ?_) _ j le_rfl
    rw [PowerSeries.coeff_map]
    exact hwall n hn x hgen _ i (Nat.mul_le_mul_right _ hi)

end ScatteringDiagram

end Cluster
