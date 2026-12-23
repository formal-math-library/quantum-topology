import Canon.Algebra.Vertex.Orbifold.CEqualsOne
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

open Complex

namespace FreeBoson

/-- Unfolding of the momentum-winding map.
Catalogue: qt-not-notation-z-n-for-su-2-g-orbifold-partition-functions. -/
private lemma mw' (R : ℝ) (nm : ℤ × ℤ) :
    momentumWinding R nm = (nm.1 / R + nm.2 * R / 2, nm.1 / R - nm.2 * R / 2) := rfl

/-- T-duality on momenta: `(n, m)` at radius `2/R` has the momenta of `(m, n)` at `R`, with `p̄`
negated.
Catalogue: qt-not-notation-z-n-for-su-2-g-orbifold-partition-functions. -/
private lemma momentumWinding_two_div' (R : ℝ) (hR : R ≠ 0) (n m : ℤ) :
    momentumWinding (2 / R) (n, m) =
      ((momentumWinding R (m, n)).1, -(momentumWinding R (m, n)).2) := by
  simp only [mw', Prod.mk.injEq]
  constructor <;> field_simp <;> ring

/-- `(p, p̄) ∈ Γ_R` gives `(p, -p̄) ∈ Γ_{2/R}`.
Catalogue: qt-not-notation-z-n-for-su-2-g-orbifold-partition-functions. -/
private lemma mem_momentumLattice_two_div' {R : ℝ} (hR : R ≠ 0) {x : ℝ × ℝ}
    (hx : x ∈ momentumLattice R) : (x.1, -x.2) ∈ momentumLattice (2 / R) := by
  obtain ⟨⟨n, m⟩, rfl⟩ := hx
  exact ⟨(m, n), momentumWinding_two_div' R hR m n⟩

/-- T-duality of the gaussian partition function, `Z_{2/R} = Z_R`.
Catalogue: qt-not-notation-z-n-for-su-2-g-orbifold-partition-functions. -/
private lemma partitionFunction_two_div' (R : ℝ) (hR : R ≠ 0) (τ : ℂ) :
    partitionFunction (2 / R) τ = partitionFunction R τ := by
  have h2 : (2 : ℝ) / R ≠ 0 := div_ne_zero two_ne_zero hR
  have hR' : 2 / (2 / R) = R := by field_simp
  let e : momentumLattice R ≃ momentumLattice (2 / R) :=
    { toFun := fun x => ⟨(x.1.1, -x.1.2), mem_momentumLattice_two_div' hR x.2⟩
      invFun := fun x => ⟨(x.1.1, -x.1.2), by
        have h := mem_momentumLattice_two_div' h2 x.2
        rwa [hR'] at h⟩
      left_inv := fun x => Subtype.ext (by simp only [neg_neg])
      right_inv := fun x => Subtype.ext (by simp only [neg_neg]) }
  rw [partitionFunction, partitionFunction, ← e.tsum_eq]
  simp only [e, Equiv.coe_fn_mk, u1Character, ofReal_neg, even_two, Even.neg_pow]

/-- `√2/N = 2/(N√2)`: the special radius is T-dual to `N√2`.
Catalogue: qt-not-notation-z-n-for-su-2-g-orbifold-partition-functions. -/
private lemma specialRadius_eq_two_div (N : ℕ+) :
    specialRadius N = 2 / ((N : ℕ) * Real.sqrt 2) := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hs0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hN : ((N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast N.ne_zero
  rw [specialRadius, div_eq_div_iff hN (mul_ne_zero hN hs0)]
  linear_combination ((N : ℕ) : ℝ) * hs

/-- Table 4 of the source: the purely chiral charges `(p, 0)` of `Z_N` are exactly
`p ∈ N√2 ℤ`, so the weight-`j²` chiral fields beyond the oscillator one occur exactly for `N ∣ j`.
Catalogue: qt-not-notation-z-n-for-su-2-g-orbifold-partition-functions. -/
theorem chiral_mem_momentumLattice_specialRadius_iff (N : ℕ+) (p : ℝ) :
    (p, 0) ∈ momentumLattice (specialRadius N) ↔ ∃ k : ℤ, p = k * (N : ℕ) * Real.sqrt 2 := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hs0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hN : ((N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast N.ne_zero
  have hq : ((N : ℕ) : ℝ) ^ 2 / ((N : ℕ) * Real.sqrt 2) = (N : ℕ) * Real.sqrt 2 / 2 := by
    rw [div_eq_div_iff (mul_ne_zero hN hs0) two_ne_zero]
    linear_combination (-((N : ℕ) : ℝ) ^ 2) * hs
  rw [specialRadius_eq_two_div]
  constructor
  · rintro ⟨⟨n, m⟩, h⟩
    simp only [mw', Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [div_div_eq_mul_div] at h1 h2
    exact ⟨n, by linear_combination -(h1 + h2)⟩
  · rintro ⟨k, rfl⟩
    refine ⟨(k, k * ((N : ℕ) : ℤ) ^ 2), ?_⟩
    simp only [mw', Prod.mk.injEq, div_div_eq_mul_div]
    push_cast
    constructor
    · linear_combination (k : ℝ) * hq
    · linear_combination (-(k : ℝ)) * hq

/-- Table 4, column `Z_2`, row `j = 1`: `Z_2` has no spin-one current `e^{i√2φ}` (multiplicity `1`,
not `3`); the `SU(2)` currents of `Z_1` are broken.
Catalogue: qt-not-notation-z-n-for-su-2-g-orbifold-partition-functions. -/
theorem sqrt_two_not_mem_momentumLattice_specialRadius_two :
    (Real.sqrt 2, 0) ∉ momentumLattice (specialRadius 2) := by
  have hs0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  rw [chiral_mem_momentumLattice_specialRadius_iff]
  rintro ⟨k, hk⟩
  have h2 : ((2 : ℕ+) : ℕ) = 2 := rfl
  rw [h2] at hk
  push_cast at hk
  have h : (2 * (k : ℝ) - 1) * Real.sqrt 2 = 0 := by linear_combination -hk
  rcases mul_eq_zero.1 h with h' | h'
  · have : (2 * k - 1 : ℤ) = 0 := by exact_mod_cast h'
    omega
  · exact hs0 h'

/-- `Z_N` is the gaussian model at `N` times the self-dual radius, `R = N√2`: the `SU(2)/ℤ_N`
orbifold radius, the T-dual of `√2/N`.
Catalogue: qt-not-notation-z-n-for-su-2-g-orbifold-partition-functions. -/
theorem specialPartitionFunction_eq_partitionFunction_mul (N : ℕ+) (τ : ℂ) :
    specialPartitionFunction N τ = partitionFunction ((N : ℕ) * Real.sqrt 2) τ := by
  have hs0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hN : ((N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast N.ne_zero
  rw [specialPartitionFunction, specialRadius_eq_two_div,
    partitionFunction_two_div' _ (mul_ne_zero hN hs0)]

/-- The trivial group, `N = 1`: `Z_1` is the partition function at radius `√2`, the
`SU(2)` point.
Catalogue: qt-not-notation-z-n-for-su-2-g-orbifold-partition-functions. -/
theorem specialPartitionFunction_one (τ : ℂ) :
    specialPartitionFunction 1 τ = partitionFunction (Real.sqrt 2) τ := by
  simp only [specialPartitionFunction, specialRadius, PNat.one_coe, Nat.cast_one, div_one]

/-- The cyclic entry of (6.42): the combination with the single coefficient `a_N = 1` is `Z_N`.
Catalogue: qt-not-notation-z-n-for-su-2-g-orbifold-partition-functions. -/
theorem specialCombination_single_one (N : ℕ+) (τ : ℂ) :
    specialCombination (Finsupp.single N 1) τ = specialPartitionFunction N τ := by
  rw [specialCombination, Finsupp.sum_single_index] <;>
    simp only [ofReal_one, ofReal_zero, one_mul, zero_mul]

/-- The dihedral entry of (6.42): the coefficients `(½ at N, 1 at 2, -½ at 1)` give
`½ Z_N + Z_2 - ½ Z_1`, negative coefficients included (also when `N ∈ {1, 2}`).
Catalogue: qt-not-notation-z-n-for-su-2-g-orbifold-partition-functions. -/
theorem specialCombination_dihedral (N : ℕ+) (τ : ℂ) :
    specialCombination
        (Finsupp.single N (1 / 2) + Finsupp.single 2 1 + Finsupp.single 1 (-1 / 2)) τ =
      specialPartitionFunction N τ / 2 + specialPartitionFunction 2 τ -
        specialPartitionFunction 1 τ / 2 := by
  rw [specialCombination, Finsupp.sum_add_index', Finsupp.sum_add_index',
    Finsupp.sum_single_index, Finsupp.sum_single_index, Finsupp.sum_single_index]
  · push_cast
    ring
  all_goals intros; simp only [ofReal_zero, ofReal_add, zero_mul, add_mul]

/-- The one-variable gaussian `n ↦ exp (-π T n²)` is summable over `ℤ` for `T > 0`. -/
theorem summable_rexp_neg_pi_mul_int_sq {T : ℝ} (hT : 0 < T) :
    Summable fun n : ℤ => Real.exp (-Real.pi * T * (n : ℝ) ^ 2) := by
  refine (summable_pow_mul_jacobiTheta₂_term_bound 0 hT 0).congr fun n => ?_
  simp only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero]
  congr 1
  ring

/-- At `τ = i` the partition function `Z_N` is a positive real number, for every `N`: the lattice
sum `∑ e^{-π(p² + p̄²)} / |η(i)|²` converges and all its terms are positive. This pins the value
away from the fallback `0` of a non-summable `tsum`.
Catalogue: qt-not-notation-z-n-for-su-2-g-orbifold-partition-functions. -/
theorem specialPartitionFunction_I_re_pos (N : ℕ+) :
    (specialPartitionFunction N I).im = 0 ∧ 0 < (specialPartitionFunction N I).re := by
  set R := specialRadius N with hRdef
  have hRpos : 0 < R :=
    div_pos (Real.sqrt_pos.2 two_pos) (by exact_mod_cast N.pos)
  have hR : R ≠ 0 := hRpos.ne'
  have hmw : ∀ nm : ℤ × ℤ,
      momentumWinding R nm = (nm.1 / R + nm.2 * R / 2, nm.1 / R - nm.2 * R / 2) :=
    fun _ => rfl
  have he : ModularForm.eta I ≠ 0 :=
    ModularForm.eta_ne_zero (show (0 : ℝ) < I.im by simp)
  set c := normSq (ModularForm.eta I) with hc
  have hcpos : 0 < c := normSq_pos.2 he
  have hexp : ∀ p : ℝ,
      cexp (Real.pi * I * I * (p : ℂ) ^ 2) = ((Real.exp (-Real.pi * p ^ 2) : ℝ) : ℂ) := by
    intro p
    rw [ofReal_exp]
    congr 1
    push_cast
    linear_combination ((Real.pi : ℂ) * (p : ℂ) ^ 2) * I_sq
  let g : momentumLattice R → ℝ := fun x =>
    Real.exp (-Real.pi * (x : ℝ × ℝ).1 ^ 2) * Real.exp (-Real.pi * (x : ℝ × ℝ).2 ^ 2) / c
  have hterm : ∀ x : momentumLattice R,
      u1Character (x : ℝ × ℝ).1 I * starRingEnd ℂ (u1Character (x : ℝ × ℝ).2 I) =
        ((g x : ℝ) : ℂ) := by
    intro x
    simp only [u1Character, hexp, map_div₀, conj_ofReal, g]
    rw [div_mul_div_comm, mul_conj, ← hc]
    push_cast
    rfl
  have hZ : specialPartitionFunction N I = ((∑' x, g x : ℝ) : ℂ) := by
    rw [specialPartitionFunction, partitionFunction, ofReal_tsum]
    exact tsum_congr hterm
  let φ : ℤ × ℤ ≃ momentumLattice R :=
    Equiv.ofBijective (fun nm => ⟨momentumWinding R nm, nm, rfl⟩)
      ⟨by
        rintro ⟨n, m⟩ ⟨n', m'⟩ h
        have h' : momentumWinding R (n, m) = momentumWinding R (n', m') :=
          congrArg Subtype.val h
        rw [hmw, hmw, Prod.mk.injEq] at h'
        obtain ⟨h1, h2⟩ := h'
        have e1 : (n : ℝ) / R = n' / R := by linarith
        have e2 : (m : ℝ) * R / 2 = m' * R / 2 := by linarith
        rw [div_left_inj' hR] at e1
        rw [div_left_inj' two_ne_zero] at e2
        have e2' : (m : ℝ) = m' := mul_right_cancel₀ hR e2
        exact Prod.ext (by exact_mod_cast e1) (by exact_mod_cast e2'),
       fun x => by
        obtain ⟨nm, hnm⟩ := x.2
        exact ⟨nm, Subtype.ext hnm⟩⟩
  have hs : Summable fun nm : ℤ × ℤ =>
      Real.exp (-Real.pi * (2 / R ^ 2) * (nm.1 : ℝ) ^ 2) *
        Real.exp (-Real.pi * (R ^ 2 / 2) * (nm.2 : ℝ) ^ 2) :=
    Summable.mul_of_nonneg (summable_rexp_neg_pi_mul_int_sq (by positivity))
      (summable_rexp_neg_pi_mul_int_sq (by positivity))
      (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have hg : Summable g := by
    refine (φ.summable_iff.mp (hs.congr fun nm => ?_)).div_const c
    show _ = Real.exp (-Real.pi * (momentumWinding R nm).1 ^ 2) *
      Real.exp (-Real.pi * (momentumWinding R nm).2 ^ 2)
    rw [hmw, ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hgpos : ∀ x, 0 < g x := fun x => by positivity
  rw [hZ, ofReal_im, ofReal_re]
  exact ⟨rfl, hg.tsum_pos (fun x => (hgpos x).le) 0 (hgpos 0)⟩

/-- `Z_2`, the Kosterlitz–Thouless point, at `τ = i` has positive real part: in particular it is
not the fallback value `0` of a non-summable lattice sum.
Catalogue: qt-not-notation-z-n-for-su-2-g-orbifold-partition-functions. -/
theorem specialPartitionFunction_two_I_re_pos : 0 < (specialPartitionFunction 2 I).re :=
  (specialPartitionFunction_I_re_pos 2).2

/-- The combination `Z_1 + Z_2` (coefficient `1` at `N = 1` and at `N = 2`) at `τ = i` has
positive real part, so it is not the fallback value `0` (the empty sum).
Catalogue: qt-not-notation-z-n-for-su-2-g-orbifold-partition-functions. -/
theorem specialCombination_one_add_two_I_re_pos :
    0 < (specialCombination (Finsupp.single 1 1 + Finsupp.single 2 1) I).re := by
  rw [specialCombination, Finsupp.sum_add_index', Finsupp.sum_single_index,
    Finsupp.sum_single_index]
  · simp only [ofReal_one, one_mul, add_re]
    exact add_pos (specialPartitionFunction_I_re_pos 1).2 (specialPartitionFunction_I_re_pos 2).2
  all_goals intros; simp only [ofReal_zero, ofReal_add, zero_mul, add_mul]

end FreeBoson
