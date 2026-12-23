/-
Equivariant maps from smooth representations of the matrices of determinant one to functions on the
plane.
-/
import Canon.Lemmas.ComplementaryLemmas.Asymptotics.LineSums
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RepresentationTheory.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Functions on the `p`-adic plane that vanish near infinity

Let `T` be an equivariant map from a smooth representation of `SL(2, ℚ_[p])` to the functions on the
plane without zero. If the images of the vectors that are invariant under one open subgroup vanish
near infinity, all of them in the same neighbourhood, then `T` is zero. For the sums of such an
image over horocycles are values near infinity of the image of another vector, and a function is
determined by its sums over horocycles.

## Main statements

* `ComplementaryLemmas.Horocycle.sum_horocycle_eq_zero`: the sums over horocycles vanish.
* `ComplementaryLemmas.Horocycle.eq_zero_of_bounded`: the map is zero.
-/

open Matrix
open scoped MatrixGroups

namespace ComplementaryLemmas.Horocycle

section Transversal

variable {G V ι : Type*} [Group G] [AddCommMonoid V] [Fintype ι]

/-- The sum of a function over representatives of the cosets `γ J'` in `J` does not change when they
are all moved by an element of `J`. -/
theorem sum_mul_transversal {J J' : Subgroup G} (r : ι → G) (hr : ∀ i, r i ∈ J)
    (hinj : ∀ i j, (r i)⁻¹ * r j ∈ J' → i = j) (hsurj : ∀ γ ∈ J, ∃ i, (r i)⁻¹ * γ ∈ J')
    {F : G → V} (hF : ∀ g, ∀ j ∈ J', F (g * j) = F g) {γ : G} (hγ : γ ∈ J) :
    ∑ i, F (γ * r i) = ∑ i, F (r i) := by
  symm
  choose σ hσ using fun i => hsurj (γ * r i) (J.mul_mem hγ (hr i))
  have hσi : Function.Injective σ := fun i j h => hinj i j <| by
    have := J'.mul_mem (J'.inv_mem (hσ i)) (h ▸ hσ j)
    convert this using 1
    group
  rw [← (Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσi)).sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Equiv.ofBijective_apply, ← hF (r (σ i)) _ (hσ i), mul_inv_cancel_left]

end Transversal

section Norm

variable {F : Type*} [NormedField F] [IsUltrametricDist F]

/-- Sums of small elements are small. -/
theorem norm_add_le_of_le {x y : F} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

omit [IsUltrametricDist F] in
/-- Products of a small element with an integral one are small. -/
theorem norm_mul_le_of_le {x y : F} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ r := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg x) hy).trans hx

/-- Elements close to one are integral. -/
theorem norm_le_one_of_sub_one {x : F} {r : ℝ} (hx : ‖x - 1‖ ≤ r) (hr : r ≤ 1) : ‖x‖ ≤ 1 := by
  rw [← sub_add_cancel x 1]
  exact norm_add_le_of_le (hx.trans hr) norm_one.le

/-- The matrices of determinant one that differ from the identity by at most `ε` and whose lower
left entry is at most `δ`. -/
def congruence (F : Type*) [NormedField F] [IsUltrametricDist F] (ε δ : ℝ) (hδ : 0 ≤ δ)
    (hδε : δ ≤ ε) (hε : ε ≤ 1) : Subgroup SL(2, F) where
  carrier := {g | (‖g 0 0 - 1‖ ≤ ε ∧ ‖g 0 1‖ ≤ ε) ∧ ‖g 1 0‖ ≤ δ ∧ ‖g 1 1 - 1‖ ≤ ε}
  one_mem' := by simp [hδ, hδ.trans hδε]
  mul_mem' := by
    rintro g h ⟨⟨g0, g1⟩, g2, g3⟩ ⟨⟨h0, h1⟩, h2, h3⟩
    have hh0 := norm_le_one_of_sub_one h0 hε
    have hh3 := norm_le_one_of_sub_one h3 hε
    have hg3 := norm_le_one_of_sub_one g3 hε
    have hg0 := norm_le_one_of_sub_one g0 hε
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [SpecialLinearGroup.coe_mul, mul_apply,
      Fin.sum_univ_two]
    · rw [show g 0 0 * h 0 0 + g 0 1 * h 1 0 - 1 =
        ((g 0 0 - 1) * h 0 0 + (h 0 0 - 1)) + g 0 1 * h 1 0 by ring]
      exact norm_add_le_of_le (norm_add_le_of_le (norm_mul_le_of_le g0 hh0) h0)
        (norm_mul_le_of_le g1 (h2.trans (hδε.trans hε)))
    · exact norm_add_le_of_le (by rw [mul_comm]; exact norm_mul_le_of_le h1 hg0)
        (norm_mul_le_of_le g1 hh3)
    · exact norm_add_le_of_le (norm_mul_le_of_le g2 hh0)
        (by rw [mul_comm]; exact norm_mul_le_of_le h2 hg3)
    · rw [show g 1 0 * h 0 1 + g 1 1 * h 1 1 - 1 =
        ((g 1 1 - 1) * h 1 1 + (h 1 1 - 1)) + g 1 0 * h 0 1 by ring]
      exact norm_add_le_of_le (norm_add_le_of_le (norm_mul_le_of_le g3 hh3) h3)
        (norm_mul_le_of_le (g2.trans hδε) (h1.trans hε))
  inv_mem' := by
    rintro g ⟨⟨g0, g1⟩, g2, g3⟩
    simpa [SpecialLinearGroup.coe_inv, adjugate_fin_two] using ⟨⟨g3, g1⟩, g2, g0⟩

end Norm

section Element

variable {F : Type*} [Field F]

/-- A lower triangular unipotent matrix. -/
def lower (y : F) : SL(2, F) := ⟨!![1, 0; y, 1], by simp [det_fin_two_of]⟩

/-- A diagonal matrix. -/
def diag (a : F) (ha : a ≠ 0) : SL(2, F) := ⟨!![a, 0; 0, a⁻¹], by simp [det_fin_two_of, ha]⟩

/-- The entries of `lower y`. -/
theorem coe_lower (y : F) : (lower y : Matrix (Fin 2) (Fin 2) F) = !![1, 0; y, 1] := rfl

/-- The entries of `diag a`. -/
theorem coe_diag (a : F) (ha : a ≠ 0) :
    (diag a ha : Matrix (Fin 2) (Fin 2) F) = !![a, 0; 0, a⁻¹] := rfl

/-- The product of the inverse of `lower y` with a matrix. -/
theorem coe_lower_inv_mul (y : F) (g : SL(2, F)) :
    (((lower y)⁻¹ * g : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) =
      !![g 0 0, g 0 1; g 1 0 - y * g 0 0, g 1 1 - y * g 0 1] := by
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, coe_lower, adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two] <;> ring

/-- The conjugate of a matrix by `diag a`. -/
theorem coe_diag_inv_mul_mul (a : F) (ha : a ≠ 0) (g : SL(2, F)) :
    (((diag a ha)⁻¹ * g * diag a ha : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) =
      !![g 0 0, g 0 1 * a⁻¹ ^ 2; g 1 0 * a ^ 2, g 1 1] := by
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, coe_diag,
    adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mul_apply, vecMul, dotProduct, Fin.sum_univ_two] <;> field_simp

/-- The image of `(0, x)` under `lower y` and `diag a`. -/
theorem vecMul_lower_mul_diag (x y a : F) (ha : a ≠ 0) :
    ![0, x] ᵥ* ((lower y * diag a ha : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) =
      ![x * y * a, x * a⁻¹] := by
  rw [SpecialLinearGroup.coe_mul, coe_lower, coe_diag]
  ext i
  fin_cases i <;> simp [vecMul, dotProduct, mul_apply, Fin.sum_univ_two, mul_assoc]

end Element

noncomputable section Horocycle

variable {p : ℕ} [Fact p.Prime]

/-- The prime `p` is greater than one. -/
theorem one_lt_cast : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

/-- The congruence subgroup of level `p ^ m`, whose lower left entries are divisible by
`p ^ (m + M)`. -/
def level (p : ℕ) [Fact p.Prime] (m M : ℕ) : Subgroup SL(2, ℚ_[p]) :=
  congruence ℚ_[p] (p ^ (-m : ℤ)) (p ^ (-(m + M : ℕ) : ℤ)) (zpow_nonneg (Nat.cast_nonneg p) _)
    (zpow_le_zpow_right₀ one_lt_cast.le (by push_cast; omega))
    (zpow_le_one_of_nonpos₀ one_lt_cast.le (by omega))

/-- The elements of the congruence subgroup. -/
theorem mem_level {m M : ℕ} {g : SL(2, ℚ_[p])} : g ∈ level p m M ↔
    (‖g 0 0 - 1‖ ≤ (p : ℝ) ^ (-m : ℤ) ∧ ‖g 0 1‖ ≤ (p : ℝ) ^ (-m : ℤ)) ∧
      ‖g 1 0‖ ≤ (p : ℝ) ^ (-(m + M : ℕ) : ℤ) ∧ ‖g 1 1 - 1‖ ≤ (p : ℝ) ^ (-m : ℤ) := Iff.rfl

/-- Elements close to one have norm one. -/
theorem norm_eq_one_of_sub_one {m : ℕ} (hm : 1 ≤ m) {x : ℚ_[p]}
    (hx : ‖x - 1‖ ≤ (p : ℝ) ^ (-m : ℤ)) : ‖x‖ = 1 := by
  have h : ‖x - 1‖ < ‖(1 : ℚ_[p])‖ :=
    norm_one (α := ℚ_[p]) ▸ hx.trans_lt (zpow_lt_one_of_neg₀ one_lt_cast (by omega))
  rw [← sub_add_cancel x 1, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne,
    max_eq_right h.le, norm_one]

/-- When a matrix lies in the coset of `lower y`. -/
theorem lower_inv_mul_mem {m M : ℕ} {y : ℚ_[p]} (hy : ‖y‖ ≤ (p : ℝ) ^ (-m : ℤ))
    {γ : SL(2, ℚ_[p])} (hγ : γ ∈ level p m 0)
    (h : ‖γ 1 0 - y * γ 0 0‖ ≤ (p : ℝ) ^ (-(m + M : ℕ) : ℤ)) : (lower y)⁻¹ * γ ∈ level p m M := by
  obtain ⟨⟨h0, h1⟩, -, h3⟩ := mem_level.mp hγ
  rw [mem_level, coe_lower_inv_mul]
  refine ⟨⟨h0, h1⟩, h, ?_⟩
  change ‖γ 1 1 - y * γ 0 1 - 1‖ ≤ _
  rw [show γ 1 1 - y * γ 0 1 - 1 = (γ 1 1 - 1) + -(y * γ 0 1) by ring]
  refine norm_add_le_of_le h3 ?_
  rw [norm_neg]
  exact norm_mul_le_of_le hy (h1.trans (zpow_le_one_of_nonpos₀ one_lt_cast.le (by omega)))

/-- Representatives of the cosets of `level p m M` in `level p m 0`. -/
theorem exists_lower_inv_mul_mem {m M : ℕ} {u : ℚ_[p]} (hu : ‖u‖ = 1) {γ : SL(2, ℚ_[p])}
    (hγ : γ ∈ level p m 0) (hm : 1 ≤ m) :
    ∃ j : Fin (p ^ M), (lower (p ^ m * u * (j : ℕ) : ℚ_[p]))⁻¹ * γ ∈ level p m M := by
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := mem_level.mp hγ
  have hγ0 := norm_eq_one_of_sub_one hm h0
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp0 : 0 < (p : ℝ) := one_pos.trans one_lt_cast
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero)
  have hg0 : γ 0 0 ≠ 0 := norm_ne_zero_iff.mp (hγ0 ▸ one_ne_zero)
  let z : ℤ_[p] := ⟨γ 1 0 / (γ 0 0 * (p ^ m * u)), by
    rw [norm_div, norm_mul, norm_mul, hγ0, hu, one_mul, mul_one, Padic.norm_p_pow]
    exact div_le_one_of_le₀ (by simpa using h2) (zpow_nonneg hp0.le _)⟩
  refine ⟨⟨z.appr M, z.appr_lt M⟩, lower_inv_mul_mem ?_ hγ ?_⟩
  · rw [norm_mul, norm_mul, hu, mul_one, Padic.norm_p_pow]
    exact mul_le_of_le_one_right (zpow_nonneg hp0.le _)
      (by rw [← Int.cast_natCast]; exact Padic.norm_int_le_one _)
  · have h4 : ‖((z - z.appr M : ℤ_[p]) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-M : ℤ) := by
      rw [← PadicInt.norm_def]
      exact (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr (z.appr_spec M)
    have h5 : γ 1 0 - p ^ m * u * (z.appr M : ℕ) * γ 0 0 =
        γ 0 0 * (p ^ m * u) * ((z - z.appr M : ℤ_[p]) : ℚ_[p]) := by
      have : (z : ℚ_[p]) = γ 1 0 / (γ 0 0 * (p ^ m * u)) := rfl
      rw [PadicInt.coe_sub, PadicInt.coe_natCast, this]
      field_simp
    rw [h5, norm_mul, norm_mul, norm_mul, hγ0, hu, one_mul, mul_one, Padic.norm_p_pow]
    refine (mul_le_mul_of_nonneg_left h4 (zpow_nonneg hp0.le _)).trans_eq ?_
    rw [← zpow_add₀ hp0.ne']
    congr 1
    push_cast
    ring

/-- The representatives belong to different cosets. -/
theorem lower_inv_mul_lower_mem {m M : ℕ} {u : ℚ_[p]} (hu : ‖u‖ = 1) {i j : Fin (p ^ M)}
    (h : (lower (p ^ m * u * (i : ℕ) : ℚ_[p]))⁻¹ * lower (p ^ m * u * (j : ℕ) : ℚ_[p]) ∈
      level p m M) : i = j := by
  have h2 := (mem_level.mp h).2.1
  have hp0 : 0 < (p : ℝ) := one_pos.trans one_lt_cast
  rw [coe_lower_inv_mul, coe_lower] at h2
  have h3 : ‖(((j : ℤ) - (i : ℤ) : ℤ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-M : ℤ) := by
    have h4 : ‖(p ^ m * u * (j : ℕ) - p ^ m * u * (i : ℕ) * 1 : ℚ_[p])‖ ≤
      (p : ℝ) ^ (-(m + M : ℕ) : ℤ) := h2
    rw [mul_one, ← mul_sub, norm_mul, norm_mul, hu, mul_one, Padic.norm_p_pow,
      show (-(m + M : ℕ) : ℤ) = -m + -M by push_cast; ring, zpow_add₀ hp0.ne'] at h4
    have := le_of_mul_le_mul_left h4 (zpow_pos hp0 _)
    push_cast
    exact this
  rw [Padic.norm_int_le_pow_iff_dvd] at h3
  have h5 := Int.eq_zero_of_abs_lt_dvd h3 (by
    have := i.2; have := j.2
    rw [abs_lt, ← Nat.cast_pow]
    omega)
  exact Fin.ext (by omega)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ SL(2, ℚ_[p]) V}
  {T : V →ₗ[ℂ] (Fin 2 → ℚ_[p]) → ℂ}

/-- **Sums over horocycles**: let `T` be an equivariant map from a representation `V` of the
matrices of determinant one to the functions on the plane. If `T φ` vanishes for `‖v‖ ≥ R` whenever
`φ` is invariant under the congruence subgroup of level `p ^ m`, then, for these `φ`, the sums of
`T φ` over the points `(x, s)` of a horocycle vanish. -/
theorem sum_horocycle_eq_zero
    (hT : ∀ g φ v, T (π g φ) v = T φ (v ᵥ* (g : Matrix (Fin 2) (Fin 2) ℚ_[p]))) {m : ℕ}
    (hm : 1 ≤ m) {R : ℝ}
    (hR : ∀ φ, (∀ γ ∈ level p m 0, π γ φ = φ) → ∀ v, R ≤ ‖v‖ → T φ v = 0) {φ : V}
    (hφ : ∀ γ ∈ level p m 0, π γ φ = φ) {a s u : ℚ_[p]} (ha : 1 ≤ ‖a‖) (hu : ‖u‖ = 1)
    (hs : R ≤ ‖a * s‖) {M : ℕ} (hM : ‖a‖ ^ 2 ≤ (p : ℝ) ^ M) :
    ∑ j : Fin (p ^ M), T φ ![a ^ 2 * (p ^ m * u * (j : ℕ)) * s, s] = 0 := by
  have hp0 : 0 < (p : ℝ) := one_pos.trans one_lt_cast
  have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (one_pos.trans_le ha).ne'
  let r : Fin (p ^ M) → SL(2, ℚ_[p]) := fun j => lower (p ^ m * u * (j : ℕ))
  let t := diag a ha0
  have hr (j) : r j ∈ level p m 0 := by
    rw [mem_level, coe_lower]
    have h1 : ‖(p ^ m * u * (j : ℕ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(m + 0 : ℕ) : ℤ) := by
      rw [norm_mul, norm_mul, hu, mul_one, Padic.norm_p_pow]
      exact mul_le_of_le_one_right (zpow_nonneg hp0.le _)
        (by rw [← Int.cast_natCast]; exact Padic.norm_int_le_one _)
    simpa [hp0.le] using h1
  have key (γ : SL(2, ℚ_[p])) (hγ : γ ∈ level p m 0) :
      ∑ j, π (γ * r j * t) φ = ∑ j, π (r j * t) φ := by
    refine sum_mul_transversal (J := level p m 0) (J' := level p m M) r hr
      (fun i j => lower_inv_mul_lower_mem hu) (fun γ hγ => exists_lower_inv_mul_mem hu hγ hm)
      (F := fun g => π (g * t) φ) (fun g j hj => ?_) hγ
    have e : g * j * t = g * t * (t⁻¹ * j * t) := by group
    rw [e, map_mul π (g * t), Module.End.mul_apply, hφ]
    obtain ⟨⟨h0, h1⟩, h2, h3⟩ := mem_level.mp hj
    rw [mem_level, coe_diag_inv_mul_mul]
    refine ⟨⟨h0, norm_mul_le_of_le h1 ?_⟩, ?_, h3⟩
    · rw [norm_pow, norm_inv]
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ha)
    · change ‖j 1 0 * a ^ 2‖ ≤ _
      rw [norm_mul, norm_pow]
      refine (mul_le_mul h2 hM (by positivity) (zpow_nonneg hp0.le _)).trans_eq ?_
      rw [← zpow_natCast (p : ℝ) M, ← zpow_add₀ hp0.ne']
      congr 1
      push_cast
      ring
  have h1 := hR (∑ j, π (r j * t) φ) (fun γ hγ => by
      conv_rhs => rw [← key γ hγ]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [← Module.End.mul_apply, ← map_mul, mul_assoc])
    ![0, a * s] (hs.trans (norm_le_pi_norm ![0, a * s] 1))
  rw [map_sum, Finset.sum_apply] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hT]
  refine congrArg (T φ) ?_
  rw [vecMul_lower_mul_diag]
  congr 1
  · ring
  · congr 1
    field_simp

/-- A number close to `a ≠ 0` is its product with some `u` close to one, and a number close to `b`
is `a x + b u⁻¹` for a small `x`. -/
theorem exists_scale_shift {m : ℕ} (hm : 1 ≤ m) {a b a' b' : ℚ_[p]} (ha : a ≠ 0)
    (hb : ‖b‖ ≤ ‖a‖) (ha' : ‖a' - a‖ ≤ (p : ℝ) ^ (-m : ℤ) * ‖a‖)
    (hb' : ‖b' - b‖ ≤ (p : ℝ) ^ (-m : ℤ) * ‖a‖) :
    ∃ u x : ℚ_[p], u ≠ 0 ∧ a * u = a' ∧ a * x + b * u⁻¹ = b' ∧ ‖u - 1‖ ≤ (p : ℝ) ^ (-m : ℤ) ∧
      ‖u⁻¹ - 1‖ ≤ (p : ℝ) ^ (-m : ℤ) ∧ ‖x‖ ≤ (p : ℝ) ^ (-m : ℤ) := by
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hu : ‖a' / a - 1‖ ≤ (p : ℝ) ^ (-m : ℤ) := by
    rwa [div_sub_one ha, norm_div, div_le_iff₀ hna]
  have hu1 := norm_eq_one_of_sub_one hm hu
  have hu0 : a' / a ≠ 0 := norm_ne_zero_iff.mp (hu1 ▸ one_ne_zero)
  have hu' : ‖(a' / a)⁻¹ - 1‖ ≤ (p : ℝ) ^ (-m : ℤ) := by
    rwa [show (a' / a)⁻¹ - 1 = -((a' / a - 1) * (a' / a)⁻¹) by
      rw [sub_mul, mul_inv_cancel₀ hu0]; ring, norm_neg, norm_mul, norm_inv, hu1, inv_one, mul_one]
  refine ⟨a' / a, (b' - b * (a' / a)⁻¹) / a, hu0, mul_div_cancel₀ _ ha, ?_, hu, hu', ?_⟩
  · rw [mul_div_cancel₀ _ ha, sub_add_cancel]
  · rw [norm_div, div_le_iff₀ hna,
      show b' - b * (a' / a)⁻¹ = (b' - b) + -(b * ((a' / a)⁻¹ - 1)) by ring]
    refine norm_add_le_of_le hb' ?_
    rw [norm_neg, norm_mul, mul_comm]
    exact mul_le_mul hu' hb (norm_nonneg _) (zpow_nonneg (Nat.cast_nonneg p) _)

/-- Vectors that are close to one another lie in one orbit of the congruence subgroup. -/
theorem exists_mem_level_vecMul_eq {m : ℕ} (hm : 1 ≤ m) {v v' : Fin 2 → ℚ_[p]} (hv : v ≠ 0)
    (h : ‖v' - v‖ ≤ (p : ℝ) ^ (-m : ℤ) * ‖v‖) :
    ∃ γ ∈ level p m 0, v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℚ_[p]) = v' := by
  have hε : 0 ≤ (p : ℝ) ^ (-m : ℤ) := zpow_nonneg (Nat.cast_nonneg p) _
  have h0 := (norm_le_pi_norm (v' - v) 0).trans h
  have h1 := (norm_le_pi_norm (v' - v) 1).trans h
  rcases le_total ‖v 1‖ ‖v 0‖ with hle | hle
  · have hn : ‖v‖ = ‖v 0‖ := le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      (Fin.forall_fin_two.mpr ⟨le_rfl, hle⟩)) (norm_le_pi_norm v 0)
    rw [hn] at h0 h1
    obtain ⟨u, x, hu, h2, h3, h4, h5, h6⟩ := exists_scale_shift hm
      (norm_ne_zero_iff.mp (hn ▸ norm_ne_zero_iff.mpr hv)) hle h0 h1
    refine ⟨⟨!![u, x; 0, u⁻¹], by simp [det_fin_two_of, hu]⟩,
      mem_level.mpr ⟨⟨h4, h6⟩, by simp, h5⟩, ?_⟩
    ext i
    fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_two, h2, h3]
  · have hn : ‖v‖ = ‖v 1‖ := le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      (Fin.forall_fin_two.mpr ⟨hle, le_rfl⟩)) (norm_le_pi_norm v 1)
    rw [hn] at h0 h1
    obtain ⟨u, x, hu, h2, h3, h4, h5, h6⟩ := exists_scale_shift hm
      (norm_ne_zero_iff.mp (hn ▸ norm_ne_zero_iff.mpr hv)) hle h1 h0
    refine ⟨⟨!![u⁻¹, 0; x, u], by simp [det_fin_two_of, hu]⟩,
      mem_level.mpr ⟨⟨h5, by simp⟩, by simpa using h6, h4⟩, ?_⟩
    ext i
    fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_two, h2, ← h3, add_comm]

/-- The sum of a function that vanishes outside the multiples of `B`. -/
theorem sum_range_mul_eq {A B : ℕ} (hB : 0 < B) {f : ℕ → ℂ} (hf : ∀ j, ¬ B ∣ j → f j = 0) :
    ∑ j ∈ Finset.range (A * B), f j = ∑ a ∈ Finset.range A, f (a * B) := by
  rw [← Finset.sum_image (f := f) (g := fun a => a * B) (s := Finset.range A)
    fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hB h]
  refine (Finset.sum_subset (fun j hj => ?_) fun j hj hj' => hf j fun ⟨c, hc⟩ => hj' ?_).symm
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp ha) hB)
  · refine Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr ?_, by rw [hc, mul_comm]⟩
    rw [hc, Finset.mem_range, mul_comm B] at hj
    exact Nat.lt_of_mul_lt_mul_right hj

/-- The sums over horocycles, for vectors of integers divided by `p ^ r`. -/
theorem sum_range_eq_zero
    (hT : ∀ g φ v, T (π g φ) v = T φ (v ᵥ* (g : Matrix (Fin 2) (Fin 2) ℚ_[p]))) {m : ℕ}
    (hm : 1 ≤ m) {r : ℕ}
    (hR : ∀ φ, (∀ γ ∈ level p m 0, π γ φ = φ) → ∀ v, (p : ℝ) ^ r ≤ ‖v‖ → T φ v = 0) {φ : V}
    (hφ : ∀ γ ∈ level p m 0, π γ φ = φ) {b n : ℕ} (hb : ¬ p ^ n ∣ b) :
    ∑ a ∈ Finset.range (p ^ (n + m)), T φ ![(p ^ r : ℚ_[p])⁻¹ * a, (p ^ r : ℚ_[p])⁻¹ * b] = 0 := by
  have hp0 : 0 < (p : ℝ) := one_pos.trans one_lt_cast
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hb0 : b ≠ 0 := by rintro rfl; exact hb (dvd_zero _)
  have hbp : (b : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  set e := padicValNat p b with he
  have hen : e < n := by
    by_contra! h'
    exact hb ((pow_dvd_pow p h').trans pow_padicValNat_dvd)
  have hnb : ‖(b : ℚ_[p])‖ = ((p : ℝ) ^ e)⁻¹ := by
    rw [Padic.norm_eq_zpow_neg_valuation hbp, Padic.valuation_natCast, zpow_neg, zpow_natCast]
  have hnp (k : ℕ) : ‖(p ^ k : ℚ_[p])⁻¹‖ = (p : ℝ) ^ k := by
    rw [norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv]
  have h1 := sum_horocycle_eq_zero hT hm hR hφ (a := (p ^ (m + e) : ℚ_[p])⁻¹)
    (s := (p ^ r : ℚ_[p])⁻¹ * b) (u := p ^ e / b) (M := n + m + (m + e))
    (by rw [hnp]; exact one_le_pow₀ one_lt_cast.le)
    (by rw [norm_div, hnb, norm_pow, Padic.norm_p, inv_pow, div_self (by positivity)])
    (by
      rw [norm_mul, norm_mul, hnp, hnp, hnb]
      have : (p : ℝ) ^ (m + e) * ((p : ℝ) ^ r * ((p : ℝ) ^ e)⁻¹) = (p : ℝ) ^ m * (p : ℝ) ^ r := by
        field_simp
        ring
      rw [this]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_lt_cast.le))
    (by
      rw [hnp, ← pow_mul]
      exact pow_le_pow_right₀ one_lt_cast.le (by omega))
  let f : ℕ → ℂ := fun j => T φ ![(p ^ r : ℚ_[p])⁻¹ * ((p ^ (m + e) : ℚ_[p])⁻¹ * j),
    (p ^ r : ℚ_[p])⁻¹ * b]
  have hf (j : ℕ) (hj : ¬ p ^ (m + e) ∣ j) : f j = 0 := by
    refine hR φ hφ _ (le_trans ?_ (norm_le_pi_norm _ 0))
    change _ ≤ ‖(p ^ r : ℚ_[p])⁻¹ * ((p ^ (m + e) : ℚ_[p])⁻¹ * j)‖
    have hj' : (p : ℝ) ^ (-(m + e : ℕ) : ℤ) < ‖((j : ℤ) : ℚ_[p])‖ := not_le.mp fun h' =>
      hj (by exact_mod_cast (Padic.norm_int_le_pow_iff_dvd _ _).mp h')
    rw [zpow_neg, zpow_natCast, Int.cast_natCast, inv_lt_iff_one_lt_mul₀ (by positivity)] at hj'
    rw [norm_mul, norm_mul, hnp, hnp]
    exact le_mul_of_one_le_right (by positivity) (mul_comm _ ‖(j : ℚ_[p])‖ ▸ hj'.le)
  have h2 : ∑ j ∈ Finset.range (p ^ (n + m) * p ^ (m + e)), f j = 0 := by
    rw [← pow_add, ← Fin.sum_univ_eq_sum_range, ← h1]
    refine Finset.sum_congr rfl fun j _ =>
      congrArg (fun x => T φ ![x, (p ^ r : ℚ_[p])⁻¹ * b]) ?_
    field_simp
    ring
  rw [sum_range_mul_eq (pow_pos (Fact.out : p.Prime).pos _) hf] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun a _ => congrArg (fun x => T φ ![x, (p ^ r : ℚ_[p])⁻¹ * b]) ?_
  push_cast
  field_simp

/-- The principal congruence subgroup. -/
theorem mem_level_zero {m : ℕ} {g : SL(2, ℚ_[p])} : g ∈ level p m 0 ↔
    ∀ i j, ‖((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1) i j‖ ≤ (p : ℝ) ^ (-m : ℤ) := by
  simp [mem_level, Fin.forall_fin_two]

/-- The congruence subgroup is normalised by the matrices of integers. -/
theorem conj_mem_level {m : ℕ} {γ : SL(2, ℚ_[p])} (hγ : γ ∈ level p m 0) (g : SL(2, ℤ)) :
    SpecialLinearGroup.map (Int.castRingHom ℚ_[p]) g * γ *
      (SpecialLinearGroup.map (Int.castRingHom ℚ_[p]) g)⁻¹ ∈ level p m 0 := by
  rw [mem_level_zero] at hγ ⊢
  have hε : 0 ≤ (p : ℝ) ^ (-m : ℤ) := zpow_nonneg (Nat.cast_nonneg p) _
  have hint (h : SL(2, ℤ)) (i j) :
      ‖(SpecialLinearGroup.map (Int.castRingHom ℚ_[p]) h : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ 1 :=
    Padic.norm_int_le_one (h i j)
  intro i j
  have e : ((SpecialLinearGroup.map (Int.castRingHom ℚ_[p]) g * γ *
      (SpecialLinearGroup.map (Int.castRingHom ℚ_[p]) g)⁻¹ : SL(2, ℚ_[p])) :
        Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1 =
      (SpecialLinearGroup.map (Int.castRingHom ℚ_[p]) g : Matrix (Fin 2) (Fin 2) ℚ_[p]) *
        ((γ : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1) *
        (SpecialLinearGroup.map (Int.castRingHom ℚ_[p]) g⁻¹ : SL(2, ℚ_[p])) := by
    rw [mul_sub, sub_mul, mul_one, ← SpecialLinearGroup.coe_mul, ← SpecialLinearGroup.coe_mul,
      ← SpecialLinearGroup.coe_mul, ← map_mul, mul_inv_cancel, map_one, map_inv]
    rfl
  rw [e, mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε fun k _ =>
    norm_mul_le_of_le ?_ (hint _ _ _)
  rw [mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε fun l _ => ?_
  rw [mul_comm]
  exact norm_mul_le_of_le (hγ _ _) (hint _ _ _)

/-- A function that is invariant under a congruence subgroup is locally constant. -/
theorem eq_of_norm_sub_le {m : ℕ} (hm : 1 ≤ m) {h : (Fin 2 → ℚ_[p]) → ℂ}
    (hinv : ∀ γ ∈ level p m 0, ∀ v, h (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℚ_[p])) = h v)
    {v v' : Fin 2 → ℚ_[p]} (hv : v ≠ 0) (hle : ‖v' - v‖ ≤ (p : ℝ) ^ (-m : ℤ) * ‖v‖) :
    h v' = h v := by
  obtain ⟨γ, hγ, rfl⟩ := exists_mem_level_vecMul_eq hm hv hle
  exact hinv γ hγ v

/-- The invariance for vectors of integers divided by `p ^ r` that are congruent to one another. -/
theorem eq_of_dvd_sub {m : ℕ} (hm : 1 ≤ m) {h : (Fin 2 → ℚ_[p]) → ℂ}
    (hinv : ∀ γ ∈ level p m 0, ∀ v, h (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℚ_[p])) = h v) (r : ℕ)
    {n : ℕ} {x y : Fin 2 → ℤ} (hxy : ∀ i, (p ^ (n + m) : ℤ) ∣ y i - x i) {i : Fin 2}
    (hi : ¬ (p ^ n : ℤ) ∣ x i) :
    h (fun i => (p ^ r : ℚ_[p])⁻¹ * y i) = h fun i => (p ^ r : ℚ_[p])⁻¹ * x i := by
  have hp0 : 0 < (p : ℝ) := one_pos.trans one_lt_cast
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hx : (p : ℝ) ^ (-n : ℤ) < ‖(x i : ℚ_[p])‖ := not_le.mp fun h' =>
    hi ((Padic.norm_int_le_pow_iff_dvd _ _).mp h')
  have hnp : ‖(p ^ r : ℚ_[p])⁻¹‖ = (p : ℝ) ^ r := by
    rw [norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv]
  refine eq_of_norm_sub_le hm hinv (fun h0 => ?_) ?_
  · have := congrFun h0 i
    have h1 : (x i : ℚ_[p]) = 0 := by simpa [hp] using this
    rw [h1, norm_zero] at hx
    exact absurd hx (zpow_pos hp0 _).not_gt
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    have h2 := (Padic.norm_int_le_pow_iff_dvd (p := p) (y j - x j) (n + m)).mpr
      (by exact_mod_cast hxy j)
    rw [Pi.sub_apply, ← mul_sub, norm_mul, hnp, ← Int.cast_sub]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
    have h3 := norm_le_pi_norm (fun i => (p ^ r : ℚ_[p])⁻¹ * x i) i
    rw [norm_mul, hnp] at h3
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (zpow_nonneg hp0.le _))
    rw [show (-(n + m : ℕ) : ℤ) = -m + -n by push_cast; ring, zpow_add₀ hp0.ne', mul_left_comm]
    gcongr

/-- The sum over the residues modulo `N`. -/
theorem sum_zmod_eq {N : ℕ} [NeZero N] (F : ℕ → ℂ) :
    ∑ a : ZMod N, F a.val = ∑ a ∈ Finset.range N, F a :=
  Finset.sum_nbij' ZMod.val Nat.cast (fun a _ => Finset.mem_range.mpr a.val_lt)
    (fun _ _ => Finset.mem_univ _) (fun a _ => ZMod.natCast_zmod_val a)
    (fun _ ha => ZMod.val_cast_of_lt (Finset.mem_range.mp ha)) fun _ _ => rfl

/-- The vanishing at vectors of integers divided by `p ^ r`. -/
theorem eq_zero_of_int
    (hT : ∀ g φ v, T (π g φ) v = T φ (v ᵥ* (g : Matrix (Fin 2) (Fin 2) ℚ_[p]))) {m : ℕ}
    (hm : 1 ≤ m) {r : ℕ}
    (hR : ∀ φ, (∀ γ ∈ level p m 0, π γ φ = φ) → ∀ v, (p : ℝ) ^ r ≤ ‖v‖ → T φ v = 0) {φ : V}
    (hφ : ∀ γ ∈ level p m 0, π γ φ = φ) {w : Fin 2 → ℤ} (hw : w ≠ 0) :
    T φ (fun i => (p ^ r : ℚ_[p])⁻¹ * w i) = 0 := by
  have hinv (γ) (hγ : γ ∈ level p m 0) (v : Fin 2 → ℚ_[p]) :
      T φ (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℚ_[p])) = T φ v := by rw [← hT, hφ γ hγ]
  have hp0 : 0 < (p : ℝ) := one_pos.trans one_lt_cast
  have hpN : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  obtain ⟨n, hn⟩ : ∃ n, ¬ (p ^ n : ℤ) ∣ w i := by
    refine ⟨(w i).natAbs, fun h' => ?_⟩
    have h1 := Int.natAbs_dvd_natAbs.mpr h'
    rw [Int.natAbs_pow, Int.natAbs_natCast] at h1
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hi) h1).not_gt
      (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
  have : NeZero (p ^ (n + m)) := ⟨pow_ne_zero _ hpN⟩
  have : NeZero (p ^ (n + m + m)) := ⟨pow_ne_zero _ hpN⟩
  have hq : p ^ (n + m) ∣ p ^ (n + m + m) := pow_dvd_pow p (by omega)
  let c := ZMod.castHom hq (ZMod (p ^ (n + m)))
  let f : (Fin 2 → ZMod (p ^ (n + m + m))) → ℂ := fun v =>
    if (fun i => c (v i)) = 0 then 0 else T φ fun i => (p ^ r : ℚ_[p])⁻¹ * ((v i).val : ℤ)
  have hf (x : Fin 2 → ℤ) (hx : (fun i => (x i : ZMod (p ^ (n + m)))) ≠ 0) :
      f (fun i => x i) = T φ fun i => (p ^ r : ℚ_[p])⁻¹ * x i := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    have hx' : (fun i => c (x i : ZMod (p ^ (n + m + m)))) ≠ 0 := by
      simpa only [map_intCast] using hx
    refine (if_neg hx').trans (eq_of_dvd_sub hm hinv r (n := n + m) (i := j) (fun i => ?_)
      fun h' => hj ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast h')))
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub (x i)
      ((x i : ZMod (p ^ (n + m + m))).val : ℤ) (p ^ (n + m + m))).mp (by simp)
    exact_mod_cast this
  have hw0 : (fun i => (w i : ZMod (p ^ (n + m)))) ≠ 0 := fun h0 => hn <| by
    have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h0 i)
    exact (pow_dvd_pow (p : ℤ) (Nat.le_add_right n m)).trans (by exact_mod_cast h1)
  have key := sum_class_eq_zero hq f (fun g b hb => ?_) hw0
  · have h1 (v) (hv : v ∈ Finset.univ.filter fun v : Fin 2 → ZMod (p ^ (n + m + m)) =>
        (fun i => c (v i)) = fun i => (w i : ZMod (p ^ (n + m)))) :
        f v = T φ fun i => (p ^ r : ℚ_[p])⁻¹ * w i := by
      have hv' := (Finset.mem_filter.mp hv).2
      refine (if_neg (hv' ▸ hw0)).trans (eq_of_dvd_sub hm hinv r (fun i => ?_) hn)
      have h2 : ((w i : ℤ) : ZMod (p ^ (n + m))) = (((v i).val : ℤ) : ZMod (p ^ (n + m))) := by
        rw [← congrFun hv' i]
        simp [c]
      exact_mod_cast (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h2
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul] at key
    refine (mul_eq_zero.mp key).resolve_left (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr
      ⟨fun i => w i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩))
    simp [c]
  · have hb' : ¬ p ^ (n + m) ∣ b.val := fun h' => hb <| by
      rw [← ZMod.natCast_zmod_val b, map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr h'
    have h1 := sum_range_eq_zero hT hm hR
      (φ := π (SpecialLinearGroup.map (Int.castRingHom ℚ_[p]) g) φ) (fun γ hγ => ?_) hb'
    · rw [← sum_zmod_eq] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun a _ => ?_
      let x : Fin 2 → ℤ := ![(a.val : ℤ), (b.val : ℤ)] ᵥ* (g : Matrix (Fin 2) (Fin 2) ℤ)
      have hx : (![a, b] ᵥ* (g : Matrix (Fin 2) (Fin 2) ℤ).map
          (Int.castRingHom (ZMod (p ^ (n + m + m))))) =
            fun i => (x i : ZMod (p ^ (n + m + m))) := by
        ext i
        simp [x, vecMul, dotProduct, Fin.sum_univ_two]
      have hx0 : (fun i => (x i : ZMod (p ^ (n + m)))) ≠ 0 := fun h0 => hb' <| by
        have h2 : ![(a.val : ℤ), (b.val : ℤ)] =
            x ᵥ* ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
          rw [vecMul_vecMul, ← SpecialLinearGroup.coe_mul, mul_inv_cancel,
            SpecialLinearGroup.coe_one, vecMul_one]
        have h3 (i) := (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) (p ^ (n + m))).mp (congrFun h0 i)
        have h4 : (b.val : ℤ) = ∑ i, x i * (g⁻¹ : SL(2, ℤ)) i 1 := congrFun h2 1
        exact_mod_cast (h4 ▸ Finset.dvd_sum fun i _ => (h3 i).mul_right _ :
          ((p ^ (n + m) : ℕ) : ℤ) ∣ (b.val : ℤ))
      rw [hx, hf x hx0, hT]
      refine congrArg (T φ) (funext fun i => ?_)
      simp only [x, vecMul, dotProduct, Fin.sum_univ_two, SpecialLinearGroup.map_apply_coe]
      simp
      ring
    · have h2 := conj_mem_level hγ g⁻¹
      rw [map_inv, inv_inv] at h2
      conv_rhs => rw [← hφ _ h2]
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, mul_assoc,
        mul_inv_cancel_left]

/-- The congruence subgroup is open. -/
theorem isOpen_level (m : ℕ) : IsOpen (level p m 0 : Set SL(2, ℚ_[p])) := by
  have h (i j : Fin 2) : Continuous fun g : SL(2, ℚ_[p]) => g i j :=
    Continuous.matrix_elem continuous_subtype_val i j
  have hb (x : ℚ_[p]) (n : ℤ) : IsOpen {y : ℚ_[p] | ‖y - x‖ ≤ (p : ℝ) ^ n} := by
    simpa only [Metric.closedBall, dist_eq_norm] using
      IsUltrametricDist.isOpen_closedBall x (zpow_pos (one_pos.trans one_lt_cast) n).ne'
  have hb0 (n : ℤ) : IsOpen {y : ℚ_[p] | ‖y‖ ≤ (p : ℝ) ^ n} := by simpa using hb 0 n
  exact (((hb 1 _).preimage (h 0 0)).inter ((hb0 _).preimage (h 0 1))).inter
    (((hb0 _).preimage (h 1 0)).inter ((hb 1 _).preimage (h 1 1)))

/-- Every open subgroup contains a congruence subgroup. -/
theorem exists_level_le (J : OpenSubgroup SL(2, ℚ_[p])) :
    ∃ m, 1 ≤ m ∧ ∀ γ ∈ level p m 0, γ ∈ J := by
  obtain ⟨U, hU, hUJ⟩ := isOpen_induced_iff.mp J.isOpen
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) ∈ U := by
    have : (1 : SL(2, ℚ_[p])) ∈ Subtype.val ⁻¹' U := hUJ ▸ J.one_mem
    exact SpecialLinearGroup.coe_one (n := Fin 2) (R := ℚ_[p]) ▸ this
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.mp (show IsOpen (X := Fin 2 → Fin 2 → ℚ_[p]) U from hU) _ h1
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (inv_lt_one_of_one_lt₀ (one_lt_cast (p := p)))
  refine ⟨n + 1, by omega, fun γ hγ => ?_⟩
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := mem_level.mp hγ
  have hle : (p : ℝ) ^ (-(n + 1 : ℕ) : ℤ) ≤ (p : ℝ)⁻¹ ^ n := by
    rw [inv_pow, ← zpow_natCast, ← zpow_neg]
    exact zpow_le_zpow_right₀ one_lt_cast.le (by omega)
  have hγU : (γ : Matrix (Fin 2) (Fin 2) ℚ_[p]) ∈ U := hball <| by
    refine Metric.mem_ball.mpr (lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).mpr fun i =>
      (dist_pi_le_iff (by positivity)).mpr fun j => ?_) hn)
    rw [dist_eq_norm]
    refine le_trans ?_ hle
    fin_cases i <;> fin_cases j
    · exact h0
    · simpa using h1
    · simpa using h2
    · exact h3
  exact SetLike.mem_coe.mp (hUJ ▸ hγU)

/-- **Equivariant maps to functions that vanish near infinity**: let `T` be an equivariant map from
a smooth representation of the matrices of determinant one over `ℚ_[p]` to the functions on the
plane. If, for every open subgroup, there is a ball outside which the images of the invariant
vectors vanish, then all images vanish everywhere but at zero. -/
theorem eq_zero_of_bounded
    (hT : ∀ g φ v, T (π g φ) v = T φ (v ᵥ* (g : Matrix (Fin 2) (Fin 2) ℚ_[p])))
    (hsm : ∀ φ, ∃ J : OpenSubgroup SL(2, ℚ_[p]), ∀ γ ∈ J, π γ φ = φ)
    (hR : ∀ J : OpenSubgroup SL(2, ℚ_[p]), ∃ R : ℝ, ∀ φ, (∀ γ ∈ J, π γ φ = φ) →
      ∀ v, R ≤ ‖v‖ → T φ v = 0) (φ : V) {v : Fin 2 → ℚ_[p]} (hv : v ≠ 0) : T φ v = 0 := by
  have hp0 : 0 < (p : ℝ) := one_pos.trans one_lt_cast
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨J, hJ⟩ := hsm φ
  obtain ⟨m, hm, hmJ⟩ := exists_level_le J
  have hφ (γ) (hγ : γ ∈ level p m 0) : π γ φ = φ := hJ γ (hmJ γ hγ)
  obtain ⟨R, hR⟩ := hR ⟨level p m 0, isOpen_level m⟩
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (max R ‖v‖) (one_lt_cast (p := p))
  have hnp : ‖(p ^ r : ℚ_[p])‖ = ((p : ℝ) ^ r)⁻¹ := by
    rw [norm_pow, Padic.norm_p, inv_pow]
  have hx (i) : ‖p ^ r * v i‖ ≤ 1 := by
    rw [norm_mul, hnp, inv_mul_le_one₀ (by positivity)]
    exact (norm_le_pi_norm v i).trans ((le_max_right _ _).trans hr.le)
  have hε : 0 < (p : ℝ) ^ (-m : ℤ) * ‖v‖ := mul_pos (zpow_pos hp0 _) (norm_pos_iff.mpr hv)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (mul_pos (inv_pos.mpr (pow_pos hp0 r)) hε)
    (inv_lt_one_of_one_lt₀ (one_lt_cast (p := p)))
  let x : Fin 2 → ℤ_[p] := fun i => ⟨p ^ r * v i, hx i⟩
  let w : Fin 2 → ℤ := fun i => (x i).appr n
  have hw : ‖(fun i => (p ^ r : ℚ_[p])⁻¹ * w i) - v‖ ≤ (p : ℝ) ^ (-m : ℤ) * ‖v‖ := by
    refine (pi_norm_le_iff_of_nonneg hε.le).mpr fun i => ?_
    have h4 := (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr ((x i).appr_spec n)
    rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast] at h4
    have h5 : ((fun i => (p ^ r : ℚ_[p])⁻¹ * w i) - v) i =
        -((p ^ r : ℚ_[p])⁻¹ * (p ^ r * v i - (w i : ℚ_[p]))) := by
      rw [Pi.sub_apply]
      field_simp
      ring
    rw [h5, norm_neg, norm_mul, norm_inv, hnp, inv_inv]
    have h6 : ‖p ^ r * v i - (w i : ℚ_[p])‖ ≤ (p : ℝ) ^ (-n : ℤ) := by
      rw [Int.cast_natCast]
      exact h4
    rw [zpow_neg, zpow_natCast, ← inv_pow] at h6
    have h7 := mul_le_mul_of_nonneg_left (h6.trans hn.le) (pow_pos hp0 r).le
    rwa [mul_inv_cancel_left₀ (pow_pos hp0 r).ne'] at h7
  have hw0 : w ≠ 0 := fun h0 => by
    rw [h0] at hw
    have h8 : ‖v‖ ≤ (p : ℝ) ^ (-m : ℤ) * ‖v‖ := by simpa [← Pi.zero_def] using hw
    exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr hv)
      (zpow_lt_one_of_neg₀ one_lt_cast (by omega))).not_ge h8
  rw [← eq_of_norm_sub_le (h := T φ) hm (fun γ hγ v => by rw [← hT, hφ γ hγ]) hv hw]
  exact eq_zero_of_int hT hm (fun φ hφ v hv => hR φ hφ v
    ((le_max_left _ _).trans (hr.le.trans hv))) hφ hw0

end Horocycle

end ComplementaryLemmas.Horocycle
