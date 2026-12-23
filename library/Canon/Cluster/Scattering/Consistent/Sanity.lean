import Canon.Cluster.Scattering.Consistent
import Canon.Cluster.Scattering.Diagram.Sanity
import Canon.Lemmas.Cluster.PathOrdered
import Canon.Lemmas.Cluster.QuantumPentagon
import Canon.Lemmas.Cluster.Scattering.FamilyDiagram
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tests for consistent scattering diagrams

Values of the wall-crossing automorphisms, admissible paths and their crossings in the diagram
of type `A₂`, consistent and inconsistent diagrams, and the diagrams of a seed. The diagram of
one line is consistent for every quantum parameter, and its path-ordered product along a path
that crosses the line is given by the quantum binomial theorem. The two initial walls of type
`A₂` alone are not consistent: two paths with the same end points cross them in the two
orders, and the two crossings do not commute. With the ray of `(1, -1)` the diagram is
consistent for every quantum parameter, by the pentagon identity, and it is a quantum
scattering diagram of the seed of type `A₂`.
-/

namespace Cluster.ConsistentSanity

open Matrix Cluster.WallSanity Cluster.DiagramSanity

section Series

variable {k : Type*} [CommRing k]

/-- A monomial of height `0` is not changed: the product is empty. -/
theorem wallFactor_zero (v : kˣ) (f : PowerSeries k) : wallFactor v f 0 = 1 := by
  simp [wallFactor]

/-- For a monomial of height `1` the product is `f (q⁻¹ X)`. -/
theorem wallFactor_one (v : kˣ) (f : PowerSeries k) :
    wallFactor v f 1 = PowerSeries.rescale ((v⁻¹ : kˣ) : k) f := by
  simp [wallFactor]

/-- For a monomial of height `-1` the product is `f (q X)`. -/
theorem wallFactor_neg_one (v : kˣ) (f : PowerSeries k) :
    wallFactor v f (-1) = PowerSeries.rescale ((v : kˣ) : k) f := by
  simp [wallFactor]

/-- For a monomial of height `2` the product is `f (q⁻¹ X) * f (q⁻³ X)`. -/
theorem wallFactor_two (v : kˣ) (f : PowerSeries k) :
    wallFactor v f 2 = PowerSeries.rescale ((v⁻¹ : kˣ) : k) f *
      PowerSeries.rescale ((v ^ (-3 : ℤ) : kˣ) : k) f := by
  have h : (2 : ℤ).natAbs = 2 := rfl
  simp only [wallFactor, h, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  norm_num

/-- For the wall function `1 + X` and a monomial of height `2` the product is
`(1 + q⁻¹ X) * (1 + q⁻³ X)`, the product by which the quantum dilogarithm of `X` conjugates. -/
theorem wallFactor_two_one_add_X (v : kˣ) :
    wallFactor v (1 + PowerSeries.X : PowerSeries k) 2 =
      (1 + PowerSeries.C ((v⁻¹ : kˣ) : k) * PowerSeries.X) *
        (1 + PowerSeries.C ((v ^ (-3 : ℤ) : kˣ) : k) * PowerSeries.X) := by
  rw [wallFactor_two]
  simp [PowerSeries.rescale_X, mul_comm]

/-- For `q = 1` the product is the power `f ^ |s|` of the commutative theory. -/
theorem wallFactor_one_units (f : PowerSeries k) (s : ℤ) :
    wallFactor (1 : kˣ) f s = f ^ s.natAbs := by
  simp [wallFactor, PowerSeries.rescale_one]

/-- A monomial of height `0` is not changed by a crossing, in either direction. -/
theorem crossingSeries_zero (v : kˣ) (f : PowerSeries k) (σ : SignType) :
    crossingSeries v f 0 σ = 1 := by
  unfold crossingSeries
  rw [wallFactor_zero]
  split_ifs
  · have h := PowerSeries.invOfUnit_mul (1 : PowerSeries k) 1 (by simp)
    rwa [mul_one] at h
  · rfl

/-- Towards the side on which the exponent of the monomial is negative, the crossing
multiplies by the product `wallFactor`. -/
theorem crossingSeries_of_ne (v : kˣ) (f : PowerSeries k) (s : ℤ) {σ : SignType}
    (h : σ ≠ SignType.sign s) : crossingSeries v f s σ = wallFactor v f s :=
  if_neg h

/-- Towards the other side, the crossing divides by the product `wallFactor`. -/
theorem crossingSeries_sign_mul_wallFactor (v : kˣ) {f : PowerSeries k}
    (hf : PowerSeries.constantCoeff f = 1) (s : ℤ) :
    crossingSeries v f s (SignType.sign s) * wallFactor v f s = 1 := by
  unfold crossingSeries
  rw [if_pos rfl]
  exact PowerSeries.invOfUnit_mul _ 1 (by rw [constantCoeff_wallFactor v hf, Units.val_one])

/-- The two crossings of a wall multiply by series that are inverse to each other. -/
theorem crossingSeries_mul_neg (v : kˣ) {f : PowerSeries k}
    (hf : PowerSeries.constantCoeff f = 1) (s : ℤ) {σ : SignType} (hσ : σ ≠ 0) :
    crossingSeries v f s σ * crossingSeries v f s (-σ) = 1 :=
  Cluster.crossingSeries_mul_neg v hf s hσ

/-- For `q = 1` a crossing towards the positive side of a wall multiplies a monomial of height
`s > 0` by `f ^ (-s)`: the rule of the commutative theory. -/
theorem crossingSeries_one_units_mul_pow {f : PowerSeries k}
    (hf : PowerSeries.constantCoeff f = 1) {s : ℤ} (hs : 0 < s) :
    crossingSeries (1 : kˣ) f s 1 * f ^ s.natAbs = 1 := by
  have h := crossingSeries_sign_mul_wallFactor (1 : kˣ) hf s
  rwa [sign_pos hs, wallFactor_one_units] at h

/-- For `q = 1` a crossing towards the negative side of a wall multiplies a monomial of height
`s > 0` by `f ^ s`. -/
theorem crossingSeries_one_units_neg_one (f : PowerSeries k) {s : ℤ} (hs : 0 < s) :
    crossingSeries (1 : kˣ) f s (-1) = f ^ s.natAbs := by
  rw [crossingSeries_of_ne, wallFactor_one_units]
  rw [sign_pos hs]
  decide

end Series

section Crossing

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}
variable {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

/-- The image of `z ^ m` under a wall-crossing starts with `z ^ m` itself. -/
theorem coeff_crossing_zero (W : Wall B k) (v : kˣ) (σ : SignType) (m : ι → ℤ) :
    MvPowerSeries.coeff 0 (W.crossing v σ m) = 1 := by
  have h := W.coeff_crossing_nsmul v σ m 0
  rw [zero_smul] at h
  rw [h]
  have h0 : PowerSeries.coeff 0 (crossingSeries v W.series (wallHeight W.normal m) σ) = 1 := by
    have := X_pow_dvd_crossingSeries_sub_one v (n := 1) W.series_constantCoeff
      (by
        rw [pow_one, PowerSeries.X_dvd_iff, map_sub, W.series_constantCoeff, map_one,
          sub_self])
      (wallHeight W.normal m) σ
    rw [pow_one, PowerSeries.X_dvd_iff, map_sub, map_one, sub_eq_zero] at this
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, this]
  simp [h0]

/-- The coefficient of `z ^ (m + j • p*(n₀))` in the image of `z ^ m` under a wall-crossing is
the coefficient of `X ^ j` of the crossing series, times the power of `v` that reorders
`z ^ m * X ^ j`. -/
theorem coeff_crossing_nsmul (W : Wall B k) (v : kˣ) (σ : SignType) (m : ι → ℤ) (j : ℕ) :
    MvPowerSeries.coeff (j • W.normal) (W.crossing v σ m) =
      ((v ^ ((j : ℤ) * wallHeight W.normal m) : kˣ) : k) *
        PowerSeries.coeff j (crossingSeries v W.series (wallHeight W.normal m) σ) :=
  W.coeff_crossing_nsmul v σ m j

/-- The image of `z ^ m` under a wall-crossing only has terms `z ^ (m + j • p*(n₀))`. -/
theorem coeff_crossing_eq_zero (W : Wall B k) (v : kˣ) (σ : SignType) (m : ι → ℤ)
    {ν : ex →₀ ℕ} (hν : ∀ j : ℕ, ν ≠ j • W.normal) :
    MvPowerSeries.coeff ν (W.crossing v σ m) = 0 :=
  W.coeff_crossing_eq_zero v σ m hν

/-- A monomial of height `0` is fixed by the crossing of a wall. -/
theorem crossing_of_wallHeight_eq_zero (W : Wall B k) (v : kˣ) (σ : SignType) {m : ι → ℤ}
    (h : wallHeight W.normal m = 0) : W.crossing v σ m = 1 := by
  ext ν
  by_cases hν : ∃ j : ℕ, ν = j • W.normal
  · obtain ⟨j, rfl⟩ := hν
    rw [W.coeff_crossing_nsmul, h, crossingSeries_zero, PowerSeries.coeff_one,
      MvPowerSeries.coeff_one]
    by_cases hj : j = 0
    · subst hj
      simp
    · have hne : j • W.normal ≠ 0 := by
        intro h0
        have h2 : j • W.normal = 0 • W.normal := by rw [h0, zero_smul]
        exact hj (W.nsmul_normal_injective h2)
      rw [if_neg hj, if_neg hne, mul_zero]
  · have hν0 : ν ≠ 0 := fun h0 => hν ⟨0, by rw [h0, zero_smul]⟩
    rw [W.coeff_crossing_eq_zero v σ m fun j hj => hν ⟨j, hj⟩, MvPowerSeries.coeff_one,
      if_neg hν0]

/-- A monomial `z ^ m` of height `1` that crosses a wall towards its negative side is mapped
to `z ^ m + c₁ z ^ (m + p*(n₀)) + …`, with `c₁` the linear coefficient of the wall function:
no power of `v` appears. -/
theorem coeff_crossing_normal_of_wallHeight_eq_one (W : Wall B k) (v : kˣ) {m : ι → ℤ}
    (h : wallHeight W.normal m = 1) :
    MvPowerSeries.coeff W.normal (W.crossing v (-1) m) = PowerSeries.coeff 1 W.series := by
  have h1 := W.coeff_crossing_nsmul v (-1) m 1
  rw [one_smul] at h1
  rw [h1, h, crossingSeries_of_ne v _ _ (by rw [sign_pos one_pos]; decide), wallFactor_one,
    PowerSeries.coeff_rescale, ← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
  simp

/-- A monomial `z ^ m` of height `2` that crosses a wall towards its negative side is mapped
to `z ^ m + (q + q⁻¹) c₁ z ^ (m + p*(n₀)) + …`: the quantum integer `[2]` appears. -/
theorem coeff_crossing_normal_of_wallHeight_eq_two (W : Wall B k) (v : kˣ) {m : ι → ℤ}
    (h : wallHeight W.normal m = 2) :
    MvPowerSeries.coeff W.normal (W.crossing v (-1) m) =
      (((v : kˣ) : k) + ((v⁻¹ : kˣ) : k)) * PowerSeries.coeff 1 W.series := by
  have h1 := W.coeff_crossing_nsmul v (-1) m 1
  rw [one_smul] at h1
  rw [h1, h, crossingSeries_of_ne v _ _ (by rw [sign_pos two_pos]; decide), wallFactor_two,
    PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, Finset.sum_cons]
  simp only [Finset.Nat.antidiagonal_zero, Finset.map_singleton, Function.Embedding.coe_prodMap,
    Function.Embedding.coeFn_mk, Prod.map_apply, Nat.succ_eq_add_one, zero_add,
    Finset.sum_singleton, Function.Embedding.refl_apply, PowerSeries.coeff_rescale, pow_zero,
    pow_one, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, W.series_constantCoeff,
    mul_one, Nat.cast_one]
  have e1 : ((v ^ (2 : ℤ) : kˣ) : k) * ((v ^ (-3 : ℤ) : kˣ) : k) = ((v⁻¹ : kˣ) : k) := by
    rw [← Units.val_mul, ← zpow_add]
    norm_num
  have e2 : ((v ^ (2 : ℤ) : kˣ) : k) * ((v⁻¹ : kˣ) : k) = ((v : kˣ) : k) := by
    rw [← Units.val_mul, ← zpow_neg_one, ← zpow_add]
    norm_num
  linear_combination (PowerSeries.coeff 1 W.series) * e1 + (PowerSeries.coeff 1 W.series) * e2

/-- Crossing a wall and crossing it back is the identity. -/
theorem crossingComp_crossing_neg (W : Wall B k) (v : kˣ)
    {σ : SignType} (hσ : σ ≠ 0) :
    crossingComp B (W.crossing v (-σ)) (W.crossing v σ) = fun _ => 1 :=
  W.crossingComp_crossing_neg v hσ

omit [Fintype ι] in
/-- The identity is a unit for the composition of crossings. -/
theorem crossingComp_one (Θ : (ι → ℤ) → MvPowerSeries ex k) :
    crossingComp B (fun _ => 1) Θ = Θ ∧ crossingComp B Θ (fun _ => 1) = Θ :=
  ⟨crossingComp_one_left Θ, crossingComp_one_right Θ⟩

omit [Fintype ι] in
/-- The composition of crossings is associative. -/
theorem crossingComp_assoc (Θ₃ Θ₂ Θ₁ : (ι → ℤ) → MvPowerSeries ex k) :
    crossingComp B Θ₃ (crossingComp B Θ₂ Θ₁) = crossingComp B (crossingComp B Θ₃ Θ₂) Θ₁ :=
  Cluster.crossingComp_assoc Θ₃ Θ₂ Θ₁

end Crossing

section Lists

variable {ι : Type*} [Fintype ι] {ex : Finset ι}
variable {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

/-- A path that meets no wall between its end points has the empty crossing list. -/
theorem isCrossingList_nil (𝔇 : ScatteringDiagram B k) (γ : ℝ → ι → ℝ) (N : ℕ)
    (h : ∀ z : ℝ × Wall B k, ¬ (0 < z.1 ∧ z.1 < 1 ∧ z.2 ∈ 𝔇.walls ∧ z.2.NontrivialAt N ∧
      γ z.1 ∈ z.2.support)) : 𝔇.IsCrossingList γ N [] :=
  ⟨List.nodup_nil, List.Pairwise.nil, fun z => ⟨fun hz => absurd hz List.not_mem_nil,
    fun hz => absurd hz (h z)⟩⟩

/-- A path that meets one wall, once, has the crossing list of this crossing. -/
theorem isCrossingList_singleton (𝔇 : ScatteringDiagram B k) (γ : ℝ → ι → ℝ) (N : ℕ)
    (x : ℝ × Wall B k)
    (h : ∀ z : ℝ × Wall B k, (0 < z.1 ∧ z.1 < 1 ∧ z.2 ∈ 𝔇.walls ∧ z.2.NontrivialAt N ∧
      γ z.1 ∈ z.2.support) ↔ z = x) : 𝔇.IsCrossingList γ N [x] :=
  ⟨List.nodup_singleton x, List.pairwise_singleton _ x, fun z => by
    rw [List.mem_singleton]
    exact (h z).symm⟩

/-- A path with two crossings has the crossing list of the two in the order of time. -/
theorem isCrossingList_pair (𝔇 : ScatteringDiagram B k) (γ : ℝ → ι → ℝ) (N : ℕ)
    (x y : ℝ × Wall B k) (hxy : x.1 < y.1)
    (h : ∀ z : ℝ × Wall B k, (0 < z.1 ∧ z.1 < 1 ∧ z.2 ∈ 𝔇.walls ∧ z.2.NontrivialAt N ∧
      γ z.1 ∈ z.2.support) ↔ z = x ∨ z = y) : 𝔇.IsCrossingList γ N [x, y] := by
  refine ⟨?_, ?_, fun z => ?_⟩
  · rw [List.nodup_cons]
    refine ⟨?_, List.nodup_singleton y⟩
    rw [List.mem_singleton]
    rintro rfl
    exact lt_irrefl _ hxy
  · rw [List.pairwise_cons]
    refine ⟨fun z hz => ?_, List.pairwise_singleton _ y⟩
    rw [List.mem_singleton] at hz
    rw [hz]
    exact hxy.le
  · rw [List.mem_cons, List.mem_singleton]
    exact (h z).symm

/-- A crossing list of a diagram without walls is empty. -/
theorem eq_nil_of_walls_eq_empty {𝔇 : ScatteringDiagram B k}
    (h𝔇 : 𝔇.walls = ∅) {γ : ℝ → ι → ℝ} {N : ℕ} {l : List (ℝ × Wall B k)}
    (hl : 𝔇.IsCrossingList γ N l) : l = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro z hz
  have := ((hl.2.2 z).1 hz).2.2.1
  rw [h𝔇] at this
  exact this

/-- To the order `0` no wall is crossed: every crossing list is empty. -/
theorem eq_nil_of_order_zero {𝔇 : ScatteringDiagram B k} {γ : ℝ → ι → ℝ}
    {l : List (ℝ × Wall B k)} (hl : 𝔇.IsCrossingList γ 0 l) : l = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro z hz
  exact not_nontrivialAt_zero z.2 ((hl.2.2 z).1 hz).2.2.2.1

end Lists

section Consistent

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}
variable {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

omit [DecidableEq ι] in
/-- A constant path is not admissible: admissible paths are immersions. -/
theorem not_isAdmissiblePath_const (𝔇 : ScatteringDiagram B k) (x : ι → ℝ) :
    ¬ 𝔇.IsAdmissiblePath fun _ => x := by
  intro h
  exact h.2.1 0 ⟨le_rfl, zero_le_one⟩ (deriv_const 0 x)

/-- The diagram without walls is consistent. -/
theorem isQuantumConsistent_of_walls_eq_empty (𝔇 : ScatteringDiagram B k) (h𝔇 : 𝔇.walls = ∅)
    (v : kˣ) : 𝔇.IsQuantumConsistent v := by
  intro γ γ' _ _ _ _ ν l l' hl hl' m
  rw [eq_nil_of_walls_eq_empty h𝔇 hl, eq_nil_of_walls_eq_empty h𝔇 hl']
  rfl

/-- A diagram with a single wall, supported on the whole hyperplane of its normal, is
consistent for every quantum parameter: the path-ordered product only depends on the sides of
the hyperplane on which the end points lie. -/
theorem isQuantumConsistent_of_walls_eq_singleton
    (𝔇 : ScatteringDiagram B k) (v : kˣ) {W : Wall B k} (h𝔇 : 𝔇.walls = {W})
    (hsupp : W.support = wallHyperplane W.normal) : 𝔇.IsQuantumConsistent v :=
  𝔇.isQuantumConsistent_of_walls_eq_singleton v h𝔇 hsupp

/-- The path-ordered product along a path that crosses no wall is the identity. -/
theorem pathOrderedProduct_nil (v : kˣ) (γ : ℝ → ι → ℝ) (m : ι → ℤ) :
    pathOrderedProduct v γ ([] : List (ℝ × Wall B k)) m = 1 :=
  rfl

/-- The path-ordered product along a path with one crossing is the wall-crossing automorphism
of the wall, for the direction of the crossing. -/
theorem pathOrderedProduct_singleton (v : kˣ) (γ : ℝ → ι → ℝ) (t : ℝ) (W : Wall B k) :
    pathOrderedProduct v γ [(t, W)] =
      W.crossing v (SignType.sign (intPairing (wallNormal W.normal) (deriv γ t))) := by
  rw [Cluster.pathOrderedProduct_cons, Cluster.pathOrderedProduct_nil, crossingComp_one_left]

end Consistent

section TypeA2

/-- A finite family of integers with an entry `1` has greatest common divisor `1`. -/
theorem gcd_eq_one_of_apply_eq_one {α : Type*} (s : Finset α) (f : α → ℤ) {a : α} (ha : a ∈ s)
    (h : f a = 1) : s.gcd f = 1 := by
  have h1 : s.gcd f ∣ 1 := h ▸ Finset.gcd_dvd ha
  rw [← Finset.normalize_gcd]
  exact normalize_eq_one.2 (isUnit_of_dvd_one h1)

/-- In type `A₂` the value on `x` of the normal covector of `n` is `n₁ x₁ + n₂ x₂`. -/
theorem a2_intPairing_wallNormal (n : ↥(Finset.univ : Finset (Fin 2)) →₀ ℕ) (x : Fin 2 → ℝ) :
    intPairing (wallNormal n) x =
      n ⟨0, Finset.mem_univ 0⟩ * x 0 + n ⟨1, Finset.mem_univ 1⟩ * x 1 := by
  rw [intPairing_eq_sum, Fin.sum_univ_two, a2_wallNormal, a2_wallNormal]
  simp

/-- In type `A₂` the height of `z ^ m` with respect to the first wall is `m₁`. -/
theorem a2_wallHeight_zero (m : Fin 2 → ℤ) : wallHeight (a2e 0) m = m 0 := by
  have h : wallNormal (a2e 0) = ![1, 0] := by
    funext i
    rw [a2_wallNormal]
    fin_cases i <;> simp [a2e]
  rw [wallHeight, h]
  simp [dotProduct, Fin.sum_univ_two]

/-- In type `A₂` the height of `z ^ m` with respect to the second wall is `m₂`. -/
theorem a2_wallHeight_one (m : Fin 2 → ℤ) : wallHeight (a2e 1) m = m 1 := by
  have h : wallNormal (a2e 1) = ![0, 1] := by
    funext i
    rw [a2_wallNormal]
    fin_cases i <;> simp [a2e]
  rw [wallHeight, h]
  simp [dotProduct, Fin.sum_univ_two]

/-- In type `A₂` the height of `z ^ m` with respect to the third wall is `m₁ + m₂`. -/
theorem a2_wallHeight_add (m : Fin 2 → ℤ) :
    wallHeight (a2e 0 + a2e 1) m = m 0 + m 1 := by
  have h : wallNormal (a2e 0 + a2e 1) = ![1, 1] := by
    funext i
    rw [a2_wallNormal]
    fin_cases i <;> simp [a2e]
  rw [wallHeight, h]
  simp [dotProduct, Fin.sum_univ_two]

/-- Crossing the first wall of type `A₂` towards its negative side maps `z ^ (1, 0)` to
`z ^ (1, 0) + z ^ (1, 1)`, for every quantum parameter. -/
theorem a2Wall1_crossing_one (v : ℚˣ) :
    MvPowerSeries.coeff 0 (a2Wall1.crossing v (-1) ![1, 0]) = 1 ∧
      MvPowerSeries.coeff (a2e 0) (a2Wall1.crossing v (-1) ![1, 0]) = 1 ∧
      MvPowerSeries.coeff (2 • a2e 0) (a2Wall1.crossing v (-1) ![1, 0]) = 0 := by
  have hs : wallHeight a2Wall1.normal ![1, 0] = 1 := a2_wallHeight_zero _
  refine ⟨coeff_crossing_zero _ _ _ _, ?_, ?_⟩
  · have h := coeff_crossing_normal_of_wallHeight_eq_one a2Wall1 v hs
    rw [show a2Wall1.normal = a2e 0 from rfl, show a2Wall1.series = 1 + PowerSeries.X from rfl]
      at h
    rw [h]
    simp
  · have h := coeff_crossing_nsmul a2Wall1 v (-1) ![1, 0] 2
    rw [hs, crossingSeries_of_ne v _ _ (by rw [sign_pos one_pos]; decide), wallFactor_one,
      PowerSeries.coeff_rescale, show a2Wall1.series = 1 + PowerSeries.X from rfl] at h
    rw [show a2Wall1.normal = a2e 0 from rfl] at h
    rw [h]
    simp [PowerSeries.coeff_X, PowerSeries.coeff_one]

/-- Crossing the first wall of type `A₂` towards its negative side maps `z ^ (2, 0)` to
`z ^ (2, 0) + (v + v⁻¹) z ^ (2, 1) + z ^ (2, 2)`: the middle coefficient is the quantum
integer `[2]`. -/
theorem a2Wall1_crossing_two (v : ℚˣ) :
    MvPowerSeries.coeff (a2e 0) (a2Wall1.crossing v (-1) ![2, 0]) = (v : ℚ) + ((v⁻¹ : ℚˣ) : ℚ) := by
  have hs : wallHeight a2Wall1.normal ![2, 0] = 2 := a2_wallHeight_zero _
  have h := coeff_crossing_normal_of_wallHeight_eq_two a2Wall1 v hs
  rw [show a2Wall1.normal = a2e 0 from rfl,
    show a2Wall1.series = 1 + PowerSeries.X from rfl] at h
  rw [h]
  simp

/-- The straight path from `(1, 2)` to `(-2, -1)`. -/
noncomputable def diagonalPath : ℝ → Fin 2 → ℝ :=
  fun s => ![1, 2] + s • ![-3, -3]

/-- The straight path from `(1, 2)` to `(-2, -1)` is admissible for the diagram of type
`A₂`. -/
theorem a2Diagram_isAdmissiblePath_diagonalPath : a2Diagram.IsAdmissiblePath diagonalPath := by
  refine a2Diagram.isAdmissiblePath_of_hasDerivAt (γ' := fun _ => ![-3, -3])
    (contDiff_add_smul _ _)
    (fun t => hasDerivAt_add_smul _ _ t) (fun t _ h => ?_) (fun t _ h => ?_) ?_ ?_
    (fun t _ W hW _ => ?_)
  · have := congrFun h 0
    simp at this
  · rw [a2Diagram_singularLocus, Set.mem_singleton_iff] at h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [diagonalPath] at h0 h1
    linarith
  · exact a2_notMem_support_of_pos (by simp [diagonalPath]) (by simp [diagonalPath])
  · rw [a2Diagram_support]
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and]
    refine ⟨⟨by simp [diagonalPath]; norm_num, by simp [diagonalPath]; norm_num⟩,
      fun t ht h => ?_⟩
    have := congrFun h 0
    simp [diagonalPath] at this
    linarith
  · rw [a2_intPairing_wallNormal]
    rcases hW with rfl | rfl | rfl
    · simp [a2Wall1, mkWall, a2e]
    · simp [a2Wall2, mkWall, a2e]
    · simp [a2Wall3, mkWall, a2e]

/-- The straight path from `(1, 2)` to `(-2, -1)` crosses the first wall of type `A₂` at the
time `1 / 3` and the second wall at the time `2 / 3`, and it does not meet the third wall. -/
theorem a2Diagram_isCrossingList_diagonalPath :
    a2Diagram.IsCrossingList diagonalPath 2 [(1 / 3, a2Wall1), (2 / 3, a2Wall2)] := by
  refine isCrossingList_pair _ _ _ _ _ (by norm_num) fun z => ⟨?_, ?_⟩
  · rintro ⟨h0, h1, hW, -, hsupp⟩
    rcases hW with hW | hW | hW
    · left
      rw [hW, a2Wall1_support] at hsupp
      simp [diagonalPath] at hsupp
      exact Prod.ext (by simp; linarith) hW
    · right
      rw [hW, a2Wall2_support] at hsupp
      simp [diagonalPath] at hsupp
      exact Prod.ext (by simp; linarith) hW
    · exfalso
      rw [hW, a2Wall3_support] at hsupp
      obtain ⟨t, ht, h⟩ := hsupp
      have e0 := congrFun h 0
      have e1 := congrFun h 1
      simp [diagonalPath] at e0 e1
      linarith
  · rintro (rfl | rfl)
    · refine ⟨by norm_num, by norm_num, Or.inl rfl, (a2Wall1_nontrivialAt_iff 2).2 (by norm_num),
        ?_⟩
      rw [a2Wall1_support]
      simp [diagonalPath]
    · refine ⟨by norm_num, by norm_num, Or.inr (Or.inl rfl), ?_, ?_⟩
      · refine ⟨1, one_pos, ?_, ?_⟩
        · change 1 * (a2e 1).degree ≤ 2
          simp [a2e]
        · change PowerSeries.coeff 1 (1 + PowerSeries.X : PowerSeries ℚ) ≠ 0
          simp
      · rw [a2Wall2_support]
        simp [diagonalPath]

/-- A path through the origin is not admissible for the diagram of type `A₂`: the origin is a
singular point. -/
theorem a2Diagram_not_isAdmissiblePath_through_zero :
    ¬ a2Diagram.IsAdmissiblePath fun s => ![1, 1] + s • ![-2, -2] := by
  intro h
  refine h.2.2.1 (1 / 2) ⟨by norm_num, by norm_num⟩ ?_
  rw [a2Diagram_singularLocus, Set.mem_singleton_iff]
  funext i
  fin_cases i <;> simp

/-- A path along the first wall is not admissible for the diagram of type `A₂`: it is not
transversal to the wall. -/
theorem a2Diagram_not_isAdmissiblePath_along_wall :
    ¬ a2Diagram.IsAdmissiblePath fun s => ![0, 1] + s • ![0, 1] := by
  intro h
  refine h.2.2.2.1 ?_
  rw [a2Diagram_support]
  left
  left
  simp

/-- The diagram of the first wall of type `A₂` alone is consistent, for every quantum
parameter. -/
theorem isQuantumConsistent_a2Wall1 (v : ℚˣ) :
    (ofFinite {a2Wall1} (Set.toFinite _)).IsQuantumConsistent v :=
  isQuantumConsistent_of_walls_eq_singleton _ v rfl (by simp [a2Wall1, mkWall])

/-- The diagram of the ray of `(1, -1)` alone is not consistent: the straight path from
`(1, 0)` to `(0, -1)` crosses the ray, and a path with the same end points that passes on the
other side of the origin crosses nothing. -/
theorem not_isQuantumConsistent_a2Wall3 (v : ℚˣ) :
    ¬ (ofFinite {a2Wall3} (Set.toFinite _)).IsQuantumConsistent v := by
  intro h
  have hsum : ∀ x : Fin 2 → ℝ, x ∈ a2Wall3.support → x 0 + x 1 = 0 ∧ 0 ≤ x 0 := by
    intro x hx
    rw [a2Wall3_support] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    simp [ht]
  have hsupp : (ofFinite {a2Wall3} (Set.toFinite _)).support = a2Wall3.support := by
    simp [ScatteringDiagram.support, ofFinite]
  -- the straight path
  have hγ : (ofFinite {a2Wall3} (Set.toFinite _)).IsAdmissiblePath
      fun s : ℝ => ![1, 0] + s • ![-1, -1] := by
    refine ScatteringDiagram.isAdmissiblePath_of_hasDerivAt _ (γ' := fun _ => ![-1, -1])
      (contDiff_add_smul _ _) (fun t => hasDerivAt_add_smul _ _ t) (fun t _ h => ?_)
      (fun t _ h => ?_) ?_ ?_ (fun t _ W hW _ => ?_)
    · have := congrFun h 0
      simp at this
    · rw [singularLocus_ofFinite_a2Wall3, Set.mem_singleton_iff] at h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      linarith
    · rw [hsupp]
      intro h
      have := (hsum _ h).1
      simp at this
    · rw [hsupp]
      intro h
      have := (hsum _ h).1
      simp at this
    · rw [a2_intPairing_wallNormal, Set.mem_singleton_iff.1 hW]
      simp [a2Wall3, mkWall, a2e]
  -- the path on the other side of the origin
  have hγ' : (ofFinite {a2Wall3} (Set.toFinite _)).IsAdmissiblePath
      fun s : ℝ => ![1, 0] + s • ![-1, -1] + (s * (1 - s)) • ![-4, 4] := by
    refine ScatteringDiagram.isAdmissiblePath_of_hasDerivAt _
      (γ' := fun t => ![-1, -1] + (1 - 2 * t) • ![-4, 4])
      (contDiff_add_smul_add_smul _ _ _) (fun t => hasDerivAt_add_smul_add_smul _ _ _ t)
      (fun t _ h => ?_) (fun t _ h => ?_) ?_ ?_ (fun t _ W hW hmem => ?_)
    · have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      linarith
    · rw [singularLocus_ofFinite_a2Wall3, Set.mem_singleton_iff] at h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      nlinarith
    · rw [hsupp]
      intro h
      have := (hsum _ h).1
      simp at this
    · rw [hsupp]
      intro h
      have := (hsum _ h).1
      simp at this
    · exfalso
      rw [Set.mem_singleton_iff.1 hW] at hmem
      obtain ⟨h1, h2⟩ := hsum _ hmem
      simp at h1 h2
      nlinarith
  -- the crossing lists
  have hl : (ofFinite {a2Wall3} (Set.toFinite _)).IsCrossingList
      (fun s : ℝ => ![1, 0] + s • ![-1, -1]) (a2e 0 + a2e 1).degree [(1 / 2, a2Wall3)] := by
    refine isCrossingList_singleton _ _ _ _ fun z => ⟨?_, ?_⟩
    · rintro ⟨-, -, hW, -, hmem⟩
      have hW' : z.2 = a2Wall3 := hW
      rw [hW'] at hmem
      have := (hsum _ hmem).1
      simp at this
      exact Prod.ext (by simp; linarith) hW'
    · rintro rfl
      refine ⟨by norm_num, by norm_num, rfl, (a2Wall3_nontrivialAt_iff _).2 ?_, ?_⟩
      · simp [a2e]
      · rw [a2Wall3_support]
        refine ⟨1 / 2, by norm_num, ?_⟩
        funext i
        fin_cases i <;> simp
        norm_num
  have hl' : (ofFinite {a2Wall3} (Set.toFinite _)).IsCrossingList
      (fun s : ℝ => ![1, 0] + s • ![-1, -1] + (s * (1 - s)) • ![-4, 4]) (a2e 0 + a2e 1).degree
      [] := by
    refine isCrossingList_nil _ _ _ ?_
    rintro z ⟨-, -, hW, -, hmem⟩
    have hW' : z.2 = a2Wall3 := hW
    rw [hW'] at hmem
    obtain ⟨h1, h2⟩ := hsum _ hmem
    simp at h1 h2
    nlinarith
  have key := h _ _ hγ hγ' (by simp) (by simp) (a2e 0 + a2e 1) _ _ hl hl' ![1, 0]
  rw [pathOrderedProduct_singleton, pathOrderedProduct_nil] at key
  have hsign : SignType.sign (intPairing (wallNormal a2Wall3.normal)
      (deriv (fun s : ℝ => ![1, 0] + s • ![-1, -1]) (1 / 2))) = -1 := by
    rw [(hasDerivAt_add_smul _ _ _).deriv, a2_intPairing_wallNormal, sign_eq_neg_one_iff]
    simp [a2Wall3, mkWall, a2e]
  have hs : wallHeight a2Wall3.normal ![1, 0] = 1 := by
    rw [show a2Wall3.normal = a2e 0 + a2e 1 from rfl, a2_wallHeight_add]
    simp
  rw [hsign, show a2e 0 + a2e 1 = a2Wall3.normal from rfl,
    coeff_crossing_normal_of_wallHeight_eq_one a2Wall3 v hs, MvPowerSeries.coeff_one,
    show a2Wall3.series = 1 + PowerSeries.X from rfl] at key
  have hne : a2Wall3.normal ≠ 0 := normal_ne_zero a2Wall3
  simp [hne] at key

/-- The value on `x` of the normal covector of the first wall of type `A₂` is `x₁`. -/
theorem a2Wall1_intPairing (x : Fin 2 → ℝ) :
    intPairing (wallNormal a2Wall1.normal) x = x 0 := by
  rw [a2_intPairing_wallNormal]
  simp [a2Wall1, mkWall, a2e]

/-- The value on `x` of the normal covector of the second wall of type `A₂` is `x₂`. -/
theorem a2Wall2_intPairing (x : Fin 2 → ℝ) :
    intPairing (wallNormal a2Wall2.normal) x = x 1 := by
  rw [a2_intPairing_wallNormal]
  simp [a2Wall2, mkWall, a2e]

/-- The value on `x` of the normal covector of the third wall of type `A₂` is `x₁ + x₂`. -/
theorem a2Wall3_intPairing (x : Fin 2 → ℝ) :
    intPairing (wallNormal a2Wall3.normal) x = x 0 + x 1 := by
  rw [a2_intPairing_wallNormal]
  simp [a2Wall3, mkWall, a2e]

/-- The second wall of type `A₂`, of degree `1`, is non-trivial from the order `1` on. -/
theorem a2Wall2_nontrivialAt_iff (N : ℕ) : a2Wall2.NontrivialAt N ↔ 1 ≤ N := by
  have hdeg : a2Wall2.normal.degree = 1 := by
    change (a2e 1).degree = 1
    simp [a2e]
  constructor
  · rintro ⟨j, hj, hjN, -⟩
    rw [hdeg] at hjN
    omega
  · intro h
    refine ⟨1, one_pos, by rw [hdeg]; omega, ?_⟩
    change PowerSeries.coeff 1 (1 + PowerSeries.X : PowerSeries ℚ) ≠ 0
    simp

/-- The family of series attached to a point of the plane off the walls of the diagram of type
`A₂`, in terms of the signs `s₀`, `s₁`, `s₂` of `x₁`, `x₂` and `x₁ + x₂` at the point: the
composite of the crossings, towards the negative sides, of the walls that a path from the
positive chamber to the point crosses. -/
noncomputable def a2Potential (v : ℚˣ) (s₀ s₁ s₂ : SignType) :
    (Fin 2 → ℤ) → MvPowerSeries (Finset.univ : Finset (Fin 2)) ℚ :=
  if s₀ = 1 then
    if s₁ = 1 then fun _ => 1
    else if s₂ = 1 then a2Wall2.crossing v (-1)
    else crossingComp a2B (a2Wall3.crossing v (-1)) (a2Wall2.crossing v (-1))
  else if s₁ = 1 then a2Wall1.crossing v (-1)
  else crossingComp a2B (a2Wall2.crossing v (-1)) (a2Wall1.crossing v (-1))

/-- Crossing a wall of type `A₂` towards its negative side and back is the identity. -/
theorem a2_crossingComp_one_neg_one (W : Wall a2B ℚ) (v : ℚˣ) :
    crossingComp a2B (W.crossing v 1) (W.crossing v (-1)) = fun _ => 1 := by
  have h := crossingComp_crossing_neg W v (σ := -1) (by decide)
  rwa [neg_neg] at h

/-- Crossing a wall of type `A₂` towards its positive side and back is the identity. -/
theorem a2_crossingComp_neg_one_one (W : Wall a2B ℚ) (v : ℚˣ) :
    crossingComp a2B (W.crossing v (-1)) (W.crossing v 1) = fun _ => 1 :=
  crossingComp_crossing_neg W v (σ := 1) (by decide)

/-- The families `a2Potential` of the two sides of the first wall of type `A₂` differ by the
crossing of this wall, when the crossings satisfy the pentagon identity: here `σ` is the sign
of `x₁` after the crossing and `ε` is the common sign of `x₂` and `x₁ + x₂`. -/
theorem a2Potential_crossing_a2Wall1 (v : ℚˣ)
    (h : crossingComp a2B (a2Wall1.crossing v (-1))
        (crossingComp a2B (a2Wall3.crossing v (-1)) (a2Wall2.crossing v (-1))) =
      crossingComp a2B (a2Wall2.crossing v (-1)) (a2Wall1.crossing v (-1)))
    {σ ε : SignType} (hσ : σ ≠ 0) (hε : ε ≠ 0) :
    a2Potential v σ ε ε = crossingComp a2B (a2Wall1.crossing v σ) (a2Potential v (-σ) ε ε) := by
  cases σ
  · exact absurd rfl hσ
  · cases ε
    · exact absurd rfl hε
    · change crossingComp a2B (a2Wall2.crossing v (-1)) (a2Wall1.crossing v (-1)) =
        crossingComp a2B (a2Wall1.crossing v (-1))
          (crossingComp a2B (a2Wall3.crossing v (-1)) (a2Wall2.crossing v (-1)))
      exact h.symm
    · change a2Wall1.crossing v (-1) = crossingComp a2B (a2Wall1.crossing v (-1)) fun _ => 1
      rw [crossingComp_one_right]
  · cases ε
    · exact absurd rfl hε
    · change crossingComp a2B (a2Wall3.crossing v (-1)) (a2Wall2.crossing v (-1)) =
        crossingComp a2B (a2Wall1.crossing v 1)
          (crossingComp a2B (a2Wall2.crossing v (-1)) (a2Wall1.crossing v (-1)))
      rw [← h, Cluster.crossingComp_assoc, a2_crossingComp_one_neg_one, crossingComp_one_left]
    · change (fun _ => 1) = crossingComp a2B (a2Wall1.crossing v 1) (a2Wall1.crossing v (-1))
      rw [a2_crossingComp_one_neg_one]

/-- The families `a2Potential` of the two sides of the second wall of type `A₂` differ by the
crossing of this wall: here `σ` is the sign of `x₂` after the crossing and `ε` is the common
sign of `x₁` and `x₁ + x₂`. -/
theorem a2Potential_crossing_a2Wall2 (v : ℚˣ) {σ ε : SignType} (hσ : σ ≠ 0) (hε : ε ≠ 0) :
    a2Potential v ε σ ε = crossingComp a2B (a2Wall2.crossing v σ) (a2Potential v ε (-σ) ε) := by
  cases σ
  · exact absurd rfl hσ
  · cases ε
    · exact absurd rfl hε
    · rfl
    · change a2Wall2.crossing v (-1) = crossingComp a2B (a2Wall2.crossing v (-1)) fun _ => 1
      rw [crossingComp_one_right]
  · cases ε
    · exact absurd rfl hε
    · change a2Wall1.crossing v (-1) = crossingComp a2B (a2Wall2.crossing v 1)
        (crossingComp a2B (a2Wall2.crossing v (-1)) (a2Wall1.crossing v (-1)))
      rw [Cluster.crossingComp_assoc, a2_crossingComp_one_neg_one, crossingComp_one_left]
    · change (fun _ => 1) = crossingComp a2B (a2Wall2.crossing v 1) (a2Wall2.crossing v (-1))
      rw [a2_crossingComp_one_neg_one]

/-- The families `a2Potential` of the two sides of the third wall of type `A₂` differ by the
crossing of this wall: here `σ` is the sign of `x₁ + x₂` after the crossing. -/
theorem a2Potential_crossing_a2Wall3 (v : ℚˣ) {σ : SignType} (hσ : σ ≠ 0) :
    a2Potential v 1 (-1) σ =
      crossingComp a2B (a2Wall3.crossing v σ) (a2Potential v 1 (-1) (-σ)) := by
  cases σ
  · exact absurd rfl hσ
  · rfl
  · change a2Wall2.crossing v (-1) = crossingComp a2B (a2Wall3.crossing v 1)
      (crossingComp a2B (a2Wall3.crossing v (-1)) (a2Wall2.crossing v (-1)))
    rw [Cluster.crossingComp_assoc, a2_crossingComp_one_neg_one, crossingComp_one_left]

/-- Every family `a2Potential` has an inverse: the composite of the crossings back. -/
theorem a2Potential_exists_inverse (v : ℚˣ) (s₀ s₁ s₂ : SignType) :
    ∃ G' : (Fin 2 → ℤ) → MvPowerSeries (Finset.univ : Finset (Fin 2)) ℚ,
      crossingComp a2B (a2Potential v s₀ s₁ s₂) G' = fun _ => 1 := by
  have key : ∀ W W' : Wall a2B ℚ, crossingComp a2B
      (crossingComp a2B (W.crossing v (-1)) (W'.crossing v (-1)))
      (crossingComp a2B (W'.crossing v 1) (W.crossing v 1)) = fun _ => 1 := by
    intro W W'
    rw [← Cluster.crossingComp_assoc, Cluster.crossingComp_assoc (W'.crossing v (-1)),
      a2_crossingComp_neg_one_one, crossingComp_one_left, a2_crossingComp_neg_one_one]
  unfold a2Potential
  split_ifs
  · exact ⟨fun _ => 1, crossingComp_one_left _⟩
  · exact ⟨a2Wall2.crossing v 1, a2_crossingComp_neg_one_one _ v⟩
  · exact ⟨_, key a2Wall3 a2Wall2⟩
  · exact ⟨a2Wall1.crossing v 1, a2_crossingComp_neg_one_one _ v⟩
  · exact ⟨_, key a2Wall2 a2Wall1⟩

/-- The family `a2Potential` depends on the sign of `x₁ + x₂` only below the first quadrant and
to the right of the third one. -/
theorem a2Potential_congr (v : ℚˣ) {s₀ s₁ : SignType} (h : ¬ (s₀ = 1 ∧ s₁ ≠ 1))
    (s₂ s₂' : SignType) : a2Potential v s₀ s₁ s₂ = a2Potential v s₀ s₁ s₂' := by
  unfold a2Potential
  by_cases h0 : s₀ = 1
  · have h1 : s₁ = 1 := by
      by_contra h1
      exact h ⟨h0, h1⟩
    rw [if_pos h0, if_pos h1, if_pos h0, if_pos h1]
  · rw [if_neg h0, if_neg h0]

/-- Up to an order to which the third wall of type `A₂` is trivial, the family `a2Potential`
does not depend on the sign of `x₁ + x₂`. -/
theorem a2Potential_agreeTo (v : ℚˣ) {N : ℕ} (hN : ¬ a2Wall3.NontrivialAt N)
    (s₀ s₁ s₂ s₂' : SignType) :
    AgreeTo N (a2Potential v s₀ s₁ s₂) (a2Potential v s₀ s₁ s₂') := by
  have key : ∀ s : SignType, AgreeTo N (a2Potential v s₀ s₁ s) (a2Potential v s₀ s₁ 1) := by
    intro s
    by_cases hs : s = 1
    · rw [hs]
      exact AgreeTo.refl N _
    · by_cases h : s₀ = 1 ∧ s₁ ≠ 1
      · have h3 : AgreeTo N (a2Wall3.crossing v (-1)) fun _ => 1 :=
          fun m ν hν => a2Wall3.coeff_crossing_of_not_nontrivialAt v (-1) m hN hν
        have h4 := AgreeTo.crossingComp (B := a2B) h3 (AgreeTo.refl N (a2Wall2.crossing v (-1)))
        rw [crossingComp_one_left] at h4
        unfold a2Potential
        rw [if_pos h.1, if_neg h.2, if_neg hs, if_pos h.1, if_neg h.2, if_pos rfl]
        exact h4
      · rw [a2Potential_congr v h s 1]
        exact AgreeTo.refl N _
  exact (key s₂).trans (key s₂').symm

/-- A point lies on the third wall of type `A₂` exactly when `x₁ + x₂ = 0` and `x₁ ≥ 0`. -/
theorem a2Wall3_mem_support_iff (x : Fin 2 → ℝ) :
    x ∈ a2Wall3.support ↔ x 0 + x 1 = 0 ∧ 0 ≤ x 0 := by
  rw [a2Wall3_support]
  constructor
  · rintro ⟨t, ht, rfl⟩
    simp [ht]
  · rintro ⟨h1, h2⟩
    refine ⟨x 0, h2, ?_⟩
    funext i
    fin_cases i
    · simp
    · simp
      linarith

/-- A real function that is continuous at `t` and does not vanish there keeps its sign near
`t`. -/
theorem eventually_sign_eq_of_ne_zero {f : ℝ → ℝ} {t : ℝ} (hf : ContinuousAt f t)
    (h : f t ≠ 0) : ∀ᶠ s in nhds t, SignType.sign (f s) = SignType.sign (f t) := by
  have h2 : Filter.Tendsto (fun s => SignType.sign (f s)) (nhds t)
      (nhds (SignType.sign (f t))) := (continuousAt_sign_of_ne_zero h).tendsto.comp hf.tendsto
  rw [nhds_discrete SignType, Filter.tendsto_pure] at h2
  exact h2

/-- The diagram of type `A₂`, with its two lines and the ray of `(1, -1)`, is consistent for
the quantum parameter `v` as soon as the three crossings towards the negative sides satisfy
the pentagon identity: crossing the second wall, then the ray, then the first wall is the same
as crossing the first wall and then the second. These are the two ways around the origin from
the first quadrant to the third. -/
theorem a2Diagram_isQuantumConsistent_of_pentagon (v : ℚˣ)
    (h : crossingComp a2B (a2Wall1.crossing v (-1))
        (crossingComp a2B (a2Wall3.crossing v (-1)) (a2Wall2.crossing v (-1))) =
      crossingComp a2B (a2Wall2.crossing v (-1)) (a2Wall1.crossing v (-1))) :
    a2Diagram.IsQuantumConsistent v := by
  have hwalls : ∀ W ∈ a2Diagram.walls, W = a2Wall1 ∨ W = a2Wall2 ∨ W = a2Wall3 :=
    fun W hW => hW
  have hm1 : ∀ x : Fin 2 → ℝ, x ∈ a2Wall1.support ↔ x 0 = 0 := fun x => by
    rw [a2Wall1_support]
    rfl
  have hm2 : ∀ x : Fin 2 → ℝ, x ∈ a2Wall2.support ↔ x 1 = 0 := fun x => by
    rw [a2Wall2_support]
    rfl
  have hzero : ∀ x : Fin 2 → ℝ, x 0 = 0 → x 1 = 0 → x = 0 := by
    intro x h0 h1
    funext i
    fin_cases i
    · exact h0
    · exact h1
  refine a2Diagram.isQuantumConsistent_of_potential v ?_ fun N => ?_
  · -- two distinct walls meet in the origin only
    intro W hW W' hW' hne x hx
    rw [a2Diagram_singularLocus, Set.mem_singleton_iff]
    obtain ⟨hx1, hx2⟩ := hx
    rcases hwalls W hW with rfl | rfl | rfl <;> rcases hwalls W' hW' with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact hzero x ((hm1 x).1 hx1) ((hm2 x).1 hx2)
    · have h3 := ((a2Wall3_mem_support_iff x).1 hx2).1
      have h1 := (hm1 x).1 hx1
      exact hzero x h1 (by linarith)
    · exact hzero x ((hm1 x).1 hx2) ((hm2 x).1 hx1)
    · exact absurd rfl hne
    · have h3 := ((a2Wall3_mem_support_iff x).1 hx2).1
      have h2 := (hm2 x).1 hx1
      exact hzero x (by linarith) h2
    · have h3 := ((a2Wall3_mem_support_iff x).1 hx1).1
      have h1 := (hm1 x).1 hx2
      exact hzero x h1 (by linarith)
    · have h3 := ((a2Wall3_mem_support_iff x).1 hx1).1
      have h2 := (hm2 x).1 hx2
      exact hzero x (by linarith) h2
    · exact absurd rfl hne
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · -- to the order `0` no wall is crossed
      exact ⟨fun _ _ => 1, fun _ => ⟨fun _ => 1, crossingComp_one_left _⟩, fun γ _ =>
        ⟨fun _ _ _ _ _ _ => AgreeTo.refl 0 _,
          fun t _ W _ hW0 _ => absurd hW0 (not_nontrivialAt_zero W)⟩⟩
    · refine ⟨fun x => a2Potential v (SignType.sign (x 0)) (SignType.sign (x 1))
        (SignType.sign (x 0 + x 1)), fun x => a2Potential_exists_inverse v _ _ _,
        fun γ hγ => ⟨?_, ?_⟩⟩
      · -- the family is constant along a path that meets no wall
        intro a b _ hab _ hoff
        have hc0 : Continuous fun s => γ s 0 := by
          have h := continuous_intPairing_comp (wallNormal a2Wall1.normal)
            (hγ.1.differentiable (by simp))
          simpa only [a2Wall1_intPairing] using h
        have hc1 : Continuous fun s => γ s 1 := by
          have h := continuous_intPairing_comp (wallNormal a2Wall2.normal)
            (hγ.1.differentiable (by simp))
          simpa only [a2Wall2_intPairing] using h
        have h0 : ∀ t ∈ Set.Icc a b, γ t 0 ≠ 0 := fun t ht h0 =>
          hoff t ht a2Wall1 (Or.inl rfl) ((a2Wall1_nontrivialAt_iff N).2 hN) ((hm1 _).2 h0)
        have h1 : ∀ t ∈ Set.Icc a b, γ t 1 ≠ 0 := fun t ht h1 =>
          hoff t ht a2Wall2 (Or.inr (Or.inl rfl)) ((a2Wall2_nontrivialAt_iff N).2 hN)
            ((hm2 _).2 h1)
        have hs0 : ∀ t ∈ Set.Icc a b, SignType.sign (γ a 0) = SignType.sign (γ t 0) := by
          intro t ht
          refine TransversalZeros.sign_eq_of_forall_ne_zero hc0.continuousOn fun w hw => h0 w ?_
          rw [Set.uIcc_of_le ht.1] at hw
          exact ⟨hw.1, hw.2.trans ht.2⟩
        have hs1 : ∀ t ∈ Set.Icc a b, SignType.sign (γ a 1) = SignType.sign (γ t 1) := by
          intro t ht
          refine TransversalZeros.sign_eq_of_forall_ne_zero hc1.continuousOn fun w hw => h1 w ?_
          rw [Set.uIcc_of_le ht.1] at hw
          exact ⟨hw.1, hw.2.trans ht.2⟩
        have hb : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
        change AgreeTo N (a2Potential v (SignType.sign (γ a 0)) (SignType.sign (γ a 1))
          (SignType.sign (γ a 0 + γ a 1))) (a2Potential v (SignType.sign (γ b 0))
          (SignType.sign (γ b 1)) (SignType.sign (γ b 0 + γ b 1)))
        rw [← hs0 b hb, ← hs1 b hb]
        by_cases hN3 : a2Wall3.NontrivialAt N
        · by_cases hq : SignType.sign (γ a 0) = 1 ∧ SignType.sign (γ a 1) ≠ 1
          · have h2 : ∀ t ∈ Set.Icc a b, γ t 0 + γ t 1 ≠ 0 := by
              intro t ht h2
              refine hoff t ht a2Wall3 (Or.inr (Or.inr rfl)) hN3
                ((a2Wall3_mem_support_iff _).2 ⟨h2, ?_⟩)
              have h3 := hs0 t ht
              rw [hq.1] at h3
              exact (sign_eq_one_iff.1 h3.symm).le
            have hs2 : SignType.sign (γ a 0 + γ a 1) = SignType.sign (γ b 0 + γ b 1) :=
              TransversalZeros.sign_eq_of_forall_ne_zero (hc0.add hc1).continuousOn
                fun w hw => h2 w (by rwa [Set.uIcc_of_le hab] at hw)
            rw [hs2]
            exact AgreeTo.refl N _
          · rw [a2Potential_congr v hq _ (SignType.sign (γ b 0 + γ b 1))]
            exact AgreeTo.refl N _
        · exact a2Potential_agreeTo v hN3 _ _ _ _
      · -- the family changes by the crossing of the wall at every crossing
        intro t ht W hW _ htsupp
        have htmem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
        have hne0 : γ t ≠ 0 := fun h0 => hγ.2.2.1 t htmem (by
          rw [a2Diagram_singularLocus, h0]
          rfl)
        have hdiff : DifferentiableAt ℝ γ t := hγ.1.differentiable (by simp) t
        have hd0 : HasDerivAt (fun s => γ s 0) (deriv γ t 0) t := by
          have h := hasDerivAt_intPairing_comp (wallNormal a2Wall1.normal) hdiff
          simpa only [a2Wall1_intPairing] using h
        have hd1 : HasDerivAt (fun s => γ s 1) (deriv γ t 1) t := by
          have h := hasDerivAt_intPairing_comp (wallNormal a2Wall2.normal) hdiff
          simpa only [a2Wall2_intPairing] using h
        have hd2 : HasDerivAt (fun s => γ s 0 + γ s 1) (deriv γ t 0 + deriv γ t 1) t :=
          hd0.add hd1
        have htrans := hγ.2.2.2.2.2 t htmem W hW htsupp
        rcases hwalls W hW with rfl | rfl | rfl
        · -- the first wall
          rw [a2Wall1_intPairing] at htrans
          have hz : γ t 0 = 0 := (hm1 _).1 htsupp
          have h1ne : γ t 1 ≠ 0 := fun h1 => hne0 (hzero _ hz h1)
          have h2eq : γ t 0 + γ t 1 = γ t 1 := by rw [hz, zero_add]
          have e1 := eventually_sign_eq_of_ne_zero hd1.continuousAt h1ne
          have e2 := eventually_sign_eq_of_ne_zero hd2.continuousAt (by rwa [h2eq])
          obtain ⟨δ, hδ, hleft, hright⟩ := exists_delta_of_eventually
            ((TransversalZeros.eventually_sign_eq_left hd0 hz htrans).and
              ((e1.and e2).filter_mono nhdsWithin_le_nhds))
            ((TransversalZeros.eventually_sign_eq_right hd0 hz htrans).and
              ((e1.and e2).filter_mono nhdsWithin_le_nhds))
          refine ⟨δ, hδ, fun s s' hs1 hs2 hs'1 hs'2 => ?_⟩
          obtain ⟨l0, l1, l2⟩ := hleft s hs1 hs2
          obtain ⟨r0, r1, r2⟩ := hright s' hs'1 hs'2
          change AgreeTo N (a2Potential v (SignType.sign (γ s' 0)) (SignType.sign (γ s' 1))
            (SignType.sign (γ s' 0 + γ s' 1))) (crossingComp a2B (a2Wall1.crossing v
            (SignType.sign (intPairing (wallNormal a2Wall1.normal) (deriv γ t))))
            (a2Potential v (SignType.sign (γ s 0)) (SignType.sign (γ s 1))
            (SignType.sign (γ s 0 + γ s 1))))
          rw [a2Wall1_intPairing, l0, l1, l2, r0, r1, r2, h2eq,
            ← a2Potential_crossing_a2Wall1 v h (sign_ne_zero.2 htrans) (sign_ne_zero.2 h1ne)]
          exact AgreeTo.refl N _
        · -- the second wall
          rw [a2Wall2_intPairing] at htrans
          have hz : γ t 1 = 0 := (hm2 _).1 htsupp
          have h0ne : γ t 0 ≠ 0 := fun h0 => hne0 (hzero _ h0 hz)
          have h2eq : γ t 0 + γ t 1 = γ t 0 := by rw [hz, add_zero]
          have e0 := eventually_sign_eq_of_ne_zero hd0.continuousAt h0ne
          have e2 := eventually_sign_eq_of_ne_zero hd2.continuousAt (by rwa [h2eq])
          obtain ⟨δ, hδ, hleft, hright⟩ := exists_delta_of_eventually
            ((TransversalZeros.eventually_sign_eq_left hd1 hz htrans).and
              ((e0.and e2).filter_mono nhdsWithin_le_nhds))
            ((TransversalZeros.eventually_sign_eq_right hd1 hz htrans).and
              ((e0.and e2).filter_mono nhdsWithin_le_nhds))
          refine ⟨δ, hδ, fun s s' hs1 hs2 hs'1 hs'2 => ?_⟩
          obtain ⟨l1, l0, l2⟩ := hleft s hs1 hs2
          obtain ⟨r1, r0, r2⟩ := hright s' hs'1 hs'2
          change AgreeTo N (a2Potential v (SignType.sign (γ s' 0)) (SignType.sign (γ s' 1))
            (SignType.sign (γ s' 0 + γ s' 1))) (crossingComp a2B (a2Wall2.crossing v
            (SignType.sign (intPairing (wallNormal a2Wall2.normal) (deriv γ t))))
            (a2Potential v (SignType.sign (γ s 0)) (SignType.sign (γ s 1))
            (SignType.sign (γ s 0 + γ s 1))))
          rw [a2Wall2_intPairing, l0, l1, l2, r0, r1, r2, h2eq,
            ← a2Potential_crossing_a2Wall2 v (sign_ne_zero.2 htrans) (sign_ne_zero.2 h0ne)]
          exact AgreeTo.refl N _
        · -- the ray
          rw [a2Wall3_intPairing] at htrans
          obtain ⟨hz, hge⟩ := (a2Wall3_mem_support_iff _).1 htsupp
          have h0pos : 0 < γ t 0 := by
            rcases eq_or_lt_of_le hge with h0 | h0
            · exact absurd (hzero _ h0.symm (by linarith)) hne0
            · exact h0
          have h1neg : γ t 1 < 0 := by linarith
          have e0 := eventually_sign_eq_of_ne_zero hd0.continuousAt h0pos.ne'
          have e1 := eventually_sign_eq_of_ne_zero hd1.continuousAt h1neg.ne
          obtain ⟨δ, hδ, hleft, hright⟩ := exists_delta_of_eventually
            ((TransversalZeros.eventually_sign_eq_left hd2 hz htrans).and
              ((e0.and e1).filter_mono nhdsWithin_le_nhds))
            ((TransversalZeros.eventually_sign_eq_right hd2 hz htrans).and
              ((e0.and e1).filter_mono nhdsWithin_le_nhds))
          refine ⟨δ, hδ, fun s s' hs1 hs2 hs'1 hs'2 => ?_⟩
          obtain ⟨l2, l0, l1⟩ := hleft s hs1 hs2
          obtain ⟨r2, r0, r1⟩ := hright s' hs'1 hs'2
          change AgreeTo N (a2Potential v (SignType.sign (γ s' 0)) (SignType.sign (γ s' 1))
            (SignType.sign (γ s' 0 + γ s' 1))) (crossingComp a2B (a2Wall3.crossing v
            (SignType.sign (intPairing (wallNormal a2Wall3.normal) (deriv γ t))))
            (a2Potential v (SignType.sign (γ s 0)) (SignType.sign (γ s 1))
            (SignType.sign (γ s 0 + γ s 1))))
          rw [a2Wall3_intPairing, l0, l1, l2, r0, r1, r2, sign_pos h0pos, sign_neg h1neg,
            ← a2Potential_crossing_a2Wall3 v (sign_ne_zero.2 htrans)]
          exact AgreeTo.refl N _

section TwoPaths

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}
variable {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

omit [Fintype ι] in
/-- If the first of two maps fixes the monomial `z ^ m`, then their composite maps `z ^ m` as
the second one does. -/
theorem coeff_crossingComp_of_eq_one (Θ₂ Θ₁ : (ι → ℤ) → MvPowerSeries ex k) {m : ι → ℤ}
    (h : Θ₁ m = 1) (ν : ex →₀ ℕ) :
    MvPowerSeries.coeff ν (crossingComp B Θ₂ Θ₁ m) = MvPowerSeries.coeff ν (Θ₂ m) := by
  classical
  rw [coeff_crossingComp, h, Finset.sum_eq_single (0, ν)]
  · simp [wallExponent_zero]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    have ha : a ≠ 0 := by
      rintro rfl
      exact hne (by simpa using hab)
    simp [MvPowerSeries.coeff_one, ha]
  · intro h'
    exact absurd (Finset.mem_antidiagonal.2 (zero_add ν)) h'

/-- The composite of the crossings of two walls at an exponent `ν` that is a sum of multiples
of the two normals in one way only, `ν = i₀ • n₁ + j₀ • n₂`: the coefficient of the composite
is the product of the coefficient of the first crossing at `i₀ • n₁` and of the coefficient of
the second crossing, of the monomial so reached, at `j₀ • n₂`. -/
theorem coeff_crossingComp_crossing (W₁ W₂ : Wall B k) (v : kˣ) (σ₁ σ₂ : SignType)
    (m : ι → ℤ) {ν : ex →₀ ℕ} {i₀ j₀ : ℕ} (hν : i₀ • W₁.normal + j₀ • W₂.normal = ν)
    (huniq : ∀ i j : ℕ, i • W₁.normal + j • W₂.normal = ν → i = i₀ ∧ j = j₀) :
    MvPowerSeries.coeff ν (crossingComp B (W₂.crossing v σ₂) (W₁.crossing v σ₁) m) =
      MvPowerSeries.coeff (i₀ • W₁.normal) (W₁.crossing v σ₁ m) *
        MvPowerSeries.coeff (j₀ • W₂.normal)
          (W₂.crossing v σ₂ (m + wallExponent B (i₀ • W₁.normal))) := by
  rw [coeff_crossingComp, Finset.sum_eq_single (i₀ • W₁.normal, j₀ • W₂.normal)]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    by_contra h0
    obtain ⟨h1, h2⟩ := ne_zero_and_ne_zero_of_mul h0
    obtain ⟨i, hi⟩ := W₁.exists_eq_nsmul_of_coeff_crossing_ne_zero v σ₁ m h1
    obtain ⟨j, hj⟩ := W₂.exists_eq_nsmul_of_coeff_crossing_ne_zero v σ₂ _ h2
    simp only at hi hj hab
    subst hi hj
    obtain ⟨rfl, rfl⟩ := huniq i j hab
    exact hne rfl
  · intro h'
    exact absurd (Finset.mem_antidiagonal.2 hν) h'

/-- A monomial `z ^ m` of height `-1` that crosses a wall towards its negative side is mapped
to `z ^ m - c₁ z ^ (m + p*(n₀)) + …`, with `c₁` the linear coefficient of the wall function:
the crossing divides by the wall function, and no power of `v` appears. -/
theorem coeff_crossing_normal_of_wallHeight_eq_neg_one (W : Wall B k) (v : kˣ) {m : ι → ℤ}
    (h : wallHeight W.normal m = -1) :
    MvPowerSeries.coeff W.normal (W.crossing v (-1) m) = -PowerSeries.coeff 1 W.series := by
  have h1 := W.coeff_crossing_nsmul v (-1) m 1
  rw [one_smul] at h1
  have hinv := crossingSeries_sign_mul_wallFactor v W.series_constantCoeff (-1)
  have hsign : SignType.sign (-1 : ℤ) = -1 := sign_neg (by norm_num)
  rw [hsign, wallFactor_neg_one] at hinv
  have hc := congrArg (PowerSeries.coeff 1) hinv
  have h0 : PowerSeries.constantCoeff (crossingSeries v W.series (-1) (-1)) = 1 := by
    have h2 := congrArg PowerSeries.constantCoeff hinv
    rw [map_mul, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply
      (PowerSeries.rescale _ _), PowerSeries.coeff_rescale, pow_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, W.series_constantCoeff, mul_one] at h2
    exact h2
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, Finset.sum_cons] at hc
  simp only [Finset.Nat.antidiagonal_zero, Finset.map_singleton, Function.Embedding.coe_prodMap,
    Function.Embedding.coeFn_mk, Prod.map_apply, Nat.succ_eq_add_one, zero_add,
    Finset.sum_singleton, Function.Embedding.refl_apply, PowerSeries.coeff_rescale, pow_zero,
    pow_one, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, W.series_constantCoeff,
    mul_one, h0, PowerSeries.coeff_one] at hc
  rw [h1, h]
  have e : ((v ^ (((1 : ℕ) : ℤ) * -1) : kˣ) : k) * ((v : kˣ) : k) = 1 := by
    rw [← Units.val_mul]
    simp
  simp only [Nat.cast_one] at e ⊢
  have hc' : PowerSeries.coeff 1 (crossingSeries v W.series (-1) (-1)) =
      -(((v : kˣ) : k) * PowerSeries.coeff 1 W.series) := by
    simp at hc
    linear_combination hc
  rw [hc']
  linear_combination (-PowerSeries.coeff 1 W.series) * e

end General

/-- The path from `(1, 2)` to `(-2, -1)` that passes below the origin, through the fourth
quadrant: the straight path `diagonalPath`, pushed aside. -/
noncomputable def lowerPath : ℝ → Fin 2 → ℝ :=
  fun s => ![1, 2] + s • ![-3, -3] + (s * (1 - s)) • ![9 / 2, -2]

/-- The first coordinate along the straight path. -/
theorem diagonalPath_apply_zero (s : ℝ) : diagonalPath s 0 = 1 - 3 * s := by
  simp [diagonalPath]
  ring

/-- The second coordinate along the straight path. -/
theorem diagonalPath_apply_one (s : ℝ) : diagonalPath s 1 = 2 - 3 * s := by
  simp [diagonalPath]
  ring

/-- The first coordinate along the lower path. -/
theorem lowerPath_apply_zero (s : ℝ) :
    lowerPath s 0 = -(1 / 2) * ((3 * s - 2) * (3 * s + 1)) := by
  simp [lowerPath]
  ring

/-- The second coordinate along the lower path. -/
theorem lowerPath_apply_one (s : ℝ) : lowerPath s 1 = (2 * s - 1) * (s - 2) := by
  simp [lowerPath]
  ring

/-- The lower path meets the line `x₁ = 0` at the time `2 / 3` only. -/
theorem lowerPath_apply_zero_eq_zero_iff {s : ℝ} (hs : 0 ≤ s) :
    lowerPath s 0 = 0 ↔ s = 2 / 3 := by
  rw [lowerPath_apply_zero]
  constructor
  · intro h
    have h' : (3 * s - 2) * (3 * s + 1) = 0 := by linarith
    rcases mul_eq_zero.1 h' with h1 | h1 <;> linarith
  · rintro rfl
    norm_num

/-- The lower path meets the line `x₂ = 0` at the time `1 / 2` only. -/
theorem lowerPath_apply_one_eq_zero_iff {s : ℝ} (hs : s ≤ 1) :
    lowerPath s 1 = 0 ↔ s = 1 / 2 := by
  rw [lowerPath_apply_one]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h1 | h1 <;> linarith
  · rintro rfl
    norm_num

/-- The velocity of the straight path. -/
theorem hasDerivAt_diagonalPath (t : ℝ) : HasDerivAt diagonalPath ![-3, -3] t :=
  hasDerivAt_add_smul _ _ t

/-- The velocity of the lower path. -/
theorem hasDerivAt_lowerPath (t : ℝ) :
    HasDerivAt lowerPath (![-3, -3] + (1 - 2 * t) • ![9 / 2, -2]) t :=
  hasDerivAt_add_smul_add_smul _ _ _ t

/-- A point lies on the fourth wall of type `A₂`, the ray of `(-1, 1)`, exactly when
`x₁ + x₂ = 0` and `x₁ ≤ 0`. -/
theorem a2Wall4_mem_support_iff (x : Fin 2 → ℝ) :
    x ∈ a2Wall4.support ↔ x 0 + x 1 = 0 ∧ x 0 ≤ 0 := by
  rw [a2Wall4_support]
  constructor
  · rintro ⟨t, ht, rfl⟩
    simp [ht]
  · rintro ⟨h1, h2⟩
    refine ⟨x 1, by linarith, ?_⟩
    funext i
    fin_cases i
    · simp
      linarith
    · simp

/-- The value on `x` of the normal covector of the fourth wall of type `A₂` is `x₁ + x₂`. -/
theorem a2Wall4_intPairing (x : Fin 2 → ℝ) :
    intPairing (wallNormal a2Wall4.normal) x = x 0 + x 1 := by
  rw [a2_intPairing_wallNormal]
  simp [a2Wall4, mkWall, a2e]

/-- The relative boundary of the ray of `(-1, 1)` is the origin. -/
theorem a2Wall4_intrinsicFrontier : intrinsicFrontier ℝ a2Wall4.support = {0} := by
  have h : a2Wall4.support = {x : Fin 2 → ℝ | ![1, 1] ⬝ᵥ x = 0 ∧
      ∀ a ∈ ({![-1, 0]} : Finset (Fin 2 → ℝ)), 0 ≤ a ⬝ᵥ x} := by
    ext x
    rw [a2Wall4_mem_support_iff]
    simp only [Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq, vec2_dotProduct,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero, neg_mul,
      Left.nonneg_neg_iff]
  rw [h, intrinsicFrontier_polyhedralCone (p := ![-1, 1]) _ _ (by simp) (by simp)]
  ext x
  simp only [Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq, exists_eq_left, vec2_dotProduct,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero, neg_mul,
    Left.nonneg_neg_iff, neg_eq_zero, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h1, -⟩, h3⟩
    funext i
    fin_cases i
    · simpa using h3
    · simp
      linarith
  · rintro rfl
    simp

/-- The singular locus of a diagram of type `A₂` whose walls are among the two lines and the
two rays of the antidiagonal is contained in the origin. -/
theorem singularLocus_subset_of_walls (𝔇 : ScatteringDiagram a2B ℚ)
    (hwalls : ∀ W ∈ 𝔇.walls, W = a2Wall1 ∨ W = a2Wall2 ∨ W = a2Wall3 ∨ W = a2Wall4) :
    𝔇.singularLocus ⊆ {0} := by
  intro x hx
  rw [Set.mem_singleton_iff]
  simp only [ScatteringDiagram.singularLocus, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq,
    exists_prop] at hx
  rcases hx with ⟨W, hW, hx⟩ | ⟨W₁, -, W₂, -, hx, h⟩
  · rcases hwalls W hW with rfl | rfl | rfl | rfl
    · rw [a2Wall1_intrinsicFrontier] at hx
      exact absurd hx (Set.notMem_empty x)
    · rw [a2Wall2_intrinsicFrontier] at hx
      exact absurd hx (Set.notMem_empty x)
    · rw [a2Wall3_intrinsicFrontier] at hx
      exact hx
    · rw [a2Wall4_intrinsicFrontier] at hx
      exact hx
  · exact eq_zero_of_finrank_span_add_two hx h

/-- A point with non-zero coordinates off the antidiagonal lies on none of the two lines and
the two rays of the antidiagonal. -/
theorem notMem_support_of_walls (𝔇 : ScatteringDiagram a2B ℚ)
    (hwalls : ∀ W ∈ 𝔇.walls, W = a2Wall1 ∨ W = a2Wall2 ∨ W = a2Wall3 ∨ W = a2Wall4)
    {x : Fin 2 → ℝ} (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) (h2 : x 0 + x 1 ≠ 0) : x ∉ 𝔇.support := by
  rw [mem_support_iff]
  rintro ⟨W, hW, hx⟩
  rcases hwalls W hW with rfl | rfl | rfl | rfl
  · rw [a2Wall1_support] at hx
    exact h0 hx
  · rw [a2Wall2_support] at hx
    exact h1 hx
  · exact h2 ((a2Wall3_mem_support_iff x).1 hx).1
  · exact h2 ((a2Wall4_mem_support_iff x).1 hx).1

/-- The straight path from `(1, 2)` to `(-2, -1)` is admissible for every diagram of type `A₂`
whose walls are among the two lines and the two rays of the antidiagonal. -/
theorem isAdmissiblePath_diagonalPath (𝔇 : ScatteringDiagram a2B ℚ)
    (hwalls : ∀ W ∈ 𝔇.walls, W = a2Wall1 ∨ W = a2Wall2 ∨ W = a2Wall3 ∨ W = a2Wall4) :
    𝔇.IsAdmissiblePath diagonalPath := by
  refine 𝔇.isAdmissiblePath_of_hasDerivAt (γ' := fun _ => ![-3, -3]) (contDiff_add_smul _ _)
    hasDerivAt_diagonalPath (fun t _ h => ?_) (fun t _ h => ?_) ?_ ?_ (fun t _ W hW _ => ?_)
  · have := congrFun h 0
    simp at this
  · have h' := singularLocus_subset_of_walls 𝔇 hwalls h
    rw [Set.mem_singleton_iff] at h'
    have e0 := congrFun h' 0
    have e1 := congrFun h' 1
    rw [diagonalPath_apply_zero] at e0
    rw [diagonalPath_apply_one] at e1
    simp at e0 e1
    linarith
  · refine notMem_support_of_walls 𝔇 hwalls ?_ ?_ ?_ <;>
      simp only [diagonalPath_apply_zero, diagonalPath_apply_one] <;> norm_num
  · refine notMem_support_of_walls 𝔇 hwalls ?_ ?_ ?_ <;>
      simp only [diagonalPath_apply_zero, diagonalPath_apply_one] <;> norm_num
  · rcases hwalls W hW with rfl | rfl | rfl | rfl
    · rw [a2Wall1_intPairing]
      simp
    · rw [a2Wall2_intPairing]
      simp
    · rw [a2Wall3_intPairing]
      norm_num
    · rw [a2Wall4_intPairing]
      norm_num

/-- The lower path from `(1, 2)` to `(-2, -1)` is admissible for every diagram of type `A₂`
whose walls are among the two lines and the two rays of the antidiagonal. -/
theorem isAdmissiblePath_lowerPath (𝔇 : ScatteringDiagram a2B ℚ)
    (hwalls : ∀ W ∈ 𝔇.walls, W = a2Wall1 ∨ W = a2Wall2 ∨ W = a2Wall3 ∨ W = a2Wall4) :
    𝔇.IsAdmissiblePath lowerPath := by
  refine 𝔇.isAdmissiblePath_of_hasDerivAt
    (γ' := fun t => ![-3, -3] + (1 - 2 * t) • ![9 / 2, -2]) (contDiff_add_smul_add_smul _ _ _)
    hasDerivAt_lowerPath (fun t ht h => ?_) (fun t ht h => ?_) ?_ ?_ (fun t ht W hW hmem => ?_)
  · have h1 := congrFun h 1
    simp at h1
    linarith [ht.2]
  · have h' := singularLocus_subset_of_walls 𝔇 hwalls h
    rw [Set.mem_singleton_iff] at h'
    have e0 := (lowerPath_apply_zero_eq_zero_iff ht.1).1 (congrFun h' 0)
    have e1 := (lowerPath_apply_one_eq_zero_iff ht.2).1 (congrFun h' 1)
    linarith
  · refine notMem_support_of_walls 𝔇 hwalls ?_ ?_ ?_ <;>
      simp only [lowerPath_apply_zero, lowerPath_apply_one] <;> norm_num
  · refine notMem_support_of_walls 𝔇 hwalls ?_ ?_ ?_ <;>
      simp only [lowerPath_apply_zero, lowerPath_apply_one] <;> norm_num
  · rcases hwalls W hW with rfl | rfl | rfl | rfl
    · rw [a2Wall1_intPairing]
      rw [a2Wall1_support] at hmem
      have e0 := (lowerPath_apply_zero_eq_zero_iff ht.1).1 hmem
      rw [e0]
      norm_num
    · rw [a2Wall2_intPairing]
      rw [a2Wall2_support] at hmem
      have e1 := (lowerPath_apply_one_eq_zero_iff ht.2).1 hmem
      rw [e1]
      norm_num
    · rw [a2Wall3_intPairing]
      simp
      linarith [ht.1, ht.2]
    · rw [a2Wall4_intPairing]
      simp
      linarith [ht.1, ht.2]

/-- The path-ordered product along a path with two crossings: the first crossing, then the
second. -/
theorem pathOrderedProduct_pair {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}
    {B : Matrix ι ex ℤ} {k : Type*} [CommRing k] (v : kˣ) (γ : ℝ → ι → ℝ)
    (t₁ t₂ : ℝ) (W₁ W₂ : Wall B k) :
    pathOrderedProduct v γ [(t₁, W₁), (t₂, W₂)] =
      crossingComp B
        (W₂.crossing v (SignType.sign (intPairing (wallNormal W₂.normal) (deriv γ t₂))))
        (W₁.crossing v (SignType.sign (intPairing (wallNormal W₁.normal) (deriv γ t₁)))) := by
  rw [Cluster.pathOrderedProduct_cons, pathOrderedProduct_singleton]

/-- Along the straight path from `(1, 2)` to `(-2, -1)` the first coordinate decreases. -/
theorem sign_deriv_diagonalPath_a2Wall1 (t : ℝ) :
    SignType.sign (intPairing (wallNormal a2Wall1.normal) (deriv diagonalPath t)) =
      -1 := by
  rw [(hasDerivAt_diagonalPath t).deriv, a2Wall1_intPairing, sign_eq_neg_one_iff]
  simp

/-- Along the straight path from `(1, 2)` to `(-2, -1)` the second coordinate decreases. -/
theorem sign_deriv_diagonalPath_a2Wall2 (t : ℝ) :
    SignType.sign (intPairing (wallNormal a2Wall2.normal) (deriv diagonalPath t)) =
      -1 := by
  rw [(hasDerivAt_diagonalPath t).deriv, a2Wall2_intPairing, sign_eq_neg_one_iff]
  simp

/-- The lower path crosses the line `x₂ = 0` downwards. -/
theorem sign_deriv_lowerPath_a2Wall2 :
    SignType.sign (intPairing (wallNormal a2Wall2.normal) (deriv lowerPath (1 / 2))) =
      -1 := by
  rw [(hasDerivAt_lowerPath _).deriv, a2Wall2_intPairing, sign_eq_neg_one_iff]
  norm_num

/-- The lower path crosses the line `x₁ = 0` to the left. -/
theorem sign_deriv_lowerPath_a2Wall1 :
    SignType.sign (intPairing (wallNormal a2Wall1.normal) (deriv lowerPath (2 / 3))) =
      -1 := by
  rw [(hasDerivAt_lowerPath _).deriv, a2Wall1_intPairing, sign_eq_neg_one_iff]
  norm_num

/-- The diagram of the single wall `x₁ = 0` of type `A₂`, with the wall function `1 + X`, is
consistent for every quantum parameter `v`. The straight path from `(1, 2)` to `(-2, -1)` is
admissible for it and crosses its wall once, towards the negative side, and the path-ordered
product along this path maps `z ^ (2, 0)` to `z ^ (2, 0) + (v + v⁻¹) z ^ (2, 1) + z ^ (2, 2)`:
the quantum binomial theorem, with the quantum integer `[2]` as the middle coefficient. -/
theorem isQuantumConsistent_a2Wall1_pathOrderedProduct (v : ℚˣ) :
    (ofFinite {a2Wall1} (Set.toFinite _)).IsQuantumConsistent v ∧
      (ofFinite {a2Wall1} (Set.toFinite _)).IsAdmissiblePath diagonalPath ∧
      (ofFinite {a2Wall1} (Set.toFinite _)).IsCrossingList diagonalPath 2 [(1 / 3, a2Wall1)] ∧
      pathOrderedProduct v diagonalPath [(1 / 3, a2Wall1)] = a2Wall1.crossing v (-1) ∧
      MvPowerSeries.coeff 0 (a2Wall1.crossing v (-1) ![2, 0]) = 1 ∧
      MvPowerSeries.coeff (a2e 0) (a2Wall1.crossing v (-1) ![2, 0]) =
        (v : ℚ) + ((v⁻¹ : ℚˣ) : ℚ) ∧
      MvPowerSeries.coeff (2 • a2e 0) (a2Wall1.crossing v (-1) ![2, 0]) = 1 := by
  refine ⟨isQuantumConsistent_a2Wall1 v, isAdmissiblePath_diagonalPath _ fun W hW => Or.inl hW,
    ?_, ?_, coeff_crossing_zero _ _ _ _, a2Wall1_crossing_two v, ?_⟩
  · refine isCrossingList_singleton _ _ _ _ fun z => ⟨?_, ?_⟩
    · rintro ⟨-, -, hW, -, hsupp⟩
      have hW' : z.2 = a2Wall1 := hW
      rw [hW', a2Wall1_support] at hsupp
      have e : diagonalPath z.1 0 = 0 := hsupp
      rw [diagonalPath_apply_zero] at e
      exact Prod.ext (by simp; linarith) hW'
    · rintro rfl
      refine ⟨by norm_num, by norm_num, rfl, (a2Wall1_nontrivialAt_iff 2).2 (by norm_num), ?_⟩
      rw [a2Wall1_support]
      change diagonalPath (1 / 3) 0 = 0
      rw [diagonalPath_apply_zero]
      norm_num
  · rw [pathOrderedProduct_singleton, sign_deriv_diagonalPath_a2Wall1]
  · have hs : wallHeight a2Wall1.normal ![2, 0] = 2 := a2_wallHeight_zero _
    have h := coeff_crossing_nsmul a2Wall1 v (-1) ![2, 0] 2
    rw [hs, crossingSeries_of_ne v _ _ (by rw [sign_pos two_pos]; decide),
      show a2Wall1.series = 1 + PowerSeries.X from rfl, wallFactor_two_one_add_X,
      show a2Wall1.normal = a2e 0 from rfl] at h
    have hc : PowerSeries.coeff 2 ((1 + PowerSeries.C ((v⁻¹ : ℚˣ) : ℚ) * PowerSeries.X) *
        (1 + PowerSeries.C ((v ^ (-3 : ℤ) : ℚˣ) : ℚ) * PowerSeries.X)) =
        ((v⁻¹ * v ^ (-3 : ℤ) : ℚˣ) : ℚ) := by
      have e : (1 + PowerSeries.C ((v⁻¹ : ℚˣ) : ℚ) * PowerSeries.X) *
          (1 + PowerSeries.C ((v ^ (-3 : ℤ) : ℚˣ) : ℚ) * PowerSeries.X) =
          1 + PowerSeries.C (((v⁻¹ : ℚˣ) : ℚ) + ((v ^ (-3 : ℤ) : ℚˣ) : ℚ)) * PowerSeries.X +
            PowerSeries.C ((v⁻¹ * v ^ (-3 : ℤ) : ℚˣ) : ℚ) * PowerSeries.X ^ 2 := by
        rw [Units.val_mul, map_mul, map_add]
        ring
      rw [e, map_add, map_add, PowerSeries.coeff_one, if_neg (by norm_num),
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X, if_neg (by norm_num),
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_pos rfl]
      ring
    rw [h, hc, ← Units.val_mul, ← Units.val_one]
    congr 1
    rw [← zpow_neg_one, ← zpow_add, ← zpow_add]
    norm_num

/-- The straight path from `(1, 2)` to `(-2, -1)` crosses the first of the two initial walls
of type `A₂` at the time `1 / 3` and the second at the time `2 / 3`. -/
theorem a2Initial_isCrossingList_diagonalPath {N : ℕ} (hN : 1 ≤ N) :
    a2Initial.IsCrossingList diagonalPath N [(1 / 3, a2Wall1), (2 / 3, a2Wall2)] := by
  refine isCrossingList_pair _ _ _ _ _ (by norm_num) fun z => ⟨?_, ?_⟩
  · rintro ⟨-, -, hW, -, hsupp⟩
    rcases hW with hW | hW
    · left
      rw [hW, a2Wall1_support] at hsupp
      have e : diagonalPath z.1 0 = 0 := hsupp
      rw [diagonalPath_apply_zero] at e
      exact Prod.ext (by simp; linarith) hW
    · right
      rw [hW, a2Wall2_support] at hsupp
      have e : diagonalPath z.1 1 = 0 := hsupp
      rw [diagonalPath_apply_one] at e
      exact Prod.ext (by simp; linarith) hW
  · rintro (rfl | rfl)
    · refine ⟨by norm_num, by norm_num, Or.inl rfl, (a2Wall1_nontrivialAt_iff N).2 hN, ?_⟩
      rw [a2Wall1_support]
      change diagonalPath (1 / 3) 0 = 0
      rw [diagonalPath_apply_zero]
      norm_num
    · refine ⟨by norm_num, by norm_num, Or.inr rfl, (a2Wall2_nontrivialAt_iff N).2 hN, ?_⟩
      rw [a2Wall2_support]
      change diagonalPath (2 / 3) 1 = 0
      rw [diagonalPath_apply_one]
      norm_num

/-- The lower path from `(1, 2)` to `(-2, -1)` crosses the second of the two initial walls of
type `A₂` at the time `1 / 2` and the first at the time `2 / 3`. -/
theorem a2Initial_isCrossingList_lowerPath {N : ℕ} (hN : 1 ≤ N) :
    a2Initial.IsCrossingList lowerPath N [(1 / 2, a2Wall2), (2 / 3, a2Wall1)] := by
  refine isCrossingList_pair _ _ _ _ _ (by norm_num) fun z => ⟨?_, ?_⟩
  · rintro ⟨h0, h1, hW, -, hsupp⟩
    rcases hW with hW | hW
    · right
      rw [hW, a2Wall1_support] at hsupp
      exact Prod.ext ((lowerPath_apply_zero_eq_zero_iff h0.le).1 hsupp) hW
    · left
      rw [hW, a2Wall2_support] at hsupp
      exact Prod.ext ((lowerPath_apply_one_eq_zero_iff h1.le).1 hsupp) hW
  · rintro (rfl | rfl)
    · refine ⟨by norm_num, by norm_num, Or.inr rfl, (a2Wall2_nontrivialAt_iff N).2 hN, ?_⟩
      rw [a2Wall2_support]
      exact (lowerPath_apply_one_eq_zero_iff (by norm_num)).2 rfl
    · refine ⟨by norm_num, by norm_num, Or.inl rfl, (a2Wall1_nontrivialAt_iff N).2 hN, ?_⟩
      rw [a2Wall1_support]
      exact (lowerPath_apply_zero_eq_zero_iff (by norm_num)).2 rfl

/-- In type `A₂` the exponent `e₁ + e₂` is a sum of multiples of `e₁` and `e₂` in one way. -/
theorem a2e_nsmul_add_nsmul_eq_iff (i j : ℕ) :
    i • a2e 0 + j • a2e 1 = a2e 0 + a2e 1 ↔ i = 1 ∧ j = 1 := by
  constructor
  · intro h
    have h0 := DFunLike.congr_fun h ⟨0, Finset.mem_univ 0⟩
    have h1 := DFunLike.congr_fun h ⟨1, Finset.mem_univ 1⟩
    simp [a2e] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩
    rw [one_smul, one_smul]

/-- The two initial walls of type `A₂` without the ray do not form a consistent diagram, for
any quantum parameter: the straight path from `(1, 2)` to `(-2, -1)` crosses the first wall and
then the second, the lower path with the same end points crosses the second wall and then the
first, and the two path-ordered products map `z ^ (1, 0)` to series with the coefficients `1`
and `0` at `z ^ (0, 1)`: the crossings of the two lines do not commute. -/
theorem not_isQuantumConsistent_a2Initial (v : ℚˣ) : ¬ a2Initial.IsQuantumConsistent v := by
  intro h
  have hwalls : ∀ W ∈ a2Initial.walls,
      W = a2Wall1 ∨ W = a2Wall2 ∨ W = a2Wall3 ∨ W = a2Wall4 := by
    rintro W (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have hdeg : 1 ≤ (a2e 0 + a2e 1).degree := by simp [a2e]
  have key := h diagonalPath lowerPath (isAdmissiblePath_diagonalPath _ hwalls)
    (isAdmissiblePath_lowerPath _ hwalls) (by simp [diagonalPath, lowerPath])
    (by simp [diagonalPath, lowerPath]) (a2e 0 + a2e 1) _ _
    (a2Initial_isCrossingList_diagonalPath hdeg) (a2Initial_isCrossingList_lowerPath hdeg)
    ![1, 0]
  rw [pathOrderedProduct_pair, pathOrderedProduct_pair, sign_deriv_diagonalPath_a2Wall1,
    sign_deriv_diagonalPath_a2Wall2, sign_deriv_lowerPath_a2Wall1, sign_deriv_lowerPath_a2Wall2]
    at key
  -- the first wall, then the second
  have hl : MvPowerSeries.coeff (a2e 0 + a2e 1) (crossingComp a2B (a2Wall2.crossing v (-1))
      (a2Wall1.crossing v (-1)) ![1, 0]) = 1 := by
    rw [coeff_crossingComp_crossing a2Wall1 a2Wall2 v (-1) (-1) ![1, 0] (i₀ := 1) (j₀ := 1)
      (by rw [one_smul, one_smul]; rfl) fun i j hij => (a2e_nsmul_add_nsmul_eq_iff i j).1 hij,
      one_smul, one_smul]
    have hs : wallHeight a2Wall2.normal (![1, 0] + wallExponent a2B a2Wall1.normal) =
        1 := by
      rw [show a2Wall2.normal = a2e 1 from rfl, show a2Wall1.normal = a2e 0 from rfl,
        a2_wallHeight_one, a2_wallExponent]
      simp [a2e]
    rw [show a2Wall1.normal = a2e 0 from rfl, (a2Wall1_crossing_one v).2.1, one_mul,
      show a2e 0 = a2Wall1.normal from rfl, coeff_crossing_normal_of_wallHeight_eq_one a2Wall2 v hs,
      show a2Wall2.series = 1 + PowerSeries.X from rfl]
    simp
  -- the second wall, then the first
  have hr : MvPowerSeries.coeff (a2e 0 + a2e 1) (crossingComp a2B (a2Wall1.crossing v (-1))
      (a2Wall2.crossing v (-1)) ![1, 0]) = 0 := by
    rw [coeff_crossingComp_of_eq_one _ _ (crossing_of_wallHeight_eq_zero a2Wall2 v (-1)
      (by rw [show a2Wall2.normal = a2e 1 from rfl, a2_wallHeight_one]; simp))]
    refine coeff_crossing_eq_zero a2Wall1 v (-1) _ fun j hj => ?_
    have h1 := DFunLike.congr_fun hj ⟨1, Finset.mem_univ 1⟩
    rw [show a2Wall1.normal = a2e 0 from rfl] at h1
    simp [a2e] at h1
  rw [hl, hr] at key
  exact one_ne_zero key

/-- The two initial walls of type `A₂` without the ray, seen along two paths from `(1, 2)` to
`(-2, -1)`, both admissible: the straight path crosses the first wall, at the time `1 / 3`,
and then the second, at the time `2 / 3`; the lower path crosses the second wall, at the time
`1 / 2`, and then the first, at the time `2 / 3`. The crossings of the two lines do not
commute, and the diagram is not consistent, for any quantum parameter. -/
theorem not_isQuantumConsistent_a2Initial_crossingLists (v : ℚˣ) :
    a2Initial.IsAdmissiblePath diagonalPath ∧ a2Initial.IsAdmissiblePath lowerPath ∧
      diagonalPath 0 = lowerPath 0 ∧ diagonalPath 1 = lowerPath 1 ∧
      a2Initial.IsCrossingList diagonalPath 2 [(1 / 3, a2Wall1), (2 / 3, a2Wall2)] ∧
      a2Initial.IsCrossingList lowerPath 2 [(1 / 2, a2Wall2), (2 / 3, a2Wall1)] ∧
      ¬ a2Initial.IsQuantumConsistent v := by
  have hwalls : ∀ W ∈ a2Initial.walls,
      W = a2Wall1 ∨ W = a2Wall2 ∨ W = a2Wall3 ∨ W = a2Wall4 := by
    rintro W (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  exact ⟨isAdmissiblePath_diagonalPath _ hwalls, isAdmissiblePath_lowerPath _ hwalls,
    by simp [diagonalPath, lowerPath], by simp [diagonalPath, lowerPath],
    a2Initial_isCrossingList_diagonalPath (by norm_num),
    a2Initial_isCrossingList_lowerPath (by norm_num), not_isQuantumConsistent_a2Initial v⟩

/-- A path with three crossings has the crossing list of the three in the order of time. -/
theorem isCrossingList_triple {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
    {k : Type*} [CommRing k] (𝔇 : ScatteringDiagram B k) (γ : ℝ → ι → ℝ)
    (N : ℕ) (x y w : ℝ × Wall B k) (hxy : x.1 < y.1) (hyw : y.1 < w.1)
    (h : ∀ z : ℝ × Wall B k, (0 < z.1 ∧ z.1 < 1 ∧ z.2 ∈ 𝔇.walls ∧ z.2.NontrivialAt N ∧
      γ z.1 ∈ z.2.support) ↔ z = x ∨ z = y ∨ z = w) : 𝔇.IsCrossingList γ N [x, y, w] := by
  have hxy' : x ≠ y := fun e => (ne_of_lt hxy) (congrArg Prod.fst e)
  have hyw' : y ≠ w := fun e => (ne_of_lt hyw) (congrArg Prod.fst e)
  have hxw' : x ≠ w := fun e => (ne_of_lt (hxy.trans hyw)) (congrArg Prod.fst e)
  refine ⟨?_, ?_, fun z => ?_⟩
  · simp [hxy', hyw', hxw']
  · simp [hxy.le, hyw.le, (hxy.trans hyw).le]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact (h z).symm

/-- The path-ordered product along a path with three crossings: the first crossing, then the
second, then the third. -/
theorem pathOrderedProduct_triple {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}
    {B : Matrix ι ex ℤ} {k : Type*} [CommRing k] (v : kˣ) (γ : ℝ → ι → ℝ)
    (t₁ t₂ t₃ : ℝ) (W₁ W₂ W₃ : Wall B k) :
    pathOrderedProduct v γ [(t₁, W₁), (t₂, W₂), (t₃, W₃)] =
      crossingComp B (crossingComp B
          (W₃.crossing v (SignType.sign (intPairing (wallNormal W₃.normal) (deriv γ t₃))))
          (W₂.crossing v (SignType.sign (intPairing (wallNormal W₂.normal) (deriv γ t₂)))))
        (W₁.crossing v (SignType.sign (intPairing (wallNormal W₁.normal) (deriv γ t₁)))) := by
  rw [Cluster.pathOrderedProduct_cons, pathOrderedProduct_pair]

/-- The fourth wall of type `A₂`, of degree `2`, is non-trivial from the order `2` on. -/
theorem a2Wall4_nontrivialAt_iff (N : ℕ) : a2Wall4.NontrivialAt N ↔ 2 ≤ N := by
  have hdeg : a2Wall4.normal.degree = 2 := by
    change (a2e 0 + a2e 1).degree = 2
    simp [a2e]
  constructor
  · rintro ⟨j, hj, hjN, -⟩
    rw [hdeg] at hjN
    omega
  · intro h
    refine ⟨1, one_pos, by rw [hdeg]; omega, ?_⟩
    change PowerSeries.coeff 1 (1 + PowerSeries.X : PowerSeries ℚ) ≠ 0
    simp

/-- Along the straight path from `(1, 2)` to `(-2, -1)` the sum of the coordinates
decreases. -/
theorem sign_deriv_diagonalPath_a2Wall4 (t : ℝ) :
    SignType.sign (intPairing (wallNormal a2Wall4.normal) (deriv diagonalPath t)) =
      -1 := by
  rw [(hasDerivAt_diagonalPath t).deriv, a2Wall4_intPairing, sign_eq_neg_one_iff]
  norm_num

/-- The straight path from `(1, 2)` to `(-2, -1)` crosses the first line at the time `1 / 3`,
the ray of `(-1, 1)` at the time `1 / 2` and the second line at the time `2 / 3`. -/
theorem a2Wall4_isCrossingList_diagonalPath {N : ℕ} (hN : 2 ≤ N) :
    (ofFinite {a2Wall1, a2Wall2, a2Wall4} (Set.toFinite _)).IsCrossingList diagonalPath N
      [(1 / 3, a2Wall1), (1 / 2, a2Wall4), (2 / 3, a2Wall2)] := by
  refine isCrossingList_triple _ _ _ _ _ _ (by norm_num) (by norm_num) fun z => ⟨?_, ?_⟩
  · rintro ⟨-, -, hW, -, hsupp⟩
    rcases hW with hW | hW | hW
    · left
      rw [hW, a2Wall1_support] at hsupp
      have e : diagonalPath z.1 0 = 0 := hsupp
      rw [diagonalPath_apply_zero] at e
      exact Prod.ext (by simp; linarith) hW
    · right
      right
      rw [hW, a2Wall2_support] at hsupp
      have e : diagonalPath z.1 1 = 0 := hsupp
      rw [diagonalPath_apply_one] at e
      exact Prod.ext (by simp; linarith) hW
    · right
      left
      rw [hW, a2Wall4_mem_support_iff, diagonalPath_apply_zero, diagonalPath_apply_one] at hsupp
      exact Prod.ext (by simp; linarith [hsupp.1]) hW
  · rintro (rfl | rfl | rfl)
    · refine ⟨by norm_num, by norm_num, Or.inl rfl,
        (a2Wall1_nontrivialAt_iff N).2 (by omega), ?_⟩
      rw [a2Wall1_support]
      change diagonalPath (1 / 3) 0 = 0
      rw [diagonalPath_apply_zero]
      norm_num
    · refine ⟨by norm_num, by norm_num, Or.inr (Or.inr rfl), (a2Wall4_nontrivialAt_iff N).2 hN,
        ?_⟩
      rw [a2Wall4_mem_support_iff, diagonalPath_apply_zero, diagonalPath_apply_one]
      norm_num
    · refine ⟨by norm_num, by norm_num, Or.inr (Or.inl rfl),
        (a2Wall2_nontrivialAt_iff N).2 (by omega), ?_⟩
      rw [a2Wall2_support]
      change diagonalPath (2 / 3) 1 = 0
      rw [diagonalPath_apply_one]
      norm_num

/-- The lower path from `(1, 2)` to `(-2, -1)` crosses the second line at the time `1 / 2` and
the first line at the time `2 / 3`, and it does not meet the ray of `(-1, 1)`. -/
theorem a2Wall4_isCrossingList_lowerPath {N : ℕ} (hN : 1 ≤ N) :
    (ofFinite {a2Wall1, a2Wall2, a2Wall4} (Set.toFinite _)).IsCrossingList lowerPath N
      [(1 / 2, a2Wall2), (2 / 3, a2Wall1)] := by
  refine isCrossingList_pair _ _ _ _ _ (by norm_num) fun z => ⟨?_, ?_⟩
  · rintro ⟨h0, h1, hW, -, hsupp⟩
    rcases hW with hW | hW | hW
    · right
      rw [hW, a2Wall1_support] at hsupp
      exact Prod.ext ((lowerPath_apply_zero_eq_zero_iff h0.le).1 hsupp) hW
    · left
      rw [hW, a2Wall2_support] at hsupp
      exact Prod.ext ((lowerPath_apply_one_eq_zero_iff h1.le).1 hsupp) hW
    · exfalso
      rw [hW, a2Wall4_mem_support_iff, lowerPath_apply_zero, lowerPath_apply_one] at hsupp
      obtain ⟨e1, e2⟩ := hsupp
      have e3 : (5 * z.1 - 3) * (z.1 + 2) = 0 := by linarith
      rcases mul_eq_zero.1 e3 with e4 | e4
      · have e5 : z.1 = 3 / 5 := by linarith
        rw [e5] at e2
        norm_num at e2
      · linarith
  · rintro (rfl | rfl)
    · refine ⟨by norm_num, by norm_num, Or.inr (Or.inl rfl), (a2Wall2_nontrivialAt_iff N).2 hN,
        ?_⟩
      rw [a2Wall2_support]
      exact (lowerPath_apply_one_eq_zero_iff (by norm_num)).2 rfl
    · refine ⟨by norm_num, by norm_num, Or.inl rfl, (a2Wall1_nontrivialAt_iff N).2 hN, ?_⟩
      rw [a2Wall1_support]
      exact (lowerPath_apply_zero_eq_zero_iff (by norm_num)).2 rfl

/-- The two initial walls of type `A₂` with the ray of `(-1, 1)`, the ray opposite to that of
the scattering diagram of type `A₂`, do not form a consistent diagram, for any quantum
parameter. The straight path from `(1, 2)` to `(-2, -1)` crosses the first line, the ray and
the second line, the lower path with the same end points crosses the second line and then the
first, and the two path-ordered products map `z ^ (0, 1)` to series with the coefficients `1`
and `-1` at `z ^ (-1, 2)`. -/
theorem not_isQuantumConsistent_a2Wall4 (v : ℚˣ) :
    ¬ (ofFinite {a2Wall1, a2Wall2, a2Wall4} (Set.toFinite _)).IsQuantumConsistent v := by
  intro h
  have hwalls : ∀ W ∈ (ofFinite {a2Wall1, a2Wall2, a2Wall4} (Set.toFinite _)).walls,
      W = a2Wall1 ∨ W = a2Wall2 ∨ W = a2Wall3 ∨ W = a2Wall4 := by
    rintro W (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hdeg : (a2e 0 + a2e 1).degree = 2 := by simp [a2e]
  have key := h diagonalPath lowerPath (isAdmissiblePath_diagonalPath _ hwalls)
    (isAdmissiblePath_lowerPath _ hwalls) (by simp [diagonalPath, lowerPath])
    (by simp [diagonalPath, lowerPath]) (a2e 0 + a2e 1) _ _
    (a2Wall4_isCrossingList_diagonalPath hdeg.ge) (a2Wall4_isCrossingList_lowerPath (by omega))
    ![0, 1]
  rw [pathOrderedProduct_triple, pathOrderedProduct_pair, sign_deriv_diagonalPath_a2Wall1,
    sign_deriv_diagonalPath_a2Wall2, sign_deriv_diagonalPath_a2Wall4,
    sign_deriv_lowerPath_a2Wall1, sign_deriv_lowerPath_a2Wall2] at key
  -- the first line, the ray, the second line
  have hl : MvPowerSeries.coeff (a2e 0 + a2e 1) (crossingComp a2B
      (crossingComp a2B (a2Wall2.crossing v (-1)) (a2Wall4.crossing v (-1)))
      (a2Wall1.crossing v (-1)) ![0, 1]) = 1 := by
    rw [coeff_crossingComp_of_eq_one _ _ (crossing_of_wallHeight_eq_zero a2Wall1 v (-1)
      (by rw [show a2Wall1.normal = a2e 0 from rfl, a2_wallHeight_zero]; simp)),
      coeff_crossingComp_crossing a2Wall4 a2Wall2 v (-1) (-1) ![0, 1] (i₀ := 1) (j₀ := 0)
        (by rw [one_smul, zero_smul, add_zero]; rfl) fun i j hij => ?_]
    · rw [one_smul, zero_smul, coeff_crossing_zero, mul_one,
        coeff_crossing_normal_of_wallHeight_eq_one a2Wall4 v
          (by rw [show a2Wall4.normal = a2e 0 + a2e 1 from rfl, a2_wallHeight_add]; simp),
        show a2Wall4.series = 1 + PowerSeries.X from rfl]
      simp
    · have h0 := DFunLike.congr_fun hij ⟨0, Finset.mem_univ 0⟩
      have h1 := DFunLike.congr_fun hij ⟨1, Finset.mem_univ 1⟩
      rw [show a2Wall4.normal = a2e 0 + a2e 1 from rfl, show a2Wall2.normal = a2e 1 from rfl]
        at h0 h1
      simp [a2e] at h0 h1
      omega
  -- the second line, the first line
  have hr : MvPowerSeries.coeff (a2e 0 + a2e 1) (crossingComp a2B (a2Wall1.crossing v (-1))
      (a2Wall2.crossing v (-1)) ![0, 1]) = -1 := by
    rw [coeff_crossingComp_crossing a2Wall2 a2Wall1 v (-1) (-1) ![0, 1] (i₀ := 1) (j₀ := 1)
      (by rw [one_smul, one_smul, add_comm]; rfl) fun i j hij => ?_]
    · have hs : wallHeight a2Wall1.normal (![0, 1] + wallExponent a2B a2Wall2.normal) =
          -1 := by
        rw [show a2Wall1.normal = a2e 0 from rfl, show a2Wall2.normal = a2e 1 from rfl,
          a2_wallHeight_zero, a2_wallExponent]
        simp [a2e]
      rw [one_smul, one_smul, coeff_crossing_normal_of_wallHeight_eq_neg_one a2Wall1 v hs,
        coeff_crossing_normal_of_wallHeight_eq_one a2Wall2 v
          (by rw [show a2Wall2.normal = a2e 1 from rfl, a2_wallHeight_one]; simp),
        show a2Wall2.series = 1 + PowerSeries.X from rfl,
        show a2Wall1.series = 1 + PowerSeries.X from rfl]
      simp
    · have h0 := DFunLike.congr_fun hij ⟨0, Finset.mem_univ 0⟩
      have h1 := DFunLike.congr_fun hij ⟨1, Finset.mem_univ 1⟩
      rw [show a2Wall1.normal = a2e 0 from rfl, show a2Wall2.normal = a2e 1 from rfl] at h0 h1
      simp [a2e] at h0 h1
      omega
  rw [hl, hr] at key
  norm_num at key

end TwoPaths

section Converse

/-- The lower path crosses the ray of `(1, -1)` with decreasing sum of the coordinates. -/
theorem sign_deriv_lowerPath_a2Wall3 :
    SignType.sign (intPairing (wallNormal a2Wall3.normal) (deriv lowerPath (3 / 5))) =
      -1 := by
  rw [(hasDerivAt_lowerPath _).deriv, a2Wall3_intPairing, sign_eq_neg_one_iff]
  norm_num

/-- The lower path meets the ray of `(1, -1)` at the time `3 / 5` only. -/
theorem lowerPath_mem_a2Wall3_support_iff {s : ℝ} (hs : 0 ≤ s) :
    lowerPath s ∈ a2Wall3.support ↔ s = 3 / 5 := by
  rw [a2Wall3_mem_support_iff, lowerPath_apply_zero, lowerPath_apply_one]
  constructor
  · rintro ⟨e1, -⟩
    have e3 : (5 * s - 3) * (s + 2) = 0 := by linarith
    rcases mul_eq_zero.1 e3 with e4 | e4 <;> linarith
  · rintro rfl
    norm_num

/-- The straight path from `(1, 2)` to `(-2, -1)` does not meet the ray of `(1, -1)`. -/
theorem diagonalPath_notMem_a2Wall3_support (s : ℝ) : diagonalPath s ∉ a2Wall3.support := by
  rw [a2Wall3_mem_support_iff, diagonalPath_apply_zero, diagonalPath_apply_one]
  rintro ⟨e1, e2⟩
  linarith

/-- In the diagram of type `A₂` the straight path from `(1, 2)` to `(-2, -1)` crosses the first
line at the time `1 / 3` and the second line at the time `2 / 3`, to every order `N ≥ 1`. -/
theorem a2Diagram_isCrossingList_diagonalPath_of_le {N : ℕ} (hN : 1 ≤ N) :
    a2Diagram.IsCrossingList diagonalPath N [(1 / 3, a2Wall1), (2 / 3, a2Wall2)] := by
  refine isCrossingList_pair _ _ _ _ _ (by norm_num) fun z => ⟨?_, ?_⟩
  · rintro ⟨-, -, hW, -, hsupp⟩
    rcases hW with hW | hW | hW
    · left
      rw [hW, a2Wall1_support] at hsupp
      have e : diagonalPath z.1 0 = 0 := hsupp
      rw [diagonalPath_apply_zero] at e
      exact Prod.ext (by simp; linarith) hW
    · right
      rw [hW, a2Wall2_support] at hsupp
      have e : diagonalPath z.1 1 = 0 := hsupp
      rw [diagonalPath_apply_one] at e
      exact Prod.ext (by simp; linarith) hW
    · rw [hW] at hsupp
      exact absurd hsupp (diagonalPath_notMem_a2Wall3_support _)
  · rintro (rfl | rfl)
    · refine ⟨by norm_num, by norm_num, Or.inl rfl, (a2Wall1_nontrivialAt_iff N).2 hN, ?_⟩
      rw [a2Wall1_support]
      change diagonalPath (1 / 3) 0 = 0
      rw [diagonalPath_apply_zero]
      norm_num
    · refine ⟨by norm_num, by norm_num, Or.inr (Or.inl rfl), (a2Wall2_nontrivialAt_iff N).2 hN,
        ?_⟩
      rw [a2Wall2_support]
      change diagonalPath (2 / 3) 1 = 0
      rw [diagonalPath_apply_one]
      norm_num

/-- In the diagram of type `A₂` the lower path from `(1, 2)` to `(-2, -1)` crosses the second
line at the time `1 / 2`, the ray at the time `3 / 5` and the first line at the time `2 / 3`,
to every order `N ≥ 2`. -/
theorem a2Diagram_isCrossingList_lowerPath {N : ℕ} (hN : 2 ≤ N) :
    a2Diagram.IsCrossingList lowerPath N
      [(1 / 2, a2Wall2), (3 / 5, a2Wall3), (2 / 3, a2Wall1)] := by
  refine isCrossingList_triple _ _ _ _ _ _ (by norm_num) (by norm_num) fun z => ⟨?_, ?_⟩
  · rintro ⟨h0, h1, hW, -, hsupp⟩
    rcases hW with hW | hW | hW
    · right
      right
      rw [hW, a2Wall1_support] at hsupp
      exact Prod.ext ((lowerPath_apply_zero_eq_zero_iff h0.le).1 hsupp) hW
    · left
      rw [hW, a2Wall2_support] at hsupp
      exact Prod.ext ((lowerPath_apply_one_eq_zero_iff h1.le).1 hsupp) hW
    · right
      left
      rw [hW] at hsupp
      exact Prod.ext ((lowerPath_mem_a2Wall3_support_iff h0.le).1 hsupp) hW
  · rintro (rfl | rfl | rfl)
    · refine ⟨by norm_num, by norm_num, Or.inr (Or.inl rfl),
        (a2Wall2_nontrivialAt_iff N).2 (by omega), ?_⟩
      rw [a2Wall2_support]
      exact (lowerPath_apply_one_eq_zero_iff (by norm_num)).2 rfl
    · exact ⟨by norm_num, by norm_num, Or.inr (Or.inr rfl), (a2Wall3_nontrivialAt_iff N).2 hN,
        (lowerPath_mem_a2Wall3_support_iff (by norm_num)).2 rfl⟩
    · refine ⟨by norm_num, by norm_num, Or.inl rfl, (a2Wall1_nontrivialAt_iff N).2 (by omega),
        ?_⟩
      rw [a2Wall1_support]
      exact (lowerPath_apply_zero_eq_zero_iff (by norm_num)).2 rfl

/-- To the order `1`, to which the ray is trivial, the lower path only crosses the two lines
of the diagram of type `A₂`. -/
theorem a2Diagram_isCrossingList_lowerPath_one :
    a2Diagram.IsCrossingList lowerPath 1 [(1 / 2, a2Wall2), (2 / 3, a2Wall1)] := by
  refine isCrossingList_pair _ _ _ _ _ (by norm_num) fun z => ⟨?_, ?_⟩
  · rintro ⟨h0, h1, hW, hN, hsupp⟩
    rcases hW with hW | hW | hW
    · right
      rw [hW, a2Wall1_support] at hsupp
      exact Prod.ext ((lowerPath_apply_zero_eq_zero_iff h0.le).1 hsupp) hW
    · left
      rw [hW, a2Wall2_support] at hsupp
      exact Prod.ext ((lowerPath_apply_one_eq_zero_iff h1.le).1 hsupp) hW
    · rw [hW, a2Wall3_nontrivialAt_iff] at hN
      omega
  · rintro (rfl | rfl)
    · refine ⟨by norm_num, by norm_num, Or.inr (Or.inl rfl),
        (a2Wall2_nontrivialAt_iff 1).2 le_rfl, ?_⟩
      rw [a2Wall2_support]
      exact (lowerPath_apply_one_eq_zero_iff (by norm_num)).2 rfl
    · refine ⟨by norm_num, by norm_num, Or.inl rfl, (a2Wall1_nontrivialAt_iff 1).2 le_rfl, ?_⟩
      rw [a2Wall1_support]
      exact (lowerPath_apply_zero_eq_zero_iff (by norm_num)).2 rfl

/-- **Consistency of the diagram of type `A₂` is the pentagon identity.** For every quantum
parameter `v`, the diagram of the two lines and the ray of `(1, -1)` is consistent exactly when
crossing the second line, the ray and the first line, all towards their negative sides, is the
same as crossing the first line and then the second: the two path-ordered products from the
first quadrant to the third, below and above the origin. -/
theorem a2Diagram_isQuantumConsistent_iff_pentagon (v : ℚˣ) :
    a2Diagram.IsQuantumConsistent v ↔
      crossingComp a2B (a2Wall1.crossing v (-1))
          (crossingComp a2B (a2Wall3.crossing v (-1)) (a2Wall2.crossing v (-1))) =
        crossingComp a2B (a2Wall2.crossing v (-1)) (a2Wall1.crossing v (-1)) := by
  refine ⟨fun h => ?_, a2Diagram_isQuantumConsistent_of_pentagon v⟩
  have hwalls : ∀ W ∈ a2Diagram.walls,
      W = a2Wall1 ∨ W = a2Wall2 ∨ W = a2Wall3 ∨ W = a2Wall4 := by
    rintro W (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  have hcons := h diagonalPath lowerPath (isAdmissiblePath_diagonalPath _ hwalls)
    (isAdmissiblePath_lowerPath _ hwalls) (by simp [diagonalPath, lowerPath])
    (by simp [diagonalPath, lowerPath])
  funext m
  ext ν
  rcases Nat.lt_or_ge ν.degree 2 with hlt | hge
  · -- the ray is trivial to the order of `ν`
    have h3 : AgreeTo ν.degree (a2Wall3.crossing v (-1)) fun _ => 1 :=
      fun m' ν' hν' => a2Wall3.coeff_crossing_of_not_nontrivialAt v (-1) m'
        (fun hN => by rw [a2Wall3_nontrivialAt_iff] at hN; omega) hν'
    have h4 := AgreeTo.crossingComp (B := a2B) (AgreeTo.refl ν.degree (a2Wall1.crossing v (-1)))
      (AgreeTo.crossingComp (B := a2B) h3 (AgreeTo.refl ν.degree (a2Wall2.crossing v (-1))))
    rw [crossingComp_one_left] at h4
    rw [h4 m ν le_rfl]
    rcases Nat.eq_zero_or_pos ν.degree with h0 | hpos
    · -- to the order `0` nothing is crossed
      have hz : ∀ W : Wall a2B ℚ, AgreeTo ν.degree (W.crossing v (-1)) fun _ => 1 :=
        fun W m' ν' hν' => W.coeff_crossing_of_not_nontrivialAt v (-1) m'
          (fun hN => by rw [h0] at hN; exact not_nontrivialAt_zero W hN) hν'
      have h5 := AgreeTo.crossingComp (B := a2B) (hz a2Wall1) (hz a2Wall2)
      have h6 := AgreeTo.crossingComp (B := a2B) (hz a2Wall2) (hz a2Wall1)
      rw [h5 m ν le_rfl, h6 m ν le_rfl]
    · have h1 : ν.degree = 1 := by omega
      have hlow : a2Diagram.IsCrossingList lowerPath ν.degree
          [(1 / 2, a2Wall2), (2 / 3, a2Wall1)] := by
        rw [h1]
        exact a2Diagram_isCrossingList_lowerPath_one
      have key := hcons ν _ _ (a2Diagram_isCrossingList_diagonalPath_of_le hpos) hlow m
      rw [pathOrderedProduct_pair, pathOrderedProduct_pair, sign_deriv_diagonalPath_a2Wall1,
        sign_deriv_diagonalPath_a2Wall2, sign_deriv_lowerPath_a2Wall1,
        sign_deriv_lowerPath_a2Wall2] at key
      exact key.symm
  · have key := hcons ν _ _ (a2Diagram_isCrossingList_diagonalPath_of_le (by omega))
      (a2Diagram_isCrossingList_lowerPath hge) m
    rw [pathOrderedProduct_pair, pathOrderedProduct_triple, sign_deriv_diagonalPath_a2Wall1,
      sign_deriv_diagonalPath_a2Wall2, sign_deriv_lowerPath_a2Wall1,
      sign_deriv_lowerPath_a2Wall2, sign_deriv_lowerPath_a2Wall3,
      ← Cluster.crossingComp_assoc] at key
    exact key.symm

/-- The two initial walls of type `A₂` without the ray are not a scattering diagram of the
seed of type `A₂`, for any quantum parameter: they contain the initial walls and no other wall,
but they are not consistent. -/
theorem not_isQuantumClusterDiagram_a2Initial (v : ℚˣ) : ¬ a2Initial.IsQuantumClusterDiagram v :=
  fun h => not_isQuantumConsistent_a2Initial v h.1

end Converse

end TypeA2

section Seed

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}
variable {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

omit [DecidableEq ι] in
/-- The initial walls are incoming. -/
theorem isIncoming_of_isInitial {W : Wall B k} {j : ex}
    (h : W.IsInitial j) : W.IsIncoming := by
  unfold Wall.IsIncoming
  rw [h.2.1, ← h.1]
  exact wallExponent_normal_mem_wallHyperplane W

/-- A diagram without walls is not a diagram of the seed, when there is an exchangeable index:
the initial walls are missing. -/
theorem not_isQuantumClusterDiagram_of_walls_eq_empty [Nonempty ex] (𝔇 : ScatteringDiagram B k)
    (h𝔇 : 𝔇.walls = ∅) (v : kˣ) : ¬ 𝔇.IsQuantumClusterDiagram v := by
  rintro ⟨-, h, -⟩
  obtain ⟨W, hW, -⟩ := h (Classical.arbitrary ex)
  rw [h𝔇] at hW
  exact hW

/-- For a seed with one exchangeable index, the diagram whose only wall is the initial wall is
a diagram of the seed, for every quantum parameter. -/
theorem isQuantumClusterDiagram_of_walls_eq_singleton
    (𝔇 : ScatteringDiagram B k) (v : kˣ) {W : Wall B k} {j : ex} (h𝔇 : 𝔇.walls = {W})
    (hW : W.IsInitial j) (hj : ∀ j' : ex, j' = j) : 𝔇.IsQuantumClusterDiagram v := by
  refine ⟨isQuantumConsistent_of_walls_eq_singleton 𝔇 v h𝔇 ?_, fun j' => ?_, fun W' hW' h => ?_⟩
  · rw [hW.2.1, hW.1]
  · rw [hj j', h𝔇]
    exact ⟨W, rfl, hW⟩
  · rw [h𝔇] at hW'
    rw [Set.mem_singleton_iff.1 hW'] at h
    exact absurd hW (h j)

/-- A diagram with an incoming wall that is not an initial wall is not a diagram of the
seed. -/
theorem not_isQuantumClusterDiagram_of_isIncoming (𝔇 : ScatteringDiagram B k) (v : kˣ)
    {W : Wall B k} (hW : W ∈ 𝔇.walls) (hnormal : ∀ j : ex, W.normal ≠ Finsupp.single j 1)
    (hin : W.IsIncoming) : ¬ 𝔇.IsQuantumClusterDiagram v := by
  rintro ⟨-, -, h⟩
  exact h W hW (fun j hj => hnormal j hj.1) hin

end Seed

section Examples

/-- The first wall of type `A₂` is the initial wall of the first index. -/
theorem a2Wall1_isInitial : a2Wall1.IsInitial ⟨0, Finset.mem_univ 0⟩ :=
  ⟨rfl, by simp [a2Wall1, mkWall, a2e], rfl⟩

/-- The second wall of type `A₂` is the initial wall of the second index. -/
theorem a2Wall2_isInitial : a2Wall2.IsInitial ⟨1, Finset.mem_univ 1⟩ :=
  ⟨rfl, by simp [a2Wall2, mkWall, a2e], rfl⟩

/-- The third wall of type `A₂`, the ray, is not an initial wall. -/
theorem a2Wall3_not_isInitial (j : ↥(Finset.univ : Finset (Fin 2))) : ¬ a2Wall3.IsInitial j := by
  rintro ⟨h, -, -⟩
  have hdeg := congrArg Finsupp.degree h
  change (a2e 0 + a2e 1).degree = _ at hdeg
  simp [a2e] at hdeg

/-- The diagram of the first wall of type `A₂` alone is not a diagram of the seed of type
`A₂`: the initial wall of the second index is missing. -/
theorem not_isQuantumClusterDiagram_a2Wall1 (v : ℚˣ) :
    ¬ (ofFinite {a2Wall1} (Set.toFinite _)).IsQuantumClusterDiagram v := by
  rintro ⟨-, h, -⟩
  obtain ⟨W, hW, hinit⟩ := h ⟨1, Finset.mem_univ 1⟩
  rw [Set.mem_singleton_iff.1 hW] at hinit
  have hdeg := DFunLike.congr_fun hinit.1 ⟨0, Finset.mem_univ 0⟩
  change a2e 0 ⟨0, Finset.mem_univ 0⟩ = _ at hdeg
  simp [a2e] at hdeg

/-- The two initial walls of type `A₂` together with the ray of `(-1, 1)` do not form a
diagram of the seed: this ray is incoming. -/
theorem not_isQuantumClusterDiagram_a2Wall4 (v : ℚˣ) :
    ¬ (ofFinite {a2Wall1, a2Wall2, a2Wall4} (Set.toFinite _)).IsQuantumClusterDiagram v := by
  refine not_isQuantumClusterDiagram_of_isIncoming _ v (W := a2Wall4) (by simp [ofFinite])
    (fun j h => ?_) a2Wall4_isIncoming
  have hdeg := congrArg Finsupp.degree h
  change (a2e 0 + a2e 1).degree = _ at hdeg
  simp [a2e] at hdeg

/-- The exchange matrix of type `A₁` with one frozen index: the exponent of the basis vector
is `(0, 1)`. -/
def a1B : Matrix (Fin 2) ({0} : Finset (Fin 2)) ℤ :=
  Matrix.of fun i _ => ![0, 1] i

/-- The basis vector of `N` in type `A₁`. -/
noncomputable def a1e : ↥({0} : Finset (Fin 2)) →₀ ℕ :=
  Finsupp.single ⟨0, Finset.mem_singleton_self 0⟩ 1

/-- Type `A₁` with one frozen index satisfies the Injectivity Assumption. -/
theorem a1B_injective : Function.Injective a1B.mulVec := by
  intro x y h
  have h1 := congrFun h 1
  simp [a1B, Matrix.mulVec, dotProduct] at h1
  funext j
  obtain ⟨j, hj⟩ := j
  obtain rfl : j = 0 := by simpa using hj
  exact h1

/-- The exchange matrix of type `A₁` is skew-symmetric on its exchangeable index. -/
theorem a1B_skew : ∀ i j : ({0} : Finset (Fin 2)), a1B i j = -a1B j i := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩
  rw [Finset.mem_singleton] at hi hj
  subst hi hj
  simp [a1B]

/-- In type `A₁` with one frozen index the normal covector of the basis vector is `(1, 0)`. -/
theorem a1_wallNormal : wallNormal a1e = ![1, 0] := by
  funext i
  rw [wallNormal_apply]
  fin_cases i <;> simp [a1e]

/-- The initial wall of type `A₁` with one frozen index: the line `x₁ = 0` with the wall
function `1 + X`, where `X` stands for the monomial of exponent `(0, 1)`. -/
noncomputable def a1Wall : Wall a1B ℚ :=
  mkWall a1B a1B_skew a1B_injective a1e ∅ (1 + PowerSeries.X)
    (by
      have := Finset.gcd_dvd (f := ⇑a1e) (Finset.mem_univ ⟨0, Finset.mem_singleton_self 0⟩)
      rw [a1e, Finsupp.single_eq_same] at this
      exact Nat.dvd_one.mp this)
    (by simp)
    ![0, 1]
    (by
      change intPairing (wallNormal a1e) ![0, 1] = 0
      rw [a1_wallNormal]
      simp [intPairing_eq_sum])
    (by simp)

/-- The diagram of type `A₁` with one frozen index: the initial wall alone. -/
noncomputable def a1Diagram : ScatteringDiagram a1B ℚ :=
  ofFinite {a1Wall} (Set.toFinite _)

/-- The diagram of the initial wall is a diagram of the seed of type `A₁` with one frozen
index, for every quantum parameter. -/
theorem a1Diagram_isQuantumClusterDiagram (v : ℚˣ) : a1Diagram.IsQuantumClusterDiagram v :=
  isQuantumClusterDiagram_of_walls_eq_singleton a1Diagram v (W := a1Wall)
    (j := ⟨0, Finset.mem_singleton_self 0⟩) rfl ⟨rfl, by simp [a1Wall, mkWall, a1e], rfl⟩
    (fun j' => Subtype.ext (Finset.mem_singleton.1 j'.2))

/-- The line `x₁ = 0` of type `A₁` with the wall function `1 + c X`. -/
noncomputable def a1Line (c : ℚ) : Wall a1B ℚ :=
  { a1Wall with
    series := 1 + PowerSeries.C c * PowerSeries.X
    series_constantCoeff := by simp }

/-- The line has no boundary. -/
theorem a1Line_support (c : ℚ) : (a1Line c).support = wallHyperplane a1e := by
  simp [a1Line, a1Wall, mkWall]

/-- Only the function `1 + X` makes the line `x₁ = 0` the initial wall of type `A₁`. -/
theorem a1Line_isInitial_iff (c : ℚ) :
    (a1Line c).IsInitial ⟨0, Finset.mem_singleton_self 0⟩ ↔ c = 1 := by
  constructor
  · rintro ⟨-, -, h⟩
    have h1 := congrArg (PowerSeries.coeff 1) h
    simpa [a1Line] using h1
  · rintro rfl
    exact ⟨rfl, a1Line_support 1, by simp [a1Line]⟩

/-- The line `x₁ = 0` with the function `1 + c X` is consistent, but it is the diagram of the seed
of type `A₁` only for `c = 1`. -/
theorem isQuantumClusterDiagram_a1Line_iff (v : ℚˣ) (c : ℚ) :
    (ofFinite {a1Line c} (Set.toFinite _)).IsQuantumConsistent v ∧
      ((ofFinite {a1Line c} (Set.toFinite _)).IsQuantumClusterDiagram v ↔ c = 1) := by
  refine ⟨isQuantumConsistent_of_walls_eq_singleton _ v rfl (a1Line_support c), fun h => ?_,
    fun h => ?_⟩
  · obtain ⟨W, rfl, hW⟩ := h.2.1 ⟨0, Finset.mem_singleton_self 0⟩
    exact (a1Line_isInitial_iff c).1 hW
  · exact isQuantumClusterDiagram_of_walls_eq_singleton _ v rfl ((a1Line_isInitial_iff c).2 h)
      fun j => Subtype.ext (Finset.mem_singleton.1 j.2)

/-- **A second incoming wall is not allowed.**  The lines `x₁ = 0` with the functions `1 + X` and
`1 + 2 X` together form a consistent diagram that contains the initial wall of type `A₁`, but the
second one is incoming too, so this is no diagram of the seed. -/
theorem not_isQuantumClusterDiagram_two_lines (v : ℚˣ) :
    (ofFinite {a1Line 1, a1Line 2} (Set.toFinite _)).IsQuantumConsistent v ∧
      ¬ (ofFinite {a1Line 1, a1Line 2} (Set.toFinite _)).IsQuantumClusterDiagram v := by
  classical
  have hne : a1Line 1 ≠ a1Line 2 := fun h => by
    have := congrArg (fun W => PowerSeries.coeff 1 W.series) h
    simp [a1Line] at this
  have hdeg : a1e.degree = 1 := by simp [a1e]
  constructor
  · let W : Wall a1B ℚ :=
      { a1Wall with
        series := (a1Line 1).series * (a1Line 2).series
        series_constantCoeff := by simp [a1Line] }
    have hW : W.support = wallHyperplane a1e := a1Line_support 1
    have hnt : ∀ V : Wall a1B ℚ, V.normal = a1e → PowerSeries.coeff 1 V.series ≠ 0 →
        ∀ N, V.NontrivialAt N ↔ 1 ≤ N := fun V hV hc N => by
      simp only [Wall.NontrivialAt, hV, hdeg, mul_one]
      exact ⟨fun ⟨j, hj, hN, _⟩ => (Nat.succ_le_of_lt hj).trans hN,
        fun hN => ⟨1, one_pos, hN, hc⟩⟩
    have hat : ∀ (s : Set (Wall a1B ℚ)) (hs : s.Finite), (∀ V ∈ s, V.normal = a1e ∧
        V.support = wallHyperplane a1e ∧ PowerSeries.coeff 1 V.series ≠ 0) → ∀ N y,
        (ofFinite s hs).wallsAt N y =
          if y ∈ wallHyperplane a1e ∧ 1 ≤ N then hs.toFinset else ∅ := fun s hs h N y => by
      ext V
      have key : V ∈ s → (V.NontrivialAt N ↔ 1 ≤ N) := fun hV => hnt V (h V hV).1 (h V hV).2.2 N
      rw [ScatteringDiagram.mem_wallsAt]
      split_ifs with hy
      · rw [Set.Finite.mem_toFinset]
        exact ⟨fun hV => hV.1, fun hV => ⟨hV, (h V hV).2.1 ▸ hy.1, (key hV).2 hy.2⟩⟩
      · exact iff_of_false
          (fun hV => hy ⟨(h V hV.1).2.1 ▸ hV.2.1, (key hV.1).1 hV.2.2⟩) (Finset.notMem_empty V)
    have h₂ : ∀ N y, (ofFinite {a1Line 1, a1Line 2} (Set.toFinite _)).wallProductAt N y =
        (ofFinite {W} (Set.toFinite _)).wallProductAt N y := fun N y => by
      have hV := hat {a1Line 1, a1Line 2} (Set.toFinite _) (by
        rintro V (rfl | rfl)
        · exact ⟨rfl, a1Line_support 1, by simp [a1Line]⟩
        · exact ⟨rfl, a1Line_support 2, by simp [a1Line]⟩) N y
      have hV' := hat {W} (Set.toFinite _) (by
        rintro V rfl
        refine ⟨rfl, hW, ?_⟩
        simp [W, a1Line, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]
        norm_num) N y
      rw [ScatteringDiagram.wallProductAt, ScatteringDiagram.wallProductAt, hV, hV']
      split_ifs
      · simp [Finset.prod_pair hne, W]
      · rfl
    have h : (ofFinite {a1Line 1, a1Line 2} (Set.toFinite _)).wallFunctionAt =
        (ofFinite {W} (Set.toFinite _)).wallFunctionAt := by
      funext n y
      simp only [ScatteringDiagram.wallFunctionAt, h₂]
    refine ScatteringDiagram.isQuantumConsistent_of_isConsistentFamily a1B_skew ?_
    rw [h]
    exact ScatteringDiagram.isConsistentFamily_wallFunctionAt _ a1B_skew
      (isQuantumConsistent_of_walls_eq_singleton _ v rfl hW)
  · intro h
    refine h.2.2 (a1Line 2) (Or.inr rfl) (fun j hj => ?_) ?_
    · obtain rfl : j = ⟨0, Finset.mem_singleton_self 0⟩ := Subtype.ext (Finset.mem_singleton.1 j.2)
      exact absurd ((a1Line_isInitial_iff 2).1 hj) (by norm_num)
    · unfold Wall.IsIncoming
      rw [a1Line_support]
      exact wallExponent_normal_mem_wallHyperplane (a1Line 2)

end Examples

section Pentagon

/-- The map `z ^ m ↦ z ^ m * g₁ ^ m₁ * g₂ ^ m₂` of the commutative torus of type `A₂`, for two
invertible series `g₁`, `g₂`, recorded by its values on monomials. -/
noncomputable def a2Char (g : Fin 2 → (MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ)ˣ)
    (m : Fin 2 → ℤ) : MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ :=
  ((g 0 ^ m 0 * g 1 ^ m 1 : (MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ)ˣ) :
    MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ)

/-- The series by which the map `a2Char g` multiplies the monomials `X₁ = z ^ (0, 1)` and
`X₂ = z ^ (-1, 0)`: they are `g₂` and `g₁⁻¹`. -/
noncomputable def a2Twist (g : Fin 2 → (MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ)ˣ)
    (j : ↥(Finset.univ : Finset (Fin 2))) : MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ :=
  if (j : Fin 2) = 0 then ((g 1 : (MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ)ˣ) :
    MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ)
  else (((g 0)⁻¹ : (MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ)ˣ) :
    MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ)

/-- The map `a2Char g` is multiplicative along the exponents of `N⁺`. -/
theorem a2Char_add_wallExponent (g : Fin 2 → (MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ)ˣ)
    (m : Fin 2 → ℤ) (p : ↥(Finset.univ : Finset (Fin 2)) →₀ ℕ) :
    a2Char g (m + wallExponent a2B p) = a2Char g m * p.prod fun j n => a2Twist g j ^ n := by
  rw [Finsupp.prod_fintype _ _ fun j => pow_zero _,
    ← Fintype.prod_equiv (Equiv.subtypeUnivEquiv fun i => Finset.mem_univ i).symm
      (fun i : Fin 2 => a2Twist g ⟨i, Finset.mem_univ i⟩ ^ p ⟨i, Finset.mem_univ i⟩) _
      fun j => rfl,
    Fin.prod_univ_two, a2_wallExponent]
  simp only [a2Char, a2Twist, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    if_true, one_ne_zero, if_false, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
  congr 1
  rw [zpow_add, zpow_add, zpow_neg, zpow_natCast, zpow_natCast, inv_pow]
  exact mul_mul_mul_comm _ _ _ _ |>.trans (by rw [mul_comm ((g 0 ^ _)⁻¹)])

/-- The substitution `X₁ ↦ X₁ * g₂`, `X₂ ↦ X₂ * g₁⁻¹`: the action of the map `a2Char g` on the
series in the monomials `X₁ = z ^ (0, 1)` and `X₂ = z ^ (-1, 0)`. -/
noncomputable def a2Subst (g : Fin 2 → (MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ)ˣ) :
    MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ →ₐ[ℚ]
      MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ :=
  MvPowerSeries.substAlgHom (a := fun j => MvPowerSeries.X j * a2Twist g j)
    (MvPowerSeries.hasSubst_of_constantCoeff_zero fun j => by simp)

/-- The substitution `a2Subst g` on the variables. -/
theorem a2Subst_X (g : Fin 2 → (MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ)ˣ) :
    a2Subst g (MvPowerSeries.X ⟨0, Finset.mem_univ 0⟩) =
        (MvPowerSeries.X ⟨0, Finset.mem_univ 0⟩ :
          MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ) * ↑(g 1) ∧
      a2Subst g (MvPowerSeries.X ⟨1, Finset.mem_univ 1⟩) =
        (MvPowerSeries.X ⟨1, Finset.mem_univ 1⟩ :
          MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ) * ↑(g 0)⁻¹ := by
  unfold a2Subst
  constructor <;> rw [MvPowerSeries.substAlgHom_X] <;> simp [a2Twist]

/-- The composite of two maps `a2Char`: first `a2Char g`, then `a2Char θ`. -/
theorem crossingComp_a2Char (θ g : Fin 2 → (MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ)ˣ) :
    crossingComp a2B (a2Char θ) (a2Char g) = a2Char fun i => θ i *
      Units.map (a2Subst θ : MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ →* _) (g i) := by
  funext m
  rw [crossingComp_eq_mul_subst (a2Twist θ) (a2Char_add_wallExponent θ)]
  have h : MvPowerSeries.subst (fun j => MvPowerSeries.X j * a2Twist θ j) (a2Char g m) =
      a2Subst θ (a2Char g m) := by
    unfold a2Subst
    rw [MvPowerSeries.substAlgHom_apply]
  rw [h]
  simp only [a2Char, mul_zpow]
  have h' : a2Subst θ ((g 0 ^ m 0 * g 1 ^ m 1 :
      (MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ)ˣ) :
        MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ) =
      ((Units.map (a2Subst θ : MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ →* _)
        (g 0 ^ m 0 * g 1 ^ m 1) : (MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ)ˣ) :
          MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ) := rfl
  rw [h', ← Units.val_mul, map_mul, map_zpow, map_zpow]
  congr 1
  exact mul_mul_mul_comm _ _ _ _

/-- For `v = 1`, crossing the first wall of type `A₂` multiplies `z ^ m` by
`(1 + X₁) ^ (-σ * m₁)`: the rule of the commutative theory. -/
theorem a2Wall1_crossing_units {U : (MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ)ˣ}
    (hU : (U : MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ) =
      1 + MvPowerSeries.X ⟨0, Finset.mem_univ 0⟩) {σ : SignType} (hσ : σ ≠ 0) (m : Fin 2 → ℤ) :
    a2Wall1.crossing 1 σ m = ((U ^ (-(σ : ℤ) * m 0) :
      (MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ)ˣ) :
        MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ) := by
  rw [← a2_wallHeight_zero m]
  exact a2Wall1.crossing_one_of_series_eq rfl hU hσ m

/-- For `v = 1`, crossing the second wall of type `A₂` multiplies `z ^ m` by
`(1 + X₂) ^ (-σ * m₂)`. -/
theorem a2Wall2_crossing_units {U : (MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ)ˣ}
    (hU : (U : MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ) =
      1 + MvPowerSeries.X ⟨1, Finset.mem_univ 1⟩) {σ : SignType} (hσ : σ ≠ 0) (m : Fin 2 → ℤ) :
    a2Wall2.crossing 1 σ m = ((U ^ (-(σ : ℤ) * m 1) :
      (MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ)ˣ) :
        MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ) := by
  rw [← a2_wallHeight_one m]
  exact a2Wall2.crossing_one_of_series_eq rfl hU hσ m

/-- For `v = 1`, crossing the ray of type `A₂` multiplies `z ^ m` by
`(1 + X₁ * X₂) ^ (-σ * (m₁ + m₂))`. -/
theorem a2Wall3_crossing_units {U : (MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ)ˣ}
    (hU : (U : MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ) =
      1 + MvPowerSeries.X ⟨0, Finset.mem_univ 0⟩ * MvPowerSeries.X ⟨1, Finset.mem_univ 1⟩)
    {σ : SignType} (hσ : σ ≠ 0) (m : Fin 2 → ℤ) :
    a2Wall3.crossing 1 σ m = ((U ^ (-(σ : ℤ) * (m 0 + m 1)) :
      (MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ)ˣ) :
        MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ) := by
  rw [← a2_wallHeight_add m]
  refine a2Wall3.crossing_one_of_series_eq rfl ?_ hσ m
  rw [hU, MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, one_mul]
  rfl

/-- The pentagon identity of type `A₂` for `v = 1`, by the rule of the commutative theory:
crossing the second wall, the ray and the first wall, all towards their negative sides, is the
same as crossing the first wall and then the second. Here the three crossings multiply `z ^ m`
by powers of `1 + X₁`, `1 + X₂` and `1 + X₁ * X₂`, and the identity is one of substitutions. -/
theorem a2_pentagon_one :
    crossingComp a2B (a2Wall1.crossing 1 (-1))
        (crossingComp a2B (a2Wall3.crossing 1 (-1)) (a2Wall2.crossing 1 (-1))) =
      crossingComp a2B (a2Wall2.crossing 1 (-1)) (a2Wall1.crossing 1 (-1)) := by
  have hunit : ∀ f : MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ,
      MvPowerSeries.constantCoeff f = 0 →
      ∃ U : (MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ)ˣ,
        (U : MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ) = 1 + f := by
    intro f hf
    have h : IsUnit (1 + f) := MvPowerSeries.isUnit_iff_constantCoeff.2 (by simp [hf])
    exact ⟨h.unit, h.unit_spec⟩
  obtain ⟨U₀, hU₀⟩ := hunit (MvPowerSeries.X ⟨0, Finset.mem_univ 0⟩) (by simp)
  obtain ⟨U₁, hU₁⟩ := hunit (MvPowerSeries.X ⟨1, Finset.mem_univ 1⟩) (by simp)
  obtain ⟨U₃, hU₃⟩ := hunit
    (MvPowerSeries.X ⟨0, Finset.mem_univ 0⟩ * MvPowerSeries.X ⟨1, Finset.mem_univ 1⟩) (by simp)
  have h1 : a2Wall1.crossing 1 (-1) = a2Char ![U₀, 1] := by
    funext m
    rw [a2Wall1_crossing_units hU₀ (by decide)]
    simp [a2Char]
  have h2 : a2Wall2.crossing 1 (-1) = a2Char ![1, U₁] := by
    funext m
    rw [a2Wall2_crossing_units hU₁ (by decide)]
    simp [a2Char]
  have h3 : a2Wall3.crossing 1 (-1) = a2Char ![U₃, U₃] := by
    funext m
    rw [a2Wall3_crossing_units hU₃ (by decide)]
    simp [a2Char, zpow_add]
  rw [h1, h2, h3, crossingComp_a2Char, crossingComp_a2Char, crossingComp_a2Char]
  congr 1
  funext i
  apply Units.ext
  obtain ⟨hS1a, hS1b⟩ := a2Subst_X ![U₀, 1]
  have hinv : (1 + MvPowerSeries.X ⟨0, Finset.mem_univ 0⟩) *
      ((U₀⁻¹ : (MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ)ˣ) :
        MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ) = 1 := by
    rw [← hU₀, Units.mul_inv]
  fin_cases i
  · obtain ⟨hS2a, -⟩ := a2Subst_X ![1, U₁]
    simp [Units.coe_map, hU₀, hU₁, hU₃, hS1a, hS1b, hS2a]
    linear_combination (MvPowerSeries.X ⟨0, Finset.mem_univ 0⟩ *
      MvPowerSeries.X ⟨1, Finset.mem_univ 1⟩) * hinv
  · obtain ⟨-, hS3b⟩ := a2Subst_X ![U₃, U₃]
    have hy : a2Subst ![U₀, 1] ((U₃⁻¹ : (MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ)ˣ) :
        MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ) * a2Subst ![U₀, 1] U₃ = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    simp [hU₃, hS1a, hS1b] at hy
    simp [Units.coe_map, hU₁, hU₃, hS1a, hS1b, hS3b]
    linear_combination MvPowerSeries.X ⟨1, Finset.mem_univ 1⟩ * hinv +
      (MvPowerSeries.X ⟨1, Finset.mem_univ 1⟩ *
        ((U₀⁻¹ : (MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ)ˣ) :
          MvPowerSeries ↥(Finset.univ : Finset (Fin 2)) ℚ)) * hy

end Pentagon

section NegativeHeight

/-- For a monomial of height `-2` the product is `f (q X) * f (q³ X)`: the powers of `q` are
the inverses of those for the height `2`. -/
theorem wallFactor_neg_two {k : Type*} [CommRing k] (v : kˣ) (f : PowerSeries k) :
    wallFactor v f (-2) = PowerSeries.rescale ((v : kˣ) : k) f *
      PowerSeries.rescale ((v ^ (3 : ℤ) : kˣ) : k) f := by
  have h : (-2 : ℤ).natAbs = 2 := rfl
  have hs : SignType.sign (-2 : ℤ) = -1 := sign_neg (by norm_num)
  simp only [wallFactor, h, hs, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  norm_num

/-- The diagram of the single wall `x₁ = 0` of type `A₂`, with the wall function `1 + X`, at a
monomial of negative height: the path-ordered product along the straight path from `(1, 2)` to
`(-2, -1)` is the crossing of the wall towards its negative side, and it maps `z ^ (-2, 0)` to
`z ^ (-2, 0) - (v + v⁻¹) z ^ (-2, 1) + (v² + 1 + v⁻²) z ^ (-2, 2) - …`, for every quantum
parameter `v`: the monomial is divided by `(1 + v X) (1 + v³ X)`, and the coefficients are minus
the quantum integer `[2]` and the quantum integer `[3]`. -/
theorem isQuantumConsistent_a2Wall1_pathOrderedProduct_neg (v : ℚˣ) :
    (ofFinite {a2Wall1} (Set.toFinite _)).IsQuantumConsistent v ∧
      pathOrderedProduct v diagonalPath [(1 / 3, a2Wall1)] = a2Wall1.crossing v (-1) ∧
      MvPowerSeries.coeff 0 (a2Wall1.crossing v (-1) ![-2, 0]) = 1 ∧
      MvPowerSeries.coeff (a2e 0) (a2Wall1.crossing v (-1) ![-2, 0]) =
        -((v : ℚ) + ((v⁻¹ : ℚˣ) : ℚ)) ∧
      MvPowerSeries.coeff (2 • a2e 0) (a2Wall1.crossing v (-1) ![-2, 0]) =
        (v : ℚ) ^ 2 + 1 + ((v⁻¹ : ℚˣ) : ℚ) ^ 2 := by
  have hs : wallHeight a2Wall1.normal ![-2, 0] = -2 := a2_wallHeight_zero _
  have hsign : SignType.sign (-2 : ℤ) = -1 := sign_neg (by norm_num)
  -- the crossing series is the inverse of `(1 + v X) (1 + v³ X)`
  have hinv := crossingSeries_sign_mul_wallFactor v a2Wall1.series_constantCoeff (-2)
  rw [hsign, wallFactor_neg_two, show a2Wall1.series = 1 + PowerSeries.X from rfl] at hinv
  have e : PowerSeries.rescale ((v : ℚˣ) : ℚ) (1 + PowerSeries.X : PowerSeries ℚ) *
      PowerSeries.rescale ((v ^ (3 : ℤ) : ℚˣ) : ℚ) (1 + PowerSeries.X : PowerSeries ℚ) =
      1 + PowerSeries.C ((v : ℚ) + (v : ℚ) ^ 3) * PowerSeries.X +
        PowerSeries.C ((v : ℚ) ^ 4) * PowerSeries.X ^ 2 := by
    simp only [map_add, map_one, PowerSeries.rescale_X, map_pow, Units.val_zpow_eq_zpow_val]
    have e3 : ((v : ℚ) ^ (3 : ℤ)) = (v : ℚ) ^ 3 := by norm_cast
    rw [e3]
    simp only [map_pow]
    ring
  rw [e] at hinv
  set g := crossingSeries v (1 + PowerSeries.X : PowerSeries ℚ) (-2) (-1) with hg
  have hexp : g * (1 + PowerSeries.C ((v : ℚ) + (v : ℚ) ^ 3) * PowerSeries.X +
      PowerSeries.C ((v : ℚ) ^ 4) * PowerSeries.X ^ 2) =
      g + PowerSeries.C ((v : ℚ) + (v : ℚ) ^ 3) * (g * PowerSeries.X ^ 1) +
        PowerSeries.C ((v : ℚ) ^ 4) * (g * PowerSeries.X ^ 2) := by
    ring
  rw [hexp] at hinv
  have key : ∀ n : ℕ, PowerSeries.coeff n g +
      ((v : ℚ) + (v : ℚ) ^ 3) * (if 1 ≤ n then PowerSeries.coeff (n - 1) g else 0) +
      (v : ℚ) ^ 4 * (if 2 ≤ n then PowerSeries.coeff (n - 2) g else 0) =
      if n = 0 then 1 else 0 := by
    intro n
    have c := congrArg (PowerSeries.coeff n) hinv
    rw [map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_one] at c
    exact c
  have c0 := key 0
  have c1 := key 1
  have c2 := key 2
  norm_num at c0 c1 c2
  rw [c0] at c1 c2
  have g1 : PowerSeries.coeff 1 g = -((v : ℚ) + (v : ℚ) ^ 3) := by
    linear_combination c1
  have g2 : PowerSeries.coeff 2 g = (v : ℚ) ^ 2 + (v : ℚ) ^ 4 + (v : ℚ) ^ 6 := by
    rw [g1] at c2
    linear_combination c2
  have hv : (v : ℚ) * ((v⁻¹ : ℚˣ) : ℚ) = 1 := by rw [← Units.val_mul]; simp
  refine ⟨isQuantumConsistent_a2Wall1 v, ?_, coeff_crossing_zero _ _ _ _, ?_, ?_⟩
  · rw [pathOrderedProduct_singleton, sign_deriv_diagonalPath_a2Wall1]
  · have h := coeff_crossing_nsmul a2Wall1 v (-1) ![-2, 0] 1
    rw [hs, show a2Wall1.series = 1 + PowerSeries.X from rfl, ← hg, g1, one_smul,
      show a2Wall1.normal = a2e 0 from rfl] at h
    have e1 : (v ^ (((1 : ℕ) : ℤ) * -2) : ℚˣ) = v⁻¹ ^ 2 := by
      rw [Nat.cast_one, one_mul, zpow_neg, ← inv_zpow]
      norm_cast
    rw [h, e1, Units.val_pow_eq_pow_val]
    linear_combination (-(v⁻¹ : ℚˣ) - (v : ℚ) - (v : ℚ) ^ 2 * ((v⁻¹ : ℚˣ) : ℚ)) * hv
  · have h := coeff_crossing_nsmul a2Wall1 v (-1) ![-2, 0] 2
    rw [hs, show a2Wall1.series = 1 + PowerSeries.X from rfl, ← hg, g2,
      show a2Wall1.normal = a2e 0 from rfl] at h
    have e2 : (v ^ (((2 : ℕ) : ℤ) * -2) : ℚˣ) = v⁻¹ ^ 4 := by
      rw [show (((2 : ℕ) : ℤ) * -2) = -4 by norm_num, zpow_neg, ← inv_zpow]
      norm_cast
    rw [h, e2, Units.val_pow_eq_pow_val]
    linear_combination (((v⁻¹ : ℚˣ) : ℚ) ^ 3 * (v : ℚ) + ((v⁻¹ : ℚˣ) : ℚ) ^ 2
      + ((v⁻¹ : ℚˣ) : ℚ) ^ 3 * (v : ℚ) ^ 3 + ((v⁻¹ : ℚˣ) : ℚ) ^ 2 * (v : ℚ) ^ 2
      + ((v⁻¹ : ℚˣ) : ℚ) * (v : ℚ) + 1
      + ((v⁻¹ : ℚˣ) : ℚ) ^ 3 * (v : ℚ) ^ 5 + ((v⁻¹ : ℚˣ) : ℚ) ^ 2 * (v : ℚ) ^ 4
      + ((v⁻¹ : ℚˣ) : ℚ) * (v : ℚ) ^ 3 + (v : ℚ) ^ 2) * hv

end NegativeHeight

section QuantumPentagon

/-- The two coordinates of the exponent `i • e₁ + j • e₂` of type `A₂`. -/
theorem a2e_nsmul_add_nsmul_apply (i j : ℕ) :
    (i • a2e 0 + j • a2e 1) ⟨0, Finset.mem_univ 0⟩ = i ∧
      (i • a2e 0 + j • a2e 1) ⟨1, Finset.mem_univ 1⟩ = j := by
  constructor <;> simp [a2e]

/-- The composite of the crossings of the second wall and of the ray of type `A₂`, towards
their negative sides. -/
theorem a2_coeff_crossingComp_ray (v : ℚˣ) (m : Fin 2 → ℤ) (i j : ℕ) :
    MvPowerSeries.coeff (i • a2e 0 + j • a2e 1)
        (crossingComp a2B (a2Wall3.crossing v (-1)) (a2Wall2.crossing v (-1)) m) =
      crossingCoeff v (m 1) (j - i) * crossingCoeff v (m 0 + m 1 - j + i) i := by
  have hcoord : ∀ s t : ℕ, s • a2Wall2.normal + t • a2Wall3.normal = i • a2e 0 + j • a2e 1 ↔
      t = i ∧ s + t = j := by
    intro s t
    rw [show a2Wall2.normal = a2e 1 from rfl, show a2Wall3.normal = a2e 0 + a2e 1 from rfl]
    constructor
    · intro h
      have h0 := DFunLike.congr_fun h ⟨0, Finset.mem_univ 0⟩
      have h1 := DFunLike.congr_fun h ⟨1, Finset.mem_univ 1⟩
      simp [a2e] at h0 h1
      exact ⟨h0, h1⟩
    · rintro ⟨rfl, rfl⟩
      rw [add_smul, smul_add]
      abel
  by_cases hij : i ≤ j
  · rw [coeff_crossingComp_crossing a2Wall2 a2Wall3 v (-1) (-1) m (i₀ := j - i) (j₀ := i)
      ((hcoord _ _).2 ⟨rfl, Nat.sub_add_cancel hij⟩) fun s t h => by
        obtain ⟨h1, h2⟩ := (hcoord s t).1 h
        exact ⟨by omega, h1⟩]
    rw [a2Wall2.coeff_crossing_nsmul_of_series rfl, a2Wall3.coeff_crossing_nsmul_of_series rfl,
      show a2Wall2.normal = a2e 1 from rfl, show a2Wall3.normal = a2e 0 + a2e 1 from rfl,
      a2_wallHeight_one, a2_wallHeight_add, a2_wallExponent]
    congr 1
    · rw [Nat.cast_sub hij]
    · congr 1
      simp only [a2e, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_same,
        Nat.cast_sub hij, ne_eq, Subtype.mk.injEq, zero_ne_one, not_false_eq_true,
        Finsupp.single_eq_of_ne, CharP.cast_eq_zero, Pi.add_apply, cons_val_zero, cons_val_one]
      ring
  · rw [crossingCoeff_of_neg v _ (by omega : (j : ℤ) - i < 0), zero_mul, coeff_crossingComp]
    refine Finset.sum_eq_zero fun p hp => ?_
    by_contra h0
    obtain ⟨h1, h2⟩ := ne_zero_and_ne_zero_of_mul h0
    obtain ⟨s, hs⟩ := a2Wall2.exists_eq_nsmul_of_coeff_crossing_ne_zero v (-1) m h1
    obtain ⟨t, ht⟩ := a2Wall3.exists_eq_nsmul_of_coeff_crossing_ne_zero v (-1) _ h2
    rw [Finset.mem_antidiagonal, hs, ht] at hp
    obtain ⟨h3, h4⟩ := (hcoord s t).1 hp
    omega

/-- The pentagon identity of type `A₂` for every quantum parameter: crossing the second wall,
the ray and the first wall, all towards their negative sides, is the same as crossing the first
wall and then the second. -/
theorem a2_pentagon (v : ℚˣ) :
    crossingComp a2B (a2Wall1.crossing v (-1))
        (crossingComp a2B (a2Wall3.crossing v (-1)) (a2Wall2.crossing v (-1))) =
      crossingComp a2B (a2Wall2.crossing v (-1)) (a2Wall1.crossing v (-1)) := by
  funext m
  ext ν
  obtain ⟨i, j, rfl⟩ : ∃ i j : ℕ, ν = i • a2e 0 + j • a2e 1 :=
    ⟨ν ⟨0, Finset.mem_univ 0⟩, ν ⟨1, Finset.mem_univ 1⟩, by
      ext ⟨x, hx⟩
      fin_cases x <;> simp [a2e]⟩
  obtain ⟨hν0, hν1⟩ := a2e_nsmul_add_nsmul_apply i j
  have hR : MvPowerSeries.coeff (i • a2e 0 + j • a2e 1)
      (crossingComp a2B (a2Wall2.crossing v (-1)) (a2Wall1.crossing v (-1)) m) =
      crossingCoeff v (m 0) i * crossingCoeff v (m 1 + i) j := by
    rw [coeff_crossingComp_crossing a2Wall1 a2Wall2 v (-1) (-1) m (i₀ := i) (j₀ := j)
      (show i • a2Wall1.normal + j • a2Wall2.normal = i • a2e 0 + j • a2e 1 from rfl)
      fun i' j' h => by
        have h0 := DFunLike.congr_fun h ⟨0, Finset.mem_univ 0⟩
        have h1 := DFunLike.congr_fun h ⟨1, Finset.mem_univ 1⟩
        rw [show a2Wall1.normal = a2e 0 from rfl, show a2Wall2.normal = a2e 1 from rfl] at h0 h1
        rw [(a2e_nsmul_add_nsmul_apply i' j').1, hν0] at h0
        rw [(a2e_nsmul_add_nsmul_apply i' j').2, hν1] at h1
        exact ⟨h0, h1⟩]
    rw [a2Wall1.coeff_crossing_nsmul_of_series rfl, a2Wall2.coeff_crossing_nsmul_of_series rfl,
      show a2Wall1.normal = a2e 0 from rfl, show a2Wall2.normal = a2e 1 from rfl,
      a2_wallHeight_zero, a2_wallHeight_one, a2_wallExponent]
    congr 2
    simp [a2e]
  rw [hR, ← finsum_pentagonTerm, coeff_crossingComp_crossing_left]
  set S := (Finset.range ((i • a2e 0 + j • a2e 1).degree + 1)).filter
    (fun r => r • a2Wall1.normal ≤ i • a2e 0 + j • a2e 1) with hS
  have hmem : ∀ r : ℕ, r ∈ S ↔ r ≤ i := by
    intro r
    have h1 : r • a2Wall1.normal ≤ i • a2e 0 + j • a2e 1 ↔ r ≤ i := by
      rw [show a2Wall1.normal = a2e 0 from rfl, show r • a2e 0 =
        Finsupp.single ⟨0, Finset.mem_univ 0⟩ r by rw [a2e, Finsupp.smul_single, smul_eq_mul,
          mul_one], Finsupp.single_le_iff, hν0]
    rw [hS, Finset.mem_filter, Finset.mem_range, h1]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have h2 := Finsupp.le_degree (⟨0, Finset.mem_univ 0⟩ : ↥(Finset.univ : Finset (Fin 2)))
      (i • a2e 0 + j • a2e 1)
    rw [hν0] at h2
    omega
  have hsub : Function.support (pentagonTerm v (m 0) (m 1) i j) ⊆
      ↑(S.image fun r : ℕ => (i : ℤ) - r) := by
    intro t ht
    rw [Function.mem_support] at ht
    have ht0 : 0 ≤ t := by
      by_contra h
      exact ht (pentagonTerm_eq_zero v _ _ _ _ (Or.inl (not_le.1 h)))
    have hti : t ≤ i := by
      by_contra h
      apply ht
      unfold pentagonTerm
      rw [crossingCoeff_of_neg v _ (by omega : (i : ℤ) - t < 0), mul_zero]
    rw [Finset.coe_image]
    refine ⟨(i - t).toNat, (hmem _).2 (by omega), ?_⟩
    change (i : ℤ) - ((i - t).toNat : ℕ) = t
    omega
  symm
  rw [finsum_eq_sum_of_support_subset _ hsub,
    Finset.sum_image fun r _ r' _ h => Nat.cast_injective (sub_right_injective h)]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hri : r ≤ i := (hmem r).1 hr
  have hsub' : i • a2e 0 + j • a2e 1 - r • a2Wall1.normal = (i - r) • a2e 0 + j • a2e 1 := by
    rw [show a2Wall1.normal = a2e 0 from rfl]
    ext ⟨x, hx⟩
    fin_cases x <;> simp [a2e]
  have e1 : ((i - r : ℕ) : ℤ) = (i : ℤ) - r := Nat.cast_sub hri
  have e2 : (m + ![-(j : ℤ), ((i - r : ℕ) : ℤ)]) 0 = m 0 - j := by
    simp [sub_eq_add_neg]
  have e3 : (i : ℤ) - ((i : ℤ) - r) = r := by ring
  rw [hsub', a2_coeff_crossingComp_ray, a2Wall1.coeff_crossing_nsmul_of_series rfl,
    show a2Wall1.normal = a2e 0 from rfl, a2_wallHeight_zero, a2_wallExponent,
    (a2e_nsmul_add_nsmul_apply (i - r) j).1, (a2e_nsmul_add_nsmul_apply (i - r) j).2, e2, e1]
  change pentagonTerm v (m 0) (m 1) i j ((i : ℤ) - r) = _
  unfold pentagonTerm
  rw [e3]

/-- The diagram of type `A₂` of Gross, Hacking, Keel and Kontsevich, with the two lines
`x₁ = 0`, `x₂ = 0` and the ray of `(1, -1)`, all with the wall function `1 + X`, is consistent
for every quantum parameter. -/
theorem a2Diagram_isQuantumConsistent (v : ℚˣ) : a2Diagram.IsQuantumConsistent v :=
  a2Diagram_isQuantumConsistent_of_pentagon v (a2_pentagon v)

/-- The diagram of type `A₂` is a quantum scattering diagram of the seed of type `A₂` for every
quantum parameter: it is consistent, its two lines are the initial walls, and its third wall,
the ray of `(1, -1)`, is outgoing. -/
theorem a2Diagram_isQuantumClusterDiagram (v : ℚˣ) : a2Diagram.IsQuantumClusterDiagram v := by
  refine ⟨a2Diagram_isQuantumConsistent v, fun j => ?_, fun W hW hinit => ?_⟩
  · obtain ⟨j, hj⟩ := j
    fin_cases j
    · exact ⟨a2Wall1, Or.inl rfl, a2Wall1_isInitial⟩
    · exact ⟨a2Wall2, Or.inr (Or.inl rfl), a2Wall2_isInitial⟩
  · rcases hW with rfl | rfl | rfl
    · exact absurd a2Wall1_isInitial (hinit _)
    · exact absurd a2Wall2_isInitial (hinit _)
    · exact a2Wall3_not_isIncoming

end QuantumPentagon

section Commutative

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}
variable {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

/-- The path-ordered product of the commutative theory along `γ` of a list of crossings,
recorded by its values on monomials: a wall with function `f` maps `z ^ m` to
`z ^ m * f ^ (ε * s)`, where `s` is the height of `m`, the function `f` is evaluated at the
monomial of the wall, and `ε` is `1` when the velocity of `γ` is negative on the normal
covector of the wall and `-1` when it is positive. Here `U W` stands for the invertible series
`f`. -/
noncomputable def classicalProduct (U : Wall B k → (MvPowerSeries ex k)ˣ) :
    (ℝ → ι → ℝ) → List (ℝ × Wall B k) → (ι → ℤ) → MvPowerSeries ex k
  | _, [] => fun _ => 1
  | γ, x :: l => crossingComp B (classicalProduct U γ l) fun m =>
      ((U x.2 ^ (-(SignType.sign (intPairing (wallNormal x.2.normal) (deriv γ x.1)) : ℤ) *
        wallHeight x.2.normal m) : (MvPowerSeries ex k)ˣ) : MvPowerSeries ex k)

/-- Every wall function, evaluated at the monomial of its wall, is an invertible series. -/
theorem exists_units_eq_subst : ∃ U : Wall B k → (MvPowerSeries ex k)ˣ, ∀ W : Wall B k,
    (U W : MvPowerSeries ex k) =
      PowerSeries.subst (MvPowerSeries.monomial W.normal (1 : k)) W.series := by
  have h : ∀ W : Wall B k,
      IsUnit (PowerSeries.subst (MvPowerSeries.monomial W.normal (1 : k)) W.series) := by
    intro W
    have ha : PowerSeries.HasSubst (MvPowerSeries.monomial W.normal (1 : k)) :=
      PowerSeries.HasSubst.of_constantCoeff_zero (by
        rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_monomial,
          if_neg W.normal_ne_zero'.symm])
    have hu : IsUnit W.series :=
      PowerSeries.isUnit_iff_constantCoeff.2 (by rw [W.series_constantCoeff]; exact isUnit_one)
    rw [← PowerSeries.coe_substAlgHom ha]
    exact hu.map (PowerSeries.substAlgHom (R := k) ha)
  exact ⟨fun W => (h W).unit, fun W => (h W).unit_spec⟩

/-- For the quantum parameter `1` the path-ordered product along an admissible path is the
product of the commutative theory. -/
theorem pathOrderedProduct_one_eq_classicalProduct {𝔇 : ScatteringDiagram B k}
    (U : Wall B k → (MvPowerSeries ex k)ˣ)
    (hU : ∀ W : Wall B k, (U W : MvPowerSeries ex k) =
      PowerSeries.subst (MvPowerSeries.monomial W.normal (1 : k)) W.series)
    {γ : ℝ → ι → ℝ} (hγ : 𝔇.IsAdmissiblePath γ) {N : ℕ} {l : List (ℝ × Wall B k)}
    (hl : 𝔇.IsCrossingList γ N l) :
    pathOrderedProduct 1 γ l = classicalProduct U γ l := by
  have key : ∀ l' : List (ℝ × Wall B k), (∀ x ∈ l', x ∈ l) →
      pathOrderedProduct 1 γ l' = classicalProduct U γ l' := by
    intro l'
    induction l' with
    | nil => intro _; rfl
    | cons x l' ih =>
      intro hmem
      obtain ⟨h0, h1, hW, -, hsupp⟩ := (hl.2.2 x).1 (hmem x List.mem_cons_self)
      have hσ : SignType.sign (intPairing (wallNormal x.2.normal) (deriv γ x.1)) ≠ 0 :=
        sign_ne_zero.2 (hγ.2.2.2.2.2 x.1 ⟨h0.le, h1.le⟩ x.2 hW hsupp)
      rw [Cluster.pathOrderedProduct_cons, classicalProduct,
        ih fun y hy => hmem y (List.mem_cons_of_mem x hy)]
      congr 1
      funext m
      exact x.2.crossing_one_eq_zpow (hU x.2) hσ m
  exact key l fun x hx => hx

/-- For the quantum parameter `1` consistency is the consistency of the commutative theory of
Gross, Hacking, Keel and Kontsevich: the path-ordered product of the automorphisms
`z ^ m ↦ z ^ m * f ^ (± s)` depends only on the end points of the path. -/
theorem isQuantumConsistent_one_iff (𝔇 : ScatteringDiagram B k)
    (U : Wall B k → (MvPowerSeries ex k)ˣ)
    (hU : ∀ W : Wall B k, (U W : MvPowerSeries ex k) =
      PowerSeries.subst (MvPowerSeries.monomial W.normal (1 : k)) W.series) :
    𝔇.IsQuantumConsistent 1 ↔
      ∀ γ γ' : ℝ → ι → ℝ, 𝔇.IsAdmissiblePath γ → 𝔇.IsAdmissiblePath γ' → γ 0 = γ' 0 →
        γ 1 = γ' 1 → ∀ (ν : ex →₀ ℕ) (l l' : List (ℝ × Wall B k)),
          𝔇.IsCrossingList γ ν.degree l → 𝔇.IsCrossingList γ' ν.degree l' →
            ∀ m : ι → ℤ, MvPowerSeries.coeff ν (classicalProduct U γ l m) =
              MvPowerSeries.coeff ν (classicalProduct U γ' l' m) := by
  constructor
  · intro h γ γ' hγ hγ' h0 h1 ν l l' hl hl' m
    rw [← pathOrderedProduct_one_eq_classicalProduct U hU hγ hl,
      ← pathOrderedProduct_one_eq_classicalProduct U hU hγ' hl']
    exact h γ γ' hγ hγ' h0 h1 ν l l' hl hl' m
  · intro h γ γ' hγ hγ' h0 h1 ν l l' hl hl' m
    rw [pathOrderedProduct_one_eq_classicalProduct U hU hγ hl,
      pathOrderedProduct_one_eq_classicalProduct U hU hγ' hl']
    exact h γ γ' hγ hγ' h0 h1 ν l l' hl hl' m

end Commutative

end Cluster.ConsistentSanity
