import Canon.Lemmas.LambdaLattice.CommutingSquares
import Canon.Lemmas.TensorTower.Weighted

/-!
# A product state on the infinite tensor power of the `2 × 2` matrices

The product state on `M₂ ⊗ M₂ ⊗ ⋯` whose density at every site is the diagonal matrix with entries
`9 / 25` and `16 / 25` is faithful, and it is not a trace. It is a trace on its centralizer, the
`*`-algebra of the elements that commute with all others under the state. The centralizer contains
the exchange of two sites, and the projection onto the vector `3 / 5 |0, 1⟩ + 4 / 5 |1, 0⟩` of two
sites. These projections have the properties of the projections of a Jones tower, with the Markov
constant `(12 / 25) ^ 2`.

## Main definitions

* `ComparisonTheorems.StronglyAmenable.ProductState.state`: the product state.
* `ComparisonTheorems.StronglyAmenable.ProductState.centralizer`: its centralizer.
* `ComparisonTheorems.StronglyAmenable.ProductState.integrate a`: the expectation that integrates out the
  site `a`.
* `ComparisonTheorems.StronglyAmenable.ProductState.swap a b`: the exchange of two sites.
* `ComparisonTheorems.StronglyAmenable.ProductState.proj a b`: the projection at two sites.

## Main results

* `ComparisonTheorems.StronglyAmenable.ProductState.state_mul_swap_mul_swap`: moving an element from one
  site to a far one integrates out the site.
* `ComparisonTheorems.StronglyAmenable.ProductState.proj_mul_mul_proj`,
  `ComparisonTheorems.StronglyAmenable.ProductState.state_mul_proj`,
  `ComparisonTheorems.StronglyAmenable.ProductState.integrate_mul_proj_mul_proj`: the projections
  implement the expectation, satisfy the Markov property, and reach everything from below.
-/

open TensorTower
open scoped ComplexConjugate ComplexOrder

namespace ComparisonTheorems.StronglyAmenable.ProductState

/-! ### The state -/

/-- The amplitudes `3 / 5` and `4 / 5`; their squares add up to `1`. -/
noncomputable def amp : Fin 2 → ℂ := ![3 / 5, 4 / 5]

/-- The amplitudes are not zero. -/
theorem amp_ne_zero (k : Fin 2) : amp k ≠ 0 := by
  fin_cases k <;> simp [amp]

/-- The amplitudes are real. -/
theorem conj_amp (k : Fin 2) : conj (amp k) = amp k := by
  fin_cases k <;> simp [amp, Complex.conj_ofNat]

/-- The squares of the amplitudes add up to one. -/
theorem sum_amp_sq : ∑ k, amp k ^ 2 = 1 := by
  norm_num [amp, Fin.sum_univ_two]

/-- The product of the two amplitudes. -/
theorem amp_mul_amp_rev (k : Fin 2) : amp k * amp k.rev = 12 / 25 := by
  have h : amp 0 * amp 1 = 12 / 25 := by norm_num [amp]
  fin_cases k
  · exact h
  · exact (mul_comm _ _).trans h

/-- The square root of the density of the product state on the first `n` sites. -/
noncomputable def root : ℕ → TensorTower 2
  | 0 => 1
  | n + 1 => root n * diag n (amp 0) (amp 1)

/-- The square root of the density lies at the first `n` sites. -/
theorem root_mem (n : ℕ) : root n ∈ loc 2 (Finset.range n) := by
  induction n with
  | zero => exact one_mem _
  | succ n ih =>
    exact mul_mem (loc_mono (Finset.range_subset_range.2 n.le_succ) ih)
      (diag_mem_loc_of_mem (Finset.self_mem_range_succ n) _ _)

/-- The square root of the density at the site `n` commutes with the elements at the first `n`
sites. -/
theorem diag_mul_comm {n : ℕ} {x : TensorTower 2} (hx : x ∈ loc 2 (Finset.range n)) :
    diag n (amp 0) (amp 1) * x = x * diag n (amp 0) (amp 1) :=
  diag_commute Finset.notMem_range_self _ _ hx

/-- The square root of the density is self-adjoint. -/
theorem star_root (n : ℕ) : star (root n) = root n := by
  induction n with
  | zero => exact star_one _
  | succ n ih => rw [root, star_mul, ih, star_diag, conj_amp, conj_amp, diag_mul_comm (root_mem n)]

/-- The square root of the density is invertible. -/
theorem exists_root_mul_eq_one (n : ℕ) : ∃ y, root n * y = 1 := by
  induction n with
  | zero => exact ⟨1, one_mul 1⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨diag n (amp 0)⁻¹ (amp 1)⁻¹ * y, ?_⟩
    rw [root, ← mul_assoc, mul_assoc (root n), diag_mul_diag, mul_inv_cancel₀ (amp_ne_zero 0),
      mul_inv_cancel₀ (amp_ne_zero 1), diag_one, mul_one, hy]

/-- A matrix unit is an eigenvector of the density on the left. -/
theorem diag_mul_siteUnit (n : ℕ) (k l : Fin 2) :
    diag n (amp 0) (amp 1) * siteUnit n k l = amp k • siteUnit n k l := by
  fin_cases k <;> simp [diag, add_mul, siteUnit_mul_siteUnit]

/-- A matrix unit is an eigenvector of the density on the right. -/
theorem siteUnit_mul_diag (n : ℕ) (k l : Fin 2) :
    siteUnit n k l * diag n (amp 0) (amp 1) = amp l • siteUnit n k l := by
  fin_cases l <;> simp [diag, mul_add, siteUnit_mul_siteUnit]

/-- A matrix unit passes the square root of the density up to a factor. -/
theorem smul_root_mul_siteUnit {a n : ℕ} (ha : a < n) (k l : Fin 2) :
    amp l • (root n * siteUnit a k l) = amp k • (siteUnit a k l * root n) := by
  induction n with
  | zero => exact absurd ha (Nat.not_lt_zero a)
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h | rfl
    · have h1 : diag n (amp 0) (amp 1) * siteUnit a k l = siteUnit a k l * diag n (amp 0) (amp 1) :=
        diag_mul_comm (loc_mono (by simpa using h) (siteUnit_mem_loc a k l))
      rw [root, mul_assoc, h1, ← mul_assoc, ← smul_mul_assoc, ih h, smul_mul_assoc, mul_assoc]
    · have h1 : siteUnit a k l * root a = root a * siteUnit a k l :=
        siteUnit_commute Finset.notMem_range_self k l (root_mem a)
      rw [root, mul_assoc, diag_mul_siteUnit, ← mul_assoc, h1, mul_assoc, siteUnit_mul_diag,
        mul_smul_comm, mul_smul_comm, smul_comm]

/-- The functional `x ↦ tr (ρ x)`, where `ρ` is the density on the first `n` sites and `tr` the
unnormalised trace there. -/
noncomputable def stateOn (n : ℕ) : TensorTower 2 →ₗ[ℂ] ℂ :=
  (2 : ℂ) ^ n • tr ∘ₗ LinearMap.mulLeft ℂ (root n) ∘ₗ LinearMap.mulRight ℂ (root n)

/-- The functional in terms of the normalised trace. -/
theorem stateOn_apply (n : ℕ) (x : TensorTower 2) :
    stateOn n x = 2 ^ n * tr (root n * (x * root n)) := rfl

/-- A further site does not change the value at an element of the first `n` sites. -/
theorem stateOn_succ {n : ℕ} {x : TensorTower 2} (hx : x ∈ loc 2 (Finset.range n)) :
    stateOn (n + 1) x = stateOn n x := by
  have hr := root_mem n
  have h1 : root (n + 1) * (x * root (n + 1)) =
      diag n (amp 0 * amp 0) (amp 1 * amp 1) * (root n * (x * root n)) := by
    rw [root, ← mul_assoc x, ← diag_mul_comm (mul_mem hx hr), mul_assoc (root n),
      ← mul_assoc (diag _ _ _), diag_mul_diag,
      ← mul_assoc, ← diag_commute Finset.notMem_range_self _ _ hr, mul_assoc]
  have h2 : amp 0 * amp 0 + amp 1 * amp 1 = 1 := by norm_num [amp]
  rw [stateOn_apply, stateOn_apply, h1, diag, add_mul, smul_mul_assoc, smul_mul_assoc, map_add,
    map_smul, map_smul, tr_siteUnit_mul Finset.notMem_range_self _ _ (mul_mem hr (mul_mem hx hr)),
    tr_siteUnit_mul Finset.notMem_range_self _ _ (mul_mem hr (mul_mem hx hr)), if_pos rfl,
    if_pos rfl, ← add_smul, h2, one_smul, pow_succ, mul_assoc, Nat.cast_ofNat,
    mul_inv_cancel_left₀ two_ne_zero]

/-- All functionals `stateOn n` have the same value at an element of the first sites. -/
theorem stateOn_eq {m n : ℕ} {x : TensorTower 2} (hm : x ∈ loc 2 (Finset.range m))
    (hn : x ∈ loc 2 (Finset.range n)) : stateOn m x = stateOn n x := by
  have key : ∀ {k l : ℕ}, k ≤ l → x ∈ loc 2 (Finset.range k) → stateOn l x = stateOn k x := by
    intro k l hkl hk
    induction l, hkl using Nat.le_induction with
    | base => rfl
    | succ l hkl ih => rw [stateOn_succ (loc_mono (Finset.range_subset_range.2 hkl) hk), ih]
  exact (key (le_max_left m n) hm).symm.trans (key (le_max_right m n) hn)

/-- The product state: at the elements of the first `n` sites it is `stateOn n`. -/
noncomputable def state : TensorTower 2 →ₗ[ℂ] ℂ where
  toFun x := stateOn (exists_mem_loc_range x).choose x
  map_add' x y := by
    obtain ⟨m, hx⟩ := exists_mem_loc_range x
    obtain ⟨n, hy⟩ := exists_mem_loc_range y
    have hx' := loc_mono (Finset.range_subset_range.2 (le_max_left m n)) hx
    have hy' := loc_mono (Finset.range_subset_range.2 (le_max_right m n)) hy
    rw [stateOn_eq (exists_mem_loc_range (x + y)).choose_spec (add_mem hx' hy'), map_add,
      stateOn_eq hx' (exists_mem_loc_range x).choose_spec,
      stateOn_eq hy' (exists_mem_loc_range y).choose_spec]
  map_smul' c x := by
    have hx := (exists_mem_loc_range x).choose_spec
    rw [stateOn_eq (exists_mem_loc_range (c • x)).choose_spec ((loc 2 _).smul_mem hx c), map_smul,
      RingHom.id_apply]

/-- The product state at the elements of the first `n` sites. -/
theorem state_eq {n : ℕ} {x : TensorTower 2} (hx : x ∈ loc 2 (Finset.range n)) :
    state x = 2 ^ n * tr (root n * (x * root n)) :=
  stateOn_eq (exists_mem_loc_range x).choose_spec hx

/-- The product state has the value one at the unit. -/
theorem state_one : state 1 = 1 := by
  rw [state_eq (n := 0) (one_mem _), root, mul_one, mul_one, tr_one, pow_zero, mul_one]

/-- The value of the product state at `star x * x` is a multiple of that of the trace at some
`star y * y`, where `y` vanishes only with `x`. -/
theorem exists_state_star_mul_self (x : TensorTower 2) :
    ∃ (n : ℕ) (y : TensorTower 2), state (star x * x) = 2 ^ n * tr (star y * y) ∧
      (y = 0 → x = 0) := by
  obtain ⟨n, hn⟩ := exists_mem_loc_range x
  obtain ⟨z, hz⟩ := exists_root_mul_eq_one n
  refine ⟨n, x * root n, ?_, fun h => ?_⟩
  · rw [state_eq (mul_mem (star_mem hn) hn), star_mul, star_root]
    simp only [mul_assoc]
  · rw [← mul_one x, ← hz, ← mul_assoc, h, zero_mul]

/-- The product state is positive. -/
theorem state_nonneg (x : TensorTower 2) : 0 ≤ state (star x * x) := by
  obtain ⟨n, y, h, -⟩ := exists_state_star_mul_self x
  obtain ⟨r, hr, hy⟩ := tr_star_mul_self_nonneg y
  rw [h, hy]
  exact mul_nonneg (pow_nonneg zero_le_two n) (by exact_mod_cast hr)

/-- The product state is faithful. -/
theorem eq_zero_of_state_eq_zero {x : TensorTower 2} (h : state (star x * x) = 0) : x = 0 := by
  obtain ⟨n, y, hy, h0⟩ := exists_state_star_mul_self x
  exact h0 (tr_star_mul_self_eq_zero
    ((mul_eq_zero.1 (hy.symm.trans h)).resolve_left (pow_ne_zero n two_ne_zero)))

/-- The product state takes conjugate values at adjoint elements. -/
theorem state_star (x : TensorTower 2) : state (star x) = conj (state x) :=
  LinearMap.map_star_of_forall_star_map_star_mul_self state (fun a =>
    Complex.conj_eq_iff_im.2 (Complex.le_def.1 (state_nonneg a)).2.symm) x

/-- **The modular property.** A matrix unit passes from one side to the other under the product
state up to the quotient of the weights. -/
theorem state_siteUnit_mul (a : ℕ) (k l : Fin 2) (x : TensorTower 2) :
    amp l ^ 2 * state (siteUnit a k l * x) = amp k ^ 2 * state (x * siteUnit a k l) := by
  obtain ⟨m, hm⟩ := exists_mem_loc_range x
  have hx : x ∈ loc 2 (Finset.range (max m (a + 1))) :=
    loc_mono (Finset.range_subset_range.2 (le_max_left _ _)) hm
  have ha : a < max m (a + 1) := lt_of_lt_of_le a.lt_succ_self (le_max_right _ _)
  have hu : siteUnit a k l ∈ loc 2 (Finset.range (max m (a + 1))) :=
    loc_mono (Finset.singleton_subset_iff.2 (Finset.mem_range.2 ha)) (siteUnit_mem_loc a k l)
  generalize max m (a + 1) = n at hx ha hu
  have h := smul_root_mul_siteUnit ha k l
  have h1 : amp l * tr (root n * (siteUnit a k l * x * root n)) =
      amp k * tr (siteUnit a k l * (root n * (x * root n))) := by
    have := congrArg (fun z => tr (z * (x * root n))) h
    simpa only [smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc] using this
  have h2 : amp l * tr (siteUnit a k l * (root n * (x * root n))) =
      amp k * tr (root n * (x * siteUnit a k l * root n)) := by
    have := congrArg (fun z => tr (root n * x * z)) h
    rw [tr_mul_comm]
    simpa only [mul_smul_comm, map_smul, smul_eq_mul, mul_assoc] using this
  rw [state_eq (mul_mem hu hx), state_eq (mul_mem hx hu)]
  linear_combination (2 ^ n * amp l) * h1 + (2 ^ n * amp k) * h2

/-! ### One site -/

variable {a b : ℕ} {T : Finset ℕ}

/-- The product state factorises over a matrix unit at a further site. -/
theorem state_mul_siteUnit (ha : a ∉ T) {z : TensorTower 2} (hz : z ∈ loc 2 T) (k l : Fin 2) :
    state (z * siteUnit a k l) = if k = l then amp k ^ 2 * state z else 0 := by
  have hc : ∀ p q, siteUnit a p q * z = z * siteUnit a p q := fun p q => siteUnit_commute ha p q hz
  split_ifs with h
  · subst h
    have h1 (m) :
        amp m ^ 2 * state (z * siteUnit a k k) = amp k ^ 2 * state (z * siteUnit a m m) := by
      have := state_siteUnit_mul a k m (z * siteUnit a m k)
      rwa [← mul_assoc, hc, mul_assoc, mul_assoc, siteUnit_mul_siteUnit_same,
        siteUnit_mul_siteUnit_same] at this
    calc state (z * siteUnit a k k) = ∑ m, amp m ^ 2 * state (z * siteUnit a k k) := by
          rw [← Finset.sum_mul, sum_amp_sq, one_mul]
      _ = amp k ^ 2 * state z := by
          rw [Finset.sum_congr rfl fun m _ => h1 m, ← Finset.mul_sum, ← map_sum, ← Finset.mul_sum,
            sum_siteUnit_diag, mul_one]
  · have h1 := state_siteUnit_mul a l l (z * siteUnit a k l)
    rw [← mul_assoc, hc, mul_assoc, mul_assoc, siteUnit_mul_siteUnit_same,
      siteUnit_mul_siteUnit_of_ne a (Ne.symm h), mul_zero, map_zero, mul_zero] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (pow_ne_zero 2 (amp_ne_zero l))

/-- Integrating out the site `a`: the expectation onto the elements at the other sites that keeps
the product state. -/
noncomputable def integrate (a : ℕ) : TensorTower 2 →ₗ[ℂ] TensorTower 2 :=
  ∑ k, ∑ l,
    amp k ^ 2 • LinearMap.mulLeft ℂ (siteUnit a l k) ∘ₗ LinearMap.mulRight ℂ (siteUnit a k l)

/-- The expectation by matrix units. -/
theorem integrate_apply (a : ℕ) (x : TensorTower 2) :
    integrate a x = ∑ k, ∑ l, amp k ^ 2 • (siteUnit a l k * (x * siteUnit a k l)) := by
  simp [integrate]

/-- The expectation of a product with a matrix unit at the site `a`. -/
theorem integrate_mul_siteUnit (ha : a ∉ T) {z : TensorTower 2} (hz : z ∈ loc 2 T) (k l : Fin 2) :
    integrate a (z * siteUnit a k l) = if k = l then amp k ^ 2 • z else 0 := by
  have h : ∀ p q, siteUnit a q p * (z * siteUnit a k l * siteUnit a p q) =
      if k = p ∧ l = p then z * siteUnit a q q else 0 := fun p q => by
    rw [← mul_assoc, ← mul_assoc, siteUnit_commute ha q p hz, mul_assoc, mul_assoc,
      siteUnit_mul_siteUnit, mul_ite, mul_zero, siteUnit_mul_siteUnit]
    by_cases hk : k = p <;> by_cases hl : l = p <;> simp [hk, hl, eq_comm]
  simp only [integrate_apply, h]
  rw [Finset.sum_eq_single k (fun p _ hp => by simp [Ne.symm hp]) (by simp)]
  by_cases hkl : k = l
  · simp only [hkl, and_self, if_true]
    rw [← Finset.smul_sum, ← Finset.mul_sum, sum_siteUnit_diag, mul_one]
  · simp [hkl, Ne.symm hkl]

/-- The expectation fixes the elements at other sites. -/
theorem integrate_of_notMem (ha : a ∉ T) {x : TensorTower 2} (hx : x ∈ loc 2 T) :
    integrate a x = x := by
  conv_lhs => rw [← mul_one x, ← sum_siteUnit_diag a, Finset.mul_sum, map_sum]
  simp only [integrate_mul_siteUnit ha hx, if_true]
  rw [← Finset.sum_smul, sum_amp_sq, one_smul]

/-- The expectation removes the site `a`. -/
theorem integrate_mem (a : ℕ) {x : TensorTower 2} (hx : x ∈ loc 2 T) :
    integrate a x ∈ loc 2 (T.erase a) := by
  by_cases ha : a ∈ T
  · obtain ⟨y, hy, rfl⟩ := exists_eq_sum_mul_siteUnit ha hx
    simp only [map_sum, integrate_mul_siteUnit (Finset.notMem_erase a T) (hy _ _)]
    refine sum_mem fun k _ => sum_mem fun l _ => ?_
    split_ifs
    · exact (loc 2 (T.erase a)).smul_mem (hy k l) _
    · exact zero_mem _
  · rwa [integrate_of_notMem ha hx, Finset.erase_eq_of_notMem ha]

/-- The expectation keeps the product state, also after a product with an element at other
sites. -/
theorem state_mul_integrate (ha : a ∉ T) {y : TensorTower 2} (hy : y ∈ loc 2 T)
    (x : TensorTower 2) : state (y * integrate a x) = state (y * x) := by
  have h : ∀ k l, state (y * (amp k ^ 2 • (siteUnit a l k * (x * siteUnit a k l)))) =
      amp l ^ 2 * state (y * (x * siteUnit a k k)) := fun k l => by
    rw [mul_smul_comm, map_smul, smul_eq_mul, ← mul_assoc, ← siteUnit_commute ha l k hy, mul_assoc,
      state_siteUnit_mul]
    simp only [mul_assoc, siteUnit_mul_siteUnit_same]
  simp only [integrate_apply, Finset.mul_sum, map_sum, h]
  simp only [← Finset.sum_mul, sum_amp_sq, one_mul]
  rw [← map_sum, ← Finset.mul_sum, ← Finset.mul_sum, sum_siteUnit_diag, mul_one]

/-! ### The centralizer -/

/-- The centralizer of the product state: the elements `x` with `φ (x y) = φ (y x)` for all `y`. -/
noncomputable def centralizer : StarSubalgebra ℂ (TensorTower 2) where
  carrier := {x | ∀ y, state (x * y) = state (y * x)}
  mul_mem' {x z} hx hz y := by rw [mul_assoc, hx, mul_assoc, hz, mul_assoc]
  add_mem' {x z} hx hz y := by rw [add_mul, mul_add, map_add, map_add, hx, hz]
  algebraMap_mem' c y := by rw [Algebra.commutes]
  star_mem' {x} hx y := by
    have h := congrArg conj (hx (star y))
    rwa [← state_star, ← state_star, star_mul, star_mul, star_star, eq_comm] at h

/-- The centralizer is closed under `x ↦ e l k * x * e k l`, with the matrix units at a site. -/
theorem siteUnit_mul_mul_siteUnit_mem {x : TensorTower 2} (hx : x ∈ centralizer) (a : ℕ)
    (k l : Fin 2) : siteUnit a l k * (x * siteUnit a k l) ∈ centralizer := fun y => by
  have h1 := state_siteUnit_mul a l k (x * siteUnit a k l * y)
  have h2 := state_siteUnit_mul a k l (y * siteUnit a l k * x)
  have h3 := hx (siteUnit a k l * y * siteUnit a l k)
  simp only [mul_assoc] at *
  refine mul_left_cancel₀ (pow_ne_zero 2 (amp_ne_zero k)) ?_
  rw [h1, h3, h2]

/-- The expectation keeps the centralizer. -/
theorem integrate_mem_centralizer {x : TensorTower 2} (hx : x ∈ centralizer) (a : ℕ) :
    integrate a x ∈ centralizer := by
  rw [integrate_apply]
  exact sum_mem fun k _ => sum_mem fun l _ =>
    centralizer.smul_mem (siteUnit_mul_mul_siteUnit_mem hx a k l) _

/-- A product of matrix units at two sites lies in the centralizer when it keeps the weight. -/
theorem siteUnit_mul_siteUnit_mem {k l p q : Fin 2} (h : amp k * amp p = amp l * amp q) (a b : ℕ) :
    siteUnit a k l * siteUnit b p q ∈ centralizer := fun y => by
  have h1 := state_siteUnit_mul a k l (siteUnit b p q * y)
  have h2 := state_siteUnit_mul b p q (y * siteUnit a k l)
  simp only [mul_assoc] at *
  refine mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero (amp_ne_zero l) (amp_ne_zero q))) ?_
  linear_combination amp q ^ 2 * h1 + amp k ^ 2 * h2 +
    (amp k * amp p + amp l * amp q) * state (y * (siteUnit a k l * siteUnit b p q)) * h

/-! ### The exchange of two sites -/

/-- The exchange of the sites `a` and `b`. -/
noncomputable def swap (a b : ℕ) : TensorTower 2 := ∑ k, ∑ l, siteUnit a k l * siteUnit b l k

/-- The exchange of two sites lies in the centralizer. -/
theorem swap_mem_centralizer (a b : ℕ) : swap a b ∈ centralizer :=
  sum_mem fun _ _ => sum_mem fun _ _ => siteUnit_mul_siteUnit_mem (mul_comm _ _) a b

/-- The exchange of two sites of `T` lies at the sites of `T`. -/
theorem swap_mem (ha : a ∈ T) (hb : b ∈ T) : swap a b ∈ loc 2 T :=
  sum_mem fun k _ => sum_mem fun l _ =>
    mul_mem (loc_mono (Finset.singleton_subset_iff.2 ha) (siteUnit_mem_loc a k l))
      (loc_mono (Finset.singleton_subset_iff.2 hb) (siteUnit_mem_loc b l k))

/-- The exchange of two sites is self-adjoint. -/
theorem star_swap (hab : a ≠ b) : star (swap a b) = swap a b := by
  simp only [swap, star_sum, star_mul, star_siteUnit]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    siteUnit_commute_siteUnit hab.symm l k k l

/-- The exchange of two sites moves a matrix unit from one to the other. -/
theorem swap_mul_siteUnit (hab : a ≠ b) (p q : Fin 2) :
    swap a b * siteUnit a p q = siteUnit b p q * swap a b := by
  have h1 : ∀ k l, siteUnit a k l * siteUnit b l k * siteUnit a p q =
      if l = p then siteUnit a k q * siteUnit b p k else 0 := fun k l => by
    rw [mul_assoc, siteUnit_commute_siteUnit hab.symm, ← mul_assoc, siteUnit_mul_siteUnit]
    split_ifs with h
    · rw [h]
    · rw [zero_mul]
  have h2 : ∀ k l, siteUnit b p q * (siteUnit a k l * siteUnit b l k) =
      if l = q then siteUnit a k q * siteUnit b p k else 0 := fun k l => by
    rw [← mul_assoc, siteUnit_commute_siteUnit hab.symm, mul_assoc, siteUnit_mul_siteUnit]
    by_cases h : q = l
    · rw [if_pos h, if_pos h.symm, h]
    · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
  simp only [swap, Finset.sum_mul, Finset.mul_sum, h1, h2, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

/-- The exchange of two sites is an involution. -/
theorem swap_mul_swap (hab : a ≠ b) : swap a b * swap a b = 1 := by
  have h : ∀ k l p q : Fin 2, siteUnit a k l * siteUnit b l k * (siteUnit a p q * siteUnit b q p) =
      if l = p then if k = q then siteUnit a k k * siteUnit b l l else 0 else 0 := fun k l p q => by
    rw [pair_mul_pair hab]
    split_ifs <;> simp_all
  simp only [swap, Finset.sum_mul, Finset.mul_sum, h, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [← Finset.sum_mul, sum_siteUnit_diag, one_mul]

/-- Moving an element from the site `a` to a site that `y` does not touch integrates out the site
`a`. -/
theorem state_mul_swap_mul_swap {S : Finset ℕ} (hab : a ≠ b) (hbS : b ∉ S) (hbT : b ∉ T)
    {y x : TensorTower 2} (hy : y ∈ loc 2 S) (hx : x ∈ loc 2 T) :
    state (y * (swap a b * x * swap a b)) = state (y * integrate a x) := by
  classical
  have ha : a ∈ insert a T := Finset.mem_insert_self a T
  have hb : b ∉ insert a T := by simp [hbT, hab.symm]
  obtain ⟨z, hz, rfl⟩ := exists_eq_sum_mul_siteUnit ha (loc_mono (Finset.subset_insert a T) hx)
  have hs : swap a b ∈ loc 2 {a, b} := swap_mem (by simp) (by simp)
  have hd : Disjoint {a, b} ((insert a T).erase a) := by
    rw [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
    exact ⟨Finset.notMem_erase _ _, fun h => hb (Finset.mem_of_mem_erase h)⟩
  have h1 : ∀ k l, swap a b * (z k l * siteUnit a k l) * swap a b = z k l * siteUnit b k l :=
    fun k l => by
      rw [← mul_assoc, commute_of_mem_loc hd hs (hz k l), mul_assoc (z k l), swap_mul_siteUnit hab,
        mul_assoc, mul_assoc, swap_mul_swap hab, mul_one]
  have h2 : ∀ k l, state (y * (z k l * siteUnit b k l)) =
      state (y * integrate a (z k l * siteUnit a k l)) := fun k l => by
    rw [integrate_mul_siteUnit (Finset.notMem_erase a _) (hz k l), ← mul_assoc,
      state_mul_siteUnit (T := S ∪ (insert a T).erase a) (fun h => (Finset.mem_union.1 h).elim hbS
        fun h => hb (Finset.mem_of_mem_erase h)) (mul_mem (loc_mono Finset.subset_union_left hy)
        (loc_mono Finset.subset_union_right (hz k l)))]
    split_ifs
    · rw [mul_smul_comm, map_smul, smul_eq_mul]
    · rw [mul_zero, map_zero]
  simp only [Finset.mul_sum, Finset.sum_mul, map_sum, h1, h2]

/-! ### The Jones projections -/

/-- The operator `∑ k l, c k * c l • |k, 1 - k⟩⟨l, 1 - l|` at the sites `a` and `b`. -/
noncomputable def pairProj (c : Fin 2 → ℂ) (a b : ℕ) : TensorTower 2 :=
  ∑ k, ∑ l, (c k * c l) • (siteUnit a k l * siteUnit b k.rev l.rev)

/-- The operator with the two sites in the other order. -/
theorem pairProj_comm (c : Fin 2 → ℂ) (hab : a ≠ b) :
    pairProj c a b = pairProj (fun k => c k.rev) b a := by
  unfold pairProj
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_rev, Fin.rev_rev, siteUnit_commute_siteUnit hab]

/-- The operator is of rank one at its two sites. -/
theorem pairProj_mul_siteUnit_mul_pairProj (c : Fin 2 → ℂ) (hab : a ≠ b) (m n : Fin 2) :
    pairProj c a b * siteUnit a m n * pairProj c a b =
      if m = n then c m ^ 2 • pairProj c a b else 0 := by
  have h1 : ∀ k l, siteUnit a k l * siteUnit b k.rev l.rev * siteUnit a m n =
      if l = m then siteUnit a k n * siteUnit b k.rev m.rev else 0 := fun k l => by
    rw [mul_assoc, siteUnit_commute_siteUnit hab.symm, ← mul_assoc, siteUnit_mul_siteUnit]
    split_ifs with h
    · rw [h]
    · rw [zero_mul]
  have h2 : pairProj c a b * siteUnit a m n =
      ∑ k, (c k * c m) • (siteUnit a k n * siteUnit b k.rev m.rev) := by
    simp only [pairProj, Finset.sum_mul, smul_mul_assoc, h1, smul_ite, smul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h3 : ∀ k p q, siteUnit a k n * siteUnit b k.rev m.rev *
      (siteUnit a p q * siteUnit b p.rev q.rev) =
      if p = m then if m = n then siteUnit a k q * siteUnit b k.rev q.rev else 0 else 0 :=
    fun k p q => by
      simp only [pair_mul_pair hab, Fin.rev_inj]
      rcases eq_or_ne p m with rfl | hp
      · rcases eq_or_ne n p with rfl | hn
        · simp
        · rw [if_neg hn, zero_mul, if_pos rfl, if_neg hn.symm]
      · rw [if_neg hp.symm, mul_zero, if_neg hp]
  rw [h2, pairProj]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, h3, smul_ite, smul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs
  · rw [Finset.sum_comm]
    simp only [Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring_nf
  · rfl

/-- The projection onto the vector `∑ k, amp k • |k, 1 - k⟩` of the sites `a` and `b`. -/
noncomputable abbrev proj (a b : ℕ) : TensorTower 2 := pairProj amp a b

/-- The projection lies in the centralizer. -/
theorem proj_mem_centralizer (a b : ℕ) : proj a b ∈ centralizer :=
  sum_mem fun k _ => sum_mem fun l _ => centralizer.smul_mem
    (siteUnit_mul_siteUnit_mem ((amp_mul_amp_rev k).trans (amp_mul_amp_rev l).symm) a b) _

/-- The projection at two sites of `T` lies at the sites of `T`. -/
theorem proj_mem (ha : a ∈ T) (hb : b ∈ T) : proj a b ∈ loc 2 T :=
  sum_mem fun k _ => sum_mem fun l _ => (loc 2 T).smul_mem
    (mul_mem (loc_mono (Finset.singleton_subset_iff.2 ha) (siteUnit_mem_loc a k l))
      (loc_mono (Finset.singleton_subset_iff.2 hb) (siteUnit_mem_loc b k.rev l.rev))) _

/-- The projection is a projection. -/
theorem isStarProjection_proj (hab : a ≠ b) : IsStarProjection (proj a b) := by
  constructor
  · have h : ∀ m, proj a b * siteUnit a m m * proj a b = amp m ^ 2 • proj a b := fun m => by
      rw [pairProj_mul_siteUnit_mul_pairProj amp hab, if_pos rfl]
    calc proj a b * proj a b = ∑ m, proj a b * siteUnit a m m * proj a b := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, sum_siteUnit_diag, mul_one]
      _ = proj a b := by simp only [h, ← Finset.sum_smul, sum_amp_sq, one_smul]
  · simp only [IsSelfAdjoint, pairProj, star_sum, star_smul, star_mul, star_siteUnit,
      Complex.star_def, conj_amp]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
      rw [siteUnit_commute_siteUnit hab.symm]

/-- The projection at the sites `a` and `b` implements the expectation that integrates out `a`, on
the elements that do not touch `b`. -/
theorem proj_mul_mul_proj (hab : a ≠ b) (hb : b ∉ T) {x : TensorTower 2} (hx : x ∈ loc 2 T) :
    proj a b * x * proj a b = integrate a x * proj a b := by
  classical
  have ha : a ∈ insert a T := Finset.mem_insert_self a T
  have hb : b ∉ insert a T := by simp [hb, hab.symm]
  obtain ⟨z, hz, rfl⟩ := exists_eq_sum_mul_siteUnit ha (loc_mono (Finset.subset_insert a T) hx)
  have hd : Disjoint {a, b} ((insert a T).erase a) := by
    rw [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
    exact ⟨Finset.notMem_erase _ _, fun h => hb (Finset.mem_of_mem_erase h)⟩
  have h1 : ∀ k l, proj a b * (z k l * siteUnit a k l) * proj a b =
      integrate a (z k l * siteUnit a k l) * proj a b := fun k l => by
    rw [← mul_assoc, commute_of_mem_loc hd (proj_mem (by simp) (by simp)) (hz k l), mul_assoc,
      mul_assoc, ← mul_assoc (proj a b), pairProj_mul_siteUnit_mul_pairProj amp hab,
      integrate_mul_siteUnit (Finset.notMem_erase a _) (hz k l)]
    split_ifs
    · rw [mul_smul_comm, smul_mul_assoc]
    · rw [mul_zero, zero_mul]
  simp only [Finset.mul_sum, Finset.sum_mul, map_sum, h1]

/-- The Markov property: the projection at the sites `a` and `b` is independent of the elements that
do not touch `b`. -/
theorem state_mul_proj (hab : a ≠ b) (hb : b ∉ T) {x : TensorTower 2} (hx : x ∈ loc 2 T) :
    state (x * proj a b) = (12 / 25) ^ 2 * state x := by
  classical
  have hb : b ∉ insert a T := by simp [hb, hab.symm]
  have h : ∀ k l, state (x * (siteUnit a k l * siteUnit b k.rev l.rev)) =
      if k = l then amp k.rev ^ 2 * state (x * siteUnit a k l) else 0 := fun k l => by
    rw [← mul_assoc, state_mul_siteUnit hb (mul_mem (loc_mono (Finset.subset_insert a T) hx)
      (loc_mono (by simp) (siteUnit_mem_loc a k l)))]
    simp only [Fin.rev_inj]
  have h2 : ∀ k, amp k * amp k * (amp k.rev ^ 2 * state (x * siteUnit a k k)) =
      (12 / 25) ^ 2 * state (x * siteUnit a k k) := fun k => by
    rw [← amp_mul_amp_rev k]
    ring
  simp only [pairProj, Finset.mul_sum, mul_smul_comm, map_sum, map_smul, h, smul_eq_mul, mul_ite,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, h2]
  rw [← Finset.mul_sum, ← map_sum, ← Finset.mul_sum, sum_siteUnit_diag, mul_one]

/-- The multiples of the projection are the multiples by elements that do not touch `b`. -/
theorem integrate_mul_proj_mul_proj (hab : a ≠ b) (z : TensorTower 2) :
    integrate b (z * proj a b) * proj a b = ((12 / 25) ^ 2 : ℂ) • (z * proj a b) := by
  have h : ∀ k l, siteUnit b l k * (z * proj a b * siteUnit b k l) * proj a b =
      if k = l then amp k.rev ^ 2 • (siteUnit b k k * (z * proj a b)) else 0 := fun k l => by
    have h1 := pairProj_mul_siteUnit_mul_pairProj (fun k => amp k.rev) hab.symm k l
    rw [← pairProj_comm amp hab] at h1
    rw [mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (proj a b), h1]
    split_ifs with hkl
    · rw [hkl, mul_smul_comm, mul_smul_comm]
    · rw [mul_zero, mul_zero]
  have h2 : ∀ k, amp k ^ 2 * amp k.rev ^ 2 = (12 / 25) ^ 2 := fun k => by
    rw [← mul_pow, amp_mul_amp_rev]
  simp only [integrate_apply, Finset.sum_mul, smul_mul_assoc, h, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, smul_smul, h2]
  rw [← Finset.smul_sum, ← Finset.sum_mul, sum_siteUnit_diag, one_mul]

end ComparisonTheorems.StronglyAmenable.ProductState
