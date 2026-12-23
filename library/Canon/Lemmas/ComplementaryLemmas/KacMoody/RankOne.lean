import Canon.AlgebraicGeometry.Group.KacMoody.Lattice
import Canon.Lemmas.ComplementaryLemmas.KacMoody.SL2Presentation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# The relations of `SL_2` on an integrable lattice

Let `x(a) = ∑ aⁿ e_i^{(n)}` and `y(a) = ∑ aⁿ f_i^{(n)}` be the root subgroups of a simple root on an
integrable lattice, over a commutative ring, and `w(u) = x(u) y(-1/u) x(u)` for a unit `u`. Then
`w(1) x(a) = y(-a) w(1)`, and with the coroot `h` one has `w(u) = h(u) w(1)` and
`w(1) h(u) = h(1/u) w(1)`. The torus normalises the root subgroups.
-/

noncomputable section

open Finsupp

namespace ComplementaryLemmas.IntegrableLattice

section Scale

variable {R B : Type*} [CommRing R]

/-- The operator that multiplies the basis vector `b` by `χ b`. -/
def scale (χ : B → R) : (B →₀ R) →ₗ[R] B →₀ R :=
  linearCombination R fun b ↦ single b (χ b)

/-- The coordinates of the image of a vector. -/
theorem scale_apply (χ : B → R) (v : B →₀ R) (b : B) : scale χ v b = χ b * v b := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, Finsupp.add_apply, hv, hw, Finsupp.add_apply, mul_add]
  | single b' c =>
    rw [scale, linearCombination_single, Finsupp.smul_apply, single_apply, single_apply]
    split_ifs with h
    · rw [h, smul_eq_mul, mul_comm]
    · simp

/-- The image of a basis vector. -/
theorem scale_single (χ : B → R) (b : B) : scale χ (single b 1) = χ b • single b 1 := by
  rw [scale, linearCombination_single, one_smul, smul_single, smul_eq_mul, mul_one]

/-- The coordinates of an integral vector. -/
theorem ofInt_apply (v : B →₀ ℤ) (b : B) : ofInt R v b = v b := by
  simp [ofInt]

/-- The base change to the integers. -/
theorem baseChange_int (φ : (B →₀ ℤ) →ₗ[ℤ] B →₀ ℤ) : baseChange ℤ φ = φ := by
  refine lhom_ext' fun b ↦ LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, lsingle_apply, baseChange_single]
  exact Finsupp.ext fun b' ↦ ofInt_apply _ b'

/-- An integral operator that shifts the values of `χ` by `d`. -/
theorem scale_comp_of_add {χ : B → ℤ} {φ : (B →₀ ℤ) →ₗ[ℤ] B →₀ ℤ} {d : ℤ}
    (h : ∀ b b', φ (single b 1) b' ≠ 0 → χ b' = χ b + d) (v : B →₀ ℤ) :
    scale χ (φ v) = φ (scale χ v) + d • φ v := by
  have h1 : scale χ ∘ₗ φ = φ ∘ₗ scale χ + d • φ := by
    refine lhom_ext' fun b ↦ LinearMap.ext_ring (Finsupp.ext fun b' ↦ ?_)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, lsingle_apply,
      scale_single, map_smul, scale_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases h0 : φ (single b 1) b' = 0
    · rw [h0]; ring
    · rw [h b b' h0]; ring
  exact LinearMap.congr_fun h1 v

end Scale

variable {I X : Type*} [Finite I] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {D : KacMoodyRootDatum I X} (M : IntegrableLattice D)

section Commutation

variable (i : I)

/-- The coroot `i` acts on the lattice through the weights. -/
def corootOp : (M.basis →₀ ℤ) →ₗ[ℤ] M.basis →₀ ℤ := scale fun b ↦ D.coroot i (M.weight b)

/-- The weights of the divided powers. -/
theorem corootOp_divPow (s : ℤˣ) (n : ℕ) (v : M.basis →₀ ℤ) :
    M.corootOp i (M.divPow s i n v) =
      M.divPow s i n (M.corootOp i v) + (2 * s * n : ℤ) • M.divPow s i n v := by
  refine scale_comp_of_add (fun b b' h ↦ ?_) v
  rw [M.weight_of_ne_zero s i n b b' h, map_add, map_zsmul, D.coroot_root,
    D.cartan_isGeneralizedCartan.diag, smul_eq_mul]
  ring

/-- The bracket of the two Chevalley generators, for both signs. -/
theorem divPow_bracket (s : ℤˣ) (v : M.basis →₀ ℤ) : M.divPow s i 1 (M.divPow (-s) i 1 v) =
    M.divPow (-s) i 1 (M.divPow s i 1 v) + (s : ℤ) • M.corootOp i v := by
  have h1 : M.divPow 1 i 1 ∘ₗ M.divPow (-1) i 1 - M.divPow (-1) i 1 ∘ₗ M.divPow 1 i 1 =
      M.corootOp i := by
    refine lhom_ext' fun b ↦ LinearMap.ext_ring ?_
    exact (M.bracket_self i b).trans (scale_single (fun b ↦ D.coroot i (M.weight b)) b).symm
  have h2 := LinearMap.congr_fun h1 v
  rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply] at h2
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [← h2]
    simp
  · rw [← h2]
    simp

/-- The composition of a generator with a divided power. -/
theorem divPow_one_apply (s : ℤˣ) (n : ℕ) (v : M.basis →₀ ℤ) :
    M.divPow s i 1 (M.divPow s i n v) = ((n : ℤ) + 1) • M.divPow s i (n + 1) v := by
  have h1 := LinearMap.congr_fun (M.divPow_comp s i 1 n) v
  rw [LinearMap.comp_apply, Nat.choose_one_right, LinearMap.smul_apply, add_comm 1 n] at h1
  rw [h1, ← Nat.cast_succ, natCast_zsmul]

/-- The other generator past a divided power. -/
theorem divPow_neg_apply (s : ℤˣ) (n : ℕ) (v : M.basis →₀ ℤ) :
    M.divPow (-s) i 1 (M.divPow s i (n + 1) v) = M.divPow s i (n + 1) (M.divPow (-s) i 1 v) -
      (s : ℤ) • M.divPow s i n (M.corootOp i v) - (n : ℤ) • M.divPow s i n v := by
  induction n generalizing v with
  | zero =>
    rw [zero_add, M.divPow_bracket, M.divPow_zero]
    simp
  | succ n ih =>
    have hs : (s : ℤ) * s = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    refine smul_right_injective _ (by positivity : ((n : ℤ) + 1 + 1) ≠ 0) ?_
    have h1 := M.divPow_bracket i s (M.divPow s i (n + 1) v)
    rw [ih, map_sub, map_sub, map_zsmul, map_zsmul, M.divPow_one_apply, M.divPow_one_apply,
      M.divPow_one_apply, M.divPow_one_apply, map_zsmul, M.corootOp_divPow] at h1
    push_cast at h1 ⊢
    linear_combination (norm := module) -h1 - (2 * ((n : ℤ) + 1) * hs) • M.divPow s i (n + 1) v

/-- The root subgroups over the integers, as finite sums. -/
theorem rootAction_int_apply (s : ℤˣ) (a : ℤ) {v : M.basis →₀ ℤ} {N : ℕ}
    (h : ∀ n ≥ N, M.divPow s i n v = 0) :
    M.rootAction ℤ s i a v = ∑ n ∈ Finset.range N, a ^ n • M.divPow s i n v := by
  rw [M.rootAction_apply s i a fun n hn ↦ by rw [baseChange_int]; exact h n hn]
  simp only [baseChange_int]

/-- Almost all divided powers kill a vector. -/
theorem exists_divPow_apply_eq_zero (s : ℤˣ) (v : M.basis →₀ ℤ) :
    ∃ N, ∀ n ≥ N, M.divPow s i n v = 0 := by
  obtain ⟨N, hN⟩ := M.exists_forall_divPow_eq_zero s i v
  exact ⟨N, fun n hn ↦ by simpa only [baseChange_int] using hN n hn⟩

/-- A generator applied to an element of its root subgroup. -/
theorem divPow_one_rootAction (s : ℤˣ) (a : ℤ) {v : M.basis →₀ ℤ} {N : ℕ}
    (h : ∀ n ≥ N, M.divPow s i n v = 0) : a • M.divPow s i 1 (M.rootAction ℤ s i a v) =
      ∑ n ∈ Finset.range N, (a ^ n * n) • M.divPow s i n v := by
  rw [M.rootAction_int_apply i s a h, map_sum, Finset.smul_sum,
    ← add_zero (∑ n ∈ Finset.range N, (a ^ n * n) • M.divPow s i n v),
    ← smul_zero (a ^ N * N), ← h N le_rfl, ← Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [map_smul, divPow_one_apply, smul_smul, Nat.cast_zero, mul_zero, zero_smul, add_zero]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 1
  push_cast
  ring

/-- The coroot past an element of a root subgroup. -/
theorem corootOp_rootAction (s : ℤˣ) (a : ℤ) (v : M.basis →₀ ℤ) :
    M.corootOp i (M.rootAction ℤ s i a v) = M.rootAction ℤ s i a (M.corootOp i v) +
      (2 * s * a : ℤ) • M.divPow s i 1 (M.rootAction ℤ s i a v) := by
  obtain ⟨N, hN⟩ := M.exists_divPow_apply_eq_zero i s v
  have hN' (n : ℕ) (hn : n ≥ N) : M.divPow s i n (M.corootOp i v) = 0 := by
    have h1 := M.corootOp_divPow i s n v
    rw [hN n hn, map_zero, smul_zero, add_zero] at h1
    exact h1.symm
  rw [mul_smul, M.divPow_one_rootAction i s a hN, M.rootAction_int_apply i s a hN,
    M.rootAction_int_apply i s a hN', map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_smul, M.corootOp_divPow]
  module

/-- The other generator past an element of a root subgroup. -/
theorem divPow_neg_rootAction (s : ℤˣ) (a : ℤ) (v : M.basis →₀ ℤ) :
    M.divPow (-s) i 1 (M.rootAction ℤ s i a v) = M.rootAction ℤ s i a (M.divPow (-s) i 1 v) -
      (s * a : ℤ) • M.rootAction ℤ s i a (M.corootOp i v) -
        (a * a) • M.divPow s i 1 (M.rootAction ℤ s i a v) := by
  obtain ⟨N, hN⟩ := M.exists_divPow_apply_eq_zero i s v
  have hN' (n : ℕ) (hn : n ≥ N) : M.divPow s i n (M.corootOp i v) = 0 := by
    have h1 := M.corootOp_divPow i s n v
    rw [hN n hn, map_zero, smul_zero, add_zero] at h1
    exact h1.symm
  have hN'' (n : ℕ) (hn : n ≥ N + 1) : M.divPow s i n (M.divPow (-s) i 1 v) = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_add_le_right hn)
    have h1 := M.divPow_neg_apply i s m v
    rw [hN _ (by omega), hN _ (by omega), hN' _ (by omega), map_zero, smul_zero, smul_zero,
      sub_zero, sub_zero] at h1
    exact h1.symm
  rw [mul_smul a a, M.divPow_one_rootAction i s a hN, M.rootAction_int_apply i s a
    (fun n hn ↦ hN n (le_of_add_le_left hn) : ∀ n ≥ N + 1, M.divPow s i n v = 0),
    M.rootAction_int_apply i s a hN', M.rootAction_int_apply i s a hN'', map_sum,
    Finset.sum_range_succ', Finset.sum_range_succ', Finset.smul_sum, Finset.smul_sum]
  have h0 : M.divPow (-s) i 1 (a ^ 0 • M.divPow s i 0 v) =
      a ^ 0 • M.divPow s i 0 (M.divPow (-s) i 1 v) := by
    rw [M.divPow_zero, pow_zero, one_smul, one_smul, LinearMap.id_apply, LinearMap.id_apply]
  rw [h0, add_sub_right_comm, add_sub_right_comm, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_smul, M.divPow_neg_apply]
  module

/-- A generator commutes with its root subgroup. -/
theorem rootAction_divPow (s : ℤˣ) (a : ℤ) (v : M.basis →₀ ℤ) :
    M.rootAction ℤ s i a (M.divPow s i 1 v) = M.divPow s i 1 (M.rootAction ℤ s i a v) := by
  have hcomm (n : ℕ) (w : M.basis →₀ ℤ) :
      M.divPow s i n (M.divPow s i 1 w) = M.divPow s i 1 (M.divPow s i n w) := by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, M.divPow_comp, M.divPow_comp, add_comm,
      Nat.choose_one_right, add_comm, Nat.choose_succ_self_right]
  obtain ⟨N, hN⟩ := M.exists_divPow_apply_eq_zero i s v
  rw [M.rootAction_int_apply i s a hN, M.rootAction_int_apply i s a (N := N)
    fun n hn ↦ by rw [hcomm, hN n hn, map_zero], map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [hcomm, map_smul]

/-- The element `x(1) y(-1) x(1)` on the lattice. -/
def weylOp : (M.basis →₀ ℤ) →ₗ[ℤ] M.basis →₀ ℤ :=
  M.rootAction ℤ 1 i 1 ∘ₗ M.rootAction ℤ (-1) i (-1) ∘ₗ M.rootAction ℤ 1 i 1

/-- The element `x(1) y(-1) x(1)` carries `e` to `-f` and the coroot to its negative. -/
theorem weylOp_apply_apply (v : M.basis →₀ ℤ) :
    M.weylOp i (M.divPow 1 i 1 v) = -M.divPow (-1) i 1 (M.weylOp i v) ∧
      M.weylOp i (M.corootOp i v) = -M.corootOp i (M.weylOp i v) := by
  set e := M.divPow 1 i 1
  set f := M.divPow (-1) i 1
  set h := M.corootOp i
  set x := M.rootAction ℤ 1 i 1
  set y := M.rootAction ℤ (-1) i (-1)
  have xe (w) : x (e w) = e (x w) := M.rootAction_divPow i 1 1 w
  have xh (w) : x (h w) = h (x w) - (2 : ℤ) • e (x w) := by
    have h1 := M.corootOp_rootAction i 1 1 w
    simp only [Units.val_one, mul_one] at h1
    exact eq_sub_of_add_eq h1.symm
  have yh (w) : y (h w) = h (y w) - (2 : ℤ) • f (y w) := by
    have h1 := M.corootOp_rootAction i (-1) (-1) w
    simp only [Units.val_one, Units.val_neg, mul_neg, neg_neg, mul_one] at h1
    exact eq_sub_of_add_eq h1.symm
  have ye (w) : y (e w) = e (y w) + h (y w) - f (y w) := by
    have h1 := M.divPow_neg_rootAction i (-1) (-1) w
    simp only [Units.val_one, Units.val_neg, mul_neg, neg_neg, mul_one, one_smul] at h1
    have h2 := yh w
    linear_combination (norm := module) h2 - h1
  have xf (w) : x (f w) = f (x w) + h (x w) - e (x w) := by
    have h1 := M.divPow_neg_rootAction i 1 1 w
    simp only [Units.val_one, mul_one, one_smul] at h1
    have h2 := xh w
    linear_combination (norm := module) h2 - h1
  change x (y (x (e v))) = -f (x (y (x v))) ∧ x (y (x (h v))) = -h (x (y (x v)))
  simp only [xe, xh, xf, ye, yh, map_add, map_sub, map_zsmul]
  constructor <;> module

/-- The element `x(1) y(-1) x(1)` carries the divided powers of `e` to those of `-f`. -/
theorem weylOp_divPow (n : ℕ) (v : M.basis →₀ ℤ) :
    M.weylOp i (M.divPow 1 i n v) = (-1 : ℤ) ^ n • M.divPow (-1) i n (M.weylOp i v) := by
  induction n generalizing v with
  | zero => simp [M.divPow_zero]
  | succ n ih =>
    refine smul_right_injective _ (by positivity : ((n : ℤ) + 1) ≠ 0) ?_
    have h1 := (M.weylOp_apply_apply i (M.divPow 1 i n v)).1
    rw [M.divPow_one_apply, ih, map_smul, map_smul, M.divPow_one_apply] at h1
    refine h1.trans ?_
    simp only [pow_succ]
    module

end Commutation

variable {R : Type*} [CommRing R]

/-- A diagonal operator past an element of a root subgroup. -/
theorem scale_rootAction {s : ℤˣ} {i : I} {χ : M.basis → R} {c : R}
    (h : ∀ n b b', M.divPow s i n (single b 1) b' ≠ 0 → χ b' = χ b * c ^ n) (a : R)
    (v : M.basis →₀ R) :
    scale χ (M.rootAction R s i a v) = M.rootAction R s i (c * a) (scale χ v) := by
  have h1 : scale χ ∘ₗ M.rootAction R s i a = M.rootAction R s i (c * a) ∘ₗ scale χ := by
    refine lhom_ext' fun b ↦ LinearMap.ext_ring ?_
    obtain ⟨N, hN⟩ := M.exists_forall_divPow_eq_zero s i (single b (1 : R))
    simp only [LinearMap.comp_apply, lsingle_apply, scale_single, map_smul]
    rw [M.rootAction_apply s i a hN, M.rootAction_apply s i (c * a) hN, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ Finsupp.ext fun b' ↦ ?_
    rw [map_smul, baseChange_single]
    simp only [Finsupp.smul_apply, scale_apply, ofInt_apply, smul_eq_mul]
    by_cases h0 : M.divPow s i n (single b 1) b' = 0
    · rw [h0, Int.cast_zero, mul_zero, mul_zero, mul_zero, mul_zero]
    · rw [h n b b' h0]
      ring
  exact LinearMap.congr_fun h1 v

/-- The torus normalises the root subgroups. -/
theorem torusEnd_mul_rootEnd (t : Multiplicative X →* Rˣ) (s : ℤˣ) (i : I) (a : R) :
    M.torusEnd R t * M.rootEnd R s i (.ofAdd a) =
      M.rootEnd R s i (.ofAdd (((t (.ofAdd (D.root i))) ^ (s : ℤ) : Rˣ) * a)) * M.torusEnd R t := by
  refine LinearMap.ext fun v ↦ M.scale_rootAction (χ := fun b ↦ (t (.ofAdd (M.weight b)) : R))
    (fun n b b' h ↦ ?_) a v
  rw [M.weight_of_ne_zero s i n b b' h, ofAdd_add, map_mul, ofAdd_zsmul, map_zpow, zpow_mul,
    zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]

/-- Integral elements of the root subgroups over a ring are the base changes of those over the
integers. -/
theorem rootAction_intCast (s : ℤˣ) (i : I) (a : ℤ) :
    M.rootAction R s i (a : R) = baseChange R (M.rootAction ℤ s i a) := by
  refine lhom_ext' fun b ↦ LinearMap.ext_ring ?_
  obtain ⟨N, hN⟩ := M.exists_divPow_eq_zero s i b
  rw [LinearMap.comp_apply, lsingle_apply, LinearMap.comp_apply, lsingle_apply, baseChange_single,
    M.rootAction_int_apply i s a hN, M.rootAction_apply s i (a : R) (N := N)
      fun n hn ↦ by rw [baseChange_single, hN n hn, map_zero], map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [baseChange_single, map_zsmul, ← Int.cast_pow, Int.cast_smul_eq_zsmul]

/-- The weights and the degrees of the coordinates of the image of a basis vector under
`x(1) y(-1) x(1)`. -/
theorem weight_of_weylOp_ne_zero {i : I} {b b' : M.basis} (h : M.weylOp i (single b 1) b' ≠ 0) :
    D.coroot i (M.weight b') = -D.coroot i (M.weight b) ∧
      M.degree b' i = M.degree b i - D.coroot i (M.weight b) := by
  classical
  have h1 := DFunLike.congr_fun (M.weylOp_apply_apply i (single b 1)).2 b'
  rw [corootOp, scale_single, map_smul, Finsupp.neg_apply, Finsupp.smul_apply, scale_apply,
    smul_eq_mul, ← neg_mul] at h1
  have h1 := mul_right_cancel₀ h h1
  let κ : M.basis → ℤ := fun b ↦ D.coroot i (M.weight b) - 2 * M.degree b i
  have hκ (s : ℤˣ) (a : ℤ) (v : M.basis →₀ ℤ) :
      scale κ (M.rootAction ℤ s i a v) = M.rootAction ℤ s i a (scale κ v) := by
    rw [M.scale_rootAction (c := 1), one_mul]
    intro n b b' h
    rw [one_pow, mul_one]
    simp only [κ]
    rw [M.weight_of_ne_zero s i n b b' h, M.degree_of_ne_zero s i n b b' h, map_add, map_zsmul,
      D.coroot_root, D.cartan_isGeneralizedCartan.diag, Finsupp.add_apply, single_eq_same,
      smul_eq_mul]
    ring
  have h2 : scale κ (M.weylOp i (single b 1)) = M.weylOp i (scale κ (single b 1)) := by
    simp only [weylOp, LinearMap.comp_apply, hκ]
  have h2 := DFunLike.congr_fun h2 b'
  rw [scale_single, map_smul, Finsupp.smul_apply, scale_apply, smul_eq_mul] at h2
  have h2 := mul_right_cancel₀ h h2
  simp only [κ] at h2
  exact ⟨by linarith, by linarith⟩

variable (R) in
/-- The element `w(u) = x(u) y(-1/u) x(u)`. -/
def weylEnd (i : I) (u : Rˣ) : Module.End R (M.basis →₀ R) :=
  M.rootEnd R 1 i (.ofAdd (u : R)) * M.rootEnd R (-1) i (.ofAdd (-((u⁻¹ : Rˣ) : R))) *
    M.rootEnd R 1 i (.ofAdd (u : R))

/-- The element `w(1)` is defined over the integers. -/
theorem weylEnd_one (i : I) : M.weylEnd R i 1 = baseChange R (M.weylOp i) := by
  have h1 := M.rootAction_intCast (R := R) 1 i 1
  have h2 := M.rootAction_intCast (R := R) (-1) i (-1)
  rw [Int.cast_one] at h1
  rw [Int.cast_neg, Int.cast_one] at h2
  rw [weylOp, baseChange_comp, baseChange_comp, ← h1, ← h2, weylEnd, inv_one, Units.val_one,
    mul_assoc]
  rfl

/-- The relation `w(1) x(a) = y(-a) w(1)`. -/
theorem weylEnd_mul_rootEnd (i : I) (a : R) :
    M.weylEnd R i 1 * M.rootEnd R 1 i (.ofAdd a) =
      M.rootEnd R (-1) i (.ofAdd (-a)) * M.weylEnd R i 1 := by
  rw [weylEnd_one]
  refine lhom_ext' fun b ↦ LinearMap.ext_ring ?_
  change baseChange R (M.weylOp i) (M.rootAction R 1 i a (single b 1)) =
    M.rootAction R (-1) i (-a) (baseChange R (M.weylOp i) (single b 1))
  obtain ⟨N, hN⟩ := M.exists_forall_divPow_eq_zero 1 i (single b (1 : R))
  obtain ⟨N', hN'⟩ := M.exists_forall_divPow_eq_zero (-1) i
    (baseChange R (M.weylOp i) (single b 1))
  rw [M.rootAction_apply 1 i a fun n hn ↦ hN n (le_of_max_le_left hn : N ≤ n),
    M.rootAction_apply (-1) i (-a) fun n hn ↦ hN' n (le_of_max_le_right hn : N' ≤ n), map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_smul, baseChange_single, baseChange_single, baseChange_ofInt, baseChange_ofInt,
    M.weylOp_divPow, map_zsmul, neg_pow a, ← Int.cast_smul_eq_zsmul R, smul_smul, mul_comm]
  push_cast
  rfl

variable (D R) in
/-- The coroot `i`, as a homomorphism from the units to the torus. -/
def cocharacter (i : I) : Rˣ →* Multiplicative X →* Rˣ where
  toFun u := (zpowersHom Rˣ u).comp (AddMonoidHom.toMultiplicative (D.coroot i).toAddMonoidHom)
  map_one' := by ext; simp
  map_mul' u v := by ext; simp [mul_zpow]

/-- The values of the coroot `i`. -/
theorem cocharacter_apply (i : I) (u : Rˣ) (x : X) :
    cocharacter D R i u (.ofAdd x) = u ^ D.coroot i x := by
  simp [cocharacter]

/-- The coordinates of the image of a vector under the torus. -/
theorem torusEnd_apply (t : Multiplicative X →* Rˣ) (v : M.basis →₀ R) (b : M.basis) :
    M.torusEnd R t v b = t (.ofAdd (M.weight b)) * v b :=
  scale_apply _ v b

/-- The relation `w(1) h(u) = h(1/u) w(1)`. -/
theorem weylEnd_mul_torusEnd (i : I) (u : Rˣ) :
    M.weylEnd R i 1 * M.torusEnd R (cocharacter D R i u) =
      M.torusEnd R (cocharacter D R i u⁻¹) * M.weylEnd R i 1 := by
  rw [weylEnd_one]
  refine lhom_ext' fun b ↦ LinearMap.ext_ring (Finsupp.ext fun b' ↦ ?_)
  change baseChange R (M.weylOp i) (scale (fun b ↦ (cocharacter D R i u (.ofAdd (M.weight b)) : R))
    (single b 1)) b' = M.torusEnd R _ (baseChange R (M.weylOp i) (single b 1)) b'
  rw [scale_single, map_smul, Finsupp.smul_apply, torusEnd_apply, baseChange_single, ofInt_apply,
    smul_eq_mul]
  by_cases h : M.weylOp i (single b 1) b' = 0
  · rw [h, Int.cast_zero, mul_zero, mul_zero]
  · rw [cocharacter_apply, cocharacter_apply, (M.weight_of_weylOp_ne_zero h).1, inv_zpow', neg_neg]

/-- The relation `w(u) = h(u) w(1)`. -/
theorem weylEnd_eq (i : I) (u : Rˣ) :
    M.weylEnd R i u = M.torusEnd R (cocharacter D R i u) * M.weylEnd R i 1 := by
  let χ : M.basis → R := fun b ↦ ((u ^ M.degree b i : Rˣ) : R)
  have hχ (s : ℤˣ) (a : R) (v : M.basis →₀ R) : scale χ (M.rootAction R s i a v) =
      M.rootAction R s i (((u ^ (s : ℤ) : Rˣ) : R) * a) (scale χ v) := by
    refine M.scale_rootAction (fun n b b' h ↦ ?_) a v
    simp only [χ]
    rw [M.degree_of_ne_zero s i n b b' h, Finsupp.add_apply, single_eq_same, zpow_add, zpow_mul,
      zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]
  refine lhom_ext' fun b ↦ LinearMap.ext_ring (Finsupp.ext fun b' ↦ ?_)
  have h1 : M.weylEnd R i u (scale χ (single b 1)) = scale χ (M.weylEnd R i 1 (single b 1)) := by
    simp only [weylEnd, Module.End.mul_apply]
    change M.rootAction R 1 i _ (M.rootAction R (-1) i _ (M.rootAction R 1 i _ _)) =
      scale χ (M.rootAction R 1 i _ (M.rootAction R (-1) i _ (M.rootAction R 1 i _ _)))
    simp only [hχ, toAdd_ofAdd]
    simp
  have h2 := DFunLike.congr_fun h1 b'
  rw [scale_single, map_smul, Finsupp.smul_apply, scale_apply, smul_eq_mul] at h2
  refine (u ^ M.degree b i).isUnit.mul_left_cancel (h2.trans ?_)
  change _ = _ * M.torusEnd R _ (M.weylEnd R i 1 (single b 1)) b'
  rw [torusEnd_apply, cocharacter_apply, weylEnd_one, baseChange_single, ofInt_apply, ← mul_assoc]
  by_cases h : M.weylOp i (single b 1) b' = 0
  · rw [h, Int.cast_zero, mul_zero, mul_zero]
  · simp only [χ]
    rw [(M.weight_of_weylOp_ne_zero h).1, (M.weight_of_weylOp_ne_zero h).2, ← Units.val_mul,
      ← zpow_add, sub_eq_add_neg]

section Field

variable (k : Type*) [Field k]

/-- The element `w(u)` in the group of automorphisms. -/
theorem val_weyl (i : I) (u : kˣ) : (SL2Presentation.weyl (M.rootEnd k 1 i).toHomUnits
    (M.rootEnd k (-1) i).toHomUnits u).val = M.weylEnd k i u := by
  rw [weylEnd, Units.val_inv_eq_inv_val]
  rfl

/-- The root subgroups of the simple root `i` and the coroot satisfy the relations of `SL_2`. -/
theorem relations (i : I) : SL2Presentation.Relations (M.rootEnd k 1 i).toHomUnits
    (M.rootEnd k (-1) i).toHomUnits ((M.torusEnd k).comp (cocharacter D k i)).toHomUnits where
  diag_conj u a := by
    rw [mul_inv_eq_iff_eq_mul]
    refine Units.ext ((M.torusEnd_mul_rootEnd (cocharacter D k i u) 1 i a).trans ?_)
    rw [cocharacter_apply, D.coroot_root, D.cartan_isGeneralizedCartan.diag, Units.val_one,
      zpow_one, zpow_ofNat, Units.val_pow_eq_pow_val]
    rfl
  weyl_eq u := by
    refine Units.ext ((M.val_weyl k i u).trans ((M.weylEnd_eq i u).trans ?_))
    rw [← val_weyl]
    rfl
  weyl_conj a := by
    rw [mul_inv_eq_iff_eq_mul]
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, val_weyl]
    exact M.weylEnd_mul_rootEnd i a
  weyl_diag u := by
    rw [mul_inv_eq_iff_eq_mul]
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, val_weyl]
    exact M.weylEnd_mul_torusEnd i u

end Field

end ComplementaryLemmas.IntegrableLattice
