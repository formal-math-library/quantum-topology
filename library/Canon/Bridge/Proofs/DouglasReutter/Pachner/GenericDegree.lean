import Canon.Bridge.Proofs.Stellar.TopChain
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The degree of a cycle at a generic point

A tuple of vectors, the rows of a square matrix, has at a point the sign of its determinant if
the point is a positive combination of the rows, and `0` otherwise.  The signed total over the
tuples of a cycle does not change when the vectors are moved one vertex at a time inside an affine
hyperplane or inside coordinate hyperplanes missing the point, as long as the point is generic.

## Main definitions and results

* `Canon.Stellar.degreeAt`: the sign of a tuple of vectors at a point.
* `Canon.Stellar.sum_alternating_degreeAt`: the alternating sum over the tuples among one vector
  more vanishes.
* `Canon.Stellar.IsCycle.degreeSum_eq`: moving the vertices keeps the degree of a cycle.
-/

open Function Finset Matrix Module

namespace Canon.Stellar

variable {m : ℕ}

open Classical in
/-- The sign of the rows of `M` at `y`: that of the determinant if `y` is a positive combination
of the rows, and zero otherwise. -/
noncomputable def degreeAt (y : Fin (m + 1) → ℝ) (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : ℤ :=
  if ∃ a : Fin (m + 1) → ℝ, (∀ i, 0 < a i) ∧ vecMul a M = y then (SignType.sign M.det : ℤ) else 0

/-- A point is generic for a set of vectors if it is not spanned by fewer vectors of the set than
there are coordinates. -/
def IsGenericFor (S : Set (Fin (m + 1) → ℝ)) (y : Fin (m + 1) → ℝ) : Prop :=
  ∀ v : Fin m → Fin (m + 1) → ℝ, (∀ i, v i ∈ S) → y ∉ Submodule.span ℝ (Set.range v)

/-- A singular tuple has no sign. -/
theorem degreeAt_eq_zero_of_det {y : Fin (m + 1) → ℝ} {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (h : M.det = 0) : degreeAt y M = 0 := by
  simp [degreeAt, h]

/-- A tuple in a coordinate hyperplane has no sign. -/
theorem degreeAt_eq_zero_of_column {y : Fin (m + 1) → ℝ}
    {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {j : Fin (m + 1)} (h : ∀ i, M i j = 0) :
    degreeAt y M = 0 :=
  degreeAt_eq_zero_of_det (det_eq_zero_of_column_eq_zero j h)

/-- Reordering a tuple multiplies its sign by that of the permutation. -/
theorem degreeAt_comp_perm (y : Fin (m + 1) → ℝ) (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (σ : Equiv.Perm (Fin (m + 1))) :
    degreeAt y (M.submatrix σ id) = (Equiv.Perm.sign σ : ℤ) * degreeAt y M := by
  classical
  have key : ∀ a, vecMul (a ∘ σ) (M.submatrix σ id) = vecMul a M := fun a => funext fun j => by
    simp only [vecMul, dotProduct, submatrix_apply, Function.comp_apply, id]
    exact Equiv.sum_comp σ fun i => a i * M i j
  have hiff : (∃ a : Fin (m + 1) → ℝ, (∀ i, 0 < a i) ∧ vecMul a (M.submatrix σ id) = y) ↔
      ∃ a : Fin (m + 1) → ℝ, (∀ i, 0 < a i) ∧ vecMul a M = y := by
    constructor
    · rintro ⟨a, ha, h⟩
      refine ⟨a ∘ σ.symm, fun i => ha _, ?_⟩
      rw [← key]
      convert h using 2
      exact funext fun i => by simp
    · rintro ⟨a, ha, h⟩
      exact ⟨a ∘ σ, fun i => ha _, (key a).trans h⟩
  unfold degreeAt
  rw [Matrix.det_permute]
  by_cases h : ∃ a : Fin (m + 1) → ℝ, (∀ i, 0 < a i) ∧ vecMul a M = y
  · rw [if_pos h, if_pos (hiff.2 h), sign_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  · rw [if_neg h, if_neg (fun h' => h (hiff.1 h')), mul_zero]

/-- A generic positive combination has linearly independent rows. -/
theorem det_ne_zero_of_isGenericFor {S : Set (Fin (m + 1) → ℝ)} {y : Fin (m + 1) → ℝ}
    (hy : IsGenericFor S y) {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hM : ∀ i, M i ∈ S)
    {a : Fin (m + 1) → ℝ} (ha : vecMul a M = y) : M.det ≠ 0 := by
  intro h
  obtain ⟨κ, hκ, hκM⟩ := exists_vecMul_eq_zero_iff.2 h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hκ
  refine hy (fun j => M (i.succAbove j)) (fun j => hM _) ?_
  have hb : vecMul (a - (a i / κ i) • κ) M = y := by
    rw [sub_vecMul, smul_vecMul, hκM, smul_zero, sub_zero, ha]
  have h0 : (a - (a i / κ i) • κ) i = 0 := by
    have : κ i ≠ 0 := hi
    simp [this]
  rw [← hb, vecMul_eq_sum, Fin.sum_univ_succAbove _ i, h0, zero_smul, zero_add]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Of the coefficients of a generic point along a line, the first to vanish is opposite. -/
private theorem exists_opposite {ι : Type*} [Fintype ι] {a κ : ι → ℝ} {i : ι} (hi : 0 < κ i)
    (ha : a i = 0) (hpos : ∀ k, k ≠ i → 0 < a k) (hneg : ∃ k, κ k < 0)
    (hgen : ∀ τ : ℝ, ∀ j k : ι, j ≠ k → a j + τ * κ j = 0 → a k + τ * κ k ≠ 0) :
    ∃ j τ, κ j < 0 ∧ a j + τ * κ j = 0 ∧ ∀ k, k ≠ j → 0 < a k + τ * κ k := by
  classical
  obtain ⟨j, hj, hmin⟩ := (Finset.univ.filter fun k => κ k < 0).exists_min_image
    (fun k => -a k / κ k) (hneg.imp fun k hk => by simp [hk])
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hmin
  have hji : j ≠ i := by
    rintro rfl
    exact hi.not_gt hj
  have hτ : 0 < -a j / κ j := div_pos_of_neg_of_neg (neg_neg_of_pos (hpos j hji)) hj
  have hj0 : a j + -a j / κ j * κ j = 0 := by rw [div_mul_cancel₀ _ hj.ne, add_neg_cancel]
  refine ⟨j, _, hj, hj0, fun k hk => ?_⟩
  rcases lt_or_ge (κ k) 0 with hk0 | hk0
  · refine lt_of_le_of_ne ?_ (hgen _ j k hk.symm hj0).symm
    have h := mul_le_mul_of_nonpos_right (hmin k hk0) hk0.le
    rw [div_mul_cancel₀ _ hk0.ne] at h
    linarith
  · rcases eq_or_ne k i with rfl | hki
    · rw [ha, zero_add]
      exact mul_pos hτ hi
    · exact add_pos_of_pos_of_nonneg (hpos k hki) (mul_nonneg hτ.le hk0)

/-- Two ends of a segment of positive coefficients are not both lower ends. -/
private theorem eq_of_lower_ends {ι : Type*} {a κ : ι → ℝ} {i j : ι} {τ : ℝ} (hi : 0 < κ i)
    (hj : 0 < κ j) (ha : a i = 0) (hpos : ∀ k, k ≠ i → 0 < a k) (hj0 : a j + τ * κ j = 0)
    (hposj : ∀ k, k ≠ j → 0 < a k + τ * κ k) : i = j := by
  by_contra h
  have h₁ : 0 < τ * κ i := by simpa [ha] using hposj i h
  have h₂ : τ * κ j < 0 := by linarith [hpos j (Ne.symm h)]
  exact h₂.not_ge (mul_nonneg (pos_of_mul_pos_left h₁ hi.le).le hj.le)

/-- **The alternating sum of the signs of the tuples among one vector more vanishes** at a
generic point, if all the vectors lie on the hyperplane of total one. -/
theorem sum_alternating_degreeAt {S : Set (Fin (m + 1) → ℝ)} {y : Fin (m + 1) → ℝ}
    (hy : IsGenericFor S y) (v : Fin (m + 2) → Fin (m + 1) → ℝ) (hv : ∀ i, v i ∈ S)
    (hsum : ∀ i, ∑ k, v i k = 1) :
    ∑ i : Fin (m + 2), (-1) ^ (i : ℕ) *
      degreeAt y (Matrix.of fun j k => v (i.succAbove j) k) = 0 := by
  classical
  set N : Fin (m + 2) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun i => Matrix.of fun j k => v (i.succAbove j) k with hN
  set κ : Fin (m + 2) → ℝ := fun i => (-1) ^ (i : ℕ) * (N i).det with hκdef
  -- the relation between the vectors
  have hκv : ∀ k, ∑ i, κ i * v i k = 0 := fun k => by
    let P : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
      Matrix.of fun i j => Fin.cases (v i k) (fun l => v i l) j
    have h0 : P.det = 0 := by
      refine det_zero_of_column_eq (i := 0) (j := k.succ) (Fin.succ_ne_zero k).symm fun i => ?_
      simp [P]
    rw [det_succ_column_zero] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : P.submatrix i.succAbove Fin.succ = N i := by
      ext j l
      simp [P, hN]
    rw [this]
    simp [P, hκdef]
    ring
  have hκ1 : ∑ i, κ i = 0 := by
    have : ∑ k, ∑ i, κ i * v i k = 0 := Finset.sum_eq_zero fun k _ => hκv k
    rw [Finset.sum_comm] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, hsum, mul_one]
  -- two coefficients of the point cannot vanish
  have htwo : ∀ α : Fin (m + 2) → ℝ, (∀ k, ∑ i, α i * v i k = y k) → ∀ i j, i ≠ j →
      α i = 0 → α j ≠ 0 := fun α hα i j hij hi hj => by
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
    refine hy (fun l => v (i.succAbove (j'.succAbove l))) (fun l => hv _) ?_
    have : y = ∑ l, α (i.succAbove (j'.succAbove l)) • v (i.succAbove (j'.succAbove l)) := by
      funext k
      rw [← hα k, Fin.sum_univ_succAbove _ i, hi, Fin.sum_univ_succAbove _ j', hj]
      simp [Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  -- an end is a tuple with a sign
  let P : Fin (m + 2) → Prop := fun i =>
    κ i ≠ 0 ∧ ∃ α : Fin (m + 2) → ℝ, (∀ k, ∑ l, α l * v l k = y k) ∧ α i = 0 ∧
      ∀ l, l ≠ i → 0 < α l
  have hdeg : ∀ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) * degreeAt y (N i) =
      if P i then (SignType.sign (κ i) : ℤ) else 0 := fun i => by
    by_cases hd : (N i).det = 0
    · rw [degreeAt_eq_zero_of_det hd, mul_zero, if_neg fun h => h.1 (by simp [hκdef, hd])]
    have hκi : κ i ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hd
    have hiff : P i ↔ ∃ a : Fin (m + 1) → ℝ, (∀ j, 0 < a j) ∧ vecMul a (N i) = y := by
      constructor
      · rintro ⟨-, α, hα, hi, hpos⟩
        refine ⟨fun j => α (i.succAbove j), fun j => hpos _ (i.succAbove_ne j),
          funext fun k => ?_⟩
        rw [← hα k, Fin.sum_univ_succAbove _ i, hi, zero_mul, zero_add]
        rfl
      · rintro ⟨a, ha, h⟩
        refine ⟨hκi, i.insertNth 0 a, fun k => ?_, Fin.insertNth_apply_same _ _ _, fun l hl => ?_⟩
        · rw [← h, Fin.sum_univ_succAbove _ i]
          simp [vecMul, dotProduct, hN]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hl
          simpa using ha j
    unfold degreeAt
    by_cases hp : P i
    · rw [if_pos hp, if_pos (hiff.1 hp), hκdef]
      simp [sign_mul, sign_pow]
    · rw [if_neg hp, if_neg fun h => hp (hiff.2 h), mul_zero]
  simp only [hN] at hdeg
  rw [Finset.sum_congr rfl fun i _ => hdeg i]
  -- the points with coefficients on one line
  have hline : ∀ α β : Fin (m + 2) → ℝ, (∀ k, ∑ i, α i * v i k = y k) →
      (∀ k, ∑ i, β i * v i k = y k) → ∀ i, κ i ≠ 0 →
      ∀ l, β l = α l + (β i - α i) / κ i * κ l := fun α β hα hβ i hi l => by
    set γ : Fin (m + 2) → ℝ := fun l => β l - α l - (β i - α i) / κ i * κ l with hγ
    have hγv : ∀ k, ∑ l, γ l * v l k = 0 := fun k => by
      simp only [hγ, sub_mul, Finset.sum_sub_distrib, hα, hβ, sub_self, mul_assoc,
        ← Finset.mul_sum, hκv, mul_zero]
    have hγi : γ i = 0 := by simp [hγ, hi]
    have h0 : (fun j => γ (i.succAbove j)) = 0 := by
      refine eq_zero_of_vecMul_eq_zero (M := N i) ?_ (funext fun k => ?_)
      · intro h
        exact hi (by simp [hκdef, h])
      · rw [Pi.zero_apply, ← hγv k, Fin.sum_univ_succAbove _ i, hγi, zero_mul, zero_add]
        rfl
    have hl : γ l = 0 := by
      rcases eq_or_ne l i with rfl | hl
      · exact hγi
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hl
        exact congrFun h0 j
    simp only [hγ] at hl
    linarith
  have hmove : ∀ {α : Fin (m + 2) → ℝ}, (∀ k, ∑ i, α i * v i k = y k) → ∀ τ : ℝ,
      ∀ k, ∑ i, (α i + τ * κ i) * v i k = y k := fun hα τ k => by
    simp [add_mul, Finset.sum_add_distrib, hα, mul_assoc, ← Finset.mul_sum, hκv]
  -- the line with the opposite orientation
  have hgen : ∀ {α : Fin (m + 2) → ℝ}, (∀ k, ∑ i, α i * v i k = y k) → ∀ s τ : ℝ,
      ∀ j k, j ≠ k → α j + τ * (s * κ j) = 0 → α k + τ * (s * κ k) ≠ 0 := by
    intro α hα s τ j k hjk hj
    rw [← mul_assoc] at hj ⊢
    exact htwo _ (hmove hα (τ * s)) j k hjk hj
  have hopp : ∀ i, P i → ∃ j, P j ∧ κ i * κ j < 0 := fun i ⟨hi, α, hα, hi0, hpos⟩ => by
    have hpos' : 0 < κ i * κ i := mul_self_pos.2 hi
    have hneg : ∃ k, κ i * κ k < 0 := by
      by_contra h
      push Not at h
      have := Finset.single_le_sum (fun k _ => h k) (Finset.mem_univ i)
      rw [← Finset.mul_sum, hκ1, mul_zero] at this
      exact this.not_gt hpos'
    obtain ⟨j, τ, hj, hj0, hjpos⟩ := exists_opposite (κ := fun k => κ i * κ k) hpos' hi0 hpos
      hneg (hgen hα (κ i))
    refine ⟨j, ⟨?_, fun k => α k + τ * κ i * κ k, hmove hα _, ?_, fun k hk => ?_⟩, hj⟩
    · intro h
      simp [h] at hj
    · show α j + τ * κ i * κ j = 0
      rw [mul_assoc]
      exact hj0
    · show 0 < α k + τ * κ i * κ k
      rw [mul_assoc]
      exact hjpos k hk
  have huniq : ∀ i j, P i → P j → 0 < κ i * κ j → i = j := by
    rintro i j ⟨hi, α, hα, hi0, hipos⟩ ⟨hj, β, hβ, hj0, hjpos⟩ hij
    have h := hline α β hα hβ i hi
    refine eq_of_lower_ends (κ := fun k => κ i * κ k) (τ := (β i - α i) / κ i / κ i)
      (mul_self_pos.2 hi) hij hi0 hipos ?_ fun k hk => ?_
    · rw [← mul_assoc, div_mul_cancel₀ _ hi, ← h, hj0]
    · rw [← mul_assoc, div_mul_cancel₀ _ hi, ← h]
      exact hjpos k hk
  by_cases hne : ∃ i, P i
  swap
  · exact Finset.sum_eq_zero fun i _ => if_neg fun h => hne ⟨i, h⟩
  obtain ⟨i, hi⟩ := hne
  obtain ⟨j, hj, hij⟩ := hopp i hi
  have hne : i ≠ j := by
    rintro rfl
    exact (mul_self_nonneg _).not_gt hij
  have hrest : ∀ k, k ∉ ({i, j} : Finset (Fin (m + 2))) → ¬ P k := fun k hk hPk => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hik : κ i * κ k < 0 :=
      (not_lt.1 fun h => hk.1 (huniq i k hi hPk h).symm).lt_of_ne (mul_ne_zero hi.1 hPk.1)
    have hjk : 0 < κ j * κ k := by
      have h := mul_pos_of_neg_of_neg hij hik
      have e : κ i * κ j * (κ i * κ k) = κ i * κ i * (κ j * κ k) := by ring
      rw [e] at h
      exact pos_of_mul_pos_right h (mul_self_nonneg _)
    exact hk.2 (huniq j k hj hPk hjk).symm
  rw [← Finset.sum_subset (Finset.subset_univ {i, j}) fun k _ hk => if_neg (hrest k hk),
    Finset.sum_pair hne, if_pos hi, if_pos hj]
  rcases lt_or_gt_of_ne hi.1 with h | h
  · have : 0 < κ j := pos_of_mul_neg_right hij h.le
    simp [h, this]
  · have : κ j < 0 := neg_of_mul_neg_right hij h.le
    simp [h, this]

section Cycle

variable {U : Type*} [DecidableEq U] {A : Set (Finset U)} {c : (Fin (m + 1) → U) →₀ ℤ}

/-- The rows at the vertices of a tuple. -/
def rowsAt (P : U → Fin (m + 1) → ℝ) (s : Fin (m + 1) → U) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j => P (s i) j

/-- The degree of a chain with vertices at given vectors, at a point. -/
noncomputable def degreeSum (c : (Fin (m + 1) → U) →₀ ℤ) (P : U → Fin (m + 1) → ℝ)
    (y : Fin (m + 1) → ℝ) : ℤ :=
  c.sum fun s a => a * degreeAt y (rowsAt P s)

omit [DecidableEq U] in
/-- Pushing a chain moves its vertices. -/
theorem degreeSum_push {V : Type*} (φ : U → V) (P : V → Fin (m + 1) → ℝ)
    (y : Fin (m + 1) → ℝ) : degreeSum (push φ c) P y = degreeSum c (P ∘ φ) y := by
  rw [degreeSum, push, Finsupp.sum_mapDomain_index (fun _ => zero_mul _)
    (fun _ _ _ => add_mul _ _ _)]
  rfl

/-- The sum of an alternating function of tuples against a cycle is that of a single position. -/
theorem IsCycle.sum_at_position (hc : IsCycle A c) (D : (Fin (m + 1) → U) → ℤ)
    (hD : ∀ s i, i ≠ 0 → D (s ∘ Equiv.swap 0 i) = -D s) (x : U) (i : Fin (m + 1)) :
    (c.sum fun s a => a * if s i = x then D s else 0) =
      c.sum fun s a => a * if s 0 = x then D s else 0 := by
  rcases eq_or_ne i 0 with rfl | hi
  · rfl
  have h := hc.mapDomain_swap 0 i hi.symm
  have e : ((c.mapDomain (· ∘ Equiv.swap 0 i)).sum fun s a => a * if s 0 = x then D s else 0) =
      c.sum fun s a => a * if s i = x then -D s else 0 := by
    rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Function.comp_apply, Equiv.swap_apply_left, hD s i hi]
  rw [h] at e
  rw [Finsupp.sum_neg_index fun _ => zero_mul _] at e
  have hneg : ∀ (p : Prop) [Decidable p] (a : ℤ), (if p then -a else 0) = -(if p then a else 0) :=
    fun p _ a => by split_ifs <;> simp
  simp only [Finsupp.sum, neg_mul, mul_ite, mul_neg, mul_zero, hneg,
    Finset.sum_neg_distrib, neg_inj] at e ⊢
  exact e.symm

/-- **Moving one vertex keeps the degree of a cycle.** -/
theorem IsCycle.degreeSum_update (hc : IsCycle A c) {S : Set (Fin (m + 1) → ℝ)}
    {y : Fin (m + 1) → ℝ} (hy : IsGenericFor S y) {P : U → Fin (m + 1) → ℝ} (hP : ∀ u, P u ∈ S)
    (x : U) {p : Fin (m + 1) → ℝ} (hp : p ∈ S)
    (hs : ∀ s ∈ c.support, x ∈ Set.range s →
      (∑ j, p j = 1 ∧ ∀ i, ∑ j, P (s i) j = 1) ∨ ∃ j, p j = 0 ∧ ∀ i, P (s i) j = 0) :
    degreeSum c (update P x p) y = degreeSum c P y := by
  classical
  set D : (Fin (m + 1) → U) → ℤ := fun s =>
    degreeAt y (rowsAt P s) - degreeAt y (rowsAt (update P x p) s) with hD
  have hDswap : ∀ s i, i ≠ 0 → D (s ∘ Equiv.swap 0 i) = -D s := fun s i hi => by
    have e : ∀ Q : U → Fin (m + 1) → ℝ,
        rowsAt Q (s ∘ Equiv.swap 0 i) = (rowsAt Q s).submatrix (Equiv.swap 0 i) id := fun Q => rfl
    simp only [hD, e, degreeAt_comp_perm, Equiv.Perm.sign_swap hi.symm]
    simp
    ring
  have hsplit : ∀ s ∈ c.support, D s = ∑ i, if s i = x then D s else 0 := fun s hs' => by
    by_cases hx : x ∈ Set.range s
    · obtain ⟨i, rfl⟩ := hx
      rw [Finset.sum_eq_single i (fun j _ hj => if_neg fun h =>
        hj (hc.injective_of_mem_support hs' h)) (by simp), if_pos rfl]
    · rw [Finset.sum_eq_zero fun i _ => if_neg fun h => hx ⟨i, h⟩]
      have : rowsAt (update P x p) s = rowsAt P s := by
        ext i j
        simp [rowsAt, update_of_ne fun h : s i = x => hx ⟨i, h⟩]
      simp [hD, this]
  -- at the first position, the difference is a function of the faces
  let H : Fin m → (Fin m → U) → ℤ := fun l r =>
    if hl : 0 < m then
      if r ⟨0, hl⟩ = x then
        -((-1) ^ (l : ℕ) * degreeAt y (Matrix.of fun j k =>
          Fin.cases p (fun j => P (r j)) j k))
      else 0
    else 0
  have hfirst : ∀ s ∈ c.support, (if s 0 = x then D s else 0) =
      ∑ l : Fin m, H l (fun j => s (l.succ.succAbove j)) := fun s hs' => by
    by_cases h0 : s 0 = x
    swap
    · rw [if_neg h0, Finset.sum_eq_zero fun l _ => ?_]
      simp only [H]
      split_ifs with hl h
      · refine absurd ?_ h0
        rw [← h]
        congr 1
      all_goals rfl
    rw [if_pos h0]
    let v : Fin (m + 2) → Fin (m + 1) → ℝ := Fin.cons p fun i => P (s i)
    have hzero : (rowsAt P s = Matrix.of fun j k => v ((0 : Fin (m + 2)).succAbove j) k) ∧
        rowsAt (update P x p) s =
          Matrix.of fun j k => v ((1 : Fin (m + 2)).succAbove j) k := by
      constructor
      · ext j k
        simp [v, rowsAt]
      · ext j k
        refine Fin.cases ?_ (fun j => ?_) j
        · simp [v, rowsAt, h0]
        · have : s j.succ ≠ x := fun h =>
            Fin.succ_ne_zero j (hc.injective_of_mem_support hs' (h.trans h0.symm))
          simp [v, rowsAt, update_of_ne this, Fin.one_succAbove_succ]
    have hH : ∀ l : Fin m, H l (fun j => s (l.succ.succAbove j)) =
        -((-1) ^ (l : ℕ) * degreeAt y (Matrix.of fun j k => v (l.succ.succ.succAbove j) k)) := by
      intro l
      have hl : 0 < m := l.pos
      have hz : s (l.succ.succAbove ⟨0, hl⟩) = x := by
        rw [← h0, Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_iff_succ_le.2 (by
          simp [Fin.le_def]))]
        exact congrArg s (Fin.ext rfl)
      simp only [H, dif_pos hl, if_pos hz]
      congr 3
      ext j k
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [v]
      · simp [v, Fin.succ_succAbove_succ]
    have hid : ∑ i : Fin (m + 2), (-1) ^ (i : ℕ) *
        degreeAt y (Matrix.of fun j k => v (i.succAbove j) k) = 0 := by
      rcases hs s hs' ⟨0, h0⟩ with ⟨h1, h2⟩ | ⟨j, h1, h2⟩
      · refine sum_alternating_degreeAt hy v (fun i => ?_) fun i => ?_
        · exact Fin.cases hp (fun i => hP _) i
        · exact Fin.cases h1 h2 i
      · refine Finset.sum_eq_zero fun i _ => ?_
        rw [degreeAt_eq_zero_of_column (j := j) fun l => ?_, mul_zero]
        exact Fin.cases (motive := fun a => v a j = 0) h1 h2 (i.succAbove l)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hid
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, Fin.val_one,
      Fin.succ_zero_eq_one, ← hzero.1, ← hzero.2] at hid
    rw [Finset.sum_congr rfl fun l _ => hH l, hD, Finset.sum_neg_distrib]
    simp only [pow_succ, pow_zero, mul_neg, mul_one, neg_neg, neg_one_mul] at hid
    show degreeAt y (rowsAt P s) - degreeAt y (rowsAt (update P x p) s) = _
    linarith
  have key : (c.sum fun s a => a * if s 0 = x then D s else 0) = 0 := by
    rw [Finsupp.sum, Finset.sum_congr rfl fun s hs' => by rw [hfirst s hs', Finset.mul_sum],
      Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    have h := congrArg (fun z : (Fin m → U) →₀ ℤ => z.sum fun r a => a * H l r)
      (hc.mapDomain_succAbove l.succ)
    simp only [Finsupp.sum_zero_index] at h
    rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)] at h
    exact h
  have htot : (c.sum fun s a => a * D s) = 0 := by
    rw [Finsupp.sum, Finset.sum_congr rfl fun s hs' => by rw [hsplit s hs', Finset.mul_sum],
      Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    exact (hc.sum_at_position D hDswap x i).trans key
  simp only [hD, Finsupp.sum, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at htot
  exact htot.symm

/-- **Moving the vertices keeps the degree of a cycle** at a generic point, if for each tuple
all the allowed vectors of its vertices have total one or lie in a coordinate hyperplane. -/
theorem IsCycle.degreeSum_eq (hc : IsCycle A c) {S : Set (Fin (m + 1) → ℝ)}
    {y : Fin (m + 1) → ℝ} (hy : IsGenericFor S y) (C : U → Set (Fin (m + 1) → ℝ))
    {P P' : U → Fin (m + 1) → ℝ} (hP : ∀ u, P u ∈ S ∩ C u) (hP' : ∀ u, P' u ∈ S ∩ C u)
    (hs : ∀ s ∈ c.support,
      (∀ i, ∀ v ∈ C (s i), ∑ j, v j = 1) ∨ ∃ j, ∀ i, ∀ v ∈ C (s i), v j = 0) :
    degreeSum c P y = degreeSum c P' y := by
  classical
  suffices h : ∀ T : Finset U, degreeSum c (T.piecewise P' P) y = degreeSum c P y by
    refine (h (c.support.biUnion fun s => Finset.univ.image s)).symm.trans ?_
    refine Finsupp.sum_congr fun s hs' => ?_
    congr 2
    ext i j
    simp only [rowsAt, Matrix.of_apply]
    rw [Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_biUnion.2
      ⟨s, hs', Finset.mem_image_of_mem s (Finset.mem_univ i)⟩)]
  intro T
  induction T using Finset.induction with
  | empty => simp
  | insert x T hx ih =>
    rw [Finset.piecewise_insert, ← ih]
    have hmem : ∀ u, T.piecewise P' P u ∈ S ∩ C u := fun u => by
      by_cases hu : u ∈ T
      · simpa [hu] using hP' u
      · simpa [hu] using hP u
    refine hc.degreeSum_update hy (fun u => (hmem u).1) x (hP' x).1 fun s hs' hx' => ?_
    obtain ⟨i₀, rfl⟩ := hx'
    rcases hs s hs' with h | ⟨j, hj⟩
    · exact Or.inl ⟨h i₀ _ (hP' _).2, fun i => h i _ (hmem _).2⟩
    · exact Or.inr ⟨j, hj i₀ _ (hP' _).2, fun i => hj i _ (hmem _).2⟩

end Cycle

end Canon.Stellar
