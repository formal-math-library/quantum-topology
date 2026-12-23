/-
Tests for graded Lie algebras in the sense of Moore.
-/
import Canon.Algebra.Lie.Graded.IntGraded
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Tests for `Canon.Algebra.Lie.Graded.IntGraded`

* The Laurent polynomials `ℚ[T, T⁻¹]`, graded by the exponent, with the graded commutator
  `[a, b] = ab - (-1)^{|a||b|} ba` of this commutative algebra, form a graded Lie algebra in which
  `[T, T] = 2T² ≠ 0`; with the multiplication as bracket they do not, and a family of zero
  submodules is not a grading.
* In a graded Lie algebra `[x, y] = -(-1)^{|x||y|} [y, x]`, `[x, x] = 0` for `x` of even degree,
  and the graded Jacobi identity holds.
* A module concentrated in degree `0` is a graded Lie algebra exactly when it is a Lie algebra
  with no grading: some injective linear map into an associative algebra carries the bracket to
  `ab - ba`.
-/

noncomputable section

universe u v

namespace IntGradedLieSanity

open GradedLie

section Laurent

/-- The Laurent polynomials `ℚ[T, T⁻¹]`. -/
abbrev P : Type := AddMonoidAlgebra ℚ ℤ

/-- The grading of `ℚ[T, T⁻¹]` by the exponent of `T`. -/
abbrev Pg : ℤ → Submodule ℚ P := AddMonoidAlgebra.grade ℚ

/-- The variable `T`. -/
def T : P := AddMonoidAlgebra.single 1 1

/-- The projection of `ℚ[T, T⁻¹]` onto its part of odd degree. -/
def oddProj : P →ₗ[ℚ] P :=
  DirectSum.toModule ℚ ℤ P (fun i => if i % 2 = 1 then (Pg i).subtype else 0) ∘ₗ
    (DirectSum.decomposeLinearEquiv Pg).toLinearMap

/-- The graded commutator of the commutative graded algebra `ℚ[T, T⁻¹]`: `[a, b] = 2 a₋ b₋`, where
`a₋` is the part of `a` of odd degree. -/
def superComm : P →ₗ[ℚ] P →ₗ[ℚ] P :=
  (2 : ℚ) • (LinearMap.mul ℚ P).compl₁₂ oddProj oddProj

/-- On an element of degree `i` the odd projection is the identity for odd `i`, zero for even
`i`. -/
theorem oddProj_of_mem {x : P} {i : ℤ} (hx : x ∈ Pg i) :
    oddProj x = if i % 2 = 1 then x else 0 := by
  simp only [oddProj, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem Pg hx, ← DirectSum.lof_eq_of ℚ,
    DirectSum.toModule_lof]
  split_ifs <;> simp

/-- `T` has degree `1`. -/
theorem T_mem : T ∈ Pg 1 :=
  AddMonoidAlgebra.single_mem_grade 1 1

/-- `[T, T] = 2T²`. -/
theorem superComm_T_T : superComm T T = (2 : ℚ) • (T * T) := by
  simp [superComm, oddProj_of_mem T_mem]

/-- `[T, T] ≠ 0`: an element of odd degree need not have bracket zero with itself. -/
theorem superComm_T_T_ne_zero : superComm T T ≠ 0 := by
  rw [superComm_T_T, T, AddMonoidAlgebra.single_mul_single]
  simp

/-- On elements of degrees `i` and `k` the bracket is `2xy` if `i` and `k` are odd, and `0`
otherwise. -/
theorem superComm_of_mem {i k : ℤ} {x y : P} (hx : x ∈ Pg i) (hy : y ∈ Pg k) :
    superComm x y = if i % 2 = 1 ∧ k % 2 = 1 then (2 : ℚ) • (x * y) else 0 := by
  simp only [superComm, LinearMap.smul_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    oddProj_of_mem hx, oddProj_of_mem hy]
  by_cases hi : i % 2 = 1 <;> by_cases hk : k % 2 = 1 <;> simp [hi, hk]

/-- Example: `ℚ[T, T⁻¹]`, graded by the exponent, is a graded Lie algebra under its graded
commutator. -/
theorem isGradedLieAlgebra_superComm : IsGradedLieAlgebra Pg superComm := by
  refine ⟨DirectSum.Decomposition.isInternal Pg, fun i k x hx y hy => ?_, ?_⟩
  · rw [superComm_of_mem hx hy]
    split_ifs
    · exact Submodule.smul_mem _ _ (SetLike.mul_mem_graded hx hy)
    · exact Submodule.zero_mem _
  · refine ⟨P, inferInstance, inferInstance, Pg, inferInstance, LinearMap.id,
      Function.injective_id, fun _ _ hx => hx, fun i k x hx y hy => ?_⟩
    simp only [superComm_of_mem hx hy, LinearMap.id_apply, mul_comm y x]
    rcases Int.emod_two_eq_zero_or_one i with hi | hi <;>
      rcases Int.emod_two_eq_zero_or_one k with hk | hk
    · simp [hi, hk, (Int.even_mul.mpr (Or.inl (Int.even_iff.mpr hi))).neg_one_zpow]
    · simp [hi, hk, (Int.even_mul.mpr (Or.inl (Int.even_iff.mpr hi))).neg_one_zpow]
    · simp [hi, hk, (Int.even_mul.mpr (Or.inr (Int.even_iff.mpr hk))).neg_one_zpow]
    · simp [hi, hk, (Int.odd_mul.mpr ⟨Int.odd_iff.mpr hi, Int.odd_iff.mpr hk⟩).neg_one_zpow,
        two_smul]

/-- Non-example: the multiplication of `ℚ[T, T⁻¹]` is not a Lie bracket for this grading, since
`1` has degree `0` and `1 · 1 = 1 ≠ 0`. -/
theorem not_isGradedLieAlgebra_mul : ¬ IsGradedLieAlgebra Pg (LinearMap.mul ℚ P) := by
  rintro ⟨-, -, A, _, _, 𝒜, _, j, hj, -, hb⟩
  have h := hb 0 0 1 SetLike.GradedOne.one_mem 1 SetLike.GradedOne.one_mem
  rw [LinearMap.mul_apply', mul_one, mul_zero, zpow_zero, one_smul, sub_self] at h
  exact one_ne_zero (hj (h.trans (map_zero j).symm))

/-- Non-example: zero submodules do not grade `ℚ`, so they carry no graded Lie algebra. -/
theorem not_isGradedLieAlgebra_bot :
    ¬ IsGradedLieAlgebra (fun _ : ℤ => (⊥ : Submodule ℚ ℚ)) 0 := by
  intro h
  obtain ⟨x, hx⟩ := h.isInternal.surjective 1
  have h0 : x = 0 := by
    ext i
  rw [h0, map_zero] at hx
  exact zero_ne_one hx

end Laurent

section Properties

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]
  {ℒ : ℤ → Submodule R L} {b : L →ₗ[R] L →ₗ[R] L}

/-- Graded antisymmetry: `[x, y] = -(-1)^{ik} [y, x]` for `x` of degree `i` and `y` of degree
`k`. -/
theorem bracket_antisymm (h : IsGradedLieAlgebra ℒ b) {i k : ℤ} {x y : L} (hx : x ∈ ℒ i)
    (hy : y ∈ ℒ k) : b x y = -((-1 : ℤˣ) ^ (i * k) • b y x) := by
  obtain ⟨A, _, _, 𝒜, _, j, hj, -, hb⟩ := h.embeds
  apply hj
  have h1 := hb i k x hx y hy
  have h2 := hb k i y hy x hx
  rw [mul_comm k i] at h2
  rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (i * k)) with e | e <;>
    simp only [e, one_smul, Units.neg_smul, map_neg, neg_neg, sub_neg_eq_add] at h1 h2 ⊢ <;>
    rw [h1, h2] <;> first | noncomm_ring | abel1

/-- `[x, x] = 0` for `x` of even degree. -/
theorem bracket_self_of_even (h : IsGradedLieAlgebra ℒ b) {i : ℤ} (hi : Even i) {x : L}
    (hx : x ∈ ℒ i) : b x x = 0 := by
  obtain ⟨A, _, _, 𝒜, _, j, hj, -, hb⟩ := h.embeds
  have h1 := hb i i x hx x hx
  rw [(hi.mul_right i).neg_one_zpow, one_smul, sub_self] at h1
  exact hj (h1.trans (map_zero j).symm)

/-- The graded Jacobi identity: for `x`, `y`, `z` of degrees `i`, `k`, `l`,
`(-1)^{il} [x, [y, z]] + (-1)^{ki} [y, [z, x]] + (-1)^{lk} [z, [x, y]] = 0`. -/
theorem bracket_jacobi (h : IsGradedLieAlgebra ℒ b) {i k l : ℤ} {x y z : L} (hx : x ∈ ℒ i)
    (hy : y ∈ ℒ k) (hz : z ∈ ℒ l) :
    (-1 : ℤˣ) ^ (i * l) • b x (b y z) + (-1 : ℤˣ) ^ (k * i) • b y (b z x) +
      (-1 : ℤˣ) ^ (l * k) • b z (b x y) = 0 := by
  obtain ⟨A, _, _, 𝒜, _, j, hj, -, hb⟩ := h.embeds
  apply hj
  have e1 := hb i (k + l) x hx _ (h.bracket_mem k l y hy z hz)
  have e2 := hb k (l + i) y hy _ (h.bracket_mem l i z hz x hx)
  have e3 := hb l (i + k) z hz _ (h.bracket_mem i k x hx y hy)
  rw [hb k l y hy z hz, mul_add, zpow_add] at e1
  rw [hb l i z hz x hx, mul_add, zpow_add, mul_comm k i, mul_comm l i] at e2
  rw [hb i k x hx y hy, mul_add, zpow_add, mul_comm l i, mul_comm l k] at e3
  rw [mul_comm k i, mul_comm l k]
  rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (i * k)) with ha | ha <;>
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (i * l)) with hb' | hb' <;>
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (k * l)) with hc | hc <;>
    simp only [ha, hb', hc, one_smul, Units.neg_smul, map_neg, map_add, map_zero, neg_neg,
      mul_one, mul_neg, sub_neg_eq_add] at e1 e2 e3 ⊢ <;>
    rw [e1, e2, e3] <;> noncomm_ring

end Properties

section Ungraded

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

/-- The grading of a module concentrated in degree `0`. -/
def concentrated (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M] :
    ℤ → Submodule R M :=
  fun i => if i = 0 then ⊤ else ⊥

theorem mem_concentrated_zero (x : M) : x ∈ concentrated R M 0 := by
  simp [concentrated]

theorem eq_zero_of_mem_concentrated {i : ℤ} (hi : i ≠ 0) {x : M}
    (hx : x ∈ concentrated R M i) : x = 0 := by
  simpa [concentrated, hi] using hx

/-- A module is the direct sum of its parts for the grading concentrated in degree `0`. -/
@[reducible]
def concentratedDecomposition : DirectSum.Decomposition (concentrated R M) :=
  DirectSum.Decomposition.ofLinearMap _
    (DirectSum.lof R ℤ (fun i => concentrated R M i) 0 ∘ₗ
      LinearMap.codRestrict (concentrated R M 0) LinearMap.id mem_concentrated_zero)
    (by ext x; simp)
    (by
      refine DirectSum.linearMap_ext R fun i => LinearMap.ext fun ⟨x, hx⟩ => ?_
      by_cases hi : i = 0
      · subst hi
        simp [DirectSum.lof_eq_of]
        rfl
      · obtain rfl := eq_zero_of_mem_concentrated hi hx
        have h0 : (⟨0, hx⟩ : concentrated R M i) = 0 := rfl
        simp [h0])

theorem concentrated_gradedMonoid (A : Type v) [Ring A] [Algebra R A] :
    SetLike.GradedMonoid (concentrated R A) where
  one_mem := mem_concentrated_zero 1
  mul_mem i k a c ha hc := by
    by_cases hi : i = 0
    · by_cases hk : k = 0
      · subst hi hk
        simp [concentrated]
      · rw [eq_zero_of_mem_concentrated hk hc, mul_zero]
        exact Submodule.zero_mem _
    · rw [eq_zero_of_mem_concentrated hi ha, zero_mul]
      exact Submodule.zero_mem _

/-- An algebra with no grading is a graded algebra concentrated in degree `0`. -/
@[reducible]
def concentratedGradedAlgebra (A : Type v) [Ring A] [Algebra R A] :
    GradedAlgebra (concentrated R A) :=
  { concentrated_gradedMonoid A, concentratedDecomposition with }

/-- A Lie algebra with no grading: for a module concentrated in degree `0` the notion says that
some injective linear map `j` into an associative algebra carries the bracket to the commutator
`ab - ba`. -/
theorem isGradedLieAlgebra_concentrated_iff (b : M →ₗ[R] M →ₗ[R] M) :
    IsGradedLieAlgebra (concentrated R M) b ↔
      ∃ (A : Type (max u v)) (_ : Ring A) (_ : Algebra R A) (j : M →ₗ[R] A),
        Function.Injective j ∧ ∀ x y, j (b x y) = j x * j y - j y * j x := by
  constructor
  · rintro ⟨-, -, A, _, _, 𝒜, _, j, hj, -, hb⟩
    refine ⟨A, inferInstance, inferInstance, j, hj, fun x y => ?_⟩
    simpa using hb 0 0 x (mem_concentrated_zero x) y (mem_concentrated_zero y)
  · rintro ⟨A, _, _, j, hj, hb⟩
    let _ := concentratedDecomposition (R := R) (M := M)
    refine ⟨DirectSum.Decomposition.isInternal _, fun i k x hx y hy => ?_, A, inferInstance,
      inferInstance, concentrated R A, concentratedGradedAlgebra A, j, hj, fun i x hx => ?_,
      fun i k x hx y hy => ?_⟩
    · by_cases hi : i = 0
      · by_cases hk : k = 0
        · subst hi hk
          simp [concentrated]
        · rw [eq_zero_of_mem_concentrated hk hy, map_zero]
          exact Submodule.zero_mem _
      · rw [eq_zero_of_mem_concentrated hi hx, map_zero, LinearMap.zero_apply]
        exact Submodule.zero_mem _
    · by_cases hi : i = 0
      · subst hi
        exact mem_concentrated_zero _
      · rw [eq_zero_of_mem_concentrated hi hx, map_zero]
        exact Submodule.zero_mem _
    · by_cases hi : i = 0
      · subst hi
        simp [hb]
      · rw [eq_zero_of_mem_concentrated hi hx]
        simp

/-- Example with no grading: the `2 × 2` rational matrices under the commutator. -/
theorem isGradedLieAlgebra_matrix_commutator :
    IsGradedLieAlgebra (concentrated ℚ (Matrix (Fin 2) (Fin 2) ℚ))
      (LinearMap.mul ℚ (Matrix (Fin 2) (Fin 2) ℚ) - (LinearMap.mul ℚ _).flip) :=
  (isGradedLieAlgebra_concentrated_iff _).2
    ⟨Matrix (Fin 2) (Fin 2) ℚ, inferInstance, inferInstance, LinearMap.id,
      Function.injective_id, fun _ _ => rfl⟩

/-- Non-example with no grading: the multiplication of `ℚ` is not a Lie bracket. -/
theorem not_isGradedLieAlgebra_concentrated_mul :
    ¬ IsGradedLieAlgebra (concentrated ℚ ℚ) (LinearMap.mul ℚ ℚ) := by
  intro h
  have h1 := bracket_self_of_even h Even.zero (mem_concentrated_zero (1 : ℚ))
  simp at h1

end Ungraded

end IntGradedLieSanity

end
