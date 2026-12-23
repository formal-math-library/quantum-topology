import Canon.Geometry.Manifold.Instances.OrthogonalGroup
import Mathlib.LinearAlgebra.Matrix.Permutation
import Canon.Aliases.AlgebraF

open Matrix WithLp Module EuclideanSpace
open scoped LinearAlgebra.Projectivization

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

noncomputable section

namespace Matrix.orthogonalGroup

/-- `O(1) = {±1}`, and `diag(2, 1)` (scaling a coordinate by `2`) is not in `O(2)`.
Catalogue: ht-def-orthogonal-group. -/
theorem orthogonalGroup_test :
    (∀ A : Matrix (Fin 1) (Fin 1) ℝ, A ∈ orthogonalGroup (Fin 1) ℝ ↔ A = 1 ∨ A = -1) ∧
      diagonal ![(2 : ℝ), 1] ∉ orthogonalGroup (Fin 2) ℝ := by
  refine ⟨fun A => ?_, fun h => ?_⟩
  · rw [mem_orthogonalGroup_iff]
    constructor
    · intro h
      have h00 : A 0 0 * A 0 0 = 1 := by simpa [mul_apply] using congrFun (congrFun h 0) 0
      rcases mul_self_eq_one_iff.1 h00 with h1 | h1
      · left; ext i j; fin_cases i; fin_cases j; simpa using h1
      · right; ext i j; fin_cases i; fin_cases j; simpa using h1
    · rintro (rfl | rfl) <;> simp
  · have := congrFun (congrFun ((mem_orthogonalGroup_iff (Fin 2) ℝ).1 h) 0) 0
    norm_num at this

/-- Degenerate case: `O(0)` is the trivial group, its only element being the empty matrix `1`.
Catalogue: ht-def-orthogonal-group. -/
theorem orthogonalGroup_zero_eq_one : ∀ A ∈ orthogonalGroup (Fin 0) ℝ, A = 1 :=
  fun A _ => Subsingleton.elim A 1

/-- Every signed permutation matrix lies in `O(n)`: `P_σ · diag(s) ∈ O(n)` when every `sᵢ = ±1`.
For `σ = 1` and `s = 1` this is the identity; with one `sᵢ = -1` it is a coordinate reflection.
Catalogue: ht-def-orthogonal-group. -/
theorem permMatrix_mul_diagonal_mem {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin n → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    σ.permMatrix ℝ * diagonal s ∈ orthogonalGroup (Fin n) ℝ := by
  have hss : diagonal s * diagonal s = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    rcases hs i with h | h <;> simp [h]
  rw [mem_orthogonalGroup_iff, transpose_mul, transpose_permMatrix, diagonal_transpose,
    Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal s), hss, Matrix.one_mul, ← permMatrix_mul,
    inv_mul_cancel, permMatrix_one]

/-- Householder's formula: `r(v) = 1 - (2 / |v|²) v vᵀ`, i.e. `r(v) x = x - 2 (⟪v, x⟫ / |v|²) v`.
Catalogue: ht-def-reflection-linear-algebra. -/
theorem coe_reflection_eq {n : ℕ} (v : {v : 𝔼 n // v ≠ 0}) :
    (reflection v : Matrix (Fin n) (Fin n) ℝ) =
      1 - (2 / ‖(v : 𝔼 n)‖ ^ 2) • vecMulVec (ofLp (v : 𝔼 n)) (ofLp (v : 𝔼 n)) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [reflection, LinearMap.toMatrix_apply, Submodule.reflection_orthogonal_apply,
      Submodule.reflection_singleton_apply, EuclideanSpace.inner_single_right, vecMulVec_apply]
    ring
  · simp [reflection, LinearMap.toMatrix_apply, Submodule.reflection_orthogonal_apply,
      Submodule.reflection_singleton_apply, EuclideanSpace.inner_single_right, vecMulVec_apply,
      h]
    ring

/-- A reflection has determinant `-1`: `det r(v) = -1` for every `n` and every `v ≠ 0`.
Catalogue: ht-def-reflection-linear-algebra. -/
theorem det_reflection {n : ℕ} (v : {v : 𝔼 n // v ≠ 0}) :
    (reflection v : Matrix (Fin n) (Fin n) ℝ).det = -1 := by
  have h1 := (ℝ ∙ (v : 𝔼 n)).finrank_add_finrank_orthogonal
  have h2 := (ℝ ∙ (v : 𝔼 n))ᗮ.finrank_add_finrank_orthogonal
  have h3 := finrank_span_singleton (K := ℝ) v.2
  have h4 : finrank ℝ (ℝ ∙ (v : 𝔼 n))ᗮᗮ = 1 := by omega
  simp only [reflection, LinearMap.det_toMatrix, Submodule.det_reflection, h4, pow_one]

/-- `r(v)` depends only on the line spanned by `v`: `r(tv) = r(v)` for `t ≠ 0`.
Catalogue: ht-def-reflection-linear-algebra. -/
theorem reflection_smul {n : ℕ} (v : 𝔼 n) (hv : v ≠ 0) (t : ℝ) (ht : t ≠ 0) :
    reflection ⟨t • v, smul_ne_zero ht hv⟩ = reflection ⟨v, hv⟩ := by
  simp only [reflection, Submodule.span_singleton_smul_eq (IsUnit.mk0 t ht)]

/-- `SO(1)` is trivial, and for `n ≥ 1` the determinant `O(n) → {±1}` is onto: a reflection lies
in `O(n)` with determinant `-1`, hence not in `SO(n)`.
Catalogue: ht-def-special-orthogonal-group. -/
theorem specialOrthogonalGroup_test :
    (∀ A ∈ specialOrthogonalGroup (Fin 1) ℝ, A = 1) ∧
      ∀ n : ℕ, ∃ A ∈ orthogonalGroup (Fin (n + 1)) ℝ, A.det = -1 ∧
        A ∉ specialOrthogonalGroup (Fin (n + 1)) ℝ := by
  refine ⟨fun A hA => ?_, fun n => ?_⟩
  · have h := (mem_specialOrthogonalGroup_iff.1 hA).2
    rw [det_unique] at h
    ext i j; fin_cases i; fin_cases j; simpa using h
  · have hr := det_reflection (n := n + 1) ⟨EuclideanSpace.single 0 1, by simp⟩
    refine ⟨_, (reflection (n := n + 1) ⟨EuclideanSpace.single 0 1, by simp⟩).2, hr, fun h => ?_⟩
    have := (mem_specialOrthogonalGroup_iff.1 h).2
    rw [hr] at this
    norm_num at this

end Matrix.orthogonalGroup

namespace Matrix.specialOrthogonalGroup

/-- For `SO(3)` the admissible sequences are exactly `(0)`, `(1)`, `(2)`, `(2, 1)`, indexing the
four cells of `SO(3) ≈ RP³`.
Catalogue: ht-def-admissible-sequence. -/
theorem isAdmissible_three : {I | IsAdmissible 3 I} = {[0], [1], [2], [2, 1]} := by
  ext I
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, IsAdmissible,
    List.sortedGT_iff_pairwise]
  constructor
  · rintro (rfl | ⟨hne, hs, hb⟩)
    · simp
    · rcases I with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
      · exact absurd rfl hne
      · obtain ⟨h1, h2⟩ := hb a (by simp)
        interval_cases a <;> simp
      · obtain ⟨-, h2⟩ := hb a (by simp)
        obtain ⟨h3, -⟩ := hb b (by simp)
        have hab : a > b := List.rel_of_pairwise_cons hs (by simp)
        obtain rfl : a = 2 := by omega
        obtain rfl : b = 1 := by omega
        simp
      · obtain ⟨-, h2⟩ := hb a (by simp)
        obtain ⟨h3, -⟩ := hb c (by simp)
        have hab : a > b := List.rel_of_pairwise_cons hs (by simp)
        have hbc : b > c := List.rel_of_pairwise_cons hs.of_cons (by simp)
        omega
  · rintro (rfl | rfl | rfl | rfl) <;> simp

/-- Degenerate case: for `SO(1)` (a point) the only admissible sequence is `(0)`; in particular
the empty sequence is not admissible.
Catalogue: ht-def-admissible-sequence. -/
theorem isAdmissible_one_iff (I : List ℕ) : IsAdmissible 1 I ↔ I = [0] := by
  constructor
  · rintro (h | ⟨hne, -, hb⟩)
    · exact h
    · obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
      have := hb a (by simp)
      omega
  · exact Or.inl

end Matrix.specialOrthogonalGroup

namespace FinRealProjectiveSpace

open Matrix.orthogonalGroup

/-- `ρ` sends the line of `e₁` to the identity: `ρ[e₁] = r(e₁)² = 1`.
Catalogue: ht-con-embedding-p-n-1-so-n. -/
theorem toSpecialOrthogonalGroup_mk_single_zero (n : ℕ) :
    toSpecialOrthogonalGroup n
      (Projectivization.mk ℝ (EuclideanSpace.single 0 1 : 𝔼 (n + 1)) (by simp)) = 1 := by
  have h : ∀ w : {w : 𝔼 (n + 1) // w ≠ 0}, reflection w * reflection w = 1 := fun w => by
    apply Subtype.ext
    simp only [reflection, Submonoid.coe_mul, Submonoid.coe_one]
    rw [← LinearMap.toMatrix_mul]
    convert LinearMap.toMatrix_id _ using 2
    refine LinearMap.ext fun x => ?_
    simp
  have h' := congrArg Subtype.val (h ⟨EuclideanSpace.single 0 1, by simp⟩)
  exact Subtype.ext h'

/-- `ρ : P¹ → SO(2)` sends the line of `(1, 1)` (angle `π/4`) to the rotation by `π/2`:
`ρ[1 : 1] = r(1, 1) r(e₁) = [[0, -1], [1, 0]]` (`ρ` doubles angles, `P¹ ≅ SO(2)`).
Catalogue: ht-con-embedding-p-n-1-so-n. -/
theorem toSpecialOrthogonalGroup_mk_one_one (hv : (toLp 2 ![1, 1] : 𝔼 (1 + 1)) ≠ 0) :
    (toSpecialOrthogonalGroup 1 (Projectivization.mk ℝ _ hv) :
      Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ) = !![0, -1; 1, 0] := by
  rw [show (toSpecialOrthogonalGroup 1 (Projectivization.mk ℝ _ hv) :
      Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ) =
        (reflection ⟨_, hv⟩ : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ) *
          reflection (n := 1 + 1) ⟨EuclideanSpace.single 0 1, by simp⟩ from rfl,
    coe_reflection_eq, coe_reflection_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, mul_apply, vecMulVec_apply] <;> norm_num

/-- `ρ` is injective: `ρ[v] = ρ[w]` forces `r(v) = r(w)`, hence `v^⊥ = w^⊥` and `ℝv = ℝw`.
Catalogue: ht-con-embedding-p-n-1-so-n. -/
theorem toSpecialOrthogonalGroup_injective (n : ℕ) :
    Function.Injective (toSpecialOrthogonalGroup n) := by
  intro x y hxy
  change ℙ ℝ (𝔼 (n + 1)) at x y
  induction x using Projectivization.ind with | h v hv => ?_
  induction y using Projectivization.ind with | h w hw => ?_
  have h0 : reflection ⟨v, hv⟩ * reflection (n := n + 1) ⟨EuclideanSpace.single 0 1, by simp⟩ =
      reflection ⟨w, hw⟩ * reflection (n := n + 1) ⟨EuclideanSpace.single 0 1, by simp⟩ := by
    have h' := congrArg Subtype.val hxy
    exact Subtype.ext h'
  have h1 := mul_right_cancel h0
  have h2 : ∀ u, (ℝ ∙ v)ᗮ.reflection u = (ℝ ∙ w)ᗮ.reflection u := by
    intro u
    simp only [reflection, Subtype.mk.injEq] at h1
    exact LinearMap.congr_fun ((LinearMap.toMatrix _ _).injective h1) u
  have h3 : (ℝ ∙ v)ᗮ = (ℝ ∙ w)ᗮ := by
    ext u
    rw [← Submodule.reflection_eq_self_iff, ← Submodule.reflection_eq_self_iff, h2]
  have h4 : ℝ ∙ v = ℝ ∙ w := by
    rw [← Submodule.orthogonal_orthogonal (ℝ ∙ v), h3, Submodule.orthogonal_orthogonal]
  exact Projectivization.submodule_injective
    (by rw [Projectivization.submodule_mk, Projectivization.submodule_mk, h4])

/-- On the boundary `∂Dⁱ` the characteristic map is the covering `∂Dⁱ → Pⁱ⁻¹ ⊆ Pⁱ`: for `|x| = 1`,
`φᵢ(x) = [x, 0]` (last homogeneous coordinate `0`, the others those of `x`).
Catalogue: ht-con-map-p-i-so-n-and-characteristic-maps-i. -/
theorem topCellMap_of_norm_eq_one {i : ℕ} (x : closedUnitDisk i) (hx : ‖(x : 𝔼 i)‖ = 1) :
    ∃ (w : 𝔼 (i + 1)) (hw : w ≠ 0), topCellMap i x = Projectivization.mk ℝ w hw ∧
      w (Fin.last i) = 0 ∧ ∀ k : Fin i, w k.castSucc = (x : 𝔼 i) k := by
  refine ⟨_, _, rfl, ?_, fun k => ?_⟩ <;> simp [hx]

/-- The centre of `Dⁱ` goes to the point `[0 : ⋯ : 0 : 1]` of `Pⁱ` (top of the hemisphere).
Catalogue: ht-con-map-p-i-so-n-and-characteristic-maps-i. -/
theorem topCellMap_zero (i : ℕ) :
    topCellMap i ⟨0, by simp [closedUnitDisk]⟩ =
      Projectivization.mk ℝ (EuclideanSpace.single (Fin.last i) 1 : 𝔼 (i + 1)) (by simp) := by
  refine (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨1, ?_⟩
  ext k
  by_cases hk : (k : ℕ) < i
  · have hk' : k ≠ Fin.last i := fun h => by simp [h] at hk
    simp [hk, hk']
  · obtain rfl : k = Fin.last i := Fin.ext (by have := k.isLt; simp; omega)
    simp

/-- The `0`-cell: `ρ` maps `P⁰ ⊆ Pⁿ` (the line of `e₁`) to the identity of `SO(n + 1)`, so the cell
`e_{(0)}` of `SO(n + 1)` is the identity.
Catalogue: ht-con-map-p-i-so-n-and-characteristic-maps-i. -/
theorem toSpecialOrthogonalGroup_inclusion_zero (n : ℕ) (x : FinRealProjectiveSpace 0) :
    toSpecialOrthogonalGroup n (inclusion (Nat.zero_le n) x) = 1 := by
  change ℙ ℝ (𝔼 (0 + 1)) at x
  induction x using Projectivization.ind with | h v hv => ?_
  have hx : inclusion (Nat.zero_le n) (Projectivization.mk ℝ v hv) =
      Projectivization.mk ℝ (EuclideanSpace.single 0 1 : 𝔼 (n + 1)) (by simp) := by
    refine (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨v 0, ?_⟩
    ext k
    by_cases hk : (k : ℕ) < 0 + 1
    · obtain rfl : k = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      simp
    · have hk0 : k ≠ 0 := fun h => hk (by simp [h])
      simp [hk0]
  rw [hx]
  exact toSpecialOrthogonalGroup_mk_single_zero n

/-- `ρ_I` multiplies in the order of `I`: `ρ_{(i₁, i₂)}(v₁, v₂) = ρ(v₁) ρ(v₂)`.
Catalogue: ht-con-map-p-i-so-n-and-characteristic-maps-i. -/
theorem prodToSpecialOrthogonalGroup_pair (n i₁ i₂ : ℕ) (h : ∀ i ∈ [i₁, i₂], i ≤ n)
    (p : (j : Fin ([i₁, i₂] : List ℕ).length) → FinRealProjectiveSpace ([i₁, i₂] : List ℕ)[j]) :
    prodToSpecialOrthogonalGroup n [i₁, i₂] h p =
      toSpecialOrthogonalGroup n (inclusion (h i₁ (by simp)) (p ⟨0, by simp⟩)) *
        toSpecialOrthogonalGroup n (inclusion (h i₂ (by simp)) (p ⟨1, by simp⟩)) := by
  rw [show ∀ a b : specialOrthogonalGroup (Fin (n + 1)) ℝ, a * b = [a, b].prod by simp]
  rfl

/-- The product characteristic map restricts on each factor to `φ_{i_j}`: if `x_j ∈ ∂D^{i_j}` then
the `j`-th coordinate of `φ_I(x)` is `[x_j, 0] ∈ P^{i_j - 1}`.
Catalogue: ht-con-map-p-i-so-n-and-characteristic-maps-i. -/
theorem prodTopCellMap_of_norm_eq_one (I : List ℕ) (x : (j : Fin I.length) → closedUnitDisk I[j])
    (j : Fin I.length) (hx : ‖((x j : closedUnitDisk I[j]) : 𝔼 I[j])‖ = 1) :
    ∃ (w : 𝔼 (I[j] + 1)) (hw : w ≠ 0), prodTopCellMap I x j = Projectivization.mk ℝ w hw ∧
      w (Fin.last I[j]) = 0 ∧
        ∀ k : Fin I[j], w k.castSucc = ((x j : closedUnitDisk I[j]) : 𝔼 I[j]) k :=
  topCellMap_of_norm_eq_one (x j) hx

end FinRealProjectiveSpace

end

namespace AliasAgreement.AlgebraF
open TensorProduct Matrix

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: ht-def-orthogonal-group. -/
theorem orthogonalGroup_agreement (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (A ∈ Matrix.orthogonalGroup (Fin n) ℝ ↔ A * Aᵀ = 1) ∧
    (A ∈ Matrix.orthogonalGroup (Fin n) ℝ ↔ ∀ x y : Fin n → ℝ, A *ᵥ x ⬝ᵥ A *ᵥ y = x ⬝ᵥ y) := by
  first
  | exact Aliases.AlgebraF.orthogonalGroup_agreement
      (n := n)
      (A := A)
  | exact Aliases.AlgebraF.orthogonalGroup_agreement
      (n := n)
      (A := A) ..
  | (apply Aliases.AlgebraF.orthogonalGroup_agreement <;> assumption)

end AliasAgreement.AlgebraF

namespace AliasAgreement.AlgebraF
open TensorProduct Matrix

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: ht-def-special-orthogonal-group. -/
theorem specialOrthogonalGroup_agreement (n : ℕ) :
    (∀ A : Matrix (Fin n) (Fin n) ℝ, A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ↔
      A ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ A.det = 1) ∧
    (∀ A ∈ Matrix.orthogonalGroup (Fin n) ℝ, A.det = 1 ∨ A.det = -1) ∧
    (0 < n → ∃ A ∈ Matrix.orthogonalGroup (Fin n) ℝ, A.det = -1) ∧
    (∀ A ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∀ B ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      A.det = -1 → B.det = -1 → Bᵀ * A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) := by
  first
  | exact Aliases.AlgebraF.specialOrthogonalGroup_agreement
      (n := n)
  | exact Aliases.AlgebraF.specialOrthogonalGroup_agreement
      (n := n) ..
  | (apply Aliases.AlgebraF.specialOrthogonalGroup_agreement <;> assumption)

end AliasAgreement.AlgebraF
