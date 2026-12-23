/-
The complex of a triangulation reduced along trees as that of a standard splitting.
-/
import Canon.Lemmas.Gauge.SplittingTorsion.BlockMatrix
import Canon.Lemmas.Gauge.SplittingTorsion.FourTermDuality
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.PairReduction

/-!
# Matching a reduced complex with a standard splitting

A complex whose middle matrix is, up to orthogonal blocks on the left, the Jacobian of the
words of a standard splitting has the torsion of the splitting.  The words count only up to
inversion and conjugation: an orthogonal change of one index of the middle matrix alone, that
keeps the complex, keeps the torsion.

* `Gauge.SplittingTorsion.fourTermTorsion_mul_orthogonal`.
* `Gauge.SplittingTorsion.pairTorsion_eq_fourTermTorsion`.
-/

open Matrix

noncomputable section

namespace Gauge.SplittingTorsion

section Orthogonal

variable {α β γ δ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ]
  [DecidableEq γ] [Fintype δ] [DecidableEq δ]
  {d₀ : Matrix β α ℝ} {d₁ : Matrix γ β ℝ} {d₂ : Matrix δ γ ℝ}

/-- A complex that is not acyclic has torsion zero. -/
theorem fourTermTorsion_eq_zero (h₁ : d₁ * d₀ = 0) (h₂ : d₂ * d₁ = 0)
    (h : ¬ ((d₀ᵀ * d₀).det ≠ 0 ∧ (d₀ * d₀ᵀ + d₁ᵀ * d₁).det ≠ 0 ∧
      (d₁ * d₁ᵀ + d₂ᵀ * d₂).det ≠ 0 ∧ (d₂ * d₂ᵀ).det ≠ 0)) :
    fourTermTorsion d₀ d₁ d₂ = 0 := by
  rw [fourTermTorsion, dif_pos ⟨h₁, h₂⟩,
    if_neg (mt (acyclic_iff_det_fourTermLaplacian_ne_zero h₁ h₂).1 h)]

/-- An orthogonal change of the cochains of degree one in `d₁` alone, if it keeps the complex,
keeps the Laplacians of the other degrees and the determinant of that of degree one. -/
theorem det_laplacian_one_mul_orthogonal {S : Matrix β β ℝ} (hS : S * Sᵀ = 1)
    (h₁ : d₁ * d₀ = 0) (h₂ : d₂ * d₁ = 0) (h₁' : d₁ * S * d₀ = 0)
    (hdet : (d₀ᵀ * d₀).det ≠ 0 ∧ (d₀ * d₀ᵀ + d₁ᵀ * d₁).det ≠ 0 ∧
      (d₁ * d₁ᵀ + d₂ᵀ * d₂).det ≠ 0 ∧ (d₂ * d₂ᵀ).det ≠ 0) :
    d₁ * S * (d₁ * S)ᵀ = d₁ * d₁ᵀ ∧
      (d₀ * d₀ᵀ + (d₁ * S)ᵀ * (d₁ * S)).det = (d₀ * d₀ᵀ + d₁ᵀ * d₁).det := by
  have hmid : d₁ * S * (d₁ * S)ᵀ = d₁ * d₁ᵀ := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc S, hS, Matrix.one_mul]
  refine ⟨hmid, ?_⟩
  set K : Matrix (β ⊕ δ) (α ⊕ γ) ℝ := fromBlocks d₀ d₁ᵀ 0 d₂ with hK
  set K' : Matrix (β ⊕ δ) (α ⊕ γ) ℝ := fromBlocks d₀ (d₁ * S)ᵀ 0 d₂ with hK'
  have h₂' : d₂ * (d₁ * S) = 0 := by rw [← Matrix.mul_assoc, h₂, Matrix.zero_mul]
  have e₁ : K'ᵀ * K' = fromBlocks (d₀ᵀ * d₀) 0 0 (d₁ * d₁ᵀ + d₂ᵀ * d₂) := by
    rw [hK', fromBlocks_transpose, fromBlocks_multiply]
    simp only [transpose_transpose, transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      h₁', hmid]
    rw [← transpose_mul, h₁', transpose_zero]
  have e₂ : K' * K'ᵀ =
      fromBlocks (d₀ * d₀ᵀ + (d₁ * S)ᵀ * (d₁ * S)) 0 0 (d₂ * d₂ᵀ) := by
    rw [hK', fromBlocks_transpose, fromBlocks_multiply]
    simp only [transpose_transpose, transpose_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add,
      h₂', ← transpose_mul d₂ (d₁ * S)]
  have g₁ : (Kᵀ * K).det ≠ 0 ∧ (K * Kᵀ).det ≠ 0 := by
    constructor
    · rw [hK, fromBlocks_transpose, fromBlocks_multiply]
      simp only [transpose_transpose, transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero,
        h₁, ← transpose_mul]
      rw [det_fromBlocks_zero₂₁]
      exact mul_ne_zero hdet.1 hdet.2.2.1
    · rw [hK, fromBlocks_transpose, fromBlocks_multiply]
      simp only [transpose_transpose, transpose_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add,
        h₂, ← transpose_mul]
      rw [det_fromBlocks_zero₂₁]
      exact mul_ne_zero hdet.2.1 hdet.2.2.2
  have hr₁ := Matrix.rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 g₁.1.isUnit)
  have hr₂ := Matrix.rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 g₁.2.isUnit)
  rw [rank_transpose_mul_self] at hr₁
  rw [rank_self_mul_transpose, hr₁] at hr₂
  let f : β ⊕ δ ≃ α ⊕ γ := Fintype.equivOfCardEq hr₂.symm
  have h := det_mul_comm (K'ᵀ.submatrix f id) (K'.submatrix id f)
  have hl : (K'ᵀ * K').submatrix f f = K'ᵀ.submatrix f id * K'.submatrix id f := by
    ext i j; rfl
  rw [← hl, det_submatrix_equiv_self, e₁, det_fromBlocks_zero₂₁, submatrix_mul_equiv, e₂,
    submatrix_id_id, det_fromBlocks_zero₂₁, det_even_eq_det_odd h₁ h₂ hdet] at h
  exact (mul_right_cancel₀ hdet.2.2.2 h).symm

/-- **An orthogonal change in one matrix.**  If `d₁ S` still gives a complex, the torsion is
that of `d₁`. -/
theorem fourTermTorsion_mul_orthogonal {S : Matrix β β ℝ} (hS : S * Sᵀ = 1) (h₁ : d₁ * d₀ = 0)
    (h₂ : d₂ * d₁ = 0) (h₁' : d₁ * S * d₀ = 0) :
    fourTermTorsion d₀ (d₁ * S) d₂ = fourTermTorsion d₀ d₁ d₂ := by
  have h₂' : d₂ * (d₁ * S) = 0 := by rw [← Matrix.mul_assoc, h₂, Matrix.zero_mul]
  by_cases hdet : (d₀ᵀ * d₀).det ≠ 0 ∧ (d₀ * d₀ᵀ + d₁ᵀ * d₁).det ≠ 0 ∧
      (d₁ * d₁ᵀ + d₂ᵀ * d₂).det ≠ 0 ∧ (d₂ * d₂ᵀ).det ≠ 0
  · obtain ⟨e1, e2⟩ := det_laplacian_one_mul_orthogonal hS h₁ h₂ h₁' hdet
    rw [fourTermTorsion_eq_rpow h₁' h₂' (by rw [e1, e2]; exact hdet),
      fourTermTorsion_eq_rpow h₁ h₂ hdet, e1, e2]
  · rw [fourTermTorsion_eq_zero h₁ h₂ hdet, fourTermTorsion_eq_zero h₁' h₂' fun hdet' => hdet ?_]
    have hST : Sᵀ * Sᵀᵀ = 1 := by rw [transpose_transpose, mul_eq_one_comm.1 hS]
    have hback : d₁ * S * Sᵀ = d₁ := by rw [Matrix.mul_assoc, hS, Matrix.mul_one]
    obtain ⟨e1, e2⟩ := det_laplacian_one_mul_orthogonal hST h₁' h₂' (by rw [hback, h₁]) hdet'
    rw [hback] at e1 e2
    rw [e1, e2]
    exact hdet'

end Orthogonal

section Match

variable {g : ℕ} {α n : Type} [Fintype α] [DecidableEq α] [Fintype n] [DecidableEq n]

/-- **A reduced complex with the torsion of a standard splitting.**  Let the words of the `bᵢ`
be conjugates of the words `W i` or of their inverses.  A complex that has the column of the
first representation, the Jacobian of the words `W` changed by orthogonal blocks on the left, and
the row of the second representation has the torsion of the splitting. -/
theorem pairTorsion_eq_fourTermTorsion {wU : Fin g × Fin 2 → FreeGroup α}
    {wV : Fin g × Fin 2 → FreeGroup (Fin g)} {u : FreeGroup α →* Matrix n n ℝ}
    {v : FreeGroup (Fin g) →* Matrix n n ℝ} (ha : ∀ i, wV (i, 0) = FreeGroup.of i)
    (hb : ∀ i, wV (i, 1) = 1)
    (hRU : FreeGroup.lift wU (Canon.SurfaceWord.orientableWord g) = 1)
    (hagree : u.comp (FreeGroup.lift wU) = v.comp (FreeGroup.lift wV))
    (hu : ∀ x, (u x)ᵀ * u x = 1) (W c : Fin g → FreeGroup α)
    (hW : ∀ i, wU (i, 1) = c i * W i * (c i)⁻¹ ∨ wU (i, 1) = c i * (W i)⁻¹ * (c i)⁻¹)
    {O : Fin g → Matrix n n ℝ} (hO : ∀ i, (O i)ᵀ * O i = 1)
    {J : Matrix (Fin g × n) (α × n) ℝ} (hJ : J = blockRows O * foxJacobian u W)
    (h₁ : J * foxColumn u = 0) (h₂ : foxRow v * J = 0) :
    pairTorsion (Canon.SurfaceWord.orientableWord g) wU wV u v =
      fourTermTorsion (foxColumn u) J (foxRow v) := by
  classical
  let σ : Fin g → ℝ := fun i => if wU (i, 1) = c i * W i * (c i)⁻¹ then 1 else -1
  have hρb : ∀ i, u (wU (i, 1)) = 1 := fun i => by
    have := DFunLike.congr_fun hagree (FreeGroup.of (i, 1))
    simpa [hb] using this
  have hinv : ∀ x, u x⁻¹ * u x = 1 := fun x => by
    rw [← _root_.map_mul, inv_mul_cancel, _root_.map_one]
  have hWu : ∀ i, u (W i) = 1 := fun i => by
    rcases hW i with h | h
    · have e : W i = (c i)⁻¹ * wU (i, 1) * c i := by rw [h]; group
      rw [e, _root_.map_mul, _root_.map_mul, hρb, Matrix.mul_one, hinv]
    · have e : (W i)⁻¹ = (c i)⁻¹ * wU (i, 1) * c i := by rw [h]; group
      have h' : u (W i)⁻¹ = 1 := by
        rw [e, _root_.map_mul, _root_.map_mul, hρb, Matrix.mul_one, hinv]
      have := hinv (W i)
      rwa [h', Matrix.one_mul] at this
  have hconj : (foxJacobian u fun i => wU (i, 1)) =
      blockRows (fun i => σ i • u (c i)) * foxJacobian u W := by
    ext ⟨i, a⟩ p
    have key : fox u (wU (i, 1)) = (σ i • u (c i)) * fox u (W i) := by
      by_cases h : wU (i, 1) = c i * W i * (c i)⁻¹
      · rw [show σ i = 1 from if_pos h, one_smul, h, fox_conj u _ (hWu i)]
      · have hI : u (W i)⁻¹ = 1 := by
          have := hinv (W i)
          rwa [hWu, Matrix.mul_one] at this
        rw [show σ i = -1 from if_neg h, (hW i).resolve_left h, fox_conj u _ hI, fox_inv, hI,
          Matrix.one_mul, neg_smul, one_smul, Matrix.neg_mul, Matrix.mul_neg]
    rw [blockRows_mul_row]
    exact congrFun₂ key a p
  have horth : ∀ {P : Fin g → Matrix n n ℝ}, (∀ i, (P i)ᵀ * P i = 1) →
      (blockRows P)ᵀ * blockRows P = 1 := fun hP => by
    rw [blockRows_transpose, blockRows_mul, funext hP, blockRows_one]
  set S := blockRows (fun i => σ i • u (c i)) * (blockRows O)ᵀ with hSdef
  have hS : Sᵀ * S = 1 := by
    have hσ : ∀ i, (σ i • u (c i))ᵀ * (σ i • u (c i)) = 1 := fun i => by
      rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hu]
      simp only [σ]
      split_ifs <;> simp
    rw [hSdef, transpose_mul, transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ (blockRows _), horth hσ, Matrix.one_mul]
    exact mul_eq_one_comm.1 (horth hO)
  have hb₁ : (foxJacobian u fun i => wU (i, 1)) = S * J := by
    rw [hconj, hJ, hSdef, Matrix.mul_assoc, ← Matrix.mul_assoc (blockRows O)ᵀ,
      horth hO, Matrix.one_mul]
  have hRV : FreeGroup.lift wV (Canon.SurfaceWord.orientableWord g) = 1 := by
    rw [Canon.SurfaceWord.orientableWord, map_list_prod, List.map_ofFn]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    simp [map_commutatorElement, hb, commutatorElement_one_right]
  have k₂ : foxRow v * (S * J) = 0 := by
    rw [← hb₁]
    obtain ⟨-, h⟩ := pairTorsion_complex hRU hRV hagree
    rw [mul_fromCols, ← fromCols_zero, fromCols_ext_iff] at h
    obtain ⟨h, -⟩ := h
    rw [fox_orientableWord _ fun i => by simpa using hρb i] at h
    refine Eq.trans ?_ h
    ext a q
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.of_apply,
      foxRow, foxJacobian]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : (u.comp (FreeGroup.lift wU)) (FreeGroup.of (i, 0)) = v (FreeGroup.of i) := by
      rw [hagree]; simp [ha]
    simp [e]
  rw [pairTorsion_eq_of_standard ha hb hRU hagree, hb₁, ← fourTermTorsion_transpose,
    ← fourTermTorsion_transpose (foxColumn u) J (foxRow v), transpose_mul]
  refine fourTermTorsion_mul_orthogonal (by rw [transpose_transpose, hS]) ?_ ?_ ?_
  · rw [← transpose_mul, h₂, transpose_zero]
  · rw [← transpose_mul, h₁, transpose_zero]
  · rw [← transpose_mul, ← transpose_mul, k₂, transpose_zero]

end Match

end Gauge.SplittingTorsion
