/-
The frame determinant of a presentation under a change of the free basis.
-/
import Canon.Casson.Heegaard
import Canon.Lemmas.SU2Rep.Invariants
import Canon.Lemmas.SU2Rep.StabilisedFrame
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Changes of a free basis and frame determinants

A transvection of a free basis `c 0, …, c (m - 1)` replaces one generator `c j` by `c j * c i`,
`i ≠ j`, and keeps the others.  A crossed homomorphism `f` for a representation `σ` satisfies
`f (c j * c i) = f (c j) + σ (c j) * f (c i) * (σ (c j))⁻¹`, so in the coordinates of `su(2)ᵐ`
the three columns of the generator `j` receive a linear combination of the three columns of the
generator `i`.  The determinant of a frame of crossed homomorphisms is therefore the same in the
two bases.  Exchanging two generators exchanges two blocks of three columns and changes the sign
of the determinant.

## Main results

* `FreeGroupBasis.exists_transvection`: the elements `c k`, `k ≠ j`, and `c j * c i` form a free
  basis again.
* `Casson.det_eq_of_block_transvection`: the determinant of a matrix with `m` blocks of three
  columns does not change when combinations of the columns of one block are added to the columns
  of another block.
* `Casson.det_cocycleCoord_transvection`: the determinant of `3 m` crossed homomorphisms in the
  coordinates `Casson.IsCassonOrientation.cocycleCoord` is the same for a family of elements and
  for its transvection.
* `Casson.det_cocycleCoord_comp_swap`: it changes sign when two elements of the family are
  exchanged.
-/

open Matrix

/-- A transvection of a free basis is a free basis: if `c` is a free basis and `i ≠ j`, there is
a free basis `c'` with `c' j = c j * c i` and `c' k = c k` for `k ≠ j`. -/
theorem FreeGroupBasis.exists_transvection {ι G : Type*} [DecidableEq ι] [Group G]
    (c : FreeGroupBasis ι G) {i j : ι} (hij : i ≠ j) :
    ∃ c' : FreeGroupBasis ι G, c' j = c j * c i ∧ ∀ k, k ≠ j → c' k = c k := by
  let φ : G →* G := c.lift fun k => if k = j then c j * c i else c k
  let ψ : G →* G := c.lift fun k => if k = j then c j * (c i)⁻¹ else c k
  have hφ : ∀ k, φ (c k) = if k = j then c j * c i else c k := fun k => by
    simp [φ, FreeGroupBasis.lift_apply_apply]
  have hψ : ∀ k, ψ (c k) = if k = j then c j * (c i)⁻¹ else c k := fun k => by
    simp [ψ, FreeGroupBasis.lift_apply_apply]
  have h1 : ψ.comp φ = MonoidHom.id G := c.ext_hom _ _ fun k => by
    by_cases hk : k = j
    · subst hk
      simp [hφ, hψ, hij]
    · simp [hφ, hψ, hk]
  have h2 : φ.comp ψ = MonoidHom.id G := c.ext_hom _ _ fun k => by
    by_cases hk : k = j
    · subst hk
      simp [hφ, hψ, hij]
    · simp [hφ, hψ, hk]
  refine ⟨c.map (MonoidHom.toMulEquiv φ ψ h1 h2), ?_, fun k hk => ?_⟩
  · rw [FreeGroupBasis.map_apply]
    simp [hφ]
  · rw [FreeGroupBasis.map_apply]
    simp [hφ, hk]

namespace SU2Rep

/-- The coordinates of a sum of matrices. -/
theorem su2Coord_add (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    su2Coord (X + Y) = su2Coord X + su2Coord Y := by
  ext t
  fin_cases t <;> simp [su2Coord]

/-- A matrix of `su(2)` is the combination of the three basis matrices with its coordinates as
coefficients. -/
theorem eq_sum_su2Coord_smul {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ su2) :
    X = su2Coord X 0 • su2Mat 1 0 0 + su2Coord X 1 • su2Mat 0 1 0 +
      su2Coord X 2 • su2Mat 0 0 1 := by
  conv_lhs => rw [← su2Mat_su2Coord hX]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2Mat]

end SU2Rep

namespace Casson

open SU2Rep IsCassonOrientation

/-- The coordinates of `g * X * h`, for `X` in `su(2)`, are linear in the coordinates of `X`,
with the coordinates of the matrices `g * su2Basis e * h` as coefficients. -/
theorem su2Coord_mul_mul {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ su2)
    (g h : Matrix (Fin 2) (Fin 2) ℂ) (t : Fin 3) :
    su2Coord (g * X * h) t = ∑ e, su2Coord X e * su2Coord (g * su2Basis e * h) t := by
  conv_lhs => rw [eq_sum_su2Coord_smul hX]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, su2Coord_add,
    su2Coord_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, su2Basis]
  rfl

/-- A square matrix made of `m` blocks of three columns keeps its determinant when a linear
combination of the three columns of the block `i` is added to each column of another block
`j`. -/
theorem det_eq_of_block_transvection {m : ℕ} {i j : Fin m} (hij : i ≠ j)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (A A' : Matrix (Fin (m * 3)) (Fin (m * 3)) ℝ)
    (h : ∀ q k t, A' q (finProdFinEquiv (k, t)) = A q (finProdFinEquiv (k, t)) +
      if k = j then ∑ e, A q (finProdFinEquiv (i, e)) * R t e else 0) :
    A'.det = A.det := by
  classical
  let P : Matrix (Fin m × Fin 3) (Fin 3) ℝ :=
    Matrix.of fun s e' => if s.1 = i ∧ s.2 = e' then 1 else 0
  let Q : Matrix (Fin 3) (Fin m × Fin 3) ℝ :=
    Matrix.of fun e' s => if s.1 = j then R s.2 e' else 0
  have hQP : Q * P = 0 := by
    ext a b
    simp only [Matrix.mul_apply, P, Q, Matrix.of_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : s.1 = j
    · have : ¬ (s.1 = i ∧ s.2 = b) := fun h' => hij (h'.1.symm.trans hs)
      rw [if_neg this, mul_zero]
    · rw [if_neg hs, zero_mul]
  have hU : (1 + P * Q).det = 1 := by
    rw [Matrix.det_one_add_mul_comm, hQP, add_zero, Matrix.det_one]
  have hB : A'.submatrix finProdFinEquiv finProdFinEquiv =
      A.submatrix finProdFinEquiv finProdFinEquiv * (1 + P * Q) := by
    ext q s
    obtain ⟨k, t⟩ := s
    rw [Matrix.submatrix_apply, h, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply,
      Matrix.submatrix_apply]
    congr 1
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hk : k = j
    · rw [if_pos hk, Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun e _ => ?_
        rw [Matrix.submatrix_apply, Matrix.mul_apply, Finset.sum_eq_single e]
        · simp [P, Q, hk]
        · intro e' _ he'
          simp [P, Ne.symm he']
        · simp
      · intro k' _ hk'
        refine Finset.sum_eq_zero fun e _ => ?_
        rw [Matrix.mul_apply]
        simp [P, hk']
      · simp
    · rw [if_neg hk]
      symm
      refine Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun e _ => ?_
      rw [Matrix.mul_apply]
      simp [Q, hk]
  calc A'.det = (A'.submatrix finProdFinEquiv finProdFinEquiv).det :=
        (Matrix.det_submatrix_equiv_self finProdFinEquiv A').symm
    _ = A.det := by
        rw [hB, Matrix.det_mul, hU, mul_one, Matrix.det_submatrix_equiv_self]

/-- The determinant of `3 m` crossed homomorphisms, in the coordinates given by their values on
`m` elements of the group, does not change when one of these elements, `c j`, is replaced by
`c j * c i` with `i ≠ j`. -/
theorem det_cocycleCoord_transvection {F : Type*} [Group F] {m : ℕ}
    (σ : F →* specialUnitaryGroup (Fin 2) ℂ) {c c' : Fin m → F} {i j : Fin m} (hij : i ≠ j)
    (hj : c' j = c j * c i) (hk : ∀ k, k ≠ j → c' k = c k)
    (φ : Fin (m * 3) → F → Matrix (Fin 2) (Fin 2) ℂ) (hφ : ∀ q, φ q ∈ cocycles σ) :
    (Matrix.of fun q s : Fin (m * 3) => cocycleCoord c' (φ q) s).det =
      (Matrix.of fun q s : Fin (m * 3) => cocycleCoord c (φ q) s).det := by
  refine det_eq_of_block_transvection hij
    (Matrix.of fun t e => su2Coord ((σ (c j)).1 * su2Basis e * (σ (c j))⁻¹.1) t) _ _
    fun q k t => ?_
  simp only [Matrix.of_apply, cocycleCoord, Equiv.symm_apply_apply]
  by_cases hkj : k = j
  · subst hkj
    rw [if_pos rfl, hj, (hφ q).2 (c k) (c i), su2Coord_add, Pi.add_apply,
      su2Coord_mul_mul ((hφ q).1 (c i))]
  · rw [if_neg hkj, hk k hkj, add_zero]

/-- The determinant of `3 m` crossed homomorphisms, in the coordinates given by their values on
`m` elements of the group, changes sign when two of these elements are exchanged: two blocks of
three columns are exchanged. -/
theorem det_cocycleCoord_comp_swap {F : Type*} {m : ℕ} (c : Fin m → F) {a b : Fin m}
    (hab : a ≠ b) (φ : Fin (m * 3) → F → Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix.of fun q s : Fin (m * 3) => cocycleCoord (c ∘ Equiv.swap a b) (φ q) s).det =
      -(Matrix.of fun q s : Fin (m * 3) => cocycleCoord c (φ q) s).det := by
  set π : Equiv.Perm (Fin (m * 3)) :=
    (finProdFinEquiv.symm.trans
      (Equiv.prodCongrLeft fun _ : Fin 3 => Equiv.swap a b)).trans finProdFinEquiv with hπ
  have hsign : Equiv.Perm.sign π = -1 := by
    rw [hπ, Equiv.Perm.sign_symm_trans_trans, Equiv.Perm.sign_prodCongrLeft]
    simp only [Equiv.Perm.sign_swap hab, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact Odd.neg_one_pow ⟨1, rfl⟩
  have hM : (Matrix.of fun q s : Fin (m * 3) => cocycleCoord (c ∘ Equiv.swap a b) (φ q) s) =
      (Matrix.of fun q s : Fin (m * 3) => cocycleCoord c (φ q) s).submatrix id π := by
    ext q s
    obtain ⟨⟨k, t⟩, rfl⟩ := finProdFinEquiv.surjective s
    simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, cocycleCoord, hπ,
      Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongrLeft_apply, Function.comp_apply]
  rw [hM, Matrix.det_permute', hsign]
  simp

end Casson
