/-
Tests for algebraically slice knots.
-/
import Canon.Knot.AlgebraicallySlice
import Canon.Knot.SphereSeifertMatrix.Sanity
import Canon.Knot.Determinant.Sanity
import Canon.Knot.SliceKnot.Sanity
import Canon.Lemmas.Knot.AlgebraicallySlice.Example
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Tests for `Knot.IsAlgebraicallySlice`

* A knot is algebraically slice exactly when it has a Seifert matrix of size `2 g` whose upper
  left `g × g` block vanishes: a metabolizer is the span of the first `g` vectors of a basis.
* Examples: the unknot, read off its disc or off a torus with one hole, and every knot isotopic
  to it; being algebraically slice is invariant under isotopy and under reversal.
* Knotted examples: a genus one Seifert matrix with a vanishing corner, the twisted matrix
  `-1, 1; 0, k (k + 1)`, any Seifert matrix with Alexander polynomial `1`; and some algebraically
  slice knot is not slice, in particular not isotopic to the unknot.
* For an algebraically slice knot some Seifert matrix `S` has `|det (S + Sᵀ)|` a square, so the
  left trefoil, all of whose Seifert matrices give `3`, is not algebraically slice.
-/

namespace Knot

open scoped Manifold Matrix
open Metric

variable {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-! ### The first coordinates of a lattice -/

/-- The vectors of `ℤ^{2g}` whose last `g` coordinates vanish and those whose first `g`
coordinates vanish are complementary submodules, the first of rank `g`. -/
theorem exists_isCompl_coordinates (g : ℕ) :
    ∃ M N : Submodule ℤ (Fin (2 * g) → ℤ), IsCompl M N ∧ Module.finrank ℤ M = g ∧
      ∀ x : Fin (2 * g) → ℤ, x ∈ M ↔ ∀ a : Fin (2 * g), g ≤ a → x a = 0 := by
  let M : Submodule ℤ (Fin (2 * g) → ℤ) :=
    ⨅ (a : Fin (2 * g)) (_ : g ≤ (a : ℕ)), LinearMap.ker (LinearMap.proj a)
  let N : Submodule ℤ (Fin (2 * g) → ℤ) :=
    ⨅ (a : Fin (2 * g)) (_ : (a : ℕ) < g), LinearMap.ker (LinearMap.proj a)
  have hM : ∀ x, x ∈ M ↔ ∀ a : Fin (2 * g), g ≤ a → x a = 0 := fun x => by
    simp [M, Submodule.mem_iInf]
  have hN : ∀ x, x ∈ N ↔ ∀ a : Fin (2 * g), (a : ℕ) < g → x a = 0 := fun x => by
    simp [N, Submodule.mem_iInf]
  refine ⟨M, N, ⟨?_, ?_⟩, ?_, hM⟩
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    funext a
    rcases lt_or_ge (a : ℕ) g with h | h
    exacts [(hN x).1 hx' a h, (hM x).1 hx a h]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    rw [Submodule.mem_sup]
    refine ⟨fun a => if (a : ℕ) < g then x a else 0, (hM _).2 fun a ha => if_neg ha.not_gt,
      fun a => if (a : ℕ) < g then 0 else x a, (hN _).2 fun a ha => if_pos ha, ?_⟩
    funext a
    rw [Pi.add_apply]
    split_ifs <;> simp
  · let e : M ≃ₗ[ℤ] (Fin g → ℤ) :=
      { toFun := fun x i => x.1 ⟨i, by omega⟩
        map_add' := fun x y => rfl
        map_smul' := fun c x => rfl
        invFun := fun y => ⟨fun a => if h : (a : ℕ) < g then y ⟨a, h⟩ else 0,
          (hM _).2 fun a ha => dif_neg ha.not_gt⟩
        left_inv := fun x => Subtype.ext <| funext fun a => by
          by_cases h : (a : ℕ) < g
          · simp [h]
          · simp only [dif_neg h]
            exact ((hM x.1).1 x.2 a (not_lt.1 h)).symm
        right_inv := fun y => funext fun i => by simp [i.2] }
    rw [e.finrank_eq, Module.finrank_fin_fun]

/-! ### The vanishing block -/

/-- **A metabolizer is half of a basis.**  A knot is algebraically slice exactly when it has a
Seifert matrix of size `2 g` whose upper left `g × g` block vanishes. -/
theorem isAlgebraicallySlice_iff_exists_block :
    IsAlgebraicallySlice K ↔ ∃ (g : ℕ) (S : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ),
      IsSphereSeifertMatrix K S ∧
        ∀ i j : Fin (2 * g), (i : ℕ) < g → (j : ℕ) < g → S i j = 0 := by
  constructor
  · rintro ⟨g, S, hS, M, N, hMN, hM, hzero⟩
    have hN : Module.finrank ℤ N = g := by
      have h := (Submodule.prodEquivOfIsCompl M N hMN).finrank_eq
      rw [Module.finrank_prod, Module.finrank_fin_fun] at h
      omega
    let e : Fin g ⊕ Fin g ≃ Fin (2 * g) := finSumFinEquiv.trans (finCongr (two_mul g).symm)
    let b : Module.Basis (Fin (2 * g)) ℤ (Fin (2 * g) → ℤ) :=
      (((Module.finBasisOfFinrankEq ℤ M hM).prod (Module.finBasisOfFinrankEq ℤ N hN)).map
        (Submodule.prodEquivOfIsCompl M N hMN)).reindex e
    have hb : ∀ i : Fin (2 * g), (i : ℕ) < g → b i ∈ M := by
      intro i hi
      have hei : e.symm i = Sum.inl ⟨i, hi⟩ := by
        rw [Equiv.symm_apply_eq]
        ext
        simp [e]
      simp [b, hei]
    let P : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ := Matrix.of fun a i => b i a
    have hP : IsUnit P.det := by
      have hPeq : P = (Pi.basisFun ℤ (Fin (2 * g))).toMatrix b := by
        ext a i
        simp [P, Module.Basis.toMatrix_apply]
      rw [hPeq]
      let := (Pi.basisFun ℤ (Fin (2 * g))).invertibleToMatrix b
      exact Matrix.isUnit_det_of_invertible _
    refine ⟨g, P.transpose * S * P, hS.congr hP, fun i j hi hj => ?_⟩
    have h := hzero _ (hb i hi) _ (hb j hj)
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Eq.trans ?_ h
    simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, P]
  · rintro ⟨g, S, hS, hzero⟩
    obtain ⟨M, N, hMN, hM, hmem⟩ := exists_isCompl_coordinates g
    refine ⟨g, S, hS, M, N, hMN, hM, fun x hx y hy => ?_⟩
    rw [hmem] at hx hy
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases lt_or_ge (i : ℕ) g with hi | hi
    · rcases lt_or_ge (j : ℕ) g with hj | hj
      · simp [hzero i j hi hj]
      · simp [hy j hj]
    · simp [hx i hi]

/-- A symmetric form of rank `2 g` that vanishes on the first `g` basis vectors has determinant
a square up to sign. -/
theorem exists_natAbs_det_eq_sq_of_block {g : ℕ} (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ)
    (hsym : A.transpose = A)
    (h : ∀ i j : Fin (2 * g), (i : ℕ) < g → (j : ℕ) < g → A i j = 0) :
    ∃ d : ℕ, A.det.natAbs = d ^ 2 := by
  let e : Fin g ⊕ Fin g ≃ Fin (2 * g) := finSumFinEquiv.trans (finCongr (two_mul g).symm)
  set B := A.submatrix e e with hB
  have h11 : B.toBlocks₁₁ = 0 := by
    ext i j
    exact h _ _ (by simp [e]) (by simp [e])
  have h21 : B.toBlocks₂₁ = B.toBlocks₁₂.transpose := by
    ext i j
    exact (congrFun₂ hsym (e (Sum.inr i)) (e (Sum.inl j))).symm
  have hdet : A.det = B.det := (Matrix.det_submatrix_equiv_self e A).symm
  have hmul : B * Matrix.fromBlocks 0 1 1 0 =
      Matrix.fromBlocks B.toBlocks₁₂ 0 B.toBlocks₂₂ B.toBlocks₁₂.transpose := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks B, h11, h21]
    rw [Matrix.fromBlocks_multiply]
    simp
  have hswap : ((Matrix.fromBlocks 0 1 1 0 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).det).natAbs
      = 1 := by
    refine Int.natAbs_eq_iff.2 ?_
    refine Int.isUnit_iff.1 (IsUnit.of_mul_eq_one (Matrix.fromBlocks 0 1 1 0 :
      Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).det ?_)
    rw [← Matrix.det_mul, Matrix.fromBlocks_multiply]
    simp
  have key := congrArg (fun C => (Matrix.det C).natAbs) hmul
  simp only [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_transpose,
    Int.natAbs_mul, hswap, mul_one] at key
  exact ⟨B.toBlocks₁₂.det.natAbs, by rw [hdet, key, sq]⟩

/-- Some Seifert matrix of an algebraically slice knot has a square determinant
`|det (S + Sᵀ)|`. -/
theorem IsAlgebraicallySlice.exists_square_determinant (h : IsAlgebraicallySlice K) :
    ∃ (r : ℕ) (S : Matrix (Fin r) (Fin r) ℤ) (d : ℕ),
      IsSphereSeifertMatrix K S ∧ (S + S.transpose).det.natAbs = d ^ 2 := by
  obtain ⟨g, S, hS, hz⟩ := isAlgebraicallySlice_iff_exists_block.1 h
  obtain ⟨d, hd⟩ := exists_natAbs_det_eq_sq_of_block (S + S.transpose)
    (by rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm])
    (fun i j hi hj => by simp [hz i j hi hj, hz j i hj hi])
  exact ⟨_, S, d, hS, hd⟩

/-! ### Examples -/

/-- The unknot is algebraically slice, through the empty Seifert matrix of its disc. -/
theorem isAlgebraicallySlice_unknot : IsAlgebraicallySlice unknot.toSphere :=
  isAlgebraicallySlice_iff_exists_block.2
    ⟨0, 0, isSphereSeifertMatrix_unknot _, fun i => i.elim0⟩

/-- On the torus with one hole bounded by the unknot the longitude spans a metabolizer: the
Seifert matrix with rows `0, 0` and `-1, 0` has a vanishing upper left entry. -/
theorem exists_block_unknot_genus_one :
    ∃ S : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℤ, IsSphereSeifertMatrix unknot.toSphere S ∧
      ∀ i j : Fin (2 * 1), (i : ℕ) < 1 → (j : ℕ) < 1 → S i j = 0 :=
  ⟨!![0, 0; -1, 0], isSphereSeifertMatrix_unknot_genus_one.1, fun i j hi hj => by
    fin_cases i <;> fin_cases j <;> simp at hi hj ⊢⟩

/-- Being algebraically slice is invariant under isotopy. -/
theorem IsAlgebraicallySlice.of_isotopic (h : IsAlgebraicallySlice K) (hi : K.IsotopicB K') :
    IsAlgebraicallySlice K' := by
  obtain ⟨g, S, hS, hM⟩ := h
  exact ⟨g, S, hS.of_isotopic hi, hM⟩

/-- The great circle through the pole, an unknot, is algebraically slice. -/
theorem isAlgebraicallySlice_poleCircle : IsAlgebraicallySlice Link.poleCircle :=
  isAlgebraicallySlice_unknot.of_isotopic Link.poleCircle_isotopic_unknot_toSphere.symm

/-- Being algebraically slice does not depend on the direction of the knot. -/
theorem IsAlgebraicallySlice.reverse (h : IsAlgebraicallySlice K) :
    IsAlgebraicallySlice K.reverse := by
  obtain ⟨g, S, hS, hz⟩ := isAlgebraicallySlice_iff_exists_block.1 h
  exact isAlgebraicallySlice_iff_exists_block.2
    ⟨g, S.transpose, hS.transpose_reverse, fun i j hi hj => hz j i hj hi⟩

/-- **The trefoil is not algebraically slice**: all its Seifert matrices `S` have
`|det (S + Sᵀ)| = 3`, which is not a square. -/
theorem not_isAlgebraicallySlice_leftTrefoil : ¬ IsAlgebraicallySlice leftTrefoil.toSphere := by
  intro h
  obtain ⟨r, S, d, hS, hd⟩ := h.exists_square_determinant
  have h3 : IsDeterminant.seifertMatrixDeterminant S = 3 :=
    DeterminantSanity.seifertMatrixDeterminant_eq_three_of_det_seifert S hS.det_seifert_leftTrefoil.1
  rw [IsDeterminant.seifertMatrixDeterminant, hd] at h3
  rcases Nat.lt_or_ge d 2 with hd2 | hd2
  · interval_cases d <;> simp at h3
  · nlinarith

/-! ### Genus one and knotted examples -/

/-- A knot with a Seifert matrix of genus one with a vanishing upper left entry, such as
`0, 2; 1, 3`, is algebraically slice. -/
theorem isAlgebraicallySlice_of_genus_one {a b c : ℤ}
    (hS : IsSphereSeifertMatrix K !![0, a; b, c]) : IsAlgebraicallySlice K :=
  isAlgebraicallySlice_iff_exists_block.2 ⟨1, !![0, a; b, c], hS, fun i j hi hj => by
    fin_cases i <;> fin_cases j <;> simp at hi hj ⊢⟩

/-- A knot with the Seifert matrix `-1, 1; 0, k (k + 1)`, as the twist knot with that many twists,
is algebraically slice: the vector `(k + 1, 1)` spans a metabolizer. -/
theorem isAlgebraicallySlice_of_twistMatrix {k : ℤ}
    (hS : IsSphereSeifertMatrix K !![-1, 1; 0, k * (k + 1)]) : IsAlgebraicallySlice K := by
  refine isAlgebraicallySlice_of_genus_one (a := -k - 1) (b := -k) (c := -1)
    (K := K) ?_
  have hP : IsUnit (!![k + 1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).det := by
    simp [Matrix.det_fin_two]
  convert hS.congr hP using 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- A knot with a Seifert matrix `S` such that `det (t^(1/2) S - t^(-1/2) Sᵀ) = 1` is
algebraically slice, whatever the genus. -/
theorem isAlgebraicallySlice_of_det_eq_one {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSphereSeifertMatrix K S)
    (h : ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • S.map LaurentPolynomial.C -
      (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) • S.transpose.map LaurentPolynomial.C).det =
        1) : IsAlgebraicallySlice K := by
  obtain ⟨hr, P, hP, hPS⟩ := Matrix.exists_metaboliser_of_laurent_det_eq_one S h
  obtain ⟨g, rfl⟩ : ∃ g, r = 2 * g := ⟨r / 2, (Nat.two_mul_div_two_of_even hr).symm⟩
  exact ⟨g, S, hS, Matrix.exists_isCompl_finrank_eq_of_even_block_eq_zero S P hP hPS⟩

/-- **A knotted example.**  Some algebraically slice knot is neither slice nor isotopic to the
unknot. -/
theorem exists_isAlgebraicallySlice_not_isotopic_unknot :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsAlgebraicallySlice K ∧ ¬ IsSlice K ∧ ¬ K.IsotopicB unknot.toSphere := by
  obtain ⟨L, g, S, D, o, hS, hM, hD, hs⟩ := exists_metabolic_rasmussenS_ne_zero
  exact ⟨L.toSphere, ⟨g, S, hS.isSphereSeifertMatrix one_pos, hM⟩,
    fun h => hs (h.rasmussenS_eq_zero hD),
    fun h => hs ((isSlice_of_isotopic_unknot h).rasmussenS_eq_zero hD)⟩

end Knot
