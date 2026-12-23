/-
The finite pieces of a cube model modulo one variable and their matrices.
-/
import Canon.Lemmas.Dowlin.FilteredRank
import Canon.Lemmas.Dowlin.ModelCube
import Mathlib.Algebra.MvPolynomial.Division

/-!
# The pieces of a cube model modulo a variable

Modulo the variable `X i` the generators `U^m x` of a cube model of one degree are finitely many.
A chain on them lifts to a vector of polynomials, and the coefficients of a vector at them are
read off; the matrix of the model in these bases respects the heights of the states, and its parts
of height `0` and `1` come from the blocks within a state and along the edges.

## Main declarations

* `Dowlin.CubeModel.Gen`, `Dowlin.CubeModel.lift`, `Dowlin.CubeModel.read`.
* `Dowlin.CubeModel.pieceMatrix`, `Dowlin.CubeModel.levelMatrix`.
-/

open MvPolynomial Finset Function Matrix

namespace Dowlin.CubeModel

variable {D : Diagram.PD} {ι σ : Type} [Fintype ι] [Fintype σ] (M : CubeModel D ι σ) (i : ι)

/-- The generators of degree `a` free of the variable `i`. -/
abbrev Gen (a : ℤ) : Type :=
  {p : σ × (ι → ℕ) // p.2 i = 0 ∧ M.pieceDegree p = a}

/-- In one degree the generators are finitely many. -/
theorem finite_gen (a : ℤ) : Finite (M.Gen i a) := by
  classical
  let N := (univ.sup fun x => (M.degree x - a).toNat) + 1
  refine Finite.of_injective (β := σ × (ι → Fin N))
    (fun p => (p.1.1, fun j => ⟨p.1.2 j, ?_⟩)) fun p q h => ?_
  · have h1 : (M.degree p.1.1 - a).toNat ≤ univ.sup fun x => (M.degree x - a).toNat :=
      le_sup (f := fun x => (M.degree x - a).toNat) (mem_univ p.1.1)
    have h2 : (p.1.2 j : ℤ) ≤ ∑ k, (p.1.2 k : ℤ) :=
      single_le_sum (f := fun k => (p.1.2 k : ℤ)) (fun k _ => Int.natCast_nonneg _) (mem_univ j)
    have h3 : M.degree p.1.1 - ∑ k, (p.1.2 k : ℤ) = a := p.2.2
    have h4 := Int.self_le_toNat (M.degree p.1.1 - a)
    omega
  · rw [Prod.mk.injEq] at h
    exact Subtype.ext (Prod.ext h.1 (funext fun j => congrArg Fin.val (congrFun h.2 j)))

noncomputable instance (a : ℤ) : Fintype (M.Gen i a) :=
  @Fintype.ofFinite _ (M.finite_gen i a)

/-- The height of the state over a generator. -/
def genHeight {a : ℤ} (p : M.Gen i a) : ℕ :=
  (univ.filter fun c => M.vertex p.1.1 c = true).card

/-- The vector of polynomials of a chain. -/
noncomputable def lift (a : ℤ) : (M.Gen i a → ℚ) →ₗ[ℚ] (σ → MvPolynomial ι ℚ) :=
  haveI := Classical.decEq σ
  ∑ p : M.Gen i a, LinearMap.single ℚ (fun _ : σ => MvPolynomial ι ℚ) p.1.1 ∘ₗ
    monomial (Finsupp.equivFunOnFinite.symm p.1.2) ∘ₗ LinearMap.proj p

/-- The coefficients of a vector of polynomials at the generators. -/
noncomputable def read (a : ℤ) : (σ → MvPolynomial ι ℚ) →ₗ[ℚ] (M.Gen i a → ℚ) :=
  LinearMap.pi fun p => lcoeff ℚ (Finsupp.equivFunOnFinite.symm p.1.2) ∘ₗ LinearMap.proj p.1.1

/-- The value of `read`. -/
theorem read_apply {a : ℤ} (v : σ → MvPolynomial ι ℚ) (p : M.Gen i a) :
    M.read i a v p = coeff (Finsupp.equivFunOnFinite.symm p.1.2) (v p.1.1) := rfl

/-- The vector is homogeneous of degree `a`. -/
def IsIn (a : ℤ) (v : σ → MvPolynomial ι ℚ) : Prop :=
  ∀ y e, coeff e (v y) ≠ 0 → M.degree y - ∑ j, (e j : ℤ) = a

/-- The vector is a multiple of the variable `i`. -/
def Killed (v : σ → MvPolynomial ι ℚ) : Prop :=
  ∀ y, X i ∣ v y

omit [Fintype ι] in
/-- Divisibility by a variable, in coefficients. -/
theorem X_dvd_iff_coeff {P : MvPolynomial ι ℚ} : X i ∣ P ↔ ∀ e, e i = 0 → coeff e P = 0 := by
  classical
  constructor
  · rintro ⟨Q, rfl⟩ e he
    rw [coeff_X_mul', if_neg (by simpa [Finsupp.mem_support_iff] using he)]
  · intro h
    rw [X_dvd_iff_modMonomial_eq_zero]
    refine MvPolynomial.ext _ _ fun e => ?_
    by_cases he : Finsupp.single i 1 ≤ e
    · rw [coeff_modMonomial_of_le _ he, coeff_zero]
    · rw [coeff_modMonomial_of_not_le _ he, coeff_zero]
      exact h e (by_contra fun h0 => he (by rw [Finsupp.single_le_iff]; omega))

/-- A multiple of the variable reads zero. -/
theorem read_eq_zero_of_killed {a : ℤ} {v : σ → MvPolynomial ι ℚ} (hv : Killed i v) :
    M.read i a v = 0 :=
  funext fun p => (X_dvd_iff_coeff i).1 (hv p.1.1) _ p.2.1

/-- A homogeneous vector that reads zero is a multiple of the variable. -/
theorem killed_of_read_eq_zero {a : ℤ} {v : σ → MvPolynomial ι ℚ} (hv : M.IsIn a v)
    (h : M.read i a v = 0) : Killed i v := fun y => (X_dvd_iff_coeff i).2 fun e he => by
  by_contra h0
  have := congrFun h ⟨(y, ⇑e), he, hv y e h0⟩
  rw [read_apply, Finsupp.equivFunOnFinite_symm_coe] at this
  exact h0 this

/-- The coefficients of a lift. -/
theorem coeff_lift {a : ℤ} (x : M.Gen i a → ℚ) (y : σ) (e : ι →₀ ℕ) :
    coeff e (M.lift i a x y) =
      if h : e i = 0 ∧ M.pieceDegree (y, ⇑e) = a then x ⟨(y, ⇑e), h⟩ else 0 := by
  classical
  simp only [lift, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    Finset.sum_apply, coeff_sum, LinearMap.single_apply]
  split_ifs with h
  · rw [Fintype.sum_eq_single (⟨(y, ⇑e), h⟩ : M.Gen i a) fun p hp => ?_]
    · rw [Pi.single_eq_same, coeff_monomial, if_pos (Finsupp.equivFunOnFinite_symm_coe e)]
    · by_cases hy : p.1.1 = y
      · rw [hy, Pi.single_eq_same, coeff_monomial, if_neg fun he => hp (Subtype.ext (Prod.ext hy
          (show p.1.2 = ⇑e from funext fun j => by rw [← he]; rfl)))]
      · rw [Pi.single_eq_of_ne (Ne.symm hy), coeff_zero]
  · refine sum_eq_zero fun p _ => ?_
    by_cases hy : p.1.1 = y
    · rw [hy, Pi.single_eq_same, coeff_monomial, if_neg fun he => h ?_]
      subst he hy
      exact ⟨by simpa using p.2.1, by simpa using p.2.2⟩
    · rw [Pi.single_eq_of_ne (Ne.symm hy), coeff_zero]

/-- A lift is homogeneous. -/
theorem isIn_lift {a : ℤ} (x : M.Gen i a → ℚ) : M.IsIn a (M.lift i a x) := fun y e he => by
  rw [coeff_lift] at he
  split_ifs at he with h
  · exact h.2
  · exact absurd rfl he

/-- Reading a lift gives the chain back. -/
theorem read_lift {a : ℤ} (x : M.Gen i a → ℚ) : M.read i a (M.lift i a x) = x := funext fun p => by
  rw [read_apply, coeff_lift, dif_pos ⟨by simpa using p.2.1, by simpa using p.2.2⟩]
  congr 1

/-- A homogeneous vector differs from the lift of its reading by a multiple of the variable. -/
theorem killed_sub_lift_read {a : ℤ} {v : σ → MvPolynomial ι ℚ} (hv : M.IsIn a v) :
    Killed i (v - M.lift i a (M.read i a v)) :=
  M.killed_of_read_eq_zero i (a := a)
    (fun y e he => by
      by_cases h : coeff e (v y) = 0
      · refine M.isIn_lift i (M.read i a v) y e fun h' => he ?_
        rw [Pi.sub_apply, coeff_sub, h, h', sub_zero]
      · exact hv y e h)
    (by rw [map_sub, read_lift, sub_self])

/-- A shift carries degree `a` to `a - 1`. -/
theorem isIn_vecMul {N : Matrix σ σ (MvPolynomial ι ℚ)}
    (hN : IsShift M.degree M.degree (-1) N) {a b : ℤ} (h : b + 1 = a)
    {v : σ → MvPolynomial ι ℚ} (hv : M.IsIn a v) : M.IsIn b (v ᵥ* N) := fun y e he => by
  classical
  rw [show (v ᵥ* N) y = ∑ x, v x * N x y from rfl, coeff_sum] at he
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero he
  rw [coeff_mul] at hx
  obtain ⟨⟨e₁, e₂⟩, hee, h'⟩ := exists_ne_zero_of_sum_ne_zero hx
  have h1 := hv x e₁ (left_ne_zero_of_mul h')
  have h2 := hN x y e₂ (right_ne_zero_of_mul h')
  have : (∑ j, (e j : ℤ)) = ∑ j, (e₁ j : ℤ) + ∑ j, (e₂ j : ℤ) := by
    rw [← sum_add_distrib, ← Finset.mem_antidiagonal.1 hee]
    simp
  omega

omit [Fintype ι] in
/-- Multiples of the variable go to multiples. -/
theorem killed_vecMul (N : Matrix σ σ (MvPolynomial ι ℚ)) {v : σ → MvPolynomial ι ℚ}
    (hv : Killed i v) : Killed i (v ᵥ* N) := fun _ =>
  dvd_sum fun x _ => (hv x).mul_right _

/-- Before a matrix is read, a homogeneous vector may be replaced by the lift of its reading. -/
theorem read_lift_read_vecMul (N : Matrix σ σ (MvPolynomial ι ℚ)) {a b : ℤ}
    {v : σ → MvPolynomial ι ℚ} (hv : M.IsIn a v) :
    M.read i b (M.lift i a (M.read i a v) ᵥ* N) = M.read i b (v ᵥ* N) := by
  symm
  rw [← sub_eq_zero, ← map_sub, ← Matrix.sub_vecMul]
  exact M.read_eq_zero_of_killed i (killed_vecMul i N (M.killed_sub_lift_read i hv))

/-- The entries of the matrix that raise the height by `r`. -/
noncomputable def levelMatrix (r : ℕ) : Matrix σ σ (MvPolynomial ι ℚ) :=
  Matrix.of fun x y => if (univ.filter fun c => M.vertex y c = true).card =
    (univ.filter fun c => M.vertex x c = true).card + r then M.matrix x y else 0

/-- A level lowers the degree by one. -/
theorem isShift_levelMatrix (r : ℕ) : IsShift M.degree M.degree (-1) (M.levelMatrix r) :=
  fun x y e he => by
    rw [levelMatrix, Matrix.of_apply] at he
    split_ifs at he
    · exact M.isShift x y e he
    · simp at he

/-- The matrix of `N` between the generators of two degrees. -/
noncomputable def readMatrix (N : Matrix σ σ (MvPolynomial ι ℚ)) (a b : ℤ) :
    Matrix (M.Gen i a) (M.Gen i b) ℚ :=
  Matrix.of fun p q => coeff (Finsupp.equivFunOnFinite.symm q.1.2)
    (monomial (Finsupp.equivFunOnFinite.symm p.1.2) 1 * N p.1.1 q.1.1)

/-- The matrix of the model between the generators of two degrees. -/
noncomputable def pieceMatrix (a b : ℤ) : Matrix (M.Gen i a) (M.Gen i b) ℚ :=
  M.readMatrix i M.matrix a b

/-- The matrix between two degrees acts as reading the image of the lift. -/
theorem vecMul_readMatrix (N : Matrix σ σ (MvPolynomial ι ℚ)) {a b : ℤ} (x : M.Gen i a → ℚ) :
    x ᵥ* M.readMatrix i N a b = M.read i b (M.lift i a x ᵥ* N) := by
  classical
  funext q
  rw [read_apply, show (M.lift i a x ᵥ* N) q.1.1 = ∑ y, M.lift i a x y * N y q.1.1 from rfl]
  simp only [lift, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    Finset.sum_apply, sum_mul, coeff_sum, LinearMap.single_apply]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_eq_single p.1.1 fun y hy => by rw [Pi.single_eq_of_ne hy, zero_mul, coeff_zero],
    Pi.single_eq_same]
  show x p * coeff _ _ = _
  rw [← smul_eq_mul, ← coeff_smul, ← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]

/-- The part of level `r` of the matrix is the matrix of the level. -/
theorem heightPart_pieceMatrix (r : ℕ) (a b : ℤ) :
    heightPart (M.genHeight i) (M.genHeight i) r (M.pieceMatrix i a b) =
      M.readMatrix i (M.levelMatrix r) a b := by
  ext p q
  rw [heightPart_apply, readMatrix, pieceMatrix, readMatrix, levelMatrix, Matrix.of_apply,
    Matrix.of_apply, Matrix.of_apply]
  unfold genHeight
  split_ifs
  · rfl
  · rw [mul_zero, coeff_zero]

/-- The matrices of consecutive degrees compose to zero. -/
theorem pieceMatrix_mul_pieceMatrix {a b c : ℤ} (h : b + 1 = a) :
    M.pieceMatrix i a b * M.pieceMatrix i b c = 0 := by
  refine Matrix.ext_iff_vecMul.2 fun x => ?_
  rw [← Matrix.vecMul_vecMul, pieceMatrix, pieceMatrix, vecMul_readMatrix, vecMul_readMatrix,
    read_lift_read_vecMul M i _ (M.isIn_vecMul M.isShift h (M.isIn_lift i x)),
    Matrix.vecMul_vecMul, M.matrix_mul_self, Matrix.vecMul_zero, map_zero, Matrix.vecMul_zero]

/-- The matrix does not lower the height. -/
theorem genHeight_le {a b : ℤ} (p : M.Gen i a) (q : M.Gen i b)
    (h : M.pieceMatrix i a b p q ≠ 0) : M.genHeight i p ≤ M.genHeight i q := by
  refine card_le_card fun c hc => ?_
  rw [mem_filter] at hc ⊢
  refine ⟨hc.1, M.vertex_le _ _ (fun h0 => h ?_) c hc.2⟩
  rw [pieceMatrix, readMatrix, Matrix.of_apply, h0, mul_zero, coeff_zero]

end Dowlin.CubeModel
