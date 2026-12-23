/-
Homotopy equivalences of matrices of polynomials and the homology of their pieces.
-/
import Canon.Lemmas.Dowlin.PolyOp
import Canon.Lemmas.Homology.QuasiIsoPieces
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Pieces of homology along homotopy equivalences of polynomial matrices

A matrix of polynomials in variables of degree `-1` acts on monomial generators and, if it is a
shift of the gradings, preserves the pieces `MonomialGenerators.piece`.  A pair of matrices that
commute with two such matrices and are inverse to each other up to homotopies therefore gives, in
every degree and modulo every set of variables, isomorphic homology; a contractible diagonal
block of a block triangular matrix can be left out.

## Main results

* `MvPolynomial.nonempty_pieceHomology_equiv_of_homotopy`.
* `MvPolynomial.nonempty_pieceHomology_equiv_left`,
  `MvPolynomial.nonempty_pieceHomology_equiv_right`: a contractible block.
* `MvPolynomial.nonempty_pieceHomology_reindex`.
-/

open Finset MonomialGenerators SubquotientHomology

namespace SubquotientHomology

variable {k : Type*} [Ring k] {C C' : Type*} [AddCommGroup C] [Module k C]
  [AddCommGroup C'] [Module k C']

/-- Linear maps that commute with the endomorphisms, respect the submodules and are inverse to
each other up to homotopies induce isomorphic subquotient homology. -/
theorem nonempty_homologyIn_equiv_of_homotopy {d : C →ₗ[k] C} {d' : C' →ₗ[k] C'}
    {φ : C →ₗ[k] C'} {ψ : C' →ₗ[k] C} {h : C →ₗ[k] C} {h' : C' →ₗ[k] C'}
    {A B : Submodule k C} {A' B' : Submodule k C'}
    (hφA : ∀ c ∈ A, φ c ∈ A') (hφB : ∀ b ∈ B, φ b ∈ B') (hψA : ∀ c ∈ A', ψ c ∈ A)
    (hψB : ∀ b ∈ B', ψ b ∈ B) (hh : ∀ c ∈ A, h c ∈ B) (hh' : ∀ c ∈ A', h' c ∈ B')
    (hφ : d' ∘ₗ φ = φ ∘ₗ d) (hψ : d ∘ₗ ψ = ψ ∘ₗ d')
    (h₁ : ∀ c, ψ (φ c) - c = d (h c) + h (d c))
    (h₂ : ∀ c, φ (ψ c) - c = d' (h' c) + h' (d' c)) :
    Nonempty (homologyIn d A B ≃ₗ[k] homologyIn d' A' B') := by
  have hφ' : ∀ c, φ (d c) = (1 : k) • d' (φ c) := fun c => by
    rw [one_smul]
    exact (LinearMap.congr_fun hφ c).symm
  refine nonempty_homologyIn_linearEquiv d d' φ A B A' B' isUnit_one hφA hφB
    (fun c _ => hφ' c) (fun c _ => hφ' c) ?_ ?_
  · rintro c hc hdc ⟨b', hb', hbc⟩
    refine ⟨ψ b' - h c, B.sub_mem (hψB b' hb') (hh c hc), ?_⟩
    have h1 := h₁ c
    rw [hdc, map_zero, add_zero, ← hbc, ← LinearMap.comp_apply ψ, ← hψ] at h1
    rw [map_sub, ← h1, LinearMap.comp_apply, sub_sub_cancel]
  · intro c' hc' hdc'
    refine ⟨ψ c', hψA c' hc', ?_, -h' c', B'.neg_mem (hh' c' hc'), ?_⟩
    · rw [← LinearMap.comp_apply d, hψ, LinearMap.comp_apply, hdc', map_zero]
    · rw [map_neg, neg_eq_iff_eq_neg, neg_sub, h₂, hdc', map_zero, add_zero]

end SubquotientHomology

namespace MvPolynomial

variable {k : Type*} [CommRing k] {ι σ τ : Type*}

/-- `polyOp` commutes with differences. -/
theorem polyOp_sub [Fintype τ] (M N : Matrix σ τ (MvPolynomial ι k)) :
    polyOp (M - N) = polyOp M - polyOp N := by
  rw [show M - N = M + -N from sub_eq_add_neg M N, polyOp_add, polyOp_neg]
  exact (sub_eq_add_neg (polyOp M) (polyOp N)).symm

section Shift

variable [Fintype ι] {g : σ → ℤ} {g' : τ → ℤ} {δ : ℤ}

/-- The opposite of a shift is a shift. -/
theorem IsShift.neg {M : Matrix σ τ (MvPolynomial ι k)} (hM : IsShift g g' δ M) :
    IsShift g g' δ (-M) := fun x y e h => hM x y e fun h0 => h (by
  rw [Matrix.neg_apply, coeff_neg, h0, neg_zero])

/-- The identity is a shift by zero. -/
theorem isShift_one [DecidableEq σ] :
    IsShift g g 0 (1 : Matrix σ σ (MvPolynomial ι k)) := fun x y e h => by
  classical
  rw [Matrix.one_apply] at h
  split_ifs at h with hxy
  · rw [← C_1, coeff_C] at h
    split_ifs at h with he
    · subst hxy he
      simp
    · exact absurd rfl h
  · exact absurd (coeff_zero e) h

variable [DecidableEq ι]

/-- A shift acts on the pieces modulo a set of variables, after killing them in its entries. -/
theorem polyOp_map_killHom_mem_piece [Fintype σ] [Fintype τ]
    {M : Matrix σ τ (MvPolynomial ι k)} (hM : IsShift g g' δ M) (Z : Finset ι) {a b : ℤ}
    (hb : a + δ = b) {c : (σ × (ι → ℕ)) →₀ k}
    (hc : c ∈ piece k (fun p : σ × (ι → ℕ) => g p.1 - ∑ i, (p.2 i : ℤ)) Z a) :
    polyOp (M.map (MvPolynomial.killHom Z)) c ∈
      piece k (fun p : τ × (ι → ℕ) => g' p.1 - ∑ i, (p.2 i : ℤ)) Z b := by
  subst hb
  refine polyOp_mem_piece (hM.killHom Z) Z ?_ a hc
  ext x y
  simp [killHom_killHom]

end Shift

variable [Fintype ι] [DecidableEq ι] [Fintype σ] [Fintype τ]

/-- **Homotopy equivalent matrices have isomorphic homology** in every degree and modulo every
set of variables. -/
theorem nonempty_pieceHomology_equiv_of_homotopy [DecidableEq σ] [DecidableEq τ]
    {g : σ → ℤ} {g' : τ → ℤ} {δ : ℤ} {M H : Matrix σ σ (MvPolynomial ι k)}
    {N H' : Matrix τ τ (MvPolynomial ι k)} {P : Matrix σ τ (MvPolynomial ι k)}
    {Q : Matrix τ σ (MvPolynomial ι k)} (hP : IsShift g g' 0 P) (hQ : IsShift g' g 0 Q)
    (hH : IsShift g g (-δ) H) (hH' : IsShift g' g' (-δ) H')
    (hMP : M * P = P * N) (hQM : Q * M = N * Q)
    (h₁ : P * Q - 1 = M * H + H * M) (h₂ : Q * P - 1 = N * H' + H' * N)
    (Z : Finset ι) (a : ℤ) :
    Nonempty
      (pieceHomology (polyOp (M.map (killHom Z))) (fun p => g p.1 - ∑ i, (p.2 i : ℤ)) δ Z a ≃ₗ[k]
        pieceHomology (polyOp (N.map (killHom Z))) (fun p => g' p.1 - ∑ i, (p.2 i : ℤ)) δ Z a) := by
  have e₁ : (M * P).map (killHom Z) = (P * N).map (killHom Z) := by rw [hMP]
  have e₂ : (Q * M).map (killHom Z) = (N * Q).map (killHom Z) := by rw [hQM]
  have e₃ := congrArg (fun A : Matrix σ σ (MvPolynomial ι k) => polyOp (A.map (killHom Z))) h₁
  have e₄ := congrArg (fun A : Matrix τ τ (MvPolynomial ι k) => polyOp (A.map (killHom Z))) h₂
  simp only [Matrix.map_mul, Matrix.map_sub _ (map_sub _), Matrix.map_add _ (map_add _),
    Matrix.map_one _ (map_zero _) (map_one _), polyOp_sub, polyOp_add, polyOp_mul, polyOp_one]
    at e₁ e₂ e₃ e₄
  refine nonempty_homologyIn_equiv_of_homotopy (φ := polyOp (P.map (killHom Z)))
    (ψ := polyOp (Q.map (killHom Z))) (h := polyOp (H.map (killHom Z)))
    (h' := polyOp (H'.map (killHom Z))) (fun c hc => ?_) (fun c hc => ?_) (fun c hc => ?_)
    (fun c hc => ?_) (fun c hc => ?_) (fun c hc => ?_) ?_ ?_ (fun c => ?_) (fun c => ?_)
  · exact polyOp_map_killHom_mem_piece hP Z (add_zero a) hc
  · exact polyOp_map_killHom_mem_piece hP Z (add_zero _) hc
  · exact polyOp_map_killHom_mem_piece hQ Z (add_zero a) hc
  · exact polyOp_map_killHom_mem_piece hQ Z (add_zero _) hc
  · exact polyOp_map_killHom_mem_piece hH Z (sub_eq_add_neg a δ).symm hc
  · exact polyOp_map_killHom_mem_piece hH' Z (sub_eq_add_neg a δ).symm hc
  · rw [← polyOp_mul, ← polyOp_mul, ← Matrix.map_mul, ← Matrix.map_mul, hMP]
  · rw [← polyOp_mul, ← polyOp_mul, ← Matrix.map_mul, ← Matrix.map_mul, hQM]
  · simpa [add_comm] using LinearMap.congr_fun e₃ c
  · simpa [add_comm] using LinearMap.congr_fun e₄ c

/-- Renaming the generators changes no homology. -/
theorem nonempty_pieceHomology_reindex [DecidableEq σ] [DecidableEq τ] (e : σ ≃ τ) (g : σ → ℤ)
    (δ : ℤ) (M : Matrix σ σ (MvPolynomial ι k)) (Z : Finset ι) (a : ℤ) :
    Nonempty
      (pieceHomology (polyOp (M.map (killHom Z))) (fun p => g p.1 - ∑ i, (p.2 i : ℤ)) δ Z a ≃ₗ[k]
        pieceHomology (polyOp ((Matrix.reindex e e M).map (killHom Z)))
          (fun p => g (e.symm p.1) - ∑ i, (p.2 i : ℤ)) δ Z a) := by
  refine nonempty_pieceHomology_equiv_of_homotopy
    (P := (1 : Matrix σ σ (MvPolynomial ι k)).submatrix id e.symm)
    (Q := (1 : Matrix σ σ (MvPolynomial ι k)).submatrix e.symm id) (H := 0) (H' := 0)
    (fun x y d h => isShift_one (g := g) x (e.symm y) d h)
    (fun x y d h => isShift_one (g := g) (e.symm x) y d h)
    (fun _ _ _ h => absurd (coeff_zero _) h) (fun _ _ _ h => absurd (coeff_zero _) h)
    ?_ ?_ ?_ ?_ Z a
  · rw [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.one_mul]
    exact Matrix.mul_submatrix_one (Equiv.refl σ) e.symm M
  · rw [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.mul_one]
    exact Matrix.one_submatrix_mul e.symm (Equiv.refl σ) M
  · rw [Matrix.submatrix_mul_equiv, Matrix.one_mul]
    simp
  · rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul]
    simp

variable [DecidableEq σ] [DecidableEq τ] {g : σ → ℤ} {g' : τ → ℤ}

/-- A contractible second block of a block triangular matrix can be left out. -/
theorem nonempty_pieceHomology_equiv_left {δ : ℤ} {A : Matrix σ σ (MvPolynomial ι k)}
    {B : Matrix τ τ (MvPolynomial ι k)} {F : Matrix σ τ (MvPolynomial ι k)}
    {h : Matrix τ τ (MvPolynomial ι k)}
    (hsq : Matrix.fromBlocks A F 0 B * Matrix.fromBlocks A F 0 B = 0)
    (hD : IsShift (Sum.elim g g') (Sum.elim g g') δ (Matrix.fromBlocks A F 0 B))
    (hh : IsShift g' g' (-δ) h) (hc : B * h + h * B = 1) (Z : Finset ι) (a : ℤ) :
    Nonempty
      (pieceHomology (polyOp ((Matrix.fromBlocks A F 0 B).map (killHom Z)))
          (fun p => Sum.elim g g' p.1 - ∑ i, (p.2 i : ℤ)) δ Z a ≃ₗ[k]
        pieceHomology (polyOp (A.map (killHom Z))) (fun p => g p.1 - ∑ i, (p.2 i : ℤ)) δ Z a) := by
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_zero, Matrix.fromBlocks_inj] at hsq
  simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero] at hsq
  have hF : IsShift g g' δ F := fun x y e he => hD (Sum.inl x) (Sum.inr y) e he
  have hx : IsShift g g' (δ + -δ) (F * h) := hF.mul hh
  refine nonempty_pieceHomology_equiv_of_homotopy
    (P := Matrix.fromRows 1 0) (Q := Matrix.fromCols 1 (-(F * h)))
    (H := Matrix.fromBlocks 0 0 0 (-h)) (H' := 0) (fun x y e he => ?_) (fun x y e he => ?_)
    (fun x y e he => ?_) (fun _ _ _ he => absurd (coeff_zero _) he) ?_ ?_ ?_ ?_ Z a
  · rcases x with x | x
    · exact isShift_one (g := g) x y e he
    · exact absurd (coeff_zero _) he
  · rcases y with y | y
    · exact isShift_one (g := g) x y e he
    · have := hx.neg x y e he
      simp only [Sum.elim_inr]
      omega
  · rcases x with x | x <;> rcases y with y | y <;> try exact absurd (coeff_zero _) he
    simpa using hh.neg x y e he
  · rw [Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul]
    simp
  · rw [Matrix.fromCols_mul_fromBlocks, Matrix.mul_fromCols]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.mul_neg,
      Matrix.neg_mul]
    congr 1
    calc F + -(F * h * B) = F * (B * h + h * B) + -(F * h * B) := by rw [hc, Matrix.mul_one]
      _ = F * B * h := by rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]; abel
      _ = -(A * (F * h)) := by
        rw [eq_neg_of_add_eq_zero_right hsq.2.1, Matrix.neg_mul, Matrix.mul_assoc]
  · rw [Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_add, ← Matrix.fromBlocks_one, sub_eq_add_neg, Matrix.fromBlocks_neg,
      Matrix.fromBlocks_add]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, Matrix.mul_neg, Matrix.neg_mul, add_neg_cancel, neg_zero]
    rw [← neg_add, hc]
  · rw [Matrix.fromCols_mul_fromRows]
    simp

/-- A contractible first block of a block triangular matrix can be left out. -/
theorem nonempty_pieceHomology_equiv_right {δ : ℤ} {A : Matrix σ σ (MvPolynomial ι k)}
    {B : Matrix τ τ (MvPolynomial ι k)} {F : Matrix σ τ (MvPolynomial ι k)}
    {h : Matrix σ σ (MvPolynomial ι k)}
    (hsq : Matrix.fromBlocks A F 0 B * Matrix.fromBlocks A F 0 B = 0)
    (hD : IsShift (Sum.elim g g') (Sum.elim g g') δ (Matrix.fromBlocks A F 0 B))
    (hh : IsShift g g (-δ) h) (hc : A * h + h * A = 1) (Z : Finset ι) (a : ℤ) :
    Nonempty
      (pieceHomology (polyOp ((Matrix.fromBlocks A F 0 B).map (killHom Z)))
          (fun p => Sum.elim g g' p.1 - ∑ i, (p.2 i : ℤ)) δ Z a ≃ₗ[k]
        pieceHomology (polyOp (B.map (killHom Z))) (fun p => g' p.1 - ∑ i, (p.2 i : ℤ)) δ Z a) := by
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_zero, Matrix.fromBlocks_inj] at hsq
  simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero] at hsq
  have hF : IsShift g g' δ F := fun x y e he => hD (Sum.inl x) (Sum.inr y) e he
  have hx : IsShift g g' (-δ + δ) (h * F) := hh.mul hF
  refine nonempty_pieceHomology_equiv_of_homotopy
    (P := Matrix.fromRows (-(h * F)) 1) (Q := Matrix.fromCols 0 1)
    (H := Matrix.fromBlocks (-h) 0 0 0) (H' := 0) (fun x y e he => ?_) (fun x y e he => ?_)
    (fun x y e he => ?_) (fun _ _ _ he => absurd (coeff_zero _) he) ?_ ?_ ?_ ?_ Z a
  · rcases x with x | x
    · have := hx.neg x y e he
      simp only [Sum.elim_inl]
      omega
    · exact isShift_one (g := g') x y e he
  · rcases y with y | y
    · exact absurd (coeff_zero _) he
    · exact isShift_one (g := g') x y e he
  · rcases x with x | x <;> rcases y with y | y <;> try exact absurd (coeff_zero _) he
    simpa using hh.neg x y e he
  · rw [Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, zero_add, Matrix.mul_neg,
      Matrix.neg_mul, neg_zero]
    congr 1
    calc -(A * (h * F)) + F = -(A * (h * F)) + (A * h + h * A) * F := by rw [hc, Matrix.one_mul]
      _ = h * (A * F) := by rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]; abel
      _ = -(h * F * B) := by
        rw [eq_neg_of_add_eq_zero_left hsq.2.1, Matrix.mul_neg, Matrix.mul_assoc]
  · rw [Matrix.fromCols_mul_fromBlocks, Matrix.mul_fromCols]
    simp
  · rw [Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_add, ← Matrix.fromBlocks_one, sub_eq_add_neg, Matrix.fromBlocks_neg,
      Matrix.fromBlocks_add]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, Matrix.mul_neg, Matrix.neg_mul, add_neg_cancel, neg_zero]
    rw [← neg_add, hc]
  · rw [Matrix.fromCols_mul_fromRows]
    simp

end MvPolynomial
