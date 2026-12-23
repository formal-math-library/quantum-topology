import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Integral vectors below a level of a partially definite quadratic form

A rational quadratic form that is positive definite on the vectors vanishing on a set `E` of
coordinates takes values below a given level at only finitely many integral vectors whose
coordinates in `E` are bounded.
-/

open Matrix

namespace ComplementaryLemmas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A coordinate is bounded by the value of a positive definite form. -/
theorem sq_le_inv_mul_of_posDef {P : Matrix ι ι ℚ} (hP : P.PosDef) (z : ι → ℚ) (i : ι) :
    z i ^ 2 ≤ P⁻¹ i i * (z ⬝ᵥ P *ᵥ z) := by
  have hu : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).1 hP.isUnit
  have hT : Pᵀ = P := (conjTranspose_eq_transpose_of_trivial P).symm.trans hP.isHermitian
  have hκ : 0 < P⁻¹ i i := hP.inv.diag_pos
  set κ := P⁻¹ i i with hκ'
  set u : ι → ℚ := P⁻¹ *ᵥ Pi.single i 1 with hu'
  have hPu : P *ᵥ u = Pi.single i 1 := by
    rw [hu', mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have hui : u i = κ := by simp [hu', hκ']
  have hsymm (a b : ι → ℚ) : a ⬝ᵥ P *ᵥ b = b ⬝ᵥ P *ᵥ a := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, hT]
  have h := hP.posSemidef.dotProduct_mulVec_nonneg (κ • z - z i • u)
  rw [star_trivial, mulVec_sub, mulVec_smul, mulVec_smul, sub_dotProduct, dotProduct_sub,
    dotProduct_sub] at h
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at h
  rw [hsymm u z, hPu, dotProduct_single, dotProduct_single, hui] at h
  nlinarith [h]

/-- A positive definite form with a linear part is below a level at finitely many integral
vectors. -/
theorem finite_setOf_posDef_le {P : Matrix ι ι ℚ} (hP : P.PosDef) (b : ι → ℚ) (C : ℚ) :
    {x : ι → ℤ | (fun i => (x i : ℚ)) ⬝ᵥ P *ᵥ (fun i => (x i : ℚ)) +
      2 * ((fun i => (x i : ℚ)) ⬝ᵥ b) ≤ C}.Finite := by
  have hu : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).1 hP.isUnit
  have hT : Pᵀ = P := (conjTranspose_eq_transpose_of_trivial P).symm.trans hP.isHermitian
  set w : ι → ℚ := P⁻¹ *ᵥ b with hw
  have hPw : P *ᵥ w = b := by rw [hw, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have hsymm (a b : ι → ℚ) : a ⬝ᵥ P *ᵥ b = b ⬝ᵥ P *ᵥ a := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, hT]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i, P⁻¹ i i * (C + w ⬝ᵥ b) + 1 + |w i| ≤ N := by
    obtain ⟨N, hN⟩ := (Set.finite_range fun i => P⁻¹ i i * (C + w ⬝ᵥ b) + 1 + |w i|).bddAbove
    exact ⟨⌈N⌉₊, fun i => (hN ⟨i, rfl⟩).trans (Nat.le_ceil N)⟩
  refine (Set.Finite.pi fun _ : ι => Set.finite_Icc (-(N : ℤ)) N).subset fun x hx i _ => ?_
  set X : ι → ℚ := fun i => (x i : ℚ) with hX
  have h1 := sq_le_inv_mul_of_posDef hP (X + w) i
  have h2 : (X + w) ⬝ᵥ P *ᵥ (X + w) = X ⬝ᵥ P *ᵥ X + 2 * (X ⬝ᵥ b) + w ⬝ᵥ b := by
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsymm w X, hPw]
    ring
  have h3 : (X + w) ⬝ᵥ P *ᵥ (X + w) ≤ C + w ⬝ᵥ b := by
    rw [h2]
    exact add_le_add_left hx _
  have h4 : (X i + w i) ^ 2 ≤ P⁻¹ i i * (C + w ⬝ᵥ b) :=
    h1.trans (mul_le_mul_of_nonneg_left h3 hP.inv.diag_pos.le)
  have h5 : |X i + w i| ≤ (X i + w i) ^ 2 + 1 := by
    rw [← sq_abs]
    nlinarith [sq_nonneg (|X i + w i| - 1), abs_nonneg (X i + w i)]
  have h6 : |X i| ≤ N := by
    have := abs_sub_abs_le_abs_sub (X i) (-w i)
    rw [abs_neg, sub_neg_eq_add] at this
    linarith [hN i]
  have h7 : |(x i : ℚ)| ≤ N := h6
  exact abs_le.1 (by exact_mod_cast h7)

/-- A form that is positive definite on the vectors vanishing on `E` is below a level at finitely
many integral vectors with bounded coordinates in `E`. -/
theorem finite_setOf_dotProduct_le {A : Matrix ι ι ℚ} (hA : Aᵀ = A) (E : Set ι)
    (h : ∀ x : ι → ℚ, (∀ i ∈ E, x i = 0) → x ≠ 0 → 0 < x ⬝ᵥ A *ᵥ x) (B : ℕ) (C : ℚ) :
    {l : ι → ℤ | (∀ i ∈ E, |l i| ≤ B) ∧
      (fun i => (l i : ℚ)) ⬝ᵥ A *ᵥ (fun i => (l i : ℚ)) ≤ C}.Finite := by
  classical
  have hsum (z g : ι → ℚ) (hz : ∀ i ∈ E, z i = 0) :
      z ⬝ᵥ g = (fun i : {i // i ∉ E} => z i) ⬝ᵥ fun i => g i := by
    rw [dotProduct, dotProduct, ← Finset.sum_subtype (Finset.univ.filter (· ∉ E)) (by simp)
      (fun i => z i * g i), Finset.sum_filter_of_ne]
    exact fun i _ hi hE => hi (by rw [hz i hE, zero_mul])
  set P : Matrix {i // i ∉ E} {i // i ∉ E} ℚ := A.submatrix (↑) (↑) with hPdef
  have hmul (z : ι → ℚ) (hz : ∀ i ∈ E, z i = 0) (i : {i // i ∉ E}) :
      (A *ᵥ z) i = (P *ᵥ fun i => z i) i := by
    rw [mulVec, dotProduct_comm, hsum z _ hz, dotProduct_comm]
    rfl
  have hPsymm : P.IsHermitian := by
    rw [Matrix.IsHermitian, hPdef, conjTranspose_submatrix, conjTranspose_eq_transpose_of_trivial,
      hA]
  have hP : P.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hPsymm fun x hx => ?_
    set z : ι → ℚ := fun i => if hi : i ∈ E then 0 else x ⟨i, hi⟩ with hz
    have hzE : ∀ i ∈ E, z i = 0 := fun i hi => by simp [hz, hi]
    have hzx : (fun i : {i // i ∉ E} => z i) = x := funext fun i => by simp [hz, i.2]
    have h0 := h z hzE fun h0 => hx (by rw [← hzx, h0]; rfl)
    rw [hsum z _ hzE, hzx, show (fun i : {i // i ∉ E} => (A *ᵥ z) i) = P *ᵥ x by
      rw [← hzx]; exact funext (hmul z hzE)] at h0
    simpa using h0
  let f : (ι → ℤ) → ι → ℤ := fun l i => if i ∈ E then l i else 0
  refine Set.Finite.of_finite_fibers f ?_ ?_
  · refine (Set.Finite.pi fun _ : ι => Set.finite_Icc (-(B : ℤ)) B).subset ?_
    rintro _ ⟨l, hl, rfl⟩ i -
    by_cases hi : i ∈ E
    · simpa [f, hi] using abs_le.1 (hl.1 i hi)
    · simp [f, hi]
  · rintro y -
    set Y : ι → ℚ := fun i => (y i : ℚ) with hY
    refine Set.Finite.of_injOn (f := fun (l : ι → ℤ) (i : {i // i ∉ E}) => l i) ?_ ?_
      (finite_setOf_posDef_le hP (fun i => (A *ᵥ Y) i) (C - Y ⬝ᵥ A *ᵥ Y))
    · rintro l ⟨⟨-, hl⟩, rfl⟩
      set L : ι → ℚ := fun i => (l i : ℚ) with hL
      have hzE : ∀ i ∈ E, (L - Y) i = 0 := fun i hi => by simp [hL, hY, f, hi]
      have hzL : (fun i : {i // i ∉ E} => (L - Y) i) = fun i : {i // i ∉ E} => L i :=
        funext fun i => by simp [hY, f, i.2]
      have h1 : (L - Y) ⬝ᵥ A *ᵥ (L - Y) =
          (fun i : {i // i ∉ E} => L i) ⬝ᵥ P *ᵥ fun i : {i // i ∉ E} => L i := by
        rw [hsum _ _ hzE, hzL]
        congr 1
        rw [← hzL]
        exact funext (hmul _ hzE)
      have h2 : (L - Y) ⬝ᵥ A *ᵥ Y =
          (fun i : {i // i ∉ E} => L i) ⬝ᵥ fun i : {i // i ∉ E} => (A *ᵥ Y) i := by
        rw [hsum _ _ hzE, hzL]
      have h3 : L ⬝ᵥ A *ᵥ L = (L - Y) ⬝ᵥ A *ᵥ (L - Y) + 2 * ((L - Y) ⬝ᵥ A *ᵥ Y) +
          Y ⬝ᵥ A *ᵥ Y := by
        have hs : Y ⬝ᵥ A *ᵥ L = L ⬝ᵥ A *ᵥ Y := by
          rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, hA]
        rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, sub_dotProduct, hs]
        ring
      have h4 : L ⬝ᵥ A *ᵥ L ≤ C := hl
      rw [h3, h1, h2] at h4
      exact le_sub_iff_add_le.2 h4
    · rintro l ⟨-, hl⟩ l' ⟨-, hl'⟩ e
      funext i
      by_cases hi : i ∈ E
      · simpa [f, hi] using congrFun (hl.trans hl'.symm) i
      · exact congrFun e ⟨i, hi⟩

end ComplementaryLemmas
