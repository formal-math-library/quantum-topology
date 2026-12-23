/-
The q-series of a weakly negative definite plumbing graph.
-/
import Canon.Lemmas.Plumbing.VertexCoeff
import Mathlib.Analysis.Matrix.PosDef

/-!
# The q-series of a weakly negative definite plumbing graph

The linking matrix of a weakly negative definite graph may have positive eigenvalues, and then the
exponents of the vectors of a class are not bounded below.  Below any bound, all but finitely many
of these vectors have a coefficient `0` at a vertex with at most two edges.  So every coefficient of
`Plumbing.Graph.zhatCoeff` is a finite sum, and the exponents of the series are bounded below.

## Main results

* `WeaklyNegativeDefinite.finite_setOf_le`: finitely many vectors count below a bound.
* `WeaklyNegativeDefinite.finite_support`: every coefficient is a finite sum.
* `WeaklyNegativeDefinite.exists_series`: the series is `2^{-s} q^Δ` times a power series with
  integer coefficients.
-/

open Matrix Plumbing

namespace Checks.WeaklyNegativeDefinite

variable {s : ℕ} {Γ : Graph s}

/-- A vertex with at most two edges has a coefficient other than `0` only at `-2, …, 2`. -/
theorem abs_le_two {d : ℕ} (hd : d < 3) {l : ℤ} (h : vertexCoeff d l ≠ 0) : |l| ≤ 2 := by
  have h1 : ∀ k : ℤ, 1 < |k| → vertexCoeff 1 k = 0 := fun k hk ↦ by
    rw [vertexCoeff_one, if_neg, if_neg, sub_zero] <;> rintro rfl <;> simp at hk
  by_contra! hl
  rw [lt_abs] at hl
  interval_cases d
  · exact h (by rw [vertexCoeff_succ, h1, h1, sub_zero] <;> rw [lt_abs] <;> omega)
  · exact h (h1 l (by rw [lt_abs]; omega))
  · exact h (by rw [vertexCoeff_two, if_neg (by omega)])

/-- A positive definite form plus a linear one is below a bound at finitely many integer vectors. -/
theorem finite_setOf_form_le {P : Matrix (Fin s) (Fin s) ℚ} (hP : P.PosDef) (b : Fin s → ℚ)
    (c : ℚ) : {x : Fin s → ℤ | (fun i ↦ (x i : ℚ)) ⬝ᵥ P *ᵥ (fun i ↦ (x i : ℚ)) +
      b ⬝ᵥ (fun i ↦ (x i : ℚ)) ≤ c}.Finite := by
  have hT : Pᵀ = P := by simpa [conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.eq
  have hU : IsUnit P.det := (isUnit_iff_isUnit_det _).1 hP.isUnit
  have hcomm (x y : Fin s → ℚ) : x ⬝ᵥ P *ᵥ y = y ⬝ᵥ P *ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, hT]
  have hsolve (x : Fin s → ℚ) : P *ᵥ P⁻¹ *ᵥ x = x := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec]
  set w : Fin s → ℚ := P⁻¹ *ᵥ ((1 / 2 : ℚ) • b) with hw
  set K : Fin s → ℚ := fun i ↦ (P⁻¹ *ᵥ Pi.single i 1) ⬝ᵥ P *ᵥ (P⁻¹ *ᵥ Pi.single i 1) with hK
  have hnn (x : Fin s → ℚ) : 0 ≤ x ⬝ᵥ P *ᵥ x := by
    simpa using hP.posSemidef.dotProduct_mulVec_nonneg x
  have hCS (i : Fin s) (x : Fin s → ℚ) : x i ^ 2 ≤ K i * (x ⬝ᵥ P *ᵥ x) := by
    have hx : (P⁻¹ *ᵥ Pi.single i 1) ⬝ᵥ P *ᵥ x = x i := by
      rw [hcomm, hsolve, dotProduct_single, mul_one]
    simpa only [toBilin'_apply', hx] using (toBilin' P).apply_sq_le_of_symm
      (fun x ↦ by rw [toBilin'_apply']; exact hnn x)
      ⟨fun x y ↦ by simp only [toBilin'_apply', RingHom.id_apply]; exact hcomm x y⟩
      (P⁻¹ *ᵥ Pi.single i 1) x
  refine (Set.Finite.pi fun i ↦ Set.finite_Icc (-⌈K i * (c + w ⬝ᵥ P *ᵥ w) + 1 + |w i|⌉)
    ⌈K i * (c + w ⬝ᵥ P *ᵥ w) + 1 + |w i|⌉).subset fun x hx i _ ↦ ?_
  set X : Fin s → ℚ := fun i ↦ (x i : ℚ) with hX
  have h1 : (X + w) ⬝ᵥ P *ᵥ (X + w) ≤ c + w ⬝ᵥ P *ᵥ w := by
    rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hcomm w X, hw, hsolve, ← hw,
      dotProduct_smul, dotProduct_comm X b, smul_eq_mul]
    linarith [show X ⬝ᵥ P *ᵥ X + b ⬝ᵥ X ≤ c from hx]
  have h2 := (hCS i (X + w)).trans (mul_le_mul_of_nonneg_left h1 (hnn _))
  have h3 : |(x i : ℚ)| ≤ K i * (c + w ⬝ᵥ P *ᵥ w) + 1 + |w i| := by
    have h4 : |X i| ≤ |X i + w i| + |w i| := by
      simpa using abs_sub (X i + w i) (w i)
    have h5 : |X i + w i| ≤ (X i + w i) ^ 2 + 1 := by
      rw [← sq_abs]
      nlinarith [sq_nonneg (|X i + w i| - 1), abs_nonneg (X i + w i)]
    exact h4.trans (add_le_add_left (h5.trans (add_le_add_left h2 1)) _)
  refine abs_le.1 (Int.cast_le.1 ((?_ : ((|x i| : ℤ) : ℚ) ≤ _).trans (Int.le_ceil _)))
  rwa [Int.cast_abs]

/-- The linking matrix over the rationals is invertible. -/
theorem isUnit_det (h : Γ.IsWeaklyNegativeDefinite) :
    IsUnit (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)).det := by
  have h1 := (Int.castRingHom ℚ).map_det Γ.linkingMatrix
  refine IsUnit.mk0 _ fun h0 ↦ h.1 ?_
  rw [RingHom.mapMatrix_apply] at h1
  exact Int.cast_eq_zero.1 (h1.trans h0)

/-- The inverse of the linking matrix over the rationals is symmetric. -/
theorem transpose_inv :
    ((Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹)ᵀ = (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ := by
  rw [transpose_nonsing_inv, ← transpose_map, (Graph.linkingMatrix_isSymm Γ).eq]

/-- **Finitely many vectors count below a bound**: of the vectors with an exponent below it, all but
finitely many have a coefficient `0` at a vertex. -/
theorem finite_setOf_le (h : Γ.IsWeaklyNegativeDefinite) (B : ℚ) :
    {l : Fin s → ℤ | Γ.zhatExponent l ≤ B ∧ ∀ v, vertexCoeff (Γ.degree v) (l v) ≠ 0}.Finite := by
  set A := (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ with hA
  have hcomm (x y : Fin s → ℚ) : x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, hA, transpose_inv]
  set D : Fin s → ℚ := fun v ↦ if Γ.degree v < 3 then 0 else 1 with hD
  have hD0 (v) : 0 ≤ 1 - D v := by rw [hD]; dsimp only; split_ifs <;> norm_num
  set P := diagonal (1 - D) - diagonal D * A * diagonal D with hPdef
  have hPform (x : Fin s → ℚ) : x ⬝ᵥ P *ᵥ x = ∑ v, (1 - D v) * x v ^ 2 -
      (D * x) ⬝ᵥ A *ᵥ (D * x) := by
    have h1 : diagonal D *ᵥ x = D * x := by ext v; simp [mulVec_diagonal]
    have h2 : x ᵥ* diagonal D = D * x := by ext v; simp [vecMul_diagonal, mul_comm]
    rw [hPdef, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, h1,
      dotProduct_mulVec x (diagonal D), h2]
    congr 1
    exact Finset.sum_congr rfl fun v _ ↦ by rw [mulVec_diagonal]; simp; ring
  have hP : P.PosDef := by
    refine .of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hPdef, transpose_sub, transpose_mul,
        transpose_mul, diagonal_transpose, diagonal_transpose, hA, transpose_inv, Matrix.mul_assoc]
    · rw [star_trivial, hPform]
      have h1 : 0 ≤ ∑ v, (1 - D v) * x v ^ 2 :=
        Finset.sum_nonneg fun v _ ↦ mul_nonneg (hD0 v) (sq_nonneg _)
      by_cases h0 : D * x = 0
      · obtain ⟨v, hv⟩ := Function.ne_iff.1 hx
        have h2 : D v = 0 := (mul_eq_zero.1 (congrFun h0 v)).resolve_right hv
        rw [h0, zero_dotProduct, sub_zero]
        refine Finset.sum_pos' (fun v _ ↦ mul_nonneg (hD0 v) (sq_nonneg _))
          ⟨v, Finset.mem_univ v, ?_⟩
        rw [h2, sub_zero, one_mul]
        exact sq_pos_iff.2 hv
      · have h2 := h.2 (D * x) (fun v hv ↦ by simp [hD, hv]) h0
        linarith
  refine ((Set.Finite.pi fun _ : Fin s ↦ Set.finite_Icc (-2 : ℤ) 2).biUnion fun y _ ↦
    (finite_setOf_form_le hP ((-2 : ℚ) • A *ᵥ fun v ↦ (y v : ℚ)) (4 * (B - Γ.zhatExponent 0) +
      (fun v ↦ (y v : ℚ)) ⬝ᵥ A *ᵥ fun v ↦ (y v : ℚ))).image (· + y)).subset fun l ⟨hl, hc⟩ ↦ ?_
  set x : Fin s → ℤ := fun v ↦ if Γ.degree v < 3 then 0 else l v with hx
  set y : Fin s → ℤ := fun v ↦ if Γ.degree v < 3 then l v else 0 with hy
  have hxy : x + y = l := by ext v; simp only [hx, hy, Pi.add_apply]; split_ifs <;> simp
  refine Set.mem_biUnion (x := y) (fun v _ ↦ ?_) ⟨x, ?_, hxy⟩
  · simp only [hy]
    split_ifs with hv
    · exact abs_le.1 (abs_le_two hv (hc v))
    · simp
  · set X : Fin s → ℚ := fun v ↦ (x v : ℚ) with hX
    set Y : Fin s → ℚ := fun v ↦ (y v : ℚ) with hY
    have hL : (fun v ↦ (l v : ℚ)) = X + Y := by
      ext v; rw [← hxy]; simp [hX, hY]
    have hDX : D * X = X := by
      ext v; simp only [hD, hX, hx, Pi.mul_apply]; split_ifs <;> simp
    have hDX' : ∑ v, (1 - D v) * X v ^ 2 = 0 := Finset.sum_eq_zero fun v _ ↦ by
      simp only [hD, hX, hx]; split_ifs <;> simp
    have h0 : Γ.zhatExponent l = Γ.zhatExponent 0 - (X + Y) ⬝ᵥ A *ᵥ (X + Y) / 4 := by
      rw [Graph.zhatExponent, Graph.zhatExponent, hL, ← hA]
      simp
    change X ⬝ᵥ P *ᵥ X + ((-2 : ℚ) • A *ᵥ Y) ⬝ᵥ X ≤ _
    rw [hPform, hDX, hDX', smul_dotProduct, dotProduct_comm (A *ᵥ Y), smul_eq_mul]
    rw [h0, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hcomm Y X] at hl
    linarith

/-- Distinct parameters give distinct vectors of a class. -/
theorem injective_class (h : Γ.IsWeaklyNegativeDefinite) (a : Fin s → ℤ) :
    Function.Injective fun n : Fin s → ℤ ↦ a + 2 • Γ.linkingMatrix *ᵥ n := fun n m hnm ↦ by
  refine sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero h.1 ?_)
  rw [mulVec_sub, sub_eq_zero]
  exact smul_right_injective _ (two_ne_zero : (2 : ℕ) ≠ 0) (add_left_cancel hnm)

/-- **Every coefficient is a finite sum** over the vectors of the class. -/
theorem finite_support (h : Γ.IsWeaklyNegativeDefinite) (a : Fin s → ℤ) (e : ℚ) :
    (Function.support fun n : Fin s → ℤ ↦
      if Γ.zhatExponent (a + 2 • Γ.linkingMatrix *ᵥ n) = e then
        ∏ v, vertexCoeff (Γ.degree v) ((a + 2 • Γ.linkingMatrix *ᵥ n) v)
      else 0).Finite := by
  refine ((finite_setOf_le h e).preimage (injective_class h a).injOn).subset fun n hn ↦ ?_
  obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 hn
  exact ⟨h1.le, fun v ↦ Finset.prod_ne_zero_iff.1 h2 v (Finset.mem_univ v)⟩

/-- The exponents of the vectors of a class differ by integers. -/
theorem zhatExponent_add_mulVec (h : Γ.IsWeaklyNegativeDefinite) (a n : Fin s → ℤ) :
    Γ.zhatExponent (a + 2 • Γ.linkingMatrix *ᵥ n) =
      Γ.zhatExponent a - ((a ⬝ᵥ n + n ⬝ᵥ Γ.linkingMatrix *ᵥ n : ℤ) : ℚ) := by
  set M := Γ.linkingMatrix.map (Int.cast : ℤ → ℚ) with hM
  set X : Fin s → ℚ := fun v ↦ (a v : ℚ) with hX
  set Y : Fin s → ℚ := fun v ↦ (n v : ℚ) with hY
  have hcomm (x y : Fin s → ℚ) : x ⬝ᵥ M⁻¹ *ᵥ y = y ⬝ᵥ M⁻¹ *ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, hM, transpose_inv]
  have hMY : M *ᵥ Y = fun v ↦ ((Γ.linkingMatrix *ᵥ n) v : ℚ) := by
    ext v
    simp [hM, hY, mulVec, dotProduct]
  have hl : (fun v ↦ ((a + 2 • Γ.linkingMatrix *ᵥ n) v : ℚ)) = X + (2 : ℚ) • M *ᵥ Y := by
    ext v
    simp [hMY, hX]
  have hint : ((a ⬝ᵥ n + n ⬝ᵥ Γ.linkingMatrix *ᵥ n : ℤ) : ℚ) = X ⬝ᵥ Y + Y ⬝ᵥ M *ᵥ Y := by
    rw [hMY]
    simp [dotProduct, hX, hY]
  have hinv : M⁻¹ *ᵥ M *ᵥ Y = Y := by
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_det h), one_mulVec]
  rw [Graph.zhatExponent, Graph.zhatExponent, hl, hint, ← hM, mulVec_add, mulVec_smul, hinv,
    add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct,
    hcomm (M *ᵥ Y) X, hinv, dotProduct_smul, dotProduct_smul, dotProduct_comm (M *ᵥ Y)]
  simp only [smul_eq_mul]
  ring

/-- **The q-series of a weakly negative definite graph**: a rational power of `q` times a power
series with integer coefficients, divided by `2 ^ s`. -/
theorem exists_series (h : Γ.IsWeaklyNegativeDefinite) (a : Fin s → ℤ) :
    ∃ (Δ : ℚ) (c : ℕ → ℤ), (∀ n : ℕ, Γ.zhatCoeff a (Δ + n) = c n / 2 ^ s) ∧
      ∀ e, Γ.zhatCoeff a e ≠ 0 → ∃ n : ℕ, e = Δ + n := by
  have hint (e : ℚ) : ∃ z : ℤ, (2 : ℚ) ^ s * Γ.zhatCoeff a e = z := by
    choose g hg using exists_int_two_mul_vertexCoeff
    refine ⟨(-1) ^ (Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia *
      ∑ n ∈ (finite_support h a e).toFinset,
        if Γ.zhatExponent (a + 2 • Γ.linkingMatrix *ᵥ n) = e then
          ∏ v, g (Γ.degree v) ((a + 2 • Γ.linkingMatrix *ᵥ n) v) else 0, ?_⟩
    rw [Graph.zhatCoeff, finsum_eq_sum _ (finite_support h a e), mul_left_comm, Finset.mul_sum]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs
    · rw [← Finset.prod_congr rfl fun v _ ↦ hg _ _, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    · exact mul_zero _
  choose z hz using hint
  obtain ⟨r, hr⟩ := ((finite_setOf_le h (Γ.zhatExponent a)).image Γ.zhatExponent).bddBelow
  set m : ℤ := min ⌊r - Γ.zhatExponent a⌋ 0 with hm
  refine ⟨Γ.zhatExponent a + m, fun n ↦ z (Γ.zhatExponent a + m + n), fun n ↦ ?_, fun e he ↦ ?_⟩
  · rw [← hz, mul_div_cancel_left₀ _ (pow_ne_zero _ two_ne_zero)]
  · obtain ⟨n, hn⟩ : ∃ n : Fin s → ℤ, (if Γ.zhatExponent (a + 2 • Γ.linkingMatrix *ᵥ n) = e then
        ∏ v, vertexCoeff (Γ.degree v) ((a + 2 • Γ.linkingMatrix *ᵥ n) v) else 0) ≠ 0 := by
      by_contra! h0
      exact he (by rw [Graph.zhatCoeff, finsum_eq_zero_of_forall_eq_zero h0, mul_zero])
    obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 hn
    have h3 : Γ.zhatExponent a + m ≤ e := by
      rcases le_total e (Γ.zhatExponent a) with h4 | h4
      · have h5 : r ≤ e := h1 ▸ hr ⟨_, ⟨h1.trans_le h4,
          fun v ↦ Finset.prod_ne_zero_iff.1 h2 v (Finset.mem_univ v)⟩, rfl⟩
        have h6 : (m : ℚ) ≤ r - Γ.zhatExponent a :=
          (Int.cast_le.2 (min_le_left _ _)).trans (Int.floor_le _)
        linarith
      · have h6 : (m : ℚ) ≤ 0 := by exact_mod_cast min_le_right _ _
        linarith
    rw [zhatExponent_add_mulVec h] at h1
    set j : ℤ := a ⬝ᵥ n + n ⬝ᵥ Γ.linkingMatrix *ᵥ n
    have h7 : m ≤ -j := by
      have : (m : ℚ) ≤ ((-j : ℤ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    obtain ⟨k, hk⟩ := Int.le.dest h7
    have h8 : (m : ℚ) + k = -(j : ℚ) := by exact_mod_cast hk
    exact ⟨k, by linarith⟩

end Checks.WeaklyNegativeDefinite
