/-
A Seifert matrix with non-zero determinant: the surface injects into the Alexander module.
-/
import Canon.Lemmas.Alexander.SeifertPresentation
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The first homology of a Seifert surface in the Alexander module

Let an integral square matrix `S` have non-zero determinant.  Then a constant vector lies in the
image of `T S - Sᵀ` over the Laurent polynomials only if it is zero: compare the coefficients from
both ends.  So if `T S - Sᵀ` presents a module through two maps `Ip`, `Im` as for a Seifert
surface, the composite of `Ip` with the classes is injective.

## Main results

* `Alexander.eq_zero_of_mulVec_eq_C`: constant vectors in the image vanish.
* `Alexander.coeff_det_T_smul_sub_transpose`: the top coefficient of `det (T S - Sᵀ)` is `det S`.
* `Alexander.eq_zero_of_seifert_presentation`: the first homology of the surface injects.
-/

open scoped LaurentPolynomial

open LaurentPolynomial Matrix

namespace Alexander

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℤ)

/-- The coefficient of `T ^ n`, `n` the size, of `det (T S - Sᵀ)` is `det S`. -/
theorem coeff_det_T_smul_sub_transpose :
    ((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C).det.coeff (Fintype.card ι : ℤ) = S.det := by
  have h : (T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C =
      Polynomial.toLaurent.mapMatrix ((Polynomial.X : Polynomial ℤ) • S.map Polynomial.C +
        (-S.transpose).map Polynomial.C) := by
    ext i j
    simp [Matrix.map_apply, Polynomial.toLaurent_X, sub_eq_add_neg]
  rw [h, ← RingHom.map_det, LaurentPolynomial.coeff_toLaurent]
  exact (Finsupp.mapDomain_apply (Nat.castEmbedding : ℕ ↪ ℤ).injective _ (Fintype.card ι)).trans
    (Polynomial.coeff_det_X_add_C_card S (-S.transpose))

omit [DecidableEq ι] in
/-- The coefficient of `T ^ k` of `(T S - Sᵀ) w`. -/
theorem coeff_mulVec_T_smul_sub_transpose (w : ι → ℤ[T;T⁻¹]) (k : ℤ) (i : ι) :
    (((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C).mulVec w i).coeff k =
      (S.mulVec fun j => (w j).coeff (k - 1)) i -
        (S.transpose.mulVec fun j => (w j).coeff k) i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.transpose_apply, smul_eq_mul, sub_mul, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    Finset.sum_sub_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_
  · rw [mul_comm (T 1 : ℤ[T;T⁻¹]), mul_assoc, ← single_eq_C, AddMonoidAlgebra.coeff_single_zero_mul,
      LaurentPolynomial.T,
      AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (x := w j) (k - 1) fun m _ => by omega,
      one_mul]
  · rw [← single_eq_C, AddMonoidAlgebra.coeff_single_zero_mul]

/-- A constant vector in the image of `T S - Sᵀ` is zero if `det S ≠ 0`. -/
theorem eq_zero_of_mulVec_eq_C (hS : S.det ≠ 0) (w : ι → ℤ[T;T⁻¹]) (v : ι → ℤ)
    (h : ((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C).mulVec w = fun i => C (v i)) :
    v = 0 := by
  have hk : ∀ (k : ℤ) (i : ι), (S.mulVec fun j => (w j).coeff (k - 1)) i -
      (S.transpose.mulVec fun j => (w j).coeff k) i = if k = 0 then v i else 0 := by
    intro k i
    rw [← coeff_mulVec_T_smul_sub_transpose, h]
    exact LaurentPolynomial.C_apply _ _
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ (j : ι) (k : ℤ), (N : ℤ) ≤ |k| → (w j).coeff k = 0 := by
    refine ⟨(Finset.univ.biUnion fun j => (w j).coeff.support).sup Int.natAbs + 1,
      fun j k hk' => ?_⟩
    by_contra hne
    have h1 : k ∈ Finset.univ.biUnion fun j => (w j).coeff.support :=
      Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finsupp.mem_support_iff.2 hne⟩
    have h2 := Finset.le_sup (f := Int.natAbs) h1
    rw [Int.abs_eq_natAbs] at hk'
    omega
  have hinj : ∀ u, S.mulVec u = 0 → u = 0 := fun u hu => Matrix.eq_zero_of_mulVec_eq_zero hS hu
  have hinjT : ∀ u, S.transpose.mulVec u = 0 → u = 0 := fun u hu =>
    Matrix.eq_zero_of_mulVec_eq_zero (by rwa [Matrix.det_transpose]) hu
  have hhigh : ∀ m : ℕ, (fun j => (w j).coeff ((N : ℤ) - m)) = 0 ∨ (N : ℤ) - m < 0 := by
    intro m
    induction m with
    | zero => exact Or.inl (funext fun j => hN j _ (by simp))
    | succ m ih =>
      by_cases hm : (N : ℤ) - (m + 1 : ℕ) < 0
      · exact Or.inr hm
      rcases ih with ih | ih
      · refine Or.inl (hinj _ (funext fun i => ?_))
        have h1 := hk ((N : ℤ) - m) i
        rw [if_neg (by omega), ih, Matrix.mulVec_zero, Pi.zero_apply, sub_zero,
          show (N : ℤ) - m - 1 = (N : ℤ) - (m + 1 : ℕ) by omega] at h1
        exact h1
      · omega
  have hlow : ∀ m : ℕ, (fun j => (w j).coeff (-(N : ℤ) + m)) = 0 ∨ 0 ≤ -(N : ℤ) + m := by
    intro m
    induction m with
    | zero => exact Or.inl (funext fun j => hN j _ (by simp))
    | succ m ih =>
      by_cases hm : 0 ≤ -(N : ℤ) + (m + 1 : ℕ)
      · exact Or.inr hm
      rcases ih with ih | ih
      · refine Or.inl (hinjT _ (funext fun i => ?_))
        have h1 := hk (-(N : ℤ) + (m + 1 : ℕ)) i
        rw [if_neg (by omega), show -(N : ℤ) + (m + 1 : ℕ) - 1 = -(N : ℤ) + m by omega, ih,
          Matrix.mulVec_zero, Pi.zero_apply, zero_sub, neg_eq_zero] at h1
        exact h1
      · omega
  have h0 : (fun j => (w j).coeff (0 : ℤ)) = 0 := by
    rcases hhigh N with h' | h' <;> simp_all
  have h1 : (fun j => (w j).coeff (-1 : ℤ)) = 0 := by
    rcases Nat.eq_zero_or_pos N with hN0 | hN0
    · exact funext fun j => hN j _ (by simp [hN0])
    · rcases hlow (N - 1) with h' | h'
      · rwa [show -(N : ℤ) + ((N - 1 : ℕ) : ℤ) = -1 by omega] at h'
      · omega
  funext i
  have h2 := hk 0 i
  rw [if_pos rfl, zero_sub, h0, h1, Matrix.mulVec_zero, Matrix.mulVec_zero] at h2
  simpa using h2.symm

/-- Let `T S - Sᵀ` present a module as for a Seifert surface: `ℓ` carries `Ip` and `Im` to `S`
and `Sᵀ`, and the module is universal.  If `det S ≠ 0`, only the zero class of the surface has
zero class in the module. -/
theorem eq_zero_of_seifert_presentation {A H HF : Type} [AddCommGroup A]
    [_root_.Module ℤ[T;T⁻¹] A] [AddCommGroup H] [AddCommGroup HF] {r : ℕ}
    (b : Module.Basis (Fin r) ℤ HF) (κ : H →+ A) (Ip Im : HF →+ H) (ℓ : H →+ (Fin r → ℤ))
    (S : Matrix (Fin r) (Fin r) ℤ) (hS : S.det ≠ 0)
    (hp : ∀ i j, ℓ (Ip (b j)) i = S i j) (hm : ∀ i j, ℓ (Im (b j)) i = S j i)
    (huniv : ∀ (M : Type) [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M] (f : H →+ M),
      (∀ x, f (Im x) = (T 1 : ℤ[T;T⁻¹]) • f (Ip x)) →
        ∃! F : A →ₗ[ℤ[T;T⁻¹]] M, ∀ h, F (κ h) = f h)
    {x : HF} (hx : κ (Ip x) = 0) : x = 0 := by
  set P : Matrix (Fin r) (Fin r) ℤ[T;T⁻¹] :=
    (T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C with hP
  let c : H →+ (Fin r → ℤ[T;T⁻¹]) :=
    ((C : ℤ →+* ℤ[T;T⁻¹]).toAddMonoidHom.compLeft (Fin r)).comp ℓ
  let f : H →+ (Fin r → ℤ[T;T⁻¹]) ⧸ LinearMap.range P.mulVecLin :=
    (LinearMap.range P.mulVecLin).mkQ.toAddMonoidHom.comp c
  have hcol : ∀ j, P.col j = (T 1 : ℤ[T;T⁻¹]) • c (Ip (b j)) - c (Im (b j)) := fun j => by
    funext i
    simp [hP, c, hp, hm]
  have hf : ∀ y, f (Im y) = (T 1 : ℤ[T;T⁻¹]) • f (Ip y) := by
    have key : (f.comp Im).toIntLinearMap =
        ((DistribSMul.toAddMonoidHom _ (T 1 : ℤ[T;T⁻¹])).comp (f.comp Ip)).toIntLinearMap := by
      refine b.ext fun j => ?_
      show (LinearMap.range P.mulVecLin).mkQ (c (Im (b j))) =
        (T 1 : ℤ[T;T⁻¹]) • (LinearMap.range P.mulVecLin).mkQ (c (Ip (b j)))
      rw [← map_smul, eq_comm, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
        ← hcol j, ← Matrix.mulVec_single_one]
      exact ⟨Pi.single j 1, rfl⟩
    exact fun y => DFunLike.congr_fun key y
  obtain ⟨F, hF, -⟩ := huniv _ f hf
  have h0 : (LinearMap.range P.mulVecLin).mkQ (c (Ip x)) = 0 := by
    have h1 := hF (Ip x)
    rw [hx, map_zero] at h1
    exact h1.symm
  obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 h0
  have hz : ℓ (Ip x) = 0 := eq_zero_of_mulVec_eq_C S hS w _ (by rw [← hP]; exact hw)
  have hlin : (ℓ.comp Ip).toIntLinearMap = S.mulVecLin ∘ₗ (b.equivFun : HF →ₗ[ℤ] Fin r → ℤ) := by
    refine b.ext fun j => funext fun i => ?_
    simp [hp, Matrix.mulVec, dotProduct, Finsupp.single_apply]
  refine b.equivFun.injective ?_
  rw [map_zero]
  refine Matrix.eq_zero_of_mulVec_eq_zero hS ?_
  have h2 := DFunLike.congr_fun hlin x
  rw [show (ℓ.comp Ip).toIntLinearMap x = ℓ (Ip x) from rfl, hz] at h2
  exact h2.symm

end Alexander
