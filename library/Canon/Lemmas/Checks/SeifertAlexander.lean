/-
The polynomial read off a Seifert matrix depends on the link alone, and its breadth is the size of
the matrix exactly when the matrix is invertible.
-/
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Knot.CrowellMurasugi.Coefficients
import Canon.Lemmas.LaurentPolynomial.BreadthMul

/-!
# The Alexander polynomial of a Seifert matrix

A link has many Seifert surfaces, and each of them has many Seifert matrices. The polynomials
`det (V - t Vᵀ)` of all these matrices differ by powers of `t` only
(`Checks.SeifertAlexander.exists_eq_T_mul`), so they are one polynomial of the link.

The breadth of this polynomial is at most the number of rows of `V`, and it is equal to it exactly
when `V` is invertible over the rational numbers
(`Checks.SeifertAlexander.breadth_eq_card_iff`). So a surface with an invertible Seifert matrix has
the smallest first homology of all surfaces of the link
(`Checks.SeifertAlexander.le_of_det_ne_zero`).
-/

open scoped LaurentPolynomial Manifold
open LaurentPolynomial Knot Knot.CrowellMurasugi

namespace Checks.SeifertAlexander

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The constant coefficient of `det (V - t Vᵀ)` is `det V`. -/
theorem coeff_zero (V : Matrix ι ι ℤ) : V.seifertAlexander.coeff 0 = V.det := by
  have h : V.seifertAlexander = Polynomial.toLaurent
      ((Polynomial.X : Polynomial ℤ) • (-V.transpose).map Polynomial.C +
        V.map Polynomial.C).det := by
    rw [RingHom.map_det, Matrix.seifertAlexander]
    congr 1
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.transpose_apply,
      RingHom.mapMatrix_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul, map_add, map_mul,
      map_neg, Polynomial.toLaurent_X, Polynomial.toLaurent_C]
    ring
  rw [h, ← Polynomial.coeff_det_X_add_C_zero (-V.transpose) V, coeff_toLaurent]
  exact Finsupp.mapDomain_apply Nat.castEmbedding.injective _ 0

/-- The breadth of `det (V - t Vᵀ)` is at most the size of `V`. -/
theorem breadth_le (V : Matrix ι ι ℤ) : V.seifertAlexander.breadth ≤ Fintype.card ι := by
  by_cases h0 : V.seifertAlexander = 0
  · rw [h0, breadth, dif_neg (by simp)]
    exact bot_le
  obtain ⟨a, b, -, ha, hb, -, h⟩ := exists_extremes_breadth h0
  have ha' : 0 ≤ a := by
    by_contra h1
    exact ha (coeff_seifertAlexander_eq_zero V (Or.inl (by omega)))
  have hb' : b ≤ Fintype.card ι := by
    by_contra h1
    exact hb (coeff_seifertAlexander_eq_zero V (Or.inr (by omega)))
  rw [h, Nat.cast_le]
  omega

/-- The breadth of `det (V - t Vᵀ)` is the size of `V` exactly when `V` is invertible over the
rational numbers. -/
theorem breadth_eq_card_iff (V : Matrix ι ι ℤ) :
    V.seifertAlexander.breadth = Fintype.card ι ↔ V.det ≠ 0 := by
  have htop : V.seifertAlexander.coeff (Fintype.card ι) = (-1) ^ Fintype.card ι * V.det := by
    rw [← coeff_zero, ← coeff_seifertAlexander_reflect, sub_zero]
  refine ⟨fun h h0 => ?_, fun h0 => ?_⟩
  · have hne : V.seifertAlexander ≠ 0 := fun h1 => by
      rw [h1, breadth, dif_neg (by simp)] at h
      exact WithBot.bot_ne_natCast _ h
    obtain ⟨a, b, hab, ha, hb, -, h'⟩ := exists_extremes_breadth hne
    have ha' : 0 < a := by
      by_contra h1
      rcases (not_lt.1 h1).lt_or_eq with h2 | rfl
      · exact ha (coeff_seifertAlexander_eq_zero V (Or.inl h2))
      · exact ha ((coeff_zero V).trans h0)
    have hb' : b ≤ Fintype.card ι := by
      by_contra h1
      exact hb (coeff_seifertAlexander_eq_zero V (Or.inr (by omega)))
    rw [h', Nat.cast_inj] at h
    omega
  · rw [breadth_eq_of_extremes (r := 0) (s := Fintype.card ι) (by rwa [coeff_zero])
      (by rw [htop]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) h0) fun k hk => ?_]
    · simp
    · by_contra h1
      exact hk (coeff_seifertAlexander_eq_zero V (by omega))

end Matrix

variable {n r s : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {V : Matrix (Fin r) (Fin r) ℤ} {W : Matrix (Fin s) (Fin s) ℤ}

/-- **The polynomial does not depend on the surface or the basis.** Any two Seifert matrices of a
link have the same polynomial up to a power of `t`. -/
theorem exists_eq_T_mul (hn : 0 < n) (hV : IsSeifertMatrix L V) (hW : IsSeifertMatrix L W) :
    ∃ k : ℤ, V.seifertAlexander = T k * W.seifertAlexander := by
  obtain ⟨P, o, hP⟩ := Diagram.PD.exists_isDiagramOf_link L
  have h : AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) V.seifertAlexander =
      T (r - s) * AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) W.seifertAlexander := by
    rw [hV.mapDomain_seifertAlexander hn hP, hW.mapDomain_seifertAlexander hn hP, ← mul_assoc,
      ← T_add, sub_add_cancel]
  by_cases h0 : W.seifertAlexander = 0
  · refine ⟨0, mapDomain_two_mul_injective ?_⟩
    rw [h, h0, mul_zero, ← mapDomainRingHom_mulLeft_two_apply, map_zero, mul_zero]
  · obtain ⟨a, -, -, ha, -⟩ := exists_extremes_breadth h0
    obtain ⟨q, hq⟩ := exists_shift_of_double_eq ha h
    refine ⟨q, AddMonoidAlgebra.coeff_injective (Finsupp.ext fun m => (hq m).trans ?_)⟩
    simpa using (coeff_C_mul_T_mul 1 q W.seifertAlexander m).symm

/-- A link with an invertible Seifert matrix has no smaller Seifert matrix. -/
theorem le_of_det_ne_zero (hn : 0 < n) (hV : IsSeifertMatrix L V) (hW : IsSeifertMatrix L W)
    (h : V.det ≠ 0) : r ≤ s := by
  obtain ⟨k, hk⟩ := exists_eq_T_mul hn hV hW
  have h1 := (breadth_eq_card_iff V).2 h
  have h2 := breadth_le W
  have h3 : W.seifertAlexander ≠ 0 := fun h4 => by
    rw [hk, h4, mul_zero, breadth, dif_neg (by simp)] at h1
    exact WithBot.bot_ne_natCast _ h1
  rw [hk, breadth_mul (isUnit_T k).ne_zero h3, breadth_eq_zero_of_isUnit (isUnit_T k), zero_add]
    at h1
  rw [h1, Nat.cast_le] at h2
  simpa using h2

end Checks.SeifertAlexander
