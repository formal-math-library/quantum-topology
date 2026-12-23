/-
Tests of `Knot.IsSEquivalent`: the relation for knots that come from `ℝ³`; it is reflexive and
symmetric and only depends on the isotopy classes; the unknot and the great circle through the
pole; the unknot and the trefoil are not S-equivalent; reversal; the Alexander polynomial.
-/
import Canon.Knot.SEquivalence
import Canon.Knot.SphereSeifertMatrix.Sanity

namespace Knot.SEquivalenceSanity

open scoped Manifold

open Metric

/-! ### Knots of `ℝ³` -/

/-- For the images in the 3-sphere of two knots of `ℝ³`, the relation says that the two knots
have congruent Seifert matrices in `ℝ³`, in the sense of `Knot.IsSeifertMatrix`: matrices `S₁`
of the first knot and `S₂ = Pᵀ S₁ P` of the second, read off closed curves of Seifert surfaces,
where `P` is an integer matrix of determinant `1` or `-1`.  In suitable bases of the first
homology of the two surfaces the two Seifert forms have the same matrix. -/
theorem isSEquivalent_toSphere_iff (k₁ k₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    IsSEquivalent k₁.toSphere k₂.toSphere ↔
      ∃ (r : ℕ) (S₁ S₂ P : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix k₁ S₁ ∧
        IsSeifertMatrix k₂ S₂ ∧ IsUnit P.det ∧ S₂ = P.transpose * S₁ * P := by
  constructor
  · rintro ⟨r, S, h₁, h₂⟩
    obtain ⟨S₁, P₁, hS₁, hP₁, rfl⟩ :=
      (isSphereSeifertMatrix_knot_iff (Link.IsotopicB.refl k₁.toSphere) S).1 h₁
    obtain ⟨S₂, P₂, hS₂, hP₂, e⟩ :=
      (isSphereSeifertMatrix_knot_iff (Link.IsotopicB.refl k₂.toSphere) _).1 h₂
    obtain ⟨Q, hPQ, -, hQ⟩ := exists_mul_eq_one_of_isUnit_det hP₂
    refine ⟨r, S₁, S₂, P₁ * Q, hS₁, hS₂, by rw [Matrix.det_mul]; exact hP₁.mul hQ, ?_⟩
    calc S₂ = (P₂ * Q).transpose * S₂ * (P₂ * Q) := by rw [hPQ]; simp
      _ = Q.transpose * (P₂.transpose * S₂ * P₂) * Q := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Q.transpose * (P₁.transpose * S₁ * P₁) * Q := by rw [← e]
      _ = (P₁ * Q).transpose * S₁ * (P₁ * Q) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  · rintro ⟨r, S₁, S₂, P, h₁, h₂, hP, rfl⟩
    exact ⟨r, _, (h₁.isSphereSeifertMatrix one_pos).congr hP, h₂.isSphereSeifertMatrix one_pos⟩

/-- A matrix that is a Seifert matrix of two knots makes them S-equivalent, whatever its
size. -/
theorem isSEquivalent_of_isSphereSeifertMatrix
    {K₁ K₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} (h₁ : IsSphereSeifertMatrix K₁ S)
    (h₂ : IsSphereSeifertMatrix K₂ S) : IsSEquivalent K₁ K₂ :=
  ⟨r, S, h₁, h₂⟩

/-! ### First properties -/

/-- Every knot of the 3-sphere is S-equivalent to itself, since it has a Seifert matrix. -/
theorem isSEquivalent_refl (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsSEquivalent K K := by
  obtain ⟨r, S, hS⟩ := exists_isSphereSeifertMatrix K
  exact ⟨r, S, hS, hS⟩

/-- S-equivalence is symmetric. -/
theorem isSEquivalent_symm {K₁ K₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsSEquivalent K₁ K₂) : IsSEquivalent K₂ K₁ := by
  obtain ⟨r, S, h₁, h₂⟩ := h
  exact ⟨r, S, h₂, h₁⟩

/-- Isotopic knots are S-equivalent. -/
theorem isSEquivalent_of_isotopic {K₁ K₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : K₁.IsotopicB K₂) : IsSEquivalent K₁ K₂ := by
  obtain ⟨r, S, hS⟩ := exists_isSphereSeifertMatrix K₁
  exact ⟨r, S, hS, hS.of_isotopic h⟩

/-- S-equivalence only depends on the isotopy classes of the two knots. -/
theorem isSEquivalent_iff_of_isotopic
    {K₁ K₁' K₂ K₂' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h₁ : K₁.IsotopicB K₁') (h₂ : K₂.IsotopicB K₂') :
    IsSEquivalent K₁ K₂ ↔ IsSEquivalent K₁' K₂' := by
  constructor
  · rintro ⟨r, S, hS₁, hS₂⟩
    exact ⟨r, S, hS₁.of_isotopic h₁, hS₂.of_isotopic h₂⟩
  · rintro ⟨r, S, hS₁, hS₂⟩
    exact ⟨r, S, hS₁.of_isotopic h₁.symm, hS₂.of_isotopic h₂.symm⟩

/-! ### Examples -/

/-- The unknot and the great circle through the pole of the 3-sphere, which is not the image of
a knot of `ℝ³`, are S-equivalent: the matrix with rows `0, 0` and `-1, 0`, from a torus with one
hole, is a Seifert matrix of both, and so is the empty matrix. -/
theorem isSEquivalent_unknot_poleCircle : IsSEquivalent unknot.toSphere Link.poleCircle :=
  ⟨2, !![0, 0; -1, 0], isSphereSeifertMatrix_unknot_genus_one.1,
    (isSphereSeifertMatrix_poleCircle 0).2⟩

/-- The knots that are S-equivalent to the unknot are those with a Seifert matrix that is a
Seifert matrix of the unknot in `ℝ³`, read off closed curves of a Seifert surface as in
`Knot.IsSeifertMatrix`. -/
theorem isSEquivalent_unknot_iff (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsSEquivalent unknot.toSphere K ↔
      ∃ (r : ℕ) (S : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix unknot S ∧
        IsSphereSeifertMatrix K S := by
  constructor
  · rintro ⟨r, S, h₁, h₂⟩
    obtain ⟨S₀, P, hS₀, hP, rfl⟩ :=
      (isSphereSeifertMatrix_knot_iff (Link.IsotopicB.refl unknot.toSphere) S).1 h₁
    exact ⟨r, S₀, hS₀, (isSphereSeifertMatrix_congr_iff S₀ hP).1 h₂⟩
  · rintro ⟨r, S, h₁, h₂⟩
    exact ⟨r, S, h₁.isSphereSeifertMatrix one_pos, h₂⟩

/-- Knots of genus zero are S-equivalent to the unknot: they share the empty matrix. -/
theorem isSEquivalent_unknot_of_genus_eq_zero
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : genus K = 0) :
    IsSEquivalent unknot.toSphere K :=
  ⟨0, 0, isSphereSeifertMatrix_unknot 0, (isSphereSeifertMatrix_empty_iff_genus_eq_zero K 0).2 h⟩

/-- **The unknot and the trefoil are not S-equivalent**: no matrix is a Seifert matrix of
both. -/
theorem not_isSEquivalent_unknot_leftTrefoil :
    ¬ IsSEquivalent unknot.toSphere leftTrefoil.toSphere := by
  rintro ⟨r, S, h₀, h₃⟩
  exact h₀.not_unknot_and_leftTrefoil h₃

/-- A knot that is S-equivalent to the left trefoil is not S-equivalent through the empty
matrix: the common Seifert matrices have size at least two. -/
theorem two_le_of_isSphereSeifertMatrix_leftTrefoil {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (h : IsSphereSeifertMatrix leftTrefoil.toSphere S) : 2 ≤ r :=
  h.det_seifert_leftTrefoil.2

/-! ### Reversal and the Alexander polynomial -/

/-- The reverses of two S-equivalent knots are S-equivalent: the transpose of a common Seifert
matrix is a common Seifert matrix of the reverses. -/
theorem isSEquivalent_reverse {K₁ K₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsSEquivalent K₁ K₂) : IsSEquivalent K₁.reverse K₂.reverse := by
  obtain ⟨r, S, h₁, h₂⟩ := h
  exact ⟨r, S.transpose, h₁.transpose_reverse, h₂.transpose_reverse⟩

/-- **S-equivalent knots have the same Alexander polynomial.**  A Conway-normalised Alexander
polynomial of a knot is one of every knot that is S-equivalent to it. -/
theorem isAlexanderPolynomial_of_isSEquivalent
    {K₁ K₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsSEquivalent K₁ K₂)
    {Δ : LaurentPolynomial ℤ} (hΔ : Alexander.IsAlexanderPolynomial ↥K₁.complement Δ)
    (hn : Alexander.IsConwayNormalized Δ) :
    Alexander.IsAlexanderPolynomial ↥K₂.complement Δ := by
  obtain ⟨r, S, h₁, h₂⟩ := h
  obtain ⟨⟨Δ₂, hΔ₂, hn₂⟩, hall₂⟩ := h₂.conwayNormalized_eq_det
  have e₁ := h₁.conwayNormalized_eq_det.2 Δ hΔ hn
  have e₂ := hall₂ Δ₂ hΔ₂ hn₂
  have hinj : Function.Injective fun k : ℤ => 2 * k := fun a b hab => by
    simpa using hab
  have : Δ = Δ₂ := AddMonoidAlgebra.mapDomain_injective hinj (e₁.trans e₂.symm)
  rw [this]
  exact hΔ₂

end Knot.SEquivalenceSanity
