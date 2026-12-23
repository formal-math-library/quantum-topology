import Canon.Lemmas.ComplementaryLemmas.ShimuraClassical.Families
import Canon.Lemmas.ComplementaryLemmas.ShimuraClassical.RealPlaces

/-!
# The group `Res_{F/ℚ} GL₂` of a totally real field and its homomorphism `h`

For a totally real number field `F`: the group functor `R ↦ GL₂(F ⊗ R)`, its homomorphism
`h : 𝕊 → G_ℝ` with `h(a + b i) = [[a, -b], [b, a]]`, and the isomorphism of algebras
`M₂(F ⊗ ℝ) = ∏ᵥ M₂(ℝ)` over the real places, which carries `F` to the scalars `(v(f))ᵥ` and `h` to
`[[a, -b], [b, a]]` at every place.
-/

open TensorProduct CategoryTheory ShimuraDatum

noncomputable section

namespace ComplementaryLemmas.ShimuraClassical

/-- An isomorphism of monoids that carries a submonoid to another restricts to an isomorphism. -/
@[simps]
def submonoidEquiv {M N : Type*} [Monoid M] [Monoid N] (e : M ≃* N) (S : Submonoid M)
    (T : Submonoid N) (h : ∀ x, e x ∈ T ↔ x ∈ S) : S ≃* T where
  toFun x := ⟨e x, (h x).2 x.2⟩
  invFun y := ⟨e.symm y, (h _).1 (by rw [e.apply_symm_apply]; exact y.2)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  map_mul' x y := Subtype.ext (map_mul e (x : M) y)

section RealPlaces

variable (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  (n : Type) [Fintype n] [DecidableEq n] (R : Type) [CommRing R] [Algebra ℚ R] [Algebra ℝ R]

/-- `Mₙ(F ⊗ R) = ∏ᵥ Mₙ(R)` over the real places `v` of `F`. -/
def matrixRealPlaces : Matrix n n (F ⊗[ℚ] R) ≃ₐ[ℚ] ((F →+* ℝ) → Matrix n n R) :=
  (realPlaces F R).mapMatrix.trans (Matrix.piAlgEquiv ℚ)

/-- `matrixRealPlaces` acts entry by entry. -/
theorem matrixRealPlaces_apply (x : Matrix n n (F ⊗[ℚ] R)) (v : F →+* ℝ) (i j : n) :
    matrixRealPlaces F n R x v i j = realPlaces F R (x i j) v :=
  rfl

end RealPlaces

variable (F : Type) [Field F] [CharZero F]

/-- The inverse of an invertible matrix over `F ⊗ R` is invertible. -/
theorem isUnit_matrix_inv (R : CommAlgCat.{0} ℚ) :
    ∀ x ∈ IsUnit.submonoid (Matrix (Fin 2) (Fin 2) (F ⊗[ℚ] R)),
      ∃ y ∈ IsUnit.submonoid (Matrix (Fin 2) (Fin 2) (F ⊗[ℚ] R)), x * y = 1 ∧ y * x = 1 := by
  rintro _ ⟨u, rfl⟩
  exact ⟨_, u⁻¹.isUnit, u.mul_inv, u.inv_mul⟩

/-- Maps of algebras preserve invertible matrices. -/
theorem map_isUnit_matrix {R S : CommAlgCat.{0} ℚ} (f : R ⟶ S) :
    ∀ x ∈ IsUnit.submonoid (Matrix (Fin 2) (Fin 2) (F ⊗[ℚ] R)),
      ((AlgebraFamily.tensor F).matrix (Fin 2)).map f x ∈
        IsUnit.submonoid (Matrix (Fin 2) (Fin 2) (F ⊗[ℚ] S)) :=
  fun _ hx => hx.map _

/-- The group `Res_{F/ℚ} GL₂`: `R ↦ GL₂(F ⊗ R)`. -/
def hilbertGroup : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} :=
  ((AlgebraFamily.tensor F).matrix (Fin 2)).groupFunctor (fun _ => IsUnit.submonoid _)
    (map_isUnit_matrix F)

/-- The points of `hilbertGroup` are the invertible matrices over `F ⊗ R`. -/
def hilbertGroupPoints (R : CommAlgCat.{0} ℚ) :
    (hilbertGroup F).obj R ≃* IsUnit.submonoid (Matrix (Fin 2) (Fin 2) (F ⊗[ℚ] R)) :=
  ((AlgebraFamily.tensor F).matrix (Fin 2)).groupFunctorPoints (map_isUnit_matrix F)
    (isUnit_matrix_inv F) R

/-- The matrix `[[0, -1], [1, 0]]`. -/
def hilbertJ : Matrix (Fin 2) (Fin 2) (F ⊗[ℚ] ℝ) := !![0, -1; 1, 0]

/-- `[[0, -1], [1, 0]]² = -1`. -/
theorem hilbertJ_mul_self : hilbertJ F * hilbertJ F = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hilbertJ]

/-- The homomorphism `h : 𝕊 → G_ℝ`, `h(a + b i) = [[a, -b], [b, a]]`, for `G = Res_{F/ℚ} GL₂`. -/
def hilbertHom : DeligneHom (hilbertGroup F) :=
  ((AlgebraFamily.tensor F).matrix (Fin 2)).deligneHom (hilbertJ F) (hilbertJ_mul_self F) 1
    (mul_one 1) ((one_mul _).trans (mul_one _).symm) (map_isUnit_matrix F)
    fun _ _ _ _ u => (Group.isUnit u).map _

/-- On real points `h(a + b i)` is the matrix `[[a, -b], [b, a]]` over `F ⊗ ℝ`. -/
theorem hilbertGroupPoints_hilbertHom (z : ℂˣ) :
    (hilbertGroupPoints F (.of ℚ ℝ) ((hilbertHom F).toFun z) : Matrix (Fin 2) (Fin 2) (F ⊗[ℚ] ℝ)) =
      !![1 ⊗ₜ (z : ℂ).re, -(1 ⊗ₜ (z : ℂ).im); 1 ⊗ₜ (z : ℂ).im, 1 ⊗ₜ (z : ℂ).re] := by
  refine (((AlgebraFamily.tensor F).matrix (Fin 2)).coe_deligneHom_toFun (hilbertJ F)
    (hilbertJ_mul_self F) 1 (mul_one 1) ((one_mul _).trans (mul_one _).symm)
    (map_isUnit_matrix F) (fun _ _ _ _ u => (Group.isUnit u).map _) z).trans ?_
  have h1 : ∀ r : ℝ, ((AlgebraFamily.tensor F).matrix (Fin 2)).scalar (.of ℚ ℝ) r =
      Matrix.scalar (Fin 2) ((1 : F) ⊗ₜ[ℚ] r) := fun r => rfl
  rw [h1, h1, mul_one, sub_self, add_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hilbertJ]

/-- At every real place `h(a + b i)` is `[[a, -b], [b, a]]`. -/
theorem matrixRealPlaces_hilbertHom [NumberField F] [NumberField.IsTotallyReal F] (z : ℂˣ)
    (v : F →+* ℝ) :
    matrixRealPlaces F (Fin 2) ℝ (hilbertGroupPoints F (.of ℚ ℝ) ((hilbertHom F).toFun z)) v =
      !![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re] := by
  have h2 : ∀ r : ℝ, realPlaces F ℝ ((1 : F) ⊗ₜ[ℚ] r) v = r := fun r => by simp
  rw [hilbertGroupPoints_hilbertHom]
  ext i j
  rw [matrixRealPlaces_apply]
  fin_cases i <;> fin_cases j <;> simp [h2]

end ComplementaryLemmas.ShimuraClassical
