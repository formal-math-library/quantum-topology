import Canon.Lemmas.CategoryTheory.GeneralLinearCoordinate
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Pairings of the coordinate spaces of the finite-dimensional rational vector spaces

Computations for the orthogonal and symplectic group schemes of the space `ℚⁿ` of the
finite-dimensional rational vector spaces, with the standard basis `eⱼ`:

* a pairing `b` of `ℚⁿ` has the Gram matrix `b (eᵢ ⊗ eⱼ)`; it is symmetric or skew-symmetric
  when its Gram matrix is; an invertible matrix `J` is the Gram matrix of the pairing of an
  isomorphism from `ℚⁿ` to its dual;
* the action of a matrix of coordinates `x` on `eⱼ` is `∑ eₖ ⊗ x (eᵏ ⊗ eⱼ)`, so that the
  pairing of two actions compares `Xᵀ * J * X` with `J` for the matrix of values `X` of `x` and
  the Gram matrix `J` of the pairing;
* the entries of `Xᵀ * J * X - J` for the matrix of coordinates `X` of the general linear group
  of `ℚⁿ`;
* the standard symplectic pairing of the plane, which a `2 × 2` matrix preserves if and only if
  its determinant is `1`;
* the product of two matrices of coordinates of `ℚⁿ`, and the identity matrix, at the
  `eⁱ ⊗ eⱼ`.
-/

noncomputable section

open CategoryTheory MonoidalCategory Module
open scoped MonObj TensorProduct ModuleCat.MonModuleEquivalenceAlgebra

namespace CategoryTheory.IsometryCoordinate

open GeneralLinearLine GeneralLinearCoordinate

/-- The vector `eⱼ` of the standard basis of `ℚⁿ`. -/
abbrev basisVec {n : ℕ} (j : Fin n) : Fin n → ℚ := Pi.basisFun ℚ (Fin n) j

/-- The Gram matrix of a pairing `b` of `ℚⁿ`: its values `b (eᵢ ⊗ eⱼ)`. -/
def gram {n : ℕ} (b : space n ⊗ space n ⟶ 𝟙_ (FGModuleCat.{0} ℚ)) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => (vecι.map b).hom (basisVec i ⊗ₜ[ℚ] basisVec j)

/-- The action on `eⱼ` of a morphism `x` out of `(ℚⁿ)* ⊗ ℚⁿ`: the coevaluation of `ℚⁿ` in front
of `eⱼ`, then `x` on the last two factors, is `∑ eₖ ⊗ x (eᵏ ⊗ eⱼ)`. -/
theorem action_apply {n : ℕ} (R : CommMon (ModuleCat.{0} ℚ))
    (x : vecι.obj ((space n)ᘁ ⊗ space n) ⟶ R.X) (j : Fin n) :
    (vecι.map ((λ_ (space n)).inv ≫ η_ (space n) (space n)ᘁ ▷ space n ≫
        (α_ (space n) (space n)ᘁ (space n)).hom) ≫
      Functor.OplaxMonoidal.δ vecι (space n) ((space n)ᘁ ⊗ space n) ≫
        vecι.obj (space n) ◁ x).hom (basisVec j) =
      ∑ k, basisVec k ⊗ₜ[ℚ] x.hom (coordTmul k j) := by
  change (vecι.obj (space n) ◁ x).hom
    ((TensorProduct.assoc ℚ (Fin n → ℚ) (Module.Dual ℚ (Fin n → ℚ)) (Fin n → ℚ))
      (LinearMap.rTensor (Fin n → ℚ) (coevaluation ℚ (Fin n → ℚ))
        ((TensorProduct.lid ℚ (Fin n → ℚ)).symm (basisVec j)))) = _
  rw [TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul, coevaluation_pi,
    TensorProduct.sum_tmul, map_sum]
  exact (map_sum (vecι.obj (space n) ◁ x).hom _ Finset.univ).trans
    (Finset.sum_congr rfl fun k _ => rfl)

/-- A morphism out of `ℚⁿ ⊗ ℚⁿ` is determined by its values at the `eᵢ ⊗ eⱼ`. -/
theorem hom_ext_tensor {n : ℕ} {M : ModuleCat.{0} ℚ}
    {f g : vecι.obj (space n) ⊗ vecι.obj (space n) ⟶ M}
    (h : ∀ i j, f.hom (basisVec i ⊗ₜ[ℚ] basisVec j) = g.hom (basisVec i ⊗ₜ[ℚ] basisVec j)) :
    f = g :=
  ModuleCat.hom_ext (((Pi.basisFun ℚ (Fin n)).tensorProduct (Pi.basisFun ℚ (Fin n))).ext
    fun p => by
      rw [Basis.tensorProduct_apply]
      exact h p.1 p.2)

/-- Two morphisms `ρ₁`, `ρ₂ : ℚⁿ ⟶ ℚⁿ ⊗ R` with `ρ₁ eᵢ = ∑ eₖ ⊗ r₁ k` and
`ρ₂ eⱼ = ∑ eₗ ⊗ r₂ l`, followed by a pairing `b` of the two copies of `ℚⁿ` and by the product of
the two copies of `R`, send `eᵢ ⊗ eⱼ` to `∑ b (eₖ ⊗ eₗ) • (r₁ k * r₂ l)`. -/
theorem pairing_mul_apply {n : ℕ} (R : CommMon (ModuleCat.{0} ℚ))
    (b : space n ⊗ space n ⟶ 𝟙_ (FGModuleCat.{0} ℚ))
    (ρ₁ ρ₂ : vecι.obj (space n) ⟶ vecι.obj (space n) ⊗ R.X) (r₁ r₂ : Fin n → R.X) (i j : Fin n)
    (h₁ : ρ₁.hom (basisVec i) = ∑ k, basisVec k ⊗ₜ[ℚ] r₁ k)
    (h₂ : ρ₂.hom (basisVec j) = ∑ l, basisVec l ⊗ₜ[ℚ] r₂ l) :
    ((ρ₁ ⊗ₘ ρ₂) ≫ tensorμ (vecι.obj (space n)) R.X (vecι.obj (space n)) R.X ≫
      ((Functor.LaxMonoidal.μ vecι (space n) (space n) ≫ vecι.map b ≫
        Functor.OplaxMonoidal.η vecι) ⊗ₘ μ[R.X]) ≫ (λ_ R.X).hom).hom
        (basisVec i ⊗ₜ[ℚ] basisVec j) = ∑ k, ∑ l, gram b k l • (r₁ k * r₂ l) := by
  change (λ_ R.X).hom.hom (((Functor.LaxMonoidal.μ vecι (space n) (space n) ≫ vecι.map b ≫
      Functor.OplaxMonoidal.η vecι) ⊗ₘ μ[R.X]).hom
    ((tensorμ (vecι.obj (space n)) R.X (vecι.obj (space n)) R.X).hom
      (ρ₁.hom (basisVec i) ⊗ₜ[ℚ] ρ₂.hom (basisVec j)))) = _
  rw [h₁, h₂, TensorProduct.sum_tmul]
  simp_rw [TensorProduct.tmul_sum]
  let F := (λ_ R.X).hom.hom ∘ₗ ((Functor.LaxMonoidal.μ vecι (space n) (space n) ≫ vecι.map b ≫
      Functor.OplaxMonoidal.η vecι) ⊗ₘ μ[R.X]).hom ∘ₗ
    (tensorμ (vecι.obj (space n)) R.X (vecι.obj (space n)) R.X).hom
  exact ((map_sum F _ Finset.univ).trans
    (Finset.sum_congr rfl fun k _ => map_sum F _ Finset.univ)).trans
      (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => rfl)

/-- A pairing `b` of `ℚⁿ` followed by the unit of a commutative algebra sends `eᵢ ⊗ eⱼ` to `1`
scaled by `b (eᵢ ⊗ eⱼ)`. -/
theorem pairing_unit_apply {n : ℕ} (R : CommMon (ModuleCat.{0} ℚ))
    (b : space n ⊗ space n ⟶ 𝟙_ (FGModuleCat.{0} ℚ)) (i j : Fin n) :
    (Functor.LaxMonoidal.μ vecι (space n) (space n) ≫ vecι.map b ≫
      Functor.OplaxMonoidal.η vecι ≫ η[R.X]).hom (basisVec i ⊗ₜ[ℚ] basisVec j) =
      gram b i j • (1 : R.X) := by
  change η[R.X].hom (gram b i j) = gram b i j • η[R.X].hom (1 : ℚ)
  rw [← map_smul, smul_eq_mul, mul_one]

/-- A morphism out of the tensor square of `ℚⁿ` in the finite-dimensional rational vector
spaces is determined by its values at the `eᵢ ⊗ eⱼ`. -/
theorem hom_ext_space_tensor {n : ℕ} {M : FGModuleCat.{0} ℚ} {f g : space n ⊗ space n ⟶ M}
    (h : ∀ i j, (vecι.map f).hom (basisVec i ⊗ₜ[ℚ] basisVec j) =
      (vecι.map g).hom (basisVec i ⊗ₜ[ℚ] basisVec j)) : f = g :=
  vecι.map_injective (hom_ext_tensor h)

/-- The isomorphism from `ℚⁿ` to its dual of an invertible matrix `J`: its pairing is
`b (eᵢ ⊗ eⱼ) = J i j`. -/
def formIso {n : ℕ} (J : Matrix (Fin n) (Fin n) ℚ) (hJ : J.det ≠ 0) : space n ≅ (space n)ᘁ :=
  ObjectProperty.isoMk _ (LinearEquiv.toModuleIso
    ((Matrix.toBilin' J).toDual (LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' J hJ)))

/-- The Gram matrix of the pairing of the isomorphism of an invertible matrix `J` is `J`. -/
theorem gram_formIso {n : ℕ} (J : Matrix (Fin n) (Fin n) ℚ) (hJ : J.det ≠ 0) :
    gram ((formIso J hJ).hom ▷ space n ≫ ε_ (space n) (space n)ᘁ) = J := by
  funext i j
  change contractLeft ℚ (Fin n → ℚ)
    (((Matrix.toBilin' J).toDual (LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' J hJ)
      (basisVec i)) ⊗ₜ[ℚ] basisVec j) = _
  rw [contractLeft_apply, LinearMap.BilinForm.toDual_def, basisVec, basisVec,
    Pi.basisFun_apply, Pi.basisFun_apply]
  exact Matrix.toBilin'_single J i j

/-- A pairing of `ℚⁿ` is symmetric if and only if its Gram matrix is symmetric. -/
theorem braiding_comp_eq_iff {n : ℕ} (b : space n ⊗ space n ⟶ 𝟙_ (FGModuleCat.{0} ℚ)) :
    (β_ (space n) (space n)).hom ≫ b = b ↔ (gram b).transpose = gram b := by
  constructor
  · intro h
    funext i j
    exact congrArg (fun f : space n ⊗ space n ⟶ 𝟙_ (FGModuleCat.{0} ℚ) =>
      (vecι.map f).hom (basisVec i ⊗ₜ[ℚ] basisVec j)) h
  · intro h
    exact hom_ext_space_tensor fun i j => congrFun (congrFun h i) j

/-- A pairing of `ℚⁿ` is skew-symmetric if and only if its Gram matrix is skew-symmetric. -/
theorem braiding_comp_eq_neg_iff {n : ℕ} (b : space n ⊗ space n ⟶ 𝟙_ (FGModuleCat.{0} ℚ)) :
    (β_ (space n) (space n)).hom ≫ b = -b ↔ (gram b).transpose = -gram b := by
  constructor
  · intro h
    funext i j
    exact congrArg (fun f : space n ⊗ space n ⟶ 𝟙_ (FGModuleCat.{0} ℚ) =>
      (vecι.map f).hom (basisVec i ⊗ₜ[ℚ] basisVec j)) h
  · intro h
    exact hom_ext_space_tensor fun i j => congrFun (congrFun h i) j

/-- The entries of `Xᵀ * J * X` for a rational matrix `J` and a matrix `X` with entries in a
rational algebra. -/
theorem transpose_mul_map_mul_apply {n : ℕ} {S : Type} [Ring S] [Algebra ℚ S]
    (J : Matrix (Fin n) (Fin n) ℚ) (X : Matrix (Fin n) (Fin n) S) (i j : Fin n) :
    (X.transpose * J.map (algebraMap ℚ S) * X) i j = ∑ k, ∑ l, J k l • (X k i * X l j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Algebra.smul_def, ← mul_assoc, ← Algebra.commutes (J k l) (X k i)]

/-- The image of the matrix `Xᵀ * J * X - J` under a homomorphism of rational algebras. -/
theorem map_transpose_mul_mul_sub {n : ℕ} {S T : Type} [Ring S] [Algebra ℚ S] [Ring T]
    [Algebra ℚ T] (f : S →ₐ[ℚ] T) (J : Matrix (Fin n) (Fin n) ℚ)
    (X : Matrix (Fin n) (Fin n) S) :
    (X.transpose * J.map (algebraMap ℚ S) * X - J.map (algebraMap ℚ S)).map f =
      (X.map f).transpose * J.map (algebraMap ℚ T) * X.map f - J.map (algebraMap ℚ T) := by
  have hJ : (J.map (algebraMap ℚ S)).map f = J.map (algebraMap ℚ T) := by
    funext i j
    exact f.commutes (J i j)
  rw [Matrix.map_sub f (fun a b => map_sub f a b), Matrix.map_mul, Matrix.map_mul, hJ,
    Matrix.transpose_map]

/-- The matrix of coordinates `X` in the quotient of the polynomials in the entries of two
`n × n` matrices `X`, `Y` by the ideal of the entries of `X * Y - 1` and `Y * X - 1`. -/
abbrev coordX (n : ℕ) : Matrix (Fin n) (Fin n) (Poly n ⧸ Ideal.span (relSet n)) :=
  (matX n).map (Ideal.Quotient.mk (Ideal.span (relSet n)))

/-- The entries of `Xᵀ * J * X - J`, for the matrix of coordinates `X` and a rational matrix
`J`. -/
def isometrySet {n : ℕ} (J : Matrix (Fin n) (Fin n) ℚ) : Set (Poly n ⧸ Ideal.span (relSet n)) :=
  {a | ∃ i j, a = ((coordX n).transpose *
    J.map (algebraMap ℚ (Poly n ⧸ Ideal.span (relSet n))) * coordX n -
      J.map (algebraMap ℚ (Poly n ⧸ Ideal.span (relSet n)))) i j}

/-- The matrix of the standard symplectic pairing of the plane. -/
def symplecticMatrix : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; -1, 0]

theorem det_symplecticMatrix : symplecticMatrix.det ≠ 0 := by
  simp [symplecticMatrix, Matrix.det_fin_two]

theorem transpose_symplecticMatrix : symplecticMatrix.transpose = -symplecticMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symplecticMatrix]

/-- A `2 × 2` matrix `X` with entries in a commutative rational algebra preserves the standard
symplectic pairing, `Xᵀ * J * X = J`, if and only if its determinant `X₀₀ X₁₁ - X₀₁ X₁₀`
is `1`. -/
theorem transpose_mul_symplecticMatrix_mul_eq_iff {S : Type} [CommRing S] [Algebra ℚ S]
    (X : Matrix (Fin 2) (Fin 2) S) :
    X.transpose * symplecticMatrix.map (algebraMap ℚ S) * X =
        symplecticMatrix.map (algebraMap ℚ S) ↔
      X 0 0 * X 1 1 - X 0 1 * X 1 0 = 1 := by
  constructor
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [symplecticMatrix, Matrix.mul_apply, Fin.sum_univ_two] at h01
    linear_combination h01
  · intro h
    ext i j
    fin_cases i <;> fin_cases j
    · simp [symplecticMatrix, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · simp [symplecticMatrix, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination h
    · simp [symplecticMatrix, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination -h
    · simp [symplecticMatrix, Matrix.mul_apply, Fin.sum_univ_two]
      ring

/-- The product of two matrices of coordinates of `ℚⁿ`, at `eⁱ ⊗ eⱼ`: the sum of the
`x (eⁱ ⊗ eₖ) ⊗ z (eᵏ ⊗ eⱼ)`. -/
theorem comul_tensor_coordTmul {n : ℕ} {M N : ModuleCat.{0} ℚ}
    (x : vecι.obj ((space n)ᘁ ⊗ space n) ⟶ M) (z : vecι.obj ((space n)ᘁ ⊗ space n) ⟶ N)
    (i j : Fin n) :
    (vecι.map (glComul (space n)) ≫ Functor.OplaxMonoidal.δ vecι _ _ ≫ (x ⊗ₘ z)).hom
      (coordTmul i j) = ∑ k, x.hom (coordTmul i k) ⊗ₜ[ℚ] z.hom (coordTmul k j) := by
  change (x ⊗ₘ z).hom ((vecι.map (glComul (space n))).hom (coordTmul i j)) = _
  rw [map_glComul_space]
  exact (map_sum (x ⊗ₘ z).hom (fun k => coordTmul i k ⊗ₜ[ℚ] coordTmul k j) Finset.univ).trans
    (Finset.sum_congr rfl fun k _ => rfl)

/-- The identity matrix of `ℚⁿ`: the evaluation sends `eⁱ ⊗ eⱼ` to `1` if `i = j` and to `0`
otherwise. -/
theorem evaluation_coordTmul {n : ℕ} (i j : Fin n) :
    (vecι.map (ε_ (space n) (space n)ᘁ) ≫ Functor.OplaxMonoidal.η vecι).hom (coordTmul i j) =
      if i = j then (1 : ℚ) else 0 := by
  change contractLeft ℚ (Fin n → ℚ) (coordTmul i j) = _
  rw [coordTmul, contractLeft_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  split_ifs with h h' h'
  · rfl
  · exact absurd h.symm h'
  · exact absurd h'.symm h
  · rfl

end CategoryTheory.IsometryCoordinate

end
