import Canon.Lemmas.BMW.Datum
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The matrices of a Birman–Murakami–Wenzl braiding datum

For a braiding datum over a field `F` we form the matrices of the braiding `X` and of the
composite `E` of the cap and the cup, on the index type `ι × ι`, and the matrices of these
operators acting on the first two or the last two of three tensor factors, on the index type
`(ι × ι) × ι`. The coordinate relations of the datum become the relations of the
Birman–Murakami–Wenzl algebra in the Dubrovnik form: the quadratic relation, the absorption
relations `X E = E X = a⁻¹ E`, `E E = δ E`, the braid relation and the tangle relations
between neighbouring positions. The last part contains the relations between the braiding,
`E` and the charge that make the weighted trace a Markov trace.
-/

open Finset

namespace BMW

namespace Datum

variable {F : Type*} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι] (d : Datum F F ι)

/-- The matrix of the braiding. -/
def matX : Matrix (ι × ι) (ι × ι) F := Matrix.of fun p r => d.X p.1 p.2 r.1 r.2

/-- The matrix of the composite of the cap and the cup. -/
def matE : Matrix (ι × ι) (ι × ι) F := Matrix.of fun p r => d.C p.1 p.2 * d.D r.1 r.2

/-- The loop value `1 + (a - a⁻¹) / (q - q⁻¹)` of the datum. -/
def loopValue : F := 1 + (d.a - d.a⁻¹) / (d.q - d.q⁻¹)

/-- The quadratic relation of the braiding matrix. -/
theorem matX_mul_matX : d.matX * d.matX =
    1 + (d.q - d.q⁻¹) • d.matX - ((d.q - d.q⁻¹) * d.a⁻¹) • d.matE := by
  ext ⟨x, y⟩ ⟨u, v⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, matX, matE, Matrix.of_apply,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq]
  exact d.quad x y u v

/-- The braiding matrix absorbs into `E` on the left. -/
theorem matX_mul_matE : d.matX * d.matE = d.a⁻¹ • d.matE := by
  ext ⟨x, y⟩ ⟨u, v⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, matX, matE, Matrix.of_apply,
    Matrix.smul_apply, ← mul_assoc, ← Finset.sum_mul]
  rw [d.twist_cup x y]
  simp [mul_assoc]

/-- The braiding matrix absorbs into `E` on the right. -/
theorem matE_mul_matX : d.matE * d.matX = d.a⁻¹ • d.matE := by
  ext ⟨x, y⟩ ⟨u, v⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, matX, matE, Matrix.of_apply,
    Matrix.smul_apply, mul_assoc, ← Finset.mul_sum]
  rw [d.twist_cap u v]
  simp [mul_left_comm]

/-- The square of `E` is the loop value times `E`. -/
theorem matE_mul_matE : d.matE * d.matE = d.loopValue • d.matE := by
  ext ⟨x, y⟩ ⟨u, v⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, matE, Matrix.of_apply, Matrix.smul_apply,
    loopValue]
  have h := d.loop
  calc ∑ p, ∑ r, d.C x y * d.D p r * (d.C p r * d.D u v)
      = d.C x y * (∑ p, ∑ r, d.D p r * d.C p r) * d.D u v := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = _ := by rw [h]; simp; ring

/-- A matrix on pairs acting on the first two of three indices. -/
def matL (M : Matrix (ι × ι) (ι × ι) F) : Matrix ((ι × ι) × ι) ((ι × ι) × ι) F :=
  Matrix.of fun p r => if p.2 = r.2 then M p.1 r.1 else 0

/-- A matrix on pairs acting on the last two of three indices. -/
def matR (M : Matrix (ι × ι) (ι × ι) F) : Matrix ((ι × ι) × ι) ((ι × ι) × ι) F :=
  Matrix.of fun p r => if p.1.1 = r.1.1 then M (p.1.2, p.2) (r.1.2, r.2) else 0

/-- The cup on the first two of three indices. -/
def matC₁ : Matrix ((ι × ι) × ι) ι F :=
  Matrix.of fun p t => if p.2 = t then d.C p.1.1 p.1.2 else 0

/-- The cup on the last two of three indices. -/
def matC₂ : Matrix ((ι × ι) × ι) ι F :=
  Matrix.of fun p u => if p.1.1 = u then d.C p.1.2 p.2 else 0

/-- The cap on the first two of three indices. -/
def matD₁ : Matrix ι ((ι × ι) × ι) F :=
  Matrix.of fun w r => if w = r.2 then d.D r.1.1 r.1.2 else 0

/-- The cap on the last two of three indices. -/
def matD₂ : Matrix ι ((ι × ι) × ι) F :=
  Matrix.of fun x r => if x = r.1.1 then d.D r.1.2 r.2 else 0

/-- `E` on the first two indices is the cup on these indices after the cap. -/
theorem matL_matE : matL d.matE = d.matC₁ * d.matD₁ := by
  ext ⟨⟨x, y⟩, w⟩ ⟨⟨u, v⟩, t⟩
  simp [Matrix.mul_apply, matL, matE, matC₁, matD₁]

/-- `E` on the last two indices is the cup on these indices after the cap. -/
theorem matR_matE : matR d.matE = d.matC₂ * d.matD₂ := by
  ext ⟨⟨x, y⟩, w⟩ ⟨⟨u, v⟩, t⟩
  simp [Matrix.mul_apply, matR, matE, matC₂, matD₂]

/-- The first snake identity as a matrix product. -/
theorem matD₁_mul_matC₂ : d.matD₁ * d.matC₂ = 1 := by
  ext w u
  simp [Matrix.mul_apply, Fintype.sum_prod_type, matC₂, matD₁, Matrix.one_apply]
  rw [d.snake_DC]
  simp only [eq_comm]

/-- The second snake identity as a matrix product. -/
theorem matD₂_mul_matC₁ : d.matD₂ * d.matC₁ = 1 := by
  ext w u
  simp [Matrix.mul_apply, Fintype.sum_prod_type, matC₁, matD₂, Matrix.one_apply]
  rw [d.snake_CD']

/-- Two braidings move the cup from the first two indices to the last two. -/
theorem matL_mul_matR_mul_matC₁ : matL d.matX * matR d.matX * d.matC₁ = d.matC₂ := by
  ext ⟨⟨x, y⟩, w⟩ t
  simp [Matrix.mul_apply, Fintype.sum_prod_type, matL, matR, matX, matC₁, matC₂, Finset.sum_mul]
  rw [sum₃_swap, d.XXcup₁ x y w t]
  simp only [eq_comm]

/-- Two braidings move the cup from the last two indices to the first two. -/
theorem matR_mul_matL_mul_matC₂ : matR d.matX * matL d.matX * d.matC₂ = d.matC₁ := by
  ext ⟨⟨x, y⟩, w⟩ t
  simp [Matrix.mul_apply, Fintype.sum_prod_type, matL, matR, matX, matC₁, matC₂, Finset.sum_mul]
  rw [sum₃_swap, d.XXcup'₁ x y w t]
  simp only [eq_comm]

/-- Two braidings move the cap from the first two indices to the last two. -/
theorem matD₁_mul_matR_mul_matL : d.matD₁ * matR d.matX * matL d.matX = d.matD₂ := by
  ext w ⟨⟨u, v⟩, t⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, matL, matR, matX, matD₁, matD₂, Finset.sum_mul]
  rw [sum₃_swap, d.capXX₁ w u v t]
  simp only [eq_comm]

/-- Two braidings move the cap from the last two indices to the first two. -/
theorem matD₂_mul_matL_mul_matR : d.matD₂ * matL d.matX * matR d.matX = d.matD₁ := by
  ext w ⟨⟨u, v⟩, t⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, matL, matR, matX, matD₁, matD₂, Finset.sum_mul]
  rw [sum₃_swap, d.capXX'₁ w u v t]
  simp only [eq_comm]

/-- A braiding between a cap and a cup on the first two indices is the scalar `a`. -/
theorem matD₁_mul_matR_mul_matC₁ :
    d.matD₁ * matR d.matX * d.matC₁ = d.a • (1 : Matrix ι ι F) := by
  ext w t
  simp [Matrix.mul_apply, Fintype.sum_prod_type, matR, matX, matD₁, matC₁, Finset.sum_mul,
    Matrix.one_apply]
  rw [sum₃_swap, d.capXcup₃ w t]
  simp [eq_comm]

/-- A braiding between a cap and a cup on the last two indices is the scalar `a`. -/
theorem matD₂_mul_matL_mul_matC₂ :
    d.matD₂ * matL d.matX * d.matC₂ = d.a • (1 : Matrix ι ι F) := by
  ext w t
  simp [Matrix.mul_apply, Fintype.sum_prod_type, matL, matX, matD₂, matC₂, Finset.sum_mul,
    Matrix.one_apply]
  rw [sum₃_swap, d.capXcup'₃ w t]
  simp [eq_comm]

/-- The braid relation for the braiding matrix on three indices. -/
theorem matL_matX_braid : matL d.matX * matR d.matX * matL d.matX =
    matR d.matX * matL d.matX * matR d.matX := by
  ext ⟨⟨x, y⟩, w⟩ ⟨⟨u, v⟩, t⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, matL, matR, matX, Finset.sum_mul]
  rw [sum₃_swap]
  conv_rhs => rw [sum₃_swap]
  exact d.ybe x y w u v t

/-- The relation `E₁ E₂ E₁ = E₁`. -/
theorem matE_L_R_L : matL d.matE * matR d.matE * matL d.matE = matL d.matE := by
  rw [matL_matE, matR_matE]
  calc d.matC₁ * d.matD₁ * (d.matC₂ * d.matD₂) * (d.matC₁ * d.matD₁)
      = d.matC₁ * (d.matD₁ * d.matC₂) * (d.matD₂ * d.matC₁) * d.matD₁ := by
        simp only [Matrix.mul_assoc]
    _ = d.matC₁ * d.matD₁ := by
        rw [matD₁_mul_matC₂, matD₂_mul_matC₁, Matrix.mul_one, Matrix.mul_one]

/-- The relation `E₂ E₁ E₂ = E₂`. -/
theorem matE_R_L_R : matR d.matE * matL d.matE * matR d.matE = matR d.matE := by
  rw [matL_matE, matR_matE]
  calc d.matC₂ * d.matD₂ * (d.matC₁ * d.matD₁) * (d.matC₂ * d.matD₂)
      = d.matC₂ * (d.matD₂ * d.matC₁) * (d.matD₁ * d.matC₂) * d.matD₂ := by
        simp only [Matrix.mul_assoc]
    _ = d.matC₂ * d.matD₂ := by
        rw [matD₁_mul_matC₂, matD₂_mul_matC₁, Matrix.mul_one, Matrix.mul_one]

/-- The product `E₂ E₁` is the cup on the last two indices after the cap on the first two. -/
theorem matR_matE_mul_matL_matE : matR d.matE * matL d.matE = d.matC₂ * d.matD₁ := by
  rw [matL_matE, matR_matE]
  calc d.matC₂ * d.matD₂ * (d.matC₁ * d.matD₁)
      = d.matC₂ * (d.matD₂ * d.matC₁) * d.matD₁ := by simp only [Matrix.mul_assoc]
    _ = d.matC₂ * d.matD₁ := by rw [matD₂_mul_matC₁, Matrix.mul_one]

/-- The product `E₁ E₂` is the cup on the first two indices after the cap on the last two. -/
theorem matL_matE_mul_matR_matE : matL d.matE * matR d.matE = d.matC₁ * d.matD₂ := by
  rw [matL_matE, matR_matE]
  calc d.matC₁ * d.matD₁ * (d.matC₂ * d.matD₂)
      = d.matC₁ * (d.matD₁ * d.matC₂) * d.matD₂ := by simp only [Matrix.mul_assoc]
    _ = d.matC₁ * d.matD₂ := by rw [matD₁_mul_matC₂, Matrix.mul_one]

/-- The relation `X₁ X₂ E₁ = E₂ E₁`. -/
theorem matX_L_R_matE_L :
    matL d.matX * matR d.matX * matL d.matE = matR d.matE * matL d.matE := by
  rw [matR_matE_mul_matL_matE, matL_matE, ← Matrix.mul_assoc, matL_mul_matR_mul_matC₁]

/-- The relation `X₂ X₁ E₂ = E₁ E₂`. -/
theorem matX_R_L_matE_R :
    matR d.matX * matL d.matX * matR d.matE = matL d.matE * matR d.matE := by
  rw [matL_matE_mul_matR_matE, matR_matE, ← Matrix.mul_assoc, matR_mul_matL_mul_matC₂]

/-- The relation `E₁ X₂ X₁ = E₁ E₂`. -/
theorem matE_L_matX_R_L :
    matL d.matE * matR d.matX * matL d.matX = matL d.matE * matR d.matE := by
  rw [matL_matE_mul_matR_matE, matL_matE, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc d.matD₁, matD₁_mul_matR_mul_matL]

/-- The relation `E₂ X₁ X₂ = E₂ E₁`. -/
theorem matE_R_matX_L_R :
    matR d.matE * matL d.matX * matR d.matX = matR d.matE * matL d.matE := by
  rw [matR_matE_mul_matL_matE, matR_matE, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc d.matD₂, matD₂_mul_matL_mul_matR]

/-- The relation `E₁ X₂ E₁ = a E₁`. -/
theorem matE_L_matX_R_matE_L :
    matL d.matE * matR d.matX * matL d.matE = d.a • matL d.matE := by
  rw [matL_matE]
  calc d.matC₁ * d.matD₁ * matR d.matX * (d.matC₁ * d.matD₁)
      = d.matC₁ * (d.matD₁ * matR d.matX * d.matC₁) * d.matD₁ := by
        simp only [Matrix.mul_assoc]
    _ = d.a • (d.matC₁ * d.matD₁) := by
        rw [matD₁_mul_matR_mul_matC₁, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- The relation `E₂ X₁ E₂ = a E₂`. -/
theorem matE_R_matX_L_matE_R :
    matR d.matE * matL d.matX * matR d.matE = d.a • matR d.matE := by
  rw [matR_matE]
  calc d.matC₂ * d.matD₂ * matL d.matX * (d.matC₂ * d.matD₂)
      = d.matC₂ * (d.matD₂ * matL d.matX * d.matC₂) * d.matD₂ := by
        simp only [Matrix.mul_assoc]
    _ = d.a • (d.matC₂ * d.matD₂) := by
        rw [matD₂_mul_matL_mul_matC₂, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- The sum of the charges is the loop value. -/
theorem sum_μ : ∑ i, d.μ i = d.loopValue := by
  have h := d.loop'
  have h2 : ∀ i, ∑ j, d.C i j * d.D i j = d.μ i := fun i => by
    rw [d.charge i i]
    simp
  simp only [h2] at h
  rw [h, loopValue]
  simp

/-- The partial trace of the braiding against the charge is the scalar `a`. -/
theorem sum_X_mul_μ (x u : ι) : ∑ l, d.X x l u l * d.μ l = if x = u then d.a else 0 := by
  have h := d.capXcup' x u
  have h2 : ∑ i, ∑ j, ∑ l, d.C i j * d.D l j * d.X x l u i =
      ∑ i, ∑ l, (∑ j, d.C i j * d.D l j) * d.X x l u i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
  rw [h2] at h
  simp only [d.charge, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    smul_eq_mul, mul_one] at h
  simp only [mul_comm (d.X _ _ _ _), h, eq_comm]

/-- The partial trace of `E` against the charge is the identity. -/
theorem sum_C_mul_D_mul_μ (x u : ι) :
    ∑ l, d.C x l * d.D u l * d.μ l = if x = u then 1 else 0 := by
  have h1 : ∀ l, d.D u l * d.μ l = (d.μ u)⁻¹ * d.D u l := fun l => by
    have h := d.charge_D u l
    rw [smul_eq_mul] at h
    have hu := d.hμ u
    field_simp
    linear_combination h
  have h2 : ∀ l, d.C x l * d.D u l * d.μ l = (d.μ u)⁻¹ * (d.C x l * d.D u l) := fun l => by
    rw [mul_assoc, h1]
    ring
  simp only [h2, ← Finset.mul_sum, d.charge x u]
  split_ifs with hxu
  · subst hxu
    simp [d.hμ x]
  · simp

/-- The braiding matrix commutes with the charge on both indices. -/
theorem matX_mul_diagonal : d.matX * Matrix.diagonal (fun p : ι × ι => d.μ p.1 * d.μ p.2) =
    Matrix.diagonal (fun p : ι × ι => d.μ p.1 * d.μ p.2) * d.matX := by
  ext ⟨x, y⟩ ⟨u, v⟩
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have h := d.charge_X x y u v
  simp only [smul_eq_mul] at h
  simp only [matX, Matrix.of_apply]
  rw [h, mul_comm]

/-- The matrix `E` commutes with the charge on both indices. -/
theorem matE_mul_diagonal : d.matE * Matrix.diagonal (fun p : ι × ι => d.μ p.1 * d.μ p.2) =
    Matrix.diagonal (fun p : ι × ι => d.μ p.1 * d.μ p.2) * d.matE := by
  ext ⟨x, y⟩ ⟨u, v⟩
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have h1 := d.charge_C x y
  have h2 := d.charge_D u v
  simp only [smul_eq_mul] at h1 h2
  simp only [matE, Matrix.of_apply]
  calc d.C x y * d.D u v * (d.μ u * d.μ v) = d.C x y * (d.μ u * d.μ v * d.D u v) := by ring
    _ = d.μ x * d.μ y * d.C x y * d.D u v := by rw [h2, h1]
    _ = d.μ x * d.μ y * (d.C x y * d.D u v) := by ring

end Datum

end BMW
