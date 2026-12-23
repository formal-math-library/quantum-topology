import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.Group
/-!
# Irreducible and completely reducible subgroups

For a subgroup `G` of the general linear group over an algebraically closed field: its cocharacters,
the parabolic subgroups and the centralisers that these give, and the irreducible and the completely
reducible subgroups of `G`, also in the sense of the adjoint representation.
-/

namespace Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k]

/-- The diagonal matrix with the entries `t ^ a i`. -/
def diagonalPow (a : n → ℤ) (t : kˣ) : GL n k :=
  ⟨diagonal fun i => ((t ^ a i : kˣ) : k), diagonal fun i => (((t ^ a i)⁻¹ : kˣ) : k),
    by rw [diagonal_mul_diagonal]; simp only [Units.mul_inv]; exact diagonal_one,
    by rw [diagonal_mul_diagonal]; simp only [Units.inv_mul]; exact diagonal_one⟩

@[simp] lemma coe_diagonalPow (a : n → ℤ) (t : kˣ) :
    ((diagonalPow a t : GL n k) : Matrix n n k) = diagonal fun i => ((t ^ a i : kˣ) : k) := rfl

/-- A cocharacter of the subgroup `G`, in the form `t ↦ g * diagonalPow a t * g⁻¹`. -/
structure Cocharacter [IsAlgClosed k] (G : Subgroup (GL n k)) where
  /-- The matrix `g` that conjugates the cocharacter into diagonal form. -/
  conj : GL n k
  /-- The exponents `a` of the diagonal form. -/
  weight : n → ℤ
  mem : ∀ t : kˣ, conj * diagonalPow weight t * conj⁻¹ ∈ G

namespace Cocharacter

variable [IsAlgClosed k] {G : Subgroup (GL n k)} (c : Cocharacter G)

/-- The elements of `G` that, conjugated like the cocharacter into its diagonal form, have the entry
zero at each `(i, j)` with `weight i < weight j`. -/
def parabolic : Subgroup G where
  carrier := {x | ((c.conj⁻¹ * (x : GL n k) * c.conj : GL n k) : Matrix n n k).BlockTriangular
    (-c.weight)}
  mul_mem' {x y} hx hy := by
    have h : c.conj⁻¹ * ((x * y : G) : GL n k) * c.conj =
        (c.conj⁻¹ * x * c.conj) * (c.conj⁻¹ * y * c.conj) := by
      simp only [Subgroup.coe_mul]; group
    show ((c.conj⁻¹ * ((x * y : G) : GL n k) * c.conj : GL n k) : Matrix n n k).BlockTriangular
      (-c.weight)
    rw [h, Units.val_mul]
    exact BlockTriangular.mul hx hy
  one_mem' := by
    show ((c.conj⁻¹ * ((1 : G) : GL n k) * c.conj : GL n k) : Matrix n n k).BlockTriangular
      (-c.weight)
    simp [blockTriangular_one]
  inv_mem' {x} hx := by
    have h : c.conj⁻¹ * ((x⁻¹ : G) : GL n k) * c.conj = (c.conj⁻¹ * x * c.conj)⁻¹ := by
      simp only [Subgroup.coe_inv]; group
    change ((c.conj⁻¹ * (x : GL n k) * c.conj : GL n k) : Matrix n n k).BlockTriangular
      (-c.weight) at hx
    show ((c.conj⁻¹ * ((x⁻¹ : G) : GL n k) * c.conj : GL n k) : Matrix n n k).BlockTriangular
      (-c.weight)
    rw [h, coe_units_inv]
    exact blockTriangular_inv_of_blockTriangular hx

/-- The centraliser in `G` of the image of the cocharacter. -/
def levi : Subgroup G :=
  Subgroup.centralizer
    (Set.range fun t : kˣ => (⟨c.conj * diagonalPow c.weight t * c.conj⁻¹, c.mem t⟩ : G))

@[simp] lemma mem_parabolic {x : G} : x ∈ c.parabolic ↔
    ((c.conj⁻¹ * (x : GL n k) * c.conj : GL n k) : Matrix n n k).BlockTriangular (-c.weight) :=
  Iff.rfl

end Cocharacter

variable [IsAlgClosed k] {G : Subgroup (GL n k)}

/-- The subgroup `H` lies in no proper subgroup of `G` that is the parabolic subgroup of a
cocharacter. -/
def IsIrreducibleSubgroup (H : Subgroup G) : Prop :=
  ∀ c : Cocharacter G, H ≤ c.parabolic → c.parabolic = ⊤

/-- Each parabolic subgroup of a cocharacter that contains `H` is also that of a cocharacter whose
image `H` centralises. -/
def IsCompletelyReducibleSubgroup (H : Subgroup G) : Prop :=
  ∀ c : Cocharacter G, H ≤ c.parabolic →
    ∃ μ : Cocharacter G, μ.parabolic = c.parabolic ∧ H ≤ μ.levi

variable (G) in
/-- The tangent space of `G` at the identity: the matrices that the differential at the identity of
each polynomial in the matrix entries which vanishes on `G` sends to zero. -/
def lieAlgebra : Submodule k (Matrix n n k) where
  carrier := {X | ∀ p : MvPolynomial (n × n) k,
    (∀ g ∈ G, MvPolynomial.eval (fun ij => (g : Matrix n n k) ij.1 ij.2) p = 0) →
      ∑ ij : n × n, MvPolynomial.eval (fun ij => (1 : Matrix n n k) ij.1 ij.2)
        (MvPolynomial.pderiv ij p) * X ij.1 ij.2 = 0}
  add_mem' {X Y} hX hY p hp := by
    simp only [add_apply, mul_add, Finset.sum_add_distrib, hX p hp, hY p hp, add_zero]
  zero_mem' p _ := by simp
  smul_mem' a X hX p hp := by
    simp only [smul_apply, smul_eq_mul, mul_left_comm _ a, ← Finset.mul_sum, hX p hp, mul_zero]

omit [IsAlgClosed k] in
@[simp] lemma mem_lieAlgebra {X : Matrix n n k} : X ∈ lieAlgebra G ↔ ∀ p : MvPolynomial (n × n) k,
    (∀ g ∈ G, MvPolynomial.eval (fun ij => (g : Matrix n n k) ij.1 ij.2) p = 0) →
      ∑ ij : n × n, MvPolynomial.eval (fun ij => (1 : Matrix n n k) ij.1 ij.2)
        (MvPolynomial.pderiv ij p) * X ij.1 ij.2 = 0 := Iff.rfl

/-- Conjugation by `H` preserves no subspaces of the tangent space of `G` other than zero and the
whole space. -/
def IsAdIrreducibleSubgroup (H : Subgroup G) : Prop :=
  ∀ W : Submodule k (Matrix n n k), W ≤ lieAlgebra G →
    (∀ h ∈ H, ∀ X ∈ W, ((h : GL n k) : Matrix n n k) * X * (((h : GL n k)⁻¹ : GL n k) :
      Matrix n n k) ∈ W) → W = ⊥ ∨ W = lieAlgebra G

/-- Each subspace of the tangent space of `G` that conjugation by `H` preserves has a complement
there that it preserves too. -/
def IsCompletelyAdReducibleSubgroup (H : Subgroup G) : Prop :=
  ∀ W : Submodule k (Matrix n n k), W ≤ lieAlgebra G →
    (∀ h ∈ H, ∀ X ∈ W, ((h : GL n k) : Matrix n n k) * X * (((h : GL n k)⁻¹ : GL n k) :
      Matrix n n k) ∈ W) →
    ∃ W' : Submodule k (Matrix n n k), W' ≤ lieAlgebra G ∧
      (∀ h ∈ H, ∀ X ∈ W', ((h : GL n k) : Matrix n n k) * X * (((h : GL n k)⁻¹ : GL n k) :
        Matrix n n k) ∈ W') ∧ W ⊓ W' = ⊥ ∧ W ⊔ W' = lieAlgebra G

variable (G) in
/-- The centraliser in `G` of every irreducible subgroup is the centre of `G`. -/
def HasPropertyCI : Prop :=
  ∀ H : Subgroup G, IsIrreducibleSubgroup H → Subgroup.centralizer (H : Set G) = Subgroup.center G

end Matrix.GeneralLinearGroup
