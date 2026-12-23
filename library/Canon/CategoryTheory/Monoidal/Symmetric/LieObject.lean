import Canon.CategoryTheory.Monoidal.Symmetric.Super
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Subobject.Limits


noncomputable section

universe w v u

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [SymmetricCategory C]

def tensorCycle (L : C) : (L ⊗ L) ⊗ L ⟶ (L ⊗ L) ⊗ L :=
  (α_ L L L).hom ≫ (β_ L (L ⊗ L)).hom

class LieObj (L : C) where
  bracket : L ⊗ L ⟶ L
  skew : (𝟙 (L ⊗ L) + (β_ L L).hom) ≫ bracket = 0
  jacobi : (𝟙 ((L ⊗ L) ⊗ L) + tensorCycle L + tensorCycle L ≫ tensorCycle L) ≫
    bracket ▷ L ≫ bracket = 0

open scoped MonObj in
def MonObj.commutator (A : C) [MonObj A] : A ⊗ A ⟶ A :=
  μ[A] - (β_ A A).hom ≫ μ[A]

def glBracket (V : C) [HasRightDual V] : (V ⊗ Vᘁ) ⊗ (V ⊗ Vᘁ) ⟶ V ⊗ Vᘁ :=
  let m : (V ⊗ Vᘁ) ⊗ (V ⊗ Vᘁ) ⟶ V ⊗ Vᘁ := (α_ V Vᘁ (V ⊗ Vᘁ)).hom ≫ V ◁ (α_ Vᘁ V Vᘁ).inv ≫
    V ◁ (ε_ V Vᘁ ▷ Vᘁ) ≫ V ◁ (λ_ Vᘁ).hom
  m - (β_ _ _).hom ≫ m

def MonoidalCategory.tensorPowSwap (V : C) : (n : ℕ) → ℕ → (tensorPow V n ⟶ tensorPow V n)
  | n + 2, 0 =>
    (α_ V V (tensorPow V n)).inv ≫ (β_ V V).hom ▷ tensorPow V n ≫ (α_ V V (tensorPow V n)).hom
  | n + 1, i + 1 => V ◁ tensorPowSwap V n i
  | _, _ => 𝟙 _

def MonoidalCategory.exteriorPower [HasFiniteCoproducts C] [HasCokernels C] (V : C) (n : ℕ) : C :=
  cokernel (Sigma.desc fun i : Fin (n - 1) => 𝟙 (tensorPow V n) + tensorPowSwap V n i)

def MonoidalCategory.exteriorAlgebra [HasFiniteCoproducts C] [HasCokernels C]
    [HasCoproductsOfShape ℕ C] (V : C) : C :=
  ∐ fun n : ℕ => exteriorPower V n

variable [HasKernels C]

def orthogonalLieAlgebra (V : C) [HasRightDual V] (B : V ≅ Vᘁ)
    (_ : (β_ V V).hom ≫ B.hom ▷ V ≫ ε_ V Vᘁ = B.hom ▷ V ≫ ε_ V Vᘁ) : Subobject (V ⊗ Vᘁ) :=
  kernelSubobject (V ◁ B.inv ≫ (𝟙 (V ⊗ V) + (β_ V V).hom))

def symplecticLieAlgebra (V : C) [HasRightDual V] (B : V ≅ Vᘁ)
    (_ : (β_ V V).hom ≫ B.hom ▷ V ≫ ε_ V Vᘁ = -(B.hom ▷ V ≫ ε_ V Vᘁ)) : Subobject (V ⊗ Vᘁ) :=
  kernelSubobject (V ◁ B.inv ≫ (𝟙 (V ⊗ V) - (β_ V V).hom))

end CategoryTheory

variable {k : Type w} [Field k]

/-- A *Lie superalgebra* over the field `k` on a `k`-vector space `L` with a `ZMod 2`-grading
`L = 𝓛 0 ⊕ 𝓛 1` (even and odd part): a `k`-bilinear bracket that respects the grading,
`[𝓛 i, 𝓛 j] ⊆ 𝓛 (i + j)`, and satisfies for homogeneous `x`, `y`, `z` of degrees `|x|`, `|y|`,
`|z|` the graded skew-symmetry `[x, y] = -(-1)^{|x||y|} [y, x]` and the graded Jacobi identity
`(-1)^{|x||z|} [[x, y], z] + (-1)^{|y||x|} [[y, z], x] + (-1)^{|z||y|} [[z, x], y] = 0`, the
cyclic identity of the source multiplied by the sign `(-1)^{|x||z|}`.

The source's field has characteristic different from 2. The definition is kept for every field:
in characteristic 2, outside the source's setting, the two laws are asked as they stand, and they
then do not give `[x, x] = 0` for even `x`. -/
structure LieSuperalgebra {L : Type*} [AddCommGroup L] [Module k L] (𝓛 : ZMod 2 → Submodule k L)
    [DirectSum.Decomposition 𝓛] where
  bracket : L →ₗ[k] L →ₗ[k] L
  bracket_mem (i j : ZMod 2) (x y : L) : x ∈ 𝓛 i → y ∈ 𝓛 j → bracket x y ∈ 𝓛 (i + j)
  skew (i j : ZMod 2) (x y : L) : x ∈ 𝓛 i → y ∈ 𝓛 j →
    bracket x y = -((-1 : k) ^ (i.val * j.val) • bracket y x)
  jacobi (i j l : ZMod 2) (x y z : L) : x ∈ 𝓛 i → y ∈ 𝓛 j → z ∈ 𝓛 l →
    (-1 : k) ^ (i.val * l.val) • bracket (bracket x y) z +
      (-1 : k) ^ (j.val * i.val) • bracket (bracket y z) x +
        (-1 : k) ^ (l.val * j.val) • bracket (bracket z x) y = 0

namespace Matrix

variable (k) (m n : ℕ)

def superGrading (i : ZMod 2) : Submodule k (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) k) where
  carrier := {X | ∀ a b, Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) a +
    Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) b ≠ i → X a b = 0}
  add_mem' hX hY a b h := by simp only [add_apply, hX a b h, hY a b h, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c X hX a b h := by simp only [smul_apply, hX a b h, smul_zero]

variable {k m n}

def superBracket (X Y : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) k) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) k :=
  let odd : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) k → Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) k :=
    fun Z => fromBlocks 0 Z.toBlocks₁₂ Z.toBlocks₂₁ 0
  X * Y - Y * X + (2 : k) • (odd Y * odd X)

def orthosymplecticLieSuperalgebra (J₀ : Matrix (Fin m) (Fin m) k) (J₁ : Matrix (Fin n) (Fin n) k)
    (_ : (J₀.IsSymm ∧ J₁ᵀ = -J₁ ∨ J₀ᵀ = -J₀ ∧ J₁.IsSymm) ∧ IsUnit (fromBlocks J₀ 0 0 J₁).det) :
    Submodule k (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) k) where
  carrier := {X | superTranspose X * fromBlocks J₀ 0 0 J₁ + fromBlocks J₀ 0 0 J₁ * X = 0}
  add_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq] at hX hY ⊢
    have e : superTranspose (X + Y) = superTranspose X + superTranspose Y := by
      ext (a | a) (b | b) <;>
        simp only [superTranspose, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
          fromBlocks_apply₂₂, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, transpose_apply,
          neg_apply, add_apply, of_apply, neg_add]
    rw [e, add_mul, mul_add, add_add_add_comm, hX, hY, add_zero]
  zero_mem' := by
    have e : superTranspose (0 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) k) = 0 := by
      ext (a | a) (b | b) <;>
        simp only [superTranspose, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
          fromBlocks_apply₂₂, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, transpose_apply,
          neg_apply, zero_apply, of_apply, neg_zero]
    simp only [Set.mem_ofPred_eq, e, zero_mul, mul_zero, add_zero]
  smul_mem' c X hX := by
    simp only [Set.mem_ofPred_eq] at hX ⊢
    have e : superTranspose (c • X) = c • superTranspose X := by
      ext (a | a) (b | b) <;>
        simp only [superTranspose, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
          fromBlocks_apply₂₂, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, transpose_apply,
          neg_apply, smul_apply, of_apply, smul_neg]
    rw [e, smul_mul_assoc, mul_smul_comm, ← smul_add, hX, smul_zero]

end Matrix
