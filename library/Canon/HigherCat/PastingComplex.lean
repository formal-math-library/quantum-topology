import Canon.HigherCat.NUple
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The based chain complexes of pasting grids

A finite pasting scheme of globular cells determines a chain complex of free abelian groups,
with the cells as basis and the boundary of a cell equal to its target minus its source. Steiner
showed that, for loop-free schemes, the strict higher functors between the categories they
generate are the chain maps with nonnegative coefficients that preserve the augmentation, and
that the lax Gray tensor product is the tensor product of complexes.

This file builds these complexes for the schemes that index n-uple simplicial spaces, the grids
with `k₁` composable 1-cells in a row, above each of them the scheme of `(k₂, …, kₙ)`, and for
their tensor products with a single arrow.

## Main definitions

* `HigherCat.BasedComplex`: a finite graded basis with a boundary matrix; morphisms are the
  nonnegative, augmentation preserving chain maps.
* `HigherCat.BasedComplex.pasting n`: the functor sending a multi-index to its grid.
* `HigherCat.BasedComplex.withArrow`: the tensor product, on the right, with an arrow.
* `HigherCat.BasedComplex.endInclusion ε`: the inclusion at an end of the arrow.
-/

open CategoryTheory Matrix Kronecker
open scoped Simplicial

universe u

namespace HigherCat

/-- A finite graded set of cells with an integral boundary matrix. -/
def BasedComplex : Type 1 :=
  Σ c : Type, Fintype c × DecidableEq c × (c → ℕ) × Matrix c c ℤ

namespace BasedComplex

/-- The cells. -/
def cell (A : BasedComplex) : Type := A.1

instance (A : BasedComplex) : Fintype A.cell := A.2.1

instance (A : BasedComplex) : DecidableEq A.cell := A.2.2.1

/-- The dimension of a cell. -/
abbrev dim (A : BasedComplex) : A.cell → ℕ := A.2.2.2.1

/-- The coefficient of a cell in the boundary of another. -/
abbrev bdry (A : BasedComplex) : Matrix A.cell A.cell ℤ := A.2.2.2.2

/-- A chain map with nonnegative coefficients that preserves degrees and augmentations: the
image of each cell, as a row of coefficients. -/
def Hom (A B : BasedComplex) : Type :=
  {M : Matrix A.cell B.cell ℤ // (∀ a b, 0 ≤ M a b) ∧ (∀ a b, M a b ≠ 0 → B.dim b = A.dim a) ∧
    M * B.bdry = A.bdry * M ∧ ∀ a, A.dim a = 0 → ∑ b, M a b = 1}

namespace Hom

variable {A B : BasedComplex}

/-- The image of each cell, as a row of coefficients. -/
abbrev mat (f : Hom A B) : Matrix A.cell B.cell ℤ := f.1

theorem nonneg (f : Hom A B) : ∀ a b, 0 ≤ f.mat a b := f.2.1

theorem dim_eq (f : Hom A B) : ∀ a b, f.mat a b ≠ 0 → B.dim b = A.dim a := f.2.2.1

theorem bdry_comm (f : Hom A B) : f.mat * B.bdry = A.bdry * f.mat := f.2.2.2.1

theorem sum_eq_one (f : Hom A B) : ∀ a, A.dim a = 0 → ∑ b, f.mat a b = 1 := f.2.2.2.2

/-- A chain map from its matrix and the four conditions on it. -/
abbrev mk (mat : Matrix A.cell B.cell ℤ) (nonneg : ∀ a b, 0 ≤ mat a b)
    (dim_eq : ∀ a b, mat a b ≠ 0 → B.dim b = A.dim a) (bdry_comm : mat * B.bdry = A.bdry * mat)
    (sum_eq_one : ∀ a, A.dim a = 0 → ∑ b, mat a b = 1) : Hom A B :=
  ⟨mat, nonneg, dim_eq, bdry_comm, sum_eq_one⟩

@[simp] theorem mat_mk {M : Matrix A.cell B.cell ℤ} (h₁ : ∀ a b, 0 ≤ M a b)
    (h₂ : ∀ a b, M a b ≠ 0 → B.dim b = A.dim a) (h₃ : M * B.bdry = A.bdry * M)
    (h₄ : ∀ a, A.dim a = 0 → ∑ b, M a b = 1) : (mk M h₁ h₂ h₃ h₄).mat = M :=
  rfl

@[ext] theorem ext {f g : Hom A B} (h : f.mat = g.mat) : f = g := Subtype.ext h

end Hom

/-- The identity chain map. -/
def Hom.id (A : BasedComplex) : Hom A A := Hom.mk
  (mat := 1)
  (nonneg := fun a b => by rw [Matrix.one_apply]; split_ifs <;> simp)
  (dim_eq := fun a b h => by
    rw [Matrix.one_apply] at h
    split_ifs at h with e
    · rw [e]
    · exact absurd rfl h)
  (bdry_comm := by simp)
  (sum_eq_one := fun a _ => by simp [Matrix.one_apply])

/-- The composite of two chain maps. -/
def Hom.comp {A B C : BasedComplex} (f : Hom A B) (g : Hom B C) : Hom A C := Hom.mk
  (mat := f.mat * g.mat)
  (nonneg := fun a c => Finset.sum_nonneg fun b _ => mul_nonneg (f.nonneg a b) (g.nonneg b c))
  (dim_eq := fun a c h => by
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Matrix.mul_apply (M := f.mat) ▸ h)
    rw [g.dim_eq b c (right_ne_zero_of_mul hb), f.dim_eq a b (left_ne_zero_of_mul hb)])
  (bdry_comm := by rw [Matrix.mul_assoc, g.bdry_comm, ← Matrix.mul_assoc, f.bdry_comm,
    Matrix.mul_assoc])
  (sum_eq_one := fun a ha => by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun b _ => ?_).trans (f.sum_eq_one a ha)
    rw [← Finset.mul_sum]
    by_cases hb : f.mat a b = 0
    · simp [hb]
    · rw [g.sum_eq_one b ((f.dim_eq a b hb).trans ha), mul_one])

instance : Category BasedComplex where
  Hom := Hom
  id := Hom.id
  comp f g := f.comp g
  id_comp _ := Hom.ext (Matrix.one_mul _)
  comp_id _ := Hom.ext (Matrix.mul_one _)
  assoc _ _ _ := Hom.ext (Matrix.mul_assoc _ _ _)

@[ext] theorem hom_ext {A B : BasedComplex} {f g : A ⟶ B} (h : f.mat = g.mat) : f = g :=
  Hom.ext h

/-- The complex of one vertex. -/
@[reducible] def point : BasedComplex := ⟨Unit, inferInstance, inferInstance, fun _ => 0, 0⟩

/-! ### A row of suspended copies of a complex -/

variable {N M L : ℕ}

/-- The boundary of a suspended vertex in a row: the end of its edge minus the start. -/
def rowEnds (N : ℕ) (A : BasedComplex) : Matrix (Fin N × A.cell) (Fin (N + 1)) ℤ :=
  Matrix.of fun p v => if A.dim p.2 = 0 then
    (if v = p.1.succ then 1 else 0) - (if v = p.1.castSucc then 1 else 0) else 0

/-- `N` suspended copies of `A` composed in a row: the vertices `0, …, N` and, from `e` to
`e + 1`, one cell for each cell of `A`, of dimension one higher. -/
@[reducible] def row (N : ℕ) (A : BasedComplex) : BasedComplex :=
  ⟨Fin (N + 1) ⊕ Fin N × A.cell, inferInstance, inferInstance,
    Sum.elim (fun _ => 0) fun p => A.dim p.2 + 1,
    Matrix.fromBlocks 0 0 (rowEnds N A) ((1 : Matrix (Fin N) (Fin N) ℤ) ⊗ₖ A.bdry)⟩

/-- Whether the edge `e'` lies between the images of the ends of the edge `e`. -/
def edgeCoeff (θ : Fin (N + 1) →o Fin (M + 1)) (e : Fin N) (e' : Fin M) : ℤ :=
  (if θ e.castSucc ≤ e'.castSucc then 1 else 0) - (if θ e.succ ≤ e'.castSucc then 1 else 0)

theorem edgeCoeff_nonneg (θ : Fin (N + 1) →o Fin (M + 1)) (e : Fin N) (e' : Fin M) :
    0 ≤ edgeCoeff θ e e' := by
  have := θ.monotone (Fin.castSucc_le_succ e)
  unfold edgeCoeff
  split_ifs <;> omega

theorem sum_telescope (g : Fin (M + 1) → ℤ) (a : Fin (M + 1)) :
    ∑ e : Fin M, (if a ≤ e.castSucc then 1 else 0) * (g e.succ - g e.castSucc) =
      g (Fin.last M) - g a := by
  induction a using Fin.reverseInduction with
  | last => simp [Fin.last_le_iff, Fin.castSucc_ne_last]
  | cast i ih =>
    have key : ∀ e : Fin M, (if i.castSucc ≤ e.castSucc then (1 : ℤ) else 0) =
        (if e = i then 1 else 0) + if i.succ ≤ e.castSucc then 1 else 0 := by
      intro e
      simp only [Fin.le_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
    simp only [key, add_mul, Finset.sum_add_distrib, ih]
    simp

/-- Summing along the edges between the images of the ends of `e` telescopes. -/
theorem sum_edgeCoeff (θ : Fin (N + 1) →o Fin (M + 1)) (e : Fin N) (g : Fin (M + 1) → ℤ) :
    ∑ e', edgeCoeff θ e e' * (g e'.succ - g e'.castSucc) = g (θ e.succ) - g (θ e.castSucc) := by
  simp only [edgeCoeff, sub_mul, Finset.sum_sub_distrib, sum_telescope]
  ring

theorem edgeCoeff_id (e e' : Fin N) :
    edgeCoeff (OrderHom.id : Fin (N + 1) →o Fin (N + 1)) e e' = if e = e' then 1 else 0 := by
  simp only [edgeCoeff, OrderHom.id_coe, id, Fin.le_def, Fin.ext_iff, Fin.val_castSucc,
    Fin.val_succ]
  split_ifs <;> omega

theorem edgeCoeff_comp (θ : Fin (N + 1) →o Fin (M + 1)) (φ : Fin (M + 1) →o Fin (L + 1))
    (e : Fin N) (e'' : Fin L) :
    edgeCoeff (φ.comp θ) e e'' = ∑ e', edgeCoeff θ e e' * edgeCoeff φ e' e'' := by
  have h := sum_edgeCoeff θ e fun i => -(if φ i ≤ e''.castSucc then 1 else 0)
  simp only [neg_sub_neg] at h
  exact h.symm

variable {A B C : BasedComplex}

/-- The matrix of a map of vertices. -/
def vertexMat (θ : Fin (N + 1) → Fin (M + 1)) : Matrix (Fin (N + 1)) (Fin (M + 1)) ℤ :=
  Matrix.of fun v w => if θ v = w then 1 else 0

/-- The matrix sending each edge to the edges between the images of its ends. -/
def edgeMat (θ : Fin (N + 1) →o Fin (M + 1)) : Matrix (Fin N) (Fin M) ℤ :=
  Matrix.of (edgeCoeff θ)

theorem edgeMat_kronecker_mul_rowEnds (θ : Fin (N + 1) →o Fin (M + 1)) (f : A ⟶ B) :
    (edgeMat θ ⊗ₖ f.mat) * rowEnds M B = rowEnds N A * vertexMat θ := by
  ext ⟨e, a⟩ w
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, rowEnds,
    edgeMat, vertexMat, Matrix.of_apply]
  by_cases ha : A.dim a = 0
  · have hb : ∀ b (x : ℤ), f.mat a b * (if B.dim b = 0 then x else 0) = f.mat a b * x := by
      intro b x
      by_cases h : f.mat a b = 0
      · simp [h]
      · simp [(f.dim_eq a b h).trans ha]
    calc _ = ∑ e', edgeCoeff θ e e' * ((if w = e'.succ then 1 else 0) -
          (if w = e'.castSucc then 1 else 0)) * ∑ b, f.mat a b := by
          refine Finset.sum_congr rfl fun e' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [mul_assoc, hb]
          ring
      _ = _ := by
          rw [← Finset.sum_mul, f.sum_eq_one a ha, mul_one,
            sum_edgeCoeff θ e fun i => if w = i then (1 : ℤ) else 0]
          simp only [ha, if_true, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
            Finset.sum_ite_eq', Finset.mem_univ]
          simp only [eq_comm]
  · simp only [ha, if_false, zero_mul, Finset.sum_const_zero]
    refine Finset.sum_eq_zero fun e' _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases h : f.mat a b = 0
    · simp [h]
    · simp [(f.dim_eq a b h).trans_ne ha]

/-- The map of rows given by a map of vertices and a map of complexes: an edge goes to the
composite of the edges between the images of its ends. -/
def rowMap (θ : Fin (N + 1) →o Fin (M + 1)) (f : A ⟶ B) : row N A ⟶ row M B := Hom.mk
  (mat := Matrix.fromBlocks (vertexMat θ) 0 0 (edgeMat θ ⊗ₖ f.mat))
  (nonneg := by
    rintro (v | ⟨e, a⟩) (w | ⟨e', b⟩)
    · simp only [Matrix.fromBlocks_apply₁₁, vertexMat, Matrix.of_apply]
      split_ifs <;> simp
    · simp
    · simp
    · exact mul_nonneg (edgeCoeff_nonneg θ e e') (f.nonneg a b))
  (dim_eq := by
    rintro (v | ⟨e, a⟩) (w | ⟨e', b⟩) h
    · rfl
    · simp at h
    · simp at h
    · exact congrArg (· + 1) (f.dim_eq a b (right_ne_zero_of_mul h)))
  (bdry_comm := by
    change Matrix.fromBlocks (vertexMat θ) 0 0 (edgeMat θ ⊗ₖ f.mat) *
        Matrix.fromBlocks 0 0 (rowEnds M B) ((1 : Matrix (Fin M) (Fin M) ℤ) ⊗ₖ B.bdry) =
      Matrix.fromBlocks 0 0 (rowEnds N A) ((1 : Matrix (Fin N) (Fin N) ℤ) ⊗ₖ A.bdry) *
        Matrix.fromBlocks (vertexMat θ) 0 0 (edgeMat θ ⊗ₖ f.mat)
    refine (Matrix.fromBlocks_multiply _ _ _ _ _ _ _ _).trans
      (Eq.trans ?_ (Matrix.fromBlocks_multiply _ _ _ _ _ _ _ _).symm)
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      edgeMat_kronecker_mul_rowEnds, ← Matrix.mul_kronecker_mul, f.bdry_comm, Matrix.one_mul,
      Matrix.mul_one])
  (sum_eq_one := by
    rintro (v | ⟨e, a⟩) h
    · exact (Fintype.sum_sum_type _).trans (by simp [vertexMat])
    · exact absurd h (Nat.succ_ne_zero _))

theorem rowMap_id (N : ℕ) (A : BasedComplex) :
    rowMap (N := N) OrderHom.id (𝟙 A) = 𝟙 (row N A) := by
  have hV : vertexMat (OrderHom.id : Fin (N + 1) →o Fin (N + 1)) = 1 := by
    ext v w
    simp [vertexMat, Matrix.one_apply]
  have hE : edgeMat (OrderHom.id : Fin (N + 1) →o Fin (N + 1)) = 1 := by
    ext v w
    simp [edgeMat, edgeCoeff_id, Matrix.one_apply]
  apply hom_ext
  change Matrix.fromBlocks _ 0 0 (edgeMat OrderHom.id ⊗ₖ (1 : Matrix A.cell A.cell ℤ)) = 1
  rw [hV, hE, Matrix.one_kronecker_one, Matrix.fromBlocks_one]
  rfl

theorem rowMap_comp (θ : Fin (N + 1) →o Fin (M + 1)) (φ : Fin (M + 1) →o Fin (L + 1))
    (f : A ⟶ B) (g : B ⟶ C) : rowMap (φ.comp θ) (f ≫ g) = rowMap θ f ≫ rowMap φ g := by
  have hV : vertexMat (φ.comp θ) = vertexMat θ * vertexMat φ := by
    ext v w
    simp only [vertexMat, Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (θ v) (fun j _ hj => by simp [hj.symm]) (by simp)]
    simp
  have hE : edgeMat (φ.comp θ) = edgeMat θ * edgeMat φ := by
    ext v w
    simp [edgeMat, edgeCoeff_comp, Matrix.mul_apply]
  apply hom_ext
  change Matrix.fromBlocks (vertexMat (φ.comp θ)) 0 0 (edgeMat (φ.comp θ) ⊗ₖ (f.mat * g.mat)) =
    Matrix.fromBlocks (vertexMat θ) 0 0 (edgeMat θ ⊗ₖ f.mat) *
      Matrix.fromBlocks (vertexMat φ) 0 0 (edgeMat φ ⊗ₖ g.mat)
  rw [hV, hE, Matrix.mul_kronecker_mul]
  simp [Matrix.fromBlocks_multiply]

/-- Rows, functorially in their length and in the complex. -/
def rowFunctor : SimplexCategory × BasedComplex ⥤ BasedComplex where
  obj p := row p.1.len p.2
  map f := rowMap f.1.toOrderHom f.2
  map_id p := rowMap_id p.1.len p.2
  map_comp f g := rowMap_comp f.1.toOrderHom g.1.toOrderHom f.2 g.2

/-- The grid of a multi-index `(k₁, …, kₙ)`: a row of `k₁` suspended grids of `(k₂, …, kₙ)`, and
a single vertex when there is no direction. -/
def pasting : ∀ n, (Fin n → SimplexCategory) ⥤ BasedComplex
  | 0 => (Functor.const _).obj point
  | n + 1 => ((Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) 0).prod'
      (Functor.pi' (fun i : Fin n => Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) i.succ) ⋙
        pasting n)) ⋙ rowFunctor

/-! ### The tensor product with an arrow -/

/-- The signs `(-1) ^ dim` on the diagonal. -/
def signs (A : BasedComplex) : Matrix A.cell A.cell ℤ :=
  Matrix.diagonal fun a => (-1) ^ A.dim a

/-- The boundary of the arrow from the end `0` to the end `1`, indexed by `0`, `1` and the
arrow `2`. -/
def arrowBdry : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 0, 0; 0, 0, 0; -1, 1, 0]

theorem Hom.mat_mul_signs (f : Hom A B) : f.mat * B.signs = A.signs * f.mat := by
  ext a b
  simp only [signs, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : f.mat a b = 0
  · simp [h]
  · rw [f.dim_eq a b h, mul_comm]

/-- The tensor product `A ⊗ [1]` of a complex with an arrow: the cells are `a ⊗ 0`, `a ⊗ 1`
and, one dimension higher, `a ⊗ 2`, with the boundary of `a ⊗ 2` equal to that of `a` times the
arrow plus `(-1) ^ dim a` times `a ⊗ 1 - a ⊗ 0`. -/
def withArrow : BasedComplex ⥤ BasedComplex where
  obj A := ⟨A.cell × Fin 3, inferInstance, inferInstance,
    fun p => A.dim p.1 + if p.2 = 2 then 1 else 0,
    A.bdry ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℤ) + A.signs ⊗ₖ arrowBdry⟩
  map {A B} f := Hom.mk
      (mat := f.mat ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℤ))
      (nonneg := fun a b => mul_nonneg (f.nonneg _ _)
        (by rw [Matrix.one_apply]; split_ifs <;> simp))
      (dim_eq := by
        rintro ⟨a, i⟩ ⟨b, j⟩ h
        rw [Matrix.kroneckerMap_apply] at h
        obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h
        obtain rfl : i = j := by_contra fun e => h₂ (Matrix.one_apply_ne e)
        exact congrArg (· + _) (f.dim_eq a b h₁))
      (bdry_comm := by
        change f.mat ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℤ) *
            (B.bdry ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℤ) + B.signs ⊗ₖ arrowBdry) =
          (A.bdry ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℤ) + A.signs ⊗ₖ arrowBdry) *
            f.mat ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℤ)
        simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, f.bdry_comm,
          f.mat_mul_signs, Matrix.one_mul, Matrix.mul_one])
      (sum_eq_one := by
        rintro ⟨a, i⟩ h
        refine (Fintype.sum_prod_type _).trans ?_
        simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        exact f.sum_eq_one a (Nat.eq_zero_of_add_eq_zero_right h))
  map_id A := hom_ext (Matrix.one_kronecker_one)
  map_comp f g := hom_ext <| by
    change (f.mat * g.mat) ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℤ) =
      f.mat ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℤ) * g.mat ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℤ)
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- The matrix of the inclusion of a complex at the end `ε` of the arrow. -/
def endMat (A : BasedComplex) (ε : Fin 2) : Matrix A.cell (A.cell × Fin 3) ℤ :=
  Matrix.of fun a p => if p.2 = ε.castSucc then (1 : Matrix A.cell A.cell ℤ) a p.1 else 0

theorem endMat_mul (A B : BasedComplex) (ε : Fin 2) (M : Matrix A.cell B.cell ℤ)
    (D : Matrix (Fin 3) (Fin 3) ℤ) (a : A.cell) (p : B.cell × Fin 3) :
    (endMat A ε * (M ⊗ₖ D)) a p = M a p.1 * D ε.castSucc p.2 := by
  simp [endMat, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul]

theorem mul_endMat (A B : BasedComplex) (ε : Fin 2) (M : Matrix A.cell B.cell ℤ) :
    M * endMat B ε = endMat A ε * (M ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℤ)) := by
  ext a ⟨b, j⟩
  rw [endMat_mul]
  by_cases hj : j = ε.castSucc
  · simp [endMat, Matrix.mul_apply, Matrix.one_apply, hj]
  · simp [endMat, Matrix.mul_apply, Matrix.one_apply, hj, Ne.symm hj]

/-- The inclusion of a complex at the end `ε` of the arrow. -/
def endInclusion (ε : Fin 2) : 𝟭 BasedComplex ⟶ withArrow where
  app A := Hom.mk
      (mat := endMat A ε)
      (nonneg := fun a p => by
        obtain ⟨b, j⟩ := p
        change 0 ≤ if j = ε.castSucc then (1 : Matrix A.cell A.cell ℤ) a b else 0
        rw [Matrix.one_apply]
        split_ifs <;> simp)
      (dim_eq := by
        rintro a ⟨b, j⟩ h
        change (if j = ε.castSucc then (1 : Matrix A.cell A.cell ℤ) a b else 0) ≠ 0 at h
        rw [Matrix.one_apply] at h
        split_ifs at h with hj hb
        · subst hb hj
          change A.dim a + _ = _
          rw [if_neg (show ε.castSucc ≠ (2 : Fin 3) by revert ε; decide)]
          rfl
        · exact absurd rfl h
        · exact absurd rfl h)
      (bdry_comm := by
        change endMat A ε * (A.bdry ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℤ) + A.signs ⊗ₖ arrowBdry) =
          A.bdry * endMat A ε
        have h : ∀ j, arrowBdry ε.castSucc j = 0 := by fin_cases ε <;> decide
        rw [Matrix.mul_add, ← mul_endMat]
        ext a p
        simp [endMat_mul, h])
      (sum_eq_one := fun a _ => by
        change ∑ p : A.cell × Fin 3, endMat A ε a p = 1
        simp [endMat, Fintype.sum_prod_type, Matrix.one_apply])
  naturality A B f := hom_ext (mul_endMat A B ε f.mat)

/-- The globular nerve of a complex in `n` directions: its level at a multi-index is the discrete
space of the maps from the grid. -/
def nerve (n : ℕ) : BasedComplex ⥤ NUpleSimplicialSpace.{u} n :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (pasting n).op ⋙
    (Functor.whiskeringRight _ _ _).obj
      (uliftFunctor.{u, 0} ⋙ SimplicialObject.const (Type u))

end BasedComplex

end HigherCat
