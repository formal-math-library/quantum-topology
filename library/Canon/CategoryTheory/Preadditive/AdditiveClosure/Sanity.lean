import Canon.CategoryTheory.Preadditive.AdditiveClosure
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Tests for the additive closure

The matrix rules for morphisms between formal direct sums, the empty sum as a zero object, the
embedding of the category into its additive closure, and integer matrices as the additive closure
of the ring `ℤ` seen as a category with one object.
-/

namespace CategoryTheory.AdditiveClosure

universe v u

open Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A morphism `⊕_{j=1}^m O_j ⟶ ⊕_{i=1}^n O'_i` is a family of morphisms `O_j ⟶ O'_i` of `C`,
one for each pair of summands. -/
theorem hom_directSum {m n : ℕ} (O : Fin m → C) (O' : Fin n → C) :
    (directSum O ⟶ directSum O') = ((j : Fin m) → (i : Fin n) → (O j ⟶ O' i)) :=
  rfl

/-- Morphisms are added entrywise. -/
theorem add_apply {M N : AdditiveClosure C} (f g : M ⟶ N) (j : M.ι) (i : N.ι) :
    (f + g) j i = f j i + g j i :=
  rfl

/-- Composition follows matrix multiplication: the entry of a composite from the summand `k` to
the summand `i` is the sum over the middle summands `j` of the composites through `j`. -/
theorem comp_apply {M N K : AdditiveClosure C} (g : M ⟶ N) (f : N ⟶ K) (k : M.ι) (i : K.ι) :
    (g ≫ f) k i = ∑ j : N.ι, g k j ≫ f j i :=
  rfl

/-- The identity is the identity matrix: identities on the diagonal. -/
theorem id_apply_self (M : AdditiveClosure C) (j : M.ι) : (𝟙 M : M ⟶ M) j j = 𝟙 (M.X j) :=
  Mat_.id_apply_self M j

/-- The identity is the identity matrix: zeros off the diagonal. -/
theorem id_apply_of_ne (M : AdditiveClosure C) (j i : M.ι) (h : j ≠ i) : (𝟙 M : M ⟶ M) j i = 0 :=
  Mat_.id_apply_of_ne M j i h

/-- The empty sum is a zero object: it has exactly one morphism to and from every object. -/
theorem isZero_directSum_empty (O : Fin 0 → C) : IsZero (directSum O) := by
  refine ⟨fun N => ⟨⟨⟨0⟩, fun f => ?_⟩⟩, fun N => ⟨⟨⟨0⟩, fun f => ?_⟩⟩⟩
  · ext j
    exact j.elim0
  · ext j i
    exact i.elim0

/-- A one-term sum is the image of its summand under the embedding of `C`. -/
theorem directSum_one_hom (X Y : C) :
    (directSum (fun _ : Fin 1 => X) ⟶ directSum (fun _ : Fin 1 => Y)) =
      (Fin 1 → Fin 1 → (X ⟶ Y)) :=
  rfl

/-- The embedding of `C` into its additive closure is full and faithful: morphisms between
one-term sums are the morphisms of `C`. -/
theorem embedding_map_bijective (X Y : C) :
    Function.Bijective ((Mat_.embedding C).map : (X ⟶ Y) → _) :=
  ⟨(Mat_.embedding C).map_injective, (Mat_.embedding C).map_surjective⟩

/-- Every object of the additive closure is the direct sum, as a biproduct in that category, of
the images of its summands. -/
theorem nonempty_iso_biproduct (M : AdditiveClosure C) :
    Nonempty (M ≅ ⨁ fun j => (Mat_.embedding C).obj (M.X j)) :=
  ⟨Mat_.isoBiproductEmbedding M⟩

/-- The two-term sum of the one object of the ring `ℤ`, seen as a preadditive category. -/
def twoInt : AdditiveClosure (SingleObj ℤ) :=
  directSum fun _ : Fin 2 => SingleObj.star ℤ

/-- An endomorphism of `twoInt` from a `2 × 2` integer matrix. -/
def ofMatrix (A : Matrix (Fin 2) (Fin 2) ℤ) : twoInt ⟶ twoInt :=
  fun j i => A j i

/-- Composition of endomorphisms of the two-term sum over `ℤ` is a product of `2 × 2` integer
matrices: a value. -/
theorem ofMatrix_comp_ofMatrix :
    ofMatrix !![1, 2; 3, 4] ≫ ofMatrix !![0, 1; 1, 0] = ofMatrix !![2, 1; 4, 3] := by
  ext j i
  rw [comp_apply]
  fin_cases j <;> fin_cases i <;> rfl

/-- Composition in the other order gives another matrix: the two indices are not symmetric. -/
theorem ofMatrix_comp_ofMatrix' :
    ofMatrix !![0, 1; 1, 0] ≫ ofMatrix !![1, 2; 3, 4] = ofMatrix !![3, 4; 1, 2] := by
  ext j i
  rw [comp_apply]
  fin_cases j <;> fin_cases i <;> rfl

/-- The sum of two matrices over `ℤ`: a value. -/
theorem ofMatrix_add_ofMatrix :
    ofMatrix !![1, 2; 3, 4] + ofMatrix !![0, 1; 1, 0] = ofMatrix !![1, 3; 4, 4] := by
  ext j i
  rw [add_apply]
  fin_cases j <;> fin_cases i <;> rfl

/-- The two-term sum over `ℤ` is not a zero object: its identity is not zero. So the closure
has more than the empty sum. -/
theorem not_isZero_twoInt : ¬ IsZero twoInt := by
  intro h
  have h0 : (𝟙 twoInt : twoInt ⟶ twoInt) = 0 := h.eq_of_src _ _
  have h1 := congrFun (congrFun h0 (0 : Fin 2)) (0 : Fin 2)
  have h2 : (1 : ℤ) = 0 := (id_apply_self twoInt (0 : Fin 2)).symm.trans h1
  exact one_ne_zero h2

end CategoryTheory.AdditiveClosure
