import Canon.Lemmas.Bicategory.GradedWords.Monoidal
import Mathlib.LinearAlgebra.BilinearMap

/-!
# The rows of the matrices of morphisms of words

A morphism of words sends the basis vector of a multi-index of its source to a vector with
coordinates indexed by lists: the row of its matrix.  A vector is a function on lists, and the
basis vector of a list `x` is `Pi.single x 1`.  The rows of a composite are the images of the
rows of its first factor under its second factor, and the rows of a Kronecker product are the
concatenation products of the rows of its factors.  With these rules a composite of matrices is
computed one factor after the other, on basis vectors.

## Main definitions

* `GradedWords.app T`: the linear map of vectors of a morphism `T`.
* `GradedWords.conc n`: the concatenation product of two vectors, the first of which has
  coordinates at lists of length `n`.
-/

universe u v

open CategoryTheory

namespace GradedWords

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]

variable {l l' l'' : Word G k}

/-- The linear map of vectors of a morphism of words: the basis vector of a multi-index of the
source goes to the row of the matrix. -/
def app (T : l ⟶ l') : (List (G × ℕ) → k) →ₗ[k] (List (G × ℕ) → k) where
  toFun ξ w := ∑ y ∈ Ix l.letters, ξ y * T.toFun y w
  map_add' ξ ζ := by
    funext w
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r ξ := by
    funext w
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

/-- The coordinate at `w` of the image of a vector under the linear map of a morphism is the sum
over the multi-indices `y` of the source of the coordinate at `y` times the entry of the matrix
at `y` and `w`. -/
theorem app_apply (T : l ⟶ l') (ξ : List (G × ℕ) → k) (w : List (G × ℕ)) :
    app T ξ w = ∑ y ∈ Ix l.letters, ξ y * T.toFun y w :=
  rfl

/-- A morphism sends the basis vector of a list to the row of its matrix. -/
@[simp]
theorem app_single (T : l ⟶ l') (y : List (G × ℕ)) : app T (Pi.single y 1) = T.toFun y := by
  funext w
  rw [app_apply]
  by_cases hy : y ∈ Ix l.letters
  · rw [Finset.sum_eq_single y]
    · rw [Pi.single_eq_same, one_mul]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, zero_mul]
    · intro h
      exact absurd hy h
  · rw [T.eq_zero_of_not_mem_left hy]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [Pi.single_eq_of_ne (fun h : b = y => hy (h ▸ hb)), zero_mul]

/-- The rows of a composite are the images of the rows of the first factor. -/
theorem comp_toFun_eq_app (S : l ⟶ l') (T : l' ⟶ l'') (x : List (G × ℕ)) :
    (S ≫ T).toFun x = app T (S.toFun x) :=
  rfl

/-- The linear map of a composite of morphisms is the composite of their linear maps. -/
theorem app_comp (S : l ⟶ l') (T : l' ⟶ l'') (ξ : List (G × ℕ) → k) :
    app (S ≫ T) ξ = app T (app S ξ) := by
  funext w
  simp only [app_apply, comp_toFun, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

/-- The row of an identity at a multi-index is the basis vector. -/
theorem id_toFun_eq_single {x : List (G × ℕ)} (hx : x ∈ Ix l.letters) :
    (𝟙 l : l ⟶ l).toFun x = Pi.single x 1 := by
  funext y
  rw [id_toFun, Pi.single_apply]
  by_cases h : x = y
  · subst h
    rw [if_pos ⟨rfl, hx⟩, if_pos rfl]
  · rw [if_neg fun h' => h h'.1, if_neg fun h' => h h'.symm]

/-- The row of the matrix of the morphism of an equality of words at a multi-index `x` is the basis
vector of `x`. -/
theorem eqToHom_toFun_eq_single (h : l = l') {x : List (G × ℕ)} (hx : x ∈ Ix l.letters) :
    (eqToHom h).toFun x = Pi.single x 1 := by
  rw [eqToHom_toFun, id_toFun_eq_single hx]

/-- Every row is the combination of the basis vectors of the target with its entries. -/
theorem toFun_eq_sum (T : l ⟶ l') (x : List (G × ℕ)) :
    T.toFun x = ∑ y ∈ Ix l'.letters, T.toFun x y • (Pi.single y 1 : List (G × ℕ) → k) := by
  funext w
  rw [Finset.sum_apply]
  by_cases hw : w ∈ Ix l'.letters
  · rw [Finset.sum_eq_single w]
    · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · intro b _ hb
      rw [Pi.smul_apply, Pi.single_eq_of_ne hb.symm, smul_zero]
    · intro h
      exact absurd hw h
  · rw [T.eq_zero_of_not_mem_right x hw]
    refine (Finset.sum_eq_zero fun b hb => ?_).symm
    rw [Pi.smul_apply, Pi.single_eq_of_ne (fun h : w = b => hw (h ▸ hb)), smul_zero]

/-- Two morphisms are equal when their matrices have the same rows at the multi-indices of the
source. -/
theorem hom_ext_row {S T : l ⟶ l'} (h : ∀ x ∈ Ix l.letters, S.toFun x = T.toFun x) : S = T :=
  hom_ext_valid fun x hx y _ => congrFun (h x hx) y

/-- Morphisms between words that are equal have the same matrix when their rows at the
multi-indices of the source agree. -/
theorem toFun_eq_of_row {m m' : Word G k} (S : l ⟶ l') (T : m ⟶ m') (h : l = m) (h' : l' = m')
    (hST : ∀ x ∈ Ix l.letters, S.toFun x = T.toFun x) : S.toFun = T.toFun :=
  toFun_eq_of_valid S T h h' fun x hx y _ => congrFun (hST x hx) y

/-- The concatenation product of two vectors: its coordinate at the concatenation of a list
`x` of length `n` and a list `y` is the product of the coordinates at `x` and at `y`. -/
def conc (n : ℕ) : (List (G × ℕ) → k) →ₗ[k] (List (G × ℕ) → k) →ₗ[k] (List (G × ℕ) → k) :=
  LinearMap.mk₂ k (fun ξ ζ w => ξ (w.take n) * ζ (w.drop n))
    (fun ξ ξ' ζ => by funext w; simp only [Pi.add_apply, add_mul])
    (fun r ξ ζ => by funext w; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc])
    (fun ξ ζ ζ' => by funext w; simp only [Pi.add_apply, mul_add])
    (fun r ξ ζ => by funext w; simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm])

omit [DecidableEq G] [AddCommGroup G] in
/-- The coordinate of the concatenation product of two vectors at a list `w` is the coordinate of
the first at the first `n` elements of `w` times the coordinate of the second at the rest. -/
theorem conc_apply (n : ℕ) (ξ ζ : List (G × ℕ) → k) (w : List (G × ℕ)) :
    conc n ξ ζ w = ξ (w.take n) * ζ (w.drop n) :=
  rfl

omit [AddCommGroup G] in
/-- The concatenation product of two basis vectors is the basis vector of the concatenation. -/
theorem conc_single_single {n : ℕ} {x : List (G × ℕ)} (hx : x.length = n) (y : List (G × ℕ)) :
    conc n (Pi.single x (1 : k)) (Pi.single y (1 : k)) = Pi.single (x ++ y) 1 := by
  funext w
  rw [conc_apply, Pi.single_apply, Pi.single_apply, Pi.single_apply]
  by_cases h : w = x ++ y
  · subst h
    rw [List.take_left' hx, List.drop_left' hx, if_pos rfl, if_pos rfl, if_pos rfl, mul_one]
  · rw [if_neg h]
    by_cases h1 : w.take n = x
    · have h2 : ¬w.drop n = y := fun h2 => h (by rw [← h1, ← h2, List.take_append_drop])
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

/-- The rows of a Kronecker product are the concatenation products of the rows. -/
theorem tensorHom_toFun_eq_conc {l₁ l₁' l₂ l₂' : Word G k} (S : l₁ ⟶ l₁') (T : l₂ ⟶ l₂')
    (u : List (G × ℕ)) :
    (tensorHom S T).toFun u = conc l₁'.letters.length (S.toFun (u.take l₁.letters.length))
      (T.toFun (u.drop l₁.letters.length)) :=
  rfl

/-- The row of the Kronecker product of two matrices at a concatenation `x ++ y`, with `x` of the
length of the first source, is the concatenation product of the rows of the factors at `x` and
`y`. -/
theorem tensorHom_toFun_append_eq_conc {l₁ l₁' l₂ l₂' : Word G k} (S : l₁ ⟶ l₁') (T : l₂ ⟶ l₂')
    {x : List (G × ℕ)} (hx : x.length = l₁.letters.length) (y : List (G × ℕ)) :
    (tensorHom S T).toFun (x ++ y) = conc l₁'.letters.length (S.toFun x) (T.toFun y) := by
  rw [tensorHom_toFun_eq_conc, List.take_left' hx, List.drop_left' hx]

end GradedWords
