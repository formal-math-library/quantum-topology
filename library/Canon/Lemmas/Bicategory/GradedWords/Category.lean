import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The category of words of graded finite sets

Let `G` be an additive commutative group and `k` a field.  A *letter* is a finite set of pairs
of an element of `G`, the degree, and a natural number, a label: a basis of a finite-dimensional
`G`-graded vector space.  A *word* is a list of letters; it stands for the tensor product of its
letters.  A basis vector of a word is a *multi-index*: a list with one element of each letter,
and its degree is the sum of the degrees.  A morphism of words is a matrix over `k`, indexed by
the multi-indices of the source and of the target, whose entries between multi-indices of
different degrees vanish.

The matrices are given as functions on all lists which vanish outside the multi-indices.  So
the matrix of a morphism does not depend on the way in which its source and its target are
written as words, and the morphisms `eqToHom` between equal words have the matrix of an
identity.

## Main definitions

* `GradedWords.Word G k`: the words.
* `GradedWords.Ix l`: the finite set of the multi-indices of a word `l`.
* `GradedWords.Hom l l'`: the morphisms, with the category structure
  `GradedWords.instCategoryWord`, which is preadditive and linear over `k`.
-/

universe u v

open CategoryTheory

namespace GradedWords

section Degree

variable {G : Type u} [AddCommGroup G]

/-- The degree of a multi-index: the sum of the degrees of its elements. -/
def deg (x : List (G × ℕ)) : G :=
  (x.map Prod.fst).sum

/-- The empty multi-index has degree zero. -/
@[simp]
theorem deg_nil : deg ([] : List (G × ℕ)) = 0 :=
  rfl

/-- The degree of a multi-index with a new first element is the degree of that element plus the
degree of the rest. -/
@[simp]
theorem deg_cons (p : G × ℕ) (x : List (G × ℕ)) : deg (p :: x) = p.1 + deg x := by
  simp [deg]

/-- The degree of a concatenation of multi-indices is the sum of their degrees. -/
@[simp]
theorem deg_append (x y : List (G × ℕ)) : deg (x ++ y) = deg x + deg y := by
  simp [deg]

/-- The degree of a multi-index with one element is the degree of that element. -/
@[simp]
theorem deg_singleton (p : G × ℕ) : deg [p] = p.1 := by
  simp [deg]

end Degree

variable {G : Type u} [DecidableEq G]

/-- The finite set of the multi-indices of a list of letters: the lists with one element of
each letter. -/
def Ix : List (Finset (G × ℕ)) → Finset (List (G × ℕ))
  | [] => {[]}
  | a :: l => (a ×ˢ Ix l).image fun p => p.1 :: p.2

/-- The only multi-index of the empty list of letters is the empty list. -/
@[simp]
theorem mem_Ix_nil {x : List (G × ℕ)} : x ∈ Ix ([] : List (Finset (G × ℕ))) ↔ x = [] := by
  simp [Ix]

/-- The multi-indices of a list of letters with a new first letter `a` are the lists `p :: y` with
`p` in `a` and `y` a multi-index of the rest. -/
theorem mem_Ix_cons {a : Finset (G × ℕ)} {l : List (Finset (G × ℕ))} {x : List (G × ℕ)} :
    x ∈ Ix (a :: l) ↔ ∃ p ∈ a, ∃ y ∈ Ix l, x = p :: y := by
  rw [Ix, Finset.mem_image]
  constructor
  · rintro ⟨⟨p, y⟩, h, rfl⟩
    exact ⟨p, (Finset.mem_product.1 h).1, y, (Finset.mem_product.1 h).2, rfl⟩
  · rintro ⟨p, hp, y, hy, rfl⟩
    exact ⟨(p, y), Finset.mem_product.2 ⟨hp, hy⟩, rfl⟩

/-- A list `p :: y` is a multi-index of `a :: l` exactly when `p` lies in the letter `a` and `y` is
a multi-index of `l`. -/
theorem cons_mem_Ix_cons {a : Finset (G × ℕ)} {l : List (Finset (G × ℕ))} {p : G × ℕ}
    {y : List (G × ℕ)} : p :: y ∈ Ix (a :: l) ↔ p ∈ a ∧ y ∈ Ix l := by
  rw [mem_Ix_cons]
  constructor
  · rintro ⟨q, hq, z, hz, h⟩
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    exact ⟨hq, hz⟩
  · rintro ⟨hp, hy⟩
    exact ⟨p, hp, y, hy, rfl⟩

/-- A multi-index of a list of letters has as many elements as the list has letters. -/
theorem length_eq_of_mem_Ix {l : List (Finset (G × ℕ))} {x : List (G × ℕ)} (h : x ∈ Ix l) :
    x.length = l.length := by
  induction l generalizing x with
  | nil => rw [mem_Ix_nil.1 h]; rfl
  | cons a l ih =>
    obtain ⟨p, -, y, hy, rfl⟩ := mem_Ix_cons.1 h
    rw [List.length_cons, List.length_cons, ih hy]

/-- The multi-indices of a concatenation of two lists of letters are the concatenations of a
multi-index of the first with a multi-index of the second. -/
theorem mem_Ix_append {l l' : List (Finset (G × ℕ))} {x : List (G × ℕ)} :
    x ∈ Ix (l ++ l') ↔ ∃ y ∈ Ix l, ∃ z ∈ Ix l', x = y ++ z := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
    rw [List.cons_append, mem_Ix_cons]
    constructor
    · rintro ⟨p, hp, w, hw, rfl⟩
      obtain ⟨y, hy, z, hz, rfl⟩ := ih.1 hw
      exact ⟨p :: y, cons_mem_Ix_cons.2 ⟨hp, hy⟩, z, hz, rfl⟩
    · rintro ⟨y', hy', z, hz, rfl⟩
      obtain ⟨p, hp, y, hy, rfl⟩ := mem_Ix_cons.1 hy'
      exact ⟨p, hp, y ++ z, ih.2 ⟨y, hy, z, hz, rfl⟩, rfl⟩

/-- The concatenation of a multi-index of `l` with a multi-index of `l'` is a multi-index of
`l ++ l'`. -/
theorem append_mem_Ix_append {l l' : List (Finset (G × ℕ))} {y z : List (G × ℕ)}
    (hy : y ∈ Ix l) (hz : z ∈ Ix l') : y ++ z ∈ Ix (l ++ l') :=
  mem_Ix_append.2 ⟨y, hy, z, hz, rfl⟩

/-- For a list `y` of the length of `l`, the concatenation `y ++ z` is a multi-index of `l ++ l'`
exactly when `y` is one of `l` and `z` is one of `l'`. -/
theorem append_mem_Ix_append_iff {l l' : List (Finset (G × ℕ))} {y z : List (G × ℕ)}
    (hy : y.length = l.length) : y ++ z ∈ Ix (l ++ l') ↔ y ∈ Ix l ∧ z ∈ Ix l' := by
  constructor
  · intro h
    obtain ⟨y', hy', z', hz', h⟩ := mem_Ix_append.1 h
    obtain ⟨rfl, rfl⟩ := List.append_inj h (hy.trans (length_eq_of_mem_Ix hy').symm)
    exact ⟨hy', hz'⟩
  · exact fun h => append_mem_Ix_append h.1 h.2

/-- The first part of a multi-index of `l ++ l'`, of the length of `l`, is a multi-index of `l`. -/
theorem take_mem_Ix {l l' : List (Finset (G × ℕ))} {x : List (G × ℕ)} (h : x ∈ Ix (l ++ l')) :
    x.take l.length ∈ Ix l := by
  obtain ⟨y, hy, z, -, rfl⟩ := mem_Ix_append.1 h
  rwa [← length_eq_of_mem_Ix hy, List.take_left]

/-- The rest of a multi-index of `l ++ l'`, after the first part of the length of `l`, is a
multi-index of `l'`. -/
theorem drop_mem_Ix {l l' : List (Finset (G × ℕ))} {x : List (G × ℕ)} (h : x ∈ Ix (l ++ l')) :
    x.drop l.length ∈ Ix l' := by
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_Ix_append.1 h
  rwa [← length_eq_of_mem_Ix hy, List.drop_left]

/-- A sum over the multi-indices of a composite word is a double sum. -/
theorem sum_Ix_append {M : Type*} [AddCommMonoid M] (l l' : List (Finset (G × ℕ)))
    (F : List (G × ℕ) → M) :
    ∑ u ∈ Ix (l ++ l'), F u = ∑ x ∈ Ix l, ∑ y ∈ Ix l', F (x ++ y) := by
  induction l generalizing F with
  | nil => simp [Ix]
  | cons a l ih =>
    have hinj : ∀ (m : List (Finset (G × ℕ))),
        Set.InjOn (fun p : (G × ℕ) × List (G × ℕ) => p.1 :: p.2) ↑(a ×ˢ Ix m) := by
      rintro m ⟨p, y⟩ - ⟨q, z⟩ - h
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      rfl
    rw [List.cons_append, Ix, Finset.sum_image (hinj _), Finset.sum_product, Ix,
      Finset.sum_image (hinj _), Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ih]
    rfl

/-- A sum over the multi-indices of the empty list of letters is the value at the empty list. -/
theorem sum_Ix_nil {M : Type*} [AddCommMonoid M] (F : List (G × ℕ) → M) :
    ∑ u ∈ Ix ([] : List (Finset (G × ℕ))), F u = F [] := by
  simp [Ix]

/-- A sum over the multi-indices of a word of one letter is a sum over the letter. -/
theorem sum_Ix_singleton {M : Type*} [AddCommMonoid M] (a : Finset (G × ℕ))
    (F : List (G × ℕ) → M) : ∑ u ∈ Ix [a], F u = ∑ p ∈ a, F [p] := by
  have hinj : Set.InjOn (fun p : (G × ℕ) × List (G × ℕ) => p.1 :: p.2)
      ↑(a ×ˢ Ix ([] : List (Finset (G × ℕ)))) := by
    rintro ⟨p, y⟩ - ⟨q, z⟩ - h
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    rfl
  rw [Ix, Finset.sum_image hinj, Finset.sum_product]
  simp [Ix]

variable [AddCommGroup G]

variable (G) in
/-- The words in the letters of `G`: the lists of finite sets of pairs of an element of `G` and
a natural number.  The field `k` of the matrices is part of the type. -/
def Word (_k : Type v) : Type u :=
  List (Finset (G × ℕ))

variable {k : Type v} [Field k]

/-- The word of a list of letters. -/
def Word.of (l : List (Finset (G × ℕ))) : Word G k :=
  l

/-- The list of the letters of a word. -/
def Word.letters (l : Word G k) : List (Finset (G × ℕ)) :=
  l

/-- A morphism of words: a matrix, indexed by the multi-indices of the source and of the
target, whose entries between multi-indices of different degrees vanish.  It is given as a
function on all pairs of lists that vanishes outside the multi-indices. -/
@[ext]
structure Hom (l l' : Word G k) where
  /-- The entries of the matrix. -/
  toFun : List (G × ℕ) → List (G × ℕ) → k
  supp : ∀ x y, toFun x y ≠ 0 → x ∈ Ix l.letters ∧ y ∈ Ix l'.letters ∧ deg x = deg y

namespace Hom

variable {l l' l'' : Word G k}

/-- The entries of the matrix of a morphism vanish in the rows that are not multi-indices of its
source. -/
theorem eq_zero_of_not_mem_left (S : Hom l l') {x : List (G × ℕ)} (hx : x ∉ Ix l.letters)
    (y : List (G × ℕ)) : S.toFun x y = 0 :=
  by_contra fun h => hx (S.supp x y h).1

/-- The entries of the matrix of a morphism vanish in the columns that are not multi-indices of its
target. -/
theorem eq_zero_of_not_mem_right (S : Hom l l') (x : List (G × ℕ)) {y : List (G × ℕ)}
    (hy : y ∉ Ix l'.letters) : S.toFun x y = 0 :=
  by_contra fun h => hy (S.supp x y h).2.1

/-- The entries of the matrix of a morphism vanish between lists of different degrees. -/
theorem eq_zero_of_deg_ne (S : Hom l l') {x y : List (G × ℕ)} (h : deg x ≠ deg y) :
    S.toFun x y = 0 :=
  by_contra fun h' => h (S.supp x y h').2.2

/-- Two morphisms are equal when their matrices have the same entries at the multi-indices. -/
theorem ext_valid {S T : Hom l l'}
    (h : ∀ x ∈ Ix l.letters, ∀ y ∈ Ix l'.letters, S.toFun x y = T.toFun x y) : S = T := by
  ext x y
  by_cases hx : x ∈ Ix l.letters
  · by_cases hy : y ∈ Ix l'.letters
    · exact h x hx y hy
    · rw [S.eq_zero_of_not_mem_right x hy, T.eq_zero_of_not_mem_right x hy]
  · rw [S.eq_zero_of_not_mem_left hx y, T.eq_zero_of_not_mem_left hx y]

/-- The identity matrix. -/
def id (l : Word G k) : Hom l l where
  toFun x y := if x = y ∧ x ∈ Ix l.letters then 1 else 0
  supp x y h := by
    have h' : x = y ∧ x ∈ Ix l.letters := by
      by_contra hn
      exact h (if_neg hn)
    obtain ⟨rfl, hx⟩ := h'
    exact ⟨hx, hx, rfl⟩

/-- The product of matrices. -/
def comp (S : Hom l l') (T : Hom l' l'') : Hom l l'' where
  toFun x z := ∑ y ∈ Ix l'.letters, S.toFun x y * T.toFun y z
  supp x z h := by
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 := S.supp x y (left_ne_zero_of_mul hy)
    have h2 := T.supp y z (right_ne_zero_of_mul hy)
    exact ⟨h1.1, h2.2.1, h1.2.2.trans h2.2.2⟩

end Hom

/-- The category of words: the morphisms are the matrices, composed by the matrix product. -/
instance instCategoryWord : Category (Word G k) where
  Hom l l' := Hom l l'
  id l := Hom.id l
  comp S T := Hom.comp S T
  id_comp {l l'} S := by
    apply Hom.ext_valid
    intro x hx y _
    simp only [Hom.comp, Hom.id]
    rw [Finset.sum_eq_single x]
    · simp [hx]
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h
      exact absurd hx h
  comp_id {l l'} S := by
    apply Hom.ext_valid
    intro x _ y hy
    simp only [Hom.comp, Hom.id]
    rw [Finset.sum_eq_single y]
    · simp [hy]
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd hy h
  assoc {l₁ l₂ l₃ l₄} S T U := by
    apply Hom.ext
    funext x z
    simp only [Hom.comp, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

variable {l l' l'' : Word G k}

/-- The matrix of the identity of a word has the entry `1` on the diagonal at the multi-indices of
the word and `0` elsewhere. -/
@[simp]
theorem id_toFun (l : Word G k) (x y : List (G × ℕ)) :
    (𝟙 l : l ⟶ l).toFun x y = if x = y ∧ x ∈ Ix l.letters then 1 else 0 :=
  rfl

/-- The matrix of a composite is the product of the matrices, summed over the multi-indices of the
middle word. -/
theorem comp_toFun (S : l ⟶ l') (T : l' ⟶ l'') (x z : List (G × ℕ)) :
    (S ≫ T).toFun x z = ∑ y ∈ Ix l'.letters, S.toFun x y * T.toFun y z :=
  rfl

/-- Two morphisms of words are equal when their matrices are. -/
theorem hom_ext {S T : l ⟶ l'} (h : S.toFun = T.toFun) : S = T :=
  Hom.ext h

/-- Two morphisms are equal when their matrices have the same entries at the multi-indices. -/
theorem hom_ext_valid {S T : l ⟶ l'}
    (h : ∀ x ∈ Ix l.letters, ∀ y ∈ Ix l'.letters, S.toFun x y = T.toFun x y) : S = T :=
  Hom.ext_valid h

/-- The matrix of the morphism of an equality of words is the identity matrix. -/
theorem eqToHom_toFun (h : l = l') : (eqToHom h).toFun = (𝟙 l : l ⟶ l).toFun := by
  subst h
  rfl

/-- Composing with the morphism of an equality of words on the left does not change the matrix. -/
@[simp]
theorem eqToHom_comp_toFun (h : l = l') (T : l' ⟶ l'') : (eqToHom h ≫ T).toFun = T.toFun := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

/-- Composing with the morphism of an equality of words on the right does not change the matrix. -/
@[simp]
theorem comp_eqToHom_toFun (S : l ⟶ l') (h : l' = l'') : (S ≫ eqToHom h).toFun = S.toFun := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

/-- Morphisms between words that are equal have the same matrix when the entries at the
multi-indices agree. -/
theorem toFun_eq_of_valid {m m' : Word G k} (S : l ⟶ l') (T : m ⟶ m') (h : l = m) (h' : l' = m')
    (hST : ∀ x ∈ Ix l.letters, ∀ y ∈ Ix l'.letters, S.toFun x y = T.toFun x y) :
    S.toFun = T.toFun := by
  subst h h'
  rw [hom_ext_valid hST]

/-- The condition on the entries of a matrix, in the form in which it is checked: the entry
vanishes when the first list is no multi-index of the source, the second none of the target,
or their degrees differ. -/
theorem Hom.supp_of_vanish {f : List (G × ℕ) → List (G × ℕ) → k}
    (hf : ∀ x y, ¬(x ∈ Ix l.letters ∧ y ∈ Ix l'.letters ∧ deg x = deg y) → f x y = 0) :
    ∀ x y, f x y ≠ 0 → x ∈ Ix l.letters ∧ y ∈ Ix l'.letters ∧ deg x = deg y :=
  fun x y h => by_contra fun hn => h (hf x y hn)

/-- The entry of the matrix of a morphism vanishes unless its row is a multi-index of the source,
its column one of the target, and the two have the same degree. -/
theorem Hom.vanish (S : l ⟶ l') (x y : List (G × ℕ))
    (h : ¬(x ∈ Ix l.letters ∧ y ∈ Ix l'.letters ∧ deg x = deg y)) : S.toFun x y = 0 :=
  by_contra fun hn => h (S.supp x y hn)

section Linear

instance : Zero (l ⟶ l') :=
  ⟨⟨fun _ _ => 0, fun _ _ h => absurd rfl h⟩⟩

instance : Add (l ⟶ l') :=
  ⟨fun S T => ⟨fun x y => S.toFun x y + T.toFun x y, Hom.supp_of_vanish fun x y h => by
    rw [S.vanish x y h, T.vanish x y h, add_zero]⟩⟩

instance : Neg (l ⟶ l') :=
  ⟨fun S => ⟨fun x y => -S.toFun x y, Hom.supp_of_vanish fun x y h => by
    rw [S.vanish x y h, neg_zero]⟩⟩

instance : Sub (l ⟶ l') :=
  ⟨fun S T => ⟨fun x y => S.toFun x y - T.toFun x y, Hom.supp_of_vanish fun x y h => by
    rw [S.vanish x y h, T.vanish x y h, sub_zero]⟩⟩

instance instSMulHom {R : Type*} [Monoid R] [DistribMulAction R k] : SMul R (l ⟶ l') :=
  ⟨fun r S => ⟨fun x y => r • S.toFun x y, Hom.supp_of_vanish fun x y h => by
    rw [S.vanish x y h, smul_zero]⟩⟩

/-- The matrix of the zero morphism is zero. -/
@[simp]
theorem zero_toFun (x y : List (G × ℕ)) : (0 : l ⟶ l').toFun x y = 0 :=
  rfl

/-- The matrix of a sum of morphisms is the sum of the matrices. -/
@[simp]
theorem add_toFun (S T : l ⟶ l') (x y : List (G × ℕ)) :
    (S + T).toFun x y = S.toFun x y + T.toFun x y :=
  rfl

/-- The matrix of the negative of a morphism is the negative of the matrix. -/
@[simp]
theorem neg_toFun (S : l ⟶ l') (x y : List (G × ℕ)) : (-S).toFun x y = -S.toFun x y :=
  rfl

/-- The matrix of a difference of morphisms is the difference of the matrices. -/
@[simp]
theorem sub_toFun (S T : l ⟶ l') (x y : List (G × ℕ)) :
    (S - T).toFun x y = S.toFun x y - T.toFun x y :=
  rfl

/-- The matrix of a scalar multiple of a morphism is the scalar multiple of the matrix. -/
@[simp]
theorem smul_toFun (r : k) (S : l ⟶ l') (x y : List (G × ℕ)) :
    (r • S).toFun x y = r * S.toFun x y :=
  rfl

/-- A morphism of words is determined by its matrix. -/
theorem toFun_injective : Function.Injective fun S : l ⟶ l' => S.toFun :=
  fun _ _ h => hom_ext h

instance : AddCommGroup (l ⟶ l') :=
  toFun_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module k (l ⟶ l') :=
  toFun_injective.module k ⟨⟨fun S : l ⟶ l' => S.toFun, rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl

/-- The matrix of a finite sum of morphisms is the sum of the matrices. -/
theorem sum_toFun {ι : Type*} (s : Finset ι) (S : ι → (l ⟶ l')) (x y : List (G × ℕ)) :
    (∑ i ∈ s, S i).toFun x y = ∑ i ∈ s, (S i).toFun x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_toFun, ih]

instance : Preadditive (Word G k) where
  add_comp _ _ _ S S' T := hom_ext <| by
    funext x z
    simp only [comp_toFun, add_toFun, add_mul, Finset.sum_add_distrib]
  comp_add _ _ _ S T T' := hom_ext <| by
    funext x z
    simp only [comp_toFun, add_toFun, mul_add, Finset.sum_add_distrib]

instance : Linear k (Word G k) where
  smul_comp _ _ _ r S T := hom_ext <| by
    funext x z
    simp only [comp_toFun, smul_toFun, Finset.mul_sum, mul_assoc]
  comp_smul _ _ _ S r T := hom_ext <| by
    funext x z
    simp only [comp_toFun, smul_toFun, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- The spaces of morphisms of words are finite-dimensional. -/
instance (l l' : Word G k) : FiniteDimensional k (l ⟶ l') := by
  let φ : (l ⟶ l') →ₗ[k] (↥(Ix l.letters) × ↥(Ix l'.letters) → k) :=
    { toFun := fun S p => S.toFun p.1.1 p.2.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective φ fun S T h => hom_ext_valid fun x hx y hy => ?_
  exact congrFun h (⟨x, hx⟩, ⟨y, hy⟩)

end Linear

end GradedWords
