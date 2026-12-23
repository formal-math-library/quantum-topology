import Canon.Lemmas.Bicategory.GradedWords.Braiding
import Canon.Lemmas.Bicategory.GradedWords.Deloop
import Canon.Lemmas.Bicategory.GradedWords.Dual

/-!
# The matrices of composite 2-morphisms of words

The source and the target of a 2-morphism of the 2-category of words are words, and the words
of a composite 2-morphism are concatenations with empty words in many places.  The matrix of a
2-morphism is a function of two lists and does not see how its words are written.  This file
gives the matrix of a composite 2-morphism as a product and a Kronecker product of functions,
indexed by finite sets of lists and by lengths, which `simp` brings to a normal form, and the
rules by which such a product is computed on basis vectors, one factor after the other.  The
basis vectors are concatenations of elements of the finite sets `Ix L` of the multi-indices of
lists of letters `L` and of their duals.

## Main definitions

* `GradedWords.idMat s`, `GradedWords.mulMat s F H`, `GradedWords.kronMat n n' F H`: the
  identity matrix, the product of two matrices and their Kronecker product, as functions.
* `GradedWords.rowMap s H`: the linear map of vectors of a matrix.
* `GradedWords.dualLetters L`: the letters of the dual of a word with the letters `L`.
* `GradedWords.cupMat`, `GradedWords.capMat`, `GradedWords.swapMat`, `GradedWords.swapInvMat`:
  the matrices of the coevaluation, the evaluation and the braiding and its inverse, as
  functions of the lists of letters.
-/

universe u v

open CategoryTheory Bicategory

namespace GradedWords

variable {G : Type u} [DecidableEq G] {k : Type v} [Field k]

section Functions

/-- The identity matrix of a finite set of lists. -/
def idMat (s : Finset (List (G × ℕ))) : List (G × ℕ) → List (G × ℕ) → k :=
  fun x y => if x = y ∧ x ∈ s then 1 else 0

/-- The linear map of vectors of a matrix `H` with rows indexed by the finite set `s`: the
basis vector of an element of `s` goes to its row. -/
def rowMap (s : Finset (List (G × ℕ))) (H : List (G × ℕ) → List (G × ℕ) → k) :
    (List (G × ℕ) → k) →ₗ[k] (List (G × ℕ) → k) where
  toFun ξ w := ∑ y ∈ s, ξ y * H y w
  map_add' ξ ζ := by
    funext w
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r ξ := by
    funext w
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

/-- The product of two matrices, the sum running over the finite set `s`. -/
def mulMat (s : Finset (List (G × ℕ))) (F H : List (G × ℕ) → List (G × ℕ) → k) :
    List (G × ℕ) → List (G × ℕ) → k :=
  fun x => rowMap s H (F x)

/-- The Kronecker product of two matrices, the first of which has rows at lists of length `n`
and columns at lists of length `n'`. -/
def kronMat (n n' : ℕ) (F H : List (G × ℕ) → List (G × ℕ) → k) :
    List (G × ℕ) → List (G × ℕ) → k :=
  fun u => conc n' (F (u.take n)) (H (u.drop n))

omit [DecidableEq G] in
/-- The coordinate at `w` of the image of a vector `ξ` under the linear map of a matrix `H` is the
sum over the rows `y` in `s` of `ξ y * H y w`. -/
theorem rowMap_apply (s : Finset (List (G × ℕ))) (H : List (G × ℕ) → List (G × ℕ) → k)
    (ξ : List (G × ℕ) → k) (w : List (G × ℕ)) : rowMap s H ξ w = ∑ y ∈ s, ξ y * H y w :=
  rfl

/-- A matrix sends the basis vector of an index of its rows to the row. -/
theorem rowMap_single {s : Finset (List (G × ℕ))} (H : List (G × ℕ) → List (G × ℕ) → k)
    {y : List (G × ℕ)} (hy : y ∈ s) : rowMap s H (Pi.single y 1) = H y := by
  funext w
  rw [rowMap_apply, Finset.sum_eq_single y]
  · rw [Pi.single_eq_same, one_mul]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, zero_mul]
  · intro h
    exact absurd hy h

/-- The row of an identity matrix at an index is the basis vector. -/
theorem idMat_row {s : Finset (List (G × ℕ))} {x : List (G × ℕ)} (hx : x ∈ s) :
    (idMat s x : List (G × ℕ) → k) = Pi.single x 1 := by
  funext y
  rw [idMat, Pi.single_apply]
  by_cases h : x = y
  · subst h
    rw [if_pos ⟨rfl, hx⟩, if_pos rfl]
  · rw [if_neg fun h' => h h'.1, if_neg fun h' => h h'.symm]

omit [DecidableEq G] in
/-- The rows of a product of matrices are the images of the rows of the first factor. -/
theorem mulMat_row (s : Finset (List (G × ℕ))) (F H : List (G × ℕ) → List (G × ℕ) → k)
    (x : List (G × ℕ)) : mulMat s F H x = rowMap s H (F x) :=
  rfl

omit [DecidableEq G] in
/-- The linear map of a product of matrices is the composite of the linear maps. -/
theorem rowMap_mulMat (s t : Finset (List (G × ℕ))) (F H : List (G × ℕ) → List (G × ℕ) → k)
    (ξ : List (G × ℕ) → k) : rowMap s (mulMat t F H) ξ = rowMap t H (rowMap s F ξ) := by
  funext w
  simp only [mulMat, rowMap_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

omit [DecidableEq G] in
/-- The rows of a Kronecker product are the concatenation products of the rows. -/
theorem kronMat_apply (n n' : ℕ) (F H : List (G × ℕ) → List (G × ℕ) → k) (u : List (G × ℕ)) :
    kronMat n n' F H u = conc n' (F (u.take n)) (H (u.drop n)) :=
  rfl

omit [DecidableEq G] in
/-- The concatenation product with a first factor that is a vector if `p` holds and zero if not is
the concatenation product if `p` holds and zero if not. -/
theorem conc_ite_left (n : ℕ) (p : Prop) [Decidable p] (ξ ζ : List (G × ℕ) → k) :
    conc n (if p then ξ else 0) ζ = if p then conc n ξ ζ else 0 := by
  split_ifs
  · rfl
  · rw [map_zero, LinearMap.zero_apply]

omit [DecidableEq G] in
/-- The concatenation product with a second factor that is a vector if `p` holds and zero if not is
the concatenation product if `p` holds and zero if not. -/
theorem conc_ite_right (n : ℕ) (p : Prop) [Decidable p] (ξ ζ : List (G × ℕ) → k) :
    conc n ξ (if p then ζ else 0) = if p then conc n ξ ζ else 0 := by
  split_ifs
  · rfl
  · rw [map_zero]

omit [DecidableEq G] in
/-- The image under the linear map of a matrix of a vector that is `ξ` if `p` holds and zero if not
is the image of `ξ` if `p` holds and zero if not. -/
theorem rowMap_ite (s : Finset (List (G × ℕ))) (H : List (G × ℕ) → List (G × ℕ) → k)
    (p : Prop) [Decidable p] (ξ : List (G × ℕ) → k) :
    rowMap s H (if p then ξ else 0) = if p then rowMap s H ξ else 0 := by
  split_ifs
  · rfl
  · rw [map_zero]

/-- The Kronecker product with the identity matrix of the empty word on the left. -/
theorem kronMat_idMat_nil (H : List (G × ℕ) → List (G × ℕ) → k) :
    kronMat 0 0 (idMat (Ix ([] : List (Finset (G × ℕ))))) H = H := by
  funext u v
  simp [kronMat, conc_apply, idMat]

end Functions

variable [AddCommGroup G]

section DualLetters

/-- The letters of the dual of a word with the letters `L`: the dual letters in the opposite
order. -/
def dualLetters (L : List (Finset (G × ℕ))) : List (Finset (G × ℕ)) :=
  (L.map dualLetter).reverse

omit [Field k] in
/-- The letters of the dual of a word. -/
theorem letters_dual (l : Word G k) : l.dual.letters = dualLetters l.letters :=
  rfl

/-- The dual of the empty list of letters is empty. -/
theorem dualLetters_nil : dualLetters ([] : List (Finset (G × ℕ))) = [] :=
  rfl

/-- The dual letters of a concatenation are the dual letters of the second list followed by those of
the first. -/
theorem dualLetters_append (L L' : List (Finset (G × ℕ))) :
    dualLetters (L ++ L') = dualLetters L' ++ dualLetters L := by
  rw [dualLetters, List.map_append, List.reverse_append]
  rfl

/-- The dual letters of the dual letters of a list are the letters of the list. -/
theorem dualLetters_dualLetters (L : List (Finset (G × ℕ))) :
    dualLetters (dualLetters L) = L :=
  Word.dual_dual (k := Unit) (Word.of L)

/-- The list of the dual letters has the length of the list of letters. -/
theorem length_dualLetters (L : List (Finset (G × ℕ))) : (dualLetters L).length = L.length := by
  simp [dualLetters]

end DualLetters

section Matrices

/-- The matrix of the coevaluation of a word, as a function of the list of its letters. -/
def cupMat (L : List (Finset (G × ℕ))) : List (G × ℕ) → List (G × ℕ) → k :=
  (cup (Word.of L : Word G k)).toFun

/-- The matrix of the evaluation of a word, as a function of the list of its letters. -/
def capMat (L : List (Finset (G × ℕ))) : List (G × ℕ) → List (G × ℕ) → k :=
  (cap (Word.of L : Word G k)).toFun

/-- The matrix of the braiding of two words, as a function of the lists of their letters. -/
def swapMat (c : Bichar G k) (L L' : List (Finset (G × ℕ))) :
    List (G × ℕ) → List (G × ℕ) → k :=
  (swap c (Word.of L) (Word.of L')).toFun

/-- The matrix of the inverse of the braiding of two words, as a function of the lists of their
letters. -/
def swapInvMat (c : Bichar G k) (L L' : List (Finset (G × ℕ))) :
    List (G × ℕ) → List (G × ℕ) → k :=
  (swapInv c (Word.of L) (Word.of L')).toFun

end Matrices

section Indices

variable {L L' : List (Finset (G × ℕ))}

omit [AddCommGroup G] in
/-- A multi-index of a list of letters has the length of the list. -/
theorem length_coe_Ix (a : ↥(Ix L)) : (a : List (G × ℕ)).length = L.length :=
  length_eq_of_mem_Ix a.2

omit [AddCommGroup G] in
/-- A concatenation which begins with a multi-index of `L` is a multi-index of `L ++ L'` when
its second part is a multi-index of `L'`. -/
theorem coe_append_mem_Ix_append (a : ↥(Ix L)) (y : List (G × ℕ)) :
    (a : List (G × ℕ)) ++ y ∈ Ix (L ++ L') ↔ y ∈ Ix L' := by
  rw [append_mem_Ix_append_iff (length_coe_Ix a), and_iff_right a.2]

omit [AddCommGroup G] in
/-- Two concatenations which begin with multi-indices of the same list are equal when their
parts are. -/
theorem coe_append_inj (a a' : ↥(Ix L)) (y y' : List (G × ℕ)) :
    (a : List (G × ℕ)) ++ y = ↑a' ++ y' ↔ a = a' ∧ y = y' := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := List.append_inj h ((length_coe_Ix a).trans (length_coe_Ix a').symm)
    exact ⟨Subtype.ext h1, h2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

omit [AddCommGroup G] in
/-- The first `L.length + m` entries of a concatenation which begins with a multi-index `a` of `L`
are `a` followed by the first `m` entries of the second part. -/
theorem take_coe_append_add (a : ↥(Ix L)) (y : List (G × ℕ)) (m : ℕ) :
    ((a : List (G × ℕ)) ++ y).take (L.length + m) = ↑a ++ y.take m := by
  rw [← length_coe_Ix a, List.take_length_add_append]

omit [AddCommGroup G] in
/-- The first `L.length` entries of a concatenation which begins with a multi-index `a` of `L` are
`a`. -/
theorem take_coe_append (a : ↥(Ix L)) (y : List (G × ℕ)) :
    ((a : List (G × ℕ)) ++ y).take L.length = ↑a :=
  List.take_left' (length_coe_Ix a)

omit [AddCommGroup G] in
/-- The first `L.length` entries of a multi-index of `L` are all its entries. -/
theorem take_coe (a : ↥(Ix L)) : (a : List (G × ℕ)).take L.length = ↑a :=
  List.take_of_length_le (length_coe_Ix a).le

omit [AddCommGroup G] in
/-- Dropping the first `L.length + m` entries of a concatenation which begins with a multi-index of
`L` drops the first `m` entries of the second part. -/
theorem drop_coe_append_add (a : ↥(Ix L)) (y : List (G × ℕ)) (m : ℕ) :
    ((a : List (G × ℕ)) ++ y).drop (L.length + m) = y.drop m := by
  rw [← length_coe_Ix a, List.drop_length_add_append]

omit [AddCommGroup G] in
/-- Dropping the first `L.length` entries of a concatenation which begins with a multi-index of `L`
leaves the second part. -/
theorem drop_coe_append (a : ↥(Ix L)) (y : List (G × ℕ)) :
    ((a : List (G × ℕ)) ++ y).drop L.length = y :=
  List.drop_left' (length_coe_Ix a)

omit [AddCommGroup G] in
/-- Dropping the first `L.length` entries of a multi-index of `L` leaves the empty list. -/
theorem drop_coe (a : ↥(Ix L)) : (a : List (G × ℕ)).drop L.length = [] :=
  List.drop_of_length_le (length_coe_Ix a).le

/-- The dual of a multi-index of `L` has the length of `L`. -/
theorem length_dualIx_coe (a : ↥(Ix L)) : (dualIx (a : List (G × ℕ))).length = L.length := by
  rw [length_dualIx, length_coe_Ix]

/-- The first `L.length + m` entries of a concatenation which begins with the dual of a multi-index
`a` of `L` are the dual of `a` followed by the first `m` entries of the second part. -/
theorem take_dualIx_coe_append_add (a : ↥(Ix L)) (y : List (G × ℕ)) (m : ℕ) :
    (dualIx (a : List (G × ℕ)) ++ y).take (L.length + m) = dualIx ↑a ++ y.take m := by
  rw [← length_dualIx_coe a, List.take_length_add_append]

/-- The first `L.length` entries of a concatenation which begins with the dual of a multi-index `a`
of `L` are the dual of `a`. -/
theorem take_dualIx_coe_append (a : ↥(Ix L)) (y : List (G × ℕ)) :
    (dualIx (a : List (G × ℕ)) ++ y).take L.length = dualIx ↑a :=
  List.take_left' (length_dualIx_coe a)

/-- The first `L.length` entries of the dual of a multi-index of `L` are all its entries. -/
theorem take_dualIx_coe (a : ↥(Ix L)) : (dualIx (a : List (G × ℕ))).take L.length = dualIx ↑a :=
  List.take_of_length_le (length_dualIx_coe a).le

/-- Dropping the first `L.length + m` entries of a concatenation which begins with the dual of a
multi-index of `L` drops the first `m` entries of the second part. -/
theorem drop_dualIx_coe_append_add (a : ↥(Ix L)) (y : List (G × ℕ)) (m : ℕ) :
    (dualIx (a : List (G × ℕ)) ++ y).drop (L.length + m) = y.drop m := by
  rw [← length_dualIx_coe a, List.drop_length_add_append]

/-- Dropping the first `L.length` entries of a concatenation which begins with the dual of a
multi-index of `L` leaves the second part. -/
theorem drop_dualIx_coe_append (a : ↥(Ix L)) (y : List (G × ℕ)) :
    (dualIx (a : List (G × ℕ)) ++ y).drop L.length = y :=
  List.drop_left' (length_dualIx_coe a)

/-- Dropping the first `L.length` entries of the dual of a multi-index of `L` leaves the empty
list. -/
theorem drop_dualIx_coe (a : ↥(Ix L)) : (dualIx (a : List (G × ℕ))).drop L.length = [] :=
  List.drop_of_length_le (length_dualIx_coe a).le

/-- The dual of a multi-index of a word is a multi-index of the dual word. -/
theorem dualIx_coe_mem_Ix_dualLetters (a : ↥(Ix L)) :
    dualIx (a : List (G × ℕ)) ∈ Ix (dualLetters L) :=
  dualIx_mem_Ix_dual (k := Unit) (l := Word.of L) a.2

/-- A concatenation which begins with the dual of a multi-index of `L` is a multi-index of the
concatenation of the dual of `L` and `L'` when its second part is a multi-index of `L'`. -/
theorem dualIx_coe_append_mem_Ix_append (a : ↥(Ix L)) (y : List (G × ℕ)) :
    dualIx (a : List (G × ℕ)) ++ y ∈ Ix (dualLetters L ++ L') ↔ y ∈ Ix L' :=
  coe_append_mem_Ix_append (L := dualLetters L) ⟨_, dualIx_coe_mem_Ix_dualLetters a⟩ y

omit [DecidableEq G] in
/-- The duals of two multi-indices are equal when the multi-indices are. -/
theorem dualIx_inj {x y : List (G × ℕ)} : dualIx x = dualIx y ↔ x = y :=
  dualIx_injective.eq_iff

/-- Two concatenations which begin with the duals of multi-indices of the same list are equal
when their parts are. -/
theorem dualIx_coe_append_inj (a a' : ↥(Ix L)) (y y' : List (G × ℕ)) :
    dualIx (a : List (G × ℕ)) ++ y = dualIx ↑a' ++ y' ↔ a = a' ∧ y = y' := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [length_dualIx, length_dualIx, length_coe_Ix,
      length_coe_Ix])
    exact ⟨Subtype.ext (dualIx_injective h1), h2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

omit [AddCommGroup G] in
/-- A property of the multi-indices of the empty word is a property of the empty list. -/
theorem forall_mem_Ix_nil {P : List (G × ℕ) → Prop} :
    (∀ x ∈ Ix ([] : List (Finset (G × ℕ))), P x) ↔ P [] := by
  simp only [mem_Ix_nil, forall_eq]

omit [AddCommGroup G] in
/-- A property of the multi-indices of a concatenation is a property of the concatenations of
multi-indices. -/
theorem forall_mem_Ix_append {P : List (G × ℕ) → Prop} :
    (∀ x ∈ Ix (L ++ L'), P x) ↔ ∀ a : ↥(Ix L), ∀ y ∈ Ix L', P (↑a ++ y) := by
  constructor
  · intro h a y hy
    exact h _ (append_mem_Ix_append a.2 hy)
  · intro h x hx
    obtain ⟨a, ha, y, hy, rfl⟩ := mem_Ix_append.1 hx
    exact h ⟨a, ha⟩ y hy

omit [AddCommGroup G] in
/-- A property of the multi-indices of a list of letters, as a property of the elements of the
finite set of the multi-indices. -/
theorem forall_mem_Ix {P : List (G × ℕ) → Prop} : (∀ x ∈ Ix L, P x) ↔ ∀ a : ↥(Ix L), P ↑a :=
  ⟨fun h a => h _ a.2, fun h x hx => h ⟨x, hx⟩⟩

/-- A property of the multi-indices of the dual of a word holds when it holds for the duals of
the multi-indices of the word. -/
theorem Ix_dualLetters_rec {P : ↥(Ix (dualLetters L)) → Prop}
    (h : ∀ a : ↥(Ix L), P ⟨dualIx ↑a, dualIx_coe_mem_Ix_dualLetters a⟩) : ∀ y, P y := by
  intro y
  have hy : dualIx (y : List (G × ℕ)) ∈ Ix L :=
    dualIx_mem_Ix_of_mem_dual (k := Unit) (l := Word.of L) y.2
  have h' := h ⟨_, hy⟩
  simpa only [dualIx_dualIx] using h'

variable {l : Word G k}

/-- An entry of the matrix of a morphism of words.  It stands for `T.toFun x y` in a row that
has been written as a combination of basis vectors. -/
def Hom.entry {l' : Word G k} (T : l ⟶ l') (x y : List (G × ℕ)) : k :=
  T.toFun x y

/-- The rows of a morphism of words at the multi-indices of its source, as combinations of the
basis vectors of the multi-indices of its target. -/
theorem toFun_coe_eq_sum {l' : Word G k} (T : l ⟶ l') (a : ↥(Ix l.letters)) :
    T.toFun ↑a = ∑ b : ↥(Ix l'.letters),
      T.entry ↑a ↑b • (Pi.single (b : List (G × ℕ)) 1 : List (G × ℕ) → k) := by
  conv_lhs => rw [toFun_eq_sum T ↑a]
  exact (Finset.sum_coe_sort (Ix l'.letters)
    fun b => T.toFun ↑a b • (Pi.single b 1 : List (G × ℕ) → k)).symm

/-- The rows of a morphism of words whose target is a concatenation of two words, as
combinations of the basis vectors of the concatenated multi-indices of the target. -/
theorem toFun_eq_sum_append {l' : Word G k} (T : l ⟶ l') {L₁ L₂ : List (Finset (G × ℕ))}
    (hl' : l'.letters = L₁ ++ L₂) (u : List (G × ℕ)) :
    T.toFun u = ∑ x : ↥(Ix L₁), ∑ y : ↥(Ix L₂),
      T.entry u ((x : List (G × ℕ)) ++ ↑y) •
        (Pi.single ((x : List (G × ℕ)) ++ ↑y) 1 : List (G × ℕ) → k) := by
  conv_lhs => rw [toFun_eq_sum T, hl', sum_Ix_append]
  rw [Finset.sum_coe_sort (Ix L₁) fun x => ∑ y : ↥(Ix L₂),
    T.entry u (x ++ (y : List (G × ℕ))) •
      (Pi.single (x ++ (y : List (G × ℕ))) 1 : List (G × ℕ) → k)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_coe_sort (Ix L₂) fun y =>
    T.entry u (x ++ y) • (Pi.single (x ++ y) 1 : List (G × ℕ) → k)]
  rfl

omit [AddCommGroup G] in
/-- A sum over the multi-indices of a list of letters with exactly one multi-index is the value
at that multi-index. -/
theorem sum_subtype_of_Ix_eq_singleton {L : List (Finset (G × ℕ))} {x : List (G × ℕ)}
    (hL : Ix L = {x}) {M : Type*} [AddCommMonoid M] (F : ↥(Ix L) → M) :
    ∑ a, F a = F ⟨x, hL ▸ Finset.mem_singleton_self x⟩ :=
  Fintype.sum_eq_single _ fun b hb =>
    absurd (Subtype.ext (Finset.mem_singleton.1 (hL ▸ b.2))) hb

/-- Two morphisms of words are equal when their matrices have the same rows at the
multi-indices of the source. -/
theorem hom_ext_coe {l' : Word G k} {S T : l ⟶ l'}
    (h : ∀ x : ↥(Ix l.letters), S.toFun ↑x = T.toFun ↑x) : S = T :=
  hom_ext_row fun x hx => h ⟨x, hx⟩

end Indices

section Rows

variable (l : Word G k)

/-- The row of the coevaluation of a word. -/
theorem cupMat_row :
    cupMat l.letters [] = ∑ a : ↥(Ix l.letters),
      (Pi.single ((a : List (G × ℕ)) ++ dualIx ↑a) 1 : List (G × ℕ) → k) := by
  rw [Finset.sum_coe_sort (Ix l.letters)
    fun a => (Pi.single (a ++ dualIx a) 1 : List (G × ℕ) → k)]
  exact cup_toFun_nil l

/-- The row of the coevaluation of the dual of a word. -/
theorem cupMat_dual_row :
    cupMat (dualLetters l.letters) [] = ∑ a : ↥(Ix l.letters),
      (Pi.single (dualIx (a : List (G × ℕ)) ++ ↑a) 1 : List (G × ℕ) → k) := by
  rw [Finset.sum_coe_sort (Ix l.letters)
    fun a => (Pi.single (dualIx a ++ a) 1 : List (G × ℕ) → k)]
  have h := cup_toFun_nil l.dual
  rw [sum_Ix_dual] at h
  simp only [dualIx_dualIx] at h
  exact h

/-- The row of the coevaluation of the empty word. -/
theorem cupMat_nil_row :
    (cupMat ([] : List (Finset (G × ℕ))) [] : List (G × ℕ) → k) = Pi.single [] 1 := by
  have h := cup_toFun_nil (Word.nil : Word G k)
  rw [Word.letters_nil, sum_Ix_nil] at h
  exact h

/-- The row of the evaluation of the empty word. -/
theorem capMat_nil_row :
    (capMat ([] : List (Finset (G × ℕ))) [] : List (G × ℕ) → k) = Pi.single [] 1 := by
  have h := cap_toFun_append (G := G) (k := k) (l := Word.nil) (y := []) (x := [])
    (mem_Ix_nil.2 rfl) (mem_Ix_nil.2 rfl)
  rw [dualIx_nil, if_pos rfl] at h
  exact h

/-- The row of the coevaluation of a concatenation of two words. -/
theorem cupMat_append_row (l' : Word G k) :
    cupMat (l.letters ++ l'.letters) [] = ∑ a : ↥(Ix l.letters), ∑ b : ↥(Ix l'.letters),
      (Pi.single ((a : List (G × ℕ)) ++ ((b : List (G × ℕ)) ++
        (dualIx (b : List (G × ℕ)) ++ dualIx (a : List (G × ℕ))))) 1 : List (G × ℕ) → k) := by
  have h := cup_toFun_nil (l.append l')
  rw [Word.letters_append, sum_Ix_append] at h
  rw [Finset.sum_coe_sort (Ix l.letters) fun a => ∑ b : ↥(Ix l'.letters),
    (Pi.single (a ++ ((b : List (G × ℕ)) ++ (dualIx (b : List (G × ℕ)) ++ dualIx a))) 1 :
      List (G × ℕ) → k)]
  refine h.trans (Finset.sum_congr rfl fun a _ => ?_)
  rw [Finset.sum_coe_sort (Ix l'.letters) fun b =>
    (Pi.single (a ++ (b ++ (dualIx b ++ dualIx a))) 1 : List (G × ℕ) → k)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [dualIx_append, List.append_assoc]

variable {l}

/-- The rows of the evaluation of a concatenation of two words. -/
theorem capMat_append_row {l' : Word G k} (a a' : ↥(Ix l.letters)) (b b' : ↥(Ix l'.letters)) :
    capMat (l.letters ++ l'.letters)
        (dualIx (b : List (G × ℕ)) ++ (dualIx (a : List (G × ℕ)) ++
          ((a' : List (G × ℕ)) ++ (b' : List (G × ℕ))))) =
      if a = a' ∧ b = b' then (Pi.single [] 1 : List (G × ℕ) → k) else 0 := by
  have hy : dualIx ((a : List (G × ℕ)) ++ (b : List (G × ℕ))) ∈ Ix (l.append l').dual.letters :=
    dualIx_mem_Ix_dual (l := l.append l') (append_mem_Ix_append a.2 b.2)
  have hx : (a' : List (G × ℕ)) ++ (b' : List (G × ℕ)) ∈ Ix (l.append l').letters :=
    append_mem_Ix_append a'.2 b'.2
  have h := cap_toFun_append (k := k) hy hx
  simp only [dualIx_append, List.append_assoc, dualIx_coe_append_inj, dualIx_inj,
    Subtype.coe_inj] at h
  simp only [and_comm (a := a = a')]
  exact h

/-- The rows of the evaluation of a word. -/
theorem capMat_row (a b : ↥(Ix l.letters)) :
    capMat l.letters (dualIx (a : List (G × ℕ)) ++ ↑b) =
      if a = b then (Pi.single [] 1 : List (G × ℕ) → k) else 0 := by
  have h := cap_toFun_append (k := k) (dualIx_mem_Ix_dual a.2) b.2
  simp only [dualIx_inj, Subtype.coe_inj] at h
  exact h

/-- The rows of the evaluation of the dual of a word. -/
theorem capMat_dual_row (a b : ↥(Ix l.letters)) :
    capMat (dualLetters l.letters) ((a : List (G × ℕ)) ++ dualIx ↑b) =
      if a = b then (Pi.single [] 1 : List (G × ℕ) → k) else 0 := by
  have ha : (a : List (G × ℕ)) ∈ Ix l.dual.dual.letters := by
    rw [Word.dual_dual]
    exact a.2
  have h := cap_toFun_append (k := k) ha (dualIx_mem_Ix_dual b.2)
  simp only [dualIx_dualIx, Subtype.coe_inj] at h
  exact h

/-- The rows of the braiding of two words. -/
theorem swapMat_row (c : Bichar G k) {l' : Word G k} (a : ↥(Ix l.letters))
    (b : ↥(Ix l'.letters)) :
    swapMat c l.letters l'.letters ((a : List (G × ℕ)) ++ ↑b) =
      c (deg (a : List (G × ℕ))) (deg (b : List (G × ℕ))) •
        (Pi.single ((b : List (G × ℕ)) ++ ↑a) 1 : List (G × ℕ) → k) :=
  swap_toFun_append c a.2 b.2

/-- The rows of the inverse of the braiding of two words. -/
theorem swapInvMat_row (c : Bichar G k) {l' : Word G k} (a : ↥(Ix l.letters))
    (b : ↥(Ix l'.letters)) :
    swapInvMat c l.letters l'.letters ((b : List (G × ℕ)) ++ ↑a) =
      (c (deg (a : List (G × ℕ))) (deg (b : List (G × ℕ))))⁻¹ •
        (Pi.single ((a : List (G × ℕ)) ++ ↑b) 1 : List (G × ℕ) → k) :=
  swapInv_toFun_append c a.2 b.2

/-- The braiding with the empty word on the left has an identity matrix. -/
theorem swapMat_nil_left (c : Bichar G k) (L : List (Finset (G × ℕ))) :
    swapMat c [] L = idMat (Ix L) :=
  swap_nil_left_toFun c (Word.of L)

/-- The braiding with the empty word on the right has an identity matrix. -/
theorem swapMat_nil_right (c : Bichar G k) (L : List (Finset (G × ℕ))) :
    swapMat c L [] = idMat (Ix L) := by
  have h := swap_nil_right_toFun c (Word.of L)
  have h' : (𝟙 ((Word.of L : Word G k).append Word.nil) : _ ⟶ _).toFun = idMat (Ix L) := by
    rw [Word.append_nil]
    rfl
  exact h.trans h'

/-- The inverse of the braiding with the empty word on the left has an identity matrix. -/
theorem swapInvMat_nil_left (c : Bichar G k) (L : List (Finset (G × ℕ))) :
    swapInvMat c [] L = idMat (Ix L) := by
  refine toFun_eq_of_row (swapInv c (Word.nil : Word G k) (Word.of L)) (𝟙 (Word.of L))
    (Word.append_nil _) rfl ?_
  intro u hu
  obtain ⟨y, hy, x, hx, rfl⟩ := mem_Ix_append.1 hu
  rw [Word.letters_nil, mem_Ix_nil] at hx
  subst hx
  rw [swapInv_toFun_append c (l := Word.nil) (l' := Word.of L) (mem_Ix_nil.2 rfl) hy, deg_nil,
    c.map_zero_left, inv_one, one_smul, List.nil_append, List.append_nil, id_toFun_eq_single hy]

/-- The inverse of the braiding with the empty word on the right has an identity matrix. -/
theorem swapInvMat_nil_right (c : Bichar G k) (L : List (Finset (G × ℕ))) :
    swapInvMat c L [] = idMat (Ix L) := by
  refine toFun_eq_of_row (swapInv c (Word.of L) (Word.nil : Word G k)) (𝟙 (Word.of L))
    rfl (Word.append_nil _) ?_
  intro u hu
  have h := swapInv_toFun_append c (l := Word.of L) (l' := Word.nil) (y := []) hu
    (mem_Ix_nil.2 rfl)
  rw [List.nil_append, List.append_nil, deg_nil, c.map_zero_right, inv_one, one_smul] at h
  have hu' : u ∈ Ix (Word.of L : Word G k).letters := hu
  rw [h, id_toFun_eq_single hu']

end Rows

section Words

variable {l l' l'' : Word G k}

/-- The matrix of a composite is the product of the matrices. -/
theorem toFun_comp (S : l ⟶ l') (T : l' ⟶ l'') :
    (S ≫ T).toFun = mulMat (Ix l'.letters) S.toFun T.toFun :=
  rfl

/-- The matrix of an identity is the identity matrix of the multi-indices. -/
theorem toFun_id (l : Word G k) : (𝟙 l : l ⟶ l).toFun = idMat (Ix l.letters) :=
  rfl

/-- The matrix of the morphism of an equality of words is the identity matrix of the
multi-indices. -/
theorem toFun_eqToHom (h : l = l') : (eqToHom h).toFun = idMat (Ix l.letters) := by
  subst h
  rfl

/-- The matrix of a Kronecker product of morphisms is the Kronecker product of the matrices. -/
theorem toFun_tensorHom {l₁ l₁' l₂ l₂' : Word G k} (S : l₁ ⟶ l₁') (T : l₂ ⟶ l₂') :
    (tensorHom S T).toFun =
      kronMat l₁.letters.length l₁'.letters.length S.toFun T.toFun :=
  rfl

/-- The Kronecker product of a morphism with the identity of a word without letters has the
matrix of the morphism. -/
theorem toFun_tensorHom_id_of_letters_eq_nil (S : l ⟶ l') {m : Word G k} (hm : m.letters = []) :
    (tensorHom S (𝟙 m)).toFun = S.toFun := by
  obtain rfl : m = Word.nil := hm
  exact tensorHom_nil_id_toFun S

/-- The matrix of the coevaluation of a word is the function `cupMat` of its letters. -/
theorem toFun_cup (l : Word G k) : (cup l).toFun = cupMat l.letters :=
  rfl

/-- The matrix of the evaluation of a word is the function `capMat` of its letters. -/
theorem toFun_cap (l : Word G k) : (cap l).toFun = capMat l.letters :=
  rfl

/-- The matrix of the braiding of two words is the function `swapMat` of their letters. -/
theorem toFun_swap (c : Bichar G k) (l l' : Word G k) :
    (swap c l l').toFun = swapMat c l.letters l'.letters :=
  rfl

/-- The matrix of the inverse of the braiding of two words is the function `swapInvMat` of their
letters. -/
theorem toFun_swapInv (c : Bichar G k) (l l' : Word G k) :
    (swapInv c l l').toFun = swapInvMat c l.letters l'.letters :=
  rfl

end Words

section Deloop

variable {a b c : Deloop G k}

/-- The letters of a composite of 1-morphisms are the letters of the first followed by those of the
second. -/
theorem letters_comp (f : a ⟶ b) (g : b ⟶ c) :
    Word.letters (f ≫ g) = Word.letters f ++ Word.letters g :=
  rfl

/-- An identity 1-morphism has no letters. -/
theorem letters_id (a : Deloop G k) : Word.letters (𝟙 a : a ⟶ a) = [] :=
  rfl

/-- The 1-morphism of an equality of objects has no letters. -/
theorem letters_eqToHom (h : a = b) : Word.letters (eqToHom h : a ⟶ b) = [] := by
  rw [eqToHom_eq_nil]
  rfl

/-- The matrix of a vertical composite of 2-morphisms is the product of the matrices. -/
theorem toFun_vcomp {f g h : a ⟶ b} (α : f ⟶ g) (β : g ⟶ h) :
    Hom.toFun (α ≫ β) = mulMat (Ix (Word.letters g)) (Hom.toFun α) (Hom.toFun β) :=
  rfl

/-- The matrix of an identity 2-morphism. -/
theorem toFun_id₂ (f : a ⟶ b) : Hom.toFun (𝟙 f) = idMat (Ix (Word.letters f)) :=
  rfl

/-- The matrix of the 2-morphism of an equality of 1-morphisms. -/
theorem toFun_eqToHom₂ {f g : a ⟶ b} (h : f = g) :
    Hom.toFun (eqToHom h) = idMat (Ix (Word.letters f)) := by
  subst h
  rfl

/-- A 2-morphism of an equality of 1-morphisms in front of a 2-morphism does not change the
matrix. -/
theorem toFun_eqToHom_vcomp {f g h : a ⟶ b} (e : f = g) (β : g ⟶ h) :
    Hom.toFun (eqToHom e ≫ β) = Hom.toFun β := by
  subst e
  rw [eqToHom_refl, Category.id_comp]

/-- A 2-morphism of an equality of 1-morphisms behind a 2-morphism does not change the
matrix. -/
theorem toFun_vcomp_eqToHom {f g h : a ⟶ b} (α : f ⟶ g) (e : g = h) :
    Hom.toFun (α ≫ eqToHom e) = Hom.toFun α := by
  subst e
  rw [eqToHom_refl, Category.comp_id]

/-- The matrix of a 2-morphism whiskered with a 1-morphism on the left. -/
theorem toFun_whiskerLeft (f : a ⟶ b) {g h : b ⟶ c} (β : g ⟶ h) :
    Hom.toFun (f ◁ β) = kronMat (Word.letters f).length (Word.letters f).length
      (idMat (Ix (Word.letters f))) (Hom.toFun β) :=
  rfl

/-- The matrix of a 2-morphism whiskered with a 1-morphism on the right. -/
theorem toFun_whiskerRight {f g : a ⟶ b} (α : f ⟶ g) (h : b ⟶ c) :
    Hom.toFun (α ▷ h) = kronMat (Word.letters f).length (Word.letters g).length
      (Hom.toFun α) (idMat (Ix (Word.letters h))) :=
  rfl

/-- Whiskering with a 1-morphism without letters on the right does not change the matrix. -/
theorem toFun_whiskerRight_of_letters_eq_nil {f g : a ⟶ b} (α : f ⟶ g) (h : b ⟶ c)
    (hh : Word.letters h = []) : Hom.toFun (α ▷ h) = Hom.toFun α :=
  toFun_tensorHom_id_of_letters_eq_nil α hh

end Deloop

end GradedWords
