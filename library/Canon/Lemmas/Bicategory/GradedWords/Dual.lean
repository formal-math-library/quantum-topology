import Canon.Lemmas.Bicategory.GradedWords.Rows
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Duals of words of graded finite sets

The dual of a letter has the opposite degrees, and the dual of a word is the word of the dual
letters in the opposite order.  The dual of a multi-index is formed in the same way.  Taking
duals is an involution on words and on multi-indices, and it turns concatenations around.

The coevaluation sends the basis vector of the empty multi-index to the sum of the basis
vectors of the concatenations of a multi-index with its dual; the evaluation sends the basis
vector of the concatenation of the dual of a multi-index with the multi-index to the basis
vector of the empty multi-index, and the other basis vectors to zero.  They make the dual of a
word its right dual and its left dual in the monoidal category of words.

## Main definitions

* `GradedWords.Word.dual`: the dual of a word; `GradedWords.dualIx`: the dual of a multi-index.
* `GradedWords.cup`, `GradedWords.cap`: the coevaluation and the evaluation.
* `GradedWords.exactPairing`: the exact pairing of a word with its dual.
-/

universe u v

open CategoryTheory MonoidalCategory

namespace GradedWords

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v}

/-- The pair with the opposite degree. -/
def negPair (p : G × ℕ) : G × ℕ :=
  (-p.1, p.2)

omit [DecidableEq G] in
/-- Taking the opposite degree of a pair twice gives the pair back. -/
@[simp]
theorem negPair_negPair (p : G × ℕ) : negPair (negPair p) = p := by
  simp [negPair]

omit [DecidableEq G] in
/-- Taking the opposite degree of a pair is injective. -/
theorem negPair_injective : Function.Injective (negPair (G := G)) :=
  Function.LeftInverse.injective negPair_negPair

/-- The dual of a letter: its elements with the opposite degrees. -/
def dualLetter (a : Finset (G × ℕ)) : Finset (G × ℕ) :=
  a.image negPair

/-- The dual of the dual of a letter is the letter. -/
@[simp]
theorem dualLetter_dualLetter (a : Finset (G × ℕ)) : dualLetter (dualLetter a) = a := by
  rw [dualLetter, dualLetter, Finset.image_image]
  have h : negPair ∘ negPair = (id : G × ℕ → G × ℕ) := funext negPair_negPair
  rw [h, Finset.image_id]

/-- The pair of the opposite degree lies in the dual letter exactly when the pair lies in the
letter. -/
theorem negPair_mem_dualLetter {a : Finset (G × ℕ)} {p : G × ℕ} :
    negPair p ∈ dualLetter a ↔ p ∈ a := by
  rw [dualLetter, Finset.mem_image]
  constructor
  · rintro ⟨q, hq, h⟩
    rwa [← negPair_injective h]
  · exact fun h => ⟨p, h, rfl⟩

/-- The dual of a multi-index: its elements with the opposite degrees, in the opposite
order. -/
def dualIx (x : List (G × ℕ)) : List (G × ℕ) :=
  (x.map negPair).reverse

omit [DecidableEq G] in
/-- The dual of the empty multi-index is empty. -/
@[simp]
theorem dualIx_nil : dualIx ([] : List (G × ℕ)) = [] :=
  rfl

omit [DecidableEq G] in
/-- The dual of a multi-index with a new first element ends with the pair of the opposite degree of
that element. -/
theorem dualIx_cons (p : G × ℕ) (x : List (G × ℕ)) : dualIx (p :: x) = dualIx x ++ [negPair p] := by
  simp [dualIx]

omit [DecidableEq G] in
/-- The dual of a concatenation of multi-indices is the concatenation of the duals in the opposite
order. -/
theorem dualIx_append (x y : List (G × ℕ)) : dualIx (x ++ y) = dualIx y ++ dualIx x := by
  simp [dualIx]

omit [DecidableEq G] in
/-- The dual of the dual of a multi-index is the multi-index. -/
@[simp]
theorem dualIx_dualIx (x : List (G × ℕ)) : dualIx (dualIx x) = x := by
  have h : negPair ∘ negPair = (id : G × ℕ → G × ℕ) := funext negPair_negPair
  rw [dualIx, dualIx, List.map_reverse, List.reverse_reverse, List.map_map, h, List.map_id]

omit [DecidableEq G] in
/-- Taking the dual of a multi-index is injective. -/
theorem dualIx_injective : Function.Injective (dualIx (G := G)) :=
  Function.LeftInverse.injective dualIx_dualIx

omit [DecidableEq G] in
/-- A multi-index `y` is the dual of `x` exactly when `x` is the dual of `y`. -/
theorem dualIx_eq_iff {x y : List (G × ℕ)} : dualIx x = y ↔ x = dualIx y := by
  constructor
  · rintro rfl
    rw [dualIx_dualIx]
  · rintro rfl
    rw [dualIx_dualIx]

omit [DecidableEq G] in
/-- The dual of a multi-index has the same length. -/
@[simp]
theorem length_dualIx (x : List (G × ℕ)) : (dualIx x).length = x.length := by
  simp [dualIx]

omit [DecidableEq G] in
/-- The dual of a multi-index has the opposite degree. -/
@[simp]
theorem deg_dualIx (x : List (G × ℕ)) : deg (dualIx x) = -deg x := by
  induction x with
  | nil => simp
  | cons p x ih => rw [dualIx_cons, deg_append, ih, deg_singleton, deg_cons, neg_add_rev]; rfl

/-- The dual of a word: the word of the dual letters in the opposite order. -/
def Word.dual (l : Word G k) : Word G k :=
  Word.of ((l.letters.map dualLetter).reverse)

/-- The letters of the dual of a word are the duals of its letters in the opposite order. -/
theorem Word.letters_dual (l : Word G k) :
    l.dual.letters = (l.letters.map dualLetter).reverse :=
  rfl

/-- The dual of the empty word is the empty word. -/
@[simp]
theorem Word.dual_nil : (Word.nil : Word G k).dual = Word.nil :=
  rfl

/-- The dual of the dual of a word is the word. -/
@[simp]
theorem Word.dual_dual (l : Word G k) : l.dual.dual = l := by
  change ((((l.letters.map dualLetter).reverse).map dualLetter).reverse : List _) = l.letters
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  have h : dualLetter ∘ dualLetter = (id : Finset (G × ℕ) → Finset (G × ℕ)) :=
    funext dualLetter_dualLetter
  rw [h, List.map_id]

/-- The dual of a concatenation of words is the concatenation of the duals in the opposite order. -/
theorem Word.dual_append (l l' : Word G k) : (l.append l').dual = l'.dual.append l.dual := by
  change (((l.letters ++ l'.letters).map dualLetter).reverse : List _) =
    (l'.letters.map dualLetter).reverse ++ (l.letters.map dualLetter).reverse
  rw [List.map_append, List.reverse_append]

/-- The dual of a word has as many letters as the word. -/
@[simp]
theorem Word.length_letters_dual (l : Word G k) : l.dual.letters.length = l.letters.length := by
  simp [Word.letters_dual]

/-- The dual of a multi-index of a word is a multi-index of the dual word. -/
theorem dualIx_mem_Ix_dual {l : Word G k} {x : List (G × ℕ)} (h : x ∈ Ix l.letters) :
    dualIx x ∈ Ix l.dual.letters := by
  change x ∈ Ix (l : List (Finset (G × ℕ))) at h
  change dualIx x ∈ Ix (((l : List (Finset (G × ℕ))).map dualLetter).reverse)
  induction (l : List (Finset (G × ℕ))) generalizing x with
  | nil =>
    rw [mem_Ix_nil] at h
    subst h
    simp
  | cons a l ih =>
    obtain ⟨p, hp, y, hy, rfl⟩ := mem_Ix_cons.1 h
    rw [dualIx_cons, List.map_cons, List.reverse_cons]
    exact append_mem_Ix_append (ih hy)
      (cons_mem_Ix_cons.2 ⟨negPair_mem_dualLetter.2 hp, mem_Ix_nil.2 rfl⟩)

/-- The dual of a list is a multi-index of the dual word exactly when the list is a multi-index of
the word. -/
theorem dualIx_mem_Ix_dual_iff {l : Word G k} {x : List (G × ℕ)} :
    dualIx x ∈ Ix l.dual.letters ↔ x ∈ Ix l.letters := by
  refine ⟨fun h => ?_, dualIx_mem_Ix_dual⟩
  have h' := dualIx_mem_Ix_dual h
  rwa [dualIx_dualIx, Word.dual_dual] at h'

/-- The dual of a multi-index of the dual of a word is a multi-index of the word. -/
theorem dualIx_mem_Ix_of_mem_dual {l : Word G k} {y : List (G × ℕ)}
    (h : y ∈ Ix l.dual.letters) : dualIx y ∈ Ix l.letters := by
  have h' := dualIx_mem_Ix_dual h
  rwa [Word.dual_dual] at h'

/-- A sum over the multi-indices of the dual of a word is a sum over the duals of the
multi-indices of the word. -/
theorem sum_Ix_dual {M : Type*} [AddCommMonoid M] (l : Word G k) (F : List (G × ℕ) → M) :
    ∑ y ∈ Ix l.dual.letters, F y = ∑ x ∈ Ix l.letters, F (dualIx x) :=
  Finset.sum_nbij' dualIx dualIx (fun _ h => dualIx_mem_Ix_of_mem_dual h)
    (fun _ h => dualIx_mem_Ix_dual h) (fun _ _ => dualIx_dualIx _) (fun _ _ => dualIx_dualIx _)
    (fun _ _ => by rw [dualIx_dualIx])

variable [Field k]

/-- The coevaluation of a word: the basis vector of the empty multi-index goes to the sum of
the basis vectors of the concatenations of a multi-index with its dual. -/
def cup (l : Word G k) : (Word.nil : Word G k) ⟶ l.append l.dual where
  toFun u v :=
    if u = [] ∧ v ∈ Ix (l.letters ++ l.dual.letters) ∧
        v.drop l.letters.length = dualIx (v.take l.letters.length) then 1 else 0
  supp u v h := by
    have h' : u = [] ∧ v ∈ Ix (l.letters ++ l.dual.letters) ∧
        v.drop l.letters.length = dualIx (v.take l.letters.length) := by
      by_contra hn
      exact h (if_neg hn)
    obtain ⟨rfl, hv, hd⟩ := h'
    refine ⟨mem_Ix_nil.2 rfl, hv, ?_⟩
    rw [← List.take_append_drop l.letters.length v, hd, deg_append, deg_dualIx, add_neg_cancel,
      deg_nil]

/-- The evaluation of a word: the basis vector of the concatenation of the dual of a
multi-index with the multi-index goes to the basis vector of the empty multi-index, and the
other basis vectors go to zero. -/
def cap (l : Word G k) : l.dual.append l ⟶ (Word.nil : Word G k) where
  toFun u v :=
    if v = [] ∧ u ∈ Ix (l.dual.letters ++ l.letters) ∧
        u.take l.dual.letters.length = dualIx (u.drop l.dual.letters.length) then 1 else 0
  supp u v h := by
    have h' : v = [] ∧ u ∈ Ix (l.dual.letters ++ l.letters) ∧
        u.take l.dual.letters.length = dualIx (u.drop l.dual.letters.length) := by
      by_contra hn
      exact h (if_neg hn)
    obtain ⟨rfl, hu, hd⟩ := h'
    refine ⟨hu, mem_Ix_nil.2 rfl, ?_⟩
    rw [← List.take_append_drop l.dual.letters.length u, hd, deg_append, deg_dualIx,
      neg_add_cancel, deg_nil]

/-- The row of the coevaluation. -/
theorem cup_toFun_nil (l : Word G k) :
    (cup l).toFun [] = ∑ x ∈ Ix l.letters, (Pi.single (x ++ dualIx x) 1 : _ → k) := by
  funext v
  rw [Finset.sum_apply]
  simp only [cup, true_and, Pi.single_apply]
  by_cases hv : v ∈ Ix (l.letters ++ l.dual.letters) ∧
      v.drop l.letters.length = dualIx (v.take l.letters.length)
  · rw [if_pos hv, Finset.sum_eq_single (v.take l.letters.length)]
    · rw [if_pos]
      rw [← hv.2, List.take_append_drop]
    · intro b hb hne
      rw [if_neg]
      intro h
      apply hne
      rw [h, List.take_left' (length_eq_of_mem_Ix hb)]
    · intro h
      exact absurd (take_mem_Ix hv.1) h
  · rw [if_neg hv]
    refine (Finset.sum_eq_zero fun x hx => ?_).symm
    rw [if_neg]
    rintro rfl
    apply hv
    refine ⟨append_mem_Ix_append hx (dualIx_mem_Ix_dual hx), ?_⟩
    rw [List.take_left' (length_eq_of_mem_Ix hx), List.drop_left' (length_eq_of_mem_Ix hx)]

/-- The rows of the evaluation. -/
theorem cap_toFun_append {l : Word G k} {y x : List (G × ℕ)} (hy : y ∈ Ix l.dual.letters)
    (hx : x ∈ Ix l.letters) :
    (cap l).toFun (y ++ x) = if y = dualIx x then (Pi.single [] 1 : _ → k) else 0 := by
  funext v
  have hlen := length_eq_of_mem_Ix hy
  simp only [cap, List.take_left' hlen, List.drop_left' hlen, append_mem_Ix_append hy hx,
    true_and]
  by_cases h : y = dualIx x
  · rw [if_pos h, Pi.single_apply]
    by_cases hv : v = []
    · rw [if_pos ⟨hv, h⟩, if_pos hv]
    · rw [if_neg fun h' => hv h'.1, if_neg hv]
  · rw [if_neg h, if_neg fun h' => h h'.2]
    rfl

/-- The first zigzag identity of the coevaluation and the evaluation. -/
theorem cup_whiskerRight_comp_whiskerLeft_cap (l : Word G k) :
    cup l ▷ l ≫ (α_ l l.dual l).hom ≫ l ◁ cap l = (λ_ l).hom ≫ (ρ_ l).inv := by
  apply hom_ext_row
  intro x hx
  have hx' : x ∈ Ix l.letters := hx
  have h1 : (cup l ▷ l).toFun x = ∑ a ∈ Ix l.letters,
      (Pi.single ((a ++ dualIx a) ++ x) 1 : _ → k) := by
    have h := tensorHom_toFun_append_eq_conc (cup l) (𝟙 l) (x := []) rfl x
    rw [List.nil_append] at h
    rw [whiskerRight_eq, h, cup_toFun_nil, id_toFun_eq_single hx', map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a ha => ?_
    exact conc_single_single (length_eq_of_mem_Ix (l := (l.append l.dual).letters)
      (append_mem_Ix_append ha (dualIx_mem_Ix_dual ha))) x
  rw [comp_toFun_eq_app, h1, map_sum, associator_hom_eq, leftUnitor_hom_eq,
    comp_toFun_eq_app, eqToHom_toFun_eq_single _ hx, app_single]
  have h2 : ∀ a ∈ Ix l.letters,
      app (eqToHom (Word.append_assoc l l.dual l) ≫ l ◁ cap l)
        (Pi.single ((a ++ dualIx a) ++ x) 1) =
      if a = x then (Pi.single (x ++ []) 1 : _ → k) else 0 := by
    intro a ha
    rw [app_single, eqToHom_comp_toFun, List.append_assoc, whiskerLeft_eq,
      tensorHom_toFun_append_eq_conc _ _ (length_eq_of_mem_Ix ha), id_toFun_eq_single ha,
      cap_toFun_append (dualIx_mem_Ix_dual ha) hx']
    by_cases h : a = x
    · subst h
      rw [if_pos rfl, if_pos rfl]
      exact conc_single_single (length_eq_of_mem_Ix ha) []
    · rw [if_neg h, if_neg fun h' => h (dualIx_injective h'), map_zero]
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq', if_pos hx', List.append_nil,
    rightUnitor_eq, eqToIso.inv, eqToHom_toFun_eq_single _ hx']

/-- The second zigzag identity of the coevaluation and the evaluation. -/
theorem whiskerLeft_cup_comp_cap_whiskerRight (l : Word G k) :
    l.dual ◁ cup l ≫ (α_ l.dual l l.dual).inv ≫ cap l ▷ l.dual =
      (ρ_ l.dual).hom ≫ (λ_ l.dual).inv := by
  apply hom_ext_row
  intro u hu
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_Ix_append.1 hu
  rw [Word.letters_nil, mem_Ix_nil] at hz
  subst hz
  have h1 : (l.dual ◁ cup l).toFun (y ++ []) = ∑ a ∈ Ix l.letters,
      (Pi.single (y ++ (a ++ dualIx a)) 1 : _ → k) := by
    rw [whiskerLeft_eq, tensorHom_toFun_append_eq_conc _ _ (length_eq_of_mem_Ix hy),
      id_toFun_eq_single hy, cup_toFun_nil, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact conc_single_single (length_eq_of_mem_Ix hy) _
  rw [comp_toFun_eq_app, h1, map_sum, associator_eq, eqToIso.inv, rightUnitor_hom_eq,
    comp_toFun_eq_app, eqToHom_toFun_eq_single _ hu, app_single]
  have h2 : ∀ a ∈ Ix l.letters,
      app (eqToHom (Word.append_assoc l.dual l l.dual).symm ≫ cap l ▷ l.dual)
        (Pi.single (y ++ (a ++ dualIx a)) 1) =
      if a = dualIx y then (Pi.single (dualIx a) 1 : _ → k) else 0 := by
    intro a ha
    rw [app_single, eqToHom_comp_toFun, ← List.append_assoc, whiskerRight_eq,
      tensorHom_toFun_append_eq_conc _ _
        (length_eq_of_mem_Ix (l := (l.dual.append l).letters) (append_mem_Ix_append hy ha)),
      id_toFun_eq_single (dualIx_mem_Ix_dual ha), cap_toFun_append hy ha]
    by_cases h : a = dualIx y
    · subst h
      rw [if_pos rfl, if_pos (dualIx_dualIx y).symm]
      exact conc_single_single rfl _
    · rw [if_neg h, if_neg fun h' => h (by rw [h', dualIx_dualIx]), map_zero,
        LinearMap.zero_apply]
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq', if_pos (dualIx_mem_Ix_of_mem_dual hy),
    dualIx_dualIx, leftUnitor_eq, eqToIso.inv, List.append_nil, eqToHom_toFun_eq_single _ hy]

/-- The exact pairing of a word with its dual. -/
instance exactPairing (l : Word G k) : ExactPairing l l.dual where
  coevaluation' := cup l
  evaluation' := cap l
  coevaluation_evaluation' := whiskerLeft_cup_comp_cap_whiskerRight l
  evaluation_coevaluation' := cup_whiskerRight_comp_whiskerLeft_cap l

/-- The exact pairing of the dual of a word with the word. -/
abbrev exactPairingDual (l : Word G k) : ExactPairing l.dual l :=
  cast (congrArg (ExactPairing l.dual) (Word.dual_dual l)) (exactPairing l.dual)

instance (l : Word G k) : HasRightDual l :=
  ⟨l.dual⟩

instance (l : Word G k) : HasLeftDual l :=
  letI := exactPairingDual l
  ⟨l.dual⟩

end GradedWords
