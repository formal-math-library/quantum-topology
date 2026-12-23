import Canon.Lemmas.Braid.Dehornoy.PropertyA
import Mathlib.Computability.Partrec

/-!
# A computable sign function for braid words

Artin's action of a braid word on the free group on `x_0, x_1, …` can be computed on words: a
letter of the braid word substitutes a short word for each letter of a free-group word. This file
defines the substitution (`Braid.artinLetterWord`, `Braid.artinWordStep`), the reduced word of the
image of a generator `x_j` under a braid word (`Braid.artinWordImage`), and from them the sign
function `Braid.dehornoySign n w` of a braid word `w` on `n` strands: it looks for the least
`j < n` such that `w` moves `x_j`, and returns `0` when there is none, `1` when the reduced word
of the image of `x_j` ends with `x_j⁻¹`, and `-1` otherwise.

The main results are:

* `Braid.primrec₂_dehornoySign`, `Braid.computable₂_dehornoySign`: the sign function is primitive
  recursive, hence computable;
* `Braid.BraidGroup.dehornoySign_eq_zero`: it vanishes on the words of the trivial braid;
* `Braid.BraidGroup.dehornoySign_eq_one`: it is `1` on a word whose braid is also represented by
  a `σ_i`-positive word;
* `Braid.BraidGroup.dehornoySign_eq_neg_one`: it is `-1` on a word whose inverse braid is
  represented by a `σ_i`-positive word.

Words are lists of letters; a letter is a pair of an index and a flag, where `true` marks a
generator and `false` the inverse of one, as for `FreeGroup.mk`.
-/

namespace Braid

open FreeGroup

/-- The word by which the braid letter `l` replaces the free-group letter `x` in Artin's action:
for `l = σ_i` the letter `x_i^e` becomes `x_i x_{i+1}^e x_i⁻¹` and `x_{i+1}^e` becomes `x_i^e`;
for `l = σ_i⁻¹` the letter `x_i^e` becomes `x_{i+1}^e` and `x_{i+1}^e` becomes
`x_{i+1}⁻¹ x_i^e x_{i+1}`; the other letters are kept. -/
def artinLetterWord (l x : ℕ × Bool) : List (ℕ × Bool) :=
  if x.1 = l.1 then
    cond l.2 [(l.1, true), (l.1 + 1, x.2), (l.1, false)] [(l.1 + 1, x.2)]
  else if x.1 = l.1 + 1 then
    cond l.2 [(l.1, x.2)] [(l.1 + 1, false), (l.1, x.2), (l.1 + 1, true)]
  else [x]

/-- The word `artinLetterWord l x` represents the image of the letter `x` under the automorphism
of the braid letter `l`. -/
theorem mk_artinLetterWord (l x : ℕ × Bool) :
    FreeGroup.mk (artinLetterWord l x) = artinLetter l (FreeGroup.mk [x]) := by
  obtain ⟨i, e⟩ := l
  obtain ⟨m, b⟩ := x
  have hne : i ≠ i + 1 := i.succ_ne_self.symm
  have h3 : ∀ p q r : ℕ × Bool, (FreeGroup.mk [p, q, r] : FreeGroup ℕ) =
      FreeGroup.mk [p] * FreeGroup.mk [q] * FreeGroup.mk [r] := fun p q r => rfl
  have hT : ∀ g, artinLetter (i, true) g = artinHom i (i + 1) g := fun g => rfl
  have hF : ∀ g, artinLetter (i, false) g = artinInvHom i (i + 1) g := fun g => rfl
  by_cases h1 : m = i
  · subst h1
    cases e <;> cases b <;>
      simp [artinLetterWord, hT, hF, h3, mk_singleton_false, mk_singleton_true, mul_assoc]
  · by_cases h2 : m = i + 1
    · subst h2
      cases e <;> cases b <;>
        simp [artinLetterWord, hT, hF, h3, mk_singleton_false, mk_singleton_true, mul_assoc]
    · cases e <;> cases b <;>
        simp [artinLetterWord, hT, hF, mk_singleton_false, mk_singleton_true, h1, h2]

/-- The braid letter `l` acts on a free-group word by replacing each of its letters. -/
def artinWordStep (l : ℕ × Bool) (L : List (ℕ × Bool)) : List (ℕ × Bool) :=
  L.flatMap (artinLetterWord l)

/-- The word `artinWordStep l L` represents the image of the element of `L` under the
automorphism of the braid letter `l`. -/
theorem mk_artinWordStep (l : ℕ × Bool) (L : List (ℕ × Bool)) :
    FreeGroup.mk (artinWordStep l L) = artinLetter l (FreeGroup.mk L) := by
  induction L with
  | nil => exact (_root_.map_one _).symm
  | cons x L ih =>
    have h1 : (FreeGroup.mk (x :: L) : FreeGroup ℕ) = FreeGroup.mk [x] * FreeGroup.mk L := rfl
    rw [artinWordStep, List.flatMap_cons, ← mul_mk, mk_artinLetterWord, h1, _root_.map_mul]
    exact congrArg _ ih

/-- The reduced word of the image of the generator `x_j` under the braid word `w` in Artin's
action, computed by substitution and free reduction. -/
def artinWordImage (w : List (ℕ × Bool)) (j : ℕ) : List (ℕ × Bool) :=
  reduce (w.foldr artinWordStep [(j, true)])

/-- The word `artinWordImage w j` is the reduced word of the image of `x_j` under the product of
the automorphisms of the letters of `w`. -/
theorem artinWordImage_eq (w : List (ℕ × Bool)) (j : ℕ) :
    artinWordImage w j = toWord ((w.map artinLetter).prod (of j)) := by
  have h : FreeGroup.mk (w.foldr artinWordStep [(j, true)]) = (w.map artinLetter).prod (of j) := by
    induction w with
    | nil => rfl
    | cons l w ih =>
      rw [List.foldr_cons, mk_artinWordStep, ih, List.map_cons, List.prod_cons, MulAut.mul_apply]
  rw [artinWordImage, ← h, toWord_mk]

/-- One step of the scan that computes the sign of the braid word `w`: when `w` fixes `x_j` the
value `s` found on the later generators is kept; otherwise the value is `1` when the reduced word
of the image of `x_j` ends with `x_j⁻¹`, and `-1` when it does not. -/
def dehornoySignStep (w : List (ℕ × Bool)) (j : ℕ) (s : ℤ) : ℤ :=
  if artinWordImage w j = [(j, true)] then s
  else if (artinWordImage w j).getLast? = some (j, false) then 1 else -1

/-- The sign of the braid word `w` on `n` strands read off Artin's action: `0` when `w` fixes
`x_j` for all `j < n`; otherwise, with `j` the least index such that `w` moves `x_j`, it is `1`
when the reduced word of the image of `x_j` ends with `x_j⁻¹`, and `-1` when it does not. -/
def dehornoySign (n : ℕ) (w : List (ℕ × Bool)) : ℤ :=
  (List.range n).foldr (dehornoySignStep w) 0

/-- Scanning generators that the braid word fixes does not change the value. -/
theorem foldr_dehornoySignStep_of_fixed {w : List (ℕ × Bool)} {js : List ℕ}
    (h : ∀ j ∈ js, artinWordImage w j = [(j, true)]) (s : ℤ) :
    js.foldr (dehornoySignStep w) s = s := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.foldr_cons, ih fun j' hj' => h j' (List.mem_cons_of_mem _ hj'), dehornoySignStep,
      if_pos (h j List.mem_cons_self)]

/-- The sign of a braid word that fixes `x_j` for all `j < n` is `0`. -/
theorem dehornoySign_eq_zero_of_fixed {n : ℕ} {w : List (ℕ × Bool)}
    (h : ∀ j < n, artinWordImage w j = [(j, true)]) : dehornoySign n w = 0 :=
  foldr_dehornoySignStep_of_fixed (fun j hj => h j (List.mem_range.1 hj)) 0

/-- The sign of a braid word is decided at the least generator that the word moves. -/
theorem dehornoySign_of_least {n i : ℕ} {w : List (ℕ × Bool)} (hi : i < n)
    (hfix : ∀ j < i, artinWordImage w j = [(j, true)])
    (hmove : artinWordImage w i ≠ [(i, true)]) :
    dehornoySign n w = if (artinWordImage w i).getLast? = some (i, false) then 1 else -1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = i + (k + 1) := ⟨n - i - 1, by omega⟩
  rw [dehornoySign, List.range_add, List.range_succ_eq_map, List.map_cons, List.foldr_append,
    foldr_dehornoySignStep_of_fixed fun j hj => hfix j (List.mem_range.1 hj), List.foldr_cons,
    dehornoySignStep, if_neg (by simpa using hmove)]
  rfl

section Primrec

open Primrec

/-- The substitution of a braid letter on a free-group letter is primitive recursive. -/
theorem primrec₂_artinLetterWord : Primrec₂ artinLetterWord := by
  have l1 : Primrec fun p : (ℕ × Bool) × (ℕ × Bool) => p.1.1 := fst.comp fst
  have l2 : Primrec fun p : (ℕ × Bool) × (ℕ × Bool) => p.1.2 := snd.comp fst
  have x1 : Primrec fun p : (ℕ × Bool) × (ℕ × Bool) => p.2.1 := fst.comp snd
  have x2 : Primrec fun p : (ℕ × Bool) × (ℕ × Bool) => p.2.2 := snd.comp snd
  have l1s : Primrec fun p : (ℕ × Bool) × (ℕ × Bool) => p.1.1 + 1 := succ.comp l1
  have nil : Primrec fun _ : (ℕ × Bool) × (ℕ × Bool) => ([] : List (ℕ × Bool)) := const []
  exact ite (Primrec.eq.comp x1 l1)
    (cond l2
      (list_cons.comp (pair l1 (const true))
        (list_cons.comp (pair l1s x2) (list_cons.comp (pair l1 (const false)) nil)))
      (list_cons.comp (pair l1s x2) nil))
    (ite (Primrec.eq.comp x1 l1s)
      (cond l2 (list_cons.comp (pair l1 x2) nil)
        (list_cons.comp (pair l1s (const false))
          (list_cons.comp (pair l1 x2) (list_cons.comp (pair l1s (const true)) nil))))
      (list_cons.comp snd nil))

/-- The action of a braid letter on free-group words is primitive recursive. -/
theorem primrec₂_artinWordStep : Primrec₂ artinWordStep :=
  list_flatMap snd (primrec₂_artinLetterWord.comp (fst.comp fst) snd)

/-- Free reduction as a fold from the right. -/
theorem reduce_eq_foldr (L : List (ℕ × Bool)) :
    reduce L = L.foldr (fun x r => List.casesOn r [x] fun y t =>
      if x.1 = y.1 ∧ x.2 = !y.2 then t else x :: y :: t) [] := by
  induction L with
  | nil => rfl
  | cons x L ih => rw [reduce.cons, List.foldr_cons, ← ih]

/-- Free reduction of words over the natural numbers is primitive recursive. -/
theorem primrec_reduce : Primrec (reduce : List (ℕ × Bool) → List (ℕ × Bool)) := by
  have hx : Primrec fun p : (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool)) ×
      ((ℕ × Bool) × List (ℕ × Bool)) => p.1.2.1 := fst.comp (snd.comp fst)
  have hy : Primrec fun p : (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool)) ×
      ((ℕ × Bool) × List (ℕ × Bool)) => p.2.1 := fst.comp snd
  have ht : Primrec fun p : (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool)) ×
      ((ℕ × Bool) × List (ℕ × Bool)) => p.2.2 := snd.comp snd
  have hcase : Primrec₂ fun (p : List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))
      (q : (ℕ × Bool) × List (ℕ × Bool)) =>
      if p.2.1.1 = q.1.1 ∧ p.2.1.2 = !q.1.2 then q.2 else p.2.1 :: q.1 :: q.2 :=
    ite ((Primrec.eq.comp (fst.comp hx) (fst.comp hy)).and
        (Primrec.eq.comp (snd.comp hx) (Primrec.not.comp (snd.comp hy))))
      ht (list_cons.comp hx (list_cons.comp hy ht))
  have hstep : Primrec₂ fun (_ : List (ℕ × Bool)) (q : (ℕ × Bool) × List (ℕ × Bool)) =>
      (List.casesOn q.2 [q.1] fun y t =>
        if q.1.1 = y.1 ∧ q.1.2 = !y.2 then t else q.1 :: y :: t : List (ℕ × Bool)) :=
    list_casesOn (f := fun p : List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool) => p.2.2)
      (g := fun p => [p.2.1]) (snd.comp snd)
      (list_cons.comp (fst.comp snd) (const ([] : List (ℕ × Bool)))) hcase
  exact (list_foldr (f := fun L : List (ℕ × Bool) => L) Primrec.id
    (const ([] : List (ℕ × Bool))) hstep).of_eq fun L => (reduce_eq_foldr L).symm

/-- The reduced word of the image of a generator under a braid word is primitive recursive in
the braid word and the generator. -/
theorem primrec₂_artinWordImage : Primrec₂ artinWordImage :=
  primrec_reduce.comp
    (list_foldr fst (list_cons.comp (pair snd (const true)) (const []))
      (primrec₂_artinWordStep.comp (fst.comp snd) (snd.comp snd)).to₂)

/-- The last letter of a list is primitive recursive. -/
theorem primrec_getLast? : Primrec (List.getLast? : List (ℕ × Bool) → Option (ℕ × Bool)) :=
  (list_head?.comp list_reverse).of_eq fun _ => List.head?_reverse

/-- The sign function of braid words is primitive recursive. -/
theorem primrec₂_dehornoySign : Primrec₂ dehornoySign := by
  have hw : Primrec fun p : (ℕ × List (ℕ × Bool)) × (ℕ × ℤ) => p.1.2 := snd.comp fst
  have hj : Primrec fun p : (ℕ × List (ℕ × Bool)) × (ℕ × ℤ) => p.2.1 := fst.comp snd
  have hs : Primrec fun p : (ℕ × List (ℕ × Bool)) × (ℕ × ℤ) => p.2.2 := snd.comp snd
  have himg : Primrec fun p : (ℕ × List (ℕ × Bool)) × (ℕ × ℤ) => artinWordImage p.1.2 p.2.1 :=
    primrec₂_artinWordImage.comp hw hj
  have hstep : Primrec₂ fun (p : ℕ × List (ℕ × Bool)) (q : ℕ × ℤ) =>
      dehornoySignStep p.2 q.1 q.2 :=
    ite (Primrec.eq.comp himg (list_cons.comp (pair hj (const true)) (const [])))
      hs
      (ite (Primrec.eq.comp (primrec_getLast?.comp himg)
          (option_some.comp (pair hj (const false))))
        (const 1) (const (-1)))
  exact list_foldr (list_range.comp fst) (const 0) hstep

/-- The sign function of braid words is computable. -/
theorem computable₂_dehornoySign : Computable₂ dehornoySign :=
  primrec₂_dehornoySign.to_comp

end Primrec

/-- A braid word with no letter `σ_i⁻¹` and no letter of index smaller than `i` preserves the
set of the elements whose reduced word ends with `x_i⁻¹`. -/
theorem getLast?_toWord_prod_artinLetter_of_getLast? {i : ℕ} {w : List (ℕ × Bool)}
    (hge : ∀ l ∈ w, i ≤ l.1) (hneg : (i, false) ∉ w) {g : FreeGroup ℕ}
    (hg : (toWord g).getLast? = some (i, false)) :
    (toWord ((w.map artinLetter).prod g)).getLast? = some (i, false) := by
  induction w with
  | nil => exact hg
  | cons l w ih =>
    have h1 := ih (fun l' hl' => hge l' (List.mem_cons_of_mem _ hl'))
      fun h => hneg (List.mem_cons_of_mem _ h)
    rw [List.map_cons, List.prod_cons, MulAut.mul_apply]
    rcases Nat.eq_or_lt_of_le (hge l List.mem_cons_self) with hl | hl
    · obtain ⟨j, e⟩ := l
      obtain rfl : i = j := hl
      cases e
      · exact absurd List.mem_cons_self hneg
      · exact getLast?_toWord_artinHom i.succ_ne_self.symm h1
    · exact getLast?_toWord_artinLetter_of_lt hl h1

namespace BraidGroup

variable {n : ℕ}

/-- On the word of a braid, `artinWordImage` computes the reduced word of the image of a
generator under Artin's action of the braid. -/
theorem artinWordImage_map (w : List (Fin (n - 1) × Bool)) (j : ℕ) :
    artinWordImage (w.map (Prod.map Fin.val id)) j =
      toWord (artinAction n (mk n (FreeGroup.mk w)) (of j)) := by
  rw [artinWordImage_eq, artinAction_mk_mk]
  rfl

/-- The sign function vanishes on the words of the trivial braid. -/
theorem dehornoySign_eq_zero {w : List (Fin (n - 1) × Bool)} (h : mk n (FreeGroup.mk w) = 1) :
    dehornoySign n (w.map (Prod.map Fin.val id)) = 0 := by
  refine dehornoySign_eq_zero_of_fixed fun j _ => ?_
  rw [artinWordImage_map, h, _root_.map_one, MulAut.one_apply, toWord_of]

/-- The sign function takes the value `1` on a word whose braid is also represented by a word
that contains the letter `σ_i`, does not contain `σ_i⁻¹` and contains no letter of smaller
index. -/
theorem dehornoySign_eq_one {w w' : List (Fin (n - 1) × Bool)} {i : Fin (n - 1)}
    (hge : ∀ l ∈ w', i ≤ l.1) (hpos : (i, true) ∈ w') (hneg : (i, false) ∉ w')
    (h : mk n (FreeGroup.mk w') = mk n (FreeGroup.mk w)) :
    dehornoySign n (w.map (Prod.map Fin.val id)) = 1 := by
  have hge' : ∀ l ∈ w'.map fun l => (l.1.val, l.2), i.val ≤ l.1 := by
    intro l hl
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    exact hge l' hl'
  have hpos' : (i.val, true) ∈ w'.map fun l => (l.1.val, l.2) :=
    List.mem_map.2 ⟨(i, true), hpos, rfl⟩
  have hneg' : (i.val, false) ∉ w'.map fun l => (l.1.val, l.2) := by
    intro hl
    obtain ⟨⟨j, e⟩, hl', h2⟩ := List.mem_map.1 hl
    simp only [Prod.mk.injEq] at h2
    obtain ⟨h3, rfl⟩ := h2
    obtain rfl : j = i := Fin.ext h3
    exact hneg hl'
  have hlast : (artinWordImage (w.map (Prod.map Fin.val id)) i.val).getLast? =
      some (i.val, false) := by
    rw [artinWordImage_map, ← h, artinAction_mk_mk]
    exact getLast?_toWord_prod_artinLetter hge' hpos' hneg'
  rw [dehornoySign_of_least (i := i.val) (by omega) ?_ ?_, if_pos hlast]
  · intro j hj
    rw [artinWordImage_map, ← h, artinAction_mk_mk,
      prod_artinLetter_apply_of fun l hl => lt_of_lt_of_le hj (hge' l hl), toWord_of]
  · intro h1
    rw [h1] at hlast
    simp at hlast

/-- The sign function takes the value `-1` on a word such that the inverse of its braid is
represented by a word that contains the letter `σ_i`, does not contain `σ_i⁻¹` and contains no
letter of smaller index. -/
theorem dehornoySign_eq_neg_one {w w' : List (Fin (n - 1) × Bool)} {i : Fin (n - 1)}
    (hge : ∀ l ∈ w', i ≤ l.1) (hpos : (i, true) ∈ w') (hneg : (i, false) ∉ w')
    (h : mk n (FreeGroup.mk w') = (mk n (FreeGroup.mk w))⁻¹) :
    dehornoySign n (w.map (Prod.map Fin.val id)) = -1 := by
  have hge' : ∀ l ∈ w'.map fun l => (l.1.val, l.2), i.val ≤ l.1 := by
    intro l hl
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    exact hge l' hl'
  have hpos' : (i.val, true) ∈ w'.map fun l => (l.1.val, l.2) :=
    List.mem_map.2 ⟨(i, true), hpos, rfl⟩
  have hneg' : (i.val, false) ∉ w'.map fun l => (l.1.val, l.2) := by
    intro hl
    obtain ⟨⟨j, e⟩, hl', h2⟩ := List.mem_map.1 hl
    simp only [Prod.mk.injEq] at h2
    obtain ⟨h3, rfl⟩ := h2
    obtain rfl : j = i := Fin.ext h3
    exact hneg hl'
  have hinv : ∀ g : FreeGroup ℕ,
      ((w'.map fun l => (l.1.val, l.2)).map artinLetter).prod
        (artinAction n (mk n (FreeGroup.mk w)) g) = g := by
    intro g
    rw [← artinAction_mk_mk, h, _root_.map_inv]
    exact MulAut.inv_apply_self _ _ _
  have hfix : ∀ j < i.val, artinWordImage (w.map (Prod.map Fin.val id)) j = [(j, true)] := by
    intro j hj
    have h1 := hinv (of j)
    have h2 := prod_artinLetter_apply_of (i := j) (w := w'.map fun l => (l.1.val, l.2))
      fun l hl => lt_of_lt_of_le hj (hge' l hl)
    have h3 : artinAction n (mk n (FreeGroup.mk w)) (of j) = of j :=
      (MulEquiv.injective _) (h1.trans h2.symm)
    rw [artinWordImage_map, h3, toWord_of]
  have hmove : artinWordImage (w.map (Prod.map Fin.val id)) i.val ≠ [(i.val, true)] := by
    intro h1
    rw [artinWordImage_map, ← toWord_of, toWord_inj] at h1
    have h2 := hinv (of i.val)
    rw [h1] at h2
    have h3 := getLast?_toWord_prod_artinLetter hge' hpos' hneg'
    rw [h2, toWord_of] at h3
    simp at h3
  have hlast : (artinWordImage (w.map (Prod.map Fin.val id)) i.val).getLast? ≠
      some (i.val, false) := by
    intro h1
    rw [artinWordImage_map] at h1
    have h3 := getLast?_toWord_prod_artinLetter_of_getLast? hge' hneg' h1
    rw [hinv, toWord_of] at h3
    simp at h3
  rw [dehornoySign_of_least (i := i.val) (by omega) hfix hmove, if_neg hlast]

end BraidGroup

end Braid
