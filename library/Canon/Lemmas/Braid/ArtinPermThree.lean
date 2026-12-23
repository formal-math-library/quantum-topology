/-
The tuples of permutations of three points fixed by a braid word, by bit planes.
-/
import Canon.Lemmas.Braid.ArtinDihedral
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Perm

/-!
# The tuples of permutations of three points fixed by a braid word

The homomorphisms from the group of the closure of a braid word `w` on `n` strands to the
symmetric group on three points are the tuples `f : Fin n → Equiv.Perm (Fin 3)` that the Artin
action of `w` fixes (`Braid.monoidHomArtinPresentedEquiv`).  This file finds these tuples for a
given word by one computation on natural numbers, which the kernel carries out on binary
numerals.

A permutation of three points has a code in `0, …, 5` (`Braid.PermThree.code`) and a tuple has
the index `Braid.PermThree.index` of its row of codes among the `6 ^ n` tuples.  The computation
keeps, for every strand, five natural numbers whose binary digits say, tuple by tuple, which
rotation the entry of the tuple on this strand is and whether it is odd (`Braid.PermThree.Hot`,
`Braid.PermThree.planes`).  A letter of the word changes the numbers of two strands by
conjunctions and disjunctions of binary digits (`Braid.PermThree.runWord`), and the digits of
`Braid.PermThree.fixedMask n w` say which tuples the word fixes.

## Main results

* `Braid.PermThree.testBit_fixedMask`: the digit of `fixedMask` at the index of a tuple `f` says
  whether `artinTuple w f = f`.
* `Braid.PermThree.artinTuple_eq_self_iff_mem`: if `fixedMask` is the number with the digits at
  the indices of the rows of a list `sols`, then the fixed tuples are the tuples whose row of
  codes is in `sols`.
* `Braid.PermThree.card_fixed_apply_eq`: then the number of fixed tuples with a given entry on a
  given strand is the number of rows of `sols` with the code of this entry at this place.
-/

namespace Braid

namespace PermThree

/-- Five values, one for each of the three rotations and one for each parity: for a permutation
of three points the values say which rotation `r` it has, `z0`, `z1`, `z2`, and whether it is
even, `e`, or odd, `o`, when it is written as the `r`-th power of the rotation `x ↦ x + 1`
times a power of the transposition of `1` and `2`. -/
structure Hot (α : Type) where
  /-- The rotation part is trivial. -/
  z0 : α
  /-- The rotation part is `x ↦ x + 1`. -/
  z1 : α
  /-- The rotation part is `x ↦ x + 2`. -/
  z2 : α
  /-- The permutation is even. -/
  e : α
  /-- The permutation is odd. -/
  o : α
deriving DecidableEq

variable {α β : Type}

/-- A function applied to the five values. -/
def Hot.map (h : α → β) (x : Hot α) : Hot β := ⟨h x.z0, h x.z1, h x.z2, h x.e, h x.o⟩

/-- The code in `0, …, 5` of a permutation `σ` of three points: the image `r` of `0`, plus `3`
if `σ` is odd.  The permutation is the `r`-th power of the rotation `x ↦ x + 1`, times the
transposition of `1` and `2` if it is odd. -/
def code (σ : Equiv.Perm (Fin 3)) : ℕ := (σ 0).val + if σ 1 = σ 0 + 1 then 0 else 3

/-- The five truth values of a code `c`: the rotation `c % 3` and the parity `c / 3`. -/
def hotOfCode (c : ℕ) : Hot Bool :=
  ⟨c % 3 == 0, c % 3 == 1, c % 3 == 2, decide (c < 3), decide (3 ≤ c)⟩

/-- The five truth values of a permutation of three points. -/
def enc (σ : Equiv.Perm (Fin 3)) : Hot Bool := hotOfCode (code σ)

/-- The sum of two rotations given by their values `x` and `y`, with the parity values `e`
and `o`. -/
def sum3 (and or : α → α → α) (x0 x1 x2 y0 y1 y2 e o : α) : Hot α :=
  ⟨or (or (and x0 y0) (and x1 y2)) (and x2 y1), or (or (and x0 y1) (and x1 y0)) (and x2 y2),
    or (or (and x0 y2) (and x1 y1)) (and x2 y0), e, o⟩

/-- The values of `a * b * a⁻¹` from those of `a` and `b`: the parity of `b`, and the rotation
`(1 - ε_b) r_a + ε_a r_b` with the signs `ε`. -/
def conjHot (and or : α → α → α) (a b : Hot α) : Hot α :=
  sum3 and or (or b.e (and b.o a.z0)) (and b.o a.z2) (and b.o a.z1)
    b.z0 (or (and a.e b.z1) (and a.o b.z2)) (or (and a.e b.z2) (and a.o b.z1)) b.e b.o

/-- The values of `b⁻¹ * a * b` from those of `a` and `b`. -/
def conjInvHot (and or : α → α → α) (a b : Hot α) : Hot α :=
  sum3 and or (or a.e (and a.o b.z0)) (and a.o (or (and b.o b.z2) (and b.e b.z1)))
    (and a.o (or (and b.o b.z1) (and b.e b.z2)))
    a.z0 (or (and b.e a.z1) (and b.o a.z2)) (or (and b.e a.z2) (and b.o a.z1)) a.e a.o

/-- The action of a letter of a braid word on the values of the two strands that it crosses:
`(a, b) ↦ (a * b * a⁻¹, a)` for a generator and `(a, b) ↦ (b, b⁻¹ * a * b)` for its inverse. -/
def letterHot (and or : α → α → α) (s : Bool) (a b : Hot α) : Hot α × Hot α :=
  bif s then (conjHot and or a b, a) else (b, conjInvHot and or a b)

/-- A function of two neighbours applied at the places `i` and `i + 1` of a list. -/
def actAt (F : α → α → α × α) : ℕ → List α → List α
  | 0, a :: b :: l => (F a b).1 :: (F a b).2 :: l
  | i + 1, a :: l => a :: actAt F i l
  | _, l => l

/-- The action of a braid word, given by the places and the signs of its letters, on the values
of the strands; the last letter acts first. -/
def runWord (and or : α → α → α) (w : List (ℕ × Bool)) (P : List (Hot α)) : List (Hot α) :=
  w.foldr (fun x Q => actAt (letterHot and or x.2) x.1 Q) P

/-- The action of a braid word with a first letter: the rest of the word acts first, then the
letter. -/
theorem runWord_cons (and or : α → α → α) (x : ℕ × Bool) (w : List (ℕ × Bool)) (P : List (Hot α)) :
    runWord and or (x :: w) P = actAt (letterHot and or x.2) x.1 (runWord and or w P) := rfl

/-- The value that says whether two permutations given by their values are equal. -/
def eqHot (and or : α → α → α) (p q : Hot α) : α :=
  and (or (or (and p.z0 q.z0) (and p.z1 q.z1)) (and p.z2 q.z2)) (or (and p.e q.e) (and p.o q.o))

/-- The value that says whether two tuples of permutations given by their values are equal. -/
def eqAll (and or : α → α → α) (one : α) : List (Hot α) → List (Hot α) → α
  | p :: P, q :: Q => and (eqHot and or p q) (eqAll and or one P Q)
  | _, _ => one

/-! ### Permutations and truth values -/

/-- On the truth values of two permutations `a` and `b` of three points, `conjHot` gives the truth
values of `a * b * a⁻¹`. -/
theorem enc_conj : ∀ a b : Equiv.Perm (Fin 3),
    conjHot (· && ·) (· || ·) (enc a) (enc b) = enc (a * b * a⁻¹) := by decide

/-- On the truth values of two permutations `a` and `b` of three points, `conjInvHot` gives the
truth values of `b⁻¹ * a * b`. -/
theorem enc_conjInv : ∀ a b : Equiv.Perm (Fin 3),
    conjInvHot (· && ·) (· || ·) (enc a) (enc b) = enc (b⁻¹ * a * b) := by decide

/-- On the truth values of two permutations of three points, `eqHot` says whether they are equal. -/
theorem eqHot_enc : ∀ a b : Equiv.Perm (Fin 3),
    eqHot (· && ·) (· || ·) (enc a) (enc b) = decide (a = b) := by decide

/-- Two permutations of three points with the same code are equal. -/
theorem code_injective : Function.Injective code := by
  have h : ∀ a b : Equiv.Perm (Fin 3), code a = code b → a = b := by decide
  exact fun a b => h a b

/-- The code of a permutation of three points is below `6`. -/
theorem code_lt : ∀ a : Equiv.Perm (Fin 3), code a < 6 := by decide

/-- Every number below `6` is the code of a permutation of three points. -/
theorem exists_code_eq : ∀ c < 6, ∃ a : Equiv.Perm (Fin 3), code a = c := by decide

/-- Two codes below `6` with the same five truth values are equal. -/
theorem hotOfCode_injOn : ∀ c < 6, ∀ d < 6, hotOfCode c = hotOfCode d → c = d := by decide

/-- The action of a letter on the truth values of a pair of permutations. -/
theorem letterHot_enc (s : Bool) (a b : Equiv.Perm (Fin 3)) :
    letterHot (· && ·) (· || ·) s (enc a) (enc b) =
      bif s then (enc (a * b * a⁻¹), enc a) else (enc b, enc (b⁻¹ * a * b)) := by
  cases s
  · simp [letterHot, enc_conjInv]
  · simp [letterHot, enc_conj]

/-! ### Tuples and lists -/

/-- A function of two neighbours applied at the places `i` and `i + 1` of the list of the values
of a tuple. -/
theorem actAt_ofFn (F : α → α → α × α) :
    ∀ (i : ℕ) {n : ℕ} (g : Fin n → α) (hi : i + 1 < n),
      actAt F i (List.ofFn g) = List.ofFn fun k : Fin n =>
        if k.val = i then (F (g ⟨i, by omega⟩) (g ⟨i + 1, hi⟩)).1
        else if k.val = i + 1 then (F (g ⟨i, by omega⟩) (g ⟨i + 1, hi⟩)).2 else g k
  | 0, n + 2, g, _ => by
    rw [List.ofFn_succ, List.ofFn_succ, actAt, List.ofFn_succ, List.ofFn_succ]
    simp only [Fin.val_zero, Fin.val_succ, if_true]
    refine congrArg₂ _ rfl (congrArg₂ _ ?_ ?_)
    · simp
    · refine congrArg List.ofFn (funext fun k => ?_)
      simp
  | i + 1, n + 1, g, hi => by
    rw [List.ofFn_succ, actAt, actAt_ofFn F i (fun k => g k.succ) (by omega), List.ofFn_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    refine congrArg₂ _ ?_ (congrArg List.ofFn (funext fun k => ?_))
    · simp
    · simp only [Nat.add_right_cancel_iff]
      rfl

/-- The list of the truth values of the entries of a tuple of permutations of three points. -/
def encT {n : ℕ} (f : Fin n → Equiv.Perm (Fin 3)) : List (Hot Bool) :=
  List.ofFn fun k => enc (f k)

/-- The row of the codes of the entries of a tuple of permutations of three points. -/
def codeRow {n : ℕ} (f : Fin n → Equiv.Perm (Fin 3)) : List ℕ :=
  List.ofFn fun k => code (f k)

/-- The truth values of the codes in the row of a tuple are the truth values of the entries of the
tuple. -/
theorem map_hotOfCode_codeRow {n : ℕ} (f : Fin n → Equiv.Perm (Fin 3)) :
    (codeRow f).map hotOfCode = encT f := by
  simp [codeRow, encT, List.map_ofFn, enc, Function.comp_def]

/-- A letter of a braid word acts on the truth values of a tuple by `letterHot` at its place. -/
theorem actAt_encT {n : ℕ} (x : Fin (n - 1) × Bool) (f : Fin n → Equiv.Perm (Fin 3)) :
    actAt (letterHot (· && ·) (· || ·) x.2) x.1.val (encT f) = encT (artinTuple [x] f) := by
  obtain ⟨i, s⟩ := x
  have hi : i.val + 1 < n := by have := i.isLt; omega
  rw [encT, actAt_ofFn _ i.val _ hi, encT]
  refine congrArg List.ofFn (funext fun k => ?_)
  have hlo : (⟨i.val, by omega⟩ : Fin n) = Burau.lo i := rfl
  have hhi : (⟨i.val + 1, hi⟩ : Fin n) = Burau.hi i := rfl
  have h1 : k.val = i.val ↔ k = Burau.lo i := by
    rw [Fin.ext_iff, Burau.lo_val]
  have h2 : k.val = i.val + 1 ↔ k = Burau.hi i := by
    rw [Fin.ext_iff, Burau.hi_val]
  simp only [hlo, hhi, h1, h2, letterHot_enc]
  cases s
  · rw [artinTuple_false]
    simp only [cond_false]
    split_ifs <;> rfl
  · rw [artinTuple_true]
    simp only [cond_true]
    split_ifs <;> rfl

/-- A braid word acts on the truth values of a tuple of permutations by `runWord`. -/
theorem runWord_encT {n : ℕ} (w : List (Fin (n - 1) × Bool)) (f : Fin n → Equiv.Perm (Fin 3)) :
    runWord (· && ·) (· || ·) (w.map fun x => (x.1.val, x.2)) (encT f) = encT (artinTuple w f) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.map_cons, runWord_cons, ih, artinTuple_cons]
    exact actAt_encT x _

/-- Two tuples of permutations are equal exactly when `eqAll` says so on their truth values. -/
theorem eqAll_encT : ∀ {n : ℕ} (f g : Fin n → Equiv.Perm (Fin 3)),
    eqAll (· && ·) (· || ·) true (encT f) (encT g) = decide (f = g)
  | 0, f, g => by
    have : f = g := funext fun k => k.elim0
    simp [encT, eqAll, this]
  | n + 1, f, g => by
    rw [encT, encT, List.ofFn_succ, List.ofFn_succ, eqAll, eqHot_enc]
    have ih := eqAll_encT (fun k => f k.succ) (fun k => g k.succ)
    rw [encT, encT] at ih
    rw [ih]
    have h : f = g ↔ f 0 = g 0 ∧ (fun k : Fin n => f k.succ) = fun k => g k.succ := by
      constructor
      · rintro rfl
        exact ⟨rfl, rfl⟩
      · rintro ⟨h0, hs⟩
        funext k
        refine Fin.cases h0 (fun j => ?_) k
        exact congrFun hs j
    simp only [h, Bool.decide_and]

/-! ### Conjunctions and disjunctions carried by a function -/

section Hom

variable {and or : α → α → α} {and' or' : β → β → β} {h : α → β}

/-- A function that carries the conjunctions and the disjunctions carries `conjHot`. -/
theorem map_conjHot (hand : ∀ x y, h (and x y) = and' (h x) (h y))
    (hor : ∀ x y, h (or x y) = or' (h x) (h y)) (a b : Hot α) :
    (conjHot and or a b).map h = conjHot and' or' (a.map h) (b.map h) := by
  simp [conjHot, sum3, Hot.map, hand, hor]

/-- A function that carries the conjunctions and the disjunctions carries `conjInvHot`. -/
theorem map_conjInvHot (hand : ∀ x y, h (and x y) = and' (h x) (h y))
    (hor : ∀ x y, h (or x y) = or' (h x) (h y)) (a b : Hot α) :
    (conjInvHot and or a b).map h = conjInvHot and' or' (a.map h) (b.map h) := by
  simp [conjInvHot, sum3, Hot.map, hand, hor]

/-- A function that carries the conjunctions and the disjunctions carries the action `letterHot` of
a letter. -/
theorem map_letterHot (hand : ∀ x y, h (and x y) = and' (h x) (h y))
    (hor : ∀ x y, h (or x y) = or' (h x) (h y)) (s : Bool) (a b : Hot α) :
    Prod.map (Hot.map h) (Hot.map h) (letterHot and or s a b) =
      letterHot and' or' s (a.map h) (b.map h) := by
  cases s
  · simp [letterHot, map_conjInvHot hand hor]
  · simp [letterHot, map_conjHot hand hor]

/-- A function that carries one function of two neighbours to another carries its application at the
places `i` and `i + 1` of a list. -/
theorem map_actAt {F : α → α → α × α} {F' : β → β → β × β} {g : α → β}
    (hF : ∀ a b, Prod.map g g (F a b) = F' (g a) (g b)) :
    ∀ (i : ℕ) (l : List α), (actAt F i l).map g = actAt F' i (l.map g)
  | 0, [] => rfl
  | 0, [_] => rfl
  | 0, a :: b :: l => by
    simp only [actAt, List.map_cons, ← hF a b, Prod.map_fst, Prod.map_snd]
  | i + 1, [] => rfl
  | i + 1, a :: l => by
    simp only [actAt, List.map_cons, map_actAt hF i l]

/-- A function that carries the conjunctions and the disjunctions carries the action `runWord` of a
braid word. -/
theorem map_runWord (hand : ∀ x y, h (and x y) = and' (h x) (h y))
    (hor : ∀ x y, h (or x y) = or' (h x) (h y)) (w : List (ℕ × Bool)) (P : List (Hot α)) :
    (runWord and or w P).map (Hot.map h) = runWord and' or' w (P.map (Hot.map h)) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [runWord_cons, runWord_cons, ← ih]
    exact map_actAt (fun a b => map_letterHot hand hor x.2 a b) x.1 _

/-- A function that carries the conjunctions and the disjunctions carries `eqHot`. -/
theorem map_eqHot (hand : ∀ x y, h (and x y) = and' (h x) (h y))
    (hor : ∀ x y, h (or x y) = or' (h x) (h y)) (p q : Hot α) :
    h (eqHot and or p q) = eqHot and' or' (p.map h) (q.map h) := by
  simp [eqHot, Hot.map, hand, hor]

/-- A function that carries the conjunctions and the disjunctions carries `eqAll`. -/
theorem map_eqAll (hand : ∀ x y, h (and x y) = and' (h x) (h y))
    (hor : ∀ x y, h (or x y) = or' (h x) (h y)) (one : α) :
    ∀ P Q : List (Hot α), h (eqAll and or one P Q) =
      eqAll and' or' (h one) (P.map (Hot.map h)) (Q.map (Hot.map h))
  | [], _ => rfl
  | _ :: _, [] => rfl
  | p :: P, q :: Q => by
    simp only [eqAll, List.map_cons, hand, map_eqHot hand hor, map_eqAll hand hor one P Q]

end Hom

/-! ### The binary digits of all tuples at once -/

/-- The number whose binary digits are `1` at the places `v * M, …, v * M + M - 1`. -/
def digit (M v : ℕ) : ℕ := (2 ^ M - 1) <<< (v * M)

/-- Six copies of the lowest `M` binary digits of a number, one after the other. -/
def rep6 (M P : ℕ) : ℕ :=
  P ||| P <<< (1 * M) ||| P <<< (2 * M) ||| P <<< (3 * M) ||| P <<< (4 * M) ||| P <<< (5 * M)

/-- The five numbers of a new strand in front of strands with `M` tuples: the binary digit at
the place `c * M + t`, `t < M`, says which rotation and which parity the code `c` has. -/
def newStrand (M : ℕ) : Hot ℕ :=
  ⟨digit M 0 ||| digit M 3, digit M 1 ||| digit M 4, digit M 2 ||| digit M 5,
    digit M 0 ||| digit M 1 ||| digit M 2, digit M 3 ||| digit M 4 ||| digit M 5⟩

/-- The five numbers of each of `m` strands: their binary digits at the place `index l` are
the truth values of the codes of the row `l`, for every row `l` of `m` codes. -/
def planes : ℕ → List (Hot ℕ)
  | 0 => []
  | m + 1 => newStrand (6 ^ m) :: (planes m).map (Hot.map (rep6 (6 ^ m)))

/-- The index of a row of codes among the rows of its length: the number with these digits in
base `6`, the first code being the highest digit. -/
def index : List ℕ → ℕ
  | [] => 0
  | c :: l => c * 6 ^ l.length + index l

/-- The number whose binary digits say which of the `6 ^ n` tuples of permutations of three
points a braid word on `n` strands fixes. -/
def fixedMask (n : ℕ) (w : List (ℕ × Bool)) : ℕ :=
  eqAll Nat.land Nat.lor (2 ^ 6 ^ n - 1) (runWord Nat.land Nat.lor w (planes n)) (planes n)

/-- The property that the five values have a property. -/
def Hot.All (p : α → Prop) (x : Hot α) : Prop := p x.z0 ∧ p x.z1 ∧ p x.z2 ∧ p x.e ∧ p x.o

/-- A number below `2 ^ M` has the binary digit `0` at every place from `M` on. -/
theorem testBit_eq_false_of_lt_two_pow {P M u : ℕ} (hP : P < 2 ^ M) (hu : M ≤ u) :
    P.testBit u = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hP (Nat.pow_le_pow_right (by norm_num) hu))

/-- The binary digit at the place `c * M + t` of a number below `2 ^ M` moved `j * M` places. -/
theorem testBit_shiftLeft_mul {P M t : ℕ} (hP : P < 2 ^ M) (ht : t < M) (j c : ℕ) :
    (P <<< (j * M)).testBit (c * M + t) = (decide (j = c) && P.testBit t) := by
  rw [Nat.testBit_shiftLeft]
  rcases lt_trichotomy j c with hjc | rfl | hjc
  · have h1 : j * M ≤ c * M + t := by nlinarith
    have h2 : M ≤ c * M + t - j * M := by
      have : (j + 1) * M ≤ c * M := Nat.mul_le_mul_right M hjc
      have : (j + 1) * M = j * M + M := by ring
      omega
    rw [testBit_eq_false_of_lt_two_pow hP h2]
    simp [hjc.ne]
  · simp
  · have h1 : ¬ j * M ≤ c * M + t := by
      have : (c + 1) * M ≤ j * M := Nat.mul_le_mul_right M hjc
      have : (c + 1) * M = c * M + M := by ring
      omega
    simp [h1, hjc.ne']

/-- The number `2 ^ M - 1` is below `2 ^ M`. -/
theorem two_pow_sub_one_lt (M : ℕ) : 2 ^ M - 1 < 2 ^ M :=
  Nat.sub_lt (Nat.pos_of_ne_zero (by positivity)) Nat.one_pos

/-- The binary digit of `digit M v` at the place `c * M + t`, `t < M`, says whether `v = c`. -/
theorem testBit_digit {M t : ℕ} (ht : t < M) (v c : ℕ) :
    (digit M v).testBit (c * M + t) = decide (v = c) := by
  rw [digit, testBit_shiftLeft_mul (two_pow_sub_one_lt M) ht, Nat.testBit_two_pow_sub_one]
  simp [ht]

/-- For `P` below `2 ^ M`, `t < M` and `c < 6`, the binary digit of `rep6 M P` at the place
`c * M + t` is the digit of `P` at the place `t`. -/
theorem testBit_rep6 {P M t c : ℕ} (hP : P < 2 ^ M) (ht : t < M) (hc : c < 6) :
    (rep6 M P).testBit (c * M + t) = P.testBit t := by
  have h0 : P.testBit (c * M + t) = (decide (0 = c) && P.testBit t) := by
    have := testBit_shiftLeft_mul hP ht 0 c
    rwa [zero_mul, Nat.shiftLeft_zero] at this
  simp only [rep6, Nat.testBit_or, testBit_shiftLeft_mul hP ht, h0]
  interval_cases c <;> simp

/-- A number below `2 ^ M` moved `j * M` places, `j < 6`, is below `2 ^ (6 * M)`. -/
theorem shiftLeft_mul_lt {P M j : ℕ} (hP : P < 2 ^ M) (hj : j < 6) :
    P <<< (j * M) < 2 ^ (6 * M) := by
  rw [Nat.shiftLeft_eq]
  calc P * 2 ^ (j * M) < 2 ^ M * 2 ^ (j * M) :=
        Nat.mul_lt_mul_of_pos_right hP (by positivity)
    _ = 2 ^ ((j + 1) * M) := by rw [← pow_add]; ring_nf
    _ ≤ 2 ^ (6 * M) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right M (by omega))

/-- For `v < 6` the number `digit M v` is below `2 ^ (6 * M)`. -/
theorem digit_lt {M v : ℕ} (hv : v < 6) : digit M v < 2 ^ (6 * M) :=
  shiftLeft_mul_lt (two_pow_sub_one_lt M) hv

/-- For `P` below `2 ^ M` the number `rep6 M P` is below `2 ^ (6 * M)`. -/
theorem rep6_lt {P M : ℕ} (hP : P < 2 ^ M) : rep6 M P < 2 ^ (6 * M) := by
  have h0 : P < 2 ^ (6 * M) := by
    have := shiftLeft_mul_lt hP (j := 0) (by norm_num)
    rwa [zero_mul, Nat.shiftLeft_zero] at this
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow
    (Nat.or_lt_two_pow h0 (shiftLeft_mul_lt hP (by norm_num))) (shiftLeft_mul_lt hP (by norm_num)))
    (shiftLeft_mul_lt hP (by norm_num))) (shiftLeft_mul_lt hP (by norm_num)))
    (shiftLeft_mul_lt hP (by norm_num))

/-- The numbers of `m` strands have their binary digits at the places below `6 ^ m`. -/
theorem planes_lt : ∀ (m : ℕ), ∀ x ∈ planes m, x.All fun P => P < 2 ^ 6 ^ m
  | 0, x, hx => by simp [planes] at hx
  | m + 1, x, hx => by
    have h6 : 6 ^ (m + 1) = 6 * 6 ^ m := by ring
    rw [planes, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | ⟨y, hy, rfl⟩
    · rw [h6]
      have d : ∀ v < 6, digit (6 ^ m) v < 2 ^ (6 * 6 ^ m) := fun v hv => digit_lt hv
      exact ⟨Nat.or_lt_two_pow (d 0 (by norm_num)) (d 3 (by norm_num)),
        Nat.or_lt_two_pow (d 1 (by norm_num)) (d 4 (by norm_num)),
        Nat.or_lt_two_pow (d 2 (by norm_num)) (d 5 (by norm_num)),
        Nat.or_lt_two_pow (Nat.or_lt_two_pow (d 0 (by norm_num)) (d 1 (by norm_num)))
          (d 2 (by norm_num)),
        Nat.or_lt_two_pow (Nat.or_lt_two_pow (d 3 (by norm_num)) (d 4 (by norm_num)))
          (d 5 (by norm_num))⟩
    · obtain ⟨h0, h1, h2, h3, h4⟩ := planes_lt m y hy
      rw [h6]
      exact ⟨rep6_lt h0, rep6_lt h1, rep6_lt h2, rep6_lt h3, rep6_lt h4⟩

/-- The binary digits at the place `c * M + t`, `t < M`, of the five numbers of a new strand are the
truth values of the code `c < 6`. -/
theorem map_testBit_newStrand {M t c : ℕ} (ht : t < M) (hc : c < 6) :
    (newStrand M).map (fun P => P.testBit (c * M + t)) = hotOfCode c := by
  simp only [newStrand, Hot.map, Nat.testBit_or, testBit_digit ht, hotOfCode]
  interval_cases c <;> decide

/-- **The binary digits of the numbers of the strands.**  For a row `l` of codes in `0, …, 5`
the binary digits at the place `index l` of the numbers of the strands are the truth values of
the codes of the row. -/
theorem map_testBit_planes : ∀ (l : List ℕ), (∀ c ∈ l, c < 6) →
    index l < 6 ^ l.length ∧
      (planes l.length).map (Hot.map fun P => P.testBit (index l)) = l.map hotOfCode
  | [], _ => by simp [index, planes]
  | c :: l, hl => by
    obtain ⟨ht, ih⟩ := map_testBit_planes l fun d hd => hl d (List.mem_cons_of_mem _ hd)
    have hc : c < 6 := hl c List.mem_cons_self
    refine ⟨?_, ?_⟩
    · have : (c + 1) * 6 ^ l.length ≤ 6 * 6 ^ l.length := Nat.mul_le_mul_right _ (by omega)
      have h6 : 6 ^ (l.length + 1) = 6 * 6 ^ l.length := by ring
      have : (c + 1) * 6 ^ l.length = c * 6 ^ l.length + 6 ^ l.length := by ring
      rw [List.length_cons, index, h6]
      omega
    · rw [List.length_cons, planes, List.map_cons, List.map_cons, index,
        map_testBit_newStrand ht hc, List.map_map, ← ih]
      refine congrArg₂ _ rfl (List.map_congr_left fun x hx => ?_)
      obtain ⟨h0, h1, h2, h3, h4⟩ := planes_lt l.length x hx
      simp only [Function.comp_apply, Hot.map, testBit_rep6 h0 ht hc, testBit_rep6 h1 ht hc,
        testBit_rep6 h2 ht hc, testBit_rep6 h3 ht hc, testBit_rep6 h4 ht hc]

/-! ### The fixed tuples -/

/-- The row of codes of a tuple on `n` strands has length `n`. -/
theorem length_codeRow {n : ℕ} (f : Fin n → Equiv.Perm (Fin 3)) : (codeRow f).length = n := by
  simp [codeRow]

/-- The codes in the row of a tuple are below `6`. -/
theorem codeRow_lt {n : ℕ} (f : Fin n → Equiv.Perm (Fin 3)) : ∀ c ∈ codeRow f, c < 6 := by
  intro c hc
  rw [codeRow, List.mem_ofFn] at hc
  obtain ⟨k, rfl⟩ := hc
  exact code_lt _

/-- Two tuples of permutations of three points with the same row of codes are equal. -/
theorem codeRow_injective {n : ℕ} :
    Function.Injective (codeRow : (Fin n → Equiv.Perm (Fin 3)) → List ℕ) := by
  intro f g h
  funext k
  exact code_injective (congrFun (List.ofFn_injective h) k)

/-- **The binary digits of `fixedMask`.**  The digit at the index of the row of codes of a
tuple `f` of permutations of three points says whether the braid word `w` fixes `f`. -/
theorem testBit_fixedMask {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (f : Fin n → Equiv.Perm (Fin 3)) :
    (fixedMask n (w.map fun x => (x.1.val, x.2))).testBit (index (codeRow f)) =
      decide (artinTuple w f = f) := by
  obtain ⟨ht, hp⟩ := map_testBit_planes (codeRow f) (codeRow_lt f)
  rw [length_codeRow, map_hotOfCode_codeRow] at hp
  rw [length_codeRow] at ht
  have hand : ∀ x y : ℕ, (Nat.land x y).testBit (index (codeRow f)) =
      (x.testBit (index (codeRow f)) && y.testBit (index (codeRow f))) :=
    fun x y => Nat.testBit_and x y _
  have hor : ∀ x y : ℕ, (Nat.lor x y).testBit (index (codeRow f)) =
      (x.testBit (index (codeRow f)) || y.testBit (index (codeRow f))) :=
    fun x y => Nat.testBit_or x y _
  have e1 := map_eqAll (h := fun P : ℕ => P.testBit (index (codeRow f))) hand hor (2 ^ 6 ^ n - 1)
    (runWord Nat.land Nat.lor (w.map fun x => (x.1.val, x.2)) (planes n)) (planes n)
  have e2 := map_runWord (h := fun P : ℕ => P.testBit (index (codeRow f))) hand hor
    (w.map fun x => (x.1.val, x.2)) (planes n)
  beta_reduce at e1
  rw [fixedMask, e1, e2, hp, runWord_encT, Nat.testBit_two_pow_sub_one, decide_eq_true ht,
    eqAll_encT]

/-- The number whose binary digits are `1` at the places of a list. -/
def maskOf (l : List ℕ) : ℕ := l.foldr (fun a m => 2 ^ a ||| m) 0

/-- The binary digit of `maskOf l` at a place `t` says whether `t` is in the list `l`. -/
theorem testBit_maskOf (l : List ℕ) (t : ℕ) : (maskOf l).testBit t = decide (t ∈ l) := by
  induction l with
  | nil => simp [maskOf]
  | cons a l ih =>
    rw [maskOf, List.foldr_cons, ← maskOf, Nat.testBit_or, ih, Nat.testBit_two_pow]
    simp [eq_comm]

/-- Two rows of codes below `6` with the same truth values are equal. -/
theorem eq_of_map_hotOfCode_eq : ∀ {l l' : List ℕ}, (∀ c ∈ l, c < 6) → (∀ c ∈ l', c < 6) →
    l.map hotOfCode = l'.map hotOfCode → l = l'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | c :: l, d :: l', hl, hl', h => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    rw [hotOfCode_injOn c (hl c List.mem_cons_self) d (hl' d List.mem_cons_self) h.1,
      eq_of_map_hotOfCode_eq (fun e he => hl e (List.mem_cons_of_mem _ he))
        (fun e he => hl' e (List.mem_cons_of_mem _ he)) h.2]

/-- Two rows of codes in `0, …, 5` of the same length with the same index are equal. -/
theorem eq_of_index_eq {l l' : List ℕ} (hl : ∀ c ∈ l, c < 6) (hl' : ∀ c ∈ l', c < 6)
    (hlen : l.length = l'.length) (h : index l = index l') : l = l' := by
  have h1 := (map_testBit_planes l hl).2
  have h2 := (map_testBit_planes l' hl').2
  rw [hlen, h, h2] at h1
  exact (eq_of_map_hotOfCode_eq hl' hl h1).symm

/-- **The fixed tuples from `fixedMask`.**  Let `sols` be a list of rows of `n` codes in
`0, …, 5` such that `fixedMask n w` is the number with the binary digits at the indices of these
rows.  Then a tuple of permutations of three points is fixed by the braid word `w` exactly when
its row of codes is in `sols`. -/
theorem artinTuple_eq_self_iff_mem {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (sols : List (List ℕ)) (hsols : ∀ l ∈ sols, l.length = n ∧ ∀ c ∈ l, c < 6)
    (h : fixedMask n (w.map fun x => (x.1.val, x.2)) = maskOf (sols.map index))
    (f : Fin n → Equiv.Perm (Fin 3)) : artinTuple w f = f ↔ codeRow f ∈ sols := by
  have key := testBit_fixedMask w f
  rw [h, testBit_maskOf] at key
  rw [← decide_eq_decide.mp key, List.mem_map]
  constructor
  · rintro ⟨l, hl, hidx⟩
    rwa [← eq_of_index_eq (hsols l hl).2 (codeRow_lt f)
      ((hsols l hl).1.trans (length_codeRow f).symm) hidx]
  · exact fun hf => ⟨_, hf, rfl⟩

/-- Every row of `n` codes in `0, …, 5` is the row of codes of a tuple. -/
theorem exists_codeRow_eq {n : ℕ} (l : List ℕ) (hlen : l.length = n) (hl : ∀ c ∈ l, c < 6) :
    ∃ f : Fin n → Equiv.Perm (Fin 3), codeRow f = l := by
  subst hlen
  choose g hg using fun k : Fin l.length => exists_code_eq l[k] (hl _ (List.getElem_mem _))
  refine ⟨g, ?_⟩
  rw [codeRow]
  simp only [hg]
  exact List.ofFn_getElem

/-- The entry at the place `k` of the row of codes of a tuple `f` is the code of `f k`. -/
theorem getD_codeRow {n : ℕ} (f : Fin n → Equiv.Perm (Fin 3)) (k : Fin n) :
    (codeRow f).getD k.val 0 = code (f k) := by
  simp [codeRow, List.getD_eq_getElem?_getD]

/-- **Counting the fixed tuples with a given entry.**  Let `sols` be a list without repetition
of rows of `n` codes such that `fixedMask n w` is the number with the binary digits at the
indices of these rows.  Then the tuples of permutations of three points that the braid word `w`
fixes and whose entry at the place `k` is `y` are as many as the rows of `sols` with the code of
`y` at the place `k`. -/
theorem card_fixed_apply_eq {n : ℕ} (w : List (Fin (n - 1) × Bool)) (sols : List (List ℕ))
    (hsols : ∀ l ∈ sols, l.length = n ∧ ∀ c ∈ l, c < 6) (hnd : sols.Nodup)
    (h : fixedMask n (w.map fun x => (x.1.val, x.2)) = maskOf (sols.map index)) (k : Fin n)
    (y : Equiv.Perm (Fin 3)) :
    Nat.card {f : Fin n → Equiv.Perm (Fin 3) // artinTuple w f = f ∧ f k = y} =
      (sols.filter fun l => l.getD k.val 0 = code y).length := by
  classical
  set L := sols.filter fun l => l.getD k.val 0 = code y with hL
  have hmem : ∀ f : Fin n → Equiv.Perm (Fin 3),
      artinTuple w f = f ∧ f k = y ↔ codeRow f ∈ L := by
    intro f
    rw [hL, List.mem_filter, artinTuple_eq_self_iff_mem w sols hsols h f, getD_codeRow,
      decide_eq_true_eq, code_injective.eq_iff]
  have e : {f : Fin n → Equiv.Perm (Fin 3) // artinTuple w f = f ∧ f k = y} ≃
      {l : List ℕ // l ∈ L.toFinset} :=
    Equiv.ofBijective (fun f => ⟨codeRow f.1, List.mem_toFinset.2 ((hmem f.1).1 f.2)⟩)
      ⟨fun f g hfg => Subtype.ext (codeRow_injective (congrArg Subtype.val hfg)), fun l => by
        have hl : l.1 ∈ L := List.mem_toFinset.1 l.2
        have hl' : l.1 ∈ sols := (List.mem_filter.1 hl).1
        obtain ⟨f, hf⟩ := exists_codeRow_eq l.1 (hsols _ hl').1 (hsols _ hl').2
        exact ⟨⟨f, (hmem f).2 (hf ▸ hl)⟩, Subtype.ext hf⟩⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup (hnd.filter _)]

end PermThree

end Braid
