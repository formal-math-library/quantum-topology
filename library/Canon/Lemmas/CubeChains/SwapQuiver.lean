/-
Chains of lettered arrows modulo swaps of adjacent arrows: unique factorisation.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Finite.Sigma

/-!
# Quivers with a swap operation

A `SwapQuiver` is a quiver whose arrows carry letters and in which every composable pair
of arrows `p ⟶ q ⟶ r` can be swapped to a composable pair `p ⟶ q' ⟶ r` carrying the same
two letters in the other order.  The model is the cube `{0,1}^n` decorated with
correspondences on its edges and bijections on its two-dimensional faces: an arrow turns
one coordinate from `1` to `0` (its letter), and the swap is the bijection of the face.

When the swap is an involution satisfying the hexagon relation (the two ways of reversing
a composable triple agree), chains of arrows modulo swaps behave like the morphisms of a
category in which every morphism factors uniquely through every intermediate level.  This
is the combinatorial content of Lemmas 4.4 and 4.5 of Lawson, Lipshitz and Sarkar,
*Khovanov homotopy type, Burnside category, and products*.

## Main definitions

* `CubeChains.SwapQuiver`, `CubeChains.SwapQuiver.IsCoherent`
* `CubeChains.SwapQuiver.Chain`, `CubeChains.SwapQuiver.HomQ`: chains and chains modulo
  swaps, with `compQ`, `idQ`, `consQ`, `single`.

## Main results

* `CubeChains.SwapQuiver.consQ_inj`, `CubeChains.SwapQuiver.exists_consQ`: a class of
  chains from `p` to `r` has a unique first arrow with a given letter of `p` not in `r`.
* `CubeChains.SwapQuiver.exists_compQ`, `CubeChains.SwapQuiver.compQ_inj`: unique factorisation
  through a level.
* `CubeChains.SwapQuiver.single_injective`, `CubeChains.SwapQuiver.single_surjective`: classes
  of chains across one level are arrows.
-/

universe u v w

namespace CubeChains

/-- A quiver on `Ob` whose arrows carry a letter in `I`, whose objects carry a finite set
of letters (the support), with an operation swapping a composable pair of arrows. -/
structure SwapQuiver (Ob : Type u) (I : Type w) where
  /-- The arrows from `p` to `q`. -/
  Hom : Ob → Ob → Type v
  /-- The letter of an arrow. -/
  letter : ∀ {p q : Ob}, Hom p q → I
  /-- The support of an object: the letters that arrows out of it may still carry. -/
  supp : Ob → Finset I
  /-- The swap of a composable pair of arrows. -/
  swap : ∀ {p q r : Ob}, Hom p q → Hom q r → (q' : Ob) × Hom p q' × Hom q' r

namespace SwapQuiver

variable {Ob : Type u} {I : Type w} (Q : SwapQuiver.{u, v, w} Ob I)

/-- Composable triples of arrows from `p` to `s`. -/
abbrev Triple (p s : Ob) : Type (max u v) :=
  (q : Ob) × (r : Ob) × Q.Hom p q × Q.Hom q r × Q.Hom r s

/-- Swap the first two arrows of a composable triple. -/
def swapFst {p s : Ob} (t : Q.Triple p s) : Q.Triple p s :=
  ⟨(Q.swap t.2.2.1 t.2.2.2.1).1, t.2.1, (Q.swap t.2.2.1 t.2.2.2.1).2.1,
    (Q.swap t.2.2.1 t.2.2.2.1).2.2, t.2.2.2.2⟩

/-- Swap the last two arrows of a composable triple. -/
def swapSnd {p s : Ob} (t : Q.Triple p s) : Q.Triple p s :=
  ⟨t.1, (Q.swap t.2.2.2.1 t.2.2.2.2).1, t.2.2.1, (Q.swap t.2.2.2.1 t.2.2.2.2).2.1,
    (Q.swap t.2.2.2.1 t.2.2.2.2).2.2⟩

/-- The laws of a swap quiver: an arrow removes its letter from the support, the swap
exchanges the letters, is an involution, and satisfies the hexagon relation. -/
structure IsCoherent [DecidableEq I] : Prop where
  /-- The letter of an arrow lies in the support of its source. -/
  letter_mem : ∀ {p q : Ob} (a : Q.Hom p q), Q.letter a ∈ Q.supp p
  /-- An arrow removes its letter from the support. -/
  supp_tgt : ∀ {p q : Ob} (a : Q.Hom p q), Q.supp q = (Q.supp p).erase (Q.letter a)
  /-- The first arrow of a swapped pair carries the letter of the second arrow. -/
  letter_swap_fst : ∀ {p q r : Ob} (a : Q.Hom p q) (b : Q.Hom q r),
    Q.letter (Q.swap a b).2.1 = Q.letter b
  /-- The second arrow of a swapped pair carries the letter of the first arrow. -/
  letter_swap_snd : ∀ {p q r : Ob} (a : Q.Hom p q) (b : Q.Hom q r),
    Q.letter (Q.swap a b).2.2 = Q.letter a
  /-- Swapping twice gives the pair back. -/
  swap_swap : ∀ {p q r : Ob} (a : Q.Hom p q) (b : Q.Hom q r),
    Q.swap (Q.swap a b).2.1 (Q.swap a b).2.2 = ⟨q, a, b⟩
  /-- The two ways of reversing a composable triple by three swaps agree. -/
  hexagon : ∀ {p s : Ob} (t : Q.Triple p s),
    Q.swapFst (Q.swapSnd (Q.swapFst t)) = Q.swapSnd (Q.swapFst (Q.swapSnd t))

/-- Chains of composable arrows from `p` to `r`. -/
inductive Chain : Ob → Ob → Type (max u v)
  | nil (p : Ob) : Chain p p
  | cons {p q r : Ob} (a : Q.Hom p q) (c : Chain q r) : Chain p r

namespace Chain

variable {Q}

/-- Concatenation of chains. -/
def comp : ∀ {p q r : Ob}, Q.Chain p q → Q.Chain q r → Q.Chain p r
  | _, _, _, nil _, d => d
  | _, _, _, cons a c, d => cons a (comp c d)

/-- The number of arrows of a chain. -/
def length : ∀ {p r : Ob}, Q.Chain p r → ℕ
  | _, _, nil _ => 0
  | _, _, cons _ c => length c + 1

/-- The arrows of a chain, as a list in the type of all arrows. -/
def toList : ∀ {p r : Ob}, Q.Chain p r → List ((p : Ob) × (q : Ob) × Q.Hom p q)
  | _, _, nil _ => []
  | _, _, cons a c => ⟨_, _, a⟩ :: toList c

/-- Concatenating with the empty chain on the left does nothing. -/
@[simp]
theorem nil_comp {p r : Ob} (c : Q.Chain p r) : comp (nil p) c = c :=
  rfl

/-- Concatenation of chains is associative. -/
theorem comp_assoc : ∀ {p q r s : Ob} (c : Q.Chain p q) (d : Q.Chain q r) (e : Q.Chain r s),
    comp (comp c d) e = comp c (comp d e)
  | _, _, _, _, nil _, _, _ => rfl
  | _, _, _, _, cons a c, d, e => congrArg (cons a) (comp_assoc c d e)

/-- A chain is determined by the list of its arrows. -/
theorem toList_injective : ∀ {p r : Ob} (c c' : Q.Chain p r), toList c = toList c' → c = c'
  | _, _, nil _, nil _, _ => rfl
  | _, _, nil _, cons _ _, h => by simp [toList] at h
  | _, _, cons _ _, nil _, h => by simp [toList] at h
  | _, _, cons a c, cons a' c', h => by
    simp only [toList, List.cons.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    rw [heq_eq_eq] at h1
    subst h1
    rw [toList_injective c c' h2]

end Chain

/-- One swap of two adjacent arrows somewhere in a chain. -/
inductive Step : ∀ {p r : Ob}, Q.Chain p r → Q.Chain p r → Prop
  | head {p q r s : Ob} (a : Q.Hom p q) (b : Q.Hom q r) (c : Q.Chain r s) :
      Step (Chain.cons a (Chain.cons b c))
        (Chain.cons (Q.swap a b).2.1 (Chain.cons (Q.swap a b).2.2 c))
  | tail {p q r : Ob} (a : Q.Hom p q) {c c' : Q.Chain q r} (h : Step c c') :
      Step (Chain.cons a c) (Chain.cons a c')

/-- Chains from `p` to `r` modulo swaps of adjacent arrows. -/
def HomQ (p r : Ob) : Type (max u v) :=
  Quot (Q.Step (p := p) (r := r))

variable {Q}

/-- The class of a chain. -/
def Chain.toHomQ {p r : Ob} (c : Q.Chain p r) : Q.HomQ p r :=
  Quot.mk _ c

/-- A swap in the first chain is a swap in the concatenation. -/
theorem Step.comp_right {p q r : Ob} {c c' : Q.Chain p q} (h : Q.Step c c') (d : Q.Chain q r) :
    Q.Step (c.comp d) (c'.comp d) := by
  induction h with
  | head a b c => exact Step.head a b (c.comp d)
  | tail a _ ih => exact Step.tail a (ih d)

/-- A swap in the second chain is a swap in the concatenation. -/
theorem Step.comp_left : ∀ {p q r : Ob} (c : Q.Chain p q) {d d' : Q.Chain q r},
    Q.Step d d' → Q.Step (c.comp d) (c.comp d')
  | _, _, _, Chain.nil _, _, _, h => h
  | _, _, _, Chain.cons a c, _, _, h => Step.tail a (Step.comp_left c h)

variable (Q)

/-- The class of the empty chain. -/
def idQ (p : Ob) : Q.HomQ p p :=
  (Chain.nil p).toHomQ

variable {Q}

/-- Composition of classes of chains: concatenation. -/
def compQ {p q r : Ob} (f : Q.HomQ p q) (g : Q.HomQ q r) : Q.HomQ p r :=
  Quot.lift₂ (fun c d => (c.comp d).toHomQ) (fun c _ _ h => Quot.sound (Step.comp_left c h))
    (fun _ _ d h => Quot.sound (Step.comp_right h d)) f g

/-- Putting an arrow in front of a class of chains. -/
def consQ {p q r : Ob} (a : Q.Hom p q) (g : Q.HomQ q r) : Q.HomQ p r :=
  Quot.lift (fun c => (Chain.cons a c).toHomQ) (fun _ _ h => Quot.sound (Step.tail a h)) g

/-- The class of the chain consisting of one arrow. -/
def single {p q : Ob} (a : Q.Hom p q) : Q.HomQ p q :=
  (Chain.cons a (Chain.nil q)).toHomQ

/-- Every class of chains has a representative. -/
theorem HomQ.ind {p r : Ob} {motive : Q.HomQ p r → Prop}
    (h : ∀ c : Q.Chain p r, motive c.toHomQ) (f : Q.HomQ p r) : motive f :=
  Quot.ind h f

/-- The empty chain is a left unit. -/
@[simp]
theorem idQ_compQ {p r : Ob} (f : Q.HomQ p r) : compQ (Q.idQ p) f = f := by
  induction f using HomQ.ind with | h c => ?_
  rfl

/-- Composition of classes of chains is associative. -/
theorem compQ_assoc {p q r s : Ob} (f : Q.HomQ p q) (g : Q.HomQ q r) (h : Q.HomQ r s) :
    compQ (compQ f g) h = compQ f (compQ g h) := by
  induction f using HomQ.ind with | h c => ?_
  induction g using HomQ.ind with | h d => ?_
  induction h using HomQ.ind with | h e => ?_
  exact congrArg Chain.toHomQ (Chain.comp_assoc c d e)

/-- Putting an arrow in front commutes with composition. -/
theorem consQ_compQ {p q r s : Ob} (a : Q.Hom p q) (f : Q.HomQ q r) (g : Q.HomQ r s) :
    compQ (consQ a f) g = consQ a (compQ f g) := by
  induction f using HomQ.ind with | h c => ?_
  induction g using HomQ.ind with | h d => ?_
  rfl

/-- Putting an arrow in front is composing with the class of that arrow. -/
theorem single_compQ {p q r : Ob} (a : Q.Hom p q) (g : Q.HomQ q r) :
    compQ (single a) g = consQ a g := by
  induction g using HomQ.ind with | h c => ?_
  rfl

/-- The class of an arrow is that arrow put in front of the empty chain. -/
theorem consQ_idQ {p q : Ob} (a : Q.Hom p q) : consQ a (Q.idQ q) = single a :=
  rfl

/-- Swapping the first two arrows does not change the class. -/
theorem consQ_consQ_swap {p q r s : Ob} (a : Q.Hom p q) (b : Q.Hom q r) (g : Q.HomQ r s) :
    consQ (Q.swap a b).2.1 (consQ (Q.swap a b).2.2 g) = consQ a (consQ b g) := by
  induction g using HomQ.ind with | h c => ?_
  exact (Quot.sound (Step.head a b c)).symm

/-- The two composites around a swapped pair agree. -/
theorem single_compQ_single_swap {p q r : Ob} (a : Q.Hom p q) (b : Q.Hom q r) :
    compQ (single (Q.swap a b).2.1) (single (Q.swap a b).2.2) = compQ (single a) (single b) := by
  rw [single_compQ, single_compQ]
  exact consQ_consQ_swap a b (Q.idQ r)

/-! ### Bringing a letter to the front -/

/-- A first arrow together with a class of chains after it. -/
abbrev Front (Q : SwapQuiver.{u, v, w} Ob I) (p r : Ob) : Type (max u v) :=
  (q : Ob) × Q.Hom p q × Q.HomQ q r

/-- The class of chains obtained by putting the first arrow back. -/
def Front.toHomQ {p r : Ob} (x : Q.Front p r) : Q.HomQ p r :=
  consQ x.2.1 x.2.2

/-- Put the second arrow of a pair in front of a class of chains, keeping the first arrow
apart. -/
def frontOfPair {p r s : Ob} (x : (q : Ob) × Q.Hom p q × Q.Hom q r) (g : Q.HomQ r s) :
    Q.Front p s :=
  ⟨x.1, x.2.1, consQ x.2.2 g⟩

/-- Move the first arrow of `x` in front of the arrow `a`, by one swap. -/
def pushFront {p q r : Ob} (a : Q.Hom p q) (x : Q.Front q r) : Q.Front p r :=
  frontOfPair (Q.swap a x.2.1) x.2.2

/-- The first two arrows of a composable triple followed by a class of chains, with the
first arrow kept apart. -/
def frontOfTriple {p s t : Ob} (x : Q.Triple p s) (g : Q.HomQ s t) : Q.Front p t :=
  ⟨x.1, x.2.2.1, consQ x.2.2.2.1 (consQ x.2.2.2.2 g)⟩

/-- Swapping the last two arrows of the triple does not change `frontOfTriple`. -/
theorem frontOfTriple_swapSnd {p s t : Ob} (x : Q.Triple p s) (g : Q.HomQ s t) :
    frontOfTriple (Q.swapSnd x) g = frontOfTriple x g := by
  obtain ⟨q, r, a, b, c⟩ := x
  exact congrArg (fun h => (⟨q, a, h⟩ : Q.Front p t)) (consQ_consQ_swap b c g)

section Bubble

variable [DecidableEq I]

/-- Bring the arrow with letter `i` to the front of a chain by successive swaps; `none`
if no arrow of the chain carries the letter `i`. -/
def bubble (i : I) : ∀ {p r : Ob}, Q.Chain p r → Option (Q.Front p r)
  | _, _, Chain.nil _ => none
  | _, _, Chain.cons a c =>
    if Q.letter a = i then some ⟨_, a, c.toHomQ⟩ else (bubble i c).map (pushFront a)

/-- `bubble` on a chain whose first arrow carries the letter. -/
theorem bubble_cons_of_eq {i : I} {p q r : Ob} (a : Q.Hom p q) (c : Q.Chain q r)
    (h : Q.letter a = i) : bubble i (Chain.cons a c) = some ⟨_, a, c.toHomQ⟩ := by
  simp [bubble, h]

/-- `bubble` on a chain whose first arrow does not carry the letter. -/
theorem bubble_cons_of_ne {i : I} {p q r : Ob} (a : Q.Hom p q) (c : Q.Chain q r)
    (h : Q.letter a ≠ i) : bubble i (Chain.cons a c) = (bubble i c).map (pushFront a) := by
  simp [bubble, h]

/-- Consecutive arrows carry different letters. -/
theorem IsCoherent.letter_ne (coh : Q.IsCoherent) {p q r : Ob} (a : Q.Hom p q) (b : Q.Hom q r) :
    Q.letter a ≠ Q.letter b := by
  intro h
  have hb := coh.letter_mem b
  rw [coh.supp_tgt a, ← h] at hb
  exact Finset.notMem_erase _ _ hb

/-- Moving an arrow in front of two arrows, or in front of the swapped pair, gives the same
result: this is the hexagon relation. -/
theorem pushFront_pushFront_swap (coh : Q.IsCoherent) {p q r s : Ob} (a : Q.Hom p q)
    (b : Q.Hom q r) (x : Q.Front r s) :
    pushFront (Q.swap a b).2.1 (pushFront (Q.swap a b).2.2 x) = pushFront a (pushFront b x) := by
  obtain ⟨t, e, g⟩ := x
  have key := coh.hexagon (⟨q, r, a, b, e⟩ : Q.Triple p t)
  have h1 : pushFront a (pushFront b ⟨t, e, g⟩) =
      frontOfTriple (Q.swapFst (Q.swapSnd (⟨q, r, a, b, e⟩ : Q.Triple p t))) g := rfl
  have h2 : pushFront (Q.swap a b).2.1 (pushFront (Q.swap a b).2.2 ⟨t, e, g⟩) =
      frontOfTriple (Q.swapFst (Q.swapSnd (Q.swapFst (⟨q, r, a, b, e⟩ : Q.Triple p t)))) g := rfl
  rw [h1, h2, key, frontOfTriple_swapSnd]

/-- `bubble` does not see swaps of adjacent arrows. -/
theorem bubble_step (coh : Q.IsCoherent) (i : I) {p r : Ob} {c c' : Q.Chain p r}
    (h : Q.Step c c') : bubble i c = bubble i c' := by
  induction h with
  | @head p q r s a b c =>
    by_cases ha : Q.letter a = i
    · have hb : Q.letter (Q.swap a b).2.1 ≠ i := by
        rw [coh.letter_swap_fst, ← ha]
        exact (coh.letter_ne a b).symm
      have hb' : Q.letter (Q.swap a b).2.2 = i := by rw [coh.letter_swap_snd, ha]
      rw [bubble_cons_of_eq a _ ha, bubble_cons_of_ne _ _ hb, bubble_cons_of_eq _ _ hb',
        Option.map_some]
      have hs := coh.swap_swap a b
      change _ = some (frontOfPair (Q.swap (Q.swap a b).2.1 (Q.swap a b).2.2) c.toHomQ)
      rw [hs]
      rfl
    · by_cases hb : Q.letter b = i
      · have hb' : Q.letter (Q.swap a b).2.1 = i := by rw [coh.letter_swap_fst, hb]
        rw [bubble_cons_of_ne a _ ha, bubble_cons_of_eq b _ hb, bubble_cons_of_eq _ _ hb',
          Option.map_some]
        rfl
      · have ha' : Q.letter (Q.swap a b).2.1 ≠ i := by rw [coh.letter_swap_fst]; exact hb
        have hb' : Q.letter (Q.swap a b).2.2 ≠ i := by rw [coh.letter_swap_snd]; exact ha
        rw [bubble_cons_of_ne a _ ha, bubble_cons_of_ne b _ hb, bubble_cons_of_ne _ _ ha',
          bubble_cons_of_ne _ _ hb', Option.map_map, Option.map_map]
        congr 1
        funext x
        exact (pushFront_pushFront_swap coh a b x).symm
  | @tail p q r a c c' h ih =>
    by_cases ha : Q.letter a = i
    · rw [bubble_cons_of_eq a _ ha, bubble_cons_of_eq a _ ha]
      exact congrArg (fun g => some (⟨q, a, g⟩ : Q.Front p r)) (Quot.sound h)
    · rw [bubble_cons_of_ne a _ ha, bubble_cons_of_ne a _ ha, ih]

/-- Bring the arrow with letter `i` to the front of a class of chains. -/
def bubbleQ (coh : Q.IsCoherent) (i : I) {p r : Ob} (f : Q.HomQ p r) : Option (Q.Front p r) :=
  Quot.lift (bubble i) (fun _ _ h => bubble_step coh i h) f

/-- If the first arrow carries the letter, `bubbleQ` returns it. -/
theorem bubbleQ_consQ (coh : Q.IsCoherent) {i : I} {p q r : Ob} (a : Q.Hom p q)
    (g : Q.HomQ q r) (h : Q.letter a = i) : bubbleQ coh i (consQ a g) = some ⟨q, a, g⟩ := by
  induction g using HomQ.ind with | h c => ?_
  exact bubble_cons_of_eq a c h

/-- What `bubble` returns carries the letter and represents the chain. -/
theorem bubble_eq_some (coh : Q.IsCoherent) {i : I} : ∀ {p r : Ob} (c : Q.Chain p r)
    (x : Q.Front p r), bubble i c = some x → Q.letter x.2.1 = i ∧ x.toHomQ = c.toHomQ
  | _, _, Chain.nil _, _, h => by simp [bubble] at h
  | _, _, Chain.cons a c, x, h => by
    by_cases ha : Q.letter a = i
    · rw [bubble_cons_of_eq a c ha, Option.some.injEq] at h
      subst h
      exact ⟨ha, rfl⟩
    · rw [bubble_cons_of_ne a c ha, Option.map_eq_some_iff] at h
      obtain ⟨y, hy, rfl⟩ := h
      obtain ⟨h1, h2⟩ := bubble_eq_some coh c y hy
      obtain ⟨t, e, g⟩ := y
      refine ⟨(coh.letter_swap_fst a e).trans h1, ?_⟩
      change consQ (Q.swap a e).2.1 (consQ (Q.swap a e).2.2 g) = _
      rw [consQ_consQ_swap]
      exact congrArg (consQ a) h2

/-- `bubble` succeeds when the letter lies in the support of the source and not in the
support of the target. -/
theorem bubble_isSome (coh : Q.IsCoherent) {i : I} : ∀ {p r : Ob} (c : Q.Chain p r),
    i ∈ Q.supp p → i ∉ Q.supp r → (bubble i c).isSome
  | _, _, Chain.nil _, h1, h2 => absurd h1 h2
  | _, _, Chain.cons a c, h1, h2 => by
    by_cases ha : Q.letter a = i
    · rw [bubble_cons_of_eq a c ha]
      rfl
    · rw [bubble_cons_of_ne a c ha, Option.isSome_map]
      refine bubble_isSome coh c ?_ h2
      rw [coh.supp_tgt a]
      exact Finset.mem_erase.mpr ⟨fun h => ha h.symm, h1⟩

/-- **First-letter decomposition, uniqueness.** If two classes of chains starting with
arrows of the same letter agree, the arrows and the remaining classes agree. -/
theorem consQ_inj (coh : Q.IsCoherent) {p q q' r : Ob} {a : Q.Hom p q} {a' : Q.Hom p q'}
    {g : Q.HomQ q r} {g' : Q.HomQ q' r} (hl : Q.letter a = Q.letter a')
    (h : consQ a g = consQ a' g') : (⟨q, a, g⟩ : Q.Front p r) = ⟨q', a', g'⟩ := by
  have h1 := bubbleQ_consQ coh a g rfl
  have h2 := bubbleQ_consQ coh a' g' hl.symm
  rw [h, h2] at h1
  exact (Option.some.inj h1).symm

/-- **First-letter decomposition, existence.** A class of chains from `p` to `r` starts,
for each letter of the support of `p` that is not in the support of `r`, with an arrow
carrying that letter. -/
theorem exists_consQ (coh : Q.IsCoherent) {p r : Ob} (f : Q.HomQ p r) {i : I}
    (h1 : i ∈ Q.supp p) (h2 : i ∉ Q.supp r) :
    ∃ x : Q.Front p r, Q.letter x.2.1 = i ∧ x.toHomQ = f := by
  induction f using HomQ.ind with | h c => ?_
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (bubble_isSome coh c h1 h2)
  exact ⟨x, bubble_eq_some coh c x hx⟩

end Bubble

/-! ### Supports, lengths and levels -/

section Level

variable [DecidableEq I]

/-- The length of a chain is the number of letters that it removes from the support. -/
theorem Chain.length_add_card (coh : Q.IsCoherent) : ∀ {p r : Ob} (c : Q.Chain p r),
    c.length + (Q.supp r).card = (Q.supp p).card
  | _, _, Chain.nil _ => by simp [Chain.length]
  | _, _, Chain.cons a c => by
    have h := Chain.length_add_card coh c
    rw [coh.supp_tgt a] at h
    have h' := Finset.card_erase_add_one (coh.letter_mem a)
    simp only [Chain.length]
    omega

/-- The support of the target of a chain is contained in the support of its source. -/
theorem Chain.supp_subset (coh : Q.IsCoherent) : ∀ {p r : Ob} (_ : Q.Chain p r),
    Q.supp r ⊆ Q.supp p
  | _, _, Chain.nil _ => Finset.Subset.refl _
  | _, _, Chain.cons a c => by
    have h := Chain.supp_subset coh c
    rw [coh.supp_tgt a] at h
    exact h.trans (Finset.erase_subset _ _)

/-- A chain between objects with supports of the same size joins an object to itself. -/
theorem Chain.eq_of_card_eq (coh : Q.IsCoherent) : ∀ {p r : Ob} (_ : Q.Chain p r),
    (Q.supp p).card = (Q.supp r).card → p = r
  | _, _, Chain.nil _, _ => rfl
  | _, _, Chain.cons a c, h => by
    have h' := Chain.length_add_card coh (Chain.cons a c)
    simp only [Chain.length] at h'
    omega

/-- A chain from an object to itself is empty. -/
theorem Chain.eq_nil (coh : Q.IsCoherent) {p : Ob} (c : Q.Chain p p) : c = Chain.nil p := by
  have h' := Chain.length_add_card coh c
  match c, h' with
  | Chain.nil _, _ => rfl
  | Chain.cons a c, h' =>
    simp only [Chain.length] at h'
    omega

/-- The support of the target of a class of chains is contained in that of its source. -/
theorem HomQ.supp_subset (coh : Q.IsCoherent) {p r : Ob} (f : Q.HomQ p r) :
    Q.supp r ⊆ Q.supp p := by
  induction f using HomQ.ind with | h c => ?_
  exact Chain.supp_subset coh c

/-- A class of chains between objects with supports of the same size joins an object to
itself. -/
theorem HomQ.eq_of_card_eq (coh : Q.IsCoherent) {p r : Ob} (f : Q.HomQ p r)
    (h : (Q.supp p).card = (Q.supp r).card) : p = r := by
  induction f using HomQ.ind with | h c => ?_
  exact Chain.eq_of_card_eq coh c h

/-- The only class of chains from an object to itself is that of the empty chain. -/
theorem HomQ.eq_idQ (coh : Q.IsCoherent) {p : Ob} (f : Q.HomQ p p) : f = Q.idQ p := by
  induction f using HomQ.ind with | h c => ?_
  rw [Chain.eq_nil coh c]
  rfl

/-- **Factorisation through a level, existence.** A class of chains from `p` to `r` factors
through an object whose support is any prescribed set between those of `r` and `p`. -/
theorem exists_compQ (coh : Q.IsCoherent) (T : Finset I) :
    ∀ (n : ℕ) {p r : Ob} (f : Q.HomQ p r), (Q.supp p).card = n → Q.supp r ⊆ T → T ⊆ Q.supp p →
      ∃ (q : Ob) (g : Q.HomQ p q) (h : Q.HomQ q r), Q.supp q = T ∧ compQ g h = f := by
  intro n
  induction n with
  | zero =>
    intro p r f hn _ h2
    have hp : Q.supp p = ∅ := Finset.card_eq_zero.mp hn
    refine ⟨p, Q.idQ p, f, ?_, idQ_compQ f⟩
    rw [hp] at h2 ⊢
    exact (Finset.subset_empty.mp h2).symm
  | succ n ih =>
    intro p r f hn h1 h2
    by_cases hT : Q.supp p = T
    · exact ⟨p, Q.idQ p, f, hT, idQ_compQ f⟩
    · obtain ⟨i, hi, hiT⟩ : ∃ i, i ∈ Q.supp p ∧ i ∉ T := by
        by_contra hcon
        exact hT (Finset.Subset.antisymm
          (fun j hj => by_contra fun hjT => hcon ⟨j, hj, hjT⟩) h2)
      obtain ⟨⟨p', a, f'⟩, ha, rfl⟩ := exists_consQ coh f hi (fun h => hiT (h1 h))
      have hp' : Q.supp p' = (Q.supp p).erase i := by rw [coh.supp_tgt a, ha]
      have hcard : (Q.supp p').card = n := by
        have := Finset.card_erase_add_one hi
        rw [hp']
        omega
      have hsub : T ⊆ Q.supp p' := by
        rw [hp']
        intro j hj
        exact Finset.mem_erase.mpr ⟨fun h => hiT (h ▸ hj), h2 hj⟩
      obtain ⟨q, g, h, hq, hgh⟩ := ih f' hcard h1 hsub
      refine ⟨q, consQ a g, h, hq, ?_⟩
      rw [consQ_compQ, hgh]
      rfl

/-- **Factorisation through a level, uniqueness.** Two factorisations of one class of chains
through objects with the same support are equal. -/
theorem compQ_inj (coh : Q.IsCoherent) :
    ∀ (n : ℕ) {p q q' r : Ob} (g : Q.HomQ p q) (h : Q.HomQ q r) (g' : Q.HomQ p q')
      (h' : Q.HomQ q' r), (Q.supp p).card = n → Q.supp q = Q.supp q' →
      compQ g h = compQ g' h' →
      (⟨q, g, h⟩ : (q : Ob) × Q.HomQ p q × Q.HomQ q r) = ⟨q', g', h'⟩ := by
  intro n
  induction n with
  | zero =>
    intro p q q' r g h g' h' hn hs e
    have hp : Q.supp p = ∅ := Finset.card_eq_zero.mp hn
    have hq : Q.supp q = ∅ := Finset.subset_empty.mp (hp ▸ HomQ.supp_subset coh g)
    have hq' : Q.supp q' = ∅ := Finset.subset_empty.mp (hp ▸ HomQ.supp_subset coh g')
    obtain rfl := HomQ.eq_of_card_eq coh g (by rw [hp, hq])
    obtain rfl := HomQ.eq_of_card_eq coh g' (by rw [hp, hq'])
    rw [HomQ.eq_idQ coh g, HomQ.eq_idQ coh g', idQ_compQ, idQ_compQ] at e
    rw [HomQ.eq_idQ coh g, HomQ.eq_idQ coh g', e]
  | succ n ih =>
    intro p q q' r g h g' h' hn hs e
    by_cases hT : Q.supp p = Q.supp q
    · obtain rfl := HomQ.eq_of_card_eq coh g (by rw [hT])
      obtain rfl := HomQ.eq_of_card_eq coh g' (by rw [← hs])
      rw [HomQ.eq_idQ coh g, HomQ.eq_idQ coh g', idQ_compQ, idQ_compQ] at e
      rw [HomQ.eq_idQ coh g, HomQ.eq_idQ coh g', e]
    · obtain ⟨i, hi, hiT⟩ : ∃ i, i ∈ Q.supp p ∧ i ∉ Q.supp q := by
        by_contra hcon
        exact hT (Finset.Subset.antisymm
          (fun j hj => by_contra fun hjT => hcon ⟨j, hj, hjT⟩) (HomQ.supp_subset coh g))
      obtain ⟨⟨p₁, a, g₁⟩, ha, rfl⟩ := exists_consQ coh g hi hiT
      obtain ⟨⟨p₁', a', g₁'⟩, ha', rfl⟩ := exists_consQ coh g' hi (hs ▸ hiT)
      change compQ (consQ a g₁) h = compQ (consQ a' g₁') h' at e
      rw [consQ_compQ, consQ_compQ] at e
      have key := consQ_inj coh (ha.trans ha'.symm) e
      rw [Sigma.mk.injEq] at key
      obtain ⟨rfl, key⟩ := key
      rw [heq_eq_eq, Prod.mk.injEq] at key
      obtain ⟨rfl, key⟩ := key
      have hcard : (Q.supp p₁).card = n := by
        have := Finset.card_erase_add_one hi
        rw [coh.supp_tgt a, ha]
        omega
      have := ih g₁ h g₁' h' hcard hs key
      rw [Sigma.mk.injEq] at this
      obtain ⟨rfl, this⟩ := this
      rw [heq_eq_eq, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      rfl

/-- The class of an arrow determines the arrow. -/
theorem single_injective (coh : Q.IsCoherent) {p q : Ob} :
    Function.Injective (single : Q.Hom p q → Q.HomQ p q) := by
  intro a a' h
  have h1 := bubbleQ_consQ coh a (Q.idQ q) rfl
  rw [consQ_idQ, h] at h1
  by_cases hl : Q.letter a' = Q.letter a
  · have h2 := bubbleQ_consQ coh a' (Q.idQ q) hl
    rw [consQ_idQ, h1, Option.some.injEq, Sigma.mk.injEq] at h2
    obtain ⟨_, h2⟩ := h2
    rw [heq_eq_eq, Prod.mk.injEq] at h2
    exact h2.1
  · have h2 : bubbleQ coh (Q.letter a) (single a') = none := by
      change bubble (Q.letter a) (Chain.cons a' (Chain.nil q)) = none
      rw [bubble_cons_of_ne a' _ hl]
      rfl
    rw [h1] at h2
    exact absurd h2 (Option.some_ne_none _)

/-- Every class of chains between objects whose supports differ by one letter is the class
of an arrow. -/
theorem single_surjective (coh : Q.IsCoherent) {p q : Ob}
    (h : (Q.supp p).card = (Q.supp q).card + 1) :
    Function.Surjective (single : Q.Hom p q → Q.HomQ p q) := by
  intro f
  induction f using HomQ.ind with | h c => ?_
  cases c with
  | nil => omega
  | cons a c =>
    have h1 := Finset.card_erase_add_one (coh.letter_mem a)
    rw [← coh.supp_tgt a] at h1
    obtain rfl := Chain.eq_of_card_eq coh c (by omega)
    rw [Chain.eq_nil coh c]
    exact ⟨a, rfl⟩

/-- Chains between two objects form a finite set when there are finitely many arrows. -/
theorem finite_chain (coh : Q.IsCoherent) [Finite Ob] [∀ p q, Finite (Q.Hom p q)] (p r : Ob) :
    Finite (Q.Chain p r) := by
  have hfin := List.finite_length_le ((p : Ob) × (q : Ob) × Q.Hom p q) (Q.supp p).card
  have : Finite {l : List ((p : Ob) × (q : Ob) × Q.Hom p q) // l.length ≤ (Q.supp p).card} :=
    hfin.to_subtype
  have hlen : ∀ {p r : Ob} (c : Q.Chain p r), c.toList.length = c.length := by
    intro p r c
    induction c with
    | nil p => rfl
    | cons a c ih => simp [Chain.toList, Chain.length, ih]
  refine Finite.of_injective
    (fun c : Q.Chain p r =>
      (⟨c.toList, by
        have := Chain.length_add_card coh c
        rw [hlen]
        omega⟩ : {l : List ((p : Ob) × (q : Ob) × Q.Hom p q) // l.length ≤ (Q.supp p).card}))
    ?_
  intro c c' h
  exact Chain.toList_injective c c' (Subtype.mk.inj h)

/-- Classes of chains between two objects form a finite set when there are finitely many
arrows. -/
theorem finite_homQ (coh : Q.IsCoherent) [Finite Ob] [∀ p q, Finite (Q.Hom p q)] (p r : Ob) :
    Finite (Q.HomQ p r) :=
  have := finite_chain coh p r
  Finite.of_surjective (Quot.mk _) Quot.mk_surjective

end Level

end SwapQuiver

end CubeChains
