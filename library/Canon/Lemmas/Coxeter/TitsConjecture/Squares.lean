import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.Group

/-!
# Squares of generators in images of reduced words

The word combinatorics behind the Crisp–Paris proof of Tits' conjecture. An automorphism `φ` of a
free group is given which maps a sub-basis `P` into the subgroup it generates and sends every
other generator `x` to `a x * x * b x`, with `a x` and `b x` in that subgroup and fixed by `φ`.
In the application `φ` is a power of a Dehn twist along the curve of a generator `t`, and `P`
consists of `t` and the arcs between the base points.

If every nontrivial `a x * b x` contains a square of `t`, then `φ` turns a word without squares
of `t` into a word whose squares of a generator `s` outside `P` were already there, and this
only when `a s * b s = 1`.

## Main definitions

* `CrispParis.HasSquare s g`: the reduced word of `g` contains two adjacent letters of `s`.

## Main statements

* `CrispParis.hasSquare_of_hasSquare_apply`: squares of a generator outside `P` in the image.
* `CrispParis.hasSquare_conj_zpow`: a conjugate of a power of a generator has a square.
-/

namespace CrispParis

open FreeGroup List

variable {X : Type*} [DecidableEq X]

/-- The reduced word of `g` has two adjacent letters which both come from the generator `s`; as
the word is reduced these two letters are equal. -/
def HasSquare (s : X) (g : FreeGroup X) : Prop :=
  ¬ IsChain (fun a b : X × Bool => a.1 = s → b.1 ≠ s) g.toWord

omit [DecidableEq X] in
/-- A list of letters none of which comes from `s` has no two adjacent letters of `s`. -/
theorem isChain_of_forall_mem_not {s : X} {L : List (X × Bool)} (hL : ∀ l ∈ L, l.1 ≠ s) :
    IsChain (fun a b : X × Bool => a.1 = s → b.1 ≠ s) L := by
  induction L with
  | nil => exact isChain_nil
  | cons l L ih =>
    exact isChain_cons.2 ⟨fun _ _ e => absurd e (hL l mem_cons_self),
      ih fun l' hl' => hL l' (mem_cons_of_mem _ hl')⟩

/-- An element and its inverse have the same squares. -/
theorem hasSquare_inv_iff {s : X} {g : FreeGroup X} : HasSquare s g⁻¹ ↔ HasSquare s g := by
  unfold HasSquare
  rw [toWord_inv, invRev, isChain_reverse, isChain_map]
  exact not_congr ⟨fun h => h.imp fun _ _ h e e' => h e' e,
    fun h => h.imp fun _ _ h e e' => h e' e⟩

/-- The trivial element has no squares. -/
theorem not_hasSquare_one (s : X) : ¬ HasSquare s (1 : FreeGroup X) := by
  simp [HasSquare]

/-- A generator has no squares. -/
theorem not_hasSquare_of (s x : X) : ¬ HasSquare s (of x) := by
  simp [HasSquare]

/-- The word of a product of two elements contains only generators that occur in the factors. -/
theorem forall_mem_toWord_mul {P : X → Prop} {g g' : FreeGroup X}
    (hg : ∀ l ∈ g.toWord, P l.1) (hg' : ∀ l ∈ g'.toWord, P l.1) :
    ∀ l ∈ (g * g').toWord, P l.1 := fun l hl =>
  (mem_append.1 ((toWord_mul_sublist g g').subset hl)).elim (hg l) (hg' l)

/-- The word of an inverse contains only generators that occur in the element. -/
theorem forall_mem_toWord_inv {P : X → Prop} {g : FreeGroup X}
    (hg : ∀ l ∈ g.toWord, P l.1) : ∀ l ∈ g⁻¹.toWord, P l.1 := by
  intro l hl
  rw [toWord_inv, invRev, mem_reverse, mem_map] at hl
  obtain ⟨l', hl', rfl⟩ := hl
  exact hg l' hl'

/-- The factor in front of a signed letter when each generator `x` goes to `a x * x * b x`. -/
def leftFactor (a b : X → FreeGroup X) : X × Bool → FreeGroup X
  | (x, true) => a x
  | (x, false) => (b x)⁻¹

/-- The factor behind a signed letter when each generator `x` goes to `a x * x * b x`. -/
def rightFactor (a b : X → FreeGroup X) : X × Bool → FreeGroup X
  | (x, true) => b x
  | (x, false) => (a x)⁻¹

omit [DecidableEq X] in
/-- The element of a word starting with the letter `y`. -/
theorem mk_cons (y : X × Bool) (w : List (X × Bool)) :
    FreeGroup.mk (y :: w) = FreeGroup.mk [y] * FreeGroup.mk w := by
  rw [mul_mk, singleton_append]

variable (φ : FreeGroup X ≃* FreeGroup X) (P : X → Prop) (a b : X → FreeGroup X) (t : X)

/-- What is needed of a power of a twist: the generators in `P` go into their span, the others
get factors from that span which are fixed, and a nontrivial product of these factors has a
square of `t`. -/
structure IsTwistLike : Prop where
  image_mem : ∀ x, P x → ∀ l ∈ (φ (of x)).toWord, P l.1
  apply_of : ∀ x, ¬ P x → φ (of x) = a x * of x * b x
  left_mem : ∀ x, ¬ P x → ∀ l ∈ (a x).toWord, P l.1
  right_mem : ∀ x, ¬ P x → ∀ l ∈ (b x).toWord, P l.1
  apply_left : ∀ x, ¬ P x → φ (a x) = a x
  apply_right : ∀ x, ¬ P x → φ (b x) = b x
  hasSquare : ∀ x, ¬ P x → a x * b x ≠ 1 → HasSquare t (a x * b x)

variable {φ P a b t}

namespace IsTwistLike

omit [DecidableEq X] t in
/-- The image of a signed letter outside `P`. -/
theorem apply_letter (h : ∀ x, ¬ P x → φ (of x) = a x * of x * b x) {y : X × Bool}
    (hy : ¬ P y.1) :
    φ (FreeGroup.mk [y]) =
      leftFactor a b y * FreeGroup.mk [y] * rightFactor a b y := by
  obtain ⟨x, _ | _⟩ := y
  · have e : FreeGroup.mk [(x, false)] = (of x)⁻¹ := rfl
    rw [e, _root_.map_inv, h x hy]
    simp [leftFactor, rightFactor, mul_assoc]
  · exact h x hy

variable (h : IsTwistLike φ P a b t)
include h

/-- The factor in front of a letter outside `P` lies in the span of `P`. -/
theorem leftFactor_mem {y : X × Bool} (hy : ¬ P y.1) :
    ∀ l ∈ (leftFactor a b y).toWord, P l.1 := by
  obtain ⟨x, _ | _⟩ := y
  · exact forall_mem_toWord_inv (h.right_mem x hy)
  · exact h.left_mem x hy

/-- The factor behind a letter outside `P` lies in the span of `P`. -/
theorem rightFactor_mem {y : X × Bool} (hy : ¬ P y.1) :
    ∀ l ∈ (rightFactor a b y).toWord, P l.1 := by
  obtain ⟨x, _ | _⟩ := y
  · exact forall_mem_toWord_inv (h.left_mem x hy)
  · exact h.right_mem x hy

/-- The key cancellation: between two letters of one generator the image of the intermediate
word can vanish only when this word is empty and the two factors cancel. -/
theorem middle_eq_one {y y' : X × Bool} {μ : List (X × Bool)} (hy : ¬ P y.1)
    (hyy' : y.1 = y'.1) (hred : IsReduced (y :: (μ ++ [y'])))
    (hsq : IsChain (fun l l' : X × Bool => l.1 = t → l'.1 ≠ t) μ)
    (he : rightFactor a b y * φ (FreeGroup.mk μ) * leftFactor a b y' = 1) :
    μ = [] ∧ y.2 = y'.2 ∧ a y.1 * b y.1 = 1 := by
  have hμ : IsReduced μ :=
    hred.infix ⟨[y], [y'], by simp⟩
  have hword : (FreeGroup.mk μ).toWord = μ := by rw [toWord_mk, hμ.reduce_eq]
  have hnil : FreeGroup.mk μ = 1 → μ = [] ∧ y.2 = y'.2 := fun e => by
    obtain rfl : μ = [] := by rw [← hword, e, toWord_one]
    exact ⟨rfl, (isReduced_cons_cons.1 hred).1 hyy'⟩
  have hab : a y.1 * b y.1 ≠ 1 → FreeGroup.mk μ ≠ (a y.1 * b y.1) ∧
      FreeGroup.mk μ ≠ (a y.1 * b y.1)⁻¹ := fun ne => by
    constructor <;> intro e
    · exact h.hasSquare _ hy ne (by rw [← e, hword]; exact hsq)
    · exact hasSquare_inv_iff.2 (h.hasSquare _ hy ne) (by rw [← e, hword]; exact hsq)
  obtain ⟨x, ε⟩ := y
  obtain ⟨x', ε'⟩ := y'
  obtain rfl : x = x' := hyy'
  have key : rightFactor a b (x, ε) * FreeGroup.mk μ * leftFactor a b (x, ε') = 1 := by
    apply φ.injective
    rw [_root_.map_one, _root_.map_mul, _root_.map_mul]
    convert he using 3 <;> cases ε <;> cases ε' <;>
      simp [leftFactor, rightFactor, h.apply_left x hy, h.apply_right x hy]
  dsimp only at hy hab hnil ⊢
  cases ε <;> cases ε' <;> simp only [rightFactor, leftFactor] at key
  · have e : FreeGroup.mk μ = a x * b x :=
      inv_mul_eq_iff_eq_mul.1 (mul_inv_eq_one.1 key)
    by_cases ne : a x * b x = 1
    · exact ⟨(hnil (e.trans ne)).1, rfl, ne⟩
    · exact absurd e (hab ne).1
  · have e : FreeGroup.mk μ = 1 := by
      rw [mul_eq_one_iff_eq_inv] at key
      exact mul_left_cancel (key.trans (mul_one _).symm)
    exact absurd (hnil e).2 Bool.false_ne_true
  · have e : FreeGroup.mk μ = 1 :=
      mul_left_cancel ((mul_inv_eq_one.1 key).trans (mul_one _).symm)
    exact absurd (hnil e).2.symm Bool.false_ne_true
  · have e : FreeGroup.mk μ = (a x * b x)⁻¹ := by
      rw [mul_eq_one_iff_eq_inv] at key
      rw [mul_inv_rev]
      exact eq_inv_mul_of_mul_eq key
    by_cases ne : a x * b x = 1
    · exact ⟨(hnil (e.trans (by rw [ne, inv_one]))).1, rfl, ne⟩
    · exact absurd e (hab ne).2

end IsTwistLike

/-- An element with a word over `P` followed by a reduced word starting outside `P` has the
concatenation as its reduced word. -/
theorem toWord_mul_mk {P : X → Prop} {k : FreeGroup X} {R : List (X × Bool)}
    (hk : ∀ l ∈ k.toWord, P l.1) (hR : IsReduced R) (hhead : ∀ y ∈ R.head?, ¬ P y.1) :
    (k * FreeGroup.mk R).toWord = k.toWord ++ R := by
  have hred : IsReduced (k.toWord ++ R) := by
    refine isChain_append.2 ⟨isReduced_toWord, hR, fun l hl y hy e => ?_⟩
    exact absurd (e ▸ hk l (mem_of_mem_getLast? hl)) (hhead y hy)
  rw [toWord_mul, toWord_mk, hR.reduce_eq, hred.reduce_eq]

open scoped Classical in
/-- The shape of the image of a reduced word without squares of `t`: a word over `P`, followed by
a reduced word `R` starting at the first letter outside `P`. -/
theorem exists_image_word (h : IsTwistLike φ P a b t) {s : X} (hs : ¬ P s) :
    ∀ w : List (X × Bool), IsReduced w →
      IsChain (fun l l' : X × Bool => l.1 = t → l'.1 ≠ t) w →
      ∃ R : List (X × Bool), IsReduced R ∧
        R.head? = (w.dropWhile fun l => decide (P l.1)).head? ∧
        (∀ l ∈ (φ (FreeGroup.mk (w.takeWhile fun l => decide (P l.1))) *
          R.head?.elim 1 (leftFactor a b)).toWord, P l.1) ∧
        φ (FreeGroup.mk w) = φ (FreeGroup.mk (w.takeWhile fun l => decide (P l.1))) *
          R.head?.elim 1 (leftFactor a b) * FreeGroup.mk R ∧
        (¬ IsChain (fun l l' : X × Bool => l.1 = s → l'.1 ≠ s) R →
          a s * b s = 1 ∧ ¬ IsChain (fun l l' : X × Bool => l.1 = s → l'.1 ≠ s) w) := by
  intro w
  induction w with
  | nil => intro _ _; exact ⟨[], IsReduced.nil, rfl, by simp [← one_eq_mk]⟩
  | cons y w ih =>
    intro hred hsq
    obtain ⟨R, hR, hhead, hmem, himg, hsquare⟩ :=
      ih (hred.infix (suffix_cons y w).isInfix) hsq.of_cons
    have hRP : ∀ z ∈ R.head?, ¬ P z.1 := by
      intro z hz
      rw [hhead] at hz
      have := head?_dropWhile_not (fun l : X × Bool => decide (P l.1)) w
      simp only [Option.mem_def] at hz
      simpa [hz] using this
    by_cases hy : P y.1
    · refine ⟨R, hR, by simp [hy, hhead], ?_, ?_, fun hc => ?_⟩
      · simp only [takeWhile_cons, decide_eq_true hy, if_true]
        rw [mk_cons, _root_.map_mul, mul_assoc]
        refine forall_mem_toWord_mul ?_ hmem
        obtain ⟨x, _ | _⟩ := y
        · have e : FreeGroup.mk [(x, false)] = (of x)⁻¹ := rfl
          rw [e, _root_.map_inv]
          exact forall_mem_toWord_inv (h.image_mem x hy)
        · exact h.image_mem x hy
      · simp only [takeWhile_cons, decide_eq_true hy, if_true]
        rw [mk_cons, _root_.map_mul, himg, mk_cons y (takeWhile _ w), _root_.map_mul]
        simp only [mul_assoc]
      · exact ⟨(hsquare hc).1, fun hw => (hsquare hc).2 hw.of_cons⟩
    · set μ := w.takeWhile fun l => decide (P l.1) with hμ
      set k := φ (FreeGroup.mk μ) * R.head?.elim 1 (leftFactor a b) with hk
      set m := rightFactor a b y * k with hm
      have hmP : ∀ l ∈ m.toWord, P l.1 := forall_mem_toWord_mul (h.rightFactor_mem hy) hmem
      have hmR : IsReduced (m.toWord ++ R) := by
        rw [← toWord_mul_mk hmP hR hRP]
        exact isReduced_toWord
      -- the cases in which the middle word is empty
      have hempty : ∀ z ∈ R.head?, m = 1 → y.1 = z.1 →
          y.2 = z.2 ∧ a y.1 * b y.1 = 1 ∧ w.head? = some z := by
        intro z hz hm1 hyz
        have hz' : (w.dropWhile fun l => decide (P l.1)).head? = some z := hhead ▸ hz
        obtain ⟨tl, htl⟩ := head?_eq_some_iff.1 hz'
        have hw : w = μ ++ z :: tl := by
          rw [hμ, ← htl, takeWhile_append_dropWhile]
        have hred' : IsReduced (y :: (μ ++ [z])) :=
          hred.infix (IsPrefix.isInfix ⟨tl, by simp [hw]⟩)
        have hsq' : IsChain (fun l l' : X × Bool => l.1 = t → l'.1 ≠ t) μ :=
          hsq.infix ⟨[y], z :: tl, by simp [hw]⟩
        have he : rightFactor a b y * φ (FreeGroup.mk μ) * leftFactor a b z = 1 := by
          rw [← hm1, hm, hk, mul_assoc, Option.mem_def.1 hz, Option.elim_some]
        obtain ⟨h1, h2, h3⟩ := h.middle_eq_one hy hyz hred' hsq' he
        exact ⟨h2, h3, by simp [hw, h1]⟩
      refine ⟨y :: (m.toWord ++ R), ?_, ?_, ?_, ?_, fun hc => ?_⟩
      · refine isChain_cons.2 ⟨fun l hl e => ?_, hmR⟩
        rcases hm1 : m.toWord with _ | ⟨l', m'⟩
        · rw [hm1, nil_append] at hl
          exact (hempty l hl (toWord_eq_nil_iff.1 hm1) e).1
        · rw [hm1, cons_append, head?_cons, Option.mem_some_iff] at hl
          exact absurd (hmP l' (by simp [hm1])) (hl ▸ e ▸ hy)
      · simp [hy]
      · simp only [takeWhile_cons, decide_eq_false hy, Bool.false_eq_true, if_false,
          head?_cons, Option.elim_some, ← one_eq_mk, _root_.map_one, one_mul]
        exact h.leftFactor_mem hy
      · simp only [takeWhile_cons, decide_eq_false hy, Bool.false_eq_true, if_false,
          head?_cons, Option.elim_some, ← one_eq_mk, _root_.map_one, one_mul]
        rw [mk_cons, _root_.map_mul, IsTwistLike.apply_letter h.apply_of hy, himg,
          mk_cons y (m.toWord ++ R), ← mul_mk, mk_toWord, hm, hk]
        simp only [mul_assoc]
      · by_contra ne
        have hR' : IsChain (fun l l' : X × Bool => l.1 = s → l'.1 ≠ s) R :=
          by_contra fun hc' => ne ⟨(hsquare hc').1, fun hw => (hsquare hc').2 hw.of_cons⟩
        refine hc (isChain_cons.2 ⟨fun l hl hys hls => ?_,
          isChain_append.2 ⟨isChain_of_forall_mem_not fun l hl e => hs (e ▸ hmP l hl), hR',
            fun l hl z _ hls => absurd (hls ▸ hmP l (mem_of_mem_getLast? hl)) hs⟩⟩)
        rcases hm1 : m.toWord with _ | ⟨l', m'⟩
        · rw [hm1, nil_append] at hl
          obtain ⟨-, hab, hwh⟩ := hempty l hl (toWord_eq_nil_iff.1 hm1) (hys.trans hls.symm)
          exact ne ⟨hys ▸ hab, fun hw => (isChain_cons.1 hw).1 l hwh hys hls⟩
        · rw [hm1, cons_append, head?_cons, Option.mem_some_iff] at hl
          exact absurd (hmP l' (by simp [hm1])) (hl ▸ hls ▸ hs)

/-- Proposition 4.2 of Crisp and Paris in word form: if `x` has no square of `t` and its image
under a twist-like automorphism has a square of a generator `s` outside `P`, then the twist
does not cross `s` and `x` has a square of `s` already. -/
theorem hasSquare_of_hasSquare_apply (h : IsTwistLike φ P a b t) {s : X} (hs : ¬ P s)
    {g : FreeGroup X} (ht : ¬ HasSquare t g) (hg : HasSquare s (φ g)) :
    a s * b s = 1 ∧ HasSquare s g := by
  classical
  unfold HasSquare at ht hg ⊢
  obtain ⟨R, hR, hhead, hmem, himg, hsquare⟩ :=
    exists_image_word h hs g.toWord isReduced_toWord (not_not.1 ht)
  have hRP : ∀ z ∈ R.head?, ¬ P z.1 := by
    intro z hz
    rw [hhead] at hz
    have := head?_dropWhile_not (fun l : X × Bool => decide (P l.1)) g.toWord
    simp only [Option.mem_def] at hz
    simpa [hz] using this
  rw [mk_toWord] at himg
  rw [himg, toWord_mul_mk hmem hR hRP] at hg
  refine hsquare fun hc => hg (isChain_append.2 ⟨?_, hc, fun l hl z _ hls => ?_⟩)
  · exact isChain_of_forall_mem_not fun l hl e => hs (e ▸ hmem l hl)
  · exact absurd (hls ▸ hmem l (mem_of_mem_getLast? hl)) hs

/-- A conjugate of a power of a generator, by a word avoiding it, has a square of it as soon as
the exponent is at least two in absolute value. -/
theorem hasSquare_conj_zpow {t : X} {g : FreeGroup X} (hg : ∀ l ∈ g.toWord, l.1 ≠ t) {n : ℤ}
    (hn : 2 ≤ n.natAbs) : HasSquare t (g * of t ^ n * g⁻¹) := by
  wlog h0 : 0 ≤ n generalizing n
  · rw [← hasSquare_inv_iff]
    simpa [mul_assoc] using @this (-n) (by omega) (by omega)
  lift n to ℕ using h0
  rw [Int.natAbs_natCast] at hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [zpow_natCast]
  have hinv : ∀ l ∈ invRev g.toWord, l.1 ≠ t := by
    rw [← toWord_inv]
    exact forall_mem_toWord_inv (P := fun y => y ≠ t) hg
  have hsq : ∀ l : X × Bool, l ∈ replicate (k + 2) (t, true) → l = (t, true) :=
    fun l hl => eq_of_mem_replicate hl
  have hred : IsReduced (g.toWord ++ replicate (k + 2) (t, true) ++ invRev g.toWord) := by
    refine isChain_append.2 ⟨isChain_append.2 ⟨isReduced_toWord,
      isChain_replicate_of_rel _ fun _ => rfl, fun l hl z hz e => ?_⟩, ?_, fun l hl z hz e => ?_⟩
    · rw [hsq z (mem_of_mem_head? hz)] at e
      exact absurd e (hg l (mem_of_mem_getLast? hl))
    · rw [← toWord_inv]
      exact isReduced_toWord
    · rcases mem_append.1 (mem_of_mem_getLast? hl) with hl' | hl'
      · rw [getLast?_append, getLast?_replicate] at hl
        simp only [Nat.succ_ne_zero, if_false, Option.some_or, Option.mem_some_iff] at hl
        exact absurd (by rw [← hl] : l.1 = t) (hg l hl')
      · rw [hsq l hl'] at e
        exact absurd e.symm (hinv z (mem_of_mem_head? hz))
  have hword : (g * of t ^ (k + 2) * g⁻¹).toWord =
      g.toWord ++ replicate (k + 2) (t, true) ++ invRev g.toWord := by
    rw [toWord_mul, toWord_mul, toWord_of_pow, toWord_inv, (hred.infix
      (IsPrefix.isInfix (prefix_append _ _))).reduce_eq, hred.reduce_eq]
  intro hc
  rw [hword] at hc
  have h2 : [(t, true), (t, true)] <:+: g.toWord ++ replicate (k + 2) (t, true) ++
      invRev g.toWord :=
    ⟨g.toWord, replicate k (t, true) ++ invRev g.toWord, by simp [replicate_succ]⟩
  exact (isChain_cons_cons.1 (hc.infix h2)).1 rfl rfl

/-- Appending a generator that does not occur in a word keeps its squares. -/
theorem hasSquare_mul_of {s x : X} {k : FreeGroup X} (hk : ∀ l ∈ k.toWord, l.1 ≠ x)
    (h : HasSquare s k) : HasSquare s (k * of x) := by
  intro hc
  have e : (k * of x).toWord = k.toWord ++ [(x, true)] :=
    toWord_mul_mk (P := fun z => z ≠ x) hk IsReduced.singleton fun z hz => by
      rw [head?_cons, Option.mem_some_iff] at hz
      subst hz
      exact fun hne => hne rfl
  rw [e] at hc
  exact h (isChain_append.1 hc).1

end CrispParis
