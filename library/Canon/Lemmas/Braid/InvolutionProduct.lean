/-
The free product of groups of order two and the Artin substitutions of its generators.
-/
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.List.Chain

/-!
# The free product of groups of order two

The free product of copies of the group of order two is the quotient of a free group by the
squares of its generators.  Every element has exactly one word in the generators in which no
letter stands twice in a row, found here by letting the group act on such words.

For two generators `x_a`, `x_b` the substitution `x_a ↦ x_a x_b x_a`, `x_b ↦ x_a` is an
automorphism; it carries the elements whose word ends with `x_a` to elements whose word ends with
`x_b x_a`.

## Main definitions

* `InvolutionProduct α`: the free product, with generators `InvolutionProduct.gen a`.
* `InvolutionProduct.word g`: the word of `g` without repeated neighbours.
* `InvolutionProduct.twist a b`: the substitution.

## Main results

* `InvolutionProduct.word_prod`: such a word is the word of its product.
* `InvolutionProduct.eq_one_or_eq_gen_of_commute`: only `1` and the generator itself commute
  with a generator.
* `InvolutionProduct.mem_zpowers_of_commute`: only the powers of a product of at least two
  distinct generators commute with it.
* `InvolutionProduct.getLast?_word_twist`: Larue's lemma in the free product.
-/

/-- The free product of groups of order two, one for each member of `α`. -/
abbrev InvolutionProduct (α : Type*) :=
  PresentedGroup (Set.range fun a : α => FreeGroup.of a ^ 2)

namespace InvolutionProduct

variable {α : Type*}

/-- The generator of the index `a`. -/
def gen (a : α) : InvolutionProduct α := PresentedGroup.of a

/-- A generator squares to one. -/
@[simp]
theorem gen_mul_gen (a : α) : gen a * gen a = 1 := by
  rw [← pow_two, gen, PresentedGroup.of, ← map_pow]
  exact PresentedGroup.one_of_mem ⟨a, rfl⟩

/-- A generator is its own inverse. -/
@[simp]
theorem gen_inv (a : α) : (gen a)⁻¹ = gen a :=
  inv_eq_of_mul_eq_one_right (gen_mul_gen a)

/-- Two adjacent equal generators cancel. -/
@[simp]
theorem gen_mul_gen_cancel_left (a : α) (g : InvolutionProduct α) : gen a * (gen a * g) = g := by
  rw [← mul_assoc, gen_mul_gen, one_mul]

/-- Homomorphisms out of the free product agree when they agree on the generators. -/
theorem hom_ext {G : Type*} [Group G] {f g : InvolutionProduct α →* G}
    (h : ∀ a, f (gen a) = g (gen a)) : f = g :=
  PresentedGroup.ext h

/-- The homomorphism with given involutions as values on the generators. -/
def lift {G : Type*} [Group G] (f : α → G) (hf : ∀ a, f a * f a = 1) : InvolutionProduct α →* G :=
  PresentedGroup.toGroup (f := f) fun r hr => by
    obtain ⟨a, rfl⟩ := hr
    rw [map_pow, FreeGroup.lift_apply_of, pow_two, hf]

/-- The values of `lift` on the generators. -/
@[simp]
theorem lift_gen {G : Type*} [Group G] (f : α → G) (hf : ∀ a, f a * f a = 1) (a : α) :
    lift f hf (gen a) = f a :=
  PresentedGroup.toGroup.of _

variable [DecidableEq α]

/-- Put a letter in front of a word, or remove it if the word starts with it. -/
def push (a : α) : List α → List α
  | [] => [a]
  | b :: l => if a = b then l else a :: b :: l

/-- Pushing keeps a word free of repeated neighbours. -/
theorem isChain_push (a : α) {l : List α} (h : l.IsChain (· ≠ ·)) :
    (push a l).IsChain (· ≠ ·) := by
  cases l with
  | nil => exact List.isChain_singleton a
  | cons b l =>
    by_cases hab : a = b
    · simpa [push, hab] using h.tail
    · simpa [push, hab] using List.isChain_cons_cons.2 ⟨hab, h⟩

/-- Pushing a letter twice changes nothing. -/
theorem push_push (a : α) {l : List α} (h : l.IsChain (· ≠ ·)) : push a (push a l) = l := by
  cases l with
  | nil => simp [push]
  | cons b l =>
    by_cases hab : a = b
    · subst hab
      cases l with
      | nil => simp [push]
      | cons c l => simp [push, (List.isChain_cons_cons.1 h).1]
    · simp [push, hab]

/-- Pushing as a permutation of the words without repeated neighbours. -/
def pushEquiv (a : α) : Equiv.Perm {l : List α // l.IsChain (· ≠ ·)} where
  toFun l := ⟨push a l.1, isChain_push a l.2⟩
  invFun l := ⟨push a l.1, isChain_push a l.2⟩
  left_inv l := Subtype.ext (push_push a l.2)
  right_inv l := Subtype.ext (push_push a l.2)

/-- The action on the words without repeated neighbours. -/
def toPerm : InvolutionProduct α →* Equiv.Perm {l : List α // l.IsChain (· ≠ ·)} :=
  lift pushEquiv fun a => Equiv.ext fun l => Subtype.ext (push_push a l.2)

/-- The word of an element without repeated neighbours. -/
def word (g : InvolutionProduct α) : List α := (toPerm g ⟨[], List.isChain_nil⟩).1

/-- The word of an element has no repeated neighbours. -/
theorem isChain_word (g : InvolutionProduct α) : (word g).IsChain (· ≠ ·) :=
  (toPerm g ⟨[], List.isChain_nil⟩).2

/-- The word of the identity is empty. -/
@[simp]
theorem word_one : word (1 : InvolutionProduct α) = [] := by simp [word]

/-- The word after multiplying by a generator on the left. -/
theorem word_gen_mul (a : α) (g : InvolutionProduct α) :
    word (gen a * g) = push a (word g) := by
  simp [word, toPerm, pushEquiv]

/-- A word without repeated neighbours is the word of its product. -/
theorem word_prod {l : List α} (h : l.IsChain (· ≠ ·)) : word (l.map gen).prod = l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, word_gen_mul, ih h.tail]
    cases l with
    | nil => rfl
    | cons b l => simp [push, (List.isChain_cons_cons.1 h).1]

/-- An element is the product of its word. -/
@[simp]
theorem prod_word (g : InvolutionProduct α) : ((word g).map gen).prod = g := by
  induction g using PresentedGroup.induction_on with
  | _ w => ?_
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of a =>
    show ((word (gen a)).map gen).prod = gen a
    rw [← mul_one (gen a), word_gen_mul, word_one]
    simp [push]
  | inv_of a _ =>
    show ((word (gen a)⁻¹).map gen).prod = (gen a)⁻¹
    rw [gen_inv, ← mul_one (gen a), word_gen_mul, word_one]
    simp [push]
  | mul x y hx hy =>
    rw [map_mul]
    set g := PresentedGroup.mk (Set.range fun a : α => FreeGroup.of a ^ 2) x
    set h := PresentedGroup.mk (Set.range fun a : α => FreeGroup.of a ^ 2) y
    suffices key : ∀ l : List α, ((word ((l.map gen).prod * h)).map gen).prod =
        (l.map gen).prod * h by
      simpa [hx] using key (word g)
    intro l
    induction l with
    | nil => simpa using hy
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, mul_assoc, word_gen_mul]
      revert ih
      generalize (List.map gen l).prod * h = k
      intro ih
      rcases hk : word k with - | ⟨b, m⟩ <;> rw [hk] at ih <;> rw [← ih]
      · simp [push]
      · by_cases hab : a = b <;> simp [push, hab]

/-- An element with empty word is the identity. -/
theorem eq_one_of_word_eq_nil {g : InvolutionProduct α} (h : word g = []) : g = 1 := by
  rw [← prod_word g, h]
  simp

/-- Two elements with the same word are equal. -/
theorem word_injective : Function.Injective (word : InvolutionProduct α → List α) :=
  fun g h e => by rw [← prod_word g, e, prod_word]

/-- The word of a generator. -/
@[simp]
theorem word_gen (a : α) : word (gen a) = [a] := by
  rw [← mul_one (gen a), word_gen_mul, word_one, push]

/-- The word of the inverse is the word read backwards. -/
theorem word_inv (g : InvolutionProduct α) : word g⁻¹ = (word g).reverse := by
  conv_lhs => rw [← prod_word g, List.prod_inv_reverse]
  rw [show ((word g).map gen).map (fun x => x⁻¹) = (word g).map gen by simp,
    ← List.map_reverse, word_prod]
  rw [List.isChain_reverse]
  exact (isChain_word g).imp fun _ _ h => Ne.symm h

/-- Multiplying on the right by a generator which is not the last letter appends it. -/
theorem word_mul_gen {a : α} {g : InvolutionProduct α} (h : (word g).getLast? ≠ some a) :
    word (g * gen a) = word g ++ [a] := by
  have hc : (word g ++ [a]).IsChain (· ≠ ·) :=
    List.isChain_append.2 ⟨isChain_word g, List.isChain_singleton a, fun x hx y hy => by
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      rintro rfl
      exact h (hy ▸ hx)⟩
  rw [← word_prod hc]
  simp

/-- Multiplying on the right by the last letter removes it. -/
theorem word_mul_gen_self {a : α} {g : InvolutionProduct α} {u : List α}
    (h : word g = u ++ [a]) : word (g * gen a) = u := by
  have hg : g = (u.map gen).prod * gen a := by
    conv_lhs => rw [← prod_word g, h]
    simp
  rw [hg, mul_assoc, gen_mul_gen, mul_one]
  refine word_prod ?_
  exact (h ▸ isChain_word g).left_of_append

/-- A generator commutes only with itself and the identity. -/
theorem eq_one_or_eq_gen_of_commute {a : α} {g : InvolutionProduct α}
    (h : Commute g (gen a)) : g = 1 ∨ g = gen a := by
  have hw : word (g * gen a) = word (gen a * g) := congrArg word h
  rw [word_gen_mul] at hw
  rcases hg : word g with - | ⟨b, l⟩
  · exact .inl (eq_one_of_word_eq_nil hg)
  refine .inr (word_injective ?_)
  rw [word_gen, hg]
  by_cases hl : (word g).getLast? = some a
  · obtain ⟨u, hu⟩ := List.getLast?_eq_some_iff.1 hl
    rw [word_mul_gen_self hu, hg] at hw
    rw [hg] at hu
    by_cases hab : a = b
    · subst hab
      simp only [push, if_true] at hw
      subst hw
      cases u with
      | nil => simp
      | cons c u =>
        simp only [List.cons_append, List.cons.injEq] at hu
        obtain ⟨rfl, hu⟩ := hu
        have hc := isChain_word g
        rw [hg] at hc
        exact absurd rfl (List.isChain_cons_cons.1 hc).1
    · simp only [push, if_neg hab] at hw
      have := congrArg List.length hu
      rw [hw] at this
      simp at this
  · rw [word_mul_gen hl, hg] at hw
    by_cases hab : a = b
    · have := congrArg List.length hw
      simp [push, hab] at this
      omega
    · simp [push, hab] at hw
      exact absurd hw.1.symm hab

/-- Reading a word without repeated neighbours after multiplying by it from the left: either it
cancels completely, or the product begins with its first letter. -/
theorem word_mul_prefix {P : List α} (hP : P.IsChain (· ≠ ·)) (g : InvolutionProduct α) :
    ∃ k ≤ P.length, k ≤ (word g).length ∧
      word ((P.map gen).prod * g) = P.take (P.length - k) ++ (word g).drop k ∧
      (word g).take k = (P.drop (P.length - k)).reverse := by
  induction P with
  | nil => exact ⟨0, le_rfl, Nat.zero_le _, by simp, by simp⟩
  | cons a P ih =>
    obtain ⟨k, hk, hk', hw, ht⟩ := ih hP.tail
    rw [List.map_cons, List.prod_cons, mul_assoc, word_gen_mul, hw]
    by_cases hkP : k < P.length
    · refine ⟨k, by simp; omega, hk', ?_, ?_⟩
      · obtain ⟨b, P', rfl⟩ : ∃ b P', P = b :: P' := by
          cases P with
          | nil => simp at hkP
          | cons b P' => exact ⟨b, P', rfl⟩
        have hab : a ≠ b := (List.isChain_cons_cons.1 hP).1
        simp only [List.length_cons] at hkP ⊢
        rw [show P'.length + 1 + 1 - k = (P'.length + 1 - k) + 1 by omega,
          show P'.length + 1 - k = (P'.length - k) + 1 by omega]
        simp [List.take_succ_cons, push, hab]
      · rw [ht]
        congr 1
        rw [List.length_cons, show P.length + 1 - k = (P.length - k) + 1 by omega,
          List.drop_succ_cons]
    · obtain rfl : k = P.length := by omega
      simp only [Nat.sub_self, List.take_zero, List.nil_append, List.drop_zero] at hw ht ⊢
      rcases hd : (word g).drop P.length with - | ⟨c, m⟩
      · exact ⟨P.length, by simp, hk', by simp [push, hd], by simpa using ht⟩
      · by_cases hac : a = c
        · subst hac
          have hlt : P.length < (word g).length := by
            by_contra hle
            rw [List.drop_eq_nil_of_le (by omega)] at hd
            simp at hd
          refine ⟨P.length + 1, by simp, hlt, ?_, ?_⟩
          · rw [List.drop_add_one_eq_tail_drop, hd]
            simp [push]
          · rw [List.take_add_one, ht, List.getElem?_eq_getElem hlt]
            have : (word g)[P.length] = a := by
              rw [List.drop_eq_getElem_cons hlt] at hd
              exact (List.cons.inj hd).1
            simp [this]
        · exact ⟨P.length, by simp, hk', by simp [push, hac, hd], by simpa using ht⟩

/-- Only the powers of a product of at least two distinct generators commute with it. -/
theorem mem_zpowers_of_commute {P : List α} (hP : P.Nodup) (h2 : 2 ≤ P.length)
    {g : InvolutionProduct α} (h : Commute g (P.map gen).prod) :
    g ∈ Subgroup.zpowers (P.map gen).prod := by
  have hPc : P.IsChain (· ≠ ·) := hP.isChain
  set p := (P.map gen).prod
  suffices key : ∀ n, ∀ g : InvolutionProduct α, (word g).length = n → Commute g p →
      g ∈ Subgroup.zpowers p from key _ g rfl h
  clear h g
  -- strip whole copies of the product, then nothing is left
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih => ?_
  intro g hn h
  subst hn
  have hQc : P.reverse.IsChain (· ≠ ·) := (List.nodup_reverse.2 hP).isChain
  have hinv : (P.reverse.map gen).prod = p⁻¹ := by
    simp [p, List.prod_inv_reverse, List.map_reverse, Function.comp_def]
  obtain ⟨k, hkP, hkg, hw, ht⟩ := word_mul_prefix hPc g
  by_cases hk : k = P.length
  · have hlt : (word (p * g)).length < (word g).length := by
      rw [hw, hk]
      simp
      omega
    have := ih _ hlt _ rfl ((Commute.refl p).mul_left h)
    simpa using Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers p)) this
  obtain ⟨l, hlP, hlg, hw', ht'⟩ := word_mul_prefix hQc g⁻¹
  rw [List.length_reverse] at hlP hw' ht'
  have hgp : word (g * p) =
      ((P.reverse.take (P.length - l)) ++ (word g⁻¹).drop l).reverse := by
    rw [← hw', hinv, ← word_inv, mul_inv_rev, inv_inv, inv_inv]
  by_cases hl : l = P.length
  · have hlt : (word (g * p)).length < (word g).length := by
      rw [hgp, hl, word_inv]
      simp [word_inv] at hlg ⊢
      omega
    have := ih _ hlt _ rfl (h.mul_left (Commute.refl p))
    simpa using Subgroup.mul_mem _ this (Subgroup.inv_mem _ (Subgroup.mem_zpowers p))
  have hlg' : l ≤ (word g).length := by simpa [word_inv] using hlg
  have hgp' : word (g * p) = (word g).take ((word g).length - l) ++ P.drop l := by
    rw [hgp, word_inv]
    simp [List.drop_reverse, List.take_reverse, Nat.sub_sub_self hlP]
  have heq : P.take (P.length - k) ++ (word g).drop k =
      (word g).take ((word g).length - l) ++ P.drop l := by
    rw [← hw, ← hgp', h.eq]
  have hlen := congrArg List.length heq
  simp only [List.length_append, List.length_take, List.length_drop] at hlen
  obtain rfl : k = l := by omega
  set L := (word g).length with hL
  -- the first letters
  have h0 := congrArg (fun l : List α => l[0]?) heq
  rw [List.getElem?_append_left (by simp; omega),
    List.getElem?_take_of_lt (by omega)] at h0
  by_cases hLk : L = k
  · rw [hLk, Nat.sub_self, List.take_zero, List.nil_append, List.getElem?_drop] at h0
    have : (0 : ℕ) = k := by
      rw [List.getElem?_eq_getElem (show 0 < P.length by omega),
        List.getElem?_eq_getElem (show k + 0 < P.length by omega), Option.some.injEq,
        hP.getElem_inj_iff] at h0
      omega
    obtain rfl : g = 1 := eq_one_of_word_eq_nil (List.length_eq_zero_iff.1 (by omega))
    exact one_mem _
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt (by omega)] at h0
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp only [Nat.sub_zero, List.take_length, List.drop_zero] at heq
    rcases Nat.lt_or_ge L P.length with hLP | hLP
    · have hi := congrArg (fun l : List α => l[L]?) heq
      rw [List.getElem?_append_left hLP, List.getElem?_append_right (by simp [← hL])] at hi
      simp only [List.length_take, ← hL, min_self, Nat.sub_self] at hi
      rw [List.getElem?_eq_getElem hLP, List.getElem?_eq_getElem (show 0 < P.length by omega),
        Option.some.injEq, hP.getElem_inj_iff] at hi
      obtain rfl : g = 1 := eq_one_of_word_eq_nil (List.length_eq_zero_iff.1 hi)
      exact one_mem _
    · -- a whole copy stands in front
      have hpre : (word g).take P.length = P := by
        have := congrArg (List.take P.length) heq
        rw [List.take_left' rfl, List.take_append_of_le_length (by simp [← hL]; omega)] at this
        simpa [← hL, List.take_take, Nat.min_eq_left hLP] using this.symm
      have hg : g = p * (((word g).drop P.length).map gen).prod := by
        conv_lhs => rw [← prod_word g, ← List.take_append_drop P.length (word g), hpre]
        simp [p]
      have hd := (isChain_word g).drop P.length
      have hlt : (word (p⁻¹ * g)).length < L := by
        rw [hg, inv_mul_cancel_left, word_prod hd, List.length_drop]
        omega
      have := ih _ hlt _ rfl ((show Commute p⁻¹ p by simp [Commute, SemiconjBy]).mul_left h)
      simpa using Subgroup.mul_mem _ (Subgroup.mem_zpowers p) this
  · -- the cancelled letter cannot be the first letter
    have h1 := congrArg (fun l : List α => l[0]?) ht
    rw [List.getElem?_take_of_lt hk0, ← h0, List.getElem?_reverse (by simp; omega),
      List.getElem?_drop, List.length_drop,
      List.getElem?_eq_getElem (show 0 < P.length by omega),
      List.getElem?_eq_getElem (show P.length - k + (P.length - (P.length - k) - 1 - 0) < P.length
        by omega), Option.some.injEq, hP.getElem_inj_iff] at h1
    omega

/-- The substitution `x_a ↦ x_a x_b x_a`, `x_b ↦ x_a`. -/
def twist (a b : α) : InvolutionProduct α →* InvolutionProduct α :=
  lift (fun c => if c = a then gen a * gen b * gen a else if c = b then gen a else gen c)
    fun c => by by_cases c = a <;> by_cases c = b <;> simp_all [mul_assoc]

/-- The value on the first generator of the pair. -/
@[simp]
theorem twist_left (a b : α) : twist a b (gen a) = gen a * gen b * gen a := by simp [twist]

/-- The value on the second generator of the pair. -/
theorem twist_right {a b : α} (h : a ≠ b) : twist a b (gen b) = gen a := by simp [twist, h.symm]

/-- The other generators are fixed. -/
theorem twist_of_ne {a b c : α} (ha : c ≠ a) (hb : c ≠ b) : twist a b (gen c) = gen c := by
  simp [twist, ha, hb]

/-- The substitution of the reversed pair is the inverse. -/
theorem twist_twist {a b : α} (h : a ≠ b) (g : InvolutionProduct α) :
    twist b a (twist a b g) = g := by
  refine DFunLike.congr_fun (hom_ext (f := (twist b a).comp (twist a b))
    (g := MonoidHom.id _) fun c => ?_) g
  by_cases hca : c = a
  · subst hca
    simp [twist_right h.symm, mul_assoc]
  · by_cases hcb : c = b
    · subst hcb
      simp [twist_right h, twist_right h.symm]
    · simp [twist_of_ne hca hcb, twist_of_ne hcb hca]

/-- The substitution is injective. -/
theorem twist_injective {a b : α} (h : a ≠ b) : Function.Injective (twist a b) :=
  Function.LeftInverse.injective (twist_twist h)

/-- The last letters of the image of a word: a last letter outside the pair is kept, a last
`x_a` gives a last `x_b x_a`, and a last `x_b` gives a last `x_b` or a last `x_a` which does not
follow `x_b`. -/
private theorem word_twist_tail {a b : α} (hab : a ≠ b) {l : List α}
    (hl : l.IsChain (· ≠ ·)) :
    (∀ c, l.getLast? = some c → c ≠ a → c ≠ b →
      (word (twist a b (l.map gen).prod)).getLast? = some c) ∧
    (l.getLast? = some a → ∃ u, word (twist a b (l.map gen).prod) = u ++ [b, a]) ∧
    (l.getLast? = some b → (∃ u, word (twist a b (l.map gen).prod) = u ++ [b]) ∨
      ∃ u, word (twist a b (l.map gen).prod) = u ++ [a] ∧ u.getLast? ≠ some b) ∧
    (l = [] → word (twist a b (l.map gen).prod) = []) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l c ih =>
    obtain ⟨hA, hB, hC, hN⟩ := ih hl.left_of_append
    have hlc : l.getLast? ≠ some c := fun h =>
      (List.isChain_append.1 hl).2.2 c h c (by simp) rfl
    set g := twist a b (l.map gen).prod
    have himg : twist a b ((l ++ [c]).map gen).prod = g * twist a b (gen c) := by simp [g]
    -- what the image of the shorter word cannot end with
    have hne : ∀ d, d ≠ a → d ≠ b → l.getLast? ≠ some d → (word g).getLast? ≠ some d := by
      intro d hda hdb hd
      rcases hm : l.getLast? with - | e
      · simp [hN (List.getLast?_eq_none_iff.1 hm)]
      by_cases hea : e = a
      · subst hea
        obtain ⟨u, hu⟩ := hB hm
        simp [hu, hda.symm]
      by_cases heb : e = b
      · subst heb
        rcases hC hm with ⟨u, hu⟩ | ⟨u, hu, -⟩
        · simp [hu, hdb.symm]
        · simp [hu, hda.symm]
      · rw [hA e hm hea heb]
        exact fun h => hd (hm.trans h)
    simp only [himg, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.some.injEq, List.append_eq_nil_iff, List.cons_ne_nil, and_false, IsEmpty.forall_iff,
      and_true]
    refine ⟨?_, ?_, ?_⟩
    · rintro d rfl hca hcb
      rw [twist_of_ne hca hcb, word_mul_gen (hne c hca hcb hlc)]
      simp
    · rintro rfl
      rw [twist_left, ← mul_assoc, ← mul_assoc]
      rcases hm : l.getLast? with - | e
      · have hg := hN (List.getLast?_eq_none_iff.1 hm)
        rw [eq_one_of_word_eq_nil hg, one_mul]
        refine ⟨[c], ?_⟩
        rw [show gen c * gen b * gen c = ([c, b, c].map gen).prod by simp [mul_assoc]]
        exact word_prod (by simp [hab, hab.symm])
      have hec : e ≠ c := fun h => hlc (h ▸ hm)
      by_cases heb : e = b
      · subst heb
        rcases hC hm with ⟨u, hu⟩ | ⟨u, hu, hub⟩
        · refine ⟨u ++ [e, c], ?_⟩
          rw [word_mul_gen, word_mul_gen, word_mul_gen, hu] <;>
            simp [word_mul_gen, hu, hab, hab.symm]
        · refine ⟨u, ?_⟩
          have h1 := word_mul_gen_self hu
          have h2 : word (g * gen c * gen e) = u ++ [e] := by
            rw [word_mul_gen (by rwa [h1]), h1]
          rw [word_mul_gen (by simp [h2, hab.symm]), h2]
          simp
      · have hw := hA e hm hec heb
        refine ⟨word g ++ [c], ?_⟩
        rw [word_mul_gen, word_mul_gen, word_mul_gen] <;>
          simp [word_mul_gen, hw, hec, hab, hab.symm]
    · rintro rfl
      rw [twist_right hab]
      rcases hm : l.getLast? with - | e
      · have hg := hN (List.getLast?_eq_none_iff.1 hm)
        exact .inr ⟨[], by rw [eq_one_of_word_eq_nil hg, one_mul, word_gen]; simp⟩
      have hec : e ≠ c := fun h => hlc (h ▸ hm)
      by_cases hea : e = a
      · subst hea
        obtain ⟨u, hu⟩ := hB hm
        exact .inl ⟨u, word_mul_gen_self (u := u ++ [c]) (by simp [hu])⟩
      · have hw := hA e hm hea hec
        refine .inr ⟨word g, word_mul_gen (by simp [hw, hea]), ?_⟩
        simp [hw, hec]

/-- **Larue's lemma.** The substitution carries an element whose word ends with `x_a` to one
whose word ends with `x_b x_a`. -/
theorem getLast?_word_twist {a b : α} (hab : a ≠ b) {g : InvolutionProduct α}
    (h : (word g).getLast? = some a) :
    (word (twist a b g)).getLast? = some a ∧ 2 ≤ (word (twist a b g)).length := by
  obtain ⟨u, hu⟩ := (word_twist_tail hab (isChain_word g)).2.1 h
  rw [prod_word] at hu
  simp [hu]

/-- A last letter outside the pair is kept. -/
theorem getLast?_word_twist_of_ne {a b c : α} (hab : a ≠ b) (ha : c ≠ a) (hb : c ≠ b)
    {g : InvolutionProduct α} (h : (word g).getLast? = some c) :
    (word (twist a b g)).getLast? = some c := by
  have := (word_twist_tail hab (isChain_word g)).1 c h ha hb
  rwa [prod_word] at this

end InvolutionProduct
