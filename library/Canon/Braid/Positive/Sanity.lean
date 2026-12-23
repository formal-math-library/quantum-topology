import Canon.Braid.Positive
import Canon.Braid.Perm
import Canon.Braid.ExponentSum
import Canon.Lemmas.Braid.PositiveSubmonoid
import Canon.Lemmas.Braid.PositiveEmbedding
import Canon.Lemmas.Braid.GarsideValues
import Canon.Lemmas.Braid.GarsideDivisors
import Canon.Lemmas.Braid.Generators

/-!
# Tests for positive braids and the Garside element

The positive braid monoid satisfies Artin's relations and has the universal property of the
presentation; two words represent the same element exactly when finitely many replacements by
Artin's relations inside the words lead from one to the other. Its relations preserve the length of
words, so it has no invertible element besides the identity and every element has finitely many
words. It is trivial on at most one strand, free on one generator on two strands and not commutative
on three. It is cancellative and embeds in the braid group, with image the submonoid of positive
braids. That submonoid contains no inverse of a generator, yet every braid is a negative power of
the Garside element times a positive braid, with a greatest such power, and two positive braids have
a least common right multiple and a greatest common left divisor. The Garside element is computed
for up to five strands; its second standard word, its exponent sum, its permutation and its action
on the generators are checked. The positive words that represent it are counted: two on three
strands, sixteen on four, 768 on five, the values of the hook length formula for a staircase. Its
square generates the centre of the braid group on at least three strands, and not on two. Its left
divisors are its right divisors; there are `n!` of them, one for each permutation, in the braid
group and in the positive braid monoid alike, where they are closed under least common right
multiples and greatest common left divisors. Left and right divisibility are nevertheless different
orders on the monoid.
-/

namespace Braid.PositiveSanity

/-! ### The relations and the universal property of the positive braid monoid -/

/-- Generators of the positive braid monoid whose indices differ by at least two commute. -/
theorem σ_mul_σ_of_far (n : ℕ) (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    (PositiveBraidMonoid.σ i : PositiveBraidMonoid n) * PositiveBraidMonoid.σ j =
      PositiveBraidMonoid.σ j * PositiveBraidMonoid.σ i :=
  PositiveBraidMonoid.σ_comm h

/-- Neighbouring generators of the positive braid monoid satisfy the braid relation. -/
theorem σ_mul_σ_mul_σ_of_neighbour (n : ℕ) (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    (PositiveBraidMonoid.σ i : PositiveBraidMonoid n) * PositiveBraidMonoid.σ j *
        PositiveBraidMonoid.σ i =
      PositiveBraidMonoid.σ j * PositiveBraidMonoid.σ i * PositiveBraidMonoid.σ j :=
  PositiveBraidMonoid.σ_braid h

/-- The braid relation in the positive braid monoid on three strands. -/
theorem three_braid_relation :
    (PositiveBraidMonoid.σ 0 : PositiveBraidMonoid 3) * PositiveBraidMonoid.σ 1 *
        PositiveBraidMonoid.σ 0 =
      PositiveBraidMonoid.σ 1 * PositiveBraidMonoid.σ 0 * PositiveBraidMonoid.σ 1 :=
  PositiveBraidMonoid.σ_braid (by decide)

/-- In the positive braid monoid on four strands the first and the third generator commute. -/
theorem four_far_commutation :
    (PositiveBraidMonoid.σ 0 : PositiveBraidMonoid 4) * PositiveBraidMonoid.σ 2 =
      PositiveBraidMonoid.σ 2 * PositiveBraidMonoid.σ 0 :=
  PositiveBraidMonoid.σ_comm (by decide)

/-- The two generators of the positive braid monoid on three strands do not commute. -/
theorem three_not_commutative :
    (PositiveBraidMonoid.σ 0 : PositiveBraidMonoid 3) * PositiveBraidMonoid.σ 1 ≠
      PositiveBraidMonoid.σ 1 * PositiveBraidMonoid.σ 0 :=
  PositiveBraidMonoid.σ_mul_σ_ne (by decide)

/-- Neighbouring generators of a positive braid monoid never commute. -/
theorem σ_mul_σ_ne_of_neighbour (n : ℕ) (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    (PositiveBraidMonoid.σ i : PositiveBraidMonoid n) * PositiveBraidMonoid.σ j ≠
      PositiveBraidMonoid.σ j * PositiveBraidMonoid.σ i :=
  PositiveBraidMonoid.σ_mul_σ_ne h

/-- Generators of the positive braid monoid with distinct indices are distinct. -/
theorem σ_injective (n : ℕ) :
    Function.Injective (PositiveBraidMonoid.σ : Fin (n - 1) → PositiveBraidMonoid n) :=
  PositiveBraidMonoid.σ_injective

/-- The universal property of the presentation: elements of a monoid that commute when far
apart and satisfy the braid relation when neighbours are the images of the generators under
exactly one homomorphism from the positive braid monoid. -/
theorem existsUnique_hom (n : ℕ) (M : Type) [Monoid M] (f : Fin (n - 1) → M)
    (hcomm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → f i * f j = f j * f i)
    (hbraid : ∀ i j : Fin (n - 1), i.val + 1 = j.val → f i * f j * f i = f j * f i * f j) :
    ∃! φ : PositiveBraidMonoid n →* M, ∀ i, φ (PositiveBraidMonoid.σ i) = f i :=
  ⟨PositiveBraidMonoid.lift f hcomm hbraid, PositiveBraidMonoid.lift_σ f hcomm hbraid,
    fun _ hφ => PositiveBraidMonoid.hom_ext fun i => by
      rw [hφ i, PositiveBraidMonoid.lift_σ]⟩

/-- The generators generate the positive braid monoid. -/
theorem closure_range_σ (n : ℕ) :
    Submonoid.closure
      (Set.range (PositiveBraidMonoid.σ : Fin (n - 1) → PositiveBraidMonoid n)) = ⊤ :=
  PositiveBraidMonoid.closure_range_σ n

/-! ### Word length -/

/-- Artin's relations preserve the length of words: there is a homomorphism from the positive
braid monoid to the natural numbers that sends every generator to `1`. -/
theorem exists_length_hom (n : ℕ) :
    ∃ ℓ : PositiveBraidMonoid n →* Multiplicative ℕ,
      ∀ i, ℓ (PositiveBraidMonoid.σ i) = Multiplicative.ofAdd 1 :=
  ⟨PositiveBraidMonoid.length n, PositiveBraidMonoid.length_σ⟩

/-- Two positive words that represent the same element of the positive braid monoid have the
same number of letters. -/
theorem length_eq_of_mk_eq (n : ℕ) (u v : FreeMonoid (Fin (n - 1)))
    (h : PositiveBraidMonoid.mk n u = PositiveBraidMonoid.mk n v) : u.length = v.length :=
  PositiveBraidMonoid.length_eq_of_mk_eq h

/-- An element of the positive braid monoid is represented by only finitely many positive
words. -/
theorem finite_setOf_mk_eq (n : ℕ) (x : PositiveBraidMonoid n) :
    {w | PositiveBraidMonoid.mk n w = x}.Finite :=
  PositiveBraidMonoid.finite_setOf_mk_eq x

/-- Only the empty word represents the identity of the positive braid monoid. -/
theorem mk_eq_one_iff (n : ℕ) (w : FreeMonoid (Fin (n - 1))) :
    PositiveBraidMonoid.mk n w = 1 ↔ w = 1 :=
  PositiveBraidMonoid.mk_eq_one_iff

/-- A product in the positive braid monoid is the identity only if both factors are. -/
theorem eq_one_of_mul_eq_one (n : ℕ) (x y : PositiveBraidMonoid n) (h : x * y = 1) :
    x = 1 ∧ y = 1 :=
  PositiveBraidMonoid.mul_eq_one_iff.1 h

/-- A generator of the positive braid monoid is not the identity. -/
theorem σ_ne_one (n : ℕ) (i : Fin (n - 1)) :
    (PositiveBraidMonoid.σ i : PositiveBraidMonoid n) ≠ 1 :=
  PositiveBraidMonoid.σ_ne_one i

/-- A generator of the positive braid monoid has no inverse: the monoid is not a group as soon
as it has a generator. -/
theorem σ_not_isUnit (n : ℕ) (i : Fin (n - 1)) :
    ¬ IsUnit (PositiveBraidMonoid.σ i : PositiveBraidMonoid n) := by
  rintro ⟨u, hu⟩
  have h : (PositiveBraidMonoid.σ i : PositiveBraidMonoid n) * ((u⁻¹ : (PositiveBraidMonoid n)ˣ) :
      PositiveBraidMonoid n) = 1 := by
    rw [← hu]
    exact u.mul_inv
  exact PositiveBraidMonoid.σ_ne_one i (PositiveBraidMonoid.mul_eq_one_iff.1 h).1

/-- The generators are atoms of the positive braid monoid: when a generator is a product of two
elements, one of them is the identity. -/
theorem σ_atom (n : ℕ) (i : Fin (n - 1)) (a b : PositiveBraidMonoid n)
    (h : PositiveBraidMonoid.σ i = a * b) : a = 1 ∨ b = 1 :=
  PositiveBraidMonoid.eq_one_or_eq_one_of_σ_eq_mul h

/-- The generators are the only atoms of the positive braid monoid: an element other than the
identity that is not a product of two elements other than the identity is a generator. -/
theorem exists_eq_σ_of_atom (n : ℕ) (x : PositiveBraidMonoid n) (hx : x ≠ 1)
    (h : ∀ a b, x = a * b → a = 1 ∨ b = 1) : ∃ i, x = PositiveBraidMonoid.σ i :=
  PositiveBraidMonoid.exists_eq_σ_of_forall_eq_mul hx h

/-- An element of the positive braid monoid other than the identity has a generator as a left
factor. -/
theorem exists_eq_σ_mul (n : ℕ) (x : PositiveBraidMonoid n) (hx : x ≠ 1) :
    ∃ i y, x = PositiveBraidMonoid.σ i * y :=
  PositiveBraidMonoid.exists_eq_σ_mul hx

/-! ### Small cases -/

/-- With at most one strand the positive braid monoid is trivial. -/
theorem eq_one_of_le_one (n : ℕ) (hn : n ≤ 1) (x : PositiveBraidMonoid n) : x = 1 :=
  PositiveBraidMonoid.eq_one_of_le_one hn x

/-- The positive braid monoid on two strands is the free monoid on its generator: it is
isomorphic to the natural numbers, the generator corresponding to `1`. -/
theorem exists_mulEquiv_two :
    ∃ e : PositiveBraidMonoid 2 ≃* Multiplicative ℕ,
      e (PositiveBraidMonoid.σ 0 : PositiveBraidMonoid 2) = Multiplicative.ofAdd 1 :=
  ⟨MulEquiv.ofBijective (PositiveBraidMonoid.length 2)
    ⟨PositiveBraidMonoid.length_two_injective, PositiveBraidMonoid.length_two_surjective⟩,
    PositiveBraidMonoid.length_σ (n := 2) 0⟩

/-- The positive braid monoid on two strands is commutative. -/
theorem two_commutative (x y : PositiveBraidMonoid 2) : x * y = y * x := by
  obtain ⟨e, -⟩ := exists_mulEquiv_two
  exact e.injective (by rw [map_mul, map_mul, mul_comm])

/-! ### Positive words -/

/-- The one-letter word `i` represents the generator `σ i`. -/
theorem mk_of (n : ℕ) (i : Fin (n - 1)) :
    PositiveBraidMonoid.mk n (FreeMonoid.of i) = PositiveBraidMonoid.σ i :=
  rfl

/-- A positive word represents the product of the generators named by its letters, from left
to right. -/
theorem mk_ofList (n : ℕ) (l : List (Fin (n - 1))) :
    PositiveBraidMonoid.mk n (FreeMonoid.ofList l) = (l.map PositiveBraidMonoid.σ).prod := by
  induction l with
  | nil => exact map_one _
  | cons i l ih =>
    rw [FreeMonoid.ofList_cons, map_mul, ih, List.map_cons, List.prod_cons]
    rfl

/-- Every element of the positive braid monoid is represented by a positive word. -/
theorem mk_surjective (n : ℕ) : Function.Surjective (PositiveBraidMonoid.mk n) :=
  PositiveBraidMonoid.mk_surjective n

/-- On three strands the words `0 1 0` and `1 0 1` represent the same element. -/
theorem three_mk_braid_words :
    PositiveBraidMonoid.mk 3 (FreeMonoid.ofList [0, 1, 0]) =
      PositiveBraidMonoid.mk 3 (FreeMonoid.ofList [1, 0, 1]) :=
  three_braid_relation

/-- On three strands the words `0 1` and `1 0` represent distinct elements. -/
theorem three_mk_ne :
    PositiveBraidMonoid.mk 3 (FreeMonoid.ofList [0, 1]) ≠
      PositiveBraidMonoid.mk 3 (FreeMonoid.ofList [1, 0]) :=
  three_not_commutative

/-- Two positive words represent the same element of the positive braid monoid exactly when one
is obtained from the other by finitely many replacements, inside the word and in either
direction, of two letters `i j` by `j i` for `i + 2 ≤ j`, or of three letters `i j i` by `j i j`
for `j = i + 1`. -/
theorem mk_eq_mk_iff_eqvGen (n : ℕ) (u v : List (Fin (n - 1))) :
    PositiveBraidMonoid.mk n (FreeMonoid.ofList u) =
        PositiveBraidMonoid.mk n (FreeMonoid.ofList v) ↔
      Relation.EqvGen (fun x y : List (Fin (n - 1)) =>
        ∃ (a b : List (Fin (n - 1))) (i j : Fin (n - 1)),
          (i.val + 2 ≤ j.val ∧ x = a ++ [i, j] ++ b ∧ y = a ++ [j, i] ++ b) ∨
            (i.val + 1 = j.val ∧ x = a ++ [i, j, i] ++ b ∧ y = a ++ [j, i, j] ++ b)) u v := by
  set R : List (Fin (n - 1)) → List (Fin (n - 1)) → Prop := fun x y =>
    ∃ (a b : List (Fin (n - 1))) (i j : Fin (n - 1)),
      (i.val + 2 ≤ j.val ∧ x = a ++ [i, j] ++ b ∧ y = a ++ [j, i] ++ b) ∨
        (i.val + 1 = j.val ∧ x = a ++ [i, j, i] ++ b ∧ y = a ++ [j, i, j] ++ b) with hR
  have right : ∀ (c : List (Fin (n - 1))) {p q : List (Fin (n - 1))},
      Relation.EqvGen R p q → Relation.EqvGen R (p ++ c) (q ++ c) := by
    intro c p q h
    induction h with
    | rel x y h =>
      obtain ⟨a, b, i, j, h | h⟩ := h
      · obtain ⟨hij, rfl, rfl⟩ := h
        exact Relation.EqvGen.rel _ _ ⟨a, b ++ c, i, j, Or.inl ⟨hij, by simp, by simp⟩⟩
      · obtain ⟨hij, rfl, rfl⟩ := h
        exact Relation.EqvGen.rel _ _ ⟨a, b ++ c, i, j, Or.inr ⟨hij, by simp, by simp⟩⟩
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have left : ∀ (c : List (Fin (n - 1))) {p q : List (Fin (n - 1))},
      Relation.EqvGen R p q → Relation.EqvGen R (c ++ p) (c ++ q) := by
    intro c p q h
    induction h with
    | rel x y h =>
      obtain ⟨a, b, i, j, h | h⟩ := h
      · obtain ⟨hij, rfl, rfl⟩ := h
        exact Relation.EqvGen.rel _ _ ⟨c ++ a, b, i, j, Or.inl ⟨hij, by simp, by simp⟩⟩
      · obtain ⟨hij, rfl, rfl⟩ := h
        exact Relation.EqvGen.rel _ _ ⟨c ++ a, b, i, j, Or.inr ⟨hij, by simp, by simp⟩⟩
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  constructor
  · intro h
    have h1 : ConGen.Rel (artinMonoidRel n) (FreeMonoid.ofList u) (FreeMonoid.ofList v) :=
      PositiveBraidMonoid.mk_eq_mk_iff.1 h
    have key : ∀ x y : FreeMonoid (Fin (n - 1)), ConGen.Rel (artinMonoidRel n) x y →
        Relation.EqvGen R (FreeMonoid.toList x) (FreeMonoid.toList y) := by
      intro x y hxy
      induction hxy with
      | of x y h =>
        rcases h with ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩
        · exact Relation.EqvGen.rel _ _ ⟨[], [], i, j, Or.inl ⟨hij, rfl, rfl⟩⟩
        · exact Relation.EqvGen.rel _ _ ⟨[], [], i, j, Or.inr ⟨hij, rfl, rfl⟩⟩
      | refl x => exact Relation.EqvGen.refl _
      | symm _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
      | mul _ _ ih1 ih2 =>
        rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul]
        exact Relation.EqvGen.trans _ _ _ (right _ ih1) (left _ ih2)
    exact key _ _ h1
  · intro h
    induction h with
    | rel x y h =>
      have two : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val →
          PositiveBraidMonoid.mk n (FreeMonoid.ofList [i, j]) =
            PositiveBraidMonoid.mk n (FreeMonoid.ofList [j, i]) := fun i j hij =>
        PositiveBraidMonoid.mk_eq_mk_of_rel (Or.inl ⟨i, j, hij, rfl, rfl⟩)
      have three : ∀ i j : Fin (n - 1), i.val + 1 = j.val →
          PositiveBraidMonoid.mk n (FreeMonoid.ofList [i, j, i]) =
            PositiveBraidMonoid.mk n (FreeMonoid.ofList [j, i, j]) := fun i j hij =>
        PositiveBraidMonoid.mk_eq_mk_of_rel (Or.inr ⟨i, j, hij, rfl, rfl⟩)
      obtain ⟨a, b, i, j, h | h⟩ := h
      · obtain ⟨hij, rfl, rfl⟩ := h
        rw [FreeMonoid.ofList_append, FreeMonoid.ofList_append, FreeMonoid.ofList_append,
          FreeMonoid.ofList_append, map_mul, map_mul, map_mul, map_mul, two i j hij]
      · obtain ⟨hij, rfl, rfl⟩ := h
        rw [FreeMonoid.ofList_append, FreeMonoid.ofList_append, FreeMonoid.ofList_append,
          FreeMonoid.ofList_append, map_mul, map_mul, map_mul, map_mul, three i j hij]
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-! ### Cancellation and the embedding in the braid group -/

/-- The positive braid monoid is left cancellative. -/
theorem cancel_left (n : ℕ) (a b c : PositiveBraidMonoid n) (h : a * b = a * c) : b = c :=
  PositiveBraidMonoid.left_cancel a b c h

/-- The positive braid monoid is right cancellative. -/
theorem cancel_right (n : ℕ) (a b c : PositiveBraidMonoid n) (h : a * c = b * c) : a = b :=
  PositiveBraidMonoid.right_cancel a b c h

/-- A homomorphism from the positive braid monoid to the braid group that sends generators to
generators of the same index is injective. -/
theorem injective_of_map_σ (n : ℕ) (φ : PositiveBraidMonoid n →* BraidGroup n)
    (hφ : ∀ i, φ (PositiveBraidMonoid.σ i) = BraidGroup.σ i) : Function.Injective φ :=
  PositiveBraidMonoid.injective_of_map_σ φ hφ

/-- Two positive words represent the same element of the positive braid monoid exactly when
they represent the same braid. -/
theorem mk_eq_mk_iff_braid (n : ℕ) (u v : FreeMonoid (Fin (n - 1))) :
    PositiveBraidMonoid.mk n u = PositiveBraidMonoid.mk n v ↔
      BraidGroup.mk n (FreeMonoid.lift FreeGroup.of u) =
        BraidGroup.mk n (FreeMonoid.lift FreeGroup.of v) := by
  rw [← PositiveBraidMonoid.toBraidGroup_mk, ← PositiveBraidMonoid.toBraidGroup_mk]
  exact (PositiveBraidMonoid.injective_of_map_σ (PositiveBraidMonoid.toBraidGroup n)
    PositiveBraidMonoid.toBraidGroup_σ).eq_iff.symm

/-- The image of a homomorphism from the positive braid monoid to the braid group that sends
generators to generators of the same index is the submonoid of positive braids. -/
theorem mrange_eq_positiveSubmonoid (n : ℕ) (φ : PositiveBraidMonoid n →* BraidGroup n)
    (hφ : ∀ i, φ (PositiveBraidMonoid.σ i) = BraidGroup.σ i) :
    MonoidHom.mrange φ = positiveSubmonoid n := by
  have h : φ = PositiveBraidMonoid.toBraidGroup n :=
    PositiveBraidMonoid.hom_ext fun i => by rw [hφ i, PositiveBraidMonoid.toBraidGroup_σ]
  rw [h, mrange_toBraidGroup]

/-- The positive braid monoid is isomorphic to the submonoid of positive braids of the braid
group, generators corresponding to generators of the same index. -/
theorem exists_mulEquiv_positiveSubmonoid (n : ℕ) :
    ∃ e : PositiveBraidMonoid n ≃* positiveSubmonoid n,
      ∀ i, (e (PositiveBraidMonoid.σ i) : BraidGroup n) = BraidGroup.σ i := by
  have hinj : Function.Injective (PositiveBraidMonoid.toBraidGroup n).mrangeRestrict := by
    intro x y h
    exact PositiveBraidMonoid.injective_of_map_σ (PositiveBraidMonoid.toBraidGroup n)
      PositiveBraidMonoid.toBraidGroup_σ (congrArg Subtype.val h)
  refine ⟨(MulEquiv.ofBijective (PositiveBraidMonoid.toBraidGroup n).mrangeRestrict
    ⟨hinj, (PositiveBraidMonoid.toBraidGroup n).mrangeRestrict_surjective⟩).trans
    (MulEquiv.submonoidCongr (mrange_toBraidGroup n)), fun i => ?_⟩
  exact PositiveBraidMonoid.toBraidGroup_σ i

/-! ### The submonoid of positive braids -/

/-- Every Artin generator is a positive braid. -/
theorem σ_mem_positiveSubmonoid (n : ℕ) (i : Fin (n - 1)) :
    BraidGroup.σ i ∈ positiveSubmonoid n :=
  Braid.σ_mem_positiveSubmonoid i

/-- A braid is positive exactly when it is the braid of a word without inverse letters. -/
theorem mem_positiveSubmonoid_iff_exists_word (n : ℕ) (x : BraidGroup n) :
    x ∈ positiveSubmonoid n ↔
      ∃ w : List (Fin (n - 1)),
        x = BraidGroup.mk n (FreeGroup.mk (w.map fun i => (i, true))) :=
  Braid.mem_positiveSubmonoid_iff_exists_word

/-- A braid is positive exactly when it is a product of Artin generators. -/
theorem mem_positiveSubmonoid_iff_exists_list (n : ℕ) (x : BraidGroup n) :
    x ∈ positiveSubmonoid n ↔ ∃ w : List (Fin (n - 1)), x = (w.map BraidGroup.σ).prod :=
  Braid.mem_positiveSubmonoid_iff_exists_list

/-- The inverse of an Artin generator is not a positive braid. -/
theorem σ_inv_notMem_positiveSubmonoid (n : ℕ) (i : Fin (n - 1)) :
    (BraidGroup.σ i)⁻¹ ∉ positiveSubmonoid n :=
  Braid.σ_inv_notMem_positiveSubmonoid i

/-- The exponent sum of a positive braid is not negative. -/
theorem toAdd_exponentSum_nonneg (n : ℕ) (x : BraidGroup n) (hx : x ∈ positiveSubmonoid n) :
    0 ≤ Multiplicative.toAdd (BraidGroup.exponentSum n x) :=
  Braid.toAdd_exponentSum_nonneg hx

/-- The only positive braid of exponent sum zero is the trivial braid. -/
theorem eq_one_of_exponentSum_eq_one (n : ℕ) (x : BraidGroup n) (hx : x ∈ positiveSubmonoid n)
    (h : BraidGroup.exponentSum n x = 1) : x = 1 :=
  Braid.eq_one_of_mem_of_exponentSum_eq_one hx h

/-- A positive braid whose inverse is positive is trivial. -/
theorem eq_one_of_inv_mem (n : ℕ) (x : BraidGroup n) (hx : x ∈ positiveSubmonoid n)
    (hx' : x⁻¹ ∈ positiveSubmonoid n) : x = 1 :=
  Braid.eq_one_of_mem_of_inv_mem hx hx'

/-- On three strands the braid `σ 0 * (σ 1)⁻¹` is not positive, although its exponent sum is
zero. -/
theorem three_σ_mul_σ_inv_notMem :
    (BraidGroup.σ 0 : BraidGroup 3) * (BraidGroup.σ 1)⁻¹ ∉ positiveSubmonoid 3 := by
  intro h
  have h1 : (BraidGroup.σ 0 : BraidGroup 3) * (BraidGroup.σ 1)⁻¹ = 1 :=
    Braid.eq_one_of_mem_of_exponentSum_eq_one h (by
      rw [map_mul, map_inv, BraidGroup.exponentSum_σ, BraidGroup.exponentSum_σ, mul_inv_cancel])
  have h2 : (BraidGroup.σ 0 : BraidGroup 3) = BraidGroup.σ 1 := mul_inv_eq_one.1 h1
  exact absurd (BraidGroup.σ_injective 3 h2) (by decide)

/-- With at least two strands the positive braids do not form a subgroup: some braid is not
positive. -/
theorem positiveSubmonoid_ne_top (n : ℕ) (hn : 2 ≤ n) : positiveSubmonoid n ≠ ⊤ :=
  Braid.positiveSubmonoid_ne_top hn

/-- The positive braids generate the braid group. -/
theorem closure_positiveSubmonoid (n : ℕ) :
    Subgroup.closure (positiveSubmonoid n : Set (BraidGroup n)) = ⊤ :=
  Braid.closure_positiveSubmonoid n

/-- The positive braids on two strands are the powers of the generator with a natural
exponent. -/
theorem mem_positiveSubmonoid_two_iff (x : BraidGroup 2) :
    x ∈ positiveSubmonoid 2 ↔ ∃ k : ℕ, x = BraidGroup.σ 0 ^ k := by
  constructor
  · intro hx
    obtain ⟨w, rfl⟩ := Braid.mem_positiveSubmonoid_iff_exists_list.1 hx
    refine ⟨w.length, ?_⟩
    induction w with
    | nil => rfl
    | cons i w ih =>
      have hi : i = 0 := Fin.ext (by have := i.isLt; change i.val = 0; omega)
      rw [List.map_cons, List.prod_cons, ih (Braid.prod_map_σ_mem_positiveSubmonoid w), hi,
        List.length_cons, pow_succ']
  · rintro ⟨k, rfl⟩
    exact Submonoid.pow_mem _ (Braid.σ_mem_positiveSubmonoid 0) k

/-- Every braid becomes positive after multiplication by a power of the Garside element. -/
theorem exists_garside_pow_mul_mem (n : ℕ) (β : BraidGroup n) :
    ∃ k : ℕ, garside n ^ k * β ∈ positiveSubmonoid n :=
  Braid.exists_garside_pow_mul_mem β

/-- Every braid is the inverse of a power of the Garside element times a positive braid. -/
theorem exists_eq_garside_pow_inv_mul (n : ℕ) (β : BraidGroup n) :
    ∃ k : ℕ, ∃ p ∈ positiveSubmonoid n, β = (garside n ^ k)⁻¹ * p := by
  obtain ⟨k, hk⟩ := Braid.exists_garside_pow_mul_mem β
  exact ⟨k, _, hk, by rw [inv_mul_cancel_left]⟩

/-- The writing of a braid as a power of the Garside element times a positive braid is not
unique: two different powers occur. -/
theorem exists_two_garside_zpow (n : ℕ) (β : BraidGroup n) :
    ∃ r s : ℤ, r ≠ s ∧ (garside n ^ r)⁻¹ * β ∈ positiveSubmonoid n ∧
      (garside n ^ s)⁻¹ * β ∈ positiveSubmonoid n := by
  obtain ⟨k, hk⟩ := Braid.exists_garside_pow_mul_mem β
  refine ⟨-(k : ℤ), -((k + 1 : ℕ) : ℤ), by push_cast; omega, ?_, ?_⟩
  · rw [zpow_neg, inv_inv, zpow_natCast]
    exact hk
  · rw [zpow_neg, inv_inv, zpow_natCast, pow_succ', mul_assoc]
    exact Submonoid.mul_mem _ (Braid.garside_mem_positiveSubmonoid n) hk

/-- With at least two strands, among the powers of the Garside element that divide a given
braid on the left with a positive quotient there is a greatest one. -/
theorem exists_greatest_garside_zpow (n : ℕ) (hn : 2 ≤ n) (β : BraidGroup n) :
    ∃ r : ℤ, (garside n ^ r)⁻¹ * β ∈ positiveSubmonoid n ∧
      ∀ s : ℤ, (garside n ^ s)⁻¹ * β ∈ positiveSubmonoid n → s ≤ r :=
  Braid.exists_greatest_garside_zpow hn β

/-- Two positive braids have a least common right multiple among positive braids. -/
theorem exists_lcm (n : ℕ) (x y : BraidGroup n) (hx : x ∈ positiveSubmonoid n)
    (hy : y ∈ positiveSubmonoid n) :
    ∃ l ∈ positiveSubmonoid n, x⁻¹ * l ∈ positiveSubmonoid n ∧ y⁻¹ * l ∈ positiveSubmonoid n ∧
      ∀ z, x⁻¹ * z ∈ positiveSubmonoid n → y⁻¹ * z ∈ positiveSubmonoid n →
        l⁻¹ * z ∈ positiveSubmonoid n :=
  Braid.exists_lcm_of_mem hx hy

/-- Two positive braids have a greatest common left divisor among positive braids. -/
theorem exists_gcd (n : ℕ) (x y : BraidGroup n) (hx : x ∈ positiveSubmonoid n)
    (hy : y ∈ positiveSubmonoid n) :
    ∃ d ∈ positiveSubmonoid n, d⁻¹ * x ∈ positiveSubmonoid n ∧ d⁻¹ * y ∈ positiveSubmonoid n ∧
      ∀ z ∈ positiveSubmonoid n, z⁻¹ * x ∈ positiveSubmonoid n →
        z⁻¹ * y ∈ positiveSubmonoid n → z⁻¹ * d ∈ positiveSubmonoid n :=
  Braid.exists_gcd_of_mem hx hy

/-! ### The Garside element -/

/-- With no strand the Garside element is trivial. -/
theorem garside_zero : garside 0 = 1 :=
  rfl

/-- With one strand the Garside element is trivial. -/
theorem garside_one : garside 1 = 1 :=
  rfl

/-- On two strands the Garside element is the generator. -/
theorem garside_two : garside 2 = BraidGroup.σ 0 :=
  rfl

/-- On three strands the Garside element is `(σ 1 * σ 0) * σ 1`. -/
theorem garside_three : garside 3 = BraidGroup.σ 1 * BraidGroup.σ 0 * BraidGroup.σ 1 :=
  rfl

/-- On three strands the Garside element is also `σ 0 * σ 1 * σ 0`. -/
theorem garside_three_eq : garside 3 = BraidGroup.σ 0 * BraidGroup.σ 1 * BraidGroup.σ 0 := by
  rw [garside_three]
  exact (BraidGroup.σ_braid (n := 3) (i := 0) (j := 1) (by decide)).symm

/-- On four strands the Garside element is `(σ 2 * σ 1 * σ 0) * (σ 2 * σ 1) * σ 2`. -/
theorem garside_four :
    garside 4 = BraidGroup.σ 2 * BraidGroup.σ 1 * BraidGroup.σ 0 *
      (BraidGroup.σ 2 * BraidGroup.σ 1) * BraidGroup.σ 2 :=
  rfl

/-- On five strands the Garside element is
`(σ 3 * σ 2 * σ 1 * σ 0) * (σ 3 * σ 2 * σ 1) * (σ 3 * σ 2) * σ 3`. -/
theorem garside_five :
    garside 5 = BraidGroup.σ 3 * BraidGroup.σ 2 * BraidGroup.σ 1 * BraidGroup.σ 0 *
      (BraidGroup.σ 3 * BraidGroup.σ 2 * BraidGroup.σ 1) * (BraidGroup.σ 3 * BraidGroup.σ 2) *
      BraidGroup.σ 3 :=
  rfl

/-- The Garside element is also the product of the ascending blocks
`(σ 0 ⋯ σ (n - 2)) (σ 0 ⋯ σ (n - 3)) ⋯ (σ 0)`: the block number `k` is the product of the first
`n - 1 - k` generators. -/
theorem garside_eq_prod_ascending (n : ℕ) :
    garside n = ((List.range (n - 1)).map fun k =>
      (((List.finRange (n - 1)).take (n - 1 - k)).map BraidGroup.σ).prod).prod :=
  Braid.garside_eq_prod_ascending n

/-- The exponent sum of the Garside element on `n` strands is `n (n - 1) / 2`. -/
theorem toAdd_exponentSum_garside (n : ℕ) :
    Multiplicative.toAdd (BraidGroup.exponentSum n (garside n)) = ((n * (n - 1) / 2 : ℕ) : ℤ) :=
  Braid.toAdd_exponentSum_garside n

/-- The permutation of the Garside element reverses the order of the points. -/
theorem toPerm_garside (n : ℕ) : BraidGroup.toPerm n (garside n) = Fin.revPerm :=
  Braid.toPerm_garside n

/-- The Garside element is a positive braid. -/
theorem garside_mem_positiveSubmonoid (n : ℕ) : garside n ∈ positiveSubmonoid n :=
  Braid.garside_mem_positiveSubmonoid n

/-- Conjugation by the Garside element is the symmetry `σ i ↦ σ (n - 2 - i)` of the
generators. -/
theorem garside_inv_mul_σ_mul_garside (n : ℕ) (i : Fin (n - 1)) :
    (garside n)⁻¹ * BraidGroup.σ i * garside n = BraidGroup.σ i.rev :=
  Braid.garside_inv_mul_σ_mul_garside i

/-- The square of the Garside element commutes with every braid. -/
theorem garside_sq_mul (n : ℕ) (β : BraidGroup n) : garside n ^ 2 * β = β * garside n ^ 2 :=
  (Subgroup.mem_center_iff.1 (garside_sq_mem_center n) β).symm

/-- With at least three strands the Garside element itself is not central. -/
theorem garside_mul_σ_ne (n : ℕ) (hn : 3 ≤ n) :
    garside n * BraidGroup.σ ⟨0, by omega⟩ ≠ BraidGroup.σ ⟨0, by omega⟩ * garside n := by
  intro h
  rw [garside_mul_σ] at h
  have h1 := BraidGroup.σ_injective n (mul_right_cancel h)
  have h2 := congrArg Fin.val h1
  rw [Fin.val_rev] at h2
  simp only at h2
  omega

/-- With at least two strands no positive power of the Garside element is trivial. -/
theorem garside_pow_ne_one (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk : k ≠ 0) : garside n ^ k ≠ 1 := by
  intro h
  have h1 := congrArg (fun β => Multiplicative.toAdd (BraidGroup.exponentSum n β)) h
  simp only [map_pow, map_one, toAdd_pow, toAdd_one, Braid.toAdd_exponentSum_garside] at h1
  have h2 : 0 < n * (n - 1) / 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have : 2 ≤ (m + 2) * (m + 2 - 1) := by
      have : m + 2 - 1 = m + 1 := by omega
      rw [this]
      nlinarith
    omega
  have h3 : (k : ℤ) * ((n * (n - 1) / 2 : ℕ) : ℤ) = 0 := by simpa using h1
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact hk (by exact_mod_cast h4)
  · have : n * (n - 1) / 2 = 0 := by exact_mod_cast h4
    omega

/-- Every generator divides the Garside element on the left and on the right, with positive
quotients. -/
theorem exists_garside_eq_mul (n : ℕ) (i : Fin (n - 1)) :
    ∃ L ∈ positiveSubmonoid n, ∃ R ∈ positiveSubmonoid n,
      garside n = L * BraidGroup.σ i ∧ garside n = BraidGroup.σ i * R := by
  obtain ⟨L, hL, h1⟩ := Braid.exists_garside_eq_mul_σ i
  obtain ⟨R, hR, h2⟩ := Braid.exists_garside_eq_σ_mul i
  exact ⟨L, hL, R, hR, h1, h2⟩

/-- The inverse of a generator is the inverse of the Garside element times a positive braid,
and a positive braid times the inverse of the Garside element. -/
theorem exists_σ_inv_eq (n : ℕ) (i : Fin (n - 1)) :
    ∃ L ∈ positiveSubmonoid n, ∃ R ∈ positiveSubmonoid n,
      (BraidGroup.σ i)⁻¹ = (garside n)⁻¹ * L ∧ (BraidGroup.σ i)⁻¹ = R * (garside n)⁻¹ := by
  obtain ⟨L, hL, h1⟩ := Braid.exists_garside_eq_mul_σ i
  obtain ⟨R, hR, h2⟩ := Braid.exists_garside_eq_σ_mul i
  refine ⟨L, hL, R, hR, ?_, ?_⟩
  · rw [h1, mul_inv_rev, inv_mul_cancel_right]
  · rw [h2, mul_inv_rev, mul_inv_cancel_left]

/-! ### The positive words of the Garside element -/

/-- A positive word that represents the Garside element on `n` strands has `n (n - 1) / 2`
letters. -/
theorem length_eq_of_prod_eq_garside (n : ℕ) (w : List (Fin (n - 1)))
    (h : (w.map BraidGroup.σ).prod = garside n) : w.length = n * (n - 1) / 2 :=
  Braid.length_eq_of_prod_map_σ_eq_garside h

/-- On three strands exactly two positive words represent the Garside element. -/
theorem words_garside_three (w : List (Fin 2)) :
    (w.map (BraidGroup.σ (n := 3))).prod = garside 3 ↔ w = [0, 1, 0] ∨ w = [1, 0, 1] :=
  Braid.words_garside_three w

/-- On four strands sixteen positive words represent the Garside element. -/
theorem ncard_words_garside_four :
    Set.ncard {w : List (Fin 3) | (w.map (BraidGroup.σ (n := 4))).prod = garside 4} = 16 :=
  Braid.ncard_words_garside_four

/-- On five strands 768 positive words represent the Garside element. -/
theorem ncard_words_garside_five :
    Set.ncard {w : List (Fin 4) | (w.map (BraidGroup.σ (n := 5))).prod = garside 5} = 768 :=
  Braid.ncard_words_garside_five

/-- Up to five strands the number of positive words that represent the Garside element on
`m + 1` strands is the value of the hook length formula for the staircase with rows of
`m, m - 1, …, 1` boxes, the factorial of `m (m + 1) / 2` divided by
`1 ^ m * 3 ^ (m - 1) * ⋯ * (2 m - 1)`: the values are 1, 1, 2, 16 and 768. -/
theorem ncard_words_garside_eq_hook (m : ℕ) (hm : m ≤ 4) :
    Set.ncard {w : List (Fin m) | (w.map (BraidGroup.σ (n := m + 1))).prod = garside (m + 1)} =
      ((m + 1) * m / 2).factorial / ∏ k ∈ Finset.range m, (2 * k + 1) ^ (m - k) :=
  Braid.ncard_words_garside_eq_hook hm

/-- In the positive braid monoid on five strands 768 positive words represent the element that
becomes the Garside element in the braid group. -/
theorem ncard_mk_eq_garside_five (φ : PositiveBraidMonoid 5 →* BraidGroup 5)
    (hφ : ∀ i, φ (PositiveBraidMonoid.σ i) = BraidGroup.σ i) :
    Set.ncard {w : FreeMonoid (Fin 4) | φ (PositiveBraidMonoid.mk 5 w) = garside 5} = 768 := by
  have h : φ = PositiveBraidMonoid.toBraidGroup 5 :=
    PositiveBraidMonoid.hom_ext fun i => by rw [hφ, PositiveBraidMonoid.toBraidGroup_σ]
  rw [h]
  exact PositiveBraidMonoid.ncard_mk_eq_garside_five

/-! ### The centre of the braid group -/

/-- With at least three strands the centre of the braid group is generated by the square of the
Garside element. -/
theorem center_eq_zpowers_garside_sq (n : ℕ) (hn : 3 ≤ n) :
    Subgroup.center (BraidGroup n) = Subgroup.zpowers (garside n ^ 2) :=
  Braid.center_eq_zpowers_garside_sq hn

/-- With at least two strands the powers of the square of the Garside element are pairwise
distinct: the group that it generates is infinite cyclic. -/
theorem garside_sq_zpow_injective (n : ℕ) (hn : 2 ≤ n) :
    Function.Injective fun k : ℤ => (garside n ^ 2) ^ k := by
  intro k l h
  have h1 := congrArg (fun β => Multiplicative.toAdd (BraidGroup.exponentSum n β)) h
  simp only [map_zpow, map_pow, toAdd_zpow, toAdd_pow, Braid.toAdd_exponentSum_garside,
    smul_eq_mul, nsmul_eq_mul] at h1
  have h2 : 0 < n * (n - 1) / 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have : 2 ≤ (m + 2) * (m + 2 - 1) := by
      have : m + 2 - 1 = m + 1 := by omega
      rw [this]
      nlinarith
    omega
  have h3 : ((2 : ℕ) : ℤ) * ((n * (n - 1) / 2 : ℕ) : ℤ) ≠ 0 := by positivity
  exact mul_right_cancel₀ h3 h1

/-- With at least three strands the Garside element itself is not central. -/
theorem garside_notMem_center (n : ℕ) (hn : 3 ≤ n) :
    garside n ∉ Subgroup.center (BraidGroup n) :=
  Braid.garside_notMem_center hn

/-- On two strands the braid group is commutative, and the square of the Garside element does
not generate its centre: the generator is central and is not a power of that square. -/
theorem center_two_ne : Subgroup.center (BraidGroup 2) ≠ Subgroup.zpowers (garside 2 ^ 2) := by
  intro h
  have h1 : (BraidGroup.σ 0 : BraidGroup 2) ∈ Subgroup.center (BraidGroup 2) := by
    rw [Subgroup.mem_center_iff]
    intro g
    exact BraidGroup.twoEquivInt.injective (by rw [map_mul, map_mul, mul_comm])
  rw [h, Subgroup.mem_zpowers_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have h2 := congrArg (fun β => Multiplicative.toAdd (BraidGroup.exponentSum 2 β)) hk
  simp only [map_zpow, map_pow, toAdd_zpow, toAdd_pow, Braid.toAdd_exponentSum_garside,
    BraidGroup.toAdd_exponentSum_σ, smul_eq_mul, nsmul_eq_mul] at h2
  norm_num at h2
  omega

/-! ### The divisors of the Garside element -/

/-- The left divisors of the Garside element are its right divisors: a braid has a positive
right complement into the Garside element exactly when it has a positive left complement. -/
theorem garside_left_divisor_iff_right_divisor (n : ℕ) (x : BraidGroup n) :
    (∃ y ∈ positiveSubmonoid n, x * y = garside n) ↔
      ∃ y ∈ positiveSubmonoid n, y * x = garside n := by
  rw [Braid.exists_mul_eq_garside_iff, Braid.exists_mul_eq_garside_iff',
    Braid.inv_mul_garside_mem_iff]

/-- There are `n!` positive braids on `n` strands that divide the Garside element on the left
with a positive quotient. -/
theorem card_divisors_garside (n : ℕ) :
    Nat.card {x : BraidGroup n //
      x ∈ positiveSubmonoid n ∧ x⁻¹ * garside n ∈ positiveSubmonoid n} = n.factorial :=
  Braid.card_divisors_garside n

/-- On five strands the Garside element has 120 positive divisors. -/
theorem card_divisors_garside_five :
    Nat.card {x : BraidGroup 5 //
      x ∈ positiveSubmonoid 5 ∧ x⁻¹ * garside 5 ∈ positiveSubmonoid 5} = 120 :=
  Braid.card_divisors_garside 5

/-- A positive divisor of the Garside element is determined by its permutation. -/
theorem divisor_eq_of_toPerm_eq (n : ℕ) (x y : BraidGroup n)
    (hx : x ∈ positiveSubmonoid n) (hx' : x⁻¹ * garside n ∈ positiveSubmonoid n)
    (hy : y ∈ positiveSubmonoid n) (hy' : y⁻¹ * garside n ∈ positiveSubmonoid n)
    (h : BraidGroup.toPerm n x = BraidGroup.toPerm n y) : x = y :=
  Braid.eq_of_toPerm_eq_of_inv_mul_garside_mem hx hx' hy hy' h

/-- Every permutation is the permutation of a positive divisor of the Garside element. -/
theorem exists_divisor_toPerm_eq (n : ℕ) (v : Equiv.Perm (Fin n)) :
    ∃ x ∈ positiveSubmonoid n, x⁻¹ * garside n ∈ positiveSubmonoid n ∧
      BraidGroup.toPerm n x = v :=
  Braid.exists_toPerm_eq_of_perm v

/-! ### The lattice of divisors of the Garside element in the positive braid monoid -/

/-- Left divisibility in the positive braid monoid is read off in the braid group: `x` divides
`y` exactly when the quotient of their images is a positive braid. -/
theorem dvd_iff_inv_mul_mem (n : ℕ) (φ : PositiveBraidMonoid n →* BraidGroup n)
    (hφ : ∀ i, φ (PositiveBraidMonoid.σ i) = BraidGroup.σ i) (x y : PositiveBraidMonoid n) :
    x ∣ y ↔ (φ x)⁻¹ * φ y ∈ positiveSubmonoid n := by
  have h : φ = PositiveBraidMonoid.toBraidGroup n :=
    PositiveBraidMonoid.hom_ext fun i => by rw [hφ, PositiveBraidMonoid.toBraidGroup_σ]
  rw [h]
  exact PositiveBraidMonoid.dvd_iff_inv_mul_mem x y

/-- The Garside element is represented by an element of the positive braid monoid. -/
theorem exists_map_eq_garside (n : ℕ) (φ : PositiveBraidMonoid n →* BraidGroup n)
    (hφ : ∀ i, φ (PositiveBraidMonoid.σ i) = BraidGroup.σ i) : ∃ D, φ D = garside n := by
  have h : φ = PositiveBraidMonoid.toBraidGroup n :=
    PositiveBraidMonoid.hom_ext fun i => by rw [hφ, PositiveBraidMonoid.toBraidGroup_σ]
  rw [h]
  exact PositiveBraidMonoid.exists_toBraidGroup_eq_garside n

/-- In the positive braid monoid on `n` strands the element that represents the Garside element
has `n!` left divisors. -/
theorem card_dvd_garside (n : ℕ) (φ : PositiveBraidMonoid n →* BraidGroup n)
    (hφ : ∀ i, φ (PositiveBraidMonoid.σ i) = BraidGroup.σ i) (D : PositiveBraidMonoid n)
    (hD : φ D = garside n) : Nat.card {x : PositiveBraidMonoid n // x ∣ D} = n.factorial := by
  have h : φ = PositiveBraidMonoid.toBraidGroup n :=
    PositiveBraidMonoid.hom_ext fun i => by rw [hφ, PositiveBraidMonoid.toBraidGroup_σ]
  rw [h] at hD
  exact PositiveBraidMonoid.card_dvd hD

/-- In the positive braid monoid the left divisors of the element that represents the Garside
element are its right divisors. -/
theorem dvd_garside_iff_exists_mul_eq (n : ℕ) (φ : PositiveBraidMonoid n →* BraidGroup n)
    (hφ : ∀ i, φ (PositiveBraidMonoid.σ i) = BraidGroup.σ i) (D : PositiveBraidMonoid n)
    (hD : φ D = garside n) (x : PositiveBraidMonoid n) : x ∣ D ↔ ∃ c, c * x = D := by
  have h : φ = PositiveBraidMonoid.toBraidGroup n :=
    PositiveBraidMonoid.hom_ext fun i => by rw [hφ, PositiveBraidMonoid.toBraidGroup_σ]
  rw [h] at hD
  exact PositiveBraidMonoid.dvd_iff_exists_mul_eq hD x

/-- Two elements of the positive braid monoid with a common right multiple have a least one,
which divides every common right multiple; so the left divisors of an element are closed under
least common multiples. -/
theorem exists_lcm_of_dvd (n : ℕ) (x y z : PositiveBraidMonoid n) (hx : x ∣ z) (hy : y ∣ z) :
    ∃ l, x ∣ l ∧ y ∣ l ∧ l ∣ z ∧ ∀ w, x ∣ w → y ∣ w → l ∣ w := by
  obtain ⟨l, hxl, hyl, hl⟩ := PositiveBraidMonoid.exists_lcm x y ⟨z, hx, hy⟩
  exact ⟨l, hxl, hyl, hl z hx hy, hl⟩

/-- Two elements of the positive braid monoid have a greatest common left divisor. -/
theorem exists_gcd_monoid (n : ℕ) (x y : PositiveBraidMonoid n) :
    ∃ d, d ∣ x ∧ d ∣ y ∧ ∀ z, z ∣ x → z ∣ y → z ∣ d :=
  PositiveBraidMonoid.exists_gcd x y

/-- In the positive braid monoid on three strands the common right multiples of the two
generators are the right multiples of `σ 0 * σ 1 * σ 0`, which is thus their least common
right multiple. -/
theorem three_lcm_σ (z : PositiveBraidMonoid 3) :
    PositiveBraidMonoid.σ 0 ∣ z ∧ PositiveBraidMonoid.σ 1 ∣ z ↔
      PositiveBraidMonoid.σ 0 * PositiveBraidMonoid.σ 1 * PositiveBraidMonoid.σ 0 ∣ z := by
  constructor
  · rintro ⟨⟨a, rfl⟩, b, hb⟩
    obtain ⟨(Z : PositiveBraidMonoid 3), hX, -⟩ :=
      (PositiveBraidMonoid.isArtinRel 3).of_mul_eq_of_mul 0 1 a b hb
    rw [(Garside.IsArtinRel.artinCompl_near (m := 3 - 1) (i := 0) (j := 1) rfl).1] at hX
    have hX' : a = PositiveBraidMonoid.σ 1 * PositiveBraidMonoid.σ 0 * Z := hX
    exact ⟨Z, by rw [hX', mul_assoc, mul_assoc, mul_assoc]⟩
  · rintro ⟨c, rfl⟩
    refine ⟨⟨PositiveBraidMonoid.σ 1 * PositiveBraidMonoid.σ 0 * c, by simp only [mul_assoc]⟩,
      PositiveBraidMonoid.σ 0 * PositiveBraidMonoid.σ 1 * c, ?_⟩
    rw [PositiveBraidMonoid.σ_braid (n := 3) (i := 0) (j := 1) rfl]
    simp only [mul_assoc]

/-- Left and right divisibility are different orders on the positive braid monoid: on three
strands the first generator divides `σ 0 * σ 1` on the left and not on the right. -/
theorem three_left_dvd_not_right_dvd :
    (PositiveBraidMonoid.σ 0 : PositiveBraidMonoid 3) ∣
        PositiveBraidMonoid.σ 0 * PositiveBraidMonoid.σ 1 ∧
      ¬ ∃ c : PositiveBraidMonoid 3,
        PositiveBraidMonoid.σ 0 * PositiveBraidMonoid.σ 1 = c * PositiveBraidMonoid.σ 0 := by
  refine ⟨Dvd.intro _ rfl, ?_⟩
  rintro ⟨c, hc⟩
  have hlen : Multiplicative.toAdd (PositiveBraidMonoid.length 3 c) = 1 := by
    have h := congrArg (fun x => Multiplicative.toAdd (PositiveBraidMonoid.length 3 x)) hc
    simp only [map_mul, PositiveBraidMonoid.length_σ, toAdd_mul, toAdd_ofAdd] at h
    omega
  have hc1 : c ≠ 1 := by
    rintro rfl
    rw [map_one, toAdd_one] at hlen
    omega
  obtain ⟨i, y, rfl⟩ := PositiveBraidMonoid.exists_eq_σ_mul hc1
  have hy : y = 1 := by
    apply PositiveBraidMonoid.length_eq_one_iff.1
    apply Multiplicative.toAdd.injective
    rw [map_mul, PositiveBraidMonoid.length_σ, toAdd_mul, toAdd_ofAdd] at hlen
    rw [toAdd_one]
    omega
  subst hy
  rw [mul_one] at hc
  obtain rfl | rfl : i = 0 ∨ i = 1 := by
    have hi := i.isLt
    rcases Nat.lt_or_ge i.val 1 with h | h
    · exact Or.inl (Fin.ext (by change i.val = 0; omega))
    · exact Or.inr (Fin.ext (by change i.val = 1; omega))
  · have h01 : (1 : Fin (3 - 1)) = 0 :=
      PositiveBraidMonoid.σ_injective (PositiveBraidMonoid.left_cancel _ _ _ hc)
    exact absurd h01 (by decide)
  · exact PositiveBraidMonoid.σ_mul_σ_ne (n := 3) (i := 0) (j := 1) rfl hc

/-- Positive braids are not determined by their permutation: the square of a generator is a
positive braid with the permutation of the trivial braid. -/
theorem σ_sq_toPerm (n : ℕ) (i : Fin (n - 1)) :
    BraidGroup.σ i ^ 2 ∈ positiveSubmonoid n ∧
      BraidGroup.toPerm n (BraidGroup.σ i ^ 2) = BraidGroup.toPerm n 1 ∧
      (BraidGroup.σ i ^ 2 : BraidGroup n) ≠ 1 := by
  refine ⟨Submonoid.pow_mem _ (Braid.σ_mem_positiveSubmonoid i) 2, ?_, ?_⟩
  · rw [BraidGroup.toPerm_σ_sq, map_one]
  · intro h
    have h1 := congrArg (fun β => Multiplicative.toAdd (BraidGroup.exponentSum n β)) h
    simp only [map_pow, map_one, toAdd_pow, toAdd_one, BraidGroup.toAdd_exponentSum_σ] at h1
    norm_num at h1

/-- A positive braid on `n` strands whose permutation reverses the order of the points and whose
exponent sum is `n (n - 1) / 2`, so that any two strands cross once, is the Garside element. -/
theorem eq_garside_of_toPerm_eq_revPerm (n : ℕ) (x : BraidGroup n)
    (hx : x ∈ positiveSubmonoid n) (hp : BraidGroup.toPerm n x = Fin.revPerm)
    (hl : Multiplicative.toAdd (BraidGroup.exponentSum n x) = ((n * (n - 1) / 2 : ℕ) : ℤ)) :
    x = garside n :=
  Braid.eq_garside_of_toPerm_eq_revPerm hx hp hl

end Braid.PositiveSanity
