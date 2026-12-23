/-
Tests for positive-equivalence transformations, their chain-length and the single applications
of the band relations.
-/
import Canon.Braid.BandChain
import Canon.Braid.BandPositive.Sanity
import Canon.Topology.Knot.Braid.Garside
import Mathlib.Tactic.FinCases
import Mathlib.Data.List.Chain
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

/-!
# Tests for `Braid.BandTransformation`, its chain-length and `Braid.IsBandApplication`

A single application of a relation can be read backwards, can be made inside a longer word,
keeps the number of letters and the element of the positive braid monoid
`Braid.BandPositiveMonoid n`, and never returns the same word.  On three strands each of the
three words `a 2 1 a 1 0`, `a 2 0 a 2 1`, `a 1 0 a 2 0` comes from each other one by a single
application; on four strands the generators of disjoint pairs of strands that do not interlace
are exchanged by a single application, and those of the interlaced pairs `{0, 2}`, `{1, 3}` are
not.

Two positive words are joined by a positive-equivalence transformation exactly when they
represent the same element of the positive braid monoid.  The chain-length counts the
applications, not the words: the transformation without application has chain-length `0` and
joins a word to itself, transformations compose with chain-lengths adding up, and a
transformation read backwards has the same chain-length.  The chain-length belongs to the
transformation, not to the two words: `a 2 1 a 1 0` and `a 1 0 a 2 0` are joined by
transformations of chain-length `1` and `2`.  Words with different numbers of letters are joined
by no transformation, nor are `a 2 0 a 3 1` and `a 3 1 a 2 0` on four strands.

The last section links the notions to `BraidGroup.PositiveTransformation` and its chain-length,
which are stated with the rewriting steps of the relations `BraidGroup.BandRelation`: the
single applications are the same, and so are the sequences of words and the chain-lengths.
There the words `W₁, …, W_t` that follow the first word make a list.
-/

namespace Braid

namespace BandChain

open FreeMonoid BandPositiveSanity

variable {n : ℕ}

/-! ### Single applications of a relation -/

/-- Words of two letters are equal exactly when their letters are. -/
theorem of_mul_of_eq_iff {α : Type*} (a b c d : α) :
    of a * of b = of c * of d ↔ a = c ∧ b = d := by
  rw [← FreeMonoid.toList.injective.eq_iff]
  simp [toList_mul, toList_of]

/-- Example. On three strands each of the three words `a 2 1 a 1 0`, `a 2 0 a 2 1` and
`a 1 0 a 2 0` that relation (8) equates comes from each other one by a single application. -/
theorem isBandApplication_triangle (i j : Fin 3) (h : i ≠ j) :
    IsBandApplication 3 (bandTriangleWord 2 1 0 (by decide) (by decide) i)
      (bandTriangleWord 2 1 0 (by decide) (by decide) j) :=
  ⟨1, 1, _, _, by simp, by simp, Or.inr ⟨2, 1, 0, by decide, by decide, i, j, h, rfl, rfl⟩⟩

/-- Example. On three strands the outer equality of relation (8) is a single application:
`a 1 0 a 2 0` comes from `a 2 1 a 1 0` in one step. -/
theorem isBandApplication_outer :
    IsBandApplication 3 (of ⟨(2, 1), by decide⟩ * of ⟨(1, 0), by decide⟩)
      (of ⟨(1, 0), by decide⟩ * of ⟨(2, 0), by decide⟩) :=
  isBandApplication_triangle 0 2 (by decide)

/-- Example. On four strands relation (7) exchanges the generators of the separated pairs
`{0, 1}`, `{2, 3}` and those of the nested pairs `{0, 3}`, `{1, 2}` by a single application. -/
theorem isBandApplication_comm :
    IsBandApplication 4 (of ⟨(1, 0), by decide⟩ * of ⟨(3, 2), by decide⟩)
        (of ⟨(3, 2), by decide⟩ * of ⟨(1, 0), by decide⟩) ∧
      IsBandApplication 4 (of ⟨(3, 0), by decide⟩ * of ⟨(2, 1), by decide⟩)
        (of ⟨(2, 1), by decide⟩ * of ⟨(3, 0), by decide⟩) :=
  ⟨⟨1, 1, _, _, by simp, by simp,
      Or.inl ⟨1, 0, 3, 2, by decide, by decide, by decide, rfl, rfl⟩⟩,
    ⟨1, 1, _, _, by simp, by simp,
      Or.inl ⟨3, 0, 2, 1, by decide, by decide, by decide, rfl, rfl⟩⟩⟩

/-- Property. A single application can be read backwards. -/
theorem isBandApplication_symm {X Y : FreeMonoid (BandIndex n)}
    (h : IsBandApplication n X Y) : IsBandApplication n Y X := by
  obtain ⟨u, v, x, y, rfl, rfl, h⟩ := h
  refine ⟨u, v, y, x, rfl, rfl, ?_⟩
  rcases h with ⟨t, s, r, q, hts, hrq, hpos, rfl, rfl⟩ | ⟨t, s, r, hts, hsr, i, j, hij, rfl, rfl⟩
  · refine Or.inl ⟨r, q, t, s, hrq, hts, ?_, rfl, rfl⟩
    calc (0 : ℤ) < ((t : ℤ) - r) * ((t : ℤ) - q) * ((s : ℤ) - r) * ((s : ℤ) - q) := hpos
      _ = ((r : ℤ) - t) * ((r : ℤ) - s) * ((q : ℤ) - t) * ((q : ℤ) - s) := by ring
  · exact Or.inr ⟨t, s, r, hts, hsr, j, i, hij.symm, rfl, rfl⟩

/-- Property. A single application can be made inside a longer word. -/
theorem isBandApplication_mul {X Y : FreeMonoid (BandIndex n)}
    (h : IsBandApplication n X Y) (u v : FreeMonoid (BandIndex n)) :
    IsBandApplication n (u * X * v) (u * Y * v) := by
  obtain ⟨u', v', x, y, rfl, rfl, h⟩ := h
  exact ⟨u * u', v' * v, x, y, by simp only [mul_assoc], by simp only [mul_assoc], h⟩

/-- The three words of relation (8) represent the same element of the positive braid monoid. -/
theorem ofWord_bandTriangleWord {t s r : Fin n} (hts : s < t) (hsr : r < s) (k : Fin 3) :
    ofWord (bandTriangleWord t s r hts hsr k) = ofWord (bandTriangleWord t s r hts hsr 0) := by
  have e01 : ofWord (bandTriangleWord t s r hts hsr 0) =
      ofWord (bandTriangleWord t s r hts hsr 1) :=
    PresentedMonoid.mk_eq_mk_of_rel (Or.inr ⟨t, s, r, hts, hsr, Or.inl ⟨rfl, rfl⟩⟩)
  have e12 : ofWord (bandTriangleWord t s r hts hsr 1) =
      ofWord (bandTriangleWord t s r hts hsr 2) :=
    PresentedMonoid.mk_eq_mk_of_rel (Or.inr ⟨t, s, r, hts, hsr, Or.inr ⟨rfl, rfl⟩⟩)
  fin_cases k
  · rfl
  · exact e01.symm
  · exact (e01.trans e12).symm

/-- Link. A single application does not change the element of the positive braid monoid
`Braid.BandPositiveMonoid n` that the word represents. -/
theorem ofWord_eq_of_isBandApplication {X Y : FreeMonoid (BandIndex n)}
    (h : IsBandApplication n X Y) : ofWord X = ofWord Y := by
  obtain ⟨u, v, x, y, rfl, rfl, h⟩ := h
  have hxy : ofWord x = ofWord y := by
    rcases h with ⟨t, s, r, q, hts, hrq, hpos, rfl, rfl⟩ |
      ⟨t, s, r, hts, hsr, i, j, hij, rfl, rfl⟩
    · exact PresentedMonoid.mk_eq_mk_of_rel (Or.inl ⟨t, s, r, q, hts, hrq, hpos, rfl, rfl⟩)
    · rw [ofWord_bandTriangleWord hts hsr i, ofWord_bandTriangleWord hts hsr j]
  rw [(ofWord_mul_one (u * x) v).1, (ofWord_mul_one u x).1, (ofWord_mul_one (u * y) v).1,
    (ofWord_mul_one u y).1, hxy]

/-- Property. A single application keeps the number of letters. -/
theorem length_eq_of_isBandApplication {X Y : FreeMonoid (BandIndex n)}
    (h : IsBandApplication n X Y) : X.length = Y.length :=
  length_eq_of_ofWord_eq (ofWord_eq_of_isBandApplication h)

/-- Non-example. A single application never gives back the same word: the words that a relation
equates are different. -/
theorem not_isBandApplication_self (X : FreeMonoid (BandIndex n)) :
    ¬ IsBandApplication n X X := by
  rintro ⟨u, v, x, y, hX, hY, h⟩
  have hxy : x = y := mul_left_cancel (mul_right_cancel (hX.symm.trans hY))
  rcases h with ⟨t, s, r, q, hts, hrq, hpos, rfl, rfl⟩ | ⟨t, s, r, hts, hsr, i, j, hij, rfl, rfl⟩
  · rw [of_mul_of_eq_iff] at hxy
    have h1 := congrArg (fun p : BandIndex n => (p.1.1 : ℤ)) hxy.1
    simp only at h1
    rw [h1] at hpos
    simp at hpos
  · have hts' : (s : ℕ) < t := hts
    have hsr' : (r : ℕ) < s := hsr
    fin_cases i <;> fin_cases j <;>
      simp [bandTriangleWord, of_mul_of_eq_iff, Subtype.ext_iff, Fin.ext_iff] at hxy hij <;>
      omega

/-- Non-example. On four strands the generators of the interlaced pairs `{0, 2}` and `{1, 3}`
are not exchanged by a single application. -/
theorem not_isBandApplication_interlaced :
    ¬ IsBandApplication 4 (of ⟨(2, 0), by decide⟩ * of ⟨(3, 1), by decide⟩)
      (of ⟨(3, 1), by decide⟩ * of ⟨(2, 0), by decide⟩) :=
  fun h => a_four_interlaced_not_comm (ofWord_eq_of_isBandApplication h)

/-- Non-example. On three strands the generators of the pairs `{0, 1}` and `{1, 2}`, which share
a strand, are not exchanged by a single application. -/
theorem not_isBandApplication_shared :
    ¬ IsBandApplication 3 (of ⟨(1, 0), by decide⟩ * of ⟨(2, 1), by decide⟩)
      (of ⟨(2, 1), by decide⟩ * of ⟨(1, 0), by decide⟩) :=
  fun h => a_three_not_comm (ofWord_eq_of_isBandApplication h)

/-- Example. A single application inside a longer word: on three strands `a 1 0 a 2 1 a 1 0`
becomes `a 1 0 a 2 0 a 2 1`. -/
theorem isBandApplication_inside :
    IsBandApplication 3
      (of ⟨(1, 0), by decide⟩ * (of ⟨(2, 1), by decide⟩ * of ⟨(1, 0), by decide⟩))
      (of ⟨(1, 0), by decide⟩ * (of ⟨(2, 0), by decide⟩ * of ⟨(2, 1), by decide⟩)) :=
  ⟨of ⟨(1, 0), by decide⟩, 1, _, _, (mul_one _).symm, (mul_one _).symm,
    Or.inr ⟨2, 1, 0, by decide, by decide, 0, 1, by decide, rfl, rfl⟩⟩

/-- Value. On two strands there is one generator and no relation applies: no word comes from
a word by a single application. -/
theorem not_isBandApplication_two (X Y : FreeMonoid (BandIndex 2)) :
    ¬ IsBandApplication 2 X Y := by
  have h7 : ∀ t s r q : Fin 2, s < t → q < r →
      ¬ 0 < ((t : ℤ) - r) * ((t : ℤ) - q) * ((s : ℤ) - r) * ((s : ℤ) - q) := by decide
  have h8 : ∀ t s r : Fin 2, s < t → ¬ r < s := by decide
  rintro ⟨u, v, x, y, -, -, ⟨t, s, r, q, hts, hrq, hpos, -, -⟩ | ⟨t, s, r, hts, hsr, -⟩⟩
  · exact h7 t s r q hts hrq hpos
  · exact h8 t s r hts hsr

/-! ### Positive-equivalence transformations and their chain-length -/

/-- Value. The transformations of chain-length `0` join a word to itself, and to no other
word. -/
theorem exists_chainLength_eq_zero_iff (X Y : FreeMonoid (BandIndex n)) :
    (∃ T : BandTransformation n X Y, T.chainLength = 0) ↔ X = Y := by
  constructor
  · rintro ⟨⟨t, w, h0, hl, _⟩, ht⟩
    change t = 0 at ht
    subst ht
    exact h0.symm.trans hl
  · rintro rfl
    exact ⟨⟨0, fun _ => X, rfl, rfl, fun i => i.elim0⟩, rfl⟩

/-- Property. A transformation of chain-length `k + 1` is a single application followed by a
transformation of chain-length `k`. -/
theorem exists_chainLength_eq_succ_iff (X Z : FreeMonoid (BandIndex n)) (k : ℕ) :
    (∃ T : BandTransformation n X Z, T.chainLength = k + 1) ↔
      ∃ Y, IsBandApplication n X Y ∧ ∃ T : BandTransformation n Y Z, T.chainLength = k := by
  constructor
  · rintro ⟨⟨t, w, h0, hl, hs⟩, ht⟩
    change t = k + 1 at ht
    subst ht
    refine ⟨w 1, ?_, ⟨k, fun i => w i.succ, rfl, hl, fun i => hs i.succ⟩, rfl⟩
    have h := hs 0
    rwa [Fin.castSucc_zero, h0] at h
  · rintro ⟨Y, hXY, ⟨t, w, h0, hl, hs⟩, ht⟩
    change t = k at ht
    subst ht
    refine ⟨⟨t + 1, Fin.cons X w, rfl, ?_, fun i => ?_⟩, rfl⟩
    · rw [← Fin.succ_last, Fin.cons_succ]
      exact hl
    · refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, h0]
        exact hXY
      · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
        exact hs j

/-- Value. The transformations of chain-length `1` are the single applications. -/
theorem exists_chainLength_eq_one_iff (X Y : FreeMonoid (BandIndex n)) :
    (∃ T : BandTransformation n X Y, T.chainLength = 1) ↔ IsBandApplication n X Y := by
  refine (exists_chainLength_eq_succ_iff X Y 0).trans ⟨?_, fun h => ⟨Y, h, ?_⟩⟩
  · rintro ⟨W, hXW, hWY⟩
    rwa [← (exists_chainLength_eq_zero_iff W Y).1 hWY]
  · exact (exists_chainLength_eq_zero_iff Y Y).2 rfl

/-- Property. Transformations compose, and their chain-lengths add up. -/
theorem exists_chainLength_eq_add {X Y Z : FreeMonoid (BandIndex n)} {j k : ℕ}
    (h₁ : ∃ T : BandTransformation n X Y, T.chainLength = j)
    (h₂ : ∃ T : BandTransformation n Y Z, T.chainLength = k) :
    ∃ T : BandTransformation n X Z, T.chainLength = j + k := by
  induction j generalizing X with
  | zero =>
    rw [(exists_chainLength_eq_zero_iff X Y).1 h₁, zero_add]
    exact h₂
  | succ j ih =>
    obtain ⟨W, hXW, hW⟩ := (exists_chainLength_eq_succ_iff X Y j).1 h₁
    rw [Nat.add_right_comm]
    exact (exists_chainLength_eq_succ_iff X Z (j + k)).2 ⟨W, hXW, ih hW⟩

/-- Property. A transformation read backwards is a transformation of the same chain-length. -/
theorem exists_chainLength_eq_symm {X Y : FreeMonoid (BandIndex n)} {k : ℕ}
    (h : ∃ T : BandTransformation n X Y, T.chainLength = k) :
    ∃ T : BandTransformation n Y X, T.chainLength = k := by
  induction k generalizing X with
  | zero =>
    obtain rfl := (exists_chainLength_eq_zero_iff X Y).1 h
    exact h
  | succ k ih =>
    obtain ⟨W, hXW, hW⟩ := (exists_chainLength_eq_succ_iff X Y k).1 h
    exact exists_chainLength_eq_add (ih hW)
      ((exists_chainLength_eq_one_iff W X).2 (isBandApplication_symm hXW))

/-- Property. Two words are joined by a transformation exactly when a finite chain of single
applications leads from the first to the second. -/
theorem nonempty_bandTransformation_iff_reflTransGen (X Y : FreeMonoid (BandIndex n)) :
    Nonempty (BandTransformation n X Y) ↔ Relation.ReflTransGen (IsBandApplication n) X Y := by
  constructor
  · rintro ⟨T⟩
    have key : ∀ (k : ℕ) (X : FreeMonoid (BandIndex n)),
        (∃ T : BandTransformation n X Y, T.chainLength = k) →
          Relation.ReflTransGen (IsBandApplication n) X Y := by
      intro k
      induction k with
      | zero =>
        intro X h
        rw [(exists_chainLength_eq_zero_iff X Y).1 h]
      | succ k ih =>
        intro X h
        obtain ⟨W, hXW, hW⟩ := (exists_chainLength_eq_succ_iff X Y k).1 h
        exact Relation.ReflTransGen.head hXW (ih W hW)
    exact key _ X ⟨T, rfl⟩
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨((exists_chainLength_eq_zero_iff Y Y).2 rfl).choose⟩
    | head hstep _ ih =>
      obtain ⟨T⟩ := ih
      exact ⟨((exists_chainLength_eq_succ_iff _ Y _).2 ⟨_, hstep, T, rfl⟩).choose⟩

/-- Link. Two positive words are joined by a positive-equivalence transformation exactly when
they are positively equivalent: they represent the same element of the positive braid monoid
`Braid.BandPositiveMonoid n`. -/
theorem nonempty_bandTransformation_iff_ofWord_eq (X Y : FreeMonoid (BandIndex n)) :
    Nonempty (BandTransformation n X Y) ↔ ofWord X = ofWord Y := by
  rw [nonempty_bandTransformation_iff_reflTransGen]
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ hstep ih => exact ih.trans (ofWord_eq_of_isBandApplication hstep)
  · intro h
    have hstep : ∀ x y : FreeMonoid (BandIndex n), Step n x y → IsBandApplication n x y := by
      rintro x y ⟨p, q, l, r, hlr, rfl, rfl⟩
      refine ⟨p, q, l, r, rfl, rfl, ?_⟩
      rcases hlr with h7 | ⟨t, s, r, hts, hsr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl h7
      · exact Or.inr ⟨t, s, r, hts, hsr, 0, 1, by decide, rfl, rfl⟩
      · exact Or.inr ⟨t, s, r, hts, hsr, 1, 2, by decide, rfl, rfl⟩
    have h' := (ofWord_eq_ofWord_iff X Y).1 h
    have key : Relation.ReflTransGen (IsBandApplication n) X Y ∧
        Relation.ReflTransGen (IsBandApplication n) Y X := by
      induction h' with
      | rel x y hxy =>
        exact ⟨Relation.ReflTransGen.single (hstep x y hxy),
          Relation.ReflTransGen.single (isBandApplication_symm (hstep x y hxy))⟩
      | refl x => exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
      | symm x y h₁ ih => exact (ih ((ofWord_eq_ofWord_iff _ _).2 h₁)).symm
      | trans x y z h₁ h₂ ih₁ ih₂ =>
        have k₁ := ih₁ ((ofWord_eq_ofWord_iff _ _).2 h₁)
        have k₂ := ih₂ ((ofWord_eq_ofWord_iff _ _).2 h₂)
        exact ⟨k₁.1.trans k₂.1, k₂.2.trans k₁.2⟩
    exact key.1

/-- Property. Every word of the sequence of a transformation represents the same element of the
positive braid monoid as the first one. -/
theorem ofWord_word {X Y : FreeMonoid (BandIndex n)} (T : BandTransformation n X Y)
    (i : Fin (T.chainLength + 1)) : ofWord (T.word i) = ofWord X := by
  induction i using Fin.induction with
  | zero => rw [T.word_zero]
  | succ i ih => exact (ofWord_eq_of_isBandApplication (T.isBandApplication i)).symm.trans ih

/-- Non-example. The words that a transformation joins have the same number of letters. -/
theorem length_eq_of_bandTransformation {X Y : FreeMonoid (BandIndex n)}
    (T : BandTransformation n X Y) : X.length = Y.length :=
  length_eq_of_ofWord_eq ((nonempty_bandTransformation_iff_ofWord_eq X Y).1 ⟨T⟩)

/-- Example. On three strands the words `a 2 1 a 1 0` and `a 1 0 a 2 0` are joined by a
transformation of chain-length `1`, the outer equality of relation (8), and by one of
chain-length `2`, through the second word `a 2 0 a 2 1` of relation (8): the chain-length
belongs to the transformation and not to the two words. -/
theorem exists_chainLength_one_and_two :
    ∃ T T' : BandTransformation 3 (of ⟨(2, 1), by decide⟩ * of ⟨(1, 0), by decide⟩)
        (of ⟨(1, 0), by decide⟩ * of ⟨(2, 0), by decide⟩),
      T.chainLength = 1 ∧ T'.chainLength = 2 ∧
        T'.word 1 = bandTriangleWord 2 1 0 (by decide) (by decide) 1 :=
  ⟨⟨1, ![bandTriangleWord 2 1 0 (by decide) (by decide) 0,
        bandTriangleWord 2 1 0 (by decide) (by decide) 2], rfl, rfl, fun i => by
      fin_cases i
      exact isBandApplication_outer⟩,
    ⟨2, bandTriangleWord 2 1 0 (by decide) (by decide), rfl, rfl, fun i => by
      fin_cases i
      · exact isBandApplication_triangle 0 1 (by decide)
      · exact isBandApplication_triangle 1 2 (by decide)⟩, rfl, rfl, rfl⟩

/-- Non-example. On four strands no transformation joins `a 2 0 a 3 1` to `a 3 1 a 2 0`: the
generators of interlaced pairs do not commute. -/
theorem isEmpty_bandTransformation_interlaced :
    IsEmpty (BandTransformation 4 (of ⟨(2, 0), by decide⟩ * of ⟨(3, 1), by decide⟩)
      (of ⟨(3, 1), by decide⟩ * of ⟨(2, 0), by decide⟩)) :=
  ⟨fun T => a_four_interlaced_not_comm
    ((nonempty_bandTransformation_iff_ofWord_eq _ _).1 ⟨T⟩)⟩

/-- Non-example. No transformation of chain-length `1` joins a word to itself: one application
always changes the word, so a transformation from a word to itself has chain-length `0` or at
least `2`. -/
theorem not_exists_chainLength_eq_one_self (X : FreeMonoid (BandIndex n)) :
    ¬ ∃ T : BandTransformation n X X, T.chainLength = 1 :=
  fun h => not_isBandApplication_self X ((exists_chainLength_eq_one_iff X X).1 h)

/-- Example. A transformation of chain-length `1` whose application is made inside a longer
word: on three strands it joins `a 1 0 a 2 1 a 1 0` to `a 1 0 a 2 0 a 2 1`. -/
theorem exists_chainLength_eq_one_inside :
    ∃ T : BandTransformation 3
        (of ⟨(1, 0), by decide⟩ * (of ⟨(2, 1), by decide⟩ * of ⟨(1, 0), by decide⟩))
        (of ⟨(1, 0), by decide⟩ * (of ⟨(2, 0), by decide⟩ * of ⟨(2, 1), by decide⟩)),
      T.chainLength = 1 :=
  (exists_chainLength_eq_one_iff _ _).2 isBandApplication_inside

/-- Example. On four strands a transformation of chain-length `1` exchanges the generators of
the separated pairs `{0, 1}`, `{2, 3}`, and another one those of the nested pairs `{0, 3}`,
`{1, 2}`: relation (7). -/
theorem exists_chainLength_eq_one_comm :
    (∃ T : BandTransformation 4 (of ⟨(1, 0), by decide⟩ * of ⟨(3, 2), by decide⟩)
        (of ⟨(3, 2), by decide⟩ * of ⟨(1, 0), by decide⟩), T.chainLength = 1) ∧
      ∃ T : BandTransformation 4 (of ⟨(3, 0), by decide⟩ * of ⟨(2, 1), by decide⟩)
        (of ⟨(2, 1), by decide⟩ * of ⟨(3, 0), by decide⟩), T.chainLength = 1 :=
  ⟨(exists_chainLength_eq_one_iff _ _).2 isBandApplication_comm.1,
    (exists_chainLength_eq_one_iff _ _).2 isBandApplication_comm.2⟩

/-- Non-example. On three strands no transformation joins `a 1 0 a 2 1` to `a 2 1 a 1 0`: the
generators of two pairs that share a strand do not commute. -/
theorem isEmpty_bandTransformation_shared :
    IsEmpty (BandTransformation 3 (of ⟨(1, 0), by decide⟩ * of ⟨(2, 1), by decide⟩)
      (of ⟨(2, 1), by decide⟩ * of ⟨(1, 0), by decide⟩)) :=
  ⟨fun T => a_three_not_comm ((nonempty_bandTransformation_iff_ofWord_eq _ _).1 ⟨T⟩)⟩

/-- Value. On two strands no relation applies, so every transformation has chain-length `0`. -/
theorem chainLength_eq_zero_of_two {X Y : FreeMonoid (BandIndex 2)}
    (T : BandTransformation 2 X Y) : T.chainLength = 0 := by
  by_contra h
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h
  obtain ⟨W, hXW, -⟩ := (exists_chainLength_eq_succ_iff X Y k).1 ⟨T, hk⟩
  exact not_isBandApplication_two X W hXW

/-! ### The link with `BraidGroup.PositiveTransformation` -/

/-- Link. A single application is a rewriting step `FreeMonoid.RewriteStep` for the relations
`BraidGroup.BandRelation`, which list the three equalities of relation (8) one by one. -/
theorem isBandApplication_iff_rewriteStep (X Y : FreeMonoid (BandIndex n)) :
    IsBandApplication n X Y ↔ FreeMonoid.RewriteStep BraidGroup.BandRelation X Y := by
  constructor
  · rintro ⟨u, v, x, y, hX, hY, h⟩
    refine ⟨u, v, x, y, ?_, hX, hY⟩
    rcases h with ⟨t, s, r, q, hts, hrq, hpos, rfl, rfl⟩ | ⟨t, s, r, hts, hsr, i, j, hij, rfl, rfl⟩
    · exact Or.inl (BraidGroup.BandRelation.commute ⟨(t, s), hts⟩ ⟨(r, q), hrq⟩ hpos)
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact Or.inl (BraidGroup.BandRelation.left t s r hts hsr)
      · exact Or.inl (BraidGroup.BandRelation.outer t s r hts hsr)
      · exact Or.inr (BraidGroup.BandRelation.left t s r hts hsr)
      · exact absurd rfl hij
      · exact Or.inl (BraidGroup.BandRelation.right t s r hts hsr)
      · exact Or.inr (BraidGroup.BandRelation.outer t s r hts hsr)
      · exact Or.inr (BraidGroup.BandRelation.right t s r hts hsr)
      · exact absurd rfl hij
  · have key : ∀ x y : FreeMonoid (BandIndex n), BraidGroup.BandRelation x y →
        IsBandApplication n x y := by
      intro x y h
      refine ⟨1, 1, x, y, by simp, by simp, ?_⟩
      cases h with
      | commute a b hpos => exact Or.inl ⟨a.1.1, a.1.2, b.1.1, b.1.2, a.2, b.2, hpos, rfl, rfl⟩
      | left t s r hts hsr => exact Or.inr ⟨t, s, r, hts, hsr, 0, 1, by decide, rfl, rfl⟩
      | right t s r hts hsr => exact Or.inr ⟨t, s, r, hts, hsr, 1, 2, by decide, rfl, rfl⟩
      | outer t s r hts hsr => exact Or.inr ⟨t, s, r, hts, hsr, 0, 2, by decide, rfl, rfl⟩
    rintro ⟨u, v, x, y, h | h, rfl, rfl⟩
    · exact isBandApplication_mul (key x y h) u v
    · exact isBandApplication_mul (isBandApplication_symm (key y x h)) u v

/-- The sequences of words of the transformations from `X` to `Y`: a list `W₁, …, W_t` follows
`X` in the sequence of a transformation exactly when each word of `X, W₁, …, W_t` comes from
the one before it by a single application and the last one is `Y`. -/
theorem exists_ofFn_word_eq_iff (X Y : FreeMonoid (BandIndex n))
    (l : List (FreeMonoid (BandIndex n))) :
    (∃ T : BandTransformation n X Y, List.ofFn T.word = X :: l) ↔
      (X :: l).IsChain (IsBandApplication n) ∧ (X :: l).getLast (List.cons_ne_nil X l) = Y := by
  induction l generalizing X with
  | nil =>
    constructor
    · rintro ⟨⟨t, w, h0, hl, _⟩, hT⟩
      change List.ofFn w = [X] at hT
      obtain rfl : t = 0 := by simpa using congrArg List.length hT
      exact ⟨List.isChain_singleton _, h0.symm.trans hl⟩
    · rintro ⟨-, hY⟩
      exact ⟨⟨0, fun _ => X, rfl, hY, fun i => i.elim0⟩, by simp [List.ofFn_succ]⟩
  | cons W l ih =>
    constructor
    · rintro ⟨⟨t, w, h0, hl, hs⟩, hT⟩
      change List.ofFn w = X :: W :: l at hT
      obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨l.length, by simpa using congrArg List.length hT⟩
      rw [List.ofFn_succ, List.cons.injEq] at hT
      have hW : w 1 = W := by
        have h := hT.2
        rw [List.ofFn_succ, List.cons.injEq] at h
        exact h.1
      have h1 := (ih W).1 ⟨⟨k, fun i => w i.succ, hW, hl, fun i => hs i.succ⟩, hT.2⟩
      have h2 := hs 0
      rw [Fin.castSucc_zero, h0, Fin.succ_zero_eq_one, hW] at h2
      exact ⟨List.isChain_cons_cons.2 ⟨h2, h1.1⟩, h1.2⟩
    · rintro ⟨hc, hY⟩
      rw [List.isChain_cons_cons] at hc
      obtain ⟨⟨t, w, h0, hl, hs⟩, hT⟩ := (ih W).2 ⟨hc.2, hY⟩
      change List.ofFn w = W :: l at hT
      refine ⟨⟨t + 1, Fin.cons X w, rfl, ?_, fun i => ?_⟩, ?_⟩
      · rw [← Fin.succ_last, Fin.cons_succ]
        exact hl
      · refine Fin.cases ?_ (fun j => ?_) i
        · rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, h0]
          exact hc.1
        · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
          exact hs j
      · change List.ofFn (Fin.cons X w : Fin (t + 1 + 1) → _) = X :: W :: l
        rw [List.ofFn_cons, hT]

/-- Link. The transformations are those of `BraidGroup.PositiveTransformation`, which lists the
words `W₁, …, W_t` that follow `X`: a list of words follows `X` in the sequence of a
transformation from `X` to `Y` here exactly when it is the list of one there, and then both
chain-lengths are the number of these words. -/
theorem exists_ofFn_word_eq_iff_positiveTransformation (X Y : FreeMonoid (BandIndex n))
    (l : List (FreeMonoid (BandIndex n))) :
    (∃ T : BandTransformation n X Y, List.ofFn T.word = X :: l ∧ T.chainLength = l.length) ↔
      ∃ T : BraidGroup.PositiveTransformation X Y, T.words = l ∧ T.chainLength = l.length := by
  have hlen : ∀ T : BandTransformation n X Y, List.ofFn T.word = X :: l →
      T.chainLength = l.length := fun T hT => by simpa using congrArg List.length hT
  constructor
  · rintro ⟨T, hT, -⟩
    obtain ⟨hc, hY⟩ := (exists_ofFn_word_eq_iff X Y l).1 ⟨T, hT⟩
    exact ⟨⟨l, hc.imp fun _ _ => (isBandApplication_iff_rewriteStep _ _).1,
      (List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)).trans (congrArg some hY)⟩,
      rfl, rfl⟩
  · rintro ⟨⟨_, hc, hY⟩, rfl, -⟩
    obtain ⟨T, hT⟩ := (exists_ofFn_word_eq_iff X Y _).2
      ⟨hc.imp fun _ _ => (isBandApplication_iff_rewriteStep _ _).2,
        Option.some_injective _
          ((List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)).symm.trans hY)⟩
    exact ⟨T, hT, hlen T hT⟩

end BandChain

end Braid
