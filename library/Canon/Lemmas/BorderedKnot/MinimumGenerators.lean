/-
The generators of the product of a minimum with two crossings.
-/
import Canon.BorderedKnot.Minimum

/-!
# The generators behind a minimum

The product of a minimum at `p` with the positive crossings at `p + 1` and at `p` has six kinds of
generators, named by the two corners.  Four of them are cancelled in pairs; the other two are the
partial Kauffman states of the minimum at `p + 1`.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.MinimumStack.kind_spec`: the six kinds.
* `BorderedKnot.MinimumStack.exists_of_kind`: each occurs above each state that fits.
* `BorderedKnot.MinimumStack.isUnpaired_iff`: which ones remain.
-/

namespace BorderedKnot.MinimumStack

open DAOperations

variable {m k p : ℕ} {S S₂ : Finset ℕ}

/-- The upward points of the line between the two crossings. -/
abbrev betweenPoints (p : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.image (Equiv.swap p (p + 1))

/-- The upward points of the line above the minimum at `p`. -/
abbrev innerPoints (p : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (betweenPoints p S).image (Equiv.swap (p + 1) (p + 1 + 1))

/-- A minimum at `p` with the two crossings above it. -/
noncomputable abbrev stack
    (M : DAOperations (m - 2) (k - 1) S₂ m k (innerPoints p S)) :
    DAOperations (m - 2) (k - 1) S₂ m k S :=
  (M.box (positiveCrossing m k (betweenPoints p S) (p + 1))).box (positiveCrossing m k S p)

/-- The minimum at `p` with some operations. -/
noncomputable abbrev inner (S : Finset ℕ)
    (f : {z : IdemState m k // IsPreferred m p z.1} → List (PureElement m k (innerPoints p S)) →
      {z : IdemState m k // IsPreferred m p z.1} → SliceAlgebra (m - 2) (k - 1) S₂) :
    DAOperations (m - 2) (k - 1) S₂ m k (innerPoints p S) :=
  minimumOf m k (innerPoints p S) S₂ p f

/-- A minimum has the preferred states as generators. -/
theorem exists_eq_minimumOf (m k : ℕ) (S₂ : Finset ℕ) (c : ℕ) (S : Finset ℕ) :
    ∃ f, reducedMinimumOver m k S₂ c S = minimumOf m k S S₂ c f :=
  ⟨_, rfl⟩

variable {f : {z : IdemState m k // IsPreferred m p z.1} →
  List (PureElement m k (innerPoints p S)) →
    {z : IdemState m k // IsPreferred m p z.1} → SliceAlgebra (m - 2) (k - 1) S₂}

/-- The corners of a generator, that of the crossing at `p + 1` first. -/
def kind (g : (stack (inner S f)).Gen) : Corner × Corner :=
  (CrossingState.corner g.1.1.1.2, CrossingState.corner g.1.2)

/-- The state above a generator. -/
def top (g : (stack (inner S f)).Gen) : IdemState m k :=
  CrossingState.upper g.1.2

/-- The minimum state of a generator. -/
def bottom (g : (stack (inner S f)).Gen) : IdemState m k :=
  g.1.1.1.1.1

/-- The state between the crossings. -/
theorem between_eq (g : (stack (inner S f)).Gen) :
    (CrossingState.upper g.1.1.1.2).1 = (kind g).2.lowerState p (top g).1 :=
  congrArg Subtype.val g.2

/-- The minimum state from the corners and the state above. -/
theorem bottom_eq (g : (stack (inner S f)).Gen) :
    (bottom g).1 =
      (kind g).1.lowerState (p + 1) ((kind g).2.lowerState p (top g).1) := by
  rw [← between_eq]
  exact congrArg Subtype.val g.1.1.2

/-- Generators are fixed by their corners and the state above. -/
theorem gen_ext {g h : (stack (inner S f)).Gen} (hk : kind g = kind h) (ht : top g = top h) :
    g = h := by
  obtain ⟨hkA, hkB⟩ := Prod.ext_iff.1 hk
  have hB : g.1.2 = h.1.2 := Subtype.ext (Prod.ext hkB ht)
  have hA : g.1.1.1.2 = h.1.1.1.2 := Subtype.ext (Prod.ext hkA
    (g.2.trans ((congrArg (positiveCrossing m k S p).left hB).trans h.2.symm)))
  have hM : g.1.1.1.1 = h.1.1.1.1 := Subtype.ext (g.1.1.2.trans
    ((congrArg (positiveCrossing m k (betweenPoints p S) (p + 1)).left hA).trans h.1.1.2.symm))
  exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext hM hA)) hB)

/-- What the six kinds say about the state above. -/
def KindFits (p : ℕ) (y : Finset ℕ) : Corner × Corner → Prop
  | (.west, .north) => p ∈ y ∧ p + 1 ∉ y
  | (.east, .south) => p ∉ y ∧ p + 1 ∉ y ∧ p + 1 + 1 ∈ y
  | (.north, .south) => p ∉ y ∧ p + 1 ∈ y
  | (.west, .east) => p ∉ y ∧ p + 1 ∈ y
  | (.south, .south) => p ∉ y ∧ p + 1 ∉ y ∧ p - 1 ∈ y
  | (.west, .west) => p ∉ y ∧ p + 1 ∉ y ∧ p - 1 ∈ y
  | _ => False

/-- The six kinds. -/
theorem kind_spec (g : (stack (inner S f)).Gen) : KindFits p (top g).1 (kind g) := by
  have hz : IsPreferred m p (bottom g).1 := g.1.1.1.1.2
  have hA : (kind g).1.Fits (p + 1) ((kind g).2.lowerState p (top g).1) := by
    rw [← between_eq]; exact g.1.1.1.2.2.2
  have hB : (kind g).2.Fits p (top g).1 := g.1.2.2.2
  rw [bottom_eq] at hz
  obtain ⟨hp, h1, h2⟩ := hz
  revert hA hB h1 h2
  generalize kind g = q
  generalize (top g).1 = y
  obtain ⟨a, b⟩ := q
  intro hA hB h1 h2
  cases a <;> cases b <;>
    simp only [KindFits, Corner.Fits, Corner.lowerState, Finset.mem_insert, Finset.mem_erase,
      Nat.add_sub_cancel] at hA hB h1 h2 ⊢ <;>
    grind

/-- Each kind occurs above each state that fits. -/
theorem exists_of_kind (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m) (y : IdemState m k)
    {q : Corner × Corner} (h : KindFits p y.1 q) :
    ∃ g : (stack (inner S f)).Gen, kind g = q ∧ top g = y := by
  have hB : q.2.Fits p y.1 := by
    obtain ⟨a, b⟩ := q
    cases a <;> cases b <;> simp_all [KindFits, Corner.Fits]
  let B : CrossingState m k p := ⟨(q.2, y), ⟨hp, by omega⟩, hB⟩
  have hA : q.1.Fits (p + 1) B.lower.1 := by
    show q.1.Fits (p + 1) (q.2.lowerState p y.1)
    obtain ⟨a, b⟩ := q
    cases a <;> cases b <;>
      simp only [KindFits, Corner.Fits, Corner.lowerState, Finset.mem_insert, Finset.mem_erase,
        Nat.add_sub_cancel] at h ⊢ <;>
      grind
  let A : CrossingState m k (p + 1) := ⟨(q.1, B.lower), ⟨by omega, hm⟩, hA⟩
  have hz : IsPreferred m p A.lower.1 := by
    refine ⟨⟨hp, by omega⟩, ?_⟩
    show p ∉ q.1.lowerState (p + 1) (q.2.lowerState p y.1) ∧
      (p - 1 ∈ q.1.lowerState (p + 1) (q.2.lowerState p y.1) ∨
        p + 1 ∈ q.1.lowerState (p + 1) (q.2.lowerState p y.1))
    obtain ⟨a, b⟩ := q
    cases a <;> cases b <;>
      simp only [KindFits, Corner.lowerState, Finset.mem_insert, Finset.mem_erase,
        Nat.add_sub_cancel] at h ⊢ <;>
      grind
  exact ⟨⟨(⟨(⟨A.lower, hz⟩, A), rfl⟩, B), rfl⟩, rfl, rfl⟩

/-- The pairs of the definition, in these terms. -/
theorem minimumPair_iff (g h : (stack (inner S f)).Gen) :
    minimumPair (i := p) (S := S) (inner S f) g h ↔
      ((kind g = (.west, .east) ∧ kind h = (.north, .south)) ∨
        (kind g = (.west, .west) ∧ kind h = (.south, .south))) ∧ top g = top h := by
  refine ⟨fun hh => ⟨hh.1, hh.2.1⟩, fun ⟨hk, ht⟩ => ⟨hk, ht, ?_⟩⟩
  have hg := bottom_eq g
  have hh := bottom_eq h
  have hsg := kind_spec g
  have hsh := kind_spec h
  show belowMinimum (bottom g) g.1.1.1.1.2 = belowMinimum (bottom h) h.1.1.1.1.2
  have key : (bottom g).1.erase (if p + 1 ∈ (bottom g).1 then p + 1 else p - 1) =
      (bottom h).1.erase (if p + 1 ∈ (bottom h).1 then p + 1 else p - 1) := by
    rw [hg, hh, ← ht]
    rw [← ht] at hsh
    rcases hk with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] at hsg ⊢ <;> rw [e2] at hsh ⊢ <;>
      simp only [KindFits] at hsg hsh <;> simp only [Corner.lowerState, Nat.add_sub_cancel] <;>
      split_ifs <;> ext t <;> simp only [Finset.mem_insert, Finset.mem_erase] at * <;> grind
  exact Subtype.ext (congrArg (Finset.image (mergeInterval p)) key)

/-- The unpaired generators are those of the kinds west over north and east over south. -/
theorem isUnpaired_iff (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m) (g : (stack (inner S f)).Gen) :
    IsUnpaired (minimumPair (i := p) (S := S) (inner S f)) g ↔
      kind g = (.west, .north) ∨ kind g = (.east, .south) := by
  have hs := kind_spec g
  constructor
  · intro hu
    have key : ∀ q, KindFits p (top g).1 q →
        ∃ h : (stack (inner S f)).Gen, kind h = q ∧ top h = top g :=
      fun q hq => exists_of_kind hp hm (top g) hq
    rcases hq : kind g with ⟨a, b⟩
    rw [hq] at hs
    cases a <;> cases b <;> first | exact hs.elim | exact Or.inl rfl | exact Or.inr rfl | skip
    all_goals exfalso
    · obtain ⟨h, e1, e2⟩ := key (.west, .east) hs
      exact (hu h).2 ((minimumPair_iff h g).2 ⟨Or.inl ⟨e1, hq⟩, e2⟩)
    · obtain ⟨h, e1, e2⟩ := key (.west, .west) hs
      exact (hu h).2 ((minimumPair_iff h g).2 ⟨Or.inr ⟨e1, hq⟩, e2⟩)
    · obtain ⟨h, e1, e2⟩ := key (.south, .south) hs
      exact (hu h).1 ((minimumPair_iff g h).2 ⟨Or.inr ⟨hq, e1⟩, e2.symm⟩)
    · obtain ⟨h, e1, e2⟩ := key (.north, .south) hs
      exact (hu h).1 ((minimumPair_iff g h).2 ⟨Or.inl ⟨hq, e1⟩, e2.symm⟩)
  · intro hk h
    constructor <;> intro hp' <;> obtain ⟨hc, -⟩ := (minimumPair_iff _ _).1 hp' <;>
      rcases hk with e | e <;> simp [e] at hc

/-- Of two unpaired generators above one state there is one. -/
theorem unpaired_ext {g h : (stack (inner S f)).Gen}
    (hg : kind g = (.west, .north) ∨ kind g = (.east, .south))
    (hh : kind h = (.west, .north) ∨ kind h = (.east, .south)) (ht : top g = top h) : g = h := by
  refine gen_ext ?_ ht
  have sg := kind_spec g
  have sh := kind_spec h
  rw [← ht] at sh
  rcases hg with e | e <;> rcases hh with e' | e' <;> rw [e] at sg ⊢ <;> rw [e'] at sh ⊢
  · exact absurd sg.1 sh.1
  · exact absurd sh.1 sg.1

/-- The state above an unpaired generator is preferred. -/
theorem isPreferred_top (hm : p + 1 + 1 ≤ m) {g : (stack (inner S f)).Gen}
    (hg : kind g = (.west, .north) ∨ kind g = (.east, .south)) :
    IsPreferred m (p + 1) (top g).1 := by
  have s := kind_spec g
  rcases hg with e | e <;> rw [e] at s
  · exact ⟨⟨by omega, hm⟩, s.2, Or.inl (by simpa using s.1)⟩
  · exact ⟨⟨by omega, hm⟩, s.2.1, Or.inr s.2.2⟩

/-- Every preferred state is above an unpaired generator. -/
theorem exists_unpaired (hp : 1 ≤ p) (y : IdemState m k) (hy : IsPreferred m (p + 1) y.1) :
    ∃ g : (stack (inner S f)).Gen,
      (kind g = (.west, .north) ∨ kind g = (.east, .south)) ∧ top g = y := by
  obtain ⟨⟨-, hm⟩, h1, h2⟩ := hy
  by_cases h : p ∈ y.1
  · obtain ⟨g, e, e'⟩ := exists_of_kind (f := f) hp hm y (q := (.west, .north)) ⟨h, h1⟩
    exact ⟨g, Or.inl e, e'⟩
  · obtain ⟨g, e, e'⟩ := exists_of_kind (f := f) hp hm y (q := (.east, .south))
      ⟨h, h1, h2.resolve_left (by simpa using h)⟩
    exact ⟨g, Or.inr e, e'⟩

/-- An unpaired generator has below it the state below its preferred state. -/
theorem left_unpaired (hp : 1 ≤ p) (hm : p + 1 + 1 ≤ m) {g : (stack (inner S f)).Gen}
    (hg : kind g = (.west, .north) ∨ kind g = (.east, .south)) :
    (stack (inner S f)).left g = belowMinimum (top g) (isPreferred_top hm hg) := by
  refine Subtype.ext ?_
  show ((bottom g).1.erase (if p + 1 ∈ (bottom g).1 then p + 1 else p - 1)).image (mergeInterval p)
    = ((top g).1.erase (if p + 1 + 1 ∈ (top g).1 then p + 1 + 1 else p + 1 - 1)).image
      (mergeInterval (p + 1))
  have s := kind_spec g
  have hb := bottom_eq g
  have hmem : p + 1 ∈ (bottom g).1 := by
    rw [hb]
    rcases hg with e | e <;> rw [e] <;> simp [Corner.lowerState]
  rw [if_pos hmem, hb]
  generalize (top g).1 = y at s ⊢
  have hy : p + 1 ∉ y := by
    rcases hg with e | e <;> rw [e] at s
    exacts [s.2, s.2.1]
  have low : ∀ t, t ≠ p → t ≠ p + 1 → t ≠ p + 1 + 1 →
      mergeInterval p t = mergeInterval (p + 1) t := fun t a b c => by
    unfold mergeInterval; split_ifs <;> omega
  have mp : mergeInterval (p + 1) p = p ∧ mergeInterval p (p + 1 + 1) = p ∧
      mergeInterval (p + 1) (p + 1 + 1) = p := by
    refine ⟨?_, ?_, ?_⟩ <;> unfold mergeInterval <;> split_ifs <;> omega
  rcases hg with e | e <;> rw [e] at s ⊢ <;>
    simp only [Corner.lowerState, Nat.add_sub_cancel] <;> simp only [KindFits] at s
  · rw [Finset.erase_insert (by simp [hy])]
    split_ifs with hq
    · ext v
      simp only [Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
        by_cases ht : t = p + 1 + 1
        · exact ⟨p, ⟨by omega, s.1⟩, by rw [ht, mp.1, mp.2.1]⟩
        · exact ⟨t, ⟨ht, h2⟩, (low t h1 (fun e => hy (e ▸ h2)) ht).symm⟩
      · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
        by_cases ht : t = p
        · exact ⟨p + 1 + 1, ⟨by omega, hq⟩, by rw [ht, mp.1, mp.2.1]⟩
        · exact ⟨t, ⟨ht, h2⟩, low t ht (fun e => hy (e ▸ h2)) h1⟩
    · refine Finset.image_congr fun t ht => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 ht
      exact low t h1 (fun e => hy (e ▸ h2)) fun e => hq (e ▸ h2)
  · rw [Finset.erase_insert (by simp [hy]), if_pos s.2.2]
    refine Finset.image_congr fun t ht => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 ht
    exact low t (fun e => s.1 (e ▸ h2)) (fun e => hy (e ▸ h2)) h1

end BorderedKnot.MinimumStack
