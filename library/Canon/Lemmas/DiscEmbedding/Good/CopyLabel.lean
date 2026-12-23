/-
The labels, times and positions of the copies taken in the static construction of null caps.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopyLayout
import Canon.Lemmas.DiscEmbedding.Good.CopyValues
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# The labels of the copies

A word of moves names each copy: the roots are one copy of every child with the caps on the first
curves of its pairs; a move of a copy of a cap at a plumbing, whose slot is read off the levels,
gives a copy of the cap dual to the one met and a copy of the dual child with its first caps.

## Main definitions

* `DiscEmbedding.PlumbingList`: a list of the plumbings, the two orders told apart.
* `DiscEmbedding.CapLabel`, with `cap`, `pos`, `time`, `depth` and `IsReal`.

## Main results

* `DiscEmbedding.CapLabel.time_mem`: the times are those allowed by the clock.
* `DiscEmbedding.CapLabel.finite_setOf_isReal`: finitely many copies of bounded depth.
* `DiscEmbedding.CapLabel.pos_mem`: positions are short words in the elements of the plumbings.
-/

open Set
open scoped Pointwise

namespace DiscEmbedding

attribute [local instance] CopyInput.topΩ₀ CopyInput.topΩ₁

variable {G E : Type*} [Group G] [TopologicalSpace E] [MulAction G E]

/-- **A list of the plumbings** of a lifted capped body, with a reversal without fixed index. -/
structure PlumbingList (A : CopyInput G E) where
  /-- The number of entries. -/
  n : ℕ
  /-- The entries. -/
  site : Fin n → (Σ c, A.J c × Bool) × ℂ × (Σ c, A.J c × Bool) × ℂ × G × Bool
  /-- The index of the other order. -/
  rev : Fin n → Fin n
  /-- Entries are plumbings. -/
  site_mem : ∀ e, site e ∈ A.pairs
  /-- All plumbings occur. -/
  surj : ∀ s ∈ A.pairs, ∃ e, site e = s
  /-- No plumbing occurs twice. -/
  site_inj : Function.Injective site
  /-- The other order. -/
  site_rev : ∀ e, site (rev e) = revSite (site e)
  /-- No plumbing is its own reversal. -/
  rev_ne : ∀ e, rev e ≠ e

namespace PlumbingList

variable {A : CopyInput G E} (P : PlumbingList A)

/-- The cap of the sheet from which an entry is read. -/
def fromCap (e : Fin P.n) : Σ c, A.J c × Bool := (P.site e).1

/-- The cap met. -/
def toCap (e : Fin P.n) : Σ c, A.J c × Bool := (P.site e).2.2.1

/-- The element of the deck group. -/
def colour (e : Fin P.n) : G := (P.site e).2.2.2.2.1

/-- Reversing twice gives the entry back. -/
theorem rev_rev (e : Fin P.n) : P.rev (P.rev e) = e := by
  refine P.site_inj ?_
  rw [P.site_rev, P.site_rev]
  obtain ⟨k, x, k', y, g, b⟩ := P.site e
  simp [revSite]

/-- The sheet read first covers the levels up to its own, the other the levels below its own:
the number of levels which a sheet of level `L` covers. -/
def covered (e : Fin P.n) (L : ℕ) : ℕ := if e < P.rev e then L + 1 else L

/-- Of two sheets exactly one covers the other. -/
theorem lt_covered_iff (e : Fin P.n) (L L' : ℕ) :
    L' < P.covered e L ↔ ¬L < P.covered (P.rev e) L' := by
  rcases (P.rev_ne e).lt_or_gt with h | h <;>
    simp [covered, P.rev_rev, h, h.not_gt, not_le]

end PlumbingList

/-- The dual child of the one to which a cap belongs. -/
def dualStage {A : CopyInput G E} (k : Σ c, A.J c × Bool) : A.ι × Bool := (k.1.1, !k.1.2)

/-- **The labels of copies of caps.** -/
inductive CapLabel {A : CopyInput G E} (P : PlumbingList A) : Type
  /-- A first cap on the copy of a child. -/
  | root (c : A.ι × Bool) (j : A.J c)
  /-- The copy of the cap dual to the one met by the move of a copy at a plumbing. -/
  | dual (i : CapLabel P) (e : Fin P.n)
  /-- A first cap on the copy of the dual child made by that move. -/
  | childCap (i : CapLabel P) (e : Fin P.n) (j : A.J (dualStage (P.toCap e)))

namespace CapLabel

variable {A : CopyInput G E} {P : PlumbingList A}

/-- The cap copied. -/
def cap : CapLabel P → Σ c, A.J c × Bool
  | root c j => ⟨c, j, false⟩
  | dual _ e => ⟨(P.toCap e).1, (P.toCap e).2.1, !(P.toCap e).2.2⟩
  | childCap _ e j => ⟨dualStage (P.toCap e), j, false⟩

/-- The position. -/
def pos : CapLabel P → G
  | root _ _ => 1
  | dual i e => pos i * P.colour e
  | childCap i e _ => pos i * P.colour e

/-- The number of moves made. -/
def depth : CapLabel P → ℕ
  | root _ _ => 0
  | dual i _ => depth i + 1
  | childCap i _ _ => depth i + 1

/-- The time at which the copy is placed. -/
def time : CapLabel P → ℕ
  | root _ _ => 0
  | dual i e => slotTime (P.covered e (time i / 6) - 1) (P.toCap e).1.2 (P.toCap e).2.2
  | childCap i e _ => rimTime (P.covered e (time i / 6) - 1) (P.toCap e).1.2 (P.toCap e).2.2

/-- A copy that is made: each move starts at a plumbing of its copy and covers some level. -/
def IsReal : CapLabel P → Prop
  | root _ _ => True
  | dual i e => IsReal i ∧ P.fromCap e = cap i ∧ 0 < P.covered e (time i / 6)
  | childCap i e _ => IsReal i ∧ P.fromCap e = cap i ∧ 0 < P.covered e (time i / 6)

/-- The times are those allowed by the clock. -/
theorem time_mem (i : CapLabel P) : IsCapTime i.cap.1.2 i.cap.2.2 i.time := by
  rcases i with ⟨c, j⟩ | ⟨i, e⟩ | ⟨i, e, j⟩
  · exact Or.inr ⟨rfl, Or.inl rfl⟩
  · exact Or.inl ⟨_, by simp [cap, time]; rfl⟩
  · exact Or.inr ⟨rfl, Or.inr ⟨_, _, by simp [cap, time, dualStage]; rfl⟩⟩

/-- Finitely many copies have bounded depth. -/
theorem finite_setOf_depth_le [Finite A.ι] [∀ c, Finite (A.J c)] (k : ℕ) :
    {i : CapLabel P | i.depth ≤ k}.Finite := by
  induction k with
  | zero =>
    refine ((Set.finite_univ : (univ : Set (Σ c, A.J c)).Finite).image
      fun u => root u.1 u.2).subset fun i hi => ?_
    rcases i with ⟨c, j⟩ | ⟨i, e⟩ | ⟨i, e, j⟩
    · exact ⟨⟨c, j⟩, trivial, rfl⟩
    all_goals exact absurd hi (Nat.not_succ_le_zero _)
  | succ k ih =>
    refine (ih.union ((ih.prod (Set.finite_univ : (univ : Set (Fin P.n)).Finite)).image
      (fun u => dual u.1 u.2) |>.union ((ih.prod (Set.finite_univ : (univ : Set
        (Σ e : Fin P.n, A.J (dualStage (P.toCap e)))).Finite)).image
          fun u => childCap u.1 u.2.1 u.2.2))).subset fun i hi => ?_
    rcases i with ⟨c, j⟩ | ⟨i, e⟩ | ⟨i, e, j⟩
    · exact Or.inl (Nat.zero_le k)
    · exact Or.inr (Or.inl ⟨(i, e), ⟨Nat.le_of_succ_le_succ hi, trivial⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨(i, ⟨e, j⟩), ⟨Nat.le_of_succ_le_succ hi, trivial⟩, rfl⟩)

/-- Finitely many copies of bounded depth are made. -/
theorem finite_setOf_isReal [Finite A.ι] [∀ c, Finite (A.J c)] (k : ℕ) :
    {i : CapLabel P | i.IsReal ∧ i.depth ≤ k}.Finite :=
  (finite_setOf_depth_le k).subset fun _ hi => hi.2

/-- Positions are short words. -/
theorem pos_mem [DecidableEq G] {S : Finset G} (h1 : (1 : G) ∈ S)
    (hS : ∀ e, P.colour e ∈ S) (i : CapLabel P) {n : ℕ} (hn : i.depth ≤ n) :
    i.pos ∈ S ^ n := by
  induction i generalizing n with
  | root c j => exact Finset.pow_subset_pow_right h1 hn (by simp [pos, depth])
  | dual i e ih =>
    refine Finset.pow_subset_pow_right h1 hn ?_
    rw [depth, pow_succ]
    exact Finset.mul_mem_mul (ih le_rfl) (hS e)
  | childCap i e j ih =>
    refine Finset.pow_subset_pow_right h1 hn ?_
    rw [depth, pow_succ]
    exact Finset.mul_mem_mul (ih le_rfl) (hS e)

end CapLabel

end DiscEmbedding
