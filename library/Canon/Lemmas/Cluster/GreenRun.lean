/-
Runs of tropical mutations at vectors of positive sign.
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Abel

/-!
# Tropical seeds under runs of green mutations

A tropical seed in a lattice `L` with an integer form `ω` (twice the form of the seed) is a
family `c : ι → L`; its exchange matrix has the entries `ω (c i) (c j) / 2`.  A green mutation at
`k` is the monomial part of a mutation: it negates `c k` and adds `c k` to every `c j` as many
times as there are arrows from `k` to `j`.

* `Cluster.GreenRun.step`, `Cluster.GreenRun.seedAfter`: one mutation, and a list of them.
* `Cluster.GreenRun.args`: the vectors at which a list of mutations takes place.
* `Cluster.GreenRun.seedAfter_of_orthogonal`: mutations at mutually orthogonal vectors happen
  at once.
-/

namespace Cluster

namespace GreenRun

variable {ι L : Type*} [DecidableEq ι] [AddCommGroup L] (ω : L →+ L →+ ℤ)

/-- The number of arrows from `k` to `j` in the tropical seed `c`: the positive part of half the
form. -/
def arrows (c : ι → L) (k j : ι) : ℤ :=
  max 0 (ω (c k) (c j)) / 2

/-- The green tropical mutation at `k`. -/
def step (c : ι → L) (k : ι) : ι → L :=
  fun j => if j = k then -c k else c j + arrows ω c k j • c k

/-- The green tropical mutations at the entries of a list, from left to right. -/
def seedAfter (c : ι → L) (l : List ι) : ι → L :=
  l.foldl (step ω) c

/-- The vectors at which the mutations of a list take place, in the order of the list. -/
def args : (ι → L) → List ι → List L
  | _, [] => []
  | c, k :: l => c k :: args (step ω c k) l

/-- The mutation negates the vector of its own direction. -/
@[simp]
theorem step_self (c : ι → L) (k : ι) : step ω c k k = -c k :=
  if_pos rfl

/-- The mutation at `k` in another direction. -/
theorem step_of_ne (c : ι → L) {j k : ι} (h : j ≠ k) :
    step ω c k j = c j + arrows ω c k j • c k :=
  if_neg h

/-- The empty run changes nothing. -/
@[simp]
theorem seedAfter_nil (c : ι → L) : seedAfter ω c [] = c :=
  rfl

/-- A run begins with the mutation at the head of its list. -/
@[simp]
theorem seedAfter_cons (c : ι → L) (k : ι) (l : List ι) :
    seedAfter ω c (k :: l) = seedAfter ω (step ω c k) l :=
  rfl

/-- A run along a concatenation is the run along the second part after the first. -/
theorem seedAfter_append (c : ι → L) (l l' : List ι) :
    seedAfter ω c (l ++ l') = seedAfter ω (seedAfter ω c l) l' :=
  List.foldl_append

/-- The empty run has no arguments. -/
@[simp]
theorem args_nil (c : ι → L) : args ω c [] = [] :=
  rfl

/-- The first argument of a run is the vector at the head of its list. -/
@[simp]
theorem args_cons (c : ι → L) (k : ι) (l : List ι) :
    args ω c (k :: l) = c k :: args ω (step ω c k) l :=
  rfl

/-- The arguments along a concatenation. -/
theorem args_append (c : ι → L) (l l' : List ι) :
    args ω c (l ++ l') = args ω c l ++ args ω (seedAfter ω c l) l' := by
  induction l generalizing c with
  | nil => rfl
  | cons k l ih => simp [ih]

/-- A vector orthogonal to all the vectors mutated so far is not touched. -/
theorem step_of_orthogonal (c : ι → L) {j k : ι} (h : j ≠ k) (h0 : ω (c k) (c j) = 0) :
    step ω c k j = c j := by
  simp [step_of_ne ω c h, arrows, h0]

/-- Mutations at pairwise orthogonal vectors take place at once: the arguments are the vectors
of the seed, each of them is negated, and every other vector gains each of them as often as there
are arrows from it. -/
theorem seedAfter_of_orthogonal {c : ι → L} {l : List ι} (hn : l.Nodup)
    (ho : ∀ k ∈ l, ∀ k' ∈ l, ω (c k) (c k') = 0) :
    args ω c l = l.map c ∧
      ∀ j, seedAfter ω c l j =
        if j ∈ l then -c j else c j + (l.map fun k => arrows ω c k j • c k).sum := by
  induction l generalizing c with
  | nil => simp
  | cons k l ih =>
    rw [List.nodup_cons] at hn
    have heq : ∀ k' ∈ l, step ω c k k' = c k' := fun k' hk' =>
      step_of_orthogonal ω c (fun h => hn.1 (h ▸ hk'))
        (ho k (List.mem_cons_self ..) k' (List.mem_cons_of_mem _ hk'))
    have ho' : ∀ a ∈ l, ∀ b ∈ l, ω (step ω c k a) (step ω c k b) = 0 := fun a ha b hb => by
      rw [heq a ha, heq b hb]
      exact ho a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    obtain ⟨h1, h2⟩ := ih hn.2 ho'
    refine ⟨?_, fun j => ?_⟩
    · rw [args_cons, h1, List.map_cons]
      exact congrArg _ (List.map_congr_left heq)
    rw [seedAfter_cons, h2 j]
    by_cases hjk : j = k
    · subst hjk
      have hz : (l.map fun k' => arrows ω (step ω c j) k' j • step ω c j k').sum = 0 := by
        refine List.sum_eq_zero ?_
        intro x hx
        obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hx
        have : ω (c k') (c j) = 0 :=
          ho k' (List.mem_cons_of_mem _ hk') j (List.mem_cons_self ..)
        simp [arrows, heq k' hk', this]
      rw [if_neg hn.1, if_pos (List.mem_cons_self ..), step_self, hz, add_zero]
    · by_cases hjl : j ∈ l
      · rw [if_pos hjl, if_pos (List.mem_cons_of_mem _ hjl), heq j hjl]
      · rw [if_neg hjl, if_neg (by simp [hjk, hjl]), List.map_cons, List.sum_cons,
          step_of_ne ω c hjk, add_assoc]
        congr 2
        refine congrArg List.sum (List.map_congr_left fun k' hk' => ?_)
        have : ω (c k') (c k) = 0 :=
          ho k' (List.mem_cons_of_mem _ hk') k (List.mem_cons_self ..)
        simp [arrows, heq k' hk', step_of_ne ω c hjk, this, map_add, map_zsmul]

end GreenRun

end Cluster
