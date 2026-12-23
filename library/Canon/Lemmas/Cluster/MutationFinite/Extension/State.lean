import Canon.Lemmas.Cluster.MutationFinite.Extension.Packed
import Canon.Lemmas.Cluster.MutationFinite.Exceptional

/-!
# States of the search for a block decomposition around a vertex

A state records a finite window of a matrix around a vertex `0`: the entries contributed by the
blocks found so far, how much every vertex may still be used by the other blocks of a
decomposition of the matrix without that vertex, and pairs of vertices that share no other block.
A state is excluded when no matrix of bounded class without `E₆` and `X₆`, not decomposable and
with the vertex of least weight in its class, fits it.
-/

namespace Cluster.Quiv

universe u

/-- The weight of a vertex: the number of arrows at it. -/
def weight {V : Type*} [Fintype V] (A : Matrix V V ℤ) (x : V) : ℕ := ∑ y, (A x y).natAbs

/-- A window of the search: the arrows of the known part, the remaining capacities and the
separated pairs. -/
structure State where
  /-- The number of vertices of the window. -/
  size : ℕ
  /-- The arrows of the known blocks and at the vertex `0`, opposite arrows not cancelled. -/
  arrows : ℕ → ℕ → ℕ
  /-- How much each vertex may be used by the blocks that are not yet known. -/
  capAt : ℕ → ℕ
  /-- Two vertices lie together in no unknown block. -/
  isApart : ℕ → ℕ → Bool

namespace State

/-- The recorded entry: the arrows one way less those the other way. -/
def entry (S : State) (i j : ℕ) : ℤ := (S.arrows i j : ℤ) - S.arrows j i

/-- The absolute value of an entry, in natural numbers. -/
def multiplicity (S : State) (i j : ℕ) : ℕ :=
  Nat.add (Nat.sub (S.arrows i j) (S.arrows j i)) (Nat.sub (S.arrows j i) (S.arrows i j))

/-- The entry at two vertices is not changed by the unknown blocks. -/
def fixedPair (S : State) (i j : ℕ) : Bool :=
  Nat.beq (S.capAt i) 0 || Nat.beq (S.capAt j) 0 || S.isApart i j

/-- The weight of the vertex `0` inside the window. -/
noncomputable def rowWeight (S : State) : ℕ := sumBelow S.size (S.multiplicity 0)

/-- The recorded entries are skew-symmetric. -/
theorem entry_swap (S : State) (i j : ℕ) : S.entry j i = -S.entry i j := by
  simp [entry]

/-- The multiplicity is the absolute value of the entry. -/
theorem natAbs_entry (S : State) (i j : ℕ) : (S.entry i j).natAbs = S.multiplicity i j := by
  simp only [entry, multiplicity, Nat.add_eq, Nat.sub_eq]
  omega

/-- The window that consists of the vertex `0` alone. -/
def start : State := ⟨1, fun _ _ => 0, fun _ => 0, fun _ _ => false⟩

end State

/-- The hypotheses of the search: a vertex `v` of weight `δ`, least in the whole class, of a
skew-symmetric matrix of bounded class without `E₆` and `X₆` that has no decomposition. -/
structure Critical {V : Type u} [Fintype V] [DecidableEq V] (δ : ℕ) (A : Matrix V V ℤ) (v : V) :
    Prop where
  skew : Skew A
  bounded : BoundedTwo A
  noE6 : ¬ Contains A (rep .E₆)
  noX6 : ¬ Contains A (rep .X₆)
  least : ∀ B, Reach A B → ∀ x, δ ≤ weight B x
  weight_eq : weight A v = δ
  notDecomposable : ¬ Decomposable A

/-- The vertex lies in the image of the window. -/
def InWindow {V : Type u} (φ : ℕ → V) (n : ℕ) (x : V) : Prop := ∃ i < n, φ i = x

/-- The matrix fits the window along `φ`, the unknown blocks being `L`. -/
structure Fits {V : Type u} [DecidableEq V] (S : State) (A : Matrix V V ℤ) (v : V)
    (φ : ℕ → V) (L : List (Block V)) : Prop where
  pos : 0 < S.size
  zero : φ 0 = v
  inj : ∀ i < S.size, ∀ j < S.size, φ i = φ j → i = j
  valid : ∀ b ∈ L, b.Valid
  avoid : ∀ b ∈ L, v ∉ b.vert
  deadEnd : ∀ b ∈ L, ∀ x, b.slots x = 2 → A v x ≠ 0
  slots_le : ∀ x, slotSum L x ≤ 2
  slots_window : ∀ i < S.size, slotSum L (φ i) ≤ S.capAt i
  inner : ∀ i < S.size, ∀ j < S.size, A (φ i) (φ j) = S.entry i j + blockSum L (φ i) (φ j)
  outer : ∀ x y, x ≠ v → y ≠ v → ¬ (InWindow φ S.size x ∧ InWindow φ S.size y) →
    A x y = blockSum L x y
  apart : ∀ i j, i < S.size → j < S.size → S.isApart i j = true →
    ∀ b ∈ L, ¬ (φ i ∈ b.vert ∧ φ j ∈ b.vert)

/-- No critical matrix fits the window. -/
def Excluded (δ : ℕ) (S : State) : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (A : Matrix V V ℤ) (v : V) (φ : ℕ → V)
    (L : List (Block V)), Critical δ A v → Fits S A v φ L → False

variable {V : Type u} [DecidableEq V]

/-- Blocks that use a vertex not at all do not contain it. -/
theorem not_mem_of_slotSum_eq_zero {L : List (Block V)} {x : V} (h : slotSum L x = 0) :
    ∀ b ∈ L, x ∉ b.vert := fun b hb hx => by
  have h1 := b.slots_pos hx
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun e : Block V => e.slots x) hb)
  simp only [slotSum] at h
  omega

namespace Fits

variable {S : State} {A : Matrix V V ℤ} {v : V} {φ : ℕ → V} {L : List (Block V)}

/-- A saturated vertex lies in no unknown block. -/
theorem not_mem (h : Fits S A v φ L) {i : ℕ} (hi : i < S.size) (hc : S.capAt i = 0) :
    ∀ b ∈ L, φ i ∉ b.vert :=
  not_mem_of_slotSum_eq_zero (by have := h.slots_window i hi; omega)

/-- Separated vertices receive nothing from the unknown blocks. -/
theorem blockSum_eq_zero_of_apart (h : Fits S A v φ L) {i j : ℕ} (hi' : i < S.size)
    (hj' : j < S.size) (hij : S.isApart i j = true) : blockSum L (φ i) (φ j) = 0 := by
  refine List.sum_eq_zero fun z hz => ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
  by_cases hi : φ i ∈ b.vert
  · exact b.entry_eq_zero_right (fun hj => h.apart _ _ hi' hj' hij b hb ⟨hi, hj⟩) _
  · exact b.entry_eq_zero_left hi _

/-- At a fixed pair the matrix has the recorded entry. -/
theorem entry_eq (h : Fits S A v φ L) {i j : ℕ} (hi : i < S.size) (hj : j < S.size)
    (hij : S.fixedPair i j = true) : A (φ i) (φ j) = S.entry i j := by
  rw [h.inner i hi j hj, add_eq_left]
  simp only [State.fixedPair, Bool.or_eq_true, natBeq_iff] at hij
  rcases hij with (hc | hc) | hp
  · exact blockSum_eq_zero_left (h.not_mem hi hc) _
  · exact blockSum_eq_zero_right (h.not_mem hj hc) _
  · exact h.blockSum_eq_zero_of_apart hi hj hp

/-- The row of the vertex of weight `δ` in the window is recorded. -/
theorem row_eq (h : Fits S A v φ L) {j : ℕ} (hj : j < S.size) : A v (φ j) = S.entry 0 j := by
  have h0 := h.inner 0 h.pos j hj
  rw [h.zero] at h0
  rw [h0, blockSum_eq_zero_left h.avoid, add_zero]

variable [Fintype V]

omit [Fintype V] in
/-- The image of the window, as a finite set, carries the recorded weight. -/
theorem sum_window (h : Fits S A v φ L) :
    ∑ y ∈ (Finset.range S.size).image φ, (A v y).natAbs = S.rowWeight := by
  rw [Finset.sum_image fun i hi j hj e =>
    h.inj i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) e]
  rw [Finset.sum_congr rfl fun j hj => by rw [h.row_eq (Finset.mem_range.1 hj)]]
  rw [State.rowWeight, sumBelow_eq]
  exact Finset.sum_congr rfl fun j _ => S.natAbs_entry 0 j

/-- The weight in the window and the entry at a vertex outside add up to at most the weight. -/
theorem rowWeight_add_le (h : Fits S A v φ L) {y : V} (hy : ¬ InWindow φ S.size y) :
    S.rowWeight + (A v y).natAbs ≤ weight A v := by
  have hn : y ∉ (Finset.range S.size).image φ := by
    simpa [InWindow] using hy
  rw [← h.sum_window, weight, add_comm, ← Finset.sum_insert (f := fun y => (A v y).natAbs) hn]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- A window of full weight holds all neighbours of the vertex. -/
theorem row_outside (h : Fits S A v φ L) {δ : ℕ} (hA : Critical δ A v) (hd : δ ≤ S.rowWeight)
    {y : V} (hy : ¬ InWindow φ S.size y) : A v y = 0 := by
  have := h.rowWeight_add_le hy
  rw [hA.weight_eq] at this
  omega

/-- A window that lacks weight misses a neighbour of the vertex. -/
theorem exists_outside (h : Fits S A v φ L) {δ : ℕ} (hA : Critical δ A v)
    (hd : S.rowWeight < δ) : ∃ y, ¬ InWindow φ S.size y ∧ A v y ≠ 0 := by
  by_contra hne
  simp only [not_exists, not_and, not_not] at hne
  have : weight A v = S.rowWeight := by
    rw [← h.sum_window]
    refine (Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_).symm
    rw [hne y ?_, Int.natAbs_zero]
    simpa [InWindow] using hy
  rw [hA.weight_eq] at this
  omega

end Fits

end Cluster.Quiv
