/-
Tests for feeds with frozen indices.
-/
import Canon.Cluster.CoordinateSeed
import Canon.Cluster.Feed
import Canon.Cluster.FeedTransformation
import Canon.Cluster.FrozenFeed
import Canon.Cluster.Seed
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Tests for `Cluster.FrozenFeed`

* A triangle of the `A₂` quiver with two frozen indices and a nonzero entry between them.
* A feed without frozen index, and one with every index frozen.
* Forgetting the frozen indices gives a feed on the others.
* The feeds of a triangulated pentagon for `m = 2` and `m = 3`, and the feed of type `B₂` with a
  frozen index.
* The feed of a `m`-triangulated triangle for every `m`: it is frozen at the indices on the sides,
  and two indices on one side are not joined.
* Feeds with frozen indices are exactly the seeds with a rational symmetriser, are closed under
  mutation at the indices that are not frozen, and every seed in coordinate form agrees with one
  of them outside the pairs of frozen indices.
* Feeds with frozen indices are the seeds in coordinate form with integral exchange function, and
  those with integer multipliers are the feeds of Fock and Goncharov with a set of indices; one
  common factor makes the multipliers of any of them integers.
-/

namespace Cluster.FrozenFeedTests

/-- Example: a single triangle with two sides frozen has a nonzero entry between the frozen
sides. -/
theorem exists_frozen_triangle :
    ∃ f : FrozenFeed (Fin 3), f.frozen = {1, 2} ∧ f.ε = !![0, 1, -1; -1, 0, 1; 1, -1, 0] ∧
      (∀ i, f.d i = 1) ∧ f.ε 1 2 ≠ 0 := by
  refine ⟨⟨⟨!![0, 1, -1; -1, 0, 1; 1, -1, 0], fun _ => 1, fun _ => one_pos, ?_⟩, {1, 2}⟩,
    rfl, rfl, fun _ => rfl, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp
  · simp

/-- Example: the feed of type `B₂` with its long index frozen. -/
theorem exists_frozen_b2 :
    ∃ f : FrozenFeed (Fin 2), f.frozen = {1} ∧ f.ε = !![0, 2; -1, 0] ∧ f.d = ![1, 2] :=
  ⟨⟨⟨!![0, 2; -1, 0], ![1, 2], fun i => by fin_cases i <;> norm_num,
    fun i j => by fin_cases i <;> fin_cases j <;> norm_num⟩, {1}⟩, rfl, rfl, rfl⟩

/-- The arrows of the pentagon triangulated by two diagonals at one corner, with each triangle
`3`-triangulated.  The indices `0, …, 9` are on the sides, two on each, in cyclic order; `10, …, 13`
on the diagonals; `14, 15, 16` inside the triangles. -/
def pentagonArrows : List (Fin 17 × Fin 17) :=
  [(0, 10), (1, 14), (14, 0), (2, 1), (10, 14), (14, 11), (14, 2), (3, 14), (11, 3),
   (10, 12), (11, 15), (15, 10), (4, 11), (12, 15), (15, 13), (15, 4), (5, 15), (13, 5),
   (12, 9), (13, 16), (16, 12), (6, 13), (9, 16), (16, 8), (16, 6), (7, 16), (8, 7)]

/-- Example: the feed of the pentagon for `m = 3`: seventeen indices, the ten on the sides
frozen, seven not; the two indices at a corner are frozen and joined; the index inside a triangle
has six neighbours and one on a diagonal four. -/
theorem exists_frozen_pentagon :
    ∃ f : FrozenFeed (Fin 17), f.frozen = {i | i.val < 10} ∧ (∀ i, f.d i = 1) ∧
      (∀ i j, f.ε i j =
        (pentagonArrows.count (i, j) : ℤ) - (pentagonArrows.count (j, i) : ℤ)) ∧
      f.frozenᶜ.ncard = 7 ∧ f.ε 2 1 = 1 ∧
      ∑ j, |f.ε 14 j| = 6 ∧ ∑ j, |f.ε 10 j| = 4 := by
  refine ⟨⟨⟨Matrix.of fun i j => (pentagonArrows.count (i, j) : ℤ) - pentagonArrows.count (j, i),
    fun _ => 1, fun _ => one_pos, fun i j => by simp⟩, {i | i.val < 10}⟩,
    rfl, fun _ => rfl, fun _ _ => rfl, ?_, by decide, by decide, by decide⟩
  rw [Set.ncard_eq_toFinset_card']
  decide

/-- Property: every feed is a feed without frozen index. -/
theorem exists_frozen_empty {I : Type} [Finite I] (g : RationalFeed I) :
    ∃ f : FrozenFeed I, f.toRationalFeed = g ∧ f.frozen = ∅ :=
  ⟨⟨g, ∅⟩, rfl, rfl⟩

/-- Degenerate case: every index may be frozen, as for a single triangle of a disc. -/
theorem exists_frozen_univ {I : Type} [Finite I] (g : RationalFeed I) :
    ∃ f : FrozenFeed I, f.toRationalFeed = g ∧ f.frozen = Set.univ :=
  ⟨⟨g, Set.univ⟩, rfl, rfl⟩

/-- Non-example: no feed with frozen indices has an entry `1` on the diagonal, frozen or not. -/
theorem not_diag_one {I : Type*} [Finite I] (f : FrozenFeed I) (i : I) : f.ε i i ≠ 1 := by
  intro h
  have h' := f.skew i i
  rw [h] at h'
  have := f.d_pos i
  field_simp at h'
  norm_num at h'

/-- Property: restricted to the indices that are not frozen it is a feed. -/
theorem exists_restrict {I : Type*} [Finite I] (f : FrozenFeed I) :
    ∃ g : RationalFeed {i // i ∉ f.frozen},
      (∀ i j, g.ε i j = f.ε i j) ∧ ∀ i, g.d i = f.d i :=
  ⟨⟨f.ε.submatrix (·.1) (·.1), fun i => f.d i.1, fun i => f.d_pos i.1,
    fun i j => f.skew i.1 j.1⟩, fun _ _ => rfl, fun _ => rfl⟩

/-- The matrix of the pentagon `ABCDE` cut along `AC` and `AD`, in the order `AC, AD, AB, BC, CD,
DE, EA`: each triangle gives `-1` from a side to the next one counterclockwise. -/
def pentagonMatrix : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, 1, -1, 1, -1, 0, 0; -1, 0, 0, 0, 1, -1, 1; 1, 0, 0, -1, 0, 0, 0; -1, 0, 1, 0, 0, 0, 0;
    1, -1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, -1; 0, -1, 0, 0, 0, 1, 0]

/-- Example: the pentagon for `m = 2`.  The two diagonals are the indices that are not frozen and
carry the quiver `A₂`; the sides are frozen. -/
theorem exists_frozen_pentagon_two :
    ∃ f : FrozenFeed (Fin 7), f.ε = pentagonMatrix ∧ (∀ i, f.d i = 1) ∧
      (∀ i, i ∉ f.frozen ↔ i = 0 ∨ i = 1) ∧ f.ε 0 1 = 1 ∧ f.ε 1 0 = -1 ∧ f.ε 2 3 = -1 := by
  refine ⟨⟨⟨pentagonMatrix, fun _ => 1, fun _ => one_pos, ?_⟩, {i | i ≠ 0 ∧ i ≠ 1}⟩,
    rfl, fun _ => rfl, fun i => ?_, rfl, rfl, rfl⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [pentagonMatrix]
  · simp only [Set.mem_ofPred_eq]
    tauto

/-- Non-example: a symmetric nonzero pair of entries has no positive multipliers, whether the
two indices are frozen or not. -/
theorem not_symmetric_pair {I : Type*} [Finite I] (f : FrozenFeed I) (i j : I) :
    ¬ (f.ε i j = 1 ∧ f.ε j i = 1) := by
  rintro ⟨h, h'⟩
  have hs := f.skew i j
  rw [h, h'] at hs
  have hi := f.d_pos i
  have hj := f.d_pos j
  field_simp at hs
  exact ((neg_neg_of_pos hj).trans hi).ne' hs

/-- Give-back: the quadruples with positive integers as multipliers are the feeds of Fock and
Goncharov together with a subset of the indices. -/
theorem integralMultipliers_eq_feeds {I : Type*} [Finite I] :
    ∃ Φ : Feed I × Set I → FrozenFeed I, Function.Injective Φ ∧
      (∀ g F, (Φ (g, F)).ε = g.ε ∧ (∀ i, (Φ (g, F)).d i = g.d i) ∧ (Φ (g, F)).frozen = F) ∧
      ∀ f : FrozenFeed I, (∀ i, ∃ n : ℕ, f.d i = n) → ∃ p, Φ p = f := by
  refine ⟨fun p => ⟨⟨p.1.ε, fun i => p.1.d i, fun i => by exact_mod_cast p.1.d_pos i, p.1.skew⟩,
    p.2⟩, ?_, fun g F => ⟨rfl, fun _ => rfl, rfl⟩, fun f hf => ?_⟩
  · rintro ⟨⟨ε, d, hd, hs⟩, F⟩ ⟨⟨ε', d', hd', hs'⟩, F'⟩ h
    simp only [FrozenFeed.mk.injEq, RationalFeed.mk.injEq] at h
    obtain ⟨⟨rfl, h⟩, rfl⟩ := h
    obtain rfl : d = d' := funext fun i => by exact_mod_cast congrFun h i
    rfl
  · choose n hn using hf
    refine ⟨(⟨f.ε, n, fun i => by exact_mod_cast (hn i ▸ f.d_pos i), fun i j => ?_⟩, f.frozen), ?_⟩
    · simpa [← hn] using f.skew i j
    · ext <;> simp [hn]

/-- Property: one positive integer clears all denominators of the multipliers, giving a feed with
positive integer multipliers, the same matrix and the same frozen indices. -/
theorem exists_integer_multipliers {ι : Type*} [Finite ι] (f : Cluster.FrozenFeed ι) :
    ∃ (N : ℕ) (g : Cluster.Feed ι), 0 < N ∧ g.ε = f.ε ∧ ∀ i, (g.d i : ℚ) = N * f.d i := by
  have := Fintype.ofFinite ι
  let N : ℕ := ∏ j, (f.d j).den
  have hN : 0 < N := Finset.prod_pos fun j _ => (f.d j).den_pos
  have h : ∀ i, ∃ n : ℕ, (n : ℚ) = N * f.d i := fun i => by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun j => (f.d j).den) (Finset.mem_univ i)
    have h0 : 0 < (f.d i).num := Rat.num_pos.2 (f.d_pos i)
    refine ⟨c * (f.d i).num.natAbs, ?_⟩
    have h1 : ((f.d i).num.natAbs : ℚ) = (f.d i).num := by
      rw [Nat.cast_natAbs, abs_of_pos h0]
    change _ = ((N : ℕ) : ℚ) * _
    rw [show N = (f.d i).den * c from hc]
    push_cast
    rw [h1, ← Rat.mul_den_eq_num]
    ring
  choose n hn using h
  refine ⟨N, ⟨f.ε, n, fun i => ?_, fun i j => ?_⟩, hN, rfl, hn⟩
  · have : (0 : ℚ) < n i := by
      rw [hn i]; exact mul_pos (by exact_mod_cast hN) (f.d_pos i)
    exact_mod_cast this
  · rw [hn i, hn j, mul_comm, ← div_div, mul_comm, ← div_div, ← neg_div, f.skew i j]

/-- Link: a feed with frozen indices is the same as a seed in coordinate form with integral
exchange function. -/
theorem frozenFeed_bijOn_integral_seeds {ι : Type*} [Finite ι] :
    ∃ Φ : Cluster.FrozenFeed ι → Cluster.CoordinateSeed ι, Function.Injective Φ ∧
      (∀ f, (Φ f).frozen = f.frozen ∧ (Φ f).d = f.d ∧ ∀ i j, (Φ f).ε i j = f.ε i j) ∧
      ∀ s : Cluster.CoordinateSeed ι, (∀ i j, ∃ n : ℤ, s.ε i j = n) → ∃ f, Φ f = s := by
  refine ⟨fun f => ⟨f.frozen, fun i j => f.ε i j, f.d, fun i j _ => ⟨f.ε i j, rfl⟩, f.d_pos,
    f.skew⟩, fun f g hfg => ?_, fun f => ⟨rfl, rfl, fun _ _ => rfl⟩, fun s hs => ?_⟩
  · simp only [Cluster.CoordinateSeed.mk.injEq] at hfg
    obtain ⟨hF, hε, hd⟩ := hfg
    exact Cluster.FrozenFeed.ext
      (Matrix.ext fun i j => Int.cast_injective (α := ℚ) (congrFun (congrFun hε i) j)) hd hF
  · choose n hn using hs
    refine ⟨⟨⟨Matrix.of n, s.d, s.d_pos, fun i j => ?_⟩, s.frozen⟩, ?_⟩
    · simpa [← hn] using s.skew i j
    · ext <;> simp [hn]

/-- Give-back: the feeds with frozen indices are the seeds `(I, J, ε, d)` with an integral cluster
function and a rational symmetriser, `J` being the indices that are not frozen. -/
theorem frozenFeed_equiv_seed {ι : Type*} [Finite ι] :
    ∃ e : FrozenFeed ι ≃ Seed ι,
      ∀ f, (e f).J = f.frozenᶜ ∧ (e f).ε = f.ε ∧ (e f).d = f.d := by
  refine ⟨⟨fun f => ⟨f.frozenᶜ, f.ε, f.d, f.d_pos, fun i j => ?_⟩,
    fun s => ⟨⟨s.ε, s.d, s.d_pos, fun i j => ?_⟩, s.Jᶜ⟩, fun f => ?_, fun s => ?_⟩,
    fun _ => ⟨rfl, rfl, rfl⟩⟩
  · have hi := (f.d_pos i).ne'
    have hj := (f.d_pos j).ne'
    have h := f.skew i j
    field_simp at h
    linear_combination h
  · have hi := (s.d_pos i).ne'
    have hj := (s.d_pos j).ne'
    have h := s.skew i j
    field_simp
    linear_combination h
  · simp
  · simp

/-- Property: mutation keeps integrality at all pairs, so gives a feed with the same frozen
indices. -/
theorem exists_mutated {ι : Type*} [Finite ι] (f : FrozenFeed ι) (k : ι) :
    ∃ g : FrozenFeed ι, g.frozen = f.frozen ∧
      g.toRationalFeed = RationalFeed.ClusterTransformation.mutation f.toRationalFeed k :=
  ⟨⟨RationalFeed.ClusterTransformation.mutation f.toRationalFeed k, f.frozen⟩, rfl, rfl⟩

/-- Value: mutation at the middle of `1 → 0 → 2`, whose ends are frozen, joins the two frozen
indices by the integer `1`. -/
theorem exists_mutated_path :
    ∃ f g : FrozenFeed (Fin 3), f.frozen = {1, 2} ∧ g.frozen = {1, 2} ∧
      f.ε = !![0, -1, 1; 1, 0, 0; -1, 0, 0] ∧
      g.toRationalFeed = RationalFeed.ClusterTransformation.mutation f.toRationalFeed 0 ∧
      g.ε 1 2 = 1 := by
  let h : RationalFeed (Fin 3) := ⟨!![0, -1, 1; 1, 0, 0; -1, 0, 0], fun _ => 1, fun _ => one_pos,
    fun i j => by fin_cases i <;> fin_cases j <;> simp⟩
  refine ⟨⟨h, {1, 2}⟩, ⟨RationalFeed.ClusterTransformation.mutation h 0, {1, 2}⟩,
    rfl, rfl, rfl, rfl, ?_⟩
  simp [h, RationalFeed.ClusterTransformation.mutation,
    RationalFeed.ClusterTransformation.mutationMatrix]

/-- Link: a seed in coordinate form, which may have fractions at pairs of frozen indices, agrees
at all other pairs with a feed with the same frozen indices and multipliers. -/
theorem exists_agreeing_off_frozen {ι : Type*} [Finite ι] (s : CoordinateSeed ι) :
    ∃ f : FrozenFeed ι, f.frozen = s.frozen ∧ f.d = s.d ∧
      ∀ i j, ¬ (i ∈ s.frozen ∧ j ∈ s.frozen) → (f.ε i j : ℚ) = s.ε i j := by
  classical
  choose n hn using s.integral
  let ε : Matrix ι ι ℤ := Matrix.of fun i j =>
    if h : i ∈ s.frozen ∧ j ∈ s.frozen then 0 else n i j h
  have hε : ∀ i j, ¬ (i ∈ s.frozen ∧ j ∈ s.frozen) → (ε i j : ℚ) = s.ε i j := fun i j h => by
    simp [ε, dif_neg h, ← hn i j h]
  refine ⟨⟨⟨ε, s.d, s.d_pos, fun i j => ?_⟩, s.frozen⟩, rfl, rfl, hε⟩
  by_cases h : i ∈ s.frozen ∧ j ∈ s.frozen
  · simp [ε, h.1, h.2]
  · rw [hε i j h, hε j i fun h' => h ⟨h'.2, h'.1⟩]
    exact s.skew i j

/-- The vertices of the `m`-triangulation of a triangle other than its three corners, as the
triples `(x, y, z)` with `x + y + z = m`. -/
abbrev TriangleVertex (m : ℕ) :=
  {p : Fin 3 → Fin (m + 1) //
    (p 0 : ℕ) + (p 1 : ℕ) + (p 2 : ℕ) = m ∧ ∀ a, (p a : ℕ) < m}

/-- The oriented internal edges of the `m`-triangulated triangle: one step parallel to a side,
in the sense of the boundary, at positive distance from that side. -/
abbrev IsArrow {m : ℕ} (p q : TriangleVertex m) : Prop :=
  ∃ a : Fin 3, (q.1 a : ℕ) + 1 = p.1 a ∧ (q.1 (a + 1) : ℕ) = p.1 (a + 1) + 1 ∧
    (q.1 (a + 2) : ℕ) = p.1 (a + 2) ∧ 0 < (p.1 (a + 2) : ℕ)

/-- Example: for every `m` the `m`-triangulated triangle gives a feed, frozen at the vertices on
the sides, whose entry counts the edges from the first vertex to the second less those back.  It
is integral everywhere and vanishes at two vertices on one side. -/
theorem exists_frozen_mTriangle (m : ℕ) :
    ∃ f : FrozenFeed (TriangleVertex m), f.frozen = {p | ∃ a, (p.1 a : ℕ) = 0} ∧
      (∀ i, f.d i = 1) ∧
      (∀ p q, f.ε p q = (if IsArrow p q then 1 else 0) - if IsArrow q p then 1 else 0) ∧
      ∀ p q (a : Fin 3), (p.1 a : ℕ) = 0 → (q.1 a : ℕ) = 0 → f.ε p q = 0 := by
  refine ⟨⟨⟨Matrix.of fun p q => (if IsArrow p q then 1 else 0) - if IsArrow q p then 1 else 0,
    fun _ => 1, fun _ => one_pos, fun p q => ?_⟩, {p | ∃ a, (p.1 a : ℕ) = 0}⟩,
    rfl, fun _ => rfl, fun _ _ => rfl, fun p q a hp hq => ?_⟩
  · simp only [Matrix.of_apply, div_one]
    push_cast
    ring
  · have key : ∀ p q : TriangleVertex m, (p.1 a : ℕ) = 0 → (q.1 a : ℕ) = 0 → ¬ IsArrow p q := by
      rintro p q hp hq ⟨b, h1, h2, h3, h4⟩
      fin_cases a <;> fin_cases b <;> simp at h1 h2 h3 h4 hp hq <;> omega
    simp [key p q hp hq, key q p hq hp]

/-- Value: for `m = 3` the vertex inside the triangle is not frozen and is joined to the six
others; two vertices at a corner are joined and frozen. -/
theorem mTriangle_three_values {f : FrozenFeed (TriangleVertex 3)}
    (hf : ∀ p q, f.ε p q = (if IsArrow p q then 1 else 0) - if IsArrow q p then 1 else 0) :
    ∑ q, |f.ε ⟨![1, 1, 1], by decide⟩ q| = 6 ∧
      f.ε ⟨![2, 0, 1], by decide⟩ ⟨![2, 1, 0], by decide⟩ ≠ 0 ∧
      f.ε ⟨![2, 1, 0], by decide⟩ ⟨![1, 2, 0], by decide⟩ = 0 := by
  simp only [hf]
  decide

end Cluster.FrozenFeedTests
