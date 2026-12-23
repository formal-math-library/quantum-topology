import Canon.Geometry.Manifold.Bordism.Interval
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the spaces of ordered closed intervals

* `OrderedIntervals k` consists of the tuples `[a_0, b_0] ≤ ⋯ ≤ [a_k, b_k]` with `a_j < b_j`
  whose left and right end points increase weakly from each index to the next; the pair
  `[0, 1] ≤ [2, 3]` and the repeated pair `[0, 1] ≤ [0, 1]` are elements, a degenerate interval,
  a decreasing pair and a nested pair are not.
* `reindex g` selects the intervals `I_{g(0)} ≤ ⋯ ≤ I_{g(m)}`; it is functorial, and on the
  topological levels faces delete an interval, degeneracies repeat one, the levels are path
  connected, and a triple is the same as two pairs with a common interval (the Segal condition
  at level `2`).
* `box x` is the interval from `a_0` to `b_k`, the smallest one containing every `I_j`; and
  `boxSet x` is the open box that the boxes in the several directions span.
* The simplices of `intervalBundles` are the smooth families of such tuples over the extended
  simplices: every value of a simplex is an element of `OrderedIntervals k`, the `0`-simplices
  are its points, constant families and the family `[0, 1 + s²]` are simplices, and families
  through a degenerate or a nested tuple and the continuous family `[0, 1 + |s|]` are not;
  faces delete an interval at every point.
* `intervalSpaces` is the simplicial space that these levels form: a map of `Δ` reindexes the
  intervals of a family at every point, by `reindex` on the values; faces delete an interval
  and degeneracies repeat one; the `0`-simplices of a level are the tuples of ordered
  intervals, the family `[0, 1 + |s|]` is no simplex, and two families of pairs with a common
  family of intervals are the outer faces of exactly one family of triples.
-/

namespace Bordism

namespace IntervalSanity

open CategoryTheory Opposite Set
open scoped Manifold ContDiff

variable {k m : ℕ}

/-! ### Tuples of ordered intervals -/

/-- A tuple of pairs of real numbers is a tuple of ordered closed intervals exactly when every
left end point lies strictly below its right end point and, from each index to the next, the
left end points and the right end points increase weakly. -/
theorem exists_orderedIntervals_iff (y : Fin (k + 1) → ℝ × ℝ) :
    (∃ x : OrderedIntervals k, x.1 = y) ↔
      (∀ j, (y j).1 < (y j).2) ∧
        ∀ j : Fin k, (y j.castSucc).1 ≤ (y j.succ).1 ∧ (y j.castSucc).2 ≤ (y j.succ).2 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.2.1, fun j => ⟨Fin.monotone_iff_le_succ.1 x.2.2.1 j,
      Fin.monotone_iff_le_succ.1 x.2.2.2 j⟩⟩
  · rintro ⟨h, h'⟩
    exact ⟨⟨y, h, Fin.monotone_iff_le_succ.2 fun j => (h' j).1,
      Fin.monotone_iff_le_succ.2 fun j => (h' j).2⟩, rfl⟩

/-- In a tuple of ordered intervals, `I_i ≤ I_j` for all `i ≤ j`: the left and the right end
points increase weakly with the index. -/
theorem orderedIntervals_le (x : OrderedIntervals k) {i j : Fin (k + 1)} (h : i ≤ j) :
    (x.1 i).1 ≤ (x.1 j).1 ∧ (x.1 i).2 ≤ (x.1 j).2 :=
  ⟨x.2.2.1 h, x.2.2.2 h⟩

/-- The pair `[0, 1] ≤ [2, 3]` is a pair of ordered intervals. -/
theorem exists_orderedIntervals_pair : ∃ x : OrderedIntervals 1, x.1 = ![(0, 1), (2, 3)] := by
  refine (exists_orderedIntervals_iff _).2 ⟨fun j => ?_, fun j => ?_⟩
  · fin_cases j
    · exact show (0 : ℝ) < 1 by norm_num
    · exact show (2 : ℝ) < 3 by norm_num
  · fin_cases j
    exact ⟨show (0 : ℝ) ≤ 2 by norm_num, show (1 : ℝ) ≤ 3 by norm_num⟩

/-- An interval may be repeated: `[0, 1] ≤ [0, 1]` is a pair of ordered intervals. -/
theorem exists_orderedIntervals_repeated :
    ∃ x : OrderedIntervals 1, x.1 = ![(0, 1), (0, 1)] := by
  refine (exists_orderedIntervals_iff _).2 ⟨fun j => ?_, fun j => ?_⟩
  · fin_cases j
    · exact show (0 : ℝ) < 1 by norm_num
    · exact show (0 : ℝ) < 1 by norm_num
  · fin_cases j
    exact ⟨le_refl (0 : ℝ), le_refl (1 : ℝ)⟩

/-- Overlapping intervals are allowed: `[0, 2] ≤ [1, 3]` is a pair of ordered intervals. -/
theorem exists_orderedIntervals_overlapping :
    ∃ x : OrderedIntervals 1, x.1 = ![(0, 2), (1, 3)] := by
  refine (exists_orderedIntervals_iff _).2 ⟨fun j => ?_, fun j => ?_⟩
  · fin_cases j
    · exact show (0 : ℝ) < 2 by norm_num
    · exact show (1 : ℝ) < 3 by norm_num
  · fin_cases j
    exact ⟨show (0 : ℝ) ≤ 1 by norm_num, show (2 : ℝ) ≤ 3 by norm_num⟩

/-- The intervals have non-empty interior: the degenerate interval `[1, 1]` is no element of
the level `0`. -/
theorem not_exists_orderedIntervals_degenerate :
    ¬ ∃ x : OrderedIntervals 0, x.1 = ![(1, 1)] := by
  rintro ⟨x, hx⟩
  have h := x.2.1 0
  rw [hx] at h
  exact lt_irrefl (1 : ℝ) h

/-- The order matters: `[2, 3]` followed by `[0, 1]` is no pair of ordered intervals. -/
theorem not_exists_orderedIntervals_decreasing :
    ¬ ∃ x : OrderedIntervals 1, x.1 = ![(2, 3), (0, 1)] := by
  rintro ⟨x, hx⟩
  have h := (orderedIntervals_le x (show (0 : Fin 2) ≤ 1 by decide)).1
  rw [hx] at h
  exact absurd h (by norm_num)

/-- The right end points increase too: the nested pair `[0, 3]`, `[1, 2]` is no pair of ordered
intervals. -/
theorem not_exists_orderedIntervals_nested :
    ¬ ∃ x : OrderedIntervals 1, x.1 = ![(0, 3), (1, 2)] := by
  rintro ⟨x, hx⟩
  have h := (orderedIntervals_le x (show (0 : Fin 2) ≤ 1 by decide)).2
  rw [hx] at h
  exact absurd h (by norm_num)

/-- The end points are continuous functions on the space of tuples, which carries the topology
of a subspace of the space of all tuples of pairs of real numbers. -/
theorem isEmbedding_orderedIntervals :
    Topology.IsEmbedding (Subtype.val : OrderedIntervals k → Fin (k + 1) → ℝ × ℝ) :=
  Topology.IsEmbedding.subtypeVal

/-- The level `0` is the open half plane of the pairs `a < b`. -/
theorem range_orderedIntervals_zero :
    range (fun x : OrderedIntervals 0 => x.1 0) = {p : ℝ × ℝ | p.1 < p.2} := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact x.2.1 0
  · intro hp
    exact ⟨⟨fun _ => p, fun _ => hp, monotone_const, monotone_const⟩, rfl⟩

/-! ### Selecting intervals -/

/-- The `j`-th interval of the reindexed tuple is the interval with index `g j`. -/
theorem reindex_apply (g : Fin (m + 1) →o Fin (k + 1)) (x : OrderedIntervals k)
    (j : Fin (m + 1)) : (OrderedIntervals.reindex g x).1 j = x.1 (g j) :=
  rfl

/-- Reindexing along the identity does nothing. -/
theorem reindex_id (x : OrderedIntervals k) : OrderedIntervals.reindex OrderHom.id x = x :=
  rfl

/-- Reindexing along a composite is reindexing twice, in the opposite order. -/
theorem reindex_comp {n : ℕ} (g : Fin (m + 1) →o Fin (k + 1)) (h : Fin (n + 1) →o Fin (m + 1))
    (x : OrderedIntervals k) :
    OrderedIntervals.reindex (g.comp h) x =
      OrderedIntervals.reindex h (OrderedIntervals.reindex g x) :=
  rfl

/-- The two single intervals of the pair `[0, 1] ≤ [2, 3]`, and the triple in which its first
interval is repeated. -/
theorem reindex_pair (x : OrderedIntervals 1) (hx : x.1 = ![(0, 1), (2, 3)]) :
    (OrderedIntervals.reindex (OrderHom.const (Fin 1) (0 : Fin 2)) x).1 = ![(0, 1)] ∧
      (OrderedIntervals.reindex (OrderHom.const (Fin 1) (1 : Fin 2)) x).1 = ![(2, 3)] ∧
      (OrderedIntervals.reindex ⟨Fin.predAbove (0 : Fin 2), Fin.predAbove_right_monotone 0⟩ x).1 =
        ![(0, 1), (0, 1), (2, 3)] := by
  refine ⟨funext fun j => ?_, funext fun j => ?_, funext fun j => ?_⟩
  · fin_cases j
    exact congrFun hx 0
  · fin_cases j
    exact congrFun hx 1
  · fin_cases j
    · exact congrFun hx 0
    · exact congrFun hx 0
    · exact congrFun hx 1

/-! ### The box of a tuple -/

/-- The box of the pair `[0, 1] ≤ [2, 3]` is the interval `[0, 3]`. -/
theorem box_pair (x : OrderedIntervals 1) (hx : x.1 = ![(0, 1), (2, 3)]) :
    x.box.1 = ![(0, 3)] := by
  funext j
  fin_cases j
  change ((x.1 0).1, (x.1 1).2) = ((0 : ℝ), (3 : ℝ))
  rw [hx]
  rfl

/-- The box of a single interval is that interval. -/
theorem box_level_zero (x : OrderedIntervals 0) : x.box = x := by
  refine Subtype.ext (funext fun j => ?_)
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  rfl

/-- Every interval of the tuple lies in the box, and the box is the smallest interval with this
property. -/
theorem box_le_iff (x : OrderedIntervals k) (c d : ℝ) :
    (c ≤ (x.box.1 0).1 ∧ (x.box.1 0).2 ≤ d) ↔ ∀ j, c ≤ (x.1 j).1 ∧ (x.1 j).2 ≤ d := by
  constructor
  · exact fun h j => ⟨h.1.trans (x.2.2.1 (Fin.zero_le j)), (x.2.2.2 (Fin.le_last j)).trans h.2⟩
  · exact fun h => ⟨(h 0).1, (h (Fin.last k)).2⟩

/-- Selecting intervals that include the first and the last one does not change the box. -/
theorem box_reindex (g : Fin (m + 1) →o Fin (k + 1)) (h0 : g 0 = 0)
    (hm : g (Fin.last m) = Fin.last k) (x : OrderedIntervals k) :
    (OrderedIntervals.reindex g x).box = x.box := by
  refine Subtype.ext (funext fun j => ?_)
  change ((x.1 (g 0)).1, (x.1 (g (Fin.last m))).2) = ((x.1 0).1, (x.1 (Fin.last k)).2)
  rw [h0, hm]

/-! ### The simplicial space of ordered intervals -/

/-- The set of tuples of ordered intervals is a convex subset of the space of all tuples of
pairs of real numbers. -/
theorem convex_range_orderedIntervals (k : ℕ) :
    Convex ℝ {y : Fin (k + 1) → ℝ × ℝ | (∀ j, (y j).1 < (y j).2) ∧
      Monotone (fun j => (y j).1) ∧ Monotone (fun j => (y j).2)} := by
  rw [convex_iff_forall_pos]
  intro y hy z hz a b ha hb _
  refine ⟨fun j => ?_, fun i j h => ?_, fun i j h => ?_⟩
  · exact add_lt_add (mul_lt_mul_of_pos_left (hy.1 j) ha) (mul_lt_mul_of_pos_left (hz.1 j) hb)
  · exact add_le_add (mul_le_mul_of_nonneg_left (hy.2.1 h) ha.le)
      (mul_le_mul_of_nonneg_left (hz.2.1 h) hb.le)
  · exact add_le_add (mul_le_mul_of_nonneg_left (hy.2.2 h) ha.le)
      (mul_le_mul_of_nonneg_left (hz.2.2 h) hb.le)

open Simplicial

/-! ### The topological levels and their reindexing maps -/

/-- A map `g : [m] → [k]` of `Δ` acts on the topological levels by the reindexing map of `g`. -/
theorem intervalLevels_map_eq_reindex (g : ⦋m⦌ ⟶ ⦋k⦌) (x : OrderedIntervals k) :
    (intervalLevels.map g.op) x = OrderedIntervals.reindex g.toOrderHom x :=
  rfl

/-- The `i`-th face deletes the `i`-th interval. -/
theorem intervalLevels_δ_apply (i : Fin (k + 2)) (x : OrderedIntervals (k + 1))
    (j : Fin (k + 1)) : ((intervalLevels.δ i) x).1 j = x.1 (i.succAbove j) :=
  rfl

/-- The `i`-th degeneracy repeats the `i`-th interval. -/
theorem intervalLevels_σ_apply (i : Fin (k + 1)) (x : OrderedIntervals k)
    (j : Fin (k + 2)) : ((intervalLevels.σ i) x).1 j = x.1 (i.predAbove j) :=
  rfl

/-- The faces of the pair `[0, 1] ≤ [2, 3]`: the face `d_0` is `[2, 3]` and the face `d_1` is
`[0, 1]`. -/
theorem intervalLevels_δ_pair (x : OrderedIntervals 1) (hx : x.1 = ![(0, 1), (2, 3)]) :
    ((intervalLevels.δ 0) x).1 = ![(2, 3)] ∧ ((intervalLevels.δ 1) x).1 = ![(0, 1)] := by
  refine ⟨funext fun j => ?_, funext fun j => ?_⟩
  · fin_cases j
    exact congrFun hx 1
  · fin_cases j
    exact congrFun hx 0

/-- The Segal condition at the level `2`: two pairs `I_0 ≤ I_1` and `I_1 ≤ I_2` with a common
interval are the two outer faces of exactly one triple `I_0 ≤ I_1 ≤ I_2`. -/
theorem existsUnique_intervalLevels_δ (y z : OrderedIntervals 1) (h : y.1 1 = z.1 0) :
    ∃! x : OrderedIntervals 2, (intervalLevels.δ 2) x = y ∧ (intervalLevels.δ 0) x = z := by
  have hy0 := y.2.1 0
  have hy1 := y.2.1 1
  have hz1 := z.2.1 1
  have hya : (y.1 0).1 ≤ (y.1 1).1 := y.2.2.1 (show (0 : Fin 2) ≤ 1 by decide)
  have hyb : (y.1 0).2 ≤ (y.1 1).2 := y.2.2.2 (show (0 : Fin 2) ≤ 1 by decide)
  have hza : (z.1 0).1 ≤ (z.1 1).1 := z.2.2.1 (show (0 : Fin 2) ≤ 1 by decide)
  have hzb : (z.1 0).2 ≤ (z.1 1).2 := z.2.2.2 (show (0 : Fin 2) ≤ 1 by decide)
  rw [← h] at hza hzb
  refine ⟨⟨![y.1 0, y.1 1, z.1 1], fun j => ?_, Fin.monotone_iff_le_succ.2 fun j => ?_,
    Fin.monotone_iff_le_succ.2 fun j => ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · fin_cases j
    · exact hy0
    · exact hy1
    · exact hz1
  · fin_cases j
    · exact hya
    · exact hza
  · fin_cases j
    · exact hyb
    · exact hzb
  · refine Subtype.ext (funext fun j => ?_)
    fin_cases j
    · rfl
    · rfl
  · refine Subtype.ext (funext fun j => ?_)
    fin_cases j
    · exact h
    · rfl
  · rintro x ⟨rfl, rfl⟩
    refine Subtype.ext (funext fun j => ?_)
    fin_cases j
    · rfl
    · rfl
    · rfl

/-- Every topological level is path connected. -/
theorem pathConnectedSpace_orderedIntervals (k : ℕ) :
    PathConnectedSpace (OrderedIntervals k) := by
  obtain ⟨x, -⟩ := (exists_orderedIntervals_iff (k := k) fun j => ((j : ℝ), (j : ℝ) + 1)).2
    ⟨fun j => by simp, fun j => by simp⟩
  exact isPathConnected_iff_pathConnectedSpace.1
    ((convex_range_orderedIntervals k).isPathConnected ⟨x.1, x.2⟩)

/-! ### Smooth families of ordered intervals -/

/-- Every value of a simplex of the level `k` is a tuple of ordered intervals: an `l`-simplex is
a family of elements of `OrderedIntervals k` over the extended `l`-simplex, here in its affine
coordinates. -/
theorem exists_orderedIntervals_eq_intervalBundles {l : ℕ}
    (f : (intervalBundles.obj (op ⦋k⦌)).obj (op ⦋l⦌))
    (s : (ExtendedSimplex.cartesianSpace l).carrier) :
    ∃ x : OrderedIntervals k, x.1 = f.1 s :=
  ⟨⟨f.1 s, f.2 s⟩, rfl⟩

/-- Every tuple of ordered intervals gives a constant family over each extended simplex. -/
theorem exists_intervalBundles_const (x : OrderedIntervals k) (l : ℕ) :
    ∃ f : (intervalBundles.obj (op ⦋k⦌)).obj (op ⦋l⦌), ∀ s, f.1 s = x.1 :=
  ⟨⟨ContMDiffMap.const x.1, fun _ => x.2⟩, fun _ => rfl⟩

/-- The `0`-simplices of the level `k` are the tuples of ordered intervals: a tuple of pairs of
real numbers is the value of a `0`-simplex exactly when it is a tuple of ordered intervals, and
then of exactly one. -/
theorem existsUnique_intervalBundles_zero (y : Fin (k + 1) → ℝ × ℝ) :
    (∃ x : OrderedIntervals k, x.1 = y) ↔
      ∃! f : (intervalBundles.obj (op ⦋k⦌)).obj (op ⦋0⦌),
        f.1 (⟨0, trivial⟩ : (ExtendedSimplex.cartesianSpace 0).carrier) = y := by
  have hsub : ∀ s : (ExtendedSimplex.cartesianSpace 0).carrier, s = ⟨0, trivial⟩ := fun s =>
    Subtype.ext (by ext i; exact i.elim0)
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨⟨ContMDiffMap.const x.1, fun _ => x.2⟩, rfl, fun f hf => ?_⟩
    refine Subtype.ext (ContMDiffMap.ext fun s => ?_)
    rw [hsub s]
    exact hf
  · rintro ⟨f, rfl, -⟩
    exact ⟨⟨f.1 ⟨0, trivial⟩, f.2 _⟩, rfl⟩

/-- A family that is not constant: the intervals `[0, 1 + s²]` form a `1`-simplex of the
level `0`. -/
theorem exists_intervalBundles_parabola :
    ∃ f : (intervalBundles.obj (op ⦋0⦌)).obj (op ⦋1⦌),
      ∀ s : (ExtendedSimplex.cartesianSpace 1).carrier, f.1 s 0 = (0, 1 + s.1 0 ^ 2) := by
  have hp : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 1) => v 0 :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
  have h : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 1) =>
      fun _ : Fin 1 => ((0 : ℝ), 1 + v 0 ^ 2) :=
    contDiff_pi.2 fun _ => contDiff_const.prodMk (contDiff_const.add (hp.pow 2))
  let g : C^∞⟮𝓡 1, (ExtendedSimplex.cartesianSpace 1).carrier; 𝓘(ℝ, Fin 1 → ℝ × ℝ),
      Fin 1 → ℝ × ℝ⟯ :=
    ⟨fun s _ => ((0 : ℝ), 1 + s.1 0 ^ 2), h.contMDiff.comp contMDiff_subtype_val⟩
  exact ⟨⟨g, fun s => ⟨fun _ => add_pos_of_pos_of_nonneg one_pos (sq_nonneg _),
    monotone_const, monotone_const⟩⟩, fun s => rfl⟩

/-- The intervals of a family have non-empty interior at every point: no simplex takes the
degenerate interval `[1, 1]` as a value. -/
theorem not_exists_intervalBundles_degenerate {l : ℕ}
    (s : (ExtendedSimplex.cartesianSpace l).carrier) :
    ¬ ∃ f : (intervalBundles.obj (op ⦋0⦌)).obj (op ⦋l⦌), f.1 s = ![(1, 1)] := by
  rintro ⟨f, hf⟩
  have h := (f.2 s).1 0
  rw [hf] at h
  exact lt_irrefl (1 : ℝ) h

/-- The intervals of a family are ordered at every point: no simplex takes the nested pair
`[0, 3]`, `[1, 2]` as a value. -/
theorem not_exists_intervalBundles_nested {l : ℕ}
    (s : (ExtendedSimplex.cartesianSpace l).carrier) :
    ¬ ∃ f : (intervalBundles.obj (op ⦋1⦌)).obj (op ⦋l⦌), f.1 s = ![(0, 3), (1, 2)] := by
  rintro ⟨f, hf⟩
  have h := (f.2 s).2.2 (show (0 : Fin 2) ≤ 1 by decide)
  rw [hf] at h
  exact absurd h (by norm_num)

/-- The conditions hold over the whole extended simplex, not only over the standard one: the
family `[0, s]`, which consists of intervals for `s > 0`, is no `1`-simplex. -/
theorem not_exists_intervalBundles_ray :
    ¬ ∃ f : (intervalBundles.obj (op ⦋0⦌)).obj (op ⦋1⦌),
      ∀ s : (ExtendedSimplex.cartesianSpace 1).carrier, f.1 s 0 = (0, s.1 0) := by
  rintro ⟨f, hf⟩
  have h := (f.2 (⟨0, trivial⟩ : (ExtendedSimplex.cartesianSpace 1).carrier)).1 0
  rw [hf] at h
  exact lt_irrefl (0 : ℝ) h

/-- The families are smooth: the intervals `[0, 1 + |s|]` vary continuously and are intervals
at every point of the extended simplex, but they form no `1`-simplex. -/
theorem not_exists_intervalBundles_abs :
    ¬ ∃ f : (intervalBundles.obj (op ⦋0⦌)).obj (op ⦋1⦌),
      ∀ s : (ExtendedSimplex.cartesianSpace 1).carrier, f.1 s 0 = (0, 1 + |s.1 0|) := by
  rintro ⟨f, hf⟩
  let γ : ℝ → (ExtendedSimplex.cartesianSpace 1).carrier := fun t =>
    ⟨t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), trivial⟩
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    exact (contDiff_id.smul contDiff_const).contMDiff
  have h1 : ContDiff ℝ ∞ fun t => f.1 (γ t) := contMDiff_iff_contDiff.1 (f.1.contMDiff.comp hγ)
  have h2 : ContDiff ℝ ∞ fun t => (f.1 (γ t) 0).2 :=
    contDiff_snd.comp ((contDiff_apply ℝ (ℝ × ℝ) (0 : Fin 1)).comp h1)
  have h3 : (fun t => (f.1 (γ t) 0).2) = fun t : ℝ => 1 + |t| := by
    funext t
    rw [hf (γ t)]
    change 1 + |(t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0| = 1 + |t|
    rw [PiLp.smul_apply, PiLp.single_apply, if_pos rfl, smul_eq_mul, mul_one]
  rw [h3] at h2
  have h4 : DifferentiableAt ℝ (fun t : ℝ => |t|) 0 := by
    have h5 : DifferentiableAt ℝ (fun t : ℝ => 1 + |t| - 1) 0 :=
      ((h2.differentiable (by simp)).differentiableAt).sub_const 1
    have h6 : (fun t : ℝ => 1 + |t| - 1) = fun t : ℝ => |t| := funext fun t => by ring
    rwa [h6] at h5
  exact not_differentiableAt_abs_zero h4

/-- A map `g : [m] → [k]` of `Δ` acts on families by selecting the intervals
`I_{g(0)}(s) ≤ ⋯ ≤ I_{g(m)}(s)` at every point. -/
theorem intervalBundles_map_app_apply {l : ℕ} (g : ⦋m⦌ ⟶ ⦋k⦌)
    (f : (intervalBundles.obj (op ⦋k⦌)).obj (op ⦋l⦌))
    (s : (ExtendedSimplex.cartesianSpace l).carrier) (j : Fin (m + 1)) :
    (((intervalBundles.map g.op).app (op ⦋l⦌)) f).1 s j = f.1 s (g.toOrderHom j) :=
  rfl

/-- The families are families of points of the topological levels: at every parameter, the value
of a simplex of the level `k` of `intervalBundles` is a tuple of ordered intervals, and a map
`g` of `Δ` acts on the family by the reindexing map of `g` on these tuples. -/
theorem exists_reindex_eq_intervalBundles {l : ℕ} (g : ⦋m⦌ ⟶ ⦋k⦌)
    (f : (intervalBundles.obj (op ⦋k⦌)).obj (op ⦋l⦌))
    (s : (ExtendedSimplex.cartesianSpace l).carrier) :
    ∃ x : OrderedIntervals k, x.1 = f.1 s ∧
      (OrderedIntervals.reindex g.toOrderHom x).1 =
        (((intervalBundles.map g.op).app (op ⦋l⦌)) f).1 s :=
  ⟨⟨f.1 s, f.2 s⟩, rfl, rfl⟩

/-- The faces of a family through the pair `[0, 1] ≤ [2, 3]`: at that point the face `d_0` is
`[2, 3]` and the face `d_1` is `[0, 1]`. -/
theorem intervalBundles_δ_pair {l : ℕ} (f : (intervalBundles.obj (op ⦋1⦌)).obj (op ⦋l⦌))
    (s : (ExtendedSimplex.cartesianSpace l).carrier) (hf : f.1 s = ![(0, 1), (2, 3)]) :
    (((intervalBundles.δ 0).app (op ⦋l⦌)) f).1 s = ![(2, 3)] ∧
      (((intervalBundles.δ 1).app (op ⦋l⦌)) f).1 s = ![(0, 1)] := by
  refine ⟨funext fun j => ?_, funext fun j => ?_⟩
  · fin_cases j
    exact congrFun hf 1
  · fin_cases j
    exact congrFun hf 0

/-- A map `θ : [m] → [l]` of `Δ` acts on the `l`-simplices of a level by precomposition with the
affine map of extended simplices that it induces. -/
theorem intervalBundles_obj_map_apply {l : ℕ} (θ : ⦋m⦌ ⟶ ⦋l⦌)
    (f : (intervalBundles.obj (op ⦋k⦌)).obj (op ⦋l⦌))
    (s : (ExtendedSimplex.cartesianSpace m).carrier) :
    (((intervalBundles.obj (op ⦋k⦌)).map θ.op) f).1 s =
      f.1 (ExtendedSimplex.cartesianMap θ.toOrderHom s) :=
  rfl

/-! ### The simplicial space of the families -/

/-- The simplicial space is the simplicial object that the levels `intervalBundles` form: its
levels are these levels, and its reindexing maps are theirs. -/
theorem intervalSpaces_eq_intervalBundles : intervalSpaces = intervalBundles :=
  rfl

/-- A map `g : [m] → [k]` of `Δ` acts on every `l`-simplex by selecting the intervals
`I_{g(0)}(s) ≤ ⋯ ≤ I_{g(m)}(s)` at every point `s`. -/
theorem intervalSpaces_map_app_apply {l : ℕ} (g : ⦋m⦌ ⟶ ⦋k⦌)
    (f : (intervalSpaces.obj (op ⦋k⦌)).obj (op ⦋l⦌))
    (s : (ExtendedSimplex.cartesianSpace l).carrier) (j : Fin (m + 1)) :
    (((intervalSpaces.map g.op).app (op ⦋l⦌)) f).1 s j = f.1 s (g.toOrderHom j) :=
  rfl

/-- At every parameter the action of `g` on a family is the reindexing map of `g` on the tuple
of ordered intervals that is the value of the family. -/
theorem exists_reindex_eq_intervalSpaces {l : ℕ} (g : ⦋m⦌ ⟶ ⦋k⦌)
    (f : (intervalSpaces.obj (op ⦋k⦌)).obj (op ⦋l⦌))
    (s : (ExtendedSimplex.cartesianSpace l).carrier) :
    ∃ x : OrderedIntervals k, x.1 = f.1 s ∧
      (OrderedIntervals.reindex g.toOrderHom x).1 =
        (((intervalSpaces.map g.op).app (op ⦋l⦌)) f).1 s :=
  ⟨⟨f.1 s, f.2 s⟩, rfl, rfl⟩

/-- The faces of a family through the pair `[0, 1] ≤ [2, 3]`: at that point the face `d_0` is
`[2, 3]` and the face `d_1` is `[0, 1]`. -/
theorem intervalSpaces_δ_pair {l : ℕ} (f : (intervalSpaces.obj (op ⦋1⦌)).obj (op ⦋l⦌))
    (s : (ExtendedSimplex.cartesianSpace l).carrier) (hf : f.1 s = ![(0, 1), (2, 3)]) :
    (((intervalSpaces.δ 0).app (op ⦋l⦌)) f).1 s = ![(2, 3)] ∧
      (((intervalSpaces.δ 1).app (op ⦋l⦌)) f).1 s = ![(0, 1)] := by
  refine ⟨funext fun j => ?_, funext fun j => ?_⟩
  · fin_cases j
    exact congrFun hf 1
  · fin_cases j
    exact congrFun hf 0

/-- The degeneracy of a family through the pair `[0, 1] ≤ [2, 3]`: at that point `s_0` repeats
the first interval and `s_1` the second. -/
theorem intervalSpaces_σ_pair {l : ℕ} (f : (intervalSpaces.obj (op ⦋1⦌)).obj (op ⦋l⦌))
    (s : (ExtendedSimplex.cartesianSpace l).carrier) (hf : f.1 s = ![(0, 1), (2, 3)]) :
    (((intervalSpaces.σ 0).app (op ⦋l⦌)) f).1 s = ![(0, 1), (0, 1), (2, 3)] ∧
      (((intervalSpaces.σ 1).app (op ⦋l⦌)) f).1 s = ![(0, 1), (2, 3), (2, 3)] := by
  refine ⟨funext fun j => ?_, funext fun j => ?_⟩
  · fin_cases j
    · exact congrFun hf 0
    · exact congrFun hf 0
    · exact congrFun hf 1
  · fin_cases j
    · exact congrFun hf 0
    · exact congrFun hf 1
    · exact congrFun hf 1

/-- The `0`-simplices of the level `k` are the tuples of ordered intervals: a tuple of pairs of
real numbers is the value of a `0`-simplex exactly when it is a tuple of ordered intervals, and
then of exactly one. -/
theorem existsUnique_intervalSpaces_zero (y : Fin (k + 1) → ℝ × ℝ) :
    (∃ x : OrderedIntervals k, x.1 = y) ↔
      ∃! f : (intervalSpaces.obj (op ⦋k⦌)).obj (op ⦋0⦌),
        f.1 (⟨0, trivial⟩ : (ExtendedSimplex.cartesianSpace 0).carrier) = y :=
  existsUnique_intervalBundles_zero y

/-- The simplices are smooth families: the intervals `[0, 1 + |s|]` vary continuously and are
intervals at every point of the extended simplex, but they form no `1`-simplex of the level
`0`. -/
theorem not_exists_intervalSpaces_abs :
    ¬ ∃ f : (intervalSpaces.obj (op ⦋0⦌)).obj (op ⦋1⦌),
      ∀ s : (ExtendedSimplex.cartesianSpace 1).carrier, f.1 s 0 = (0, 1 + |s.1 0|) :=
  not_exists_intervalBundles_abs

/-- The Segal condition at the level `2`, on the `l`-simplices: two families of pairs
`I_0(s) ≤ I_1(s)` and `I_1(s) ≤ I_2(s)` with a common family of intervals are the two outer
faces of exactly one family of triples `I_0(s) ≤ I_1(s) ≤ I_2(s)`. -/
theorem existsUnique_intervalSpaces_δ {l : ℕ} (y z : (intervalSpaces.obj (op ⦋1⦌)).obj (op ⦋l⦌))
    (h : ∀ s, y.1 s 1 = z.1 s 0) :
    ∃! x : (intervalSpaces.obj (op ⦋2⦌)).obj (op ⦋l⦌),
      ((intervalSpaces.δ 2).app (op ⦋l⦌)) x = y ∧ ((intervalSpaces.δ 0).app (op ⦋l⦌)) x = z := by
  let y' : C^∞⟮𝓡 (ExtendedSimplex.cartesianSpace l).dim, (ExtendedSimplex.cartesianSpace l).carrier;
      𝓘(ℝ, Fin 2 → ℝ × ℝ), Fin 2 → ℝ × ℝ⟯ := y.1
  let z' : C^∞⟮𝓡 (ExtendedSimplex.cartesianSpace l).dim, (ExtendedSimplex.cartesianSpace l).carrier;
      𝓘(ℝ, Fin 2 → ℝ × ℝ), Fin 2 → ℝ × ℝ⟯ := z.1
  have hy : ∀ j, ContMDiff (𝓡 (ExtendedSimplex.cartesianSpace l).dim) 𝓘(ℝ, ℝ × ℝ) ∞
      fun s => y' s j := fun j => contMDiff_pi_space.1 y'.contMDiff j
  have hz : ∀ j, ContMDiff (𝓡 (ExtendedSimplex.cartesianSpace l).dim) 𝓘(ℝ, ℝ × ℝ) ∞
      fun s => z' s j := fun j => contMDiff_pi_space.1 z'.contMDiff j
  have hx : ContMDiff (𝓡 (ExtendedSimplex.cartesianSpace l).dim) 𝓘(ℝ, Fin 3 → ℝ × ℝ) ∞
      fun s => ![y' s 0, y' s 1, z' s 1] := by
    refine contMDiff_pi_space.2 fun j => ?_
    fin_cases j
    · exact hy 0
    · exact hy 1
    · exact hz 1
  have hord : ∀ s, IsOrderedTuple ![y.1 s 0, y.1 s 1, z.1 s 1] := by
    intro s
    have hya : (y.1 s 0).1 ≤ (y.1 s 1).1 := (y.2 s).2.1 (show (0 : Fin 2) ≤ 1 by decide)
    have hyb : (y.1 s 0).2 ≤ (y.1 s 1).2 := (y.2 s).2.2 (show (0 : Fin 2) ≤ 1 by decide)
    have hza : (z.1 s 0).1 ≤ (z.1 s 1).1 := (z.2 s).2.1 (show (0 : Fin 2) ≤ 1 by decide)
    have hzb : (z.1 s 0).2 ≤ (z.1 s 1).2 := (z.2 s).2.2 (show (0 : Fin 2) ≤ 1 by decide)
    rw [← h s] at hza hzb
    refine ⟨fun j => ?_, Fin.monotone_iff_le_succ.2 fun j => ?_,
      Fin.monotone_iff_le_succ.2 fun j => ?_⟩
    · fin_cases j
      · exact (y.2 s).1 0
      · exact (y.2 s).1 1
      · exact (z.2 s).1 1
    · fin_cases j
      · exact hya
      · exact hza
    · fin_cases j
      · exact hyb
      · exact hzb
  refine ⟨⟨⟨fun s => ![y' s 0, y' s 1, z' s 1], hx⟩, hord⟩, ⟨?_, ?_⟩, ?_⟩
  · refine Subtype.ext (ContMDiffMap.ext fun s => funext fun j => ?_)
    fin_cases j
    · rfl
    · rfl
  · refine Subtype.ext (ContMDiffMap.ext fun s => funext fun j => ?_)
    fin_cases j
    · exact h s
    · rfl
  · rintro x ⟨rfl, rfl⟩
    refine Subtype.ext (ContMDiffMap.ext fun s => funext fun j => ?_)
    fin_cases j
    · rfl
    · rfl
    · rfl

/-- The boxing map on families sends the family `s ↦ (a_j(s), b_j(s))_j` to the family
`s ↦ (a_0(s), b_k(s))`. -/
theorem boxBundles_app {l : ℕ} (f : (intervalBundles.obj (op ⦋k⦌)).obj (op ⦋l⦌))
    (s : (ExtendedSimplex.cartesianSpace l).carrier) :
    (((boxBundles k).app (op ⦋l⦌)) f).1 s 0 = ((f.1 s 0).1, (f.1 s (Fin.last k)).2) :=
  rfl

/-- The boxing map on families in several directions is the boxing map in each direction. -/
theorem boxingBundles_app {n l : ℕ} (k : Fin n → ℕ)
    (x : ((intervalBundlesN n).obj fun i => op ⦋k i⦌).obj (op ⦋l⦌)) (i : Fin n) :
    ((boxingBundles k).app (op ⦋l⦌)) x i = ((boxBundles (k i)).app (op ⦋l⦌)) (x i) :=
  rfl

/-! ### The open box -/

/-- The open box of a tuple is the product of the open intervals spanned by the boxes of its
tuples in the several directions. -/
theorem boxSet_eq_box {n : ℕ} {k : Fin n → ℕ} (x : ∀ i, OrderedIntervals (k i)) :
    boxSet x = univ.pi fun i => Ioo ((OrderedIntervals.box (x i)).1 0).1
      ((OrderedIntervals.box (x i)).1 0).2 :=
  rfl

/-- A point lies in the open box exactly when, in every direction, its coordinate lies strictly
between the left end point of the first interval and the right end point of the last. -/
theorem mem_boxSet_iff {n : ℕ} {k : Fin n → ℕ} (x : ∀ i, OrderedIntervals (k i))
    (t : Fin n → ℝ) :
    t ∈ boxSet x ↔ ∀ i, ((x i).1 0).1 < t i ∧ t i < ((x i).1 (Fin.last (k i))).2 :=
  ⟨fun h i => h i (mem_univ i), fun h i _ => h i⟩

/-- In two directions, the box of the pair `[0, 1] ≤ [2, 3]` in each direction is the open
square `(0, 3) × (0, 3)`: it contains `(5/2, 1/2)`, whose coordinates lie in different
intervals of the pair, and neither `(5/2, 7/2)` nor the boundary point `(0, 1/2)`. -/
theorem boxSet_pair (x : ∀ _ : Fin 2, OrderedIntervals 1)
    (hx : ∀ i, (x i).1 = ![(0, 1), (2, 3)]) :
    ![5 / 2, 1 / 2] ∈ boxSet x ∧ ![5 / 2, 7 / 2] ∉ boxSet x ∧ ![0, 1 / 2] ∉ boxSet x := by
  have h0 : ∀ i, ((x i).1 0).1 = 0 := fun i => by rw [hx i]; rfl
  have h1 : ∀ i, ((x i).1 (Fin.last 1)).2 = 3 := fun i => by rw [hx i]; rfl
  simp only [mem_boxSet_iff, h0, h1]
  refine ⟨fun i => ?_, fun h => ?_, fun h => ?_⟩
  · fin_cases i
    · exact ⟨show (0 : ℝ) < 5 / 2 by norm_num, show (5 / 2 : ℝ) < 3 by norm_num⟩
    · exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 3 by norm_num⟩
  · have h' := (h 1).2
    change (7 / 2 : ℝ) < 3 at h'
    norm_num at h'
  · exact lt_irrefl (0 : ℝ) (h 0).1

/-- The open box is an open subset of `ℝ^n`. -/
theorem isOpen_boxSet {n : ℕ} {k : Fin n → ℕ} (x : ∀ i, OrderedIntervals (k i)) :
    IsOpen (boxSet x) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

/-- A point whose coordinate in each direction lies strictly inside one of the intervals of that
direction lies in the open box. -/
theorem pi_Ioo_subset_boxSet {n : ℕ} {k : Fin n → ℕ}
    (x : ∀ i, OrderedIntervals (k i)) (j : ∀ i, Fin (k i + 1)) :
    (univ.pi fun i => Ioo ((x i).1 (j i)).1 ((x i).1 (j i)).2) ⊆ boxSet x :=
  fun _ h i hi => Ioo_subset_Ioo ((x i).2.2.1 (Fin.zero_le _)) ((x i).2.2.2 (Fin.le_last _)) (h i hi)

/-- Every interval has non-empty interior, so every open box is non-empty: it contains the point
whose coordinates are the midpoints of the boxes. -/
theorem boxSet_nonempty {n : ℕ} {k : Fin n → ℕ} (x : ∀ i, OrderedIntervals (k i)) :
    (boxSet x).Nonempty :=
  univ_pi_nonempty_iff.2 fun i => nonempty_Ioo.2 ((x i).box.2.1 0)

end IntervalSanity

end Bordism
