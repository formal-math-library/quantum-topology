import Canon.Lemmas.FareySet.Polygon
import Mathlib.Data.Sum.Order
import Mathlib.Order.Circular
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Int.Interval

/-!
# The Farey set of an annulus and its triangulations

Let `S` be an annulus with one marked point on each of its two boundary circles. Its universal
cover is a strip: the two boundary circles unroll to two lines, on each of which the lifts of the
marked point are indexed by the integers, and the infinite cyclic fundamental group moves the
lift of index `n` to the lift of index `n + 1` on both lines. Seen from inside the strip, the
cusps of the first line come in increasing order and are followed by the cusps of the second
line in decreasing order.

An ideal triangulation of `S` has four edges: the two boundary circles and two arcs joining the
two marked points, which wind `k` and `k + 1` times around the annulus. The two arcs bound both
faces, and they are adjacent in two corners, in the same order: their adjacency number is `2`.
This is the simplest surface on which an adjacency number other than `0`, `1` and `-1` occurs.

## Main definitions

* `FareySet.Annulus.Cusp`: the set of cusps, two copies of the integers.
* The action of `Multiplicative ℤ` by translations.
* `FareySet.Annulus.tri k b`: the triangulation by the arcs of winding numbers `k` and `k + 1`;
  the boundary circles have the indices `0` and `1`, the arc of winding number `k` has the
  index `2` if `b` is true and `3` if `b` is false, and the other arc has the remaining index.

## Main results

* `FareySet.Annulus.isFareyAction`: the cusps form a Farey set.
* `FareySet.Annulus.tri_isFlip`: exchanging the arc of winding number `k` gives the
  triangulation by the arcs of winding numbers `k + 1` and `k + 2`.
* `FareySet.Annulus.adjacency_spokes`: the adjacency number of the two arcs is `2`.
* `FareySet.Annulus.exists_sbtw_of_label`: the two arcs are inner edges.
* `FareySet.Annulus.tri_label_ne`: no face has two sides that are lifts of one edge.
-/

namespace FareySet

namespace Annulus

/-- The cusps of the universal cover of an annulus with one marked point on each boundary
circle: `bot n` is the lift of index `n` of the marked point of the first circle, `top n` the
lift of index `n` of the marked point of the second circle. -/
inductive Cusp : Type
  | bot (n : ℤ) : Cusp
  | top (n : ℤ) : Cusp

open Cusp

/-- The place of a cusp in the order in which the cusps are met along the boundary of the strip:
the cusps of the first line in increasing order, then those of the second line in decreasing
order. -/
def toSum : Cusp → ℤ ⊕ₗ ℤᵒᵈ
  | bot n => toLex (Sum.inl n)
  | top n => toLex (Sum.inr (OrderDual.toDual n))

/-- Different cusps have different places. -/
theorem toSum_injective : Function.Injective toSum := by
  intro a b h
  cases a <;> cases b <;> simp_all [toSum]

/-- The order of the cusps along the boundary of the strip. -/
instance : LinearOrder Cusp := LinearOrder.lift' toSum toSum_injective

/-- The cyclic order of the cusps: the order along the boundary of the strip, closed up. -/
instance : CircularOrder Cusp := LinearOrder.toCircularOrder Cusp

/-- The cusps of the first line are ordered as the integers. -/
theorem bot_lt_bot {m n : ℤ} : bot m < bot n ↔ m < n :=
  Sum.Lex.inl_lt_inl_iff

/-- Every cusp of the first line comes before every cusp of the second line. -/
theorem bot_lt_top {m n : ℤ} : bot m < top n ↔ True :=
  iff_true_intro (Sum.Lex.inl_lt_inr _ _)

/-- No cusp of the second line comes before a cusp of the first line. -/
theorem top_lt_bot {m n : ℤ} : top m < bot n ↔ False :=
  iff_false_intro Sum.Lex.not_inr_lt_inl

/-- The cusps of the second line are ordered against the integers. -/
theorem top_lt_top {m n : ℤ} : top m < top n ↔ n < m :=
  Sum.Lex.inr_lt_inr_iff.trans OrderDual.toDual_lt_toDual

/-- The cusps of the first line are ordered as the integers. -/
theorem bot_le_bot {m n : ℤ} : bot m ≤ bot n ↔ m ≤ n :=
  Sum.Lex.inl_le_inl_iff

/-- Every cusp of the first line comes before every cusp of the second line. -/
theorem bot_le_top {m n : ℤ} : bot m ≤ top n ↔ True :=
  iff_true_intro (Sum.Lex.inl_le_inr _ _)

/-- No cusp of the second line comes before a cusp of the first line. -/
theorem top_le_bot {m n : ℤ} : top m ≤ bot n ↔ False :=
  iff_false_intro Sum.Lex.not_inr_le_inl

/-- The cusps of the second line are ordered against the integers. -/
theorem top_le_top {m n : ℤ} : top m ≤ top n ↔ n ≤ m :=
  Sum.Lex.inr_le_inr_iff.trans OrderDual.toDual_le_toDual

/-- The cyclic order of the cusps is the one obtained by closing up the linear order. -/
theorem sbtw_iff {a b c : Cusp} :
    sbtw a b c ↔ a < b ∧ b < c ∨ b < c ∧ c < a ∨ c < a ∧ a < b :=
  Iff.rfl

/-- The cyclic order of the cusps is the one obtained by closing up the linear order. -/
theorem btw_iff {a b c : Cusp} :
    btw a b c ↔ a ≤ b ∧ b ≤ c ∨ b ≤ c ∧ c ≤ a ∨ c ≤ a ∧ a ≤ b :=
  Iff.rfl

/-- The indexing of the cusps of the first line is injective. -/
theorem bot_eq_bot {m n : ℤ} : bot m = bot n ↔ m = n :=
  ⟨fun h => by cases h; rfl, fun h => by rw [h]⟩

/-- The indexing of the cusps of the second line is injective. -/
theorem top_eq_top {m n : ℤ} : top m = top n ↔ m = n :=
  ⟨fun h => by cases h; rfl, fun h => by rw [h]⟩

/-- A cusp of the first line is not a cusp of the second line. -/
theorem bot_eq_top {m n : ℤ} : bot m = top n ↔ False :=
  iff_false_intro (fun h => by cases h)

/-- A cusp of the second line is not a cusp of the first line. -/
theorem top_eq_bot {m n : ℤ} : top m = bot n ↔ False :=
  iff_false_intro (fun h => by cases h)

/-- The translation of the cusps by `k` steps on both lines. -/
def shift (k : ℤ) : Cusp → Cusp
  | bot n => bot (n + k)
  | top n => top (n + k)

/-- The fundamental group of the annulus, an infinite cyclic group, acts on the cusps by
translations. -/
instance : MulAction (Multiplicative ℤ) Cusp where
  smul g x := shift (Multiplicative.toAdd g) x
  one_smul x := by
    cases x with
    | bot n => exact congrArg bot (add_zero n)
    | top n => exact congrArg top (add_zero n)
  mul_smul g h x := by
    cases x with
    | bot n =>
      change bot (n + (Multiplicative.toAdd g + Multiplicative.toAdd h)) =
        bot (n + Multiplicative.toAdd h + Multiplicative.toAdd g)
      rw [bot_eq_bot]; ring
    | top n =>
      change top (n + (Multiplicative.toAdd g + Multiplicative.toAdd h)) =
        top (n + Multiplicative.toAdd h + Multiplicative.toAdd g)
      rw [top_eq_top]; ring

/-- The action on the cusps of the first line. -/
theorem smul_bot (g : Multiplicative ℤ) (n : ℤ) :
    g • bot n = bot (n + Multiplicative.toAdd g) :=
  rfl

/-- The action on the cusps of the second line. -/
theorem smul_top (g : Multiplicative ℤ) (n : ℤ) :
    g • top n = top (n + Multiplicative.toAdd g) :=
  rfl

/-- The cusps of an annulus with one marked point on each boundary circle, with the action of the
infinite cyclic fundamental group, form a Farey set. -/
instance isFareyAction : IsFareyAction (Multiplicative ℤ) Cusp where
  btw_smul g a b c h := by
    rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
      simp only [btw_iff, smul_bot, smul_top, bot_le_bot, bot_le_top, top_le_bot, top_le_top,
        true_and, and_true, false_and, and_false, or_false, false_or] at h ⊢ <;> omega
  eq_one_of_smul_eq g a b _ ha _ := by
    apply Multiplicative.toAdd.injective
    rcases a with a | a
    · rw [smul_bot, bot_eq_bot] at ha
      change Multiplicative.toAdd g = 0
      omega
    · rw [smul_top, top_eq_top] at ha
      change Multiplicative.toAdd g = 0
      omega
  eq_one_of_pow_eq_one g n hn h := by
    have h1 : Multiplicative.toAdd (g ^ n) = 0 := by rw [h]; rfl
    rw [toAdd_pow, nsmul_eq_mul] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd (by exact_mod_cast h2) hn
    · exact Multiplicative.toAdd.injective h2

/-! ### The triangulations -/

/-- The index of a pair of cusps on one boundary line: the index `c` if they are neighbours. -/
def rim (c : Fin 4) (m n : ℤ) : Option (Fin 4) :=
  if n = m + 1 ∨ m = n + 1 then some c else none

/-- The index of a pair of cusps on different boundary lines whose positions differ by `d`. -/
def spoke (k : ℤ) (b : Bool) (d : ℤ) : Option (Fin 4) :=
  if d = k then some (if b then 2 else 3) else if d = k + 1 then some (if b then 3 else 2) else none

/-- The labelling of the pairs of cusps by the edges of the triangulation of the annulus by the
arcs of winding numbers `k` and `k + 1`: neighbours on the first line have index `0`,
neighbours on the second line have index `1`, and `bot m`, `top n` have the index of the arc of
winding number `n - m`. -/
def label (k : ℤ) (b : Bool) : Cusp → Cusp → Option (Fin 4)
  | bot m, bot n => rim 0 m n
  | top m, top n => rim 1 m n
  | bot m, top n => spoke k b (n - m)
  | top n, bot m => spoke k b (n - m)

/-- When a pair of cusps on one line has a given index. -/
theorem rim_eq_some {c i : Fin 4} {m n : ℤ} :
    rim c m n = some i ↔ (n = m + 1 ∨ m = n + 1) ∧ c = i := by
  unfold rim
  split_ifs with h <;> simp [h]

/-- When a pair of cusps on one line has an index. -/
theorem rim_isSome {c : Fin 4} {m n : ℤ} :
    (rim c m n).isSome = true ↔ (n = m + 1 ∨ m = n + 1) := by
  unfold rim
  split_ifs with h <;> simp [h]

/-- When a pair of cusps on one line has no index. -/
theorem rim_eq_none {c : Fin 4} {m n : ℤ} :
    rim c m n = none ↔ ¬ (n = m + 1 ∨ m = n + 1) := by
  unfold rim
  split_ifs with h <;> simp [h]

/-- When a pair of cusps on different lines has a given index. -/
theorem spoke_eq_some {k : ℤ} {b : Bool} {d : ℤ} {i : Fin 4} :
    spoke k b d = some i ↔
      (d = k ∧ (if b then 2 else 3) = i) ∨ (d = k + 1 ∧ (if b then 3 else 2) = i) := by
  unfold spoke
  by_cases h1 : d = k
  · have h2 : ¬ d = k + 1 := by omega
    simp [h1]
  · by_cases h2 : d = k + 1
    · simp [h2]
    · simp [h1, h2]

/-- When a pair of cusps on different lines has an index. -/
theorem spoke_isSome {k : ℤ} {b : Bool} {d : ℤ} :
    (spoke k b d).isSome = true ↔ (d = k ∨ d = k + 1) := by
  unfold spoke
  by_cases h1 : d = k
  · simp [h1]
  · by_cases h2 : d = k + 1
    · simp [h2]
    · simp [h1, h2]

/-- When a pair of cusps on different lines has no index. -/
theorem spoke_eq_none {k : ℤ} {b : Bool} {d : ℤ} :
    spoke k b d = none ↔ ¬ (d = k ∨ d = k + 1) := by
  unfold spoke
  by_cases h1 : d = k
  · simp [h1]
  · by_cases h2 : d = k + 1
    · simp [h2]
    · simp [h1, h2]

/-- The index of a pair of cusps of the first line. -/
theorem label_bot_bot (k : ℤ) (b : Bool) (m n : ℤ) :
    label k b (bot m) (bot n) = rim 0 m n := rfl

/-- The index of a pair of cusps of the second line. -/
theorem label_top_top (k : ℤ) (b : Bool) (m n : ℤ) :
    label k b (top m) (top n) = rim 1 m n := rfl

/-- The index of a pair of cusps on different lines. -/
theorem label_bot_top (k : ℤ) (b : Bool) (m n : ℤ) :
    label k b (bot m) (top n) = spoke k b (n - m) := rfl

/-- The index of a pair of cusps on different lines, listed in the other order. -/
theorem label_top_bot (k : ℤ) (b : Bool) (m n : ℤ) :
    label k b (top n) (bot m) = spoke k b (n - m) := rfl

attribute [local simp] bot_lt_bot bot_lt_top top_lt_bot top_lt_top bot_le_bot bot_le_top top_le_bot
  top_le_top sbtw_iff btw_iff bot_eq_bot top_eq_top bot_eq_top top_eq_bot smul_bot smul_top
  rim_eq_some rim_isSome rim_eq_none spoke_eq_some spoke_isSome spoke_eq_none label_bot_bot
  label_top_top label_bot_top label_top_bot

/-- The labelling is symmetric. -/
theorem label_symm (k : ℤ) (b : Bool) (x y : Cusp) : label k b x y = label k b y x := by
  rcases x with m | m <;> rcases y with n | n
  · simp only [label_bot_bot, rim, or_comm]
  · rfl
  · rfl
  · simp only [label_top_top, rim, or_comm]

/-- The labelling is invariant under the translations. -/
theorem label_smul (k : ℤ) (b : Bool) (g : Multiplicative ℤ) (x y : Cusp) :
    label k b (g • x) (g • y) = label k b x y := by
  rcases x with m | m <;> rcases y with n | n
  · simp only [smul_bot, label_bot_bot, rim]
    congr 1
    apply propext
    omega
  · simp only [smul_bot, smul_top, label_bot_top]
    congr 1
    omega
  · simp only [smul_bot, smul_top, label_top_bot]
    congr 1
    omega
  · simp only [smul_top, label_top_top, rim]
    congr 1
    apply propext
    omega

/-- A pair of equal cusps has no index. -/
theorem label_self (k : ℤ) (b : Bool) (x : Cusp) : label k b x x = none := by
  rcases x with m | m <;> simp

/-- Two pairs of cusps that have an index do not cross. -/
theorem label_not_crossing (k : ℤ) (b : Bool) (x y z w : Cusp) (h1 : (label k b x y).isSome)
    (h2 : (label k b z w).isSome) (h3 : sbtw x z y) (h4 : sbtw y w x) : False := by
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;> rcases w with w | w <;>
    simp at h1 h2 h3 h4 <;> omega

/-- Two pairs of cusps with the same index are translates of each other. -/
theorem label_orbit (k : ℤ) (b : Bool) (x y z w : Cusp) (i : Fin 4)
    (h1 : label k b x y = some i) (h2 : label k b z w = some i) :
    ∃ g : Multiplicative ℤ, s(g • x, g • y) = s(z, w) := by
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;> rcases w with w | w <;>
    simp only [label_bot_bot, label_top_top, label_bot_top, label_top_bot, rim_eq_some,
      spoke_eq_some] at h1 h2
  · refine ⟨Multiplicative.ofAdd ((z + w - x - y) / 2), ?_⟩
    rw [Sym2.eq_iff]
    simp
    omega
  · obtain ⟨-, rfl⟩ := h1
    cases b <;> simp at h2
  · obtain ⟨-, rfl⟩ := h1
    cases b <;> simp at h2
  · obtain ⟨-, rfl⟩ := h1
    simp at h2
  · obtain ⟨-, rfl⟩ := h2
    cases b <;> simp at h1
  · refine ⟨Multiplicative.ofAdd (z - x), ?_⟩
    rw [Sym2.eq_iff]
    cases b <;> simp at h1 h2 ⊢ <;> omega
  · refine ⟨Multiplicative.ofAdd (w - x), ?_⟩
    rw [Sym2.eq_iff]
    cases b <;> simp at h1 h2 ⊢ <;> omega
  · obtain ⟨-, rfl⟩ := h2
    cases b <;> simp at h1
  · obtain ⟨-, rfl⟩ := h2
    cases b <;> simp at h1
  · refine ⟨Multiplicative.ofAdd (z - y), ?_⟩
    rw [Sym2.eq_iff]
    cases b <;> simp at h1 h2 ⊢ <;> omega
  · refine ⟨Multiplicative.ofAdd (w - y), ?_⟩
    rw [Sym2.eq_iff]
    cases b <;> simp at h1 h2 ⊢ <;> omega
  · obtain ⟨-, rfl⟩ := h2
    cases b <;> simp at h1
  · obtain ⟨-, rfl⟩ := h1
    simp at h2
  · obtain ⟨-, rfl⟩ := h1
    cases b <;> simp at h2
  · obtain ⟨-, rfl⟩ := h1
    cases b <;> simp at h2
  · refine ⟨Multiplicative.ofAdd ((z + w - x - y) / 2), ?_⟩
    rw [Sym2.eq_iff]
    simp
    omega

/-- Each of the four indices is the index of a pair of cusps. -/
theorem label_surj (k : ℤ) (b : Bool) (i : Fin 4) : ∃ x y : Cusp, label k b x y = some i := by
  fin_cases i
  · exact ⟨bot 0, bot 1, by simp⟩
  · exact ⟨top 0, top 1, by simp⟩
  · cases b
    · exact ⟨bot 0, top (k + 1), by simp⟩
    · exact ⟨bot 0, top k, by simp⟩
  · cases b
    · exact ⟨bot 0, top k, by simp⟩
    · exact ⟨bot 0, top (k + 1), by simp⟩

/-- The position of a cusp on its boundary line. -/
def idx : Cusp → ℤ
  | bot n => n
  | top n => n

/-- The position of a cusp of the first line. -/
theorem idx_bot (n : ℤ) : idx (bot n) = n := rfl

/-- The position of a cusp of the second line. -/
theorem idx_top (n : ℤ) : idx (top n) = n := rfl

/-- The cusps in a range of positions form a finite set. -/
theorem finite_idx (lo hi : ℤ) : {x : Cusp | lo ≤ idx x ∧ idx x ≤ hi}.Finite := by
  refine (((Set.finite_Icc lo hi).image bot).union ((Set.finite_Icc lo hi).image top)).subset ?_
  rintro (n | n) ⟨h1, h2⟩
  · exact Or.inl ⟨n, ⟨h1, h2⟩, rfl⟩
  · exact Or.inr ⟨n, ⟨h1, h2⟩, rfl⟩

/-- A pair of cusps is crossed by finitely many pairs that have an index: the ends of such a
pair are at bounded distance from the two cusps. -/
theorem finite_crossing (k : ℤ) (b : Bool) (x y : Cusp) :
    {p : Cusp × Cusp | (label k b p.1 p.2).isSome ∧ sbtw x p.1 y ∧ sbtw y p.2 x}.Finite := by
  refine ((finite_idx (min (idx x) (idx y) - max k (-k) - 2)
    (max (idx x) (idx y) + max k (-k) + 2)).prod
    (finite_idx (min (idx x) (idx y) - max k (-k) - 2)
    (max (idx x) (idx y) + max k (-k) + 2))).subset ?_
  rintro ⟨p, q⟩ ⟨h1, h2, h3⟩
  rw [Set.mem_prod]
  simp only [Set.mem_ofPred_eq]
  rcases x with x | x <;> rcases y with y | y <;> rcases p with p | p <;> rcases q with q | q <;>
    simp [idx_bot, idx_top] at h1 h2 h3 ⊢ <;> omega

/-- A pair of distinct cusps without index is crossed by a pair that has one. -/
theorem label_maximal (k : ℤ) (b : Bool) (x y : Cusp) (hxy : x ≠ y) (h : label k b x y = none) :
    ∃ z w : Cusp, (label k b z w).isSome ∧ sbtw x z y ∧ sbtw y w x := by
  rcases x with m | m <;> rcases y with n | n
  · simp at hxy h
    rcases lt_or_gt_of_ne hxy with h1 | h1
    · exact ⟨bot (m + 1), top (m + 1 + k), by simp, by simp; omega, by simp; omega⟩
    · exact ⟨top (n + 1 + k), bot (n + 1), by simp, by simp; omega, by simp; omega⟩
  · simp at h
    by_cases h1 : n - m < k
    · exact ⟨top (m + k), bot (m - 1), by simp, by simp; omega, by simp⟩
    · exact ⟨bot (m + 1), top (m + 1 + k), by simp, by simp, by simp; omega⟩
  · simp at h
    by_cases h1 : m - n < k
    · exact ⟨bot (n - 1), top (n + k), by simp, by simp, by simp; omega⟩
    · exact ⟨top (n + 1 + k), bot (n + 1), by simp, by simp; omega, by simp⟩
  · simp at hxy h
    rcases lt_or_gt_of_ne hxy with h1 | h1
    · exact ⟨bot (m + 1 - k), top (m + 1), by simp, by simp; omega, by simp; omega⟩
    · exact ⟨top (n + 1), bot (n + 1 - k), by simp, by simp; omega, by simp; omega⟩

/-- The triangulation of the annulus by the arcs of winding numbers `k` and `k + 1`. The boundary
circles have the indices `0` and `1`; the arc of winding number `k` has the index `2` if `b` is
true and `3` if `b` is false, and the arc of winding number `k + 1` has the other of these two
indices. -/
noncomputable def tri (k : ℤ) (b : Bool) :
    ModelTriangulation (Multiplicative ℤ) Cusp
      (Fin 4) :=
  IdealTriangulation.ofPairs (label k b) (label_symm k b) (label_smul k b) (label_orbit k b)
    (label_surj k b) (label_self k b) (label_not_crossing k b) (finite_crossing k b)
    (label_maximal k b) ⟨bot 0, bot 1, bot 2, by simp, by simp, by simp⟩

/-- The index of a pair of cusps in the triangulation. -/
theorem tri_label (k : ℤ) (b : Bool) (x y : Cusp) : (tri k b).label s(x, y) = label k b x y :=
  rfl

/-! ### The diagonal exchange -/

/-- The diagonal exchange in the arc of winding number `k` replaces it by the arc of winding
number `k + 2`, with the same index. -/
theorem tri_isFlip (k : ℤ) (b : Bool) :
    (tri k b).IsFlip (tri (k + 1) (!b)) (if b then 2 else 3) := by
  refine IdealTriangulation.isFlip_of_label (a := bot 0) (b := top k) ?_ ?_
  · have h1 : label k b (bot 0) (top k) = some (if b then 2 else 3) := by simp
    have h2 : label (k + 1) (!b) (bot 0) (top k) = none := by
      simp
      omega
    rw [tri_label, tri_label, h1, h2]
    exact Option.some_ne_none _
  · intro x y j hj
    rw [tri_label, tri_label]
    rcases x with m | m <;> rcases y with n | n <;> cases b <;> simp at hj ⊢ <;> omega

/-! ### Corners -/

/-- The corners of the triangulation between two edges, in terms of the labelling. -/
theorem mem_cornerSet_iff (k : ℤ) (b : Bool) (i j : Fin 4) (v x y : Cusp) :
    (v, x, y) ∈ (tri k b).cornerSet i j ↔
      sbtw v x y ∧ label k b v x = some i ∧ label k b v y = some j ∧ (label k b x y).isSome :=
  Iff.rfl

/-- The corners in which the arc of winding number `k + 1` comes first counterclockwise and the
arc of winding number `k` second: one at each cusp. -/
theorem eq_of_mem_cornerSet {k : ℤ} {b : Bool} {v x y : Cusp}
    (h : (v, x, y) ∈ (tri k b).cornerSet (if b then 3 else 2) (if b then 2 else 3)) :
    (∃ n, v = bot n ∧ x = top (n + k + 1) ∧ y = top (n + k)) ∨
      (∃ n, v = top n ∧ x = bot (n - k - 1) ∧ y = bot (n - k)) := by
  rw [mem_cornerSet_iff] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  rcases v with v | v <;> rcases x with x | x <;> rcases y with y | y <;> cases b <;>
    simp at h1 h2 h3 h4 ⊢ <;> omega

/-- In no corner does the arc of winding number `k` come first counterclockwise and the arc of
winding number `k + 1` second. -/
theorem cornerSet_eq_empty (k : ℤ) (b : Bool) :
    (tri k b).cornerSet (if b then 2 else 3) (if b then 3 else 2) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro ⟨v, x, y⟩ h
  rw [mem_cornerSet_iff] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  rcases v with v | v <;> rcases x with x | x <;> rcases y with y | y <;> cases b <;>
    simp at h1 h2 h3 h4 <;> omega

/-- There are two corners, one at each marked point, in which the arc of winding number `k + 1`
comes first counterclockwise and the arc of winding number `k` second. -/
theorem cornerCount_spokes (k : ℤ) (b : Bool) :
    (tri k b).cornerCount (if b then 3 else 2) (if b then 2 else 3) = 2 := by
  have hp : (bot 0, top (k + 1), top k) ∈
      (tri k b).cornerSet (if b then 3 else 2) (if b then 2 else 3) := by
    rw [mem_cornerSet_iff]
    cases b <;> simp
  have hq : (top 0, bot (-k - 1), bot (-k)) ∈
      (tri k b).cornerSet (if b then 3 else 2) (if b then 2 else 3) := by
    rw [mem_cornerSet_iff]
    cases b <;> simp <;> omega
  have hset : (fun p : Cusp × Cusp × Cusp =>
      (Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) (Cusp × Cusp × Cusp)) p)) ''
        (tri k b).cornerSet (if b then 3 else 2) (if b then 2 else 3) =
      {Quotient.mk _ (bot 0, top (k + 1), top k),
        Quotient.mk _ (top 0, bot (-k - 1), bot (-k))} := by
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨v, x, y⟩, h, rfl⟩
      rcases eq_of_mem_cornerSet h with ⟨n, rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl⟩
      · refine Or.inl (Quotient.sound (s := MulAction.orbitRel _ _)
          ⟨Multiplicative.ofAdd n, ?_⟩)
        simp only [Prod.smul_mk, smul_bot, smul_top, toAdd_ofAdd, Prod.mk.injEq, bot_eq_bot,
          top_eq_top]
        omega
      · refine Or.inr (Quotient.sound (s := MulAction.orbitRel _ _)
          ⟨Multiplicative.ofAdd n, ?_⟩)
        simp only [Prod.smul_mk, smul_bot, smul_top, toAdd_ofAdd, Prod.mk.injEq, bot_eq_bot,
          top_eq_top]
        omega
    · rintro _ (rfl | rfl)
      · exact ⟨_, hp, rfl⟩
      · exact ⟨_, hq, rfl⟩
  unfold IdealTriangulation.cornerCount
  rw [hset, Set.ncard_pair]
  intro h
  obtain ⟨g, hg⟩ := Quotient.exact (s := MulAction.orbitRel _ _) h
  simp only [Prod.smul_mk, smul_bot, smul_top, Prod.mk.injEq, top_eq_bot, false_and] at hg

/-- There is no corner in which the arc of winding number `k` comes first counterclockwise and
the arc of winding number `k + 1` second. -/
theorem cornerCount_spokes_rev (k : ℤ) (b : Bool) :
    (tri k b).cornerCount (if b then 2 else 3) (if b then 3 else 2) = 0 := by
  unfold IdealTriangulation.cornerCount
  rw [cornerSet_eq_empty, Set.image_empty, Set.ncard_empty]

/-- The adjacency number of the two inner edges of the triangulation is `2`. -/
theorem adjacency_spokes (k : ℤ) (b : Bool) :
    (tri k b).adjacency (if b then 3 else 2) (if b then 2 else 3) = 2 := by
  unfold IdealTriangulation.adjacency
  rw [cornerCount_spokes, cornerCount_spokes_rev]
  rfl

/-- The adjacency number of the two inner edges of the triangulation, in the other order, is
`-2`. -/
theorem adjacency_spokes_rev (k : ℤ) (b : Bool) :
    (tri k b).adjacency (if b then 2 else 3) (if b then 3 else 2) = -2 := by
  unfold IdealTriangulation.adjacency
  rw [cornerCount_spokes, cornerCount_spokes_rev]
  rfl

/-! ### Inner edges and faces -/

/-- Every lift of an edge of index `2` or `3` has cusps on both sides. -/
theorem exists_sbtw_of_label (k : ℤ) (b : Bool) {i : Fin 4} (hi : i = 2 ∨ i = 3) {x y : Cusp}
    (h : (tri k b).label s(x, y) = some i) : ∃ z : Cusp, sbtw x z y := by
  rw [tri_label] at h
  rcases x with m | m <;> rcases y with n | n
  · rcases hi with rfl | rfl <;> simp at h
  · exact ⟨bot (m + 1), by simp⟩
  · exact ⟨bot (n - 1), by simp⟩
  · rcases hi with rfl | rfl <;> simp at h

/-- The edges of index `0` and `1` are boundary edges: they have a lift with no cusp on one
side. -/
theorem exists_label_forall_not_sbtw (k : ℤ) (b : Bool) {i : Fin 4} (hi : i = 0 ∨ i = 1) :
    ∃ x y : Cusp, (tri k b).label s(x, y) = some i ∧ ∀ z : Cusp, ¬ sbtw x z y := by
  rcases hi with rfl | rfl
  · refine ⟨bot 0, bot 1, by rw [tri_label]; simp, ?_⟩
    rintro (z | z)
    · simp
      omega
    · simp
  · refine ⟨top 1, top 0, by rw [tri_label]; simp, ?_⟩
    rintro (z | z)
    · simp
    · simp
      omega

/-- Two sides of a face of the triangulation that follow each other are not lifts of one
edge. -/
theorem label_ne_of_sbtw (k : ℤ) (b : Bool) {x y z : Cusp} (h : sbtw x y z) {i : Fin 4}
    (h1 : label k b x y = some i) (h2 : label k b y z = some i)
    (h3 : (label k b z x).isSome) : False := by
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;> cases b <;>
    simp at h h1 h2 h3 <;> omega

/-- The three sides of a face of the triangulation are lifts of three different edges. -/
theorem tri_label_ne (k : ℤ) (b : Bool) {x y z : Cusp} (h : sbtw x y z)
    (h1 : (tri k b).IsEdge s(x, y)) (h2 : (tri k b).IsEdge s(y, z))
    (h3 : (tri k b).IsEdge s(z, x)) :
    (tri k b).label s(x, y) ≠ (tri k b).label s(y, z) ∧
      (tri k b).label s(y, z) ≠ (tri k b).label s(z, x) ∧
      (tri k b).label s(z, x) ≠ (tri k b).label s(x, y) := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp h1
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp h2
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp h3
  rw [hi, hj, hl]
  rw [tri_label] at hi hj hl
  refine ⟨?_, ?_, ?_⟩
  · intro e
    obtain rfl := Option.some.inj e
    exact label_ne_of_sbtw k b h hi hj (by rw [hl]; rfl)
  · intro e
    obtain rfl := Option.some.inj e
    exact label_ne_of_sbtw k b h.cyclic_left hj hl (by rw [hi]; rfl)
  · intro e
    obtain rfl := Option.some.inj e
    exact label_ne_of_sbtw k b h.cyclic_right hl hi (by rw [hj]; rfl)

end Annulus

end FareySet
