/-
Caterpillars: flat tree claspers for the empty link with any number of nodes, laid out on the
hexagonal lattice.
-/
import Canon.Lemmas.Clasper.HexSurgery

/-!
# Caterpillars on the hexagonal lattice

The caterpillar with `m` nodes is a flat tree clasper in `ℝ × ℂ`, for the empty link.  Its nodes
`0, …, m - 1` lie along a zigzag line on the hexagonal lattice; the node `j` is joined at its
slot `0` to the node before it, at one of its other two slots to the node after it, and at the
remaining slot to a disk-leaf of its own.  The node `0` is joined to the root, which is a leaf or
a disk-leaf, and the node `m - 1` to one more disk-leaf, the far end.  Without nodes the
caterpillar is an edge from the root to the far end.

The constituents are numbered as follows: the root is the leaf `0` if `nl = 1`, and the
disk-leaf `m + 1` if `nr = 1`, where `nl + nr = 1`; the disk-leaf `j < m` is the one at the node
`j`, and the disk-leaf `m` is the far end.  The edge `j ≤ m` joins the node `j - 1` (the root if
`j = 0`) with the node `j` (the far end if `j = m`), and the edge `m + 1 + j` joins the node `j`
with its disk-leaf.  The end `false` of every edge is the one nearer to the root.

## Main definitions and results

* `Clasper.catEnds`, `Clasper.catDir`, `Clasper.catRe`, `Clasper.catIm`: the incidences and the
  charts, and `Clasper.isHexLayout_caterpillar`: they lay the caterpillar out on the lattice.
* `Clasper.caterpillar`: the caterpillar; `Clasper.isConnected_caterpillar_carrier`.
* `Clasper.catRank`, `Clasper.catRank_lt`: an order of the edges in which, at the end of an edge
  further from the root, all other edges come earlier.
* `Clasper.exists_isSurgeryMap_caterpillar`: for every `l ≥ 1` a caterpillar is a tame connected
  graph clasper for the empty link with at least one disk-leaf whose numbers of disk-leaves and
  of nodes add up to `l` (the surgeries on its edges are performed in the order `catRank`,
  `Clasper.exists_isSurgeryMap_hexLatticeClasper`).
-/

open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-! ### The incidences of the caterpillar -/

section Caterpillar

variable {nl nr : ℕ} (m : ℕ)

/-- The number of the edge at a place of the caterpillar with `m` nodes: the edge `0` at the
root, the edge `m + 1 + j` at the disk-leaf of the node `j`, the edge `m` at the far end; at the
node `j` the edge `j` at the slot `0`, the edge `j + 1` at the slot `1` or `2` according as `j` is
even or odd, and the edge `m + 1 + j` at the remaining slot. -/
def catEdge : Fin nl ⊕ Fin (m + 1 + nr) ⊕ Fin m × Fin 3 → ℕ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl d) => if (d : ℕ) < m then m + 1 + d else if (d : ℕ) = m then m else 0
  | Sum.inr (Sum.inr (j, s)) =>
    if (s : ℕ) = 0 then j else if (s : ℕ) = 1 + (j : ℕ) % 2 then j + 1 else m + 1 + j

/-- The end of its edge at a place of the caterpillar: `true` for the end further from the
root, that is, at the far end, at the disk-leaves of the nodes and at the slot `0` of a node. -/
def catSide : Fin nl ⊕ Fin (m + 1 + nr) ⊕ Fin m × Fin 3 → Bool
  | Sum.inl _ => false
  | Sum.inr (Sum.inl d) => decide ((d : ℕ) ≤ m)
  | Sum.inr (Sum.inr (_, s)) => decide ((s : ℕ) = 0)

/-- The numbers of the edges of the caterpillar with `m` nodes are less than `2 m + 1`. -/
theorem catEdge_lt (x : Fin nl ⊕ Fin (m + 1 + nr) ⊕ Fin m × Fin 3) : catEdge m x < 2 * m + 1 := by
  rcases x with l | d | ⟨j, s⟩
  · simp only [catEdge]; omega
  · have := d.isLt
    simp only [catEdge]; split_ifs <;> omega
  · have := j.isLt
    simp only [catEdge]; split_ifs <;> omega

/-- A place of the caterpillar is determined by the number of its edge and the end of that
edge. -/
theorem cat_injective (h : nl + nr = 1) {x y : Fin nl ⊕ Fin (m + 1 + nr) ⊕ Fin m × Fin 3}
    (he : catEdge m x = catEdge m y) (hs : catSide m x = catSide m y) : x = y := by
  rcases x with l | d | ⟨j, s⟩ <;> rcases y with l' | d' | ⟨j', s'⟩
  · have := l.isLt; have := l'.isLt
    exact congrArg _ (Fin.ext (by omega))
  · have := l.isLt; have := d'.isLt
    simp only [catEdge, catSide] at he hs
    have : ¬ (d' : ℕ) ≤ m := by simpa using hs.symm
    omega
  · have := j'.isLt
    simp only [catEdge, catSide] at he hs
    have : ¬ (s' : ℕ) = 0 := by simpa using hs.symm
    split_ifs at he; omega
  · have := l'.isLt; have := d.isLt
    simp only [catEdge, catSide] at he hs
    have : ¬ (d : ℕ) ≤ m := by simpa using hs
    omega
  · have := d.isLt; have := d'.isLt
    simp only [catEdge, catSide] at he hs
    have hs' : (d : ℕ) ≤ m ↔ (d' : ℕ) ≤ m := by simpa using hs
    refine congrArg _ (congrArg _ (Fin.ext ?_))
    split_ifs at he <;> omega
  · have := d.isLt; have := j'.isLt
    simp only [catEdge, catSide] at he hs
    have hs' : (d : ℕ) ≤ m ↔ (s' : ℕ) = 0 := by simpa using hs
    split_ifs at he <;> omega
  · have := j.isLt
    simp only [catEdge, catSide] at he hs
    have : ¬ (s : ℕ) = 0 := by simpa using hs
    split_ifs at he; omega
  · have := d'.isLt; have := j.isLt
    simp only [catEdge, catSide] at he hs
    have hs' : (s : ℕ) = 0 ↔ (d' : ℕ) ≤ m := by simpa using hs
    split_ifs at he <;> omega
  · have := j.isLt; have := j'.isLt; have := s.isLt; have := s'.isLt
    simp only [catEdge, catSide] at he hs
    have hs' : (s : ℕ) = 0 ↔ (s' : ℕ) = 0 := by simpa using hs
    have h1 : (j : ℕ) = j' ∧ (s : ℕ) = s' := by split_ifs at he <;> omega
    refine congrArg _ (congrArg _ (Prod.ext (Fin.ext h1.1) (Fin.ext h1.2)))

/-- The incidences of the caterpillar with `m` nodes: the place `x` is the end `catSide m x` of
the edge `catEdge m x`. -/
def catEnds (h : nl + nr = 1) :
    Fin nl ⊕ Fin (m + 1 + nr) ⊕ Fin m × Fin 3 ≃ Fin (2 * m + 1) × Bool :=
  Equiv.ofBijective (fun x => (⟨catEdge m x, catEdge_lt m x⟩, catSide m x))
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun x y hxy => cat_injective m h (congrArg (fun p => (p.1 : ℕ)) hxy)
        (congrArg Prod.snd hxy), by
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
        omega⟩)

/-- The directions of the charts of the caterpillar, in units of `60` degrees: the slot `0` of
the root points along the real axis, and the slot `0` of every other constituent points back
towards the root. -/
def catDir : Fin nl ⊕ Fin (m + 1 + nr) ⊕ Fin m → ℤ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl d) =>
    if (d : ℕ) < m then 4 - 3 * ((d : ℕ) % 2 : ℕ) else if (d : ℕ) = m then 3 - (m % 2 : ℕ) else 0
  | Sum.inr (Sum.inr j) => 3 - ((j : ℕ) % 2 : ℕ)

/-- The first lattice coordinate of the centres of the charts of the caterpillar: the root is
at the origin, and from one node to the next the zigzag line goes alternately down to the right
and to the right. -/
def catRe : Fin nl ⊕ Fin (m + 1 + nr) ⊕ Fin m → ℤ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl d) =>
    if (d : ℕ) < m then 3 + (d : ℕ) + ((d : ℕ) / 2 : ℕ) - 2 * ((d : ℕ) % 2 : ℕ)
    else if (d : ℕ) = m then 2 + m + (m / 2 : ℕ) else 0
  | Sum.inr (Sum.inr j) => 2 + (j : ℕ) + ((j : ℕ) / 2 : ℕ)

/-- The second lattice coordinate of the centres of the charts of the caterpillar. -/
def catIm : Fin nl ⊕ Fin (m + 1 + nr) ⊕ Fin m → ℤ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl d) =>
    if (d : ℕ) < m then 1 - (((d : ℕ) + 1) / 2 : ℕ) - 2 * ((d : ℕ) % 2 : ℕ)
    else if (d : ℕ) = m then -((m + 1) / 2 : ℕ) else 0
  | Sum.inr (Sum.inr j) => -(((j : ℕ) + 1) / 2 : ℕ)

/-- If the squared lattice distance `a² + 3 b²` is at most `10`, then `|a| ≤ 3`, `|b| ≤ 1`, and
`|a| ≤ 2` unless `b = 0`. -/
theorem lattice_le_ten {a b : ℤ} (h : a ^ 2 + 3 * b ^ 2 ≤ 10) :
    -3 ≤ a ∧ a ≤ 3 ∧ -1 ≤ b ∧ b ≤ 1 ∧ (b = 0 ∨ (-2 ≤ a ∧ a ≤ 2)) := by
  have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith
  have ha : -3 ≤ a ∧ a ≤ 3 := by constructor <;> nlinarith
  refine ⟨ha.1, ha.2, hb.1, hb.2, ?_⟩
  by_cases hb0 : b = 0
  · exact Or.inl hb0
  · right
    have hb2 : 1 ≤ b ^ 2 := by
      rcases lt_or_gt_of_ne hb0 with h' | h' <;> nlinarith
    constructor <;> nlinarith

/-- Two places at different ends of edges: exactly one of them is at the end further from the
root. -/
theorem catSide_ne_iff {x y : Fin nl ⊕ Fin (m + 1 + nr) ⊕ Fin m × Fin 3}
    (hs : catSide m x ≠ catSide m y) : catSide m x = true ↔ ¬ catSide m y = true := by
  cases hx : catSide m x <;> cases hy : catSide m y <;> simp_all

/-- The coordinates of the sixth roots of unity, case by case. -/
theorem hexRe_hexIm_cases (k : ℤ) :
    (k % 6 = 0 ∧ hexRe k = 2 ∧ hexIm k = 0) ∨ (k % 6 = 1 ∧ hexRe k = 1 ∧ hexIm k = 1) ∨
    (k % 6 = 2 ∧ hexRe k = -1 ∧ hexIm k = 1) ∨ (k % 6 = 3 ∧ hexRe k = -2 ∧ hexIm k = 0) ∨
    (k % 6 = 4 ∧ hexRe k = -1 ∧ hexIm k = -1) ∨ (k % 6 = 5 ∧ hexRe k = 1 ∧ hexIm k = -1) := by
  unfold hexRe hexIm
  split_ifs <;> omega

/-- The charts at the two ends of every edge of the caterpillar fit together. -/
theorem cat_hexFit (h : nl + nr = 1) (x y : Fin nl ⊕ Fin (m + 1 + nr) ⊕ Fin m × Fin 3)
    (hxy : x ≠ y) (he : (catEnds m h x).1 = (catEnds m h y).1) :
    HexFit (catDir m) (catRe m) (catIm m) x y := by
  have he' : catEdge m x = catEdge m y := congrArg Fin.val he
  have hs := catSide_ne_iff m fun hs => hxy (cat_injective m h he' hs)
  have hc := hexRe_hexIm_cases
    (catDir m (endConstituent y) + 2 * ((endSlot y : ℕ) : ℤ))
  unfold HexFit
  generalize hexRe (catDir m (endConstituent y) + 2 * ((endSlot y : ℕ) : ℤ)) = R at hc ⊢
  generalize hexIm (catDir m (endConstituent y) + 2 * ((endSlot y : ℕ) : ℤ)) = J at hc ⊢
  clear he hxy
  rcases x with l | d | ⟨j, s⟩ <;> rcases y with l' | d' | ⟨j', s'⟩
  · simp [catSide] at hs
  -- in the other cases: unfold the data at the two places and check that the charts fit
  all_goals
    try have := l.isLt
    try have := l'.isLt
    simp only [catEdge, catSide, decide_eq_true_eq, Bool.false_eq_true, false_iff,
      not_not, endConstituent, endSlot, Sum.map_inl, Sum.map_inr,
      Sum.elim_inl, Sum.elim_inr, id, catDir, catRe, catIm] at *
    refine ⟨?_, ?_, ?_⟩ <;> split_ifs at * <;> omega

/-- Two places of the caterpillar with the same number of the edge give joined constituents. -/
theorem cat_isJoined (h : nl + nr = 1) {x y : Fin nl ⊕ Fin (m + 1 + nr) ⊕ Fin m × Fin 3}
    (he : catEdge m x = catEdge m y) :
    IsJoined (catEnds m h) (endConstituent x) (endConstituent y) :=
  ⟨x, y, Fin.ext he, rfl, rfl⟩

/-- Two different constituents of the caterpillar whose centres are neighbours in the lattice
are joined by an edge. -/
theorem cat_isJoined_of_le (h : nl + nr = 1) (c c' : Fin nl ⊕ Fin (m + 1 + nr) ⊕ Fin m)
    (hcc : c ≠ c') (hle : (catRe m c - catRe m c') ^ 2 + 3 * (catIm m c - catIm m c') ^ 2 ≤ 10) :
    IsJoined (catEnds m h) c c' := by
  have hf := lattice_le_ten hle
  clear hle
  have hm := Nat.mod_two_eq_zero_or_one m
  rcases c with l | d | j <;> rcases c' with l' | d' | j'
  · have := l.isLt; have := l'.isLt
    exact absurd (congrArg Sum.inl (Fin.ext (by omega))) hcc
  · have := l.isLt; have := d'.isLt
    simp only [catRe, catIm] at hf
    rcases hm with hm | hm <;> rcases Nat.mod_two_eq_zero_or_one (d' : ℕ) with hq | hq <;>
      split_ifs at hf <;> first
      | omega
      | (refine cat_isJoined m h (x := Sum.inl l) (y := Sum.inr (Sum.inl d')) ?_
         simp only [catEdge]; split_ifs; omega)
  · have := l.isLt; have := j'.isLt
    simp only [catRe, catIm] at hf
    rcases Nat.mod_two_eq_zero_or_one (j' : ℕ) with hq | hq <;>
      (refine cat_isJoined m h (x := Sum.inl l) (y := Sum.inr (Sum.inr (j', 0))) ?_
       simp only [catEdge, Fin.val_zero, if_true]; omega)
  · have := l'.isLt; have := d.isLt
    simp only [catRe, catIm] at hf
    rcases hm with hm | hm <;> rcases Nat.mod_two_eq_zero_or_one (d : ℕ) with hp | hp <;>
      split_ifs at hf <;> first
      | omega
      | (refine cat_isJoined m h (x := Sum.inr (Sum.inl d)) (y := Sum.inl l') ?_
         simp only [catEdge]; split_ifs; omega)
  · have := d.isLt; have := d'.isLt
    have hne : (d : ℕ) ≠ d' := fun e => hcc (congrArg _ (congrArg _ (Fin.ext e)))
    simp only [catRe, catIm] at hf
    rcases hm with hm | hm <;> rcases Nat.mod_two_eq_zero_or_one (d : ℕ) with hp | hp <;>
      rcases Nat.mod_two_eq_zero_or_one (d' : ℕ) with hq | hq <;>
      split_ifs at hf <;> first
      | omega
      | (refine cat_isJoined m h (x := Sum.inr (Sum.inl d)) (y := Sum.inr (Sum.inl d')) ?_
         simp only [catEdge]; split_ifs; omega)
  · have := d.isLt; have := j'.isLt
    simp only [catRe, catIm] at hf
    rcases hm with hm | hm <;> rcases Nat.mod_two_eq_zero_or_one (d : ℕ) with hp | hp <;>
      rcases Nat.mod_two_eq_zero_or_one (j' : ℕ) with hq | hq <;>
      split_ifs at hf <;> first
      | omega
      | (refine cat_isJoined m h (x := Sum.inr (Sum.inl d))
          (y := Sum.inr (Sum.inr (j', ⟨2 - (j' : ℕ) % 2, by omega⟩))) ?_
         simp only [catEdge]; split_ifs <;> omega)
      | (refine cat_isJoined m h (x := Sum.inr (Sum.inl d))
          (y := Sum.inr (Sum.inr (j', ⟨1 + (j' : ℕ) % 2, by omega⟩))) ?_
         simp only [catEdge]; split_ifs <;> omega)
      | (refine cat_isJoined m h (x := Sum.inr (Sum.inl d)) (y := Sum.inr (Sum.inr (j', 0))) ?_
         simp only [catEdge, Fin.val_zero]; split_ifs; omega)
  · have := l'.isLt; have := j.isLt
    simp only [catRe, catIm] at hf
    rcases Nat.mod_two_eq_zero_or_one (j : ℕ) with hp | hp <;>
      (refine cat_isJoined m h (x := Sum.inr (Sum.inr (j, 0))) (y := Sum.inl l') ?_
       simp only [catEdge, Fin.val_zero, if_true]; omega)
  · have := d'.isLt; have := j.isLt
    simp only [catRe, catIm] at hf
    rcases hm with hm | hm <;> rcases Nat.mod_two_eq_zero_or_one (j : ℕ) with hp | hp <;>
      rcases Nat.mod_two_eq_zero_or_one (d' : ℕ) with hq | hq <;>
      split_ifs at hf <;> first
      | omega
      | (refine cat_isJoined m h (y := Sum.inr (Sum.inl d'))
          (x := Sum.inr (Sum.inr (j, ⟨2 - (j : ℕ) % 2, by omega⟩))) ?_
         simp only [catEdge]; split_ifs <;> omega)
      | (refine cat_isJoined m h (y := Sum.inr (Sum.inl d'))
          (x := Sum.inr (Sum.inr (j, ⟨1 + (j : ℕ) % 2, by omega⟩))) ?_
         simp only [catEdge]; split_ifs <;> omega)
      | (refine cat_isJoined m h (y := Sum.inr (Sum.inl d')) (x := Sum.inr (Sum.inr (j, 0))) ?_
         simp only [catEdge, Fin.val_zero]; split_ifs <;> omega)
  · have := j.isLt; have := j'.isLt
    have hne : (j : ℕ) ≠ j' := fun e => hcc (congrArg _ (congrArg _ (Fin.ext e)))
    simp only [catRe, catIm] at hf
    have key : (j' : ℕ) = j + 1 ∨ (j : ℕ) = j' + 1 := by
      rcases Nat.mod_two_eq_zero_or_one (j : ℕ) with hp | hp <;>
        rcases Nat.mod_two_eq_zero_or_one (j' : ℕ) with hq | hq <;> omega
    rcases key with key | key
    · refine cat_isJoined m h (x := Sum.inr (Sum.inr (j, ⟨1 + (j : ℕ) % 2, by omega⟩)))
        (y := Sum.inr (Sum.inr (j', 0))) ?_
      simp only [catEdge, Fin.val_zero]; split_ifs <;> omega
    · refine cat_isJoined m h (x := Sum.inr (Sum.inr (j, 0)))
        (y := Sum.inr (Sum.inr (j', ⟨1 + (j' : ℕ) % 2, by omega⟩))) ?_
      simp only [catEdge, Fin.val_zero]; split_ifs <;> omega

/-- The charts of the caterpillar are laid out on the hexagonal lattice. -/
theorem isHexLayout_caterpillar (h : nl + nr = 1) :
    IsHexLayout (catEnds m h) (catDir m) (catRe m) (catIm m) :=
  ⟨cat_hexFit m h, cat_isJoined_of_le m h⟩

/-- Every node of the caterpillar is reached from the disk-leaf at its far end through
constituents joined by edges. -/
theorem cat_reach_node (h : nl + nr = 1) (j : Fin m) :
    Relation.ReflTransGen (IsJoined (catEnds m h))
      (Sum.inr (Sum.inl ⟨m, by omega⟩)) (Sum.inr (Sum.inr j)) := by
  have key : ∀ (i : ℕ) (j : Fin m), (j : ℕ) + i + 1 = m →
      Relation.ReflTransGen (IsJoined (catEnds m h))
        (Sum.inr (Sum.inl ⟨m, by omega⟩)) (Sum.inr (Sum.inr j)) := by
    intro i
    induction i with
    | zero =>
      intro j hj
      refine Relation.ReflTransGen.single (cat_isJoined m h (x := Sum.inr (Sum.inl ⟨m, by omega⟩))
        (y := Sum.inr (Sum.inr (j, ⟨1 + (j : ℕ) % 2, by omega⟩))) ?_)
      simp only [catEdge]; split_ifs <;> omega
    | succ i ih =>
      intro j hj
      refine (ih ⟨(j : ℕ) + 1, by omega⟩ (by simp only; omega)).tail
        (cat_isJoined m h (x := Sum.inr (Sum.inr (⟨(j : ℕ) + 1, by omega⟩, 0)))
          (y := Sum.inr (Sum.inr (j, ⟨1 + (j : ℕ) % 2, by omega⟩))) ?_)
      simp only [catEdge, Fin.val_zero]; split_ifs <;> omega
  have := j.isLt
  exact key (m - 1 - j) j (by omega)

/-- Every constituent of the caterpillar is reached from the disk-leaf at its far end through
constituents joined by edges. -/
theorem cat_reach (h : nl + nr = 1) (c : Fin nl ⊕ Fin (m + 1 + nr) ⊕ Fin m) :
    Relation.ReflTransGen (IsJoined (catEnds m h)) (Sum.inr (Sum.inl ⟨m, by omega⟩)) c := by
  -- the root, as the place `x` of an end of the edge `0`
  have root : ∀ x : Fin nl ⊕ Fin (m + 1 + nr) ⊕ Fin m × Fin 3, catEdge m x = 0 →
      Relation.ReflTransGen (IsJoined (catEnds m h)) (Sum.inr (Sum.inl ⟨m, by omega⟩))
        (endConstituent x) := by
    intro x hx
    rcases Nat.eq_zero_or_pos m with hm | hm
    · refine Relation.ReflTransGen.single
        (cat_isJoined m h (x := Sum.inr (Sum.inl ⟨m, by omega⟩)) (y := x) ?_)
      rw [hx]
      simp only [catEdge]; split_ifs <;> omega
    · refine (cat_reach_node m h ⟨0, hm⟩).tail
        (cat_isJoined m h (x := Sum.inr (Sum.inr (⟨0, hm⟩, 0))) (y := x) ?_)
      rw [hx]
      simp only [catEdge, Fin.val_zero, if_true]
  rcases c with l | d | j
  · exact root (Sum.inl l) rfl
  · have := d.isLt
    rcases lt_trichotomy (d : ℕ) m with hd | hd | hd
    · refine (cat_reach_node m h ⟨d, hd⟩).tail
        (cat_isJoined m h (x := Sum.inr (Sum.inr (⟨d, hd⟩, ⟨2 - (d : ℕ) % 2, by omega⟩)))
          (y := Sum.inr (Sum.inl d)) ?_)
      simp only [catEdge]; split_ifs <;> omega
    · have hd' : d = ⟨m, by omega⟩ := Fin.ext hd
      rw [hd']
    · refine root (Sum.inr (Sum.inl d)) ?_
      simp only [catEdge]; split_ifs <;> omega
  · exact cat_reach_node m h j

/-- The order of the surgeries on the edges of the caterpillar: first the edges to the side
disk-leaves, then the edges along the caterpillar, from its far end to the root. -/
def catRank (e : Fin (2 * m + 1)) : ℕ := if (e : ℕ) ≤ m then 2 * m - e else e - (m + 1)

/-- Different edges of the caterpillar have different places in the order of the surgeries. -/
theorem catRank_injective : Function.Injective (catRank m) := by
  intro e e' he
  have := e.isLt; have := e'.isLt
  simp only [catRank] at he
  exact Fin.ext (by split_ifs at he <;> omega)

/-- At the end of an edge of the caterpillar further from the root, the other edges come earlier
in the order of the surgeries. -/
theorem catRank_lt (h : nl + nr = 1) (x y : Fin nl ⊕ Fin (m + 1 + nr) ⊕ Fin m × Fin 3)
    (hy : (catEnds m h y).2 = true) (hne : (catEnds m h x).1 ≠ (catEnds m h y).1)
    (hc : endConstituent x = endConstituent y) :
    catRank m (catEnds m h x).1 < catRank m (catEnds m h y).1 := by
  have hne' : catEdge m x ≠ catEdge m y := fun e => hne (Fin.ext e)
  have hy' : catSide m y = true := hy
  show (if catEdge m x ≤ m then 2 * m - catEdge m x else catEdge m x - (m + 1)) <
    if catEdge m y ≤ m then 2 * m - catEdge m y else catEdge m y - (m + 1)
  rcases x with l | d | ⟨j, s⟩ <;> rcases y with l' | d' | ⟨j', s'⟩ <;>
    simp only [endConstituent, Sum.map_inl, Sum.map_inr, id, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq] at hc
  · simp [catSide] at hy'
  · subst hc
    exact absurd rfl hne'
  · subst hc
    have := j.isLt; have := s.isLt
    simp only [catEdge, catSide, decide_eq_true_eq] at hne' hy' ⊢
    split_ifs at hne' ⊢ <;> omega

end Caterpillar

/-- The caterpillar with `m` nodes: the flat tree clasper in `ℝ × ℂ`, for the empty link, whose
nodes lie along a zigzag line on the hexagonal lattice, each joined to the next one and carrying
a disk-leaf at its third slot; the first node is joined to the root, which is a leaf if `nl = 1`
and a disk-leaf if `nr = 1`, and the last node is joined to one more disk-leaf.  Without nodes it
is an edge from the root to a disk-leaf. -/
def caterpillar (m : ℕ) {nl nr : ℕ} (h : nl + nr = 1) : GraphClasper stdOr (∅ : Set (ℝ × ℂ)) :=
  hexLatticeClasper ∅ (catEnds m h) (catDir m) (catRe m) (catIm m) (isHexLayout_caterpillar m h)
    (fun _ _ _ => id) (fun _ _ _ => id) fun _ => ⟨∅, by simp, by simp⟩

/-- The surface of the caterpillar is connected. -/
theorem isConnected_caterpillar_carrier (m : ℕ) {nl nr : ℕ} (h : nl + nr = 1) :
    IsConnected (caterpillar m h).carrier := by
  let c : Fin nl ⊕ Fin (m + 1 + nr) ⊕ Fin m := Sum.inr (Sum.inl ⟨m, by omega⟩)
  exact ⟨⟨hexChart (catDir m c) (catRe m c) (catIm m c) (slotRot 0 (0, 2)),
    Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2
      ⟨(⟨m, by omega⟩ : Fin (m + 1 + nr)), _, (slotRot_two_mem_stdAnnulus 0).1, rfl⟩)))⟩,
    isPreconnected_carrier_hexLatticeClasper c (cat_reach m h)⟩

/-- **Tame tree claspers of every degree.**  For every `l ≥ 1` there is a connected graph clasper
for the empty link in `ℝ × ℂ`, with at least one disk-leaf, whose numbers of disk-leaves and of
nodes add up to `l`, and which is tame: a caterpillar, with a leaf as its root if `l` is odd and
with disk-leaves only if `l` is even. -/
theorem exists_isSurgeryMap_caterpillar (l : ℕ) (hl : 1 ≤ l) :
    ∃ (T : GraphClasper stdOr (∅ : Set (ℝ × ℂ))) (f : ℝ × ℂ → ℝ × ℂ),
      T.IsSurgeryMap f ∧ IsConnected T.carrier ∧ 1 ≤ T.numDiskLeaves ∧
        T.numDiskLeaves + T.numNodes = l := by
  obtain ⟨m, nl, nr, h, rfl⟩ : ∃ m nl nr : ℕ, nl + nr = 1 ∧ m + 1 + nr + m = l := by
    rcases Nat.even_or_odd' l with ⟨q, rfl | rfl⟩
    · exact ⟨q - 1, 0, 1, rfl, by omega⟩
    · exact ⟨q, 1, 0, rfl, by omega⟩
  obtain ⟨f, hf⟩ : ∃ f, (caterpillar m h).IsSurgeryMap f :=
    exists_isSurgeryMap_hexLatticeClasper (catRank m) (catRank_injective m) (fun _ => rfl)
      (catRank_lt m h)
  have hd : 1 ≤ m + 1 + nr := by omega
  exact ⟨caterpillar m h, f, hf, isConnected_caterpillar_carrier m h, hd, rfl⟩

end Clasper
