/-
Chains of absorptions of boxes with integer corners, with decidable conditions.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.Clasp.Pinch
import Mathlib.Algebra.Order.Round

/-!
# Moves of boxes

A point of the line has the class `⌊x⌋ + ⌈x⌉`: twice itself at an integer, odd between two.  So
closed, open and half open intervals with integer ends are the intervals of classes, and whether a
box is covered by boxes or meets one is decided by subtracting boxes of classes.  A move absorbs a
box attached to a union of boxes along chosen sides; that the move is allowed is decidable.

## Main definitions

* `FiniteTypeFoundations.Clasp.Move`, `Move.IsAllowed`: the moves.

## Main results

* `FiniteTypeFoundations.Clasp.exists_homeomorph_moves`: a chain of allowed moves.
-/

open Set Topology

noncomputable section

namespace FiniteTypeFoundations

namespace Clasp

/-- Three intervals of integers. -/
abbrev Box : Type :=
  (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)

/-- The class of a point of the line. -/
def cls (x : ℝ) : ℤ :=
  ⌊x⌋ + ⌈x⌉

/-- The points whose classes lie in an interval. -/
def InIv (i : ℤ × ℤ) (x : ℝ) : Prop :=
  i.1 ≤ cls x ∧ cls x ≤ i.2

/-- The points whose classes lie in a box. -/
def boxSet (b : Box) : Set (ℝ × ℝ × ℝ) :=
  {p | InIv b.1 p.1 ∧ InIv b.2.1 p.2.1 ∧ InIv b.2.2 p.2.2}

/-- The union of boxes of classes. -/
def boxes (L : List Box) : Set (ℝ × ℝ × ℝ) :=
  {p | ∃ b ∈ L, p ∈ boxSet b}

theorem two_mul_le_cls {n : ℤ} {x : ℝ} : 2 * n ≤ cls x ↔ (n : ℝ) ≤ x := by
  rw [cls]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hc
    rw [not_le] at hc
    have h1 : ⌊x⌋ < n := Int.floor_lt.2 hc
    have h2 : ⌈x⌉ ≤ n := Int.ceil_le.2 hc.le
    linarith
  · have h1 : n ≤ ⌊x⌋ := Int.le_floor.2 h
    have h2 : n ≤ ⌈x⌉ := h1.trans (Int.floor_le_ceil x)
    linarith

theorem two_mul_lt_cls {n : ℤ} {x : ℝ} : 2 * n < cls x ↔ (n : ℝ) < x := by
  rw [cls]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hc
    rw [not_lt] at hc
    have h1 : ⌈x⌉ ≤ n := Int.ceil_le.2 hc
    have h2 : ⌊x⌋ ≤ n := (Int.floor_le_ceil x).trans h1
    linarith
  · have h1 : n < ⌈x⌉ := Int.lt_ceil.2 h
    have h2 : n ≤ ⌊x⌋ := Int.le_floor.2 h.le
    linarith

theorem cls_le_two_mul {n : ℤ} {x : ℝ} : cls x ≤ 2 * n ↔ x ≤ (n : ℝ) := by
  rw [← not_lt, two_mul_lt_cls, not_lt]

theorem cls_lt_two_mul {n : ℤ} {x : ℝ} : cls x < 2 * n ↔ x < (n : ℝ) := by
  rw [← not_le, two_mul_le_cls, not_le]

/-- The classes of the closed interval with the ends `i`. -/
def doubleIv (i : ℤ × ℤ) : ℤ × ℤ :=
  (2 * i.1, 2 * i.2)

/-- The classes of the closed box with the corners `b`. -/
def double (b : Box) : Box :=
  (doubleIv b.1, doubleIv b.2.1, doubleIv b.2.2)

theorem inIv_doubleIv {i : ℤ × ℤ} {x : ℝ} : InIv (doubleIv i) x ↔ x ∈ Icc (i.1 : ℝ) i.2 := by
  rw [InIv, doubleIv, two_mul_le_cls, cls_le_two_mul, mem_Icc]

theorem boxSet_double (b : Box) : boxSet (double b) =
    Icc (b.1.1 : ℝ) b.1.2 ×ˢ Icc (b.2.1.1 : ℝ) b.2.1.2 ×ˢ Icc (b.2.2.1 : ℝ) b.2.2.2 := by
  ext p
  show _ ∧ _ ∧ _ ↔ _
  simp only [double, inIv_doubleIv, mem_prod]

theorem isClosed_boxes_double (L : List Box) : IsClosed (boxes (L.map double)) := by
  have e : boxes (L.map double) = ⋃ b ∈ {b | b ∈ L}, boxSet (double b) := by
    ext p
    simp only [boxes, List.mem_map, exists_exists_and_eq_and, mem_iUnion, exists_prop]
    rfl
  rw [e]
  refine L.finite_toSet.isClosed_biUnion fun b _ => ?_
  rw [boxSet_double]
  exact isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)

theorem boxes_double_cons (b : Box) (L : List Box) :
    boxes ((b :: L).map double) = boxSet (double b) ∪ boxes (L.map double) := by
  ext p
  show (∃ c ∈ double b :: L.map double, p ∈ boxSet c) ↔ _
  rw [List.exists_mem_cons_iff]
  rfl

/-- Two boxes of classes meet. -/
def meets (b c : Box) : Bool :=
  decide (max b.1.1 c.1.1 ≤ min b.1.2 c.1.2) && decide (max b.2.1.1 c.2.1.1 ≤ min b.2.1.2 c.2.1.2)
    && decide (max b.2.2.1 c.2.2.1 ≤ min b.2.2.2 c.2.2.2)

theorem meets_of_mem {b c : Box} {p : ℝ × ℝ × ℝ} (hb : p ∈ boxSet b) (hc : p ∈ boxSet c) :
    meets b c = true := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := hb
  obtain ⟨⟨c1, c2⟩, ⟨c3, c4⟩, c5, c6⟩ := hc
  simp only [meets, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨(max_le a1 c1).trans (le_min a2 c2), (max_le a3 c3).trans (le_min a4 c4)⟩,
    (max_le a5 c5).trans (le_min a6 c6)⟩

/-- The pieces of an interval below, inside and above another one. -/
def splitIv (i j : ℤ × ℤ) : List (ℤ × ℤ) × (ℤ × ℤ) :=
  ([(i.1, min i.2 (j.1 - 1)), (max i.1 (j.2 + 1), i.2)].filter fun k => decide (k.1 ≤ k.2),
    (max i.1 j.1, min i.2 j.2))

theorem mem_splitIv {i : ℤ × ℤ} (j : ℤ × ℤ) {x : ℝ} (h : InIv i x) :
    (∃ k ∈ (splitIv i j).1, InIv k x) ∨ InIv j x ∧ InIv (splitIv i j).2 x := by
  obtain ⟨h0, h1⟩ := h
  simp only [InIv, splitIv, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
    decide_eq_true_eq, max_le_iff, le_min_iff]
  rcases le_or_gt (cls x) (j.1 - 1) with hl | hl
  · exact Or.inl ⟨_, ⟨Or.inl rfl, le_min (h0.trans h1) (h0.trans hl)⟩, h0, le_min h1 hl⟩
  rcases le_or_gt (j.2 + 1) (cls x) with hr | hr
  · exact Or.inl ⟨_, ⟨Or.inr rfl, max_le (h0.trans h1) (hr.trans h1)⟩, max_le h0 hr, h1⟩
  exact Or.inr ⟨⟨by omega, by omega⟩, ⟨h0, by omega⟩, h1, by omega⟩

/-- The part of a box of classes outside another one, as boxes: the box itself when the two
do not meet. -/
def subBox (b c : Box) : List Box :=
  if meets b c then
    ((splitIv b.1 c.1).1.map fun k => (k, b.2.1, b.2.2)) ++
      ((splitIv b.2.1 c.2.1).1.map fun k => ((splitIv b.1 c.1).2, k, b.2.2)) ++
      ((splitIv b.2.2 c.2.2).1.map fun k => ((splitIv b.1 c.1).2, (splitIv b.2.1 c.2.1).2, k))
  else [b]

theorem mem_subBox {b : Box} (c : Box) {p : ℝ × ℝ × ℝ} (h : p ∈ boxSet b) :
    (∃ x ∈ subBox b c, p ∈ boxSet x) ∨ p ∈ boxSet c := by
  by_cases hm : meets b c = true
  swap
  · exact Or.inl ⟨b, by simp [subBox, hm], h⟩
  obtain ⟨h0, h1, h2⟩ := h
  rcases mem_splitIv c.1 h0 with ⟨k, hk, hkx⟩ | ⟨hc0, hm0⟩
  · exact Or.inl ⟨(k, b.2.1, b.2.2), by simp [subBox, hm, hk], hkx, h1, h2⟩
  rcases mem_splitIv c.2.1 h1 with ⟨k, hk, hkx⟩ | ⟨hc1, hm1⟩
  · exact Or.inl ⟨((splitIv b.1 c.1).2, k, b.2.2), by simp [subBox, hm, hk], hm0, hkx, h2⟩
  rcases mem_splitIv c.2.2 h2 with ⟨k, hk, hkx⟩ | ⟨hc2, -⟩
  · exact Or.inl ⟨((splitIv b.1 c.1).2, (splitIv b.2.1 c.2.1).2, k), by simp [subBox, hm, hk],
      hm0, hm1, hkx⟩
  exact Or.inr ⟨hc0, hc1, hc2⟩

/-- The first boxes of classes are covered by the second ones. -/
def covers : List Box → List Box → Bool
  | bs, [] => bs.isEmpty
  | bs, c :: cs => covers (bs.flatMap fun b => subBox b c) cs

theorem subset_of_covers : ∀ {cs bs : List Box}, covers bs cs = true → boxes bs ⊆ boxes cs
  | [], bs, h => by
    rw [covers, List.isEmpty_iff] at h
    subst h
    rintro p ⟨b, hb, -⟩
    simp at hb
  | c :: cs, bs, h => by
    rintro p ⟨b, hb, hp⟩
    rcases mem_subBox c hp with ⟨x, hx, hpx⟩ | hpc
    · obtain ⟨d, hd, hpd⟩ :=
        subset_of_covers (cs := cs) (bs := bs.flatMap fun b => subBox b c) h (show p ∈ boxes (bs.flatMap fun b => subBox b c) from
          ⟨x, List.mem_flatMap.2 ⟨b, hb, hx⟩, hpx⟩)
      exact ⟨d, List.mem_cons_of_mem _ hd, hpd⟩
    · exact ⟨c, List.mem_cons_self, hpc⟩

/-- A box of classes misses boxes. -/
def misses (b : Box) (L : List Box) : Bool :=
  L.all fun c => !meets b c

theorem notMem_of_misses {b : Box} {L : List Box} (h : misses b L = true) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ boxSet b) : p ∉ boxes L := by
  rintro ⟨c, hc, hpc⟩
  have := List.all_eq_true.1 h c hc
  rw [meets_of_mem hp hpc] at this
  simp at this

/-! ### The moves -/

/-- The attached sides of a box along one axis. -/
inductive Side : Type
  | none
  | low
  | high
  | both
  deriving DecidableEq

/-- The orientation of an axis for the normal form. -/
def Side.orient : Side → ℤ
  | .low => -1
  | _ => 1

/-- The normal form of an axis. -/
def Side.attach : Side → Attach
  | .none => .free
  | .both => .both
  | _ => .high

/-- The classes over an axis of the neighbourhood of the free faces, off the attached ones. -/
def Side.freeIv : Side → ℤ × ℤ → ℤ × ℤ
  | .none, i => (2 * (i.1 - 1), 2 * (i.2 + 1))
  | .low, i => (2 * i.1 + 1, 2 * (i.2 + 1))
  | .high, i => (2 * (i.1 - 1), 2 * i.2 - 1)
  | .both, i => (2 * i.1 + 1, 2 * i.2 - 1)

/-- The classes over an axis of the box without its attached faces. -/
def Side.innerIv : Side → ℤ × ℤ → ℤ × ℤ
  | .none, i => (2 * i.1, 2 * i.2)
  | .low, i => (2 * i.1 + 1, 2 * i.2)
  | .high, i => (2 * i.1, 2 * i.2 - 1)
  | .both, i => (2 * i.1 + 1, 2 * i.2 - 1)

/-- The classes over an axis of the neighbourhood of the attached faces, off the free ones. -/
def Side.boundIv : Side → ℤ × ℤ → ℤ × ℤ
  | .none, i => (2 * i.1 + 1, 2 * i.2 - 1)
  | .low, i => (2 * (i.1 - 1), 2 * i.2 - 1)
  | .high, i => (2 * i.1 + 1, 2 * (i.2 + 1))
  | .both, i => (2 * (i.1 - 1), 2 * (i.2 + 1))

/-- The coordinate of an axis in the normal form. -/
def normCoord (σ : Side) (i : ℤ × ℤ) (x : ℝ) : ℝ :=
  σ.orient * ((2 * x - (i.1 + i.2)) / (i.2 - i.1))

theorem normCoord_conditions (σ : Side) {i : ℤ × ℤ} (hi : i.1 < i.2) {η x : ℝ}
    (hη : 5 * η * (i.2 - i.1) ≤ 4) :
    ((σ.attach.BoundStrict (normCoord σ i x) ∧ |normCoord σ i x| ≤ 1 + 5 / 2 * η) →
        InIv (σ.freeIv i) x) ∧
      ((σ.attach.FreeStrict (normCoord σ i x) ∧ |normCoord σ i x| ≤ 1 + 5 / 2 * η) →
        InIv (σ.boundIv i) x) ∧
      (InIv (σ.innerIv i) x → 0 ≤ η →
        σ.attach.BoundStrict (normCoord σ i x) ∧ |normCoord σ i x| ≤ 1 + 5 / 2 * η) ∧
      (|normCoord σ i x| ≤ 1 ↔ InIv (doubleIv i) x) := by
  have hw : (0 : ℝ) < (i.2 : ℝ) - i.1 := by exact_mod_cast sub_pos.2 hi
  have hodd : ∀ n : ℤ, (2 * n + 1 ≤ cls x ↔ (n : ℝ) < x) ∧ (cls x ≤ 2 * n - 1 ↔ x < (n : ℝ)) :=
    fun n => ⟨Int.add_one_le_iff.trans two_mul_lt_cls,
      Int.le_sub_one_iff.trans cls_lt_two_mul⟩
  set u := (2 * x - ((i.1 : ℝ) + i.2)) / ((i.2 : ℝ) - i.1) with hu
  have e : x = ((i.1 : ℝ) + i.2) / 2 + u * ((i.2 - i.1) / 2) := by
    rw [hu]; field_simp; ring
  have k1 : |u| ≤ 1 + 5 / 2 * η → ((i.1 : ℝ) - 1 ≤ x ∧ x ≤ (i.2 : ℝ) + 1) := fun h => by
    rw [abs_le] at h
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right h.1 hw.le,
      mul_le_mul_of_nonneg_right h.2 hw.le]
  have k2 : (-1 < u ↔ (i.1 : ℝ) < x) := by constructor <;> intro h <;> nlinarith
  have k3 : (u < 1 ↔ x < (i.2 : ℝ)) := by constructor <;> intro h <;> nlinarith
  have k4 : (-1 ≤ u ↔ (i.1 : ℝ) ≤ x) := by constructor <;> intro h <;> nlinarith
  have k5 : (u ≤ 1 ↔ x ≤ (i.2 : ℝ)) := by constructor <;> intro h <;> nlinarith
  cases σ <;>
    simp only [normCoord, Side.orient, Side.attach, Side.freeIv, Side.boundIv, Side.innerIv,
      Int.reduceNeg, Int.cast_neg, Int.cast_one, neg_mul, one_mul, ← hu, Attach.BoundStrict,
      Attach.FreeStrict, InIv, doubleIv, two_mul_le_cls, cls_le_two_mul, (hodd _).1, (hodd _).2,
      Int.cast_add, Int.cast_sub, true_and, abs_neg]
  all_goals
    simp only [abs_lt, abs_le]
    refine ⟨fun h => ?_, fun h => ?_, fun h hη0 => ?_, ?_⟩
    pick_goal 4
    · exact ⟨fun h => ⟨k4.1 (by linarith), k5.1 (by linarith)⟩,
        fun h => ⟨by linarith [k4.2 h.1, k5.2 h.2], by linarith [k4.2 h.1, k5.2 h.2]⟩⟩
  case none.refine_1 => exact k1 (abs_le.2 h)
  case none.refine_2 => exact ⟨k2.1 h.1.1, k3.1 h.1.2⟩
  case none.refine_3 => exact ⟨by linarith [k4.2 h.1], by linarith [k5.2 h.2]⟩
  case low.refine_1 => exact ⟨k2.1 (by linarith [h.1]), (k1 (abs_le.2 h.2)).2⟩
  case low.refine_2 => exact ⟨(k1 (abs_le.2 h.2)).1, k3.1 (by linarith [h.1])⟩
  case low.refine_3 =>
    exact ⟨by linarith [k2.2 h.1], by linarith [k2.2 h.1], by linarith [k5.2 h.2]⟩
  case high.refine_1 => exact ⟨(k1 (abs_le.2 h.2)).1, k3.1 h.1⟩
  case high.refine_2 => exact ⟨k2.1 h.1, (k1 (abs_le.2 h.2)).2⟩
  case high.refine_3 => exact ⟨k3.2 h.2, by linarith [k4.2 h.1], by linarith [k3.2 h.2]⟩
  case both.refine_1 => exact ⟨k2.1 h.1.1, k3.1 h.1.2⟩
  case both.refine_2 => exact k1 (abs_le.2 h)
  case both.refine_3 =>
    exact ⟨⟨k2.2 h.1, k3.2 h.2⟩, by linarith [k2.2 h.1], by linarith [k3.2 h.2]⟩

/-- The affine normal form of an axis. -/
def normHomeo (σ : Side) (i : ℤ × ℤ) (hi : i.1 < i.2) : ℝ ≃ₜ ℝ where
  toFun := normCoord σ i
  invFun y := ((σ.orient : ℝ) * y * (i.2 - i.1) + (i.1 + i.2)) / 2
  left_inv x := by
    have hw : (i.2 : ℝ) - i.1 ≠ 0 := (sub_pos.2 (by exact_mod_cast hi : (i.1 : ℝ) < i.2)).ne'
    cases σ <;> simp [normCoord, Side.orient] <;> field_simp <;> ring
  right_inv y := by
    have hw : (i.2 : ℝ) - i.1 ≠ 0 := (sub_pos.2 (by exact_mod_cast hi : (i.1 : ℝ) < i.2)).ne'
    cases σ <;> simp [normCoord, Side.orient] <;> field_simp <;> ring
  continuous_toFun := by unfold normCoord; fun_prop
  continuous_invFun := by fun_prop

/-- A box to be absorbed: its corners, the attached sides along the axes, and the axis along
which it is pinched. -/
structure Move where
  /-- The corners of the box. -/
  box : Box
  /-- The attached sides. -/
  sides : Side × Side × Side
  /-- The axis of the pinch. -/
  axis : Fin 3

/-- The classes of the three regions of a move, from those over the axes. -/
def Move.region (m : Move) (f : Side → ℤ × ℤ → ℤ × ℤ) : Box :=
  (f m.sides.1 m.box.1, f m.sides.2.1 m.box.2.1, f m.sides.2.2 m.box.2.2)

/-- The sides along the axis of the pinch. -/
def Move.mainSide (m : Move) : Side :=
  if m.axis = 0 then m.sides.1 else if m.axis = 1 then m.sides.2.1 else m.sides.2.2

/-- The box of a move has sides below `240`. -/
def Move.IsProper (m : Move) : Bool :=
  decide (m.box.1.1 < m.box.1.2 ∧ m.box.1.2 - m.box.1.1 ≤ 240) &&
    decide (m.box.2.1.1 < m.box.2.1.2 ∧ m.box.2.1.2 - m.box.2.1.1 ≤ 240) &&
    decide (m.box.2.2.1 < m.box.2.2.2 ∧ m.box.2.2.2 - m.box.2.2.1 ≤ 240)

/-- A move is allowed on `K` with the obstacle `T` within `D`: the box is attached along one side
of the axis of the pinch, the free neighbourhood misses `K`, both neighbourhoods miss `T` and lie
in `D`, and the attached one lies in `K` off the box. -/
def Move.IsAllowed (m : Move) (D : Box) (T K : List Box) : Bool :=
  m.IsProper && decide (m.mainSide = .low ∨ m.mainSide = .high) &&
    misses (m.region Side.freeIv) (K.map double ++ T) && misses (m.region Side.boundIv) T &&
    covers [m.region Side.freeIv, m.region Side.boundIv] [D] &&
    covers [m.region Side.boundIv] (m.region Side.innerIv :: K.map double)

/-- The exchange of the first and the last coordinate. -/
def swapFirst : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) where
  toFun p := (p.2.2, p.2.1, p.1)
  invFun p := (p.2.2, p.2.1, p.1)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The exchange of the last two coordinates. -/
def swapLast : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) :=
  (Homeomorph.refl ℝ).prodCongr (Homeomorph.prodComm ℝ ℝ)

/-- **An allowed move is a homeomorphism.** -/
theorem Move.exists_homeomorph {m : Move} {D : Box} {T K : List Box}
    (h : m.IsAllowed D T K = true) :
    ∃ φ : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ), (∀ p ∈ boxes T, φ p = p) ∧
      (∀ p ∉ boxSet D, φ p = p) ∧
      ∀ p, φ p ∈ boxes (K.map double) ↔ p ∈ boxes ((m.box :: K).map double) := by
  simp only [IsAllowed, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hp, hmain⟩, hFm⟩, hAT⟩, hD⟩, hA⟩ := h
  simp only [IsProper, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨h1, h1'⟩, h2, h2'⟩, h3, h3'⟩ := hp
  -- the three axes in the normal form
  let N₁ := normHomeo m.sides.1 m.box.1 h1
  let N₂ := normHomeo m.sides.2.1 m.box.2.1 h2
  let N₃ := normHomeo m.sides.2.2 m.box.2.2 h3
  have hη : ∀ {i : ℤ × ℤ}, i.2 - i.1 ≤ 240 →
      5 * (1 / 300 : ℝ) * ((i.2 : ℝ) - i.1) ≤ 4 := fun {i} hi => by
    have : ((i.2 : ℝ) - i.1) ≤ 240 := by exact_mod_cast hi
    linarith
  obtain ⟨N, k₁, k₂, hN⟩ : ∃ (N : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ)) (k₁ k₂ : Attach),
      ∀ p : ℝ × ℝ × ℝ,
        (N p ∈ freeSide k₁ k₂ (1 / 300) → p ∈ boxSet (m.region Side.freeIv)) ∧
        (N p ∈ boundSide k₁ k₂ (1 / 300) → p ∈ boxSet (m.region Side.boundIv)) ∧
        (p ∈ boxSet (m.region Side.innerIv) → N p ∈ freeSide k₁ k₂ (1 / 300)) ∧
        (N p ∈ unitBox ↔ p ∈ boxSet (double m.box)) := by
    have c₁ := fun x => normCoord_conditions m.sides.1 h1 (x := x) (hη h1')
    have c₂ := fun x => normCoord_conditions m.sides.2.1 h2 (x := x) (hη h2')
    have c₃ := fun x => normCoord_conditions m.sides.2.2 h3 (x := x) (hη h3')
    -- the axis of the pinch, to which only the face `1` is attached
    have hlast : ∀ {σ : Side}, (σ = .low ∨ σ = .high) → ∀ y : ℝ,
        ((-1 - 1 / 300 ≤ y ∧ y < 1) →
            σ.attach.BoundStrict y ∧ |y| ≤ 1 + 5 / 2 * (1 / 300)) ∧
        ((-1 < y ∧ y ≤ 1 + 1 / 300) →
            σ.attach.FreeStrict y ∧ |y| ≤ 1 + 5 / 2 * (1 / 300)) ∧
        σ.attach = .high := by
      rintro σ (rfl | rfl) y <;>
        refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩, rfl⟩ <;>
        simp only [Side.attach, Attach.BoundStrict, Attach.FreeStrict, abs_le] <;>
        first
          | linarith [h.1, h.2]
          | constructor <;> linarith [h.1, h.2]
    -- the normal form of a box of classes over the axis of the pinch
    have hinner : ∀ {σ : Side} {i : ℤ × ℤ} (hi : i.1 < i.2), (σ = .low ∨ σ = .high) →
        ∀ x, InIv (σ.innerIv i) x → -1 - 1 / 300 ≤ normCoord σ i x ∧ normCoord σ i x < 1 := by
      intro σ i hi hσ x hx
      have h4 := ((normCoord_conditions σ hi (η := 0) (by simp)).2.2.1 hx le_rfl)
      rw [(hlast hσ (normCoord σ i x)).2.2, Attach.BoundStrict, mul_zero, add_zero, abs_le] at h4
      exact ⟨by linarith [h4.2.1], h4.1⟩
    rcases m with ⟨⟨i₁, i₂, i₃⟩, ⟨σ₁, σ₂, σ₃⟩, ax⟩
    fin_cases ax <;> simp only [Move.mainSide, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      ↓reduceIte, Fin.reduceEq, one_ne_zero] at hmain
    · refine ⟨(N₁.prodCongr (N₂.prodCongr N₃)).trans swapFirst, σ₃.attach, σ₂.attach, ?_⟩
      intro ⟨x, y, z⟩
      refine ⟨fun ⟨hz, hy, hx⟩ => ⟨(c₁ x).1 ((hlast hmain _).1 hx), (c₂ y).1 hy, (c₃ z).1 hz⟩,
        fun ⟨hz, hy, hx⟩ => ⟨(c₁ x).2.1 ((hlast hmain _).2.1 hx), (c₂ y).2.1 hy, (c₃ z).2.1 hz⟩,
        fun ⟨hx, hy, hz⟩ => ⟨(c₃ z).2.2.1 hz (by norm_num), (c₂ y).2.2.1 hy (by norm_num),
          hinner h1 hmain x hx⟩, ?_⟩
      exact ⟨fun ⟨hz, hy, hx⟩ => ⟨(c₁ x).2.2.2.1 hx, (c₂ y).2.2.2.1 hy, (c₃ z).2.2.2.1 hz⟩,
        fun ⟨hx, hy, hz⟩ => ⟨(c₃ z).2.2.2.2 hz, (c₂ y).2.2.2.2 hy, (c₁ x).2.2.2.2 hx⟩⟩
    · refine ⟨(N₁.prodCongr (N₂.prodCongr N₃)).trans swapLast, σ₁.attach, σ₃.attach, ?_⟩
      intro ⟨x, y, z⟩
      refine ⟨fun ⟨hx, hz, hy⟩ => ⟨(c₁ x).1 hx, (c₂ y).1 ((hlast hmain _).1 hy), (c₃ z).1 hz⟩,
        fun ⟨hx, hz, hy⟩ => ⟨(c₁ x).2.1 hx, (c₂ y).2.1 ((hlast hmain _).2.1 hy), (c₃ z).2.1 hz⟩,
        fun ⟨hx, hy, hz⟩ => ⟨(c₁ x).2.2.1 hx (by norm_num), (c₃ z).2.2.1 hz (by norm_num),
          hinner h2 hmain y hy⟩, ?_⟩
      exact ⟨fun ⟨hx, hz, hy⟩ => ⟨(c₁ x).2.2.2.1 hx, (c₂ y).2.2.2.1 hy, (c₃ z).2.2.2.1 hz⟩,
        fun ⟨hx, hy, hz⟩ => ⟨(c₁ x).2.2.2.2 hx, (c₃ z).2.2.2.2 hz, (c₂ y).2.2.2.2 hy⟩⟩
    · refine ⟨N₁.prodCongr (N₂.prodCongr N₃), σ₁.attach, σ₂.attach, ?_⟩
      intro ⟨x, y, z⟩
      refine ⟨fun ⟨hx, hy, hz⟩ => ⟨(c₁ x).1 hx, (c₂ y).1 hy, (c₃ z).1 ((hlast hmain _).1 hz)⟩,
        fun ⟨hx, hy, hz⟩ => ⟨(c₁ x).2.1 hx, (c₂ y).2.1 hy, (c₃ z).2.1 ((hlast hmain _).2.1 hz)⟩,
        fun ⟨hx, hy, hz⟩ => ⟨(c₁ x).2.2.1 hx (by norm_num), (c₂ y).2.2.1 hy (by norm_num),
          hinner h3 hmain z hz⟩, ?_⟩
      exact ⟨fun ⟨hx, hy, hz⟩ => ⟨(c₁ x).2.2.2.1 hx, (c₂ y).2.2.2.1 hy, (c₃ z).2.2.2.1 hz⟩,
        fun ⟨hx, hy, hz⟩ => ⟨(c₁ x).2.2.2.2 hx, (c₂ y).2.2.2.2 hy, (c₃ z).2.2.2.2 hz⟩⟩
  have hmem : ∀ {b : Box} {p}, p ∈ boxSet b → ∀ {L}, b ∈ L → p ∈ boxes L :=
    fun hp _ hb => ⟨_, hb, hp⟩
  obtain ⟨ψ, hψ, hψK⟩ := exists_absorb k₁ k₂ (η := 1 / 300) (by norm_num) (by norm_num)
    (K := N '' boxes (K.map double)) (N.isClosedMap _ (isClosed_boxes_double K))
    (Set.disjoint_left.2 fun q hq ⟨p, hp, e⟩ => notMem_of_misses hFm ((hN p).1 (e ▸ hq))
      (by obtain ⟨b, hb, hpb⟩ := hp; exact hmem hpb (List.mem_append_left _ hb)))
    (fun q hq => by
      have h' := (hN (N.symm q)).2.1 (by rwa [N.apply_symm_apply])
      obtain ⟨b, hb, hpb⟩ := subset_of_covers hA (hmem h' (List.mem_singleton_self _))
      rcases List.mem_cons.1 hb with rfl | hb
      · left
        have := (hN _).2.2.1 hpb
        rwa [N.apply_symm_apply] at this
      · exact Or.inr ⟨_, hmem hpb hb, N.apply_symm_apply q⟩)
  have hfix : ∀ p, p ∉ boxSet (m.region Side.freeIv) → p ∉ boxSet (m.region Side.boundIv) →
      ψ (N p) = N p := fun p hf hb =>
    hψ _ fun h => h.elim (fun h => hf ((hN p).1 h)) fun h => hb ((hN p).2.1 h)
  refine ⟨N.trans (ψ.trans N.symm), fun p hp => ?_, fun p hp => ?_, fun p => ?_⟩
  · show N.symm (ψ (N p)) = p
    rw [hfix p (fun hf => notMem_of_misses hFm hf
        (by obtain ⟨b, hb, hpb⟩ := hp; exact hmem hpb (List.mem_append_right _ hb)))
      (fun hb => notMem_of_misses hAT hb hp), N.symm_apply_apply]
  · show N.symm (ψ (N p)) = p
    have hsub : ∀ b ∈ [m.region Side.freeIv, m.region Side.boundIv], p ∉ boxSet b :=
      fun b hb hpb => hp (by
        obtain ⟨c, hc, hpc⟩ := subset_of_covers hD (hmem hpb hb)
        rwa [List.mem_singleton.1 hc] at hpc)
    rw [hfix p (hsub _ List.mem_cons_self) (hsub _ (List.mem_cons_of_mem _ List.mem_cons_self)),
      N.symm_apply_apply]
  · show N.symm (ψ (N p)) ∈ _ ↔ _
    rw [← N.injective.mem_set_image, N.apply_symm_apply, hψK, boxes_double_cons, mem_union,
      N.injective.mem_set_image, (hN p).2.2.2, mem_union]
    exact or_comm

/-- A chain of moves is allowed. -/
def chainAllowed (D : Box) (T : List Box) : List Move → List Box → Bool
  | [], _ => true
  | m :: ms, K => m.IsAllowed D T K && chainAllowed D T ms (m.box :: K)

/-- The union after a chain of moves. -/
def chainEnd : List Move → List Box → List Box
  | [], K => K
  | m :: ms, K => chainEnd ms (m.box :: K)

/-- **A chain of allowed moves** is one homeomorphism. -/
theorem exists_homeomorph_moves {D : Box} {T : List Box} : ∀ {ms : List Move} {K : List Box},
    chainAllowed D T ms K = true →
    ∃ φ : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ), (∀ p ∈ boxes T, φ p = p) ∧
      (∀ p ∉ boxSet D, φ p = p) ∧
      ∀ p, φ p ∈ boxes (K.map double) ↔ p ∈ boxes ((chainEnd ms K).map double)
  | [], _, _ => ⟨Homeomorph.refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ => Iff.rfl⟩
  | m :: ms, K, h => by
    simp only [chainAllowed, Bool.and_eq_true] at h
    obtain ⟨φ, hφT, hφD, hφ⟩ := Move.exists_homeomorph h.1
    obtain ⟨χ, hχT, hχD, hχ⟩ := exists_homeomorph_moves h.2
    refine ⟨χ.trans φ, fun p hp => ?_, fun p hp => ?_, fun p => ?_⟩
    · show φ (χ p) = p
      rw [hχT p hp, hφT p hp]
    · show φ (χ p) = p
      rw [hχD p hp, hφD p hp]
    · show φ (χ p) ∈ _ ↔ _
      rw [hφ, hχ, chainEnd]

end Clasp

end FiniteTypeFoundations

end
