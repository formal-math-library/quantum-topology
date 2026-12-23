import Canon.KLR.DoubleStendhalDiagram
import Canon.Lemmas.RootSystem.SlTwoMatrixDatum
import Mathlib.Logic.Relation

/-!
# Tests for double Stendhal diagrams

The labels of the regions: from the left to the right of a red strand the label grows by the
label of the strand, across a black strand it drops by the simple root where the strand points
downward and grows by it where the strand points upward.  The label of one region fixes the
labels of all the regions: for every stack and every label `L` of the leftmost region there is
a labelling, the one that `labelling` computes, and two labellings with the same label of the
leftmost region agree on every region.  The rightmost region has one label along the whole
diagram, and the label inside a loop differs from the label outside by the simple root.

Red strands do not cross each other: their labels are read in the same order at the bottom and
at the top.  Black strands turn back, close into loops and cross themselves, and no cup has two
ends that point the same way.

Stacks for the isotopies: distant pieces, a strand that turns back twice, a dot on a cup and on
a cap, and a strand that crosses a cap or a cup.  Counts for stacks: the numbers of dots and of
crossings, the labels of the strands that carry the dots and the number of turns of the black
strands.
-/

namespace KLR.DoubleStendhalDiagramSanity

open DoubleStendhalDiagram

universe u v w

variable {I : Type u} {C : Matrix I I ℤ} {X : Type v} {Y : Type w} [AddCommGroup X]
  [AddCommGroup Y] {D : C.RootDatum X Y}

/-! ### The labels of the regions -/

/-- The label of the region on the right of the first `j` ends of the list `s` of ends on a
horizontal line, when the leftmost region has the label `L`. -/
def regionWeight (D : C.RootDatum X Y) (L : X) (s : List (Letter D)) (j : ℕ) : X :=
  L + ((s.take j).map (Letter.weight D)).sum

/-- Along a line that meets no strand there is one region, with any label. -/
theorem isLineLabelling_nil (ℓ : ℕ → X) : IsLineLabelling D [] ℓ :=
  fun _ h => absurd h (Nat.not_lt_zero _)

/-- The rule at the first end of a line, and the rules at the other ends. -/
theorem isLineLabelling_cons (x : Letter D) (s : List (Letter D)) (ℓ : ℕ → X) :
    IsLineLabelling D (x :: s) ℓ ↔
      ℓ 1 = ℓ 0 + x.weight D ∧ IsLineLabelling D s fun j => ℓ (j + 1) := by
  constructor
  · intro h
    exact ⟨h 0 (Nat.succ_pos _), fun j hj => h (j + 1) (Nat.succ_lt_succ hj)⟩
  · rintro ⟨h0, h1⟩ j hj
    rcases j with _ | j
    · exact h0
    · exact h1 j (Nat.lt_of_succ_lt_succ hj)

/-- From the left to the right of a red strand with the label `μ`, the label of the region
grows by `μ`. -/
theorem isLineLabelling_red (μ : D.dominantWeights) (ℓ : ℕ → X) :
    IsLineLabelling D [red D μ] ℓ ↔ ℓ 1 = ℓ 0 + μ := by
  rw [isLineLabelling_cons]
  exact and_iff_left (isLineLabelling_nil _)

/-- From the left to the right of a black strand with the label `i` that points downward, the
label of the region drops by the simple root `α_i`. -/
theorem isLineLabelling_black_down (i : I) (ℓ : ℕ → X) :
    IsLineLabelling D [black D i false] ℓ ↔ ℓ 1 = ℓ 0 - D.simpleRoot i := by
  rw [isLineLabelling_cons, sub_eq_add_neg]
  exact and_iff_left (isLineLabelling_nil _)

/-- From the left to the right of a black strand with the label `i` that points upward, the
label of the region grows by the simple root `α_i`. -/
theorem isLineLabelling_black_up (i : I) (ℓ : ℕ → X) :
    IsLineLabelling D [black D i true] ℓ ↔ ℓ 1 = ℓ 0 + D.simpleRoot i := by
  rw [isLineLabelling_cons]
  exact and_iff_left (isLineLabelling_nil _)

/-- The labels of the two regions beside an end of a strand differ by the weight of the
end. -/
theorem apply_succ_of_isLineLabelling {u v : List (Letter D)} {x : Letter D} {ℓ : ℕ → X}
    (h : IsLineLabelling D (u ++ x :: v) ℓ) : ℓ (u.length + 1) = ℓ u.length + x.weight D := by
  have h' := h u.length (by simp)
  simpa using h'

/-- The leftmost region has the label `L`. -/
theorem regionWeight_zero (L : X) (s : List (Letter D)) : regionWeight D L s 0 = L := by
  simp [regionWeight]

/-- The labels of the two regions beside an end of a strand differ by the weight of the end. -/
theorem regionWeight_succ (L : X) (u v : List (Letter D)) (x : Letter D) :
    regionWeight D L (u ++ x :: v) (u.length + 1) =
      regionWeight D L (u ++ x :: v) u.length + x.weight D := by
  have h1 : (u ++ x :: v).take (u.length + 1) = u ++ [x] := by
    rw [List.take_length_add_append]
    rfl
  have h0 : (u ++ x :: v).take u.length = u := by simp
  unfold regionWeight
  rw [h1, h0, List.map_append, List.sum_append, add_assoc]
  simp

/-- From the left to the right of a red strand with the label `μ`, the label of the region
grows by `μ`. -/
theorem regionWeight_red (L : X) (u v : List (Letter D)) (μ : D.dominantWeights) :
    regionWeight D L (u ++ red D μ :: v) (u.length + 1) =
      regionWeight D L (u ++ red D μ :: v) u.length + μ :=
  regionWeight_succ L u v (red D μ)

/-- From the left to the right of a black strand with the label `i` that points downward, the
label of the region drops by the simple root `α_i`. -/
theorem regionWeight_black_down (L : X) (u v : List (Letter D)) (i : I) :
    regionWeight D L (u ++ black D i false :: v) (u.length + 1) =
      regionWeight D L (u ++ black D i false :: v) u.length - D.simpleRoot i := by
  rw [regionWeight_succ, sub_eq_add_neg]
  rfl

/-- From the left to the right of a black strand with the label `i` that points upward, the
label of the region grows by the simple root `α_i`. -/
theorem regionWeight_black_up (L : X) (u v : List (Letter D)) (i : I) :
    regionWeight D L (u ++ black D i true :: v) (u.length + 1) =
      regionWeight D L (u ++ black D i true :: v) u.length + D.simpleRoot i := by
  rw [regionWeight_succ]
  rfl

/-- Between the two branches of a cup, a cap or a loop whose left branch points upward, the
label is the label outside plus the simple root, and on the right of the two branches the label
is the label outside again. -/
theorem regionWeight_between (L : X) (u v : List (Letter D)) (i : I) :
    regionWeight D L (u ++ black D i true :: black D i false :: v) (u.length + 1) =
        regionWeight D L (u ++ v) u.length + D.simpleRoot i ∧
      regionWeight D L (u ++ black D i true :: black D i false :: v) (u.length + 2) =
        regionWeight D L (u ++ v) u.length := by
  have h0 : (u ++ v).take u.length = u := by simp
  have h1 : (u ++ black D i true :: black D i false :: v).take (u.length + 1) =
      u ++ [black D i true] := by
    rw [List.take_length_add_append]
    rfl
  have h2 : (u ++ black D i true :: black D i false :: v).take (u.length + 2) =
      u ++ [black D i true, black D i false] := by
    rw [List.take_length_add_append]
    rfl
  unfold regionWeight
  rw [h0, h1, h2]
  simp [black, Letter.weight, add_assoc]

/-- A dot, crossing, cup or cap has the same total weight along its bottom and along its top:
the two ends of a cup, and those of a cap, have opposite weights. -/
theorem sum_weight_top (g : Gen D) :
    (g.top.map (Letter.weight D)).sum = (g.bottom.map (Letter.weight D)).sum := by
  rcases g with x | x | x | x
  · rfl
  · simp [Gen.top, Gen.bottom, add_comm]
  · rcases x with ⟨i, _ | _⟩ <;> simp [Gen.top, Gen.bottom, Letter.weight]
  · rcases x with ⟨i, _ | _⟩ <;> simp [Gen.top, Gen.bottom, Letter.weight]

/-- The regions on the left of the dot, crossing, cup or cap of a slice have the same labels
below and above it. -/
theorem regionWeight_top_left (L : X) (p : Piece D) {j : ℕ} (hj : j ≤ p.1.length) :
    regionWeight D L p.top j = regionWeight D L p.bottom j := by
  simp [regionWeight, Piece.top, Piece.bottom, List.take_append_of_le_length hj]

/-- The regions on the right of the dot, crossing, cup or cap of a slice have the same labels
below and above it. -/
theorem regionWeight_top_right (L : X) (p : Piece D) (j : ℕ) :
    regionWeight D L p.top (p.1.length + p.2.1.top.length + j) =
      regionWeight D L p.bottom (p.1.length + p.2.1.bottom.length + j) := by
  have h : ∀ a : List (Letter D), (p.1 ++ a ++ p.2.2).take (p.1.length + a.length + j) =
      p.1 ++ a ++ p.2.2.take j := by
    intro a
    rw [← List.length_append, List.take_length_add_append]
  simp only [regionWeight, Piece.top, Piece.bottom, h, List.map_append, List.sum_append,
    sum_weight_top]

/-! ### Stacks -/

/-- The stack without slices leads from a list of ends to itself only. -/
theorem isStack_nil_iff (s t : List (Letter D)) : IsStack ([] : List (Piece D)) s t ↔ s = t :=
  Iff.rfl

/-- A list of slices with a first slice is a stack exactly when the first slice is a local
picture with the top ends at its top, and the other slices are a stack up to its bottom. -/
theorem isStack_cons_iff (p : Piece D) (w : List (Piece D)) (s t : List (Letter D)) :
    IsStack (p :: w) s t ↔ p.2.1.IsValid ∧ p.top = t ∧ IsStack w s p.bottom :=
  Iff.rfl

/-- One slice is a stack from its bottom to its top when its dot, crossing, cup or cap is a
local picture. -/
theorem isStack_singleton (p : Piece D) (hp : p.2.1.IsValid) : IsStack [p] p.bottom p.top :=
  ⟨hp, rfl, rfl⟩

/-- A list of slices is a stack exactly when its upper part and its lower part are stacks that
meet in a list of ends. -/
theorem isStack_append_iff (w w' : List (Piece D)) (s u : List (Letter D)) :
    IsStack (w ++ w') s u ↔ ∃ t, IsStack w t u ∧ IsStack w' s t := by
  induction w generalizing u with
  | nil =>
    constructor
    · exact fun h => ⟨u, rfl, h⟩
    · rintro ⟨t, rfl, h⟩
      exact h
  | cons p w ih =>
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨t, h4, h5⟩ := (ih _).1 h3
      exact ⟨t, ⟨h1, h2, h4⟩, h5⟩
    · rintro ⟨t, ⟨h1, h2, h4⟩, h5⟩
      exact ⟨h1, h2, (ih _).2 ⟨t, h4, h5⟩⟩

/-- The slices of a stack are local pictures. -/
theorem isValid_of_isStack {w : List (Piece D)} {s t : List (Letter D)} (h : IsStack w s t) :
    ∀ p ∈ w, p.2.1.IsValid := by
  induction w generalizing t with
  | nil => exact fun p hp => absurd hp List.not_mem_nil
  | cons x w ih =>
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h.1
    · exact ih h.2.2 p hp

/-- The rightmost region has the same label along the bottom and along the top of a stack. -/
theorem regionWeight_length_eq_of_isStack (L : X) {w : List (Piece D)} {s t : List (Letter D)}
    (h : IsStack w s t) : regionWeight D L t t.length = regionWeight D L s s.length := by
  induction w generalizing t with
  | nil =>
    have hst : s = t := h
    rw [hst]
  | cons p w ih =>
    obtain ⟨-, rfl, h'⟩ := h
    rw [← ih h']
    unfold regionWeight
    rw [List.take_length, List.take_length]
    simp only [Piece.top, Piece.bottom, List.map_append, List.sum_append, sum_weight_top]

/-- A crossing of two red strands is not a local picture of a double Stendhal diagram. -/
theorem not_isValid_crossG_red (μ ν : D.dominantWeights) :
    ¬ (crossG (red D μ) (red D ν)).IsValid :=
  fun h => h ⟨rfl, rfl⟩

/-- A crossing of a black strand with any strand is a local picture. -/
theorem isValid_crossG_black (i : I) (up : Bool) (c : Letter D) :
    (crossG (black D i up) c).IsValid ∧ (crossG c (black D i up)).IsValid :=
  ⟨fun h => Bool.false_ne_true h.1, fun h => Bool.false_ne_true h.2⟩

/-- The local pictures of a Stendhal diagram are slices of a double Stendhal diagram whose black
strands point downward: a dot on a black strand, a crossing of two black strands, and a
crossing of a black strand with a red strand, from its left and from its right. -/
theorem isStack_downward (u v : List (Letter D)) (i j : I) (μ : D.dominantWeights) :
    IsStack [(u, dotG D i false, v)] (u ++ black D i false :: v) (u ++ black D i false :: v) ∧
      IsStack [(u, crossG (black D i false) (black D j false), v)]
        (u ++ black D i false :: black D j false :: v)
        (u ++ black D j false :: black D i false :: v) ∧
      IsStack [(u, crossG (black D i false) (red D μ), v)]
        (u ++ black D i false :: red D μ :: v) (u ++ red D μ :: black D i false :: v) ∧
      IsStack [(u, crossG (red D μ) (black D i false), v)]
        (u ++ red D μ :: black D i false :: v) (u ++ black D i false :: red D μ :: v) := by
  simp [IsStack, Piece.top, Piece.bottom, Gen.top, Gen.bottom, Gen.IsValid, crossG, dotG, black,
    red]

/-- Red strands point downward and do not cross each other: their labels are read in the same
order along the bottom and along the top of a stack. -/
theorem filterMap_getRight?_eq_of_isStack {w : List (Piece D)} {s t : List (Letter D)}
    (h : IsStack w s t) : t.filterMap Sum.getRight? = s.filterMap Sum.getRight? := by
  induction w generalizing t with
  | nil =>
    have hst : s = t := h
    rw [hst]
  | cons p w ih =>
    obtain ⟨hp, rfl, h'⟩ := h
    rw [← ih h']
    obtain ⟨u, g, v⟩ := p
    have key : g.top.filterMap Sum.getRight? = g.bottom.filterMap Sum.getRight? := by
      rcases g with x | ⟨x, y⟩ | x | x
      · rfl
      · rcases x with x | x <;> rcases y with y | y
        · rfl
        · rfl
        · rfl
        · exact absurd ⟨rfl, rfl⟩ hp
      · rfl
      · rfl
    simp only [Piece.top, Piece.bottom, List.filterMap_append, key]

/-- The weight of an upward black strand is not the opposite of itself: a simple root is not
zero, and neither is its double. -/
theorem simpleRoot_add_self_ne_zero (i : I) : D.simpleRoot i + D.simpleRoot i ≠ 0 := by
  intro h
  have h1 := congrArg (D.pairing (D.simpleCoroot i)) h
  rw [map_add, D.pairing_simpleCoroot_simpleRoot, D.isGeneralizedCartan.diag, map_zero] at h1
  exact absurd h1 (by decide)

/-- No diagram has two ends of black strands that point upward along its top and nothing along
its bottom: the two ends of a cup point in opposite directions. -/
theorem not_isStack_up_up (i : I) (w : List (Piece D)) :
    ¬ IsStack w [] [black D i true, black D i true] := by
  intro h
  have h1 := regionWeight_length_eq_of_isStack (0 : X) h
  simp [regionWeight, black, Letter.weight] at h1
  exact simpleRoot_add_self_ne_zero i h1

/-! ### The labels of the regions of a stack -/

/-- The labels that the rules give along a line, from the label `L` of the leftmost region,
obey the rules. -/
theorem isLineLabelling_regionWeight (L : X) (s : List (Letter D)) :
    IsLineLabelling D s (regionWeight D L s) := by
  intro j hj
  unfold regionWeight
  rw [List.take_succ_eq_append_getElem hj, List.map_append, List.sum_append, add_assoc]
  simp

/-- The rules fix the labels of the regions along a line from the label of the leftmost
one. -/
theorem eq_regionWeight_of_isLineLabelling {s : List (Letter D)} {ℓ : ℕ → X}
    (h : IsLineLabelling D s ℓ) : ∀ j, j ≤ s.length → ℓ j = regionWeight D (ℓ 0) s j := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [regionWeight]
  | succ j ih =>
    intro hj
    rw [h j hj, ih (Nat.le_of_succ_le hj), isLineLabelling_regionWeight (ℓ 0) s j hj]

/-- The labels that the rules give to the regions of a list of slices above the ends `s`, from
the label `L` of the leftmost region: `labelling L w s k j` is the label of the `j`-th region
along the line with `k` slices above it. -/
def labelling (L : X) : List (Piece D) → List (Letter D) → ℕ → ℕ → X
  | [], s, _ => regionWeight D L s
  | p :: _, _, 0 => regionWeight D L p.top
  | _ :: w, s, k + 1 => labelling L w s k

/-- Along the top of a stack, `labelling` gives the labels of `regionWeight`. -/
theorem labelling_zero (L : X) {w : List (Piece D)} {s t : List (Letter D)}
    (hw : IsStack w s t) : labelling L w s 0 = regionWeight D L t := by
  cases w with
  | nil =>
    have hst : s = t := hw
    rw [← hst]
    rfl
  | cons p w =>
    rw [← hw.2.1]
    rfl

/-- The leftmost region has the label `L` in `labelling L`. -/
theorem labelling_zero_zero (L : X) (w : List (Piece D)) (s : List (Letter D)) :
    labelling L w s 0 0 = L := by
  cases w <;> simp [labelling, regionWeight]

/-- The labels that `labelling` gives to the regions of a stack obey the rules at the strands,
and each region beside a dot, crossing, cup or cap has one label. -/
theorem isLabelling_labelling (L : X) {w : List (Piece D)} {s t : List (Letter D)}
    (hw : IsStack w s t) : IsLabelling w s (labelling L w s) := by
  induction w generalizing t with
  | nil => exact isLineLabelling_regionWeight L s
  | cons p w ih =>
    obtain ⟨-, -, hw'⟩ := hw
    refine ⟨?_, ih hw'⟩
    have h1 : labelling L (p :: w) s 1 = regionWeight D L p.bottom := labelling_zero L hw'
    have h0 : labelling L (p :: w) s 0 = regionWeight D L p.top := rfl
    rw [h1, h0]
    exact ⟨isLineLabelling_regionWeight L _, isLineLabelling_regionWeight L _,
      fun j hj => regionWeight_top_left L p hj, fun j _ => regionWeight_top_right L p j⟩

/-- The regions of every stack have a labelling, whatever the label `L` of the leftmost
region. -/
theorem exists_isLabelling (L : X) {w : List (Piece D)} {s t : List (Letter D)}
    (hw : IsStack w s t) : ∃ f : ℕ → ℕ → X, IsLabelling w s f ∧ f 0 0 = L :=
  ⟨labelling L w s, isLabelling_labelling L hw, labelling_zero_zero L w s⟩

/-- The ends of the strands along the horizontal line with `k` slices above it, in a list of
slices above the ends `s`. -/
def lineAt : List (Piece D) → List (Letter D) → ℕ → List (Letter D)
  | [], s, _ => s
  | p :: _, _, 0 => p.top
  | _ :: w, s, k + 1 => lineAt w s k

/-- The label of one region fixes the labels of all the regions: two labellings of a list of
slices with the same label of the leftmost region agree at every region of every line. -/
theorem eq_of_isLabelling {w : List (Piece D)} {s : List (Letter D)} {f g : ℕ → ℕ → X}
    (hf : IsLabelling w s f) (hg : IsLabelling w s g) (h0 : f 0 0 = g 0 0) :
    ∀ k, k ≤ w.length → ∀ j, j ≤ (lineAt w s k).length → f k j = g k j := by
  induction w generalizing f g with
  | nil =>
    intro k hk j hj
    obtain rfl : k = 0 := Nat.le_zero.1 hk
    rw [eq_regionWeight_of_isLineLabelling hf j hj,
      eq_regionWeight_of_isLineLabelling hg j hj, h0]
  | cons p w ih =>
    intro k hk j hj
    rcases k with _ | k
    · rw [eq_regionWeight_of_isLineLabelling hf.1.2.1 j hj,
        eq_regionWeight_of_isLineLabelling hg.1.2.1 j hj, h0]
    · have h1 : f 1 0 = g 1 0 := by
        rw [← hf.1.2.2.1 0 (Nat.zero_le _), ← hg.1.2.2.1 0 (Nat.zero_le _), h0]
      exact ih hf.2 hg.2 h1 k (Nat.le_of_succ_le_succ hk) j hj

/-- The leftmost region has one label along all the lines of a diagram. -/
theorem apply_zero_of_isLabelling {w : List (Piece D)} {s : List (Letter D)} {f : ℕ → ℕ → X}
    (hf : IsLabelling w s f) : ∀ k, k ≤ w.length → f k 0 = f 0 0 := by
  induction w generalizing f with
  | nil =>
    intro k hk
    obtain rfl : k = 0 := Nat.le_zero.1 hk
    rfl
  | cons p w ih =>
    intro k hk
    rcases k with _ | k
    · rfl
    · rw [ih hf.2 k (Nat.le_of_succ_le_succ hk)]
      exact (hf.1.2.2.1 0 (Nat.zero_le _)).symm

/-- The region inside a loop whose left branch points upward has the label of the region
around the loop plus the simple root, and the region around the loop has one label above,
beside and below the loop. -/
theorem isLabelling_loop {u v : List (Letter D)} {i : I} {f : ℕ → ℕ → X}
    (hf : IsLabelling [(u, capG D i true, v), (u, cupG D i true, v)] (u ++ v) f) :
    f 1 (u.length + 1) = f 0 u.length + D.simpleRoot i ∧ f 1 (u.length + 2) = f 0 u.length ∧
      f 2 u.length = f 0 u.length := by
  obtain ⟨⟨hb, -, hl, hr⟩, ⟨-, -, hl', -⟩, -⟩ := hf
  have hb' : IsLineLabelling D (u ++ black D i true :: black D i false :: v) (f 1) := by
    simpa [Piece.bottom, Gen.bottom, capG, black] using hb
  have h1 : f 1 (u.length + 1) = f 1 u.length + D.simpleRoot i := by
    rw [apply_succ_of_isLineLabelling hb']
    rfl
  have h2 : f 0 u.length = f 1 (u.length + 2) := by
    simpa [Gen.top, Gen.bottom, capG] using hr 0 (Nat.zero_le _)
  have h3 : f 1 u.length = f 2 u.length := hl' u.length le_rfl
  exact ⟨by rw [h1, hl u.length le_rfl], h2.symm, h3.symm.trans (hl u.length le_rfl).symm⟩

/-! ### Isotopic diagrams -/

/-- One move between two lists of slices is a move of the stacks. -/
theorem slide_of_exchange {p q : List (Piece D)} (h : Exchange p q) : Slide p q :=
  ⟨[], [], p, q, h, by simp, by simp⟩

/-- The two stacks of a strand that turns back to its right, upward and then downward. -/
theorem isStack_zigzag_right (u v : List (Letter D)) (i : I) (up : Bool) :
    IsStack [(u, capG D i up, black D i up :: v), (u ++ [black D i up], cupG D i (!up), v)]
      (u ++ black D i up :: v) (u ++ black D i up :: v) := by
  simp [IsStack, Piece.top, Piece.bottom, Gen.top, Gen.bottom, Gen.IsValid, capG, cupG, black]

/-- The two stacks of a strand that turns back to its left, upward and then downward. -/
theorem isStack_zigzag_left (u v : List (Letter D)) (i : I) (up : Bool) :
    IsStack [(u ++ [black D i up], capG D i (!up), v), (u, cupG D i up, black D i up :: v)]
      (u ++ black D i up :: v) (u ++ black D i up :: v) := by
  simp [IsStack, Piece.top, Piece.bottom, Gen.top, Gen.bottom, Gen.IsValid, capG, cupG, black]

/-- A dot below a cap, on its left branch and on its right branch. -/
theorem isStack_dot_cap (u v : List (Letter D)) (i : I) (up : Bool) :
    IsStack [(u, capG D i up, v), (u, dotG D i up, black D i (!up) :: v)]
        (u ++ black D i up :: black D i (!up) :: v) (u ++ v) ∧
      IsStack [(u, capG D i up, v), (u ++ [black D i up], dotG D i (!up), v)]
        (u ++ black D i up :: black D i (!up) :: v) (u ++ v) := by
  simp [IsStack, Piece.top, Piece.bottom, Gen.top, Gen.bottom, Gen.IsValid, capG, dotG, black]

/-- A dot above a cup, on its left branch and on its right branch. -/
theorem isStack_dot_cup (u v : List (Letter D)) (i : I) (up : Bool) :
    IsStack [(u, dotG D i up, black D i (!up) :: v), (u, cupG D i up, v)]
        (u ++ v) (u ++ black D i up :: black D i (!up) :: v) ∧
      IsStack [(u ++ [black D i up], dotG D i (!up), v), (u, cupG D i up, v)]
        (u ++ v) (u ++ black D i up :: black D i (!up) :: v) := by
  simp [IsStack, Piece.top, Piece.bottom, Gen.top, Gen.bottom, Gen.IsValid, cupG, dotG, black]

/-- A strand between the two branches of a cap that leaves through the left branch, and one
that leaves through the right branch. -/
theorem isStack_cross_cap (u v : List (Letter D)) (i : I) (up : Bool) (c : Letter D) :
    IsStack [(u ++ [c], capG D i up, v), (u, crossG (black D i up) c, black D i (!up) :: v)]
        (u ++ black D i up :: c :: black D i (!up) :: v) (u ++ c :: v) ∧
      IsStack [(u, capG D i up, c :: v), (u ++ [black D i up], crossG c (black D i (!up)), v)]
        (u ++ black D i up :: c :: black D i (!up) :: v) (u ++ c :: v) := by
  simp [IsStack, Piece.top, Piece.bottom, Gen.top, Gen.bottom, Gen.IsValid, capG, crossG, black]

/-- A strand that enters between the two branches of a cup through the left branch, and one
that enters through the right branch. -/
theorem isStack_cross_cup (u v : List (Letter D)) (i : I) (up : Bool) (c : Letter D) :
    IsStack [(u, crossG c (black D i up), black D i (!up) :: v), (u ++ [c], cupG D i up, v)]
        (u ++ c :: v) (u ++ black D i up :: c :: black D i (!up) :: v) ∧
      IsStack [(u ++ [black D i up], crossG (black D i (!up)) c, v), (u, cupG D i up, c :: v)]
        (u ++ c :: v) (u ++ black D i up :: c :: black D i (!up) :: v) := by
  simp [IsStack, Piece.top, Piece.bottom, Gen.top, Gen.bottom, Gen.IsValid, cupG, crossG, black]

/-- Two slices whose dots, crossings, cups or caps lie in different places, in the two
orders. -/
theorem isStack_far (u m v : List (Letter D)) (g g' : Gen D) (hg : g.IsValid)
    (hg' : g'.IsValid) :
    IsStack [(u, g, m ++ g'.top ++ v), (u ++ g.bottom ++ m, g', v)]
        (u ++ g.bottom ++ m ++ g'.bottom ++ v) (u ++ g.top ++ m ++ g'.top ++ v) ∧
      IsStack [(u ++ g.top ++ m, g', v), (u, g, m ++ g'.bottom ++ v)]
        (u ++ g.bottom ++ m ++ g'.bottom ++ v) (u ++ g.top ++ m ++ g'.top ++ v) := by
  simp [IsStack, Piece.top, Piece.bottom, hg, hg']

/-! ### Invariants of isotopy -/

/-- A sum over the dots, crossings, cups and caps of two lists of slices is the same when the
lists differ by one move of planar isotopy, for a summand that vanishes on a cap and a cup of a
strand that turns back twice and takes the same value on the two dots, and on the two
crossings, of a slide along a cup or a cap. -/
theorem sum_map_eq_of_exchange {M : Type*} [AddCommMonoid M] (f : Gen D → M)
    (hz : ∀ i up, f (capG D i up) + f (cupG D i (!up)) = 0)
    (hd : ∀ i up, f (dotG D i up) = f (dotG D i (!up)))
    (hc : ∀ i up c, f (crossG (black D i up) c) = f (crossG c (black D i (!up))))
    {p q : List (Piece D)} (h : Exchange p q) :
    (p.map fun x => f x.2.1).sum = (q.map fun x => f x.2.1).sum := by
  rcases h with ⟨u, m, v, g, g', rfl, rfl⟩ | ⟨u, v, i, up, rfl, rfl⟩ | ⟨u, v, i, up, rfl, rfl⟩ |
    ⟨u, v, i, up, rfl, rfl⟩ | ⟨u, v, i, up, rfl, rfl⟩ | ⟨u, v, i, up, c, rfl, rfl⟩ |
    ⟨u, v, i, up, c, rfl, rfl⟩
  · simp [add_comm]
  · simpa using hz i up
  · have h := hz i (!up)
    rw [Bool.not_not] at h
    simpa using h
  · simp [hd i up]
  · simp [hd i up]
  · simp [hc i up c]
  · have h := hc i (!up) c
    rw [Bool.not_not] at h
    simp [h]

/-- One for a dot, zero for a crossing, cup or cap. -/
def dotCount : Gen D → ℕ
  | Sum.inl _ => 1
  | Sum.inr _ => 0

/-- The label of the strand that carries a dot; nothing for a crossing, cup or cap. -/
def dotLabel : Gen D → Multiset I
  | Sum.inl x => {x.1}
  | Sum.inr _ => 0

/-- One for a crossing, zero for a dot, cup or cap. -/
def crossCount : Gen D → ℕ
  | Sum.inr (Sum.inl _) => 1
  | _ => 0

/-- The half turn of a black strand in a cup or a cap, counted `1` when the strand turns to
its left and `-1` when it turns to its right: a cup or cap whose left end points downward
turns to the left. Zero for a dot or crossing. -/
def halfTurn : Gen D → ℤ
  | Sum.inr (Sum.inr (Sum.inl x)) => if x.2 then -1 else 1
  | Sum.inr (Sum.inr (Sum.inr x)) => if x.2 then -1 else 1
  | _ => 0

/-! ### Diagrams that are not isotopic -/

/-- A black strand with `n` dots, among straight strands. -/
theorem isStack_replicate_dot (u v : List (Letter D)) (i : I) (up : Bool) (n : ℕ) :
    IsStack (List.replicate n (u, dotG D i up, v)) (u ++ black D i up :: v)
      (u ++ black D i up :: v) := by
  have ht : Piece.top (u, dotG D i up, v) = u ++ black D i up :: v := by
    simp [Piece.top, Gen.top, dotG, black]
  have hb : Piece.bottom (u, dotG D i up, v) = u ++ black D i up :: v := by
    simp [Piece.bottom, Gen.bottom, dotG, black]
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨trivial, ht, hb.symm ▸ ih⟩

/-- A black strand that closes into a loop: a cap on top of a cup. -/
theorem isStack_loop (u v : List (Letter D)) (i : I) (up : Bool) :
    IsStack [(u, capG D i up, v), (u, cupG D i up, v)] (u ++ v) (u ++ v) := by
  simp [IsStack, Piece.top, Piece.bottom, Gen.top, Gen.bottom, Gen.IsValid, capG, cupG]

/-- Two strands, not both red, that cross twice. -/
theorem isStack_cross_cross (u v : List (Letter D)) (x y : Letter D)
    (h : (crossG x y).IsValid) :
    IsStack [(u, crossG y x, v), (u, crossG x y, v)] (u ++ x :: y :: v) (u ++ x :: y :: v) := by
  have h' : (crossG y x).IsValid := fun h1 => h ⟨h1.2, h1.1⟩
  exact ⟨h', by simp [Piece.top, Gen.top, crossG], h, by simp [Piece.top, Piece.bottom,
    Gen.top, Gen.bottom, crossG], (isStack_nil_iff _ _).2 (by simp [Piece.bottom, Gen.bottom,
    crossG])⟩

/-- A dot below a crossing of two black strands, on the left strand, and a dot above the
crossing, at the left again. -/
theorem isStack_cross_dot (u v : List (Letter D)) (i j : I) (a b : Bool) :
    IsStack [(u, crossG (black D i a) (black D j b), v), (u, dotG D i a, black D j b :: v)]
        (u ++ black D i a :: black D j b :: v) (u ++ black D j b :: black D i a :: v) ∧
      IsStack [(u, dotG D j b, black D i a :: v), (u, crossG (black D i a) (black D j b), v)]
        (u ++ black D i a :: black D j b :: v) (u ++ black D j b :: black D i a :: v) := by
  simp [IsStack, Piece.top, Piece.bottom, Gen.top, Gen.bottom, Gen.IsValid, crossG, dotG, black]

/-- A black strand that crosses itself: a curl. -/
theorem isStack_curl (u v : List (Letter D)) (i : I) (up : Bool) :
    IsStack [(u ++ [black D i up], capG D i up, v),
        (u, crossG (black D i up) (black D i up), black D i (!up) :: v),
        (u ++ [black D i up], cupG D i up, v)]
      (u ++ black D i up :: v) (u ++ black D i up :: v) := by
  simp [IsStack, Piece.top, Piece.bottom, Gen.top, Gen.bottom, Gen.IsValid, capG, cupG, crossG,
    black]

/-- A black strand that points upward crosses a red strand, from its left to its right. -/
theorem isStack_cross_black_red (u v : List (Letter D)) (i : I) (μ : D.dominantWeights) :
    IsStack [(u, crossG (black D i true) (red D μ), v)]
      (u ++ black D i true :: red D μ :: v) (u ++ red D μ :: black D i true :: v) := by
  simp [IsStack, Piece.top, Piece.bottom, Gen.top, Gen.bottom, Gen.IsValid, crossG, black, red]

/-! ### Stacking -/

/-- A move in the lower part of a list of slices. -/
theorem slide_append_left (x : List (Piece D)) {w w' : List (Piece D)} (h : Slide w w') :
    Slide (x ++ w) (x ++ w') := by
  obtain ⟨a, b, p, q, hpq, rfl, rfl⟩ := h
  exact ⟨x ++ a, b, p, q, hpq, by simp only [List.append_assoc],
    by simp only [List.append_assoc]⟩

/-- A move in the upper part of a list of slices. -/
theorem slide_append_right (x : List (Piece D)) {w w' : List (Piece D)} (h : Slide w w') :
    Slide (w ++ x) (w' ++ x) := by
  obtain ⟨a, b, p, q, hpq, rfl, rfl⟩ := h
  exact ⟨a, b ++ x, p, q, hpq, by simp only [List.append_assoc],
    by simp only [List.append_assoc]⟩

/-! ### Diagrams of `SL₂` -/

section SlTwo

open Matrix.RootDatum

/-- For `SL₂`, whose weights are the integers and whose simple root is `2`: in the diagram
with a red strand with the label `3`, a black strand that points upward and one that points
downward, the labels of the regions from the left are `0`, `3`, `5` and `3`. -/
theorem regionWeight_slTwo :
    regionWeight slTwo 0 [red slTwo (slTwoWeight 3), black slTwo 0 true, black slTwo 0 false] 1
        = 3 ∧
      regionWeight slTwo 0 [red slTwo (slTwoWeight 3), black slTwo 0 true, black slTwo 0 false] 2
        = 5 ∧
      regionWeight slTwo 0 [red slTwo (slTwoWeight 3), black slTwo 0 true, black slTwo 0 false] 3
        = 3 :=
  ⟨rfl, rfl, rfl⟩

/-- For `SL₂`, the label inside a loop in the region with the label `0` is `2` when its left
branch points upward and `-2` when its left branch points downward. -/
theorem regionWeight_slTwo_loop :
    regionWeight slTwo 0 [black slTwo 0 true, black slTwo 0 false] 1 = 2 ∧
      regionWeight slTwo 0 [black slTwo 0 false, black slTwo 0 true] 1 = -2 :=
  ⟨rfl, rfl⟩

/-- A double Stendhal diagram of `SL₂`: on the right of a red strand with the label `1`, a black
strand makes a loop with a dot. -/
theorem isStack_slTwo :
    IsStack [([red slTwo (slTwoWeight 1)], capG slTwo 0 true, []),
        ([red slTwo (slTwoWeight 1)], dotG slTwo 0 true, [black slTwo 0 false]),
        ([red slTwo (slTwoWeight 1)], cupG slTwo 0 true, [])]
      [red slTwo (slTwoWeight 1)] [red slTwo (slTwoWeight 1)] := by
  simp [IsStack, Piece.top, Piece.bottom, Gen.top, Gen.bottom, Gen.IsValid, capG, cupG, dotG,
    black]

end SlTwo

end KLR.DoubleStendhalDiagramSanity
