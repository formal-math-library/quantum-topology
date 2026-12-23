/-
Cutting bands of parallel arcs of a wiring diagram by boxes.
-/
import Canon.Lemmas.BarNatan.PlanarEuler
import Mathlib.Data.Sum.Order

/-!
# Cutting bands of arcs

A band of `n` arcs of a wiring diagram, each given by one of its ends, is cut by a box: a new
hole with `2 n` points, whose bottom points `0, …, n - 1` receive the given ends in the reverse
order and whose top points `n, …, 2 n - 1` receive the other ends in order.  A box can also be
put on `n` concentric closed arcs, and then it joins its point `p` to the point `2 n - 1 - p`.

## Main definitions and results

* `BarNatan.ArcDiagram.IsCut`: the given ends name different arcs.
* `BarNatan.ArcDiagram.cutBands`: the diagram after the cuts.
* `BarNatan.ArcDiagram.isDrawable_cutBands`: it is drawable when the diagram is drawable and
  consecutive arcs of each band are joined, on the side of the given ends, by one further arc that
  runs along a common region.
-/

namespace BarNatan

namespace ArcDiagram

variable {ι κ : Type} {ks : ι → ℕ} {k : ℕ} (n : κ → ℕ)

/-- The numbers of points on the holes of a diagram and on the boxes. -/
abbrev cutSizes (ks : ι → ℕ) (n : κ → ℕ) (i : ι ⊕ₗ κ) : ℕ :=
  Sum.elim ks (fun j => n j + n j) (ofLex i)

/-- A marked point of a diagram, among the marked points after the cuts. -/
def cutOld : ArcEnd ι ks k → ArcEnd (ι ⊕ₗ κ) (cutSizes ks n) k
  | Sum.inl q => Sum.inl q
  | Sum.inr ⟨i, p⟩ => Sum.inr ⟨toLex (Sum.inl i), p⟩

/-- A point of a box. -/
def cutBox (ks : ι → ℕ) (k : ℕ) (j : κ) (q : Fin (n j + n j)) :
    ArcEnd (ι ⊕ₗ κ) (cutSizes ks n) k :=
  Sum.inr ⟨toLex (Sum.inr j), q⟩

/-- The bottom point of a box that receives the `p`-th arc of its band. -/
def boxBottom {a : ℕ} (p : Fin a) : Fin (a + a) := Fin.castAdd a p.rev

/-- The top point of a box that receives the `p`-th arc of its band. -/
def boxTop {a : ℕ} (p : Fin a) : Fin (a + a) := Fin.natAdd a p

variable {n}

/-- The end at which the arc number `z.2` of the band `z.1` is given, if this band is made of
arcs between marked points. -/
def cutPoint (b : ∀ j, Option (Fin (n j) → ArcEnd ι ks k)) (z : Σ j, Fin (n j)) :
    Option (ArcEnd ι ks k) :=
  (b z.1).map fun f => f z.2

/-- The end given at a place of a band of arcs. -/
theorem cutPoint_of_eq_some {b : ∀ j, Option (Fin (n j) → ArcEnd ι ks k)} {j : κ}
    {f : Fin (n j) → ArcEnd ι ks k} (h : b j = some f) (p : Fin (n j)) :
    cutPoint b ⟨j, p⟩ = some (f p) := by
  simp [cutPoint, h]

/-- An end is given at a place exactly when the band is made of arcs and names it there. -/
theorem cutPoint_eq_some_iff {b : ∀ j, Option (Fin (n j) → ArcEnd ι ks k)} {j : κ}
    {p : Fin (n j)} {x : ArcEnd ι ks k} :
    cutPoint b ⟨j, p⟩ = some x ↔ ∃ f, b j = some f ∧ f p = x := by
  simp [cutPoint]

/-- The given ends belong to different arcs: different places in the bands have different ends,
and the other end of a given end is not given. -/
def IsCut (A : ArcDiagram ι ks k) (b : ∀ j, Option (Fin (n j) → ArcEnd ι ks k)) : Prop :=
  (∀ z z' x, cutPoint b z = some x → cutPoint b z' = some x → z = z') ∧
    ∀ z z' x, cutPoint b z = some x → cutPoint b z' ≠ some (A.pair x)

/-- An end is given at one place only. -/
theorem IsCut.inj {A : ArcDiagram ι ks k} {b : ∀ j, Option (Fin (n j) → ArcEnd ι ks k)}
    (hb : IsCut A b) {z z' x} (h : cutPoint b z = some x) (h' : cutPoint b z' = some x) :
    z = z' :=
  hb.1 z z' x h h'

/-- The other end of a given end is not given. -/
theorem IsCut.ne_pair {A : ArcDiagram ι ks k} {b : ∀ j, Option (Fin (n j) → ArcEnd ι ks k)}
    (hb : IsCut A b) {z z' x} (h : cutPoint b z = some x) : cutPoint b z' ≠ some (A.pair x) :=
  hb.2 z z' x h

/-- In every band the next given end follows the previous one along a region: the arc at the
point after the previous end leads to the point before the next, and that arc is not cut. -/
structure IsParallel (A : ArcDiagram ι ks k) (b : ∀ j, Option (Fin (n j) → ArcEnd ι ks k)) :
    Prop where
  /-- The given ends belong to different arcs. -/
  isCut : IsCut A b
  /-- The next end follows along the region. -/
  next : ∀ {j f} (p p' : Fin (n j)), b j = some f → (p' : ℕ) = p + 1 →
    rotPerm ι ks k (A.pair (rotPerm ι ks k (f p))) = f p'
  /-- The arc along which it follows is not cut. -/
  side_ne : ∀ {j f} (p p' : Fin (n j)), b j = some f → (p' : ℕ) = p + 1 →
    ∀ z, cutPoint b z ≠ some (rotPerm ι ks k (f p)) ∧
      cutPoint b z ≠ some (A.pair (rotPerm ι ks k (f p)))

variable [DecidableEq ι] [Fintype κ]
  {A : ArcDiagram ι ks k} {b : ∀ j, Option (Fin (n j) → ArcEnd ι ks k)}

/-- The place in the bands of a given end, if the end is given. -/
def cutIndex (hb : IsCut A b) (x : ArcEnd ι ks k) : Option (Σ j, Fin (n j)) :=
  if h : ∃ z, cutPoint b z = some x then
    some (Fintype.choose (fun z => cutPoint b z = some x)
      (existsUnique_of_exists_of_unique h fun _ _ => hb.inj))
  else none

/-- The place found for an end is the one at which it is given. -/
theorem cutIndex_eq_some_iff (hb : IsCut A b) {x : ArcEnd ι ks k} {z : Σ j, Fin (n j)} :
    cutIndex hb x = some z ↔ cutPoint b z = some x := by
  unfold cutIndex
  split_ifs with h
  · rw [Option.some_inj]
    have hs := Fintype.choose_spec (fun z => cutPoint b z = some x)
      (existsUnique_of_exists_of_unique h fun _ _ => hb.inj)
    exact ⟨fun e => e ▸ hs, fun e => hb.inj hs e⟩
  · simp only [false_iff]
    exact fun e => h ⟨z, e⟩

/-- No place is found exactly for the ends that are not given. -/
theorem cutIndex_eq_none_iff (hb : IsCut A b) {x : ArcEnd ι ks k} :
    cutIndex hb x = none ↔ ∀ z, cutPoint b z ≠ some x := by
  rw [Option.eq_none_iff_forall_ne_some]
  exact forall_congr' fun z => not_congr (cutIndex_eq_some_iff hb)

/-- Where a marked point of the diagram is joined after the cuts. -/
def cutPairOld (hb : IsCut A b) (x : ArcEnd ι ks k) : ArcEnd (ι ⊕ₗ κ) (cutSizes ks n) k :=
  match cutIndex hb x with
  | some z => cutBox n ks k z.1 (boxBottom z.2)
  | none =>
    match cutIndex hb (A.pair x) with
    | some z => cutBox n ks k z.1 (boxTop z.2)
    | none => cutOld n (A.pair x)

/-- Where the point `q` of the box `j` is joined. -/
def cutPairBox (A : ArcDiagram ι ks k) (b : ∀ j, Option (Fin (n j) → ArcEnd ι ks k)) (j : κ)
    (q : Fin (n j + n j)) : ArcEnd (ι ⊕ₗ κ) (cutSizes ks n) k :=
  match b j with
  | none => cutBox n ks k j q.rev
  | some f => cutOld n (Fin.addCases (fun p => f p.rev) (fun p => A.pair (f p)) q)

/-- The arcs after the cuts. -/
def cutPair (hb : IsCut A b) :
    ArcEnd (ι ⊕ₗ κ) (cutSizes ks n) k → ArcEnd (ι ⊕ₗ κ) (cutSizes ks n) k
  | Sum.inl q => cutPairOld hb (Sum.inl q)
  | Sum.inr ⟨Sum.inl i, p⟩ => cutPairOld hb (Sum.inr ⟨i, p⟩)
  | Sum.inr ⟨Sum.inr j, q⟩ => cutPairBox A b j q

/-- At an old point the new arcs are given by the rule for old points. -/
theorem cutPair_cutOld (hb : IsCut A b) (x : ArcEnd ι ks k) :
    cutPair hb (cutOld n x) = cutPairOld hb x := by
  rcases x with q | ⟨i, p⟩ <;> rfl

/-- At a point of a box the new arcs are given by the rule for boxes. -/
theorem cutPair_cutBox (hb : IsCut A b) (j : κ) (q : Fin (n j + n j)) :
    cutPair hb (cutBox n ks k j q) = cutPairBox A b j q := rfl

omit [DecidableEq ι] [Fintype κ] in
/-- A marked point after the cuts is an old point or a point of a box. -/
theorem cut_cases {motive : ArcEnd (ι ⊕ₗ κ) (cutSizes ks n) k → Prop}
    (old : ∀ x, motive (cutOld n x)) (box : ∀ j q, motive (cutBox n ks k j q)) : ∀ y, motive y
  | Sum.inl q => old (Sum.inl q)
  | Sum.inr ⟨Sum.inl i, p⟩ => old (Sum.inr ⟨i, p⟩)
  | Sum.inr ⟨Sum.inr j, q⟩ => box j q

omit [DecidableEq ι] [Fintype κ] in
/-- Different old points stay different. -/
theorem cutOld_injective : Function.Injective (cutOld (ι := ι) (ks := ks) (k := k) n) := by
  rintro (q | ⟨i, p⟩) (q' | ⟨i', p'⟩) h
  · exact congrArg Sum.inl (Sum.inl_injective h)
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · have h' := Sum.inr_injective h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj h'
    obtain rfl : i = i' := Sum.inl_injective (toLex.injective h1)
    rw [eq_of_heq h2]

omit [DecidableEq ι] [Fintype κ] in
/-- An old point is no point of a box. -/
theorem cutOld_ne_cutBox (x : ArcEnd ι ks k) (j : κ) (q : Fin (n j + n j)) :
    cutOld n x ≠ cutBox n ks k j q := by
  rcases x with q' | ⟨i, p⟩ <;> intro h
  · exact Sum.inl_ne_inr h
  · exact Sum.inl_ne_inr (toLex.injective (Sigma.mk.inj (Sum.inr_injective h)).1)

/-- A box on closed arcs joins each point to its mirror. -/
theorem cutPair_cutBox_none (hb : IsCut A b) {j : κ} (h : b j = none) (q : Fin (n j + n j)) :
    cutPair hb (cutBox n ks k j q) = cutBox n ks k j q.rev := by
  simp [cutPair_cutBox, cutPairBox, h]

/-- A bottom point of a box leads to its given end. -/
theorem cutPair_boxBottom (hb : IsCut A b) {j : κ} {f} (h : b j = some f) (p : Fin (n j)) :
    cutPair hb (cutBox n ks k j (boxBottom p)) = cutOld n (f p) := by
  simp [cutPair_cutBox, cutPairBox, h, boxBottom]

/-- A top point of a box leads to the other end of its arc. -/
theorem cutPair_boxTop (hb : IsCut A b) {j : κ} {f} (h : b j = some f) (p : Fin (n j)) :
    cutPair hb (cutBox n ks k j (boxTop p)) = cutOld n (A.pair (f p)) := by
  rw [cutPair_cutBox, cutPairBox, h]
  exact congrArg (cutOld n) (Fin.addCases_right p)

/-- A given end leads to its bottom point. -/
theorem cutPair_of_given (hb : IsCut A b) {j : κ} {f} (h : b j = some f) (p : Fin (n j)) :
    cutPair hb (cutOld n (f p)) = cutBox n ks k j (boxBottom p) := by
  rw [cutPair_cutOld, cutPairOld, (cutIndex_eq_some_iff hb).2 (cutPoint_of_eq_some h p)]

/-- The other end of a given end leads to its top point. -/
theorem cutPair_of_pair_given (hb : IsCut A b) {j : κ} {f} (h : b j = some f) (p : Fin (n j)) :
    cutPair hb (cutOld n (A.pair (f p))) = cutBox n ks k j (boxTop p) := by
  rw [cutPair_cutOld, cutPairOld,
    (cutIndex_eq_none_iff hb).2 fun z hz => hb.ne_pair (cutPoint_of_eq_some h p) hz,
    A.pair_pair, (cutIndex_eq_some_iff hb).2 (cutPoint_of_eq_some h p)]

/-- An arc that is not cut stays as it is. -/
theorem cutPair_of_not_cut (hb : IsCut A b) {x : ArcEnd ι ks k}
    (h1 : ∀ z, cutPoint b z ≠ some x) (h2 : ∀ z, cutPoint b z ≠ some (A.pair x)) :
    cutPair hb (cutOld n x) = cutOld n (A.pair x) := by
  rw [cutPair_cutOld, cutPairOld, (cutIndex_eq_none_iff hb).2 h1,
    (cutIndex_eq_none_iff hb).2 h2]

/-- The three kinds of marked points of the diagram: given ends, their other ends, and the ends
of arcs that are not cut. -/
theorem given_or_pair_given_or_not_cut (b : ∀ j, Option (Fin (n j) → ArcEnd ι ks k))
    (x : ArcEnd ι ks k) :
    (∃ j f, b j = some f ∧ ∃ p, f p = x) ∨ (∃ j f, b j = some f ∧ ∃ p, A.pair (f p) = x) ∨
      (∀ z, cutPoint b z ≠ some x) ∧ ∀ z, cutPoint b z ≠ some (A.pair x) := by
  by_cases h1 : ∃ z, cutPoint b z = some x
  · obtain ⟨⟨j, p⟩, h⟩ := h1
    obtain ⟨f, hf, e⟩ := cutPoint_eq_some_iff.1 h
    exact Or.inl ⟨j, f, hf, p, e⟩
  by_cases h2 : ∃ z, cutPoint b z = some (A.pair x)
  · obtain ⟨⟨j, p⟩, h⟩ := h2
    obtain ⟨f, hf, e⟩ := cutPoint_eq_some_iff.1 h
    exact Or.inr (Or.inl ⟨j, f, hf, p, by rw [e, A.pair_pair]⟩)
  exact Or.inr (Or.inr ⟨fun z hz => h1 ⟨z, hz⟩, fun z hz => h2 ⟨z, hz⟩⟩)

/-- Every point of a box is a bottom or a top point of a place. -/
theorem boxBottom_or_boxTop {a : ℕ} (q : Fin (a + a)) :
    (∃ p, boxBottom p = q) ∨ ∃ p, boxTop p = q := by
  refine Fin.addCases (fun p => Or.inl ⟨p.rev, ?_⟩) (fun p => Or.inr ⟨p, rfl⟩) q
  rw [boxBottom, Fin.rev_rev]

/-- Joining after the cuts twice gives back the point. -/
theorem cutPair_cutPair (hb : IsCut A b) (y : ArcEnd (ι ⊕ₗ κ) (cutSizes ks n) k) :
    cutPair hb (cutPair hb y) = y := by
  induction y using cut_cases with
  | old x =>
    rcases given_or_pair_given_or_not_cut (A := A) b x with
      ⟨j, f, hf, p, rfl⟩ | ⟨j, f, hf, p, rfl⟩ | ⟨h1, h2⟩
    · rw [cutPair_of_given hb hf, cutPair_boxBottom hb hf]
    · rw [cutPair_of_pair_given hb hf, cutPair_boxTop hb hf]
    · rw [cutPair_of_not_cut hb h1 h2,
        cutPair_of_not_cut hb h2 (by rwa [A.pair_pair]), A.pair_pair]
  | box j q =>
    rcases hj : b j with - | f
    · rw [cutPair_cutBox_none hb hj, cutPair_cutBox_none hb hj, Fin.rev_rev]
    · rcases boxBottom_or_boxTop q with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · rw [cutPair_boxBottom hb hj, cutPair_of_given hb hj]
      · rw [cutPair_boxTop hb hj, cutPair_of_pair_given hb hj]

/-- No point is joined to itself after the cuts. -/
theorem cutPair_ne (hb : IsCut A b) (y : ArcEnd (ι ⊕ₗ κ) (cutSizes ks n) k) :
    cutPair hb y ≠ y := by
  induction y using cut_cases with
  | old x =>
    rcases given_or_pair_given_or_not_cut (A := A) b x with
      ⟨j, f, hf, p, rfl⟩ | ⟨j, f, hf, p, rfl⟩ | ⟨h1, h2⟩
    · rw [cutPair_of_given hb hf]
      exact (cutOld_ne_cutBox _ _ _).symm
    · rw [cutPair_of_pair_given hb hf]
      exact (cutOld_ne_cutBox _ _ _).symm
    · rw [cutPair_of_not_cut hb h1 h2]
      exact fun h => A.pair_ne x (cutOld_injective h)
  | box j q =>
    rcases hj : b j with - | f
    · rw [cutPair_cutBox_none hb hj]
      intro h
      have h' := congrArg Fin.val (eq_of_heq (Sigma.mk.inj (Sum.inr_injective h)).2)
      rw [Fin.val_rev] at h'
      omega
    · rcases boxBottom_or_boxTop q with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · rw [cutPair_boxBottom hb hj]
        exact cutOld_ne_cutBox _ _ _
      · rw [cutPair_boxTop hb hj]
        exact cutOld_ne_cutBox _ _ _

/-- **The diagram after cutting the bands by boxes.**  It keeps none of the closed arcs: the
boxes without a band of arcs stand on them. -/
def cutBands (A : ArcDiagram ι ks k) (b : ∀ j, Option (Fin (n j) → ArcEnd ι ks k))
    (hb : IsCut A b) : ArcDiagram (ι ⊕ₗ κ) (cutSizes ks n) k where
  pair := cutPair hb
  pair_pair := cutPair_cutPair hb
  pair_ne := cutPair_ne hb
  loops := 0

section Planar

variable [Fintype ι] [DecidableEq κ]

omit [DecidableEq ι] [Fintype κ] [Fintype ι] [DecidableEq κ] in
/-- The rotation about a hole commutes with keeping an old point. -/
theorem rotPerm_cutOld (x : ArcEnd ι ks k) :
    rotPerm (ι ⊕ₗ κ) (cutSizes ks n) k (cutOld n x) = cutOld n (rotPerm ι ks k x) := by
  rcases x with q | ⟨i, p⟩ <;> rfl

omit [DecidableEq ι] [Fintype κ] [Fintype ι] [DecidableEq κ] in
/-- The rotation about a box moves to the next point of the box. -/
theorem rotPerm_cutBox (j : κ) (q : Fin (n j + n j)) :
    rotPerm (ι ⊕ₗ κ) (cutSizes ks n) k (cutBox n ks k j q) =
      cutBox n ks k j (finRotate _ q) := rfl

omit [DecidableEq ι] [Fintype κ] [Fintype ι] [DecidableEq κ] in
/-- The rotation stays on the same circle. -/
theorem circle_rot (x : ArcEnd ι ks k) : circle (rotPerm ι ks k x) = circle x := by
  rcases x with q | ⟨i, p⟩ <;> rfl

/-- A function on the places of the bands, carried to the given ends and zero elsewhere. -/
def atGiven (hb : IsCut A b) (F : (Σ j, Fin (n j)) → ℤ) (x : ArcEnd ι ks k) : ℤ :=
  (cutIndex hb x).elim 0 F

omit [Fintype ι] [DecidableEq κ] in
/-- The carried function at a given end is the value at its place. -/
theorem atGiven_eq (hb : IsCut A b) (F : (Σ j, Fin (n j)) → ℤ) {x : ArcEnd ι ks k}
    {y : Σ j, Fin (n j)} (h : cutPoint b y = some x) : atGiven hb F x = F y := by
  rw [atGiven, (cutIndex_eq_some_iff hb).2 h]
  rfl

omit [Fintype ι] [DecidableEq κ] in
/-- The carried function vanishes at an end that is not given. -/
theorem atGiven_eq_zero (hb : IsCut A b) (F : (Σ j, Fin (n j)) → ℤ) {x : ArcEnd ι ks k}
    (h : ∀ y, cutPoint b y ≠ some x) : atGiven hb F x = 0 := by
  rw [atGiven, (cutIndex_eq_none_iff hb).2 h]
  rfl

omit [DecidableEq κ] in
/-- A weighted sum of a carried function is a sum over the places of the bands. -/
theorem sum_mul_atGiven (hb : IsCut A b) (G : ArcEnd ι ks k → ℤ) (F : (Σ j, Fin (n j)) → ℤ) :
    ∑ x, G x * atGiven hb F x = ∑ y, (cutPoint b y).elim 0 fun e => G e * F y := by
  have h : ∀ y, (cutPoint b y).elim 0 (fun e => G e * F y) =
      ∑ x, if cutPoint b y = some x then G x * F y else 0 := by
    intro y
    rcases cutPoint b y with - | e <;> simp
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : ∃ y, cutPoint b y = some x
  · obtain ⟨y, hy⟩ := hx
    rw [atGiven_eq hb F hy, Finset.sum_eq_single y, if_pos hy]
    · exact fun y' _ hne => if_neg fun hy' => hne (hb.inj hy' hy)
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [atGiven_eq_zero hb F fun y hy => hx ⟨y, hy⟩, mul_zero, Finset.sum_eq_zero]
    exact fun y _ => if_neg fun hy => hx ⟨y, hy⟩

/-- The sum of a function on a band up to a place. -/
def bandSum {a : ℕ} (δ : Fin a → ℤ) (p : Fin a) : ℤ := ∑ l ∈ Finset.Iic p, δ l

/-- A partial sum less its last term is the previous partial sum. -/
theorem bandSum_sub_eq {a : ℕ} (δ : Fin a → ℤ) (p : Fin a) :
    bandSum δ p - δ p = if h : 0 < (p : ℕ) then bandSum δ ⟨(p : ℕ) - 1, by omega⟩ else 0 := by
  rw [bandSum, ← Finset.Iio_insert, Finset.sum_insert (by simp), add_sub_cancel_left]
  split_ifs with h
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext l
    simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def]
    omega
  · refine Finset.sum_eq_zero fun l hl => ?_
    rw [Finset.mem_Iio, Fin.lt_def] at hl
    omega

/-- The partial sum up to the last place is the whole sum. -/
theorem bandSum_last {a : ℕ} (δ : Fin a → ℤ) (p : Fin a) (hp : (p : ℕ) + 1 = a) :
    bandSum δ p = ∑ l, δ l := by
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext l
  simp only [Finset.mem_Iic, Fin.le_def, Finset.mem_univ, iff_true]
  omega

/-- Summation by parts along a band: a value carried to a place from the one before is the one
carried on from it, less the value there. -/
theorem sum_bandSum_shift {a : ℕ} (δ : Fin a → ℤ) (hδ : ∑ l, δ l = 0) (T T' : Fin a → ℤ)
    (hT : ∀ p p' : Fin a, (p' : ℕ) = p + 1 → T' p = T p') :
    ∑ p, (T p * (bandSum δ p - δ p) - T' p * bandSum δ p) = 0 := by
  rcases a with - | a
  · exact Finset.sum_of_isEmpty _
  rw [Finset.sum_sub_distrib, Fin.sum_univ_succ, Fin.sum_univ_castSucc (n := a),
    bandSum_last δ (Fin.last a) rfl, hδ, mul_zero, add_zero, bandSum_sub_eq δ 0,
    dif_neg (by simp), mul_zero, zero_add, sub_eq_zero]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [bandSum_sub_eq δ p.succ, dif_pos (by simp), hT p.castSucc p.succ (by simp)]
  rfl

variable {z : ArcEnd (ι ⊕ₗ κ) (cutSizes ks n) k → ℤ}

/-- The two halves of a cut arc carry the flows `z` at its given end and at the other one; this is
their sum, which is zero for an arc that is not cut. -/
def cutDiff (A : ArcDiagram ι ks k) (b : ∀ j, Option (Fin (n j) → ArcEnd ι ks k))
    (z : ArcEnd (ι ⊕ₗ κ) (cutSizes ks n) k → ℤ) (j : κ) (p : Fin (n j)) : ℤ :=
  (cutPoint b ⟨j, p⟩).elim 0 fun e => z (cutOld n e) + z (cutOld n (A.pair e))

/-- The flow carried along the side of a band after a place. -/
def carried (A : ArcDiagram ι ks k) (b : ∀ j, Option (Fin (n j) → ArcEnd ι ks k))
    (z : ArcEnd (ι ⊕ₗ κ) (cutSizes ks n) k → ℤ) (y : Σ j, Fin (n j)) : ℤ :=
  bandSum (cutDiff A b z y.1) y.2

/-- The flow carried to a place along the side of its band. -/
def carriedIn (A : ArcDiagram ι ks k) (b : ∀ j, Option (Fin (n j) → ArcEnd ι ks k))
    (z : ArcEnd (ι ⊕ₗ κ) (cutSizes ks n) k → ℤ) (y : Σ j, Fin (n j)) : ℤ :=
  carried A b z y - cutDiff A b z y.1 y.2

/-- The flow carried along the arc at the point after a given end. -/
def alongSide (hb : IsCut A b) (z : ArcEnd (ι ⊕ₗ κ) (cutSizes ks n) k → ℤ)
    (x : ArcEnd ι ks k) : ℤ :=
  atGiven hb (carried A b z) ((rotPerm ι ks k).symm x)

/-- The flow on the diagram made from a flow after the cuts. -/
def uncutFlow (hb : IsCut A b) (z : ArcEnd (ι ⊕ₗ κ) (cutSizes ks n) k → ℤ)
    (x : ArcEnd ι ks k) : ℤ :=
  z (cutOld n x) + alongSide hb z x - alongSide hb z (A.pair x) -
    atGiven hb (fun y => cutDiff A b z y.1 y.2) x

/-- The change of the potential at a point of the diagram. -/
def sideChange (hb : IsCut A b) (z : ArcEnd (ι ⊕ₗ κ) (cutSizes ks n) k → ℤ)
    (x : ArcEnd ι ks k) : ℤ :=
  alongSide hb z x + atGiven hb (carriedIn A b z) x

variable (hb : IsParallel A b) (hz : ∀ x, z ((cutBands A b hb.isCut).pair x) = -z x)
  (hbox : ∀ j, ∑ q : Fin (n j + n j), z (cutBox n ks k j q) = 0)

include hz

omit [Fintype ι] [DecidableEq κ] in
/-- The flow at a bottom point is opposite to that at its given end. -/
theorem z_boxBottom {j : κ} {f} (hf : b j = some f) (p : Fin (n j)) :
    z (cutBox n ks k j (boxBottom p)) = -z (cutOld n (f p)) := by
  have h := hz (cutOld n (f p))
  rwa [show (cutBands A b hb.isCut).pair (cutOld n (f p)) = _ from
    cutPair_of_given hb.isCut hf p] at h

omit [Fintype ι] [DecidableEq κ] in
/-- The flow at a top point is opposite to that at the other end of its arc. -/
theorem z_boxTop {j : κ} {f} (hf : b j = some f) (p : Fin (n j)) :
    z (cutBox n ks k j (boxTop p)) = -z (cutOld n (A.pair (f p))) := by
  have h := hz (cutOld n (A.pair (f p)))
  rwa [show (cutBands A b hb.isCut).pair (cutOld n (A.pair (f p))) = _ from
    cutPair_of_pair_given hb.isCut hf p] at h

include hbox

omit [Fintype ι] [DecidableEq κ] in
/-- The two halves of the arcs of one band differ by zero in all. -/
theorem sum_cutDiff (j : κ) : ∑ p, cutDiff A b z j p = 0 := by
  rcases hj : b j with - | f
  · exact Finset.sum_eq_zero fun p _ => by simp [cutDiff, cutPoint, hj]
  have h := hbox j
  rw [Fin.sum_univ_add] at h
  have e1 : ∑ p : Fin (n j), z (cutBox n ks k j (Fin.castAdd _ p)) =
      ∑ p, -z (cutOld n (f p)) := by
    rw [← Equiv.sum_comp Fin.revPerm]
    exact Finset.sum_congr rfl fun p _ => z_boxBottom hb hz hj p
  have e2 : ∑ p : Fin (n j), z (cutBox n ks k j (Fin.natAdd _ p)) =
      ∑ p, -z (cutOld n (A.pair (f p))) :=
    Finset.sum_congr rfl fun p _ => z_boxTop hb hz hj p
  rw [e1, e2, ← Finset.sum_add_distrib] at h
  rw [← neg_eq_zero, ← Finset.sum_neg_distrib, ← h]
  exact Finset.sum_congr rfl fun p _ => by simp [cutDiff, cutPoint_of_eq_some hj p]; ring

omit [Fintype ι] [DecidableEq κ] in
/-- Nothing is carried beyond the last place of a band. -/
theorem carried_last {j : κ} (p : Fin (n j)) (hp : (p : ℕ) + 1 = n j) :
    carried A b z ⟨j, p⟩ = 0 :=
  (bandSum_last _ p hp).trans (sum_cutDiff hb hz hbox j)

omit [Fintype ι] [DecidableEq κ] in
/-- Where flow is carried on there is a next place, one region further, and the arc between them
is not cut. -/
theorem exists_next_of_carried_ne_zero {j : κ} {f} (hf : b j = some f) (p : Fin (n j))
    (h : carried A b z ⟨j, p⟩ ≠ 0) :
    ∃ p' : Fin (n j), (p' : ℕ) = p + 1 ∧
      rotPerm ι ks k (A.pair (rotPerm ι ks k (f p))) = f p' ∧
      ∀ y, cutPoint b y ≠ some (rotPerm ι ks k (f p)) ∧
        cutPoint b y ≠ some (A.pair (rotPerm ι ks k (f p))) := by
  have hp : (p : ℕ) + 1 < n j := by
    by_contra hp
    exact h (carried_last hb hz hbox p (by omega))
  exact ⟨⟨p + 1, hp⟩, rfl, hb.next p ⟨p + 1, hp⟩ hf rfl, hb.side_ne p ⟨p + 1, hp⟩ hf rfl⟩

omit [Fintype ι] [DecidableEq κ] in
/-- Nothing runs along a side at an end of a cut arc. -/
theorem alongSide_eq_zero {x : ArcEnd ι ks k}
    (hx : (∃ y, cutPoint b y = some x) ∨ ∃ y, cutPoint b y = some (A.pair x)) :
    alongSide hb.isCut z x = 0 := by
  by_cases h : ∃ y, cutPoint b y = some ((rotPerm ι ks k).symm x)
  · obtain ⟨⟨j, p⟩, hy⟩ := h
    rw [alongSide, atGiven_eq _ _ hy]
    obtain ⟨f, hf, e⟩ := cutPoint_eq_some_iff.1 hy
    by_contra hne
    obtain ⟨p', -, -, hside⟩ := exists_next_of_carried_ne_zero hb hz hbox hf p hne
    rw [e, Equiv.apply_symm_apply] at hside
    rcases hx with ⟨y', hy'⟩ | ⟨y', hy'⟩
    · exact (hside y').1 hy'
    · exact (hside y').2 hy'
  · exact atGiven_eq_zero _ _ fun y hy => h ⟨y, hy⟩

omit [Fintype ι] [DecidableEq κ] [DecidableEq ι] [Fintype κ] hz hbox in
/-- The flow carried to a place is the flow carried on from the previous one. -/
theorem carriedIn_eq (j : κ) (p : Fin (n j)) :
    carriedIn A b z ⟨j, p⟩ =
      if h : 0 < (p : ℕ) then carried A b z ⟨j, ⟨(p : ℕ) - 1, by omega⟩⟩ else 0 :=
  bandSum_sub_eq _ p

omit [Fintype ι] [DecidableEq κ] in
/-- A value carried into a given end comes along the side of the band. -/
theorem exists_side_of_carriedIn_ne_zero {x : ArcEnd ι ks k} {y : Σ j, Fin (n j)}
    (hy : cutPoint b y = some (rotPerm ι ks k (A.pair x))) (h : carriedIn A b z y ≠ 0) :
    ∃ j f p, b j = some f ∧ rotPerm ι ks k (f p) = x ∧
      carried A b z ⟨j, p⟩ = carriedIn A b z y ∧
      ∀ y', cutPoint b y' ≠ some x ∧ cutPoint b y' ≠ some (A.pair x) := by
  obtain ⟨j, p⟩ := y
  obtain ⟨f, hf, e⟩ := cutPoint_eq_some_iff.1 hy
  rw [carriedIn_eq] at h ⊢
  split_ifs at h ⊢ with hp
  swap
  · exact absurd rfl h
  obtain ⟨p', hp', hnext, hside⟩ := exists_next_of_carried_ne_zero hb hz hbox hf _ h
  obtain rfl : p' = p := Fin.ext (by simp at hp'; omega)
  have hx : rotPerm ι ks k (f ⟨(p' : ℕ) - 1, by omega⟩) = x := by
    rw [e] at hnext
    simpa [A.pair_pair] using congrArg A.pair ((rotPerm ι ks k).injective hnext)
  exact ⟨j, f, _, hf, hx, rfl, fun y' => hx ▸ hside y'⟩

omit [Fintype ι] [DecidableEq κ] in
/-- At a given end the potential changes by the flow carried to it. -/
theorem sideChange_given {j : κ} {f} (hf : b j = some f) (p : Fin (n j)) :
    sideChange hb.isCut z (f p) = carriedIn A b z ⟨j, p⟩ := by
  rw [sideChange, alongSide_eq_zero hb hz hbox (Or.inl ⟨_, cutPoint_of_eq_some hf p⟩),
    atGiven_eq _ _ (cutPoint_of_eq_some hf p), zero_add]

omit [Fintype ι] [DecidableEq κ] in
/-- At the other end of a cut arc the potential does not change. -/
theorem sideChange_pair_given {j : κ} {f} (hf : b j = some f) (p : Fin (n j)) :
    sideChange hb.isCut z (A.pair (f p)) = 0 := by
  rw [sideChange, alongSide_eq_zero hb hz hbox
    (Or.inr ⟨_, by rw [A.pair_pair]; exact cutPoint_of_eq_some hf p⟩),
    atGiven_eq_zero _ _ fun y hy => hb.isCut.ne_pair (cutPoint_of_eq_some hf p) hy, zero_add]

omit [Fintype ι] [DecidableEq κ] in
/-- After a given end the potential changes by the flow carried on from it. -/
theorem sideChange_rot_given {j : κ} {f} (hf : b j = some f) (p : Fin (n j)) :
    sideChange hb.isCut z (rotPerm ι ks k (f p)) = carried A b z ⟨j, p⟩ := by
  have h0 : atGiven hb.isCut (carriedIn A b z) (rotPerm ι ks k (f p)) = 0 := by
    by_cases h : ∃ y, cutPoint b y = some (rotPerm ι ks k (f p))
    · obtain ⟨y, hy⟩ := h
      rw [atGiven_eq _ _ hy]
      by_contra hne
      obtain ⟨j', f', p', hf', hx, -, hside⟩ :=
        exists_side_of_carriedIn_ne_zero hb hz hbox (x := A.pair (f p))
          (by rwa [A.pair_pair]) hne
      exact (hside ⟨j, p⟩).2 (by rw [A.pair_pair]; exact cutPoint_of_eq_some hf p)
    · exact atGiven_eq_zero _ _ fun y hy => h ⟨y, hy⟩
  rw [sideChange, h0, add_zero, alongSide, Equiv.symm_apply_apply,
    atGiven_eq _ _ (cutPoint_of_eq_some hf p)]

omit [Fintype ι] [DecidableEq κ] in
/-- After the other end of a cut arc the potential does not change. -/
theorem sideChange_rot_pair_given {j : κ} {f} (hf : b j = some f) (p : Fin (n j)) :
    sideChange hb.isCut z (rotPerm ι ks k (A.pair (f p))) = 0 := by
  have h0 : atGiven hb.isCut (carriedIn A b z) (rotPerm ι ks k (A.pair (f p))) = 0 := by
    by_cases h : ∃ y, cutPoint b y = some (rotPerm ι ks k (A.pair (f p)))
    · obtain ⟨y, hy⟩ := h
      rw [atGiven_eq _ _ hy]
      by_contra hne
      obtain ⟨j', f', p', hf', hx, -, hside⟩ :=
        exists_side_of_carriedIn_ne_zero hb hz hbox hy hne
      exact (hside ⟨j, p⟩).1 (cutPoint_of_eq_some hf p)
    · exact atGiven_eq_zero _ _ fun y hy => h ⟨y, hy⟩
  rw [sideChange, h0, add_zero, alongSide, Equiv.symm_apply_apply,
    atGiven_eq_zero _ _ fun y hy => hb.isCut.ne_pair (cutPoint_of_eq_some hf p) hy]

omit [DecidableEq κ] in
/-- Off the cut arcs the potential changes by the flow along the side, equally on both ends of an
arc. -/
theorem sideChange_of_not_cut {x : ArcEnd ι ks k} (h1 : ∀ y, cutPoint b y ≠ some x)
    (h2 : ∀ y, cutPoint b y ≠ some (A.pair x)) :
    sideChange hb.isCut z x = alongSide hb.isCut z x ∧
      sideChange hb.isCut z (rotPerm ι ks k (A.pair x)) = sideChange hb.isCut z x := by
  have e0 : sideChange hb.isCut z x = alongSide hb.isCut z x := by
    rw [sideChange, atGiven_eq_zero _ _ h1, add_zero]
  refine ⟨e0, ?_⟩
  rw [e0, sideChange, alongSide, Equiv.symm_apply_apply, atGiven_eq_zero _ _ h2, zero_add]
  by_cases hy : ∃ j f p, b j = some f ∧ rotPerm ι ks k (f p) = x ∧ carried A b z ⟨j, p⟩ ≠ 0
  · obtain ⟨j, f, p, hf, rfl, hne⟩ := hy
    obtain ⟨p', hp', hnext, -⟩ := exists_next_of_carried_ne_zero hb hz hbox hf p hne
    rw [alongSide, Equiv.symm_apply_apply, atGiven_eq _ _ (cutPoint_of_eq_some hf p), hnext,
      atGiven_eq _ _ (cutPoint_of_eq_some hf p'), carriedIn_eq, dif_pos (by omega)]
    congr
    omega
  · have hl : alongSide hb.isCut z x = 0 := by
      by_cases h : ∃ y, cutPoint b y = some ((rotPerm ι ks k).symm x)
      · obtain ⟨⟨j, p⟩, hp⟩ := h
        rw [alongSide, atGiven_eq _ _ hp]
        obtain ⟨f, hf, e⟩ := cutPoint_eq_some_iff.1 hp
        by_contra hne
        exact hy ⟨j, f, p, hf, by rw [e, Equiv.apply_symm_apply], hne⟩
      · exact atGiven_eq_zero _ _ fun y hy => h ⟨y, hy⟩
    rw [hl]
    by_cases h : ∃ y, cutPoint b y = some (rotPerm ι ks k (A.pair x))
    · obtain ⟨y, hy'⟩ := h
      rw [atGiven_eq _ _ hy']
      by_contra hne
      obtain ⟨j, f, p, hf, hx, he, -⟩ := exists_side_of_carriedIn_ne_zero hb hz hbox hy' hne
      exact hy ⟨j, f, p, hf, hx, he ▸ hne⟩
    · exact atGiven_eq_zero _ _ fun y hy => h ⟨y, hy⟩

omit [Fintype ι] [DecidableEq κ] in
/-- At a given end the uncut flow is minus the flow at the other half of its arc. -/
theorem uncutFlow_given {j : κ} {f} (hf : b j = some f) (p : Fin (n j)) :
    uncutFlow hb.isCut z (f p) = -z (cutOld n (A.pair (f p))) := by
  rw [uncutFlow, alongSide_eq_zero hb hz hbox (Or.inl ⟨_, cutPoint_of_eq_some hf p⟩),
    alongSide_eq_zero hb hz hbox
      (Or.inr ⟨_, by rw [A.pair_pair]; exact cutPoint_of_eq_some hf p⟩),
    atGiven_eq _ _ (cutPoint_of_eq_some hf p)]
  simp [cutDiff, cutPoint_of_eq_some hf p]

omit [Fintype ι] [DecidableEq κ] in
/-- At the other end of a cut arc the uncut flow is the flow there. -/
theorem uncutFlow_pair_given {j : κ} {f} (hf : b j = some f) (p : Fin (n j)) :
    uncutFlow hb.isCut z (A.pair (f p)) = z (cutOld n (A.pair (f p))) := by
  rw [uncutFlow, A.pair_pair,
    alongSide_eq_zero hb hz hbox (Or.inl ⟨_, cutPoint_of_eq_some hf p⟩),
    alongSide_eq_zero hb hz hbox
      (Or.inr ⟨_, by rw [A.pair_pair]; exact cutPoint_of_eq_some hf p⟩),
    atGiven_eq_zero _ _ fun y hy => hb.isCut.ne_pair (cutPoint_of_eq_some hf p) hy]
  simp

omit [Fintype ι] [DecidableEq κ] in
/-- The uncut flow is odd along the arcs. -/
theorem uncutFlow_pair (x : ArcEnd ι ks k) :
    uncutFlow hb.isCut z (A.pair x) = -uncutFlow hb.isCut z x := by
  rcases given_or_pair_given_or_not_cut (A := A) b x with
    ⟨j, f, hf, p, rfl⟩ | ⟨j, f, hf, p, rfl⟩ | ⟨h1, h2⟩
  · rw [uncutFlow_given hb hz hbox hf, uncutFlow_pair_given hb hz hbox hf, neg_neg]
  · rw [A.pair_pair, uncutFlow_given hb hz hbox hf, uncutFlow_pair_given hb hz hbox hf]
  · have h := hz (cutOld n x)
    rw [show (cutBands A b hb.isCut).pair (cutOld n x) = _ from
      cutPair_of_not_cut hb.isCut h1 h2] at h
    rw [uncutFlow, uncutFlow, A.pair_pair, atGiven_eq_zero _ _ h1, atGiven_eq_zero _ _ h2, h]
    ring

omit [DecidableEq κ] in
/-- The uncut flow sums to zero on a circle where the cut one does. -/
theorem sum_uncutFlow (t : Option ι)
    (hw : ∑ x, (if circle x = t then (1 : ℤ) else 0) * z (cutOld n x) = 0) :
    ∑ x, (if circle x = t then (1 : ℤ) else 0) * uncutFlow hb.isCut z x = 0 := by
  let G : ArcEnd ι ks k → ℤ := fun x => if circle x = t then 1 else 0
  have e1 : ∑ x, G x * alongSide hb.isCut z x = ∑ x, G x * atGiven hb.isCut (carried A b z) x := by
    rw [← Equiv.sum_comp (rotPerm ι ks k)]
    exact Finset.sum_congr rfl fun x _ => by simp [G, alongSide, circle_rot]
  have e2 : ∑ x, G x * alongSide hb.isCut z (A.pair x) =
      ∑ x, G (A.pair (rotPerm ι ks k x)) * atGiven hb.isCut (carried A b z) x := by
    rw [← Equiv.sum_comp ((rotPerm ι ks k).trans A.pairPerm)]
    refine Finset.sum_congr rfl fun x _ => ?_
    change G (A.pair (rotPerm ι ks k x)) * atGiven hb.isCut (carried A b z)
      ((rotPerm ι ks k).symm (A.pair (A.pair (rotPerm ι ks k x)))) = _
    rw [A.pair_pair, Equiv.symm_apply_apply]
  change ∑ x, G x * uncutFlow hb.isCut z x = 0
  simp only [uncutFlow, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hw, zero_add, e1, e2, sum_mul_atGiven, sum_mul_atGiven, sum_mul_atGiven,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Fintype.sum_sigma]
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases hj : b j with - | f
  · exact Finset.sum_eq_zero fun p _ => by simp [cutPoint, hj]
  · refine Eq.trans ?_ (sum_bandSum_shift (cutDiff A b z j) (sum_cutDiff hb hz hbox j)
      (fun p => G (f p)) (fun p => G (A.pair (rotPerm ι ks k (f p)))) fun p p' hp => ?_)
    · refine Finset.sum_congr rfl fun p _ => ?_
      simp [cutPoint_of_eq_some hj p, carried, mul_sub]
      ring
    · simp only [G]
      rw [← hb.next p p' hj hp, circle_rot]

omit hz hbox in
/-- **Cutting parallel arcs keeps the plane.**  The diagram left by cutting bands of parallel arcs
by boxes is drawable when the diagram is: a flow after the cuts gives a flow on the diagram by
carrying the differences at the cuts along the side of each band, and a potential of that flow
gives one after the cuts. -/
theorem isDrawable_cutBands (hA : A.IsDrawable) :
    (cutBands A b hb.isCut).IsDrawable := by
  refine isDrawable_of_forall_exists_potential fun z hz hout hin => ?_
  have hbox : ∀ j, ∑ q : Fin (n j + n j), z (cutBox n ks k j q) = 0 :=
    fun j => hin (toLex (Sum.inr j))
  have hsum := sum_uncutFlow hb hz hbox
  obtain ⟨g, hg, hgφ⟩ := hA.exists_potential (fun x => (uncutFlow hb.isCut z x : ℚ))
    (fun x => by simp only [uncutFlow_pair hb hz hbox, Int.cast_neg])
    (by
      have h := hsum none (by simpa [Fintype.sum_sum_type, circle, cutOld] using hout)
      simp [Fintype.sum_sum_type, circle] at h
      exact_mod_cast h)
    (fun i => by
      have h := hsum (some i) (by
        simp [Fintype.sum_sum_type, Fintype.sum_sigma, circle, cutOld, Finset.sum_ite_irrel]
        exact hin (toLex (Sum.inl i)))
      simp [Fintype.sum_sum_type, Fintype.sum_sigma, circle] at h
      rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl]) (by simp)] at h
      simp at h
      exact_mod_cast h)
  let F : κ → ℕ → ℚ := fun j l => ∑ i ∈ Finset.range l,
    if h : i < n j + n j then (z (cutBox n ks k j ⟨i, h⟩) : ℚ) else 0
  let boxPot : ∀ j, Fin (n j + n j) → ℚ := fun j q =>
    match b j with
    | none => -F j q
    | some f => Fin.addCases (fun p => g (A.pair (f p.rev)) - carried A b z ⟨j, p.rev⟩)
        (fun p => g (f p)) q
  let G : ArcEnd (ι ⊕ₗ κ) (cutSizes ks n) k → ℚ := fun
    | Sum.inl q => g (Sum.inl q) - sideChange hb.isCut z (Sum.inl q)
    | Sum.inr ⟨Sum.inl i, p⟩ => g (Sum.inr ⟨i, p⟩) - sideChange hb.isCut z (Sum.inr ⟨i, p⟩)
    | Sum.inr ⟨Sum.inr j, q⟩ => boxPot j q
  have Gold : ∀ x, G (cutOld n x) = g x - sideChange hb.isCut z x := by
    rintro (q | ⟨i, p⟩) <;> rfl
  have Gbot : ∀ {j f} (_ : b j = some f) (p : Fin (n j)),
      G (cutBox n ks k j (boxBottom p)) = g (A.pair (f p)) - carried A b z ⟨j, p⟩ := by
    intro j f hf p
    change boxPot j (boxBottom p) = _
    simp [boxPot, hf, boxBottom]
  have Gtop : ∀ {j f} (_ : b j = some f) (p : Fin (n j)),
      G (cutBox n ks k j (boxTop p)) = g (f p) := by
    intro j f hf p
    change boxPot j (boxTop p) = _
    simp only [boxPot, hf]
    exact Fin.addCases_right p
  have Gfree : ∀ {j} (_ : b j = none) (q : Fin (n j + n j)),
      G (cutBox n ks k j q) = -F j q := by
    intro j hj q
    change boxPot j q = _
    simp only [boxPot, hj]
  have gpair : ∀ x, g (rotPerm ι ks k x) = g (A.pair x) := fun x => by
    simpa [A.pair_pair] using hg (A.pair x)
  have gnext : ∀ {j f} (_ : b j = some f) (p p' : Fin (n j)), (p' : ℕ) = p + 1 →
      g (f p') = g (A.pair (f p)) := by
    intro j f hf p p' hp
    rw [← hb.next p p' hf hp, hg, gpair]
  have fin_rot : ∀ {a : ℕ} (q : Fin a), (finRotate a q : ℕ) =
      if (q : ℕ) + 1 = a then 0 else (q : ℕ) + 1 := by
    intro a q
    rcases a with - | a
    · exact q.elim0
    · rw [coe_finRotate]
      simp [Fin.ext_iff]
  have Fsucc : ∀ j l (h : l < n j + n j),
      F j (l + 1) = F j l + (z (cutBox n ks k j ⟨l, h⟩) : ℚ) := by
    intro j l h
    simp only [F, Finset.sum_range_succ, dif_pos h]
  have Fsym : ∀ {j} (_ : b j = none) l, l ≤ n j + n j → F j (n j + n j - l) = F j l := by
    intro j hj l hl
    induction l with
    | zero =>
      have e0 : F j (n j + n j) = ((∑ q : Fin (n j + n j), z (cutBox n ks k j q) : ℤ) : ℚ) := by
        simp only [F, Finset.sum_range, Int.cast_sum, Fin.is_lt, dite_true, Fin.eta]
      rw [Nat.sub_zero, e0, hbox j]
      simp [F]
    | succ l ih =>
      have e1 := Fsucc j (n j + n j - (l + 1)) (by omega)
      rw [show n j + n j - (l + 1) + 1 = n j + n j - l by omega, ih (by omega)] at e1
      have e3 := hz (cutBox n ks k j ⟨l, by omega⟩)
      rw [show (cutBands A b hb.isCut).pair (cutBox n ks k j ⟨l, by omega⟩) = _ from
        cutPair_cutBox_none hb.isCut hj _,
        show (⟨l, by omega⟩ : Fin (n j + n j)).rev = ⟨n j + n j - (l + 1), by omega⟩ from
          Fin.ext (by simp [Fin.val_rev])] at e3
      rw [e3] at e1
      push_cast at e1
      rw [Fsucc j l (by omega)]
      linarith
  refine ⟨G, fun y => ?_, fun y => ?_⟩
  · induction y using cut_cases with
    | old x =>
      rcases given_or_pair_given_or_not_cut (A := A) b x with
        ⟨j, f, hf, p, rfl⟩ | ⟨j, f, hf, p, rfl⟩ | ⟨g1, g2⟩
      · rw [show (cutBands A b hb.isCut).pair (cutOld n (f p)) = _ from
          cutPair_of_given hb.isCut hf p, rotPerm_cutBox, Gold,
          sideChange_given hb hz hbox hf p, carriedIn_eq]
        split_ifs with hp
        · have e : finRotate _ (boxBottom p) =
              boxBottom (⟨(p : ℕ) - 1, by omega⟩ : Fin (n j)) := by
            apply Fin.ext
            rw [fin_rot]
            rw [if_neg (by simp [boxBottom, Fin.val_rev]; omega)]
            simp [boxBottom, Fin.val_rev]
            omega
          rw [e, Gbot hf, ← gnext hf ⟨(p : ℕ) - 1, by omega⟩ p (by simp; omega)]
        · have e : finRotate _ (boxBottom p) = boxTop p := by
            apply Fin.ext
            rw [fin_rot]
            rw [if_neg (by simp [boxBottom, Fin.val_rev]; omega)]
            simp [boxBottom, boxTop, Fin.val_rev]
            omega
          rw [e, Gtop hf]
          simp
      · rw [show (cutBands A b hb.isCut).pair (cutOld n (A.pair (f p))) = _ from
          cutPair_of_pair_given hb.isCut hf p, rotPerm_cutBox, Gold,
          sideChange_pair_given hb hz hbox hf p, Int.cast_zero, sub_zero]
        rcases Nat.lt_or_ge ((p : ℕ) + 1) (n j) with hp | hp
        · have e : finRotate _ (boxTop p) = boxTop (⟨(p : ℕ) + 1, hp⟩ : Fin (n j)) := by
            apply Fin.ext
            rw [fin_rot]
            simp [boxTop]
            split_ifs <;> omega
          rw [e, Gtop hf, gnext hf p ⟨(p : ℕ) + 1, hp⟩ rfl]
        · have e : finRotate _ (boxTop p) = boxBottom p := by
            apply Fin.ext
            rw [fin_rot]
            simp [boxBottom, boxTop, Fin.val_rev]
            split_ifs <;> omega
          rw [e, Gbot hf, carried_last hb hz hbox p (by omega)]
          simp
      · rw [show (cutBands A b hb.isCut).pair (cutOld n x) = _ from
          cutPair_of_not_cut hb.isCut g1 g2, rotPerm_cutOld, Gold, Gold, hg,
          (sideChange_of_not_cut hb hz hbox g1 g2).2]
    | box j q =>
      rcases hj : b j with - | f
      · rw [show (cutBands A b hb.isCut).pair (cutBox n ks k j q) = _ from
          cutPair_cutBox_none hb.isCut hj q, rotPerm_cutBox, Gfree hj, Gfree hj, fin_rot,
          Fin.val_rev]
        split_ifs with h
        · rw [show (q : ℕ) = 0 by omega]
        · rw [show n j + n j - ((q : ℕ) + 1) + 1 = n j + n j - q by omega, Fsym hj q (by omega)]
      · rcases boxBottom_or_boxTop q with ⟨p, rfl⟩ | ⟨p, rfl⟩
        · rw [show (cutBands A b hb.isCut).pair (cutBox n ks k j (boxBottom p)) = _ from
            cutPair_boxBottom hb.isCut hj p, rotPerm_cutOld, Gold, Gbot hj,
            sideChange_rot_given hb hz hbox hj, gpair]
        · rw [show (cutBands A b hb.isCut).pair (cutBox n ks k j (boxTop p)) = _ from
            cutPair_boxTop hb.isCut hj p, rotPerm_cutOld, Gold, Gtop hj,
            sideChange_rot_pair_given hb hz hbox hj, hg]
          simp
  · induction y using cut_cases with
    | old x =>
      have h1 := hgφ x
      beta_reduce at h1
      rcases given_or_pair_given_or_not_cut (A := A) b x with
        ⟨j, f, hf, p, rfl⟩ | ⟨j, f, hf, p, rfl⟩ | ⟨g1, g2⟩
      · rw [show (cutBands A b hb.isCut).pair (cutOld n (f p)) = _ from
          cutPair_of_given hb.isCut hf p, Gold, Gbot hf, sideChange_given hb hz hbox hf p]
        rw [uncutFlow_given hb hz hbox hf] at h1
        have h3 : carriedIn A b z ⟨j, p⟩ = carried A b z ⟨j, p⟩ -
            (z (cutOld n (f p)) + z (cutOld n (A.pair (f p)))) := by
          simp [carriedIn, cutDiff, cutPoint_of_eq_some hf p]
        rw [h3]
        push_cast at h1 ⊢
        linarith
      · rw [show (cutBands A b hb.isCut).pair (cutOld n (A.pair (f p))) = _ from
          cutPair_of_pair_given hb.isCut hf p, Gold, Gtop hf,
          sideChange_pair_given hb hz hbox hf p]
        rw [uncutFlow_pair_given hb hz hbox hf, A.pair_pair] at h1
        push_cast
        linarith
      · rw [show (cutBands A b hb.isCut).pair (cutOld n x) = _ from
          cutPair_of_not_cut hb.isCut g1 g2, Gold, Gold,
          (sideChange_of_not_cut hb hz hbox g1 g2).1,
          (sideChange_of_not_cut hb hz hbox g2 (by rwa [A.pair_pair])).1]
        rw [uncutFlow, atGiven_eq_zero _ _ g1] at h1
        push_cast at h1
        linarith
    | box j q =>
      rcases hj : b j with - | f
      · rw [show (cutBands A b hb.isCut).pair (cutBox n ks k j q) = _ from
          cutPair_cutBox_none hb.isCut hj q, Gfree hj, Gfree hj, Fin.val_rev,
          Fsym hj _ (by omega), Fsucc j q q.isLt]
        simp
      · rcases boxBottom_or_boxTop q with ⟨p, rfl⟩ | ⟨p, rfl⟩
        · have h1 := hgφ (f p)
          beta_reduce at h1
          rw [show (cutBands A b hb.isCut).pair (cutBox n ks k j (boxBottom p)) = _ from
            cutPair_boxBottom hb.isCut hj p, z_boxBottom hb hz hj, Gold, Gbot hj,
            sideChange_given hb hz hbox hj]
          rw [uncutFlow_given hb hz hbox hj] at h1
          simp [carriedIn, cutDiff, cutPoint_of_eq_some hj p] at h1 ⊢
          linarith
        · have h1 := hgφ (f p)
          beta_reduce at h1
          rw [show (cutBands A b hb.isCut).pair (cutBox n ks k j (boxTop p)) = _ from
            cutPair_boxTop hb.isCut hj p, z_boxTop hb hz hj, Gold, Gtop hj,
            sideChange_pair_given hb hz hbox hj]
          rw [uncutFlow_given hb hz hbox hj] at h1
          push_cast at h1 ⊢
          linarith

end Planar

end ArcDiagram

end BarNatan
