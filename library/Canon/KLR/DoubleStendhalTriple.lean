/-
The compositions of double Stendhal diagrams, one on top of the other and one beside the other,
and of double Stendhal triples, after Webster, Knot invariants and higher representation theory,
§4.5.
-/
import Canon.KLR.DoubleStendhalDiagram
import Mathlib.Algebra.Group.WithOne.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Tactic.Abel

/-!
# Horizontal composition of double Stendhal triples

A double Stendhal diagram is drawn in a strip. What it shows along its bottom or along its top
is a double Stendhal triple: the labels and directions of the black strands, the weights of the
red strands, the places of the red strands among the black ones, and the weights of the regions
on the far left and on the far right.

Two diagrams are composed horizontally, one beside the other, when the label on the right of the
left diagram is the label on the left of the right diagram. The triples along the edges of a
horizontal composite are the horizontal composites of the triples of the two diagrams.

## Main definitions

* `KLR.DoubleStendhalTriple D`: the double Stendhal triples of a root datum `D`.
* `KLR.DoubleStendhalTriple.horizontalComp h₂ h₁`: the horizontal composite `h₂ h₁` of triples,
  in which the strands of `h₁` stand on the left of the strands of `h₂`.
-/

universe u v w

namespace KLR

variable {I : Type u} {C : Matrix I I ℤ} {X : Type v} {Y : Type w} [AddCommGroup X]
  [AddCommGroup Y]

/-- A **double Stendhal triple** `h = (i, λ, κ, L, R)` of a root datum `D` with simple roots
`α_i`: what a double Stendhal diagram shows along a horizontal line.

* `black` is the sequence `i`: for each of the `n` black strands, from the left, its label and
  its direction, `true` for a strand that points upward and `false` for one that points
  downward;
* `red` is the sequence `λ`: for each of the `ℓ` red strands, from the left, a dominant weight;
* `kappa` is the weakly increasing map `κ`: the red strand `j` stands immediately on the right
  of the first `kappa j` black strands, so `kappa j` is one of `0, …, n`;
* `left` and `right` are the weights `L` and `R` of the regions on the far left and on the far
  right, and they satisfy `L + ∑ λ_k + ∑ α_{i_m} = R`, where a black strand with the label `i`
  counts for the simple root `α_i` if it points upward and for `-α_i` if it points downward.

See more: webster-knot-invariants-higher-rep p.39
Convention: the sequences i and λ are lists; strands are counted from 0 from the left, so κ is a map from {0, …, ℓ - 1} to {0, …, n}; the sign + of a black strand is `true`, the sign − is `false`. -/
structure DoubleStendhalTriple (D : C.RootDatum X Y) where
  /-- The label and the direction of each black strand, from the left. -/
  black : List (I × Bool)
  /-- The dominant weight of each red strand, from the left. -/
  red : List D.dominantWeights
  /-- The number of black strands on the left of each red strand. -/
  kappa : Fin red.length →o Fin (black.length + 1)
  /-- The weight of the region on the far left. -/
  left : X
  /-- The weight of the region on the far right. -/
  right : X
  /-- The weight on the right is the weight on the left plus the weights of the red strands and
  the signed simple roots of the black strands. -/
  left_add_eq : left + (red.map fun μ : D.dominantWeights => (μ : X)).sum +
    (black.map fun x => if x.2 then D.simpleRoot x.1 else -D.simpleRoot x.1).sum = right

namespace DoubleStendhalTriple

variable {D : C.RootDatum X Y}

/-- The map `κ` of the horizontal composite `h₂ h₁`, in which the `n₁` black and `ℓ₁` red
strands of `h₁` stand on the left of the strands of `h₂`: a red strand `j < ℓ₁`, which is a red
strand of `h₁`, has the `κ₁ j` black strands on its left that it has in `h₁`, and a red strand
`j ≥ ℓ₁`, which is the red strand `j - ℓ₁` of `h₂`, has `κ₂ (j - ℓ₁) + n₁` black strands on its
left. -/
def horizontalComp.kappa (h₂ h₁ : DoubleStendhalTriple D) :
    Fin (h₁.red ++ h₂.red).length →o Fin ((h₁.black ++ h₂.black).length + 1) where
  toFun j :=
    if h : (j : ℕ) < h₁.red.length then
      ⟨h₁.kappa ⟨j, h⟩, by
        have h1 := (h₁.kappa ⟨j, h⟩).isLt
        have h2 := List.length_append (as := h₁.black) (bs := h₂.black)
        omega⟩
    else
      ⟨h₂.kappa ⟨j - h₁.red.length, by
          have h1 := j.isLt
          have h2 := List.length_append (as := h₁.red) (bs := h₂.red)
          omega⟩ + h₁.black.length, by
        have h1 := (h₂.kappa ⟨j - h₁.red.length, by
          have h1 := j.isLt
          have h2 := List.length_append (as := h₁.red) (bs := h₂.red)
          omega⟩).isLt
        have h2 := List.length_append (as := h₁.black) (bs := h₂.black)
        omega⟩
  monotone' := by
    intro a b hab
    have hab' : (a : ℕ) ≤ b := hab
    by_cases ha : (a : ℕ) < h₁.red.length <;> by_cases hb : (b : ℕ) < h₁.red.length
    · simp only [dif_pos ha, dif_pos hb, Fin.mk_le_mk, Fin.val_fin_le]
      exact h₁.kappa.monotone hab'
    · simp only [dif_pos ha, dif_neg hb, Fin.mk_le_mk]
      have := (h₁.kappa ⟨a, ha⟩).isLt
      omega
    · omega
    · simp only [dif_neg ha, dif_neg hb, Fin.mk_le_mk, add_le_add_iff_right, Fin.val_fin_le]
      exact h₂.kappa.monotone (Fin.mk_le_mk.2 (by omega))

/-- When the weight on the left of `h₂` is the weight on the right of `h₁`, the weight on the
left of `h₁`, the weights of the red strands of `h₁` and `h₂` and the signed simple roots of
their black strands add up to the weight on the right of `h₂`. -/
theorem horizontalComp.left_add_eq (h₂ h₁ : DoubleStendhalTriple D) (h : h₂.left = h₁.right) :
    h₁.left + ((h₁.red ++ h₂.red).map fun μ : D.dominantWeights => (μ : X)).sum +
      ((h₁.black ++ h₂.black).map fun x =>
        if x.2 then D.simpleRoot x.1 else -D.simpleRoot x.1).sum = h₂.right := by
  rw [List.map_append, List.sum_append, List.map_append, List.sum_append, ← h₂.left_add_eq, h,
    ← h₁.left_add_eq]
  abel

open scoped Classical in
/-- The horizontal composite `h₂ h₁` of two double Stendhal triples, the strands of `h₁` on the
left of the strands of `h₂`. If the weight `L₂` on the left of `h₂` is not the weight `R₁` on
the right of `h₁`, then `h₂ h₁ = 0`. Otherwise `h₂ h₁ = (i, λ, κ, L, R)`, where `i` and `λ` are
the sequences of `h₁` followed by those of `h₂`, where `κ j = κ₁ j` for a red strand `j` of
`h₁` and `κ (ℓ₁ + j) = κ₂ j + n₁` for the red strand `j` of `h₂`, and where `L = L₁` and
`R = R₂`. -/
noncomputable def horizontalComp (h₂ h₁ : DoubleStendhalTriple D) :
    WithZero (DoubleStendhalTriple D) :=
  if h : h₂.left = h₁.right then
    ((⟨h₁.black ++ h₂.black, h₁.red ++ h₂.red, horizontalComp.kappa h₂ h₁, h₁.left, h₂.right,
      horizontalComp.left_add_eq h₂ h₁ h⟩ : DoubleStendhalTriple D) :
      WithZero (DoubleStendhalTriple D))
  else 0

end DoubleStendhalTriple

namespace DoubleStendhalDiagram

variable {D : C.RootDatum X Y}

/-! ### The labels of the regions of a stack of slices -/

/-- The label of the region on the right of the first `j` ends of the list `s` of ends on a
horizontal line whose leftmost region has the label `L`: the label `L` plus the weights of
these ends. For `j = s.length` it is the label of the rightmost region. -/
def regionWeight (D : C.RootDatum X Y) (L : X) (s : List (Letter D)) (j : ℕ) : X :=
  L + ((s.take j).map (Letter.weight D)).sum

/-- The labels `regionWeight D L s` obey the rules at the ends `s`. -/
theorem isLineLabelling_regionWeight (L : X) (s : List (Letter D)) :
    IsLineLabelling D s (regionWeight D L s) := by
  intro j hj
  unfold regionWeight
  rw [List.take_succ_eq_append_getElem hj, List.map_append, List.sum_append, add_assoc]
  simp

/-- The ends along the top of a dot, crossing, cup or cap have the total weight of the ends
along its bottom. -/
theorem sum_weight_top (g : Gen D) :
    (g.top.map (Letter.weight D)).sum = (g.bottom.map (Letter.weight D)).sum := by
  rcases g with x | x | x | x
  · rfl
  · simp [Gen.top, Gen.bottom, add_comm]
  · rcases x with ⟨i, _ | _⟩ <;> simp [Gen.top, Gen.bottom, Letter.weight]
  · rcases x with ⟨i, _ | _⟩ <;> simp [Gen.top, Gen.bottom, Letter.weight]

/-- The labels that the rules give to the regions of a list `w` of slices above the ends `s`,
from the label `L` of the leftmost region: `labelling L w s k j` is the label of the `j`-th
region along the line with `k` slices above it. -/
def labelling (L : X) : List (Piece D) → List (Letter D) → ℕ → ℕ → X
  | [], s, _ => regionWeight D L s
  | p :: _, _, 0 => regionWeight D L p.top
  | _ :: w, s, k + 1 => labelling L w s k

/-- Along the top of a stack, `labelling` gives the labels `regionWeight` of the top ends. -/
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

/-- The labels `labelling L w s` of the regions of a stack obey the rules at the strands, and
each region beside a dot, crossing, cup or cap has one label. -/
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
    refine ⟨isLineLabelling_regionWeight L _, isLineLabelling_regionWeight L _, ?_, ?_⟩
    · intro j hj
      simp [regionWeight, Piece.top, Piece.bottom, List.take_append_of_le_length hj]
    · intro j _
      have h : ∀ a : List (Letter D), (p.1 ++ a ++ p.2.2).take (p.1.length + a.length + j) =
          p.1 ++ a ++ p.2.2.take j := by
        intro a
        rw [← List.length_append, List.take_length_add_append]
      simp only [regionWeight, Piece.top, Piece.bottom, h, List.map_append, List.sum_append,
        sum_weight_top]

/-! ### Vertical composition -/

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

/-- A move of planar isotopy in the lower part of a list of slices. -/
theorem slide_append_left (x : List (Piece D)) {w w' : List (Piece D)} (h : Slide w w') :
    Slide (x ++ w) (x ++ w') := by
  obtain ⟨a, b, p, q, hpq, rfl, rfl⟩ := h
  exact ⟨x ++ a, b, p, q, hpq, by simp only [List.append_assoc],
    by simp only [List.append_assoc]⟩

/-- A move of planar isotopy in the upper part of a list of slices. -/
theorem slide_append_right (x : List (Piece D)) {w w' : List (Piece D)} (h : Slide w w') :
    Slide (w ++ x) (w' ++ x) := by
  obtain ⟨a, b, p, q, hpq, rfl, rfl⟩ := h
  exact ⟨a, b ++ x, p, q, hpq, by simp only [List.append_assoc],
    by simp only [List.append_assoc]⟩

/-! ### Horizontal composition -/

/-- The slice `p` with the ends `v` of further straight strands on its right. -/
def Piece.padRight (v : List (Letter D)) (p : Piece D) : Piece D :=
  (p.1, p.2.1, p.2.2 ++ v)

/-- The slice `p` with the ends `u` of further straight strands on its left. -/
def Piece.padLeft (u : List (Letter D)) (p : Piece D) : Piece D :=
  (u ++ p.1, p.2.1, p.2.2)

/-- A stack with further straight strands on its right is a stack. -/
theorem isStack_map_padRight (v : List (Letter D)) {w : List (Piece D)}
    {s t : List (Letter D)} (h : IsStack w s t) :
    IsStack (w.map (Piece.padRight v)) (s ++ v) (t ++ v) := by
  induction w generalizing t with
  | nil =>
    have hst : s = t := h
    rw [hst]
    rfl
  | cons p w ih =>
    obtain ⟨h1, rfl, h3⟩ := h
    exact ⟨h1, by simp [Piece.padRight, Piece.top], by
      simpa [Piece.padRight, Piece.bottom] using ih h3⟩

/-- A stack with further straight strands on its left is a stack. -/
theorem isStack_map_padLeft (u : List (Letter D)) {w : List (Piece D)}
    {s t : List (Letter D)} (h : IsStack w s t) :
    IsStack (w.map (Piece.padLeft u)) (u ++ s) (u ++ t) := by
  induction w generalizing t with
  | nil =>
    have hst : s = t := h
    rw [hst]
    rfl
  | cons p w ih =>
    obtain ⟨h1, rfl, h3⟩ := h
    exact ⟨h1, by simp [Piece.padLeft, Piece.top], by
      simpa [Piece.padLeft, Piece.bottom] using ih h3⟩

/-- A move of planar isotopy stays one beside further straight strands on the right. -/
theorem slide_map_padRight (x : List (Letter D)) {w w' : List (Piece D)} (h : Slide w w') :
    Slide (w.map (Piece.padRight x)) (w'.map (Piece.padRight x)) := by
  obtain ⟨a, b, p, q, hpq, rfl, rfl⟩ := h
  refine ⟨a.map (Piece.padRight x), b.map (Piece.padRight x), p.map (Piece.padRight x),
    q.map (Piece.padRight x), ?_, by simp, by simp⟩
  rcases hpq with ⟨u, m, v, g, g', rfl, rfl⟩ | ⟨u, v, i, up, rfl, rfl⟩ |
    ⟨u, v, i, up, rfl, rfl⟩ | ⟨u, v, i, up, rfl, rfl⟩ | ⟨u, v, i, up, rfl, rfl⟩ |
    ⟨u, v, i, up, c, rfl, rfl⟩ | ⟨u, v, i, up, c, rfl, rfl⟩
  · exact Or.inl ⟨u, m, v ++ x, g, g', by simp [Piece.padRight], by simp [Piece.padRight]⟩
  · exact Or.inr (Or.inl ⟨u, v ++ x, i, up, by simp [Piece.padRight], by simp⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨u, v ++ x, i, up, by simp [Piece.padRight], by simp⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨u, v ++ x, i, up, by simp [Piece.padRight], by simp [Piece.padRight]⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨u, v ++ x, i, up, by simp [Piece.padRight], by simp [Piece.padRight]⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨u, v ++ x, i, up, c, by simp [Piece.padRight], by simp [Piece.padRight]⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨u, v ++ x, i, up, c, by simp [Piece.padRight], by simp [Piece.padRight]⟩)))))

/-- A move of planar isotopy stays one beside further straight strands on the left. -/
theorem slide_map_padLeft (x : List (Letter D)) {w w' : List (Piece D)} (h : Slide w w') :
    Slide (w.map (Piece.padLeft x)) (w'.map (Piece.padLeft x)) := by
  obtain ⟨a, b, p, q, hpq, rfl, rfl⟩ := h
  refine ⟨a.map (Piece.padLeft x), b.map (Piece.padLeft x), p.map (Piece.padLeft x),
    q.map (Piece.padLeft x), ?_, by simp, by simp⟩
  rcases hpq with ⟨u, m, v, g, g', rfl, rfl⟩ | ⟨u, v, i, up, rfl, rfl⟩ |
    ⟨u, v, i, up, rfl, rfl⟩ | ⟨u, v, i, up, rfl, rfl⟩ | ⟨u, v, i, up, rfl, rfl⟩ |
    ⟨u, v, i, up, c, rfl, rfl⟩ | ⟨u, v, i, up, c, rfl, rfl⟩
  · exact Or.inl ⟨x ++ u, m, v, g, g', by simp [Piece.padLeft], by simp [Piece.padLeft]⟩
  · exact Or.inr (Or.inl ⟨x ++ u, v, i, up, by simp [Piece.padLeft], by simp⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨x ++ u, v, i, up, by simp [Piece.padLeft], by simp⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨x ++ u, v, i, up, by simp [Piece.padLeft], by simp [Piece.padLeft]⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨x ++ u, v, i, up, by simp [Piece.padLeft], by simp [Piece.padLeft]⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨x ++ u, v, i, up, c, by simp [Piece.padLeft], by simp [Piece.padLeft]⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨x ++ u, v, i, up, c, by simp [Piece.padLeft], by simp [Piece.padLeft]⟩)))))

/-- The slices of two diagrams set side by side, the stack `wB` from `s` to `t` on the left of
the stack `wA` from `s'` to `t'`: the slices of `wB`, beside the straight strands with the ends
`t'` on their right, followed by the slices of `wA`, beside the straight strands with the ends
`s` on their left. -/
def besideStack (wB : List (Piece D)) (s : List (Letter D)) (wA : List (Piece D))
    (t' : List (Letter D)) : List (Piece D) :=
  wB.map (Piece.padRight t') ++ wA.map (Piece.padLeft s)

/-- Two stacks side by side are a stack, from the ends along the two bottoms to the ends along
the two tops. -/
theorem isStack_besideStack {wB wA : List (Piece D)} {s t s' t' : List (Letter D)}
    (hB : IsStack wB s t) (hA : IsStack wA s' t') :
    IsStack (besideStack wB s wA t') (s ++ s') (t ++ t') :=
  (isStack_append_iff _ _ _ _).2 ⟨s ++ t', isStack_map_padRight t' hB, isStack_map_padLeft s hA⟩

end DoubleStendhalDiagram

end KLR
