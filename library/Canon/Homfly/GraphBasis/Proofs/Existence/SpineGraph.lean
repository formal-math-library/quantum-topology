/-
The ribbon graph of the spine.
-/
import Canon.Homfly.GraphBasis.Proofs.Existence.Curves
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# The ribbon graph of the spine

One ribbon for each edge and one coupon for each vertex; all ribbon ends are on the top bases of
the coupons, from left to right in the order of their places on the squares.

## Main definitions

* `SkeinStructure.GraphBasis.vertexEnds`: the ends at a vertex, from left to right.
* `SkeinStructure.GraphBasis.spineGraph`, `spineColouring`: the coloured ribbon graph.

## Main results

* `SkeinStructure.GraphBasis.mem_vertexEnds_iff`, `isFree_spineGraph_iff`.
-/

open Set RibbonGraphB CategoryTheory MonoidalCategory

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable (G n : ℕ)

/-- The end of the arch from the left at the vertex `i`. -/
def leftEnd (i : Fin (lastNode G n + 1)) : List (Edge G n × Bool) :=
  if h : 0 < (i : ℕ) then [(.inl ⟨(i : ℕ) - 1, by have := i.2; omega⟩, true)] else []

/-- The end of the segment or of the dome at the vertex `i`. -/
def middleEnd (i : Fin (lastNode G n + 1)) : List (Edge G n × Bool) :=
  if h : 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ n then [(.inr (.inr ⟨(i : ℕ) - 1, by omega⟩), false)]
  else if h : n + 2 ≤ (i : ℕ) then
    [(.inr (.inl ⟨((i : ℕ) - (n + 2)) / 2, by
      have := i.2; simp only [lastNode] at this; omega⟩),
      decide (((i : ℕ) - (n + 2)) % 2 = 1))]
  else []

/-- The end of the arch to the right at the vertex `i`. -/
def rightEnd (i : Fin (lastNode G n + 1)) : List (Edge G n × Bool) :=
  if h : (i : ℕ) < lastNode G n then [(.inl ⟨i, h⟩, false)] else []

/-- The ends at the vertex `i`, from left to right. -/
def vertexEnds (i : Fin (lastNode G n + 1)) : List (Edge G n × Bool) :=
  leftEnd G n i ++ middleEnd G n i ++ rightEnd G n i

/-- The ends at a vertex are the ends of edges with this vertex. -/
theorem mem_vertexEnds_iff {i : Fin (lastNode G n + 1)} {x : Edge G n × Bool} :
    x ∈ vertexEnds G n i ↔ endNode x.1 x.2 = some (i : ℕ) := by
  have hi : (i : ℕ) ≤ n + 1 + 2 * G := Nat.lt_succ_iff.1 i.2
  have hlast : lastNode G n = n + 1 + 2 * G := rfl
  obtain ⟨k | j | m, b⟩ := x <;> unfold vertexEnds leftEnd middleEnd rightEnd <;>
    simp only [List.mem_append, endNode]
  · have := k.2
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> split_ifs <;>
      simp [Fin.ext_iff] <;> omega
  · have := j.2
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> split_ifs <;>
      simp [Fin.ext_iff] <;> omega
  · have := m.2
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> split_ifs <;>
      simp [Fin.ext_iff] <;> omega

/-- A vertex has at most three ends. -/
theorem length_vertexEnds_le (i : Fin (lastNode G n + 1)) : (vertexEnds G n i).length ≤ 3 := by
  unfold vertexEnds leftEnd middleEnd rightEnd
  split_ifs <;> simp

/-- The ends are inside the bases. -/
theorem endPos_mem (e : Edge G n) (b : Bool) : endPos e b ∈ Ioo (0 : ℝ) 1 := by
  have := slope_pos G
  have := slope_le G
  rcases e with k | j | m <;> cases b <;> norm_num [endPos] <;> constructor <;> linarith

/-- The ends at a vertex are in the order of their places. -/
theorem pairwise_vertexEnds (i : Fin (lastNode G n + 1)) :
    ((vertexEnds G n i).map fun x => endPos x.1 x.2).Pairwise (· < ·) := by
  have := slope_pos G
  have := slope_le G
  unfold vertexEnds leftEnd middleEnd rightEnd
  split_ifs <;> simp [endPos] <;> (try split_ifs) <;> repeat' constructor
  all_goals linarith

/-- The number of edges. -/
def edgeCount : ℕ := lastNode G n + (G + n)

/-- The numbering of the edges. -/
def edgeEquiv : Edge G n ≃ Fin (edgeCount G n) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv

variable {C : Type u} (row : Fin n → C × Bool)

/-- The direction of an edge: that of the mark for a segment to a mark. -/
def edgeDir : Edge G n → Bool
  | .inl _ => true
  | .inr (.inl _) => true
  | .inr (.inr m) => (row m).2

/-- The ribbon graph of the spine. -/
def spineGraph : RibbonGraphB where
  ribbons := edgeCount G n
  coupons := lastNode G n + 1
  dir r := edgeDir G n row ((edgeEquiv G n).symm r)
  annular _ := false
  legs c top :=
    if top then (vertexEnds G n c).map fun x => (edgeEquiv G n x.1, x.2) else []
  legs_nodup c top := by
    cases top
    · simp
    · refine List.Nodup.map (fun x y h => ?_)
        (List.Nodup.of_map _ (pairwise_vertexEnds G n c).nodup)
      simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
      exact Prod.ext h.1 h.2
  legs_disjoint c top c' top' h := by
    cases top <;> cases top' <;> simp only [Bool.false_eq_true, if_false, if_true,
      List.disjoint_nil_left, List.disjoint_nil_right]
    intro b hb hb'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    obtain ⟨y, hy, e⟩ := List.mem_map.1 hb'
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at e
    rw [mem_vertexEnds_iff] at hx hy
    rw [e.1, e.2, hx, Option.some.injEq] at hy
    exact h (Prod.ext (Fin.ext hy) rfl)
  annular_not_leg r e c top h := Bool.noConfusion h

/-- No end is on a bottom base. -/
theorem legs_spineGraph_false (c : Fin (spineGraph G n row).coupons) :
    (spineGraph G n row).legs c false = [] :=
  rfl

/-- The legs are the ends of the edges at the vertices. -/
theorem mem_legs_spineGraph_iff {c : Fin (spineGraph G n row).coupons}
    {b : Fin (spineGraph G n row).ribbons × Bool} {top : Bool} :
    b ∈ (spineGraph G n row).legs c top ↔
      top = true ∧ endNode ((edgeEquiv G n).symm b.1) b.2 = some (c : ℕ) := by
  cases top
  · simp [legs_spineGraph_false]
  · show b ∈ (vertexEnds G n c).map _ ↔ _
    refine List.mem_map.trans ?_
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨rfl, by
        rw [Equiv.symm_apply_apply]; exact (mem_vertexEnds_iff G n).1 hx⟩
    · rintro ⟨-, hb⟩
      exact ⟨((edgeEquiv G n).symm b.1, b.2), (mem_vertexEnds_iff G n).2 hb,
        Prod.ext ((edgeEquiv G n).apply_symm_apply _) rfl⟩

/-- The free ends are those at the marks. -/
theorem isFree_spineGraph_iff {b : Fin (spineGraph G n row).ribbons × Bool} :
    (spineGraph G n row).IsFree b ↔
      ∃ m, (edgeEquiv G n).symm b.1 = .inr (.inr m) ∧ b.2 = true := by
  have key : (spineGraph G n row).IsFree b ↔
      endNode ((edgeEquiv G n).symm b.1) b.2 = none := by
    constructor
    · intro h
      by_contra hne
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hne
      exact h.2 ⟨i, Nat.lt_succ_of_le (endNode_le G n hi)⟩ true
        ((mem_legs_spineGraph_iff G n row).2 ⟨rfl, hi⟩)
    · intro h
      exact ⟨rfl, fun c top hc => by
        simpa [h] using ((mem_legs_spineGraph_iff G n row).1 hc).2⟩
  rw [key]
  rcases (edgeEquiv G n).symm b.1 with k | j | m <;> cases b.2 <;> simp [endNode]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Limits.HasZeroMorphisms C]

/-- The colour of an edge: the unit except on the segments to the marks. -/
def edgeColour : Edge G n → C
  | .inl _ => 𝟙_ C
  | .inr (.inl _) => 𝟙_ C
  | .inr (.inr m) => (row m).1

/-- The colouring of the spine, with all coupons coloured by zero. -/
def spineColouring : (spineGraph G n row).Colouring C where
  ribbon r := edgeColour G n row ((edgeEquiv G n).symm r)
  coupon _ := 0

end SkeinStructure.GraphBasis

end
