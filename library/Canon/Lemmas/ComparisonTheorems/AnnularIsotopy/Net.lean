/-
Polygonal pictures with one hole.
-/
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.Words
import Mathlib.Analysis.Convex.Between
import Mathlib.LinearAlgebra.AffineSpace.Midpoint

/-!
# Polygonal pictures with one hole

A polygonal picture is a finite graph whose vertices lie in the plane and whose edges are straight.
One vertex is the hole, which has several edges on both sides; the ends of the picture lie on two
vertical lines, and two edges meet in every other vertex.  The edges have no direction.

## Main definitions

* `ComparisonTheorems.AnnularIsotopy.Net`: the graph of a picture, with its hole and its ends.
* `ComparisonTheorems.AnnularIsotopy.Net.IsDrawn`: places of the vertices at which the edges do not meet
  outside of the vertices.
-/

namespace ComparisonTheorems.AnnularIsotopy

open Autonomous

/-- The graph of a polygonal picture.  An edge `e` has the two ends `(e, false)` and `(e, true)`;
`vert` is the vertex at an end.  The lists `ins` and `outs` are the ends on the two sides of the
picture, `up` and `down` the ends at the hole on its two sides. -/
structure Net (V E : Type) where
  /-- The vertex at an end of an edge. -/
  vert : E × Bool → V
  /-- The hole. -/
  hole : V
  /-- The ends on the side that is passed first. -/
  ins : List (E × Bool)
  /-- The ends on the side that is passed last. -/
  outs : List (E × Bool)
  /-- The ends at the hole whose edges are passed before it. -/
  up : List (E × Bool)
  /-- The ends at the hole whose edges are passed after it. -/
  down : List (E × Bool)

namespace Net

/-- The other end of the same edge. -/
def flip {E : Type} (d : E × Bool) : E × Bool := (d.1, !d.2)

section Flip

variable {E : Type}

/-- Taking the other end twice gives the end back. -/
@[simp] theorem flip_flip (d : E × Bool) : flip (flip d) = d := by simp [flip]

/-- Two ends of the same edge are equal or the other end of each other. -/
theorem eq_flip {d d' : E × Bool} (h : d'.1 = d.1) (hd : d ≠ d') : d' = flip d := by
  obtain ⟨e, b⟩ := d
  obtain ⟨e', b'⟩ := d'
  obtain rfl : e' = e := h
  refine Prod.ext rfl ?_
  cases b <;> cases b' <;> first | rfl | exact absurd rfl hd

end Flip

variable {V E : Type} (N : Net V E)

/-- The vertex at the other end of the edge. -/
def far (d : E × Bool) : V := N.vert (flip d)

/-- The far vertex of the other end is the vertex at the end. -/
theorem far_flip (d : E × Bool) : N.far (flip d) = N.vert d := by rw [far, flip_flip]

/-- The straight edge. -/
def seg (q : V → ℝ × ℝ) (e : E) : Set (ℝ × ℝ) :=
  segment ℝ (q (N.vert (e, false))) (q (N.vert (e, true)))

/-- The edge is the segment from the vertex at one end to that at the other end. -/
theorem seg_eq (q : V → ℝ × ℝ) (d : E × Bool) :
    N.seg q d.1 = segment ℝ (q (N.vert d)) (q (N.far d)) := by
  obtain ⟨e, _ | _⟩ := d
  · rfl
  · exact segment_symm _ _ _

/-- The middle of an edge. -/
noncomputable def mid (q : V → ℝ × ℝ) (e : E) : ℝ × ℝ :=
  midpoint ℝ (q (N.vert (e, false))) (q (N.vert (e, true)))

/-- The middle of the edge is half way between its two vertices. -/
theorem mid_eq (q : V → ℝ × ℝ) (d : E × Bool) :
    N.mid q d.1 = midpoint ℝ (q (N.vert d)) (q (N.far d)) := by
  obtain ⟨e, _ | _⟩ := d
  · rfl
  · exact midpoint_comm _ _

/-- The vertices lie at the places `q`, between the lines of abscissa `l` and `r`, such that the
edges only meet in common vertices, and the hole has `j` edges on both sides. -/
structure IsDrawn (j : ℕ) (l r : ℝ) (q : V → ℝ × ℝ) : Prop where
  inj : Function.Injective q
  ne : ∀ d, N.vert d ≠ N.far d
  planar : ∀ e e', e ≠ e' → ∀ p ∈ N.seg q e, p ∈ N.seg q e' →
    ∃ b b', N.vert (e, b) = N.vert (e', b') ∧ q (N.vert (e, b)) = p
  free : ∀ v e, q v ∈ N.seg q e → ∃ b, N.vert (e, b) = v
  joint : ∀ d, N.vert d ≠ N.hole → d ∉ N.ins → d ∉ N.outs → ∃ d', d' ≠ d ∧ N.vert d' = N.vert d
  joint_unique : ∀ d d' d'', N.vert d' = N.vert d → N.vert d'' = N.vert d → N.vert d ≠ N.hole →
    d' ≠ d → d'' ≠ d → d' = d''
  end_unique : ∀ d d', d ∈ N.ins ∨ d ∈ N.outs → N.vert d' = N.vert d → d' = d
  hole_mem : l < (q N.hole).1 ∧ (q N.hole).1 < r
  mem : ∀ d, l ≤ (q (N.vert d)).1 ∧ (q (N.vert d)).1 ≤ r
  eq_left : ∀ d, (q (N.vert d)).1 = l ↔ d ∈ N.ins
  eq_right : ∀ d, (q (N.vert d)).1 = r ↔ d ∈ N.outs
  ins_side : ∀ d ∈ N.ins, flip d ∉ N.ins
  outs_side : ∀ d ∈ N.outs, flip d ∉ N.outs
  ins_sorted : N.ins.Pairwise fun d d' => (q (N.vert d')).2 < (q (N.vert d)).2
  outs_sorted : N.outs.Pairwise fun d d' => (q (N.vert d')).2 < (q (N.vert d)).2
  length_up : N.up.length = j
  length_down : N.down.length = j
  at_hole : ∀ d, N.vert d = N.hole ↔ d ∈ N.up ∨ d ∈ N.down
  up_lt : ∀ d ∈ N.up, (q (N.far d)).1 < (q N.hole).1
  lt_down : ∀ d ∈ N.down, (q N.hole).1 < (q (N.far d)).1
  up_sorted : N.up.Pairwise fun d d' =>
    0 < cross (q (N.far d) - q N.hole) (q (N.far d') - q N.hole)
  down_sorted : N.down.Pairwise fun d d' =>
    cross (q (N.far d) - q N.hole) (q (N.far d') - q N.hole) < 0

/-! ### Halves of edges -/

/-- The half of an edge at one of its ends. -/
def halfSeg (q : V → ℝ × ℝ) (d : E × Bool) : Set (ℝ × ℝ) :=
  segment ℝ (q (N.vert d)) (N.mid q d.1)

/-- The half of an edge lies on the edge. -/
theorem halfSeg_subset (q : V → ℝ × ℝ) (d : E × Bool) : N.halfSeg q d ⊆ N.seg q d.1 := by
  rw [seg_eq, halfSeg, mid_eq]
  exact (convex_segment _ _).segment_subset (left_mem_segment _ _ _) (midpoint_mem_segment _ _)

/-- The half of an edge contains its vertex. -/
theorem vert_mem_halfSeg (q : V → ℝ × ℝ) (d : E × Bool) : q (N.vert d) ∈ N.halfSeg q d :=
  left_mem_segment _ _ _

/-- The half of an edge contains the middle of the edge. -/
theorem mid_mem_halfSeg (q : V → ℝ × ℝ) (d : E × Bool) : N.mid q d.1 ∈ N.halfSeg q d :=
  right_mem_segment _ _ _

/-- The two halves of a segment meet in the middle. -/
theorem eq_midpoint_of_mem {a b p : ℝ × ℝ} (hab : a ≠ b) (ha : p ∈ segment ℝ a (midpoint ℝ a b))
    (hb : p ∈ segment ℝ b (midpoint ℝ a b)) : p = midpoint ℝ a b := by
  rw [segment_eq_image'] at ha hb
  obtain ⟨s, hs, rfl⟩ := ha
  obtain ⟨t, ht, h⟩ := hb
  have h₁ : (2 - s - t) • (b - a) = 0 := by
    simp only [midpoint_eq_smul_add] at h
    have e : (2 - s - t) • (b - a) = (2 : ℝ) • ((b + t • ((⅟2 : ℝ) • (a + b) - b)) -
        (a + s • ((⅟2 : ℝ) • (a + b) - a))) := by
      rw [invOf_eq_inv]
      module
    rw [e]
    simp only [h, sub_self, smul_zero]
  have h₂ : 2 - s - t = 0 := (smul_eq_zero.1 h₁).resolve_right (sub_ne_zero.2 hab.symm)
  obtain rfl : s = 1 := by linarith [hs.2, ht.2]
  show a + (1 : ℝ) • (midpoint ℝ a b - a) = _
  rw [one_smul, add_sub_cancel]

namespace IsDrawn

variable {N} {j : ℕ} {l r : ℝ} {q : V → ℝ × ℝ} (h : N.IsDrawn j l r q)
include h

/-- The two vertices of an edge lie at different places. -/
theorem q_ne (d : E × Bool) : q (N.vert d) ≠ q (N.far d) := fun e => h.ne d (h.inj e)

/-- No vertex lies in the middle of an edge. -/
theorem mid_ne (e : E) (v : V) : N.mid q e ≠ q v := by
  intro hv
  obtain ⟨b, rfl⟩ := h.free v e (by
    rw [← hv]
    exact N.halfSeg_subset q (e, false) (N.mid_mem_halfSeg q (e, false)))
  have := N.mid_eq q (e, b)
  rw [hv, eq_comm, midpoint_eq_left_iff] at this
  exact h.q_ne _ this

/-- The middle of an edge lies on no other edge. -/
theorem eq_of_mid_mem {e e' : E} (he : N.mid q e ∈ N.seg q e') : e = e' := by
  by_contra hne
  obtain ⟨b, -, -, hb⟩ := h.planar e e' hne _
    (N.halfSeg_subset q (e, false) (N.mid_mem_halfSeg q (e, false))) he
  exact h.mid_ne e _ hb.symm

/-- Different edges have different middles. -/
theorem mid_injective : Function.Injective (N.mid q) := fun _ e' he =>
  h.eq_of_mid_mem (he ▸ N.halfSeg_subset q (e', false) (N.mid_mem_halfSeg q (e', false)))

/-- The half of an edge at one end does not contain the vertex at the other end. -/
theorem far_notMem (d : E × Bool) : q (N.far d) ∉ N.halfSeg q d := by
  intro hd
  rw [halfSeg, mid_eq] at hd
  have h₁ := eq_midpoint_of_mem (h.q_ne d) hd (left_mem_segment _ _ _)
  exact h.mid_ne d.1 _ ((N.mid_eq q d).trans h₁.symm)

/-- The half of an edge contains no vertex except for its own. -/
theorem vert_eq_of_mem {d : E × Bool} {v : V} (hv : q v ∈ N.halfSeg q d) : N.vert d = v := by
  obtain ⟨b, rfl⟩ := h.free v d.1 (N.halfSeg_subset q d hv)
  by_cases hb : (d.1, b) = d
  · rw [hb]
  · exact absurd (by rwa [eq_flip (d := d) (d' := (d.1, b)) rfl (Ne.symm hb)] at hv)
      (h.far_notMem d)

/-- Halves of edges only meet in common vertices and in the middle of an edge. -/
theorem halfSeg_inter {d d' : E × Bool} (hd : d ≠ d') {p : ℝ × ℝ} (hp : p ∈ N.halfSeg q d)
    (hp' : p ∈ N.halfSeg q d') :
    (p = N.mid q d.1 ∧ d' = flip d) ∨ (p = q (N.vert d) ∧ N.vert d' = N.vert d) := by
  by_cases he : d'.1 = d.1
  · obtain rfl := eq_flip he hd
    refine Or.inl ⟨?_, rfl⟩
    have h₁ : N.mid q (flip d).1 = N.mid q d.1 := rfl
    rw [halfSeg, h₁] at hp'
    rw [halfSeg] at hp
    rw [mid_eq] at hp hp' ⊢
    exact eq_midpoint_of_mem (h.q_ne d) hp hp'
  · obtain ⟨b, b', hb, rfl⟩ := h.planar d.1 d'.1 (Ne.symm he) p (N.halfSeg_subset q d hp)
      (N.halfSeg_subset q d' hp')
    have h₁ := h.vert_eq_of_mem hp
    have h₂ := h.vert_eq_of_mem hp'
    exact Or.inr ⟨by rw [h₁], h₂.trans h₁.symm⟩

end IsDrawn

end Net

end ComparisonTheorems.AnnularIsotopy
