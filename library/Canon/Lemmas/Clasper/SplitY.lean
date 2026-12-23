/-
The split Y-clasper: a flat Y-clasper together with a basic clasper far from it.
-/
import Canon.Lemmas.Clasper.HexLattice
import Canon.Lemmas.Clasper.GraphAtlas

/-!
# The split Y-clasper

A flat graph clasper for the empty link in `ℝ × ℂ` with two components: a Y-clasper, one node
joined to three annular leaves, and far from it a basic clasper, two annular leaves joined by a
band.  It has a node and no disk-leaf, but one of its components contains no node.

## Main definitions and results

* `Clasper.splitY`: the split Y-clasper, on the hexagonal lattice.
* `Clasper.splitY_node_not_subset`: the component of a point of the basic clasper contains no
  node.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-- The incidences of the split Y-clasper: the edge `s`, for `s = 0, 1, 2`, joins slot `s` of
the node with the leaf `s`, and the edge `3` joins the leaves `3` and `4`. -/
def splitYEnds : Fin 5 ⊕ Fin 0 ⊕ Fin 1 × Fin 3 ≃ Fin 4 × Bool where
  toFun := Sum.elim
    (fun l => if l = 0 then (0, true) else if l = 1 then (1, true) else
      if l = 2 then (2, true) else if l = 3 then (3, false) else (3, true))
    (Sum.elim (fun d => d.elim0) (fun vs => (Fin.castSucc vs.2, false)))
  invFun eb := if h : (eb.1 : ℕ) < 3 then
      (if eb.2 then Sum.inl (Fin.castLE (by norm_num) (⟨eb.1, h⟩ : Fin 3))
        else Sum.inr (Sum.inr (0, ⟨eb.1, h⟩)))
    else (if eb.2 then Sum.inl 4 else Sum.inl 3)
  left_inv := by decide
  right_inv := by decide

/-- The directions of the charts of the split Y-clasper: slot `0` of the node points in the
direction `1`, the leaf `s` of the Y-clasper faces slot `s` of the node, and the leaves `3` and
`4` of the basic clasper face each other. -/
def splitYDir : Fin 5 ⊕ Fin 0 ⊕ Fin 1 → ℤ :=
  Sum.elim (fun l => if l = 0 then 3 else if l = 1 then 5 else if l = 2 then 7 else
    if l = 3 then 0 else 3) (Sum.elim (fun d => d.elim0) (fun _ => 0))

/-- The first lattice coordinate of the centres of the charts of the split Y-clasper. -/
def splitYRe : Fin 5 ⊕ Fin 0 ⊕ Fin 1 → ℤ :=
  Sum.elim (fun l => if l = 0 then 2 else if l = 1 then -1 else if l = 2 then -1 else
    if l = 3 then 0 else 2) (Sum.elim (fun d => d.elim0) (fun _ => 0))

/-- The second lattice coordinate of the centres of the charts of the split Y-clasper: the
Y-clasper lies on the levels `-1`, `0`, `1`, and the basic clasper on the level `4`. -/
def splitYIm : Fin 5 ⊕ Fin 0 ⊕ Fin 1 → ℤ :=
  Sum.elim (fun l => if l = 0 then 0 else if l = 1 then 1 else if l = 2 then -1 else 4)
    (Sum.elim (fun d => d.elim0) (fun _ => 0))

/-- The split Y-clasper: a flat graph clasper for the empty link in `ℝ × ℂ` with two components.
The first is a Y-clasper, a node at the origin joined by three bands to three annular leaves;
the second, at the distance `52/5 √3` from the origin, is a basic clasper, two annular leaves
joined by a band. -/
def splitY :
    GraphClasper (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (∅ : Set (ℝ × ℂ)) :=
  hexLatticeClasper ∅ splitYEnds splitYDir splitYRe splitYIm (by decide)
    (fun _ _ _ => Set.notMem_empty _) (fun _ _ _ => Set.notMem_empty _) (fun d => d.elim0)

/-- The surface of the split Y-clasper lies in the union of the two open half-spaces on the two
sides of the plane `Im ζ = 11`. -/
theorem splitY_carrier_subset :
    splitY.carrier ⊆ {p : ℝ × ℂ | p.2.im < 11} ∪ {p : ℝ × ℂ | 11 < p.2.im} := by
  obtain ⟨hr, hr2⟩ : 0 < Real.sqrt 3 ∧ Real.sqrt 3 * Real.sqrt 3 = 3 :=
    ⟨Real.sqrt_pos.2 (by norm_num), Real.mul_self_sqrt (by norm_num)⟩
  have hr3 : 17 / 10 < Real.sqrt 3 := by nlinarith
  have hr4 : Real.sqrt 3 < 9 / 5 := by nlinarith
  intro p hp
  obtain ⟨c, hc⟩ := exists_norm_sub_lt_of_mem_hexLatticeClasper hp
  have him : |(p.2 - hexPoint (splitYRe c) (splitYIm c)).im| < 21 / 5 :=
    lt_of_le_of_lt (Complex.abs_im_le_norm _) hc
  rw [abs_lt, Complex.sub_im] at him
  have e : (hexPoint (splitYRe c) (splitYIm c)).im = 13 / 5 * (splitYIm c : ℝ) * Real.sqrt 3 := by
    simp [hexPoint]
  rw [e] at him
  have h14 : ∀ c, splitYIm c ≤ 1 ∨ splitYIm c = 4 := by decide
  rcases h14 c with h1 | h4
  · left
    have h1' : (splitYIm c : ℝ) ≤ 1 := by exact_mod_cast h1
    show p.2.im < 11
    nlinarith
  · right
    have h4' : (splitYIm c : ℝ) = 4 := by exact_mod_cast h4
    rw [h4'] at him
    show 11 < p.2.im
    nlinarith

/-- A point of the leaf `3` of the split Y-clasper, which belongs to the basic clasper. -/
theorem splitY_mem_carrier : hexChart 0 0 4 (0, 1) ∈ splitY.carrier :=
  Or.inl (Or.inl (Or.inl (Set.mem_iUnion.2 ⟨(3 : Fin 5), (0, 1), zero_one_mem_stdAnnulus, rfl⟩)))

/-- The component of the split Y-clasper through a point of the basic clasper contains no
node: the node lies on the other side of the plane `Im ζ = 11`. -/
theorem splitY_node_not_subset (i : Fin splitY.numNodes) :
    ¬ splitY.node i ⊆ connectedComponentIn splitY.carrier (hexChart 0 0 4 (0, 1)) := by
  intro hsub
  obtain ⟨hr, hr2⟩ : 0 < Real.sqrt 3 ∧ Real.sqrt 3 * Real.sqrt 3 = 3 :=
    ⟨Real.sqrt_pos.2 (by norm_num), Real.mul_self_sqrt (by norm_num)⟩
  have hV : hexChart 0 0 4 (0, 1) ∈ {p : ℝ × ℂ | 11 < p.2.im} := by
    show 11 < (hexDir 0 * 1 + hexPoint 0 4).im
    rw [hexDir_zero]
    simp [hexPoint]
    nlinarith
  have hcomp := isPreconnected_connectedComponentIn.subset_right_of_subset_union
    (isOpen_lt (Complex.continuous_im.comp continuous_snd) continuous_const)
    (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd))
    (Set.disjoint_left.2 fun p (h1 : p.2.im < 11) (h2 : 11 < p.2.im) => lt_asymm h1 h2)
    ((connectedComponentIn_subset _ _).trans splitY_carrier_subset)
    ⟨_, mem_connectedComponentIn splitY_mem_carrier, hV⟩
  have hnode : hexChart 0 0 0 (0, 1) ∈ splitY.node i := ⟨(0, 1), zero_one_mem_stdDisc, rfl⟩
  have h11 : 11 < (hexChart 0 0 0 (0, 1)).2.im := hcomp (hsub hnode)
  rw [hexChart_zero] at h11
  simp at h11
  linarith

end Clasper
