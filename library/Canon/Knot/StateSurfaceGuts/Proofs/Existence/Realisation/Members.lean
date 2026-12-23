/-
The cells round one set of faces, and the chords of their free gaps.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.Sections

/-!
# Members of a region

A region is a set of faces that some cell has on a side.  On one side a single cell has it, every
region has two sides or more, and only two when it has three faces or more.  The gaps not held
by their cells carry the chords from which the walls of the regions start.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.gaps`: the gaps not held, seen from the sides.
* `SkeinStructure.Guts.DiscSystem.gapPoint`: the points of their chords.

## Main results

* `SkeinStructure.Guts.DiscSystem.eq_of_cellFaces_eq`: one member on each side.
* `SkeinStructure.Guts.DiscSystem.exists_member_ne`: a further member.
* `SkeinStructure.Guts.DiscSystem.eq_or_eq_of_three_faces`: two members round three faces.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

variable (D) in
/-- The gaps that are not held by their cells, seen from the two sides. -/
def gaps : Set ((Fin m × Bool) × Set (Σ i, Fin (D.sides i)) × Σ i, Fin (D.sides i)) :=
  {q | q.2.1 ∈ D.cellsOn q.1.1 ∧ q.2.2 ∈ q.2.1 ∧ ¬ D.HoldsGap q.2.1 q.2.2}

variable (D) in
/-- The point of parameter `u` on the chord of a gap at the width parameter `t`. -/
def gapPoint (q : D.gaps) (t : ℝ) (u : I) : closedBall (0 : ℂ) 1 :=
  ⟨AffineMap.lineMap (D.rimAt q.1.1.1 (D.gapStart q.1.2.1 t q.1.2.2))
      (D.rimAt q.1.1.1 (D.gapStop q.1.2.1 t q.1.2.2)) (u : ℝ),
    (convex_closedBall (0 : ℂ) 1).lineMap_mem (mem_closedBall_zero_iff.2 (norm_rimAt _ _).le)
      (mem_closedBall_zero_iff.2 (norm_rimAt _ _).le) u.2⟩

/-- The chord of a gap is made of its points. -/
theorem range_gapPoint (q : D.gaps) (t : ℝ) :
    Subtype.val '' range (D.gapPoint q t) =
      D.cellChord q.1.1.1 q.1.2.1 t q.1.2.2 := by
  rw [cellChord, segment_eq_image_lineMap, ← range_comp]
  ext z
  exact ⟨fun ⟨u, hu⟩ => ⟨u, u.2, hu⟩, fun ⟨r, hr, hz⟩ => ⟨⟨r, hr⟩, hz⟩⟩

/-- The chord of a gap depends continuously on its parameters. -/
theorem continuous_gapPoint {Y : Type*} [TopologicalSpace Y] (q : D.gaps) {f : Y → ℝ}
    {g : Y → I} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun y => D.gapPoint q (f y) (g y) := by
  refine Continuous.subtype_mk ?_ _
  simp only [AffineMap.lineMap_apply_module, rimAt, gapStart, gapStop, cellWidth]
  fun_prop

/-- Edges of a cell with one face on a side are one edge. -/
theorem eq_of_edgeFace_eq (hD : D.IsPrime) {V : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cells)
    {x y : Σ i, Fin (D.sides i)} (hx : x ∈ V) (hy : y ∈ V) {b : Bool}
    (h : D.edgeFace x.1 b x.2 = D.edgeFace y.1 b y.2) : x = y := by
  obtain ⟨i, f⟩ := x
  obtain ⟨i', f'⟩ := y
  obtain rfl : i = i' := fst_eq_of_mem_cells hV hx hy
  obtain rfl := hD.edgeFace_injective i b h
  rfl

/-- Cells of a disc whose sections meet are one cell. -/
theorem eq_of_mem_cellSection (hX : IsPared P) (hD : D.IsPrime) {i : Fin m}
    {V V' : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cellsOn i) (hV' : V' ∈ D.cellsOn i)
    {t t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) {z : ℂ} (hz : z ∈ D.cellSection i V t)
    (hz' : z ∈ D.cellSection i V' t') : V = V' :=
  by_contra fun hne => disjoint_left.1 (disjoint_cellSection hX hD hV.1 hV'.1 hne
    (fun s hs => hs.elim (hV.2 s) (hV'.2 s)) ht ht') hz hz'

/-- A cell is on a disc. -/
theorem exists_cellsOn (hD : D.IsPrime) {V : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cells) :
    ∃ i, V ∈ D.cellsOn i := by
  obtain ⟨s, hs⟩ := nonempty_of_ncard_ne_zero (s := V)
    (by have := two_le_ncard_of_mem_cells hD hV; omega)
  exact ⟨s.1, hV, fun t ht => fst_eq_of_mem_cells hV ht hs⟩

/-- **A region has one member on a side.** -/
theorem eq_of_cellFaces_eq (hD : D.IsPrime) {i : Fin m} {b : Bool}
    {V V' : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cellsOn i) (hV' : V' ∈ D.cellsOn i)
    (h : D.cellFaces b V = D.cellFaces b V') : V = V' := by
  have key : ∀ {V V'}, V ∈ D.cellsOn i → V' ∈ D.cellsOn i →
      D.cellFaces b V ⊆ D.cellFaces b V' → V ⊆ V' := by
    intro V V' hV hV' hsub s hs
    obtain ⟨i', f⟩ := s
    obtain rfl : i' = i := hV.2 _ hs
    obtain ⟨⟨j, g⟩, ht, he⟩ := hsub ⟨_, hs, rfl⟩
    obtain rfl : j = i' := hV'.2 _ ht
    obtain rfl := hD.edgeFace_injective j b he
    exact ht
  exact Subset.antisymm (key hV hV' h.subset) (key hV' hV h.superset)

/-- **A region has a member on a further side.** -/
theorem exists_member_ne (hD : D.IsPrime) {w : Fin m × Bool}
    {V : Set (Σ i, Fin (D.sides i))} (hV : V ∈ D.cellsOn w.1) :
    ∃ (w' : Fin m × Bool) (V' : Set (Σ i, Fin (D.sides i))), w' ≠ w ∧ V' ∈ D.cellsOn w'.1 ∧
      D.cellFaces w'.2 V' = D.cellFaces w.2 V := by
  obtain ⟨V', hV', b', hne, he⟩ := exists_cell_next hD hV.1 w.2
  obtain ⟨i', hi'⟩ := exists_cellsOn hD hV'
  obtain ⟨s, hs⟩ := nonempty_of_ncard_ne_zero (s := V)
    (by have := two_le_ncard_of_mem_cells hD hV.1; omega)
  obtain ⟨t, ht⟩ := nonempty_of_ncard_ne_zero (s := V')
    (by have := two_le_ncard_of_mem_cells hD hV'; omega)
  refine ⟨(i', b'), V', fun h => hne s hs t ht ?_, hi', he⟩
  rw [hV.2 s hs, hi'.2 t ht, ← h]

/-- **Round three faces or more a region has two members only.** -/
theorem eq_or_eq_of_three_faces (hX : IsPared P) {w : Fin 3 → Fin m × Bool}
    {V : Fin 3 → Set (Σ i, Fin (D.sides i))} (hV : ∀ a, V a ∈ D.cellsOn (w a).1)
    (he : ∀ a, D.cellFaces (w a).2 (V a) = D.cellFaces (w 0).2 (V 0))
    (hcard : 3 ≤ (D.cellFaces (w 0).2 (V 0)).ncard) :
    w 0 = w 1 ∨ w 0 = w 2 ∨ w 1 = w 2 := by
  by_contra! hne
  have hw : Function.Injective w := by
    intro a c h
    fin_cases a <;> fin_cases c <;>
      first | rfl | exact absurd h hne.1 | exact absurd h hne.2.1 | exact absurd h hne.2.2 |
        exact absurd h.symm hne.1 | exact absurd h.symm hne.2.1 | exact absurd h.symm hne.2.2
  obtain ⟨G₁, G₂, G₃, h₁, h₂, h₃, h12, h13, h23⟩ := (two_lt_ncard_iff (finite_of_ncard_pos (by omega))).1 hcard
  let F : Fin 3 → Set X := ![G₁, G₂, G₃]
  have hF : Function.Injective F := by
    intro a c h
    fin_cases a <;> fin_cases c <;>
      first | rfl | exact absurd h h12 | exact absurd h h13 | exact absurd h h23 |
        exact absurd h.symm h12 | exact absurd h.symm h13 | exact absurd h.symm h23
  have hmem : ∀ a c, ∃ j : Fin (D.sides (w a).1), D.edgeFace (w a).1 (w a).2 j = F c := by
    intro a c
    have : F c ∈ D.cellFaces (w a).2 (V a) := by
      rw [he a]
      fin_cases c <;> assumption
    obtain ⟨⟨i, j⟩, hs, hj⟩ := this
    obtain rfl : i = (w a).1 := (hV a).2 _ hs
    exact ⟨j, hj⟩
  choose j hj using hmem
  exact false_of_three_sides hX hw j hF hj

end SkeinStructure.Guts.DiscSystem

end
