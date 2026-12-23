import Canon.DefectTQFT.Orbifold.Decoration
import Canon.Lemmas.DefectTQFT.Examples.CircleCylinder
import Canon.Lemmas.DefectTQFT.Examples.Segment
import Canon.Lemmas.DefectTQFT.Orbifold.DualParts
import Canon.Lemmas.DefectTQFT.Orbifold.DualValues

/-!
# Tests of decorated duals

The vertices of a dual are the barycentres of the simplices of the complex.  The dual of a segment
with ends `0` and `1`: its middle is a point, its two halves lie in the strata of the ends.  In
the dual of two triangles with a common side the pieces of one stratum have agreeing orientations
exactly when the signs of the triangles orient the square, and then the two points have different
labels.  Where a triangle meets the boundary of a surface, as on the two ends of a cylinder, the
dual of the end is oriented as the boundary of the dual of the surface with the outward direction
last; so it is on every stratum of the two ends of a cylinder over a circle with different orders
at the ends, and, in dimension three, where a tetrahedron meets an end.
-/

noncomputable section

namespace DefectTQFT.DecorationSanity

universe u

open OrbifoldLabels CircleModel

/-- In dimension three the strata dual to vertices, edges and triangles carry the labels of
volumes, surfaces and lines, and a point the label of its sign. -/
theorem stratum_three {D : DefectData.{u} 3} (A : OrbifoldLabels D) :
    A.stratum 1 1 = ⟨Fin.succ 2, A.label 2⟩ ∧ A.stratum 2 1 = ⟨Fin.succ 1, A.label 1⟩ ∧
      A.stratum 3 (-1) = ⟨Fin.succ 0, A.label 0⟩ ∧ A.stratum 4 1 = ⟨0, A.pos⟩ ∧
        A.stratum 4 (-1) = ⟨0, A.neg⟩ := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  simp [stratum, show ¬ (-1 : ℤˣ) = 1 by decide]

/-- A top simplex is dual to a point with the label given for its sign. -/
theorem stratum_mk {n : ℕ} {D : DefectData.{u} n} (label : ∀ j : Fin n, D.Label j.succ)
    (pos neg : D.Label 0) :
    (OrbifoldLabels.mk label pos neg).stratum (n + 1) 1 = ⟨0, pos⟩ ∧
      (OrbifoldLabels.mk label pos neg).stratum (n + 1) (-1) = ⟨0, neg⟩ := by
  constructor <;> simp [stratum, OrbifoldLabels.mk, OrbifoldLabels.pos, OrbifoldLabels.neg,
    show ¬ (-1 : ℤˣ) = 1 by decide]

/-- The numbers of the barycentres of the ends and of the segment. -/
theorem vertexSetOf_segment :
    vertexSetOf 2 1 = {0} ∧ vertexSetOf 2 2 = {1} ∧ vertexSetOf 2 3 = {0, 1} := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The middle of the segment is a numbered chain. -/
theorem isNumberedChain_middle : IsNumberedChain segmentComplex ({3} : Finset ℕ) := by
  refine ⟨by decide, ?_⟩
  rw [show chainOf 2 {3} = {{0, 1}} by decide]
  exact ⟨Finset.singleton_nonempty _, fun s hs => by simp_all [segmentComplex], by simp [IsChain]⟩

/-- The two ends of the segment do not span a simplex of the dual. -/
theorem dualComplex_ends {D : DefectData.{u} 1} (A : OrbifoldLabels D)
    (σ : Finset (Fin 2) → ℤˣ) :
    (A.dualComplex 0 segmentComplex σ).label {1, 2} = none := by
  refine if_neg fun h => ?_
  have hc := h.1.2.2.2
  rw [show chainOf 2 {1, 2} = {{0}, {1}} by decide] at hc
  have h' := hc (show ({0} : Finset (Fin 2)) ∈ (({{0}, {1}} : Finset (Finset (Fin 2))) :
      Set (Finset (Fin 2))) by simp) (show ({1} : Finset (Fin 2)) ∈
      (({{0}, {1}} : Finset (Finset (Fin 2))) : Set (Finset (Fin 2))) by simp) (by decide)
  rcases h' with h' | h' <;> simp at h'

/-- The middle of the segment is a point with the label of the sign of the segment. -/
theorem dualComplex_middle {D : DefectData.{u} 1} (A : OrbifoldLabels D)
    (σ : Finset (Fin 2) → ℤˣ) :
    (A.dualComplex 0 segmentComplex σ).label {3} =
      some ⟨0, if σ {0, 1} = 1 then A.pos else A.neg⟩ := by
  refine (if_pos ⟨isNumberedChain_middle, ?_⟩).trans ?_
  · rw [show dualCell (chainOf 2 {3}) = {0, 1} by decide]
    rfl
  · decide

/-- The point in the middle of the segment has the orientation of the segment's sign. -/
theorem orient_middle {D : DefectData.{u} 1} (A : OrbifoldLabels D)
    (σ : Finset (Fin 2) → ℤˣ) :
    (A.dualComplex 0 segmentComplex σ).orient {3} = σ {0, 1} := by
  refine (if_pos ⟨_, dualComplex_middle A σ, rfl⟩).trans ?_
  have h1 : ({0, 1} : Finset (Fin 2)).sort (· ≤ ·) = [0, 1] := by
    rw [Finset.sort_insert (r := (· ≤ ·)) (by simp) (by simp), Finset.sort_singleton]
  have h2 : vertexSetOf 2 3 = {0, 1} := by decide
  simp [dualOrientation, flagSign, flagList, listingSign, inversions, h1, h2]

/-- The number of a barycentre is the sum of the powers of two of its vertices. -/
theorem barycentreNumber_segment : barycentreNumber ({0, 1} : Finset (Fin 2)) = 3 := by
  decide

/-- The half of the segment at its upper end lies in the stratum of that end, directed from the
end to the middle, against the segment. -/
theorem orient_upperHalf {D : DefectData.{u} 1} (A : OrbifoldLabels D)
    (σ : Finset (Fin 2) → ℤˣ) :
    (A.dualComplex 0 segmentComplex σ).orient {2, 3} = -σ {0, 1} := by
  have hc : chainOf 2 {2, 3} = {{1}, {0, 1}} := by decide
  have hn : IsNumberedChain segmentComplex ({2, 3} : Finset ℕ) := by
    refine ⟨by decide, ?_⟩
    rw [hc]
    exact ⟨Finset.insert_nonempty _ _, fun s hs => by
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact Finset.singleton_nonempty _
      · simp_all [segmentComplex],
      by
        intro a ha b hb hne
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all⟩
  have hd : dualCell (chainOf 2 {2, 3}) = {1} := by rw [hc]; decide
  have hl : (A.dualComplex 0 segmentComplex σ).label {2, 3} = some (A.stratum 1 (σ {1})) := by
    refine (if_pos ⟨hn, ?_⟩).trans ?_
    · rw [hd]
      rfl
    · decide
  refine (if_pos ⟨_, hl, rfl⟩).trans ?_
  have h0 : ({2, 3} : Finset ℕ).sort (· ≤ ·) = [2, 3] := by
    rw [Finset.sort_insert (r := (· ≤ ·)) (by simp) (by simp), Finset.sort_singleton]
  have h1 : vertexSetOf 2 2 = {1} := by decide
  have h2 : vertexSetOf 2 3 = {0, 1} := by decide
  have h3 : ({0, 1} : Finset (Fin 2)) \ {1} = {0} := by decide
  simp [dualOrientation, flagSign, flagList, listingSign, inversions, h0, h1, h2, h3,
    Finset.pair_comm (1 : Fin 2) 0]

/-- The half of the segment at its lower end is directed from the end to the middle, along
the segment. -/
theorem orient_lowerHalf {D : DefectData.{u} 1} (A : OrbifoldLabels D)
    (σ : Finset (Fin 2) → ℤˣ) :
    (A.dualComplex 0 segmentComplex σ).orient {1, 3} = σ {0, 1} := by
  have hc : chainOf 2 {1, 3} = {{0}, {0, 1}} := by decide
  have hn : IsNumberedChain segmentComplex ({1, 3} : Finset ℕ) := by
    refine ⟨by decide, ?_⟩
    rw [hc]
    exact ⟨Finset.insert_nonempty _ _, fun s hs => by
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact Finset.singleton_nonempty _
      · simp_all [segmentComplex],
      by
        intro a ha b hb hne
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all⟩
  have hd : dualCell (chainOf 2 {1, 3}) = {0} := by rw [hc]; decide
  have hl : (A.dualComplex 0 segmentComplex σ).label {1, 3} = some (A.stratum 1 (σ {0})) := by
    refine (if_pos ⟨hn, ?_⟩).trans ?_
    · rw [hd]
      rfl
    · decide
  refine (if_pos ⟨_, hl, rfl⟩).trans ?_
  have h0 : ({1, 3} : Finset ℕ).sort (· ≤ ·) = [1, 3] := by
    rw [Finset.sort_insert (r := (· ≤ ·)) (by simp) (by simp), Finset.sort_singleton]
  have h1 : vertexSetOf 2 1 = {0} := by decide
  have h2 : vertexSetOf 2 3 = {0, 1} := by decide
  have h3 : ({0, 1} : Finset (Fin 2)) \ {0} = {1} := by decide
  simp [dualOrientation, flagSign, flagList, listingSign, inversions, h0, h1, h2, h3]

/-- On an end of dimension one with one edge, a point dual to the edge, of index one, has the
orientation of its sign: the factor of the end is trivial for that index. -/
theorem orient_end_middle {D : DefectData.{u} 2} (A : OrbifoldLabels D)
    (σ : Finset (Fin 2) → ℤˣ) :
    (A.dualComplex 1 segmentComplex σ).orient {3} = σ {0, 1} := by
  have hl : (A.dualComplex 1 segmentComplex σ).label {3} = some (A.stratum 2 (σ {0, 1})) := by
    refine (if_pos ⟨isNumberedChain_middle, ?_⟩).trans ?_
    · rw [show dualCell (chainOf 2 {3}) = {0, 1} by decide]
      rfl
    · decide
  refine (if_pos ⟨_, hl, rfl⟩).trans ?_
  have h1 : ({0, 1} : Finset (Fin 2)).sort (· ≤ ·) = [0, 1] := by
    rw [Finset.sort_insert (r := (· ≤ ·)) (by simp) (by simp), Finset.sort_singleton]
  have h2 : vertexSetOf 2 3 = {0, 1} := by decide
  have h4 : dualCell (chainOf 2 {3}) = {0, 1} := by decide
  simp [dualOrientation, flagSign, flagList, listingSign, inversions, h1, h2, h4]

/-- In a one-dimensional end for two-dimensional data the middle of an edge lies on a line with
the label `A₁`, and the half of the edge at its lower vertex in a region with the label `A₂`,
turned over against the dual orientation, as an end has the outward direction last. -/
theorem dualComplex_end {D : DefectData.{u} 2} (A : OrbifoldLabels D)
    (σ : Finset (Fin 2) → ℤˣ) :
    (A.dualComplex 1 segmentComplex σ).label {3} = some ⟨Fin.succ 0, A.label 0⟩ ∧
      (A.dualComplex 1 segmentComplex σ).label {1, 3} = some ⟨Fin.succ 1, A.label 1⟩ ∧
      (A.dualComplex 1 segmentComplex σ).orient {1, 3} = -σ {0, 1} := by
  have hc : chainOf 2 {1, 3} = {{0}, {0, 1}} := by decide
  have hn : IsNumberedChain segmentComplex ({1, 3} : Finset ℕ) := by
    refine ⟨by decide, ?_⟩
    rw [hc]
    exact ⟨Finset.insert_nonempty _ _, fun s hs => by
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact Finset.singleton_nonempty _
      · simp_all [segmentComplex],
      by
        intro a ha b hb hne
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all⟩
  have h3 : (A.dualComplex 1 segmentComplex σ).label {3} = some ⟨Fin.succ 0, A.label 0⟩ := by
    refine (if_pos ⟨isNumberedChain_middle, by decide⟩).trans ?_
    rw [show dualCell (chainOf 2 {3}) = {0, 1} by decide]
    rfl
  have hd : dualCell (chainOf 2 {1, 3}) = {0} := by rw [hc]; decide
  have hl : (A.dualComplex 1 segmentComplex σ).label {1, 3} = some ⟨Fin.succ 1, A.label 1⟩ := by
    refine (if_pos ⟨hn, by decide⟩).trans ?_
    rw [hd]
    rfl
  refine ⟨h3, hl, (if_pos ⟨_, hl, rfl⟩).trans ?_⟩
  have h0 : ({1, 3} : Finset ℕ).sort (· ≤ ·) = [1, 3] := by
    rw [Finset.sort_insert (r := (· ≤ ·)) (by simp) (by simp), Finset.sort_singleton]
  have h1 : vertexSetOf 2 1 = {0} := by decide
  have h2 : vertexSetOf 2 3 = {0, 1} := by decide
  have e : ({0, 1} : Finset (Fin 2)) \ {0} = {1} := by decide
  simp [dualOrientation, flagSign, flagList, listingSign, inversions, h0, h1, h2, e, hd,
    show endFactor 2 1 1 = -1 by decide]

/-- The dual of a triangle in the plane: its middle is a point with the label of the triangle's
sign and that orientation, a segment from the middle of a side to it lies on a line, and a corner
triangle in the region of its vertex, which is oriented as the plane. -/
theorem dualComplex_triangle {D : DefectData.{u} 2} (A : OrbifoldLabels D)
    (σ : Finset (Fin 3) → ℤˣ) :
    let P := A.dualComplex 0
      (⊤ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex σ
    P.label {7} = some ⟨0, if σ {0, 1, 2} = 1 then A.pos else A.neg⟩ ∧
      P.label {3, 7} = some ⟨Fin.succ 0, A.label 0⟩ ∧
        P.label {1, 3, 7} = some ⟨Fin.succ 1, A.label 1⟩ ∧
          P.orient {7} = σ {0, 1, 2} ∧ P.orient {1, 3, 7} = σ {0, 1, 2} := by
  intro P
  have hl : ∀ u : Finset ℕ, ((∀ m ∈ u, barycentreNumber (vertexSetOf 3 m) = m) ∧
      (chainOf 3 u).Nonempty ∧ (∀ s ∈ chainOf 3 u, s.Nonempty ∧ s.card + 0 ≤ 3) ∧
      ∀ a ∈ chainOf 3 u, ∀ b ∈ chainOf 3 u, a ⊆ b ∨ b ⊆ a) →
      P.label u = some (A.stratum (dualCell (chainOf 3 u)).card
        (σ (dualCell (chainOf 3 u)))) := fun u h =>
    if_pos ⟨⟨h.1, h.2.1, fun s hs => (h.2.2.1 s hs).1, fun a ha b hb _ => h.2.2.2 a ha b hb⟩,
      fun s hs => (h.2.2.1 s hs).2⟩
  have h7 : P.label {7} = some ⟨0, if σ {0, 1, 2} = 1 then A.pos else A.neg⟩ := by
    rw [hl {7} (by decide), show dualCell (chainOf 3 {7}) = {0, 1, 2} by decide]
    rfl
  have h137 : P.label {1, 3, 7} = some ⟨Fin.succ 1, A.label 1⟩ := by
    rw [hl {1, 3, 7} (by decide), show dualCell (chainOf 3 {1, 3, 7}) = {0} by decide]
    rfl
  refine ⟨h7, ?_, h137, ?_, ?_⟩
  · rw [hl {3, 7} (by decide), show dualCell (chainOf 3 {3, 7}) = {0, 1} by decide]
    rfl
  · refine (if_pos ⟨_, h7, rfl⟩).trans ?_
    have h : ({0, 1, 2} : Finset (Fin 3)).sort (· ≤ ·) = [0, 1, 2] := by
      rw [Finset.sort_insert (r := (· ≤ ·)) (by simp) (by decide),
        Finset.sort_insert (r := (· ≤ ·)) (by simp) (by decide), Finset.sort_singleton]
    have h' : vertexSetOf 3 7 = {0, 1, 2} := by decide
    simp [dualOrientation, flagSign, flagList, listingSign, inversions, h, h']
  · refine (if_pos ⟨_, h137, rfl⟩).trans ?_
    have h : ({1, 3, 7} : Finset ℕ).sort (· ≤ ·) = [1, 3, 7] := by
      rw [Finset.sort_insert (r := (· ≤ ·)) (by simp) (by decide),
        Finset.sort_insert (r := (· ≤ ·)) (by simp) (by decide), Finset.sort_singleton]
    have h1 : vertexSetOf 3 1 = {0} := by decide
    have h3 : vertexSetOf 3 3 = {0, 1} := by decide
    have h7 : vertexSetOf 3 7 = {0, 1, 2} := by decide
    have e1 : ({0, 1} : Finset (Fin 3)) \ {0} = {1} := by decide
    have e2 : ({0, 1, 2} : Finset (Fin 3)) \ {0, 1} = {2} := by decide
    simp [dualOrientation, flagSign, flagList, listingSign, inversions, h, h1, h3, h7, e1, e2]

/-- The triangles `0 1 2` and `1 2 3` with their common side. -/
def twoTriangles : PreAbstractSimplicialComplex (Fin 4) where
  faces := {s | s.Nonempty ∧ (s ⊆ {0, 1, 2} ∨ s ⊆ {1, 2, 3})}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ hts ht => ⟨ht, hs.2.imp hts.trans hts.trans⟩⟩

/-- **Two top simplices with a common side.**  The segments from the middle `6` of the side to the
middles `7` and `14` of the triangles make one line, with the label `A₁`, and the corners at `1`
beside it one region.  Both keep one direction exactly when the triangles have opposite signs,
that is when these orient the square, and then one point has `A₀⁺` and the other `A₀⁻`. -/
theorem dualComplex_twoTriangles {D : DefectData.{u} 2} (A : OrbifoldLabels D)
    (σ : Finset (Fin 4) → ℤˣ) :
    let P := A.dualComplex 0 twoTriangles σ
    P.label {6, 7} = some ⟨Fin.succ 0, A.label 0⟩ ∧
    P.label {6, 14} = some ⟨Fin.succ 0, A.label 0⟩ ∧
    (P.orient {6, 14} = -P.orient {6, 7} ↔ σ {1, 2, 3} = -σ {0, 1, 2}) ∧
    (P.orient {2, 6, 14} = -P.orient {2, 6, 7} ↔ σ {1, 2, 3} = -σ {0, 1, 2}) ∧
    (σ {0, 1, 2} = 1 → σ {1, 2, 3} = -σ {0, 1, 2} →
      P.label {7} = some ⟨0, A.pos⟩ ∧ P.label {14} = some ⟨0, A.neg⟩) := by
  intro P
  have hl : ∀ u : Finset ℕ, ((∀ m ∈ u, barycentreNumber (vertexSetOf 4 m) = m) ∧
      (chainOf 4 u).Nonempty ∧ (∀ s ∈ chainOf 4 u,
        (s.Nonempty ∧ (s ⊆ {0, 1, 2} ∨ s ⊆ {1, 2, 3})) ∧ s.card + 0 ≤ 3) ∧
      ∀ a ∈ chainOf 4 u, ∀ b ∈ chainOf 4 u, a ⊆ b ∨ b ⊆ a) →
      P.label u = some (A.stratum (dualCell (chainOf 4 u)).card
        (σ (dualCell (chainOf 4 u)))) := fun u h =>
    if_pos ⟨⟨h.1, h.2.1, fun s hs => (h.2.2.1 s hs).1, fun a ha b hb _ => h.2.2.2 a ha b hb⟩,
      fun s hs => (h.2.2.1 s hs).2⟩
  have v2 : vertexSetOf 4 2 = {1} := by decide
  have v6 : vertexSetOf 4 6 = {1, 2} := by decide
  have v7 : vertexSetOf 4 7 = {0, 1, 2} := by decide
  have v14 : vertexSetOf 4 14 = {1, 2, 3} := by decide
  have d12 : ({1, 2} : Finset (Fin 4)) \ {1} = {2} := by decide
  have d012 : ({0, 1, 2} : Finset (Fin 4)) \ {1, 2} = {0} := by decide
  have d123 : ({1, 2, 3} : Finset (Fin 4)) \ {1, 2} = {3} := by decide
  have t012 : [1, 2, 0].toFinset = ({0, 1, 2} : Finset (Fin 4)) := by decide
  have t123 : [1, 2, 3].toFinset = ({1, 2, 3} : Finset (Fin 4)) := by decide
  have s12 : ({1, 2} : Finset (Fin 4)).sort (· ≤ ·) = [1, 2] := by
    rw [Finset.sort_insert (r := (· ≤ ·)) (by simp) (by simp), Finset.sort_singleton]
  have n67 : ({6, 7} : Finset ℕ).sort (· ≤ ·) = [6, 7] := by
    rw [Finset.sort_insert (r := (· ≤ ·)) (by simp) (by simp), Finset.sort_singleton]
  have n614 : ({6, 14} : Finset ℕ).sort (· ≤ ·) = [6, 14] := by
    rw [Finset.sort_insert (r := (· ≤ ·)) (by simp) (by simp), Finset.sort_singleton]
  have n267 : ({2, 6, 7} : Finset ℕ).sort (· ≤ ·) = [2, 6, 7] := by
    rw [Finset.sort_insert (r := (· ≤ ·)) (by simp) (by simp),
      Finset.sort_insert (r := (· ≤ ·)) (by simp) (by simp), Finset.sort_singleton]
  have n2614 : ({2, 6, 14} : Finset ℕ).sort (· ≤ ·) = [2, 6, 14] := by
    rw [Finset.sort_insert (r := (· ≤ ·)) (by simp) (by simp),
      Finset.sort_insert (r := (· ≤ ·)) (by simp) (by simp), Finset.sort_singleton]
  have l67 : P.label {6, 7} = some ⟨Fin.succ 0, A.label 0⟩ := by
    rw [hl {6, 7} (by decide), show dualCell (chainOf 4 {6, 7}) = {1, 2} by decide]
    rfl
  have l614 : P.label {6, 14} = some ⟨Fin.succ 0, A.label 0⟩ := by
    rw [hl {6, 14} (by decide), show dualCell (chainOf 4 {6, 14}) = {1, 2} by decide]
    rfl
  have l267 : P.label {2, 6, 7} = some ⟨Fin.succ 1, A.label 1⟩ := by
    rw [hl {2, 6, 7} (by decide), show dualCell (chainOf 4 {2, 6, 7}) = {1} by decide]
    rfl
  have l2614 : P.label {2, 6, 14} = some ⟨Fin.succ 1, A.label 1⟩ := by
    rw [hl {2, 6, 14} (by decide), show dualCell (chainOf 4 {2, 6, 14}) = {1} by decide]
    rfl
  have o67 : P.orient {6, 7} = -σ {0, 1, 2} := by
    refine (if_pos ⟨_, l67, rfl⟩).trans ?_
    simp [dualOrientation, flagSign, flagList, listingSign, inversions, n67, v6, v7, d012, s12,
      t012]
  have o614 : P.orient {6, 14} = -σ {1, 2, 3} := by
    refine (if_pos ⟨_, l614, rfl⟩).trans ?_
    simp [dualOrientation, flagSign, flagList, listingSign, inversions, n614, v6, v14, d123, s12,
      t123]
  have o267 : P.orient {2, 6, 7} = σ {0, 1, 2} := by
    refine (if_pos ⟨_, l267, rfl⟩).trans ?_
    simp [dualOrientation, flagSign, flagList, listingSign, inversions, n267, v2, v6, v7, d12,
      d012, t012]
  have o2614 : P.orient {2, 6, 14} = σ {1, 2, 3} := by
    refine (if_pos ⟨_, l2614, rfl⟩).trans ?_
    simp [dualOrientation, flagSign, flagList, listingSign, inversions, n2614, v2, v6, v14, d12,
      d123, t123]
  refine ⟨l67, l614, ?_, by rw [o267, o2614], fun h h' => ⟨?_, ?_⟩⟩
  · rw [o67, o614, neg_inj]
  · rw [hl {7} (by decide), show dualCell (chainOf 4 {7}) = {0, 1, 2} by decide, h]
    rfl
  · rw [hl {14} (by decide), show dualCell (chainOf 4 {14}) = {1, 2, 3} by decide, h', h]
    simp [stratum, show ¬ (-1 : ℤˣ) = 1 by decide]

/-- In an end the strata of even index are turned over against the product with an interval and
those of odd index are not: in dimension three surfaces are, lines are not; in the manifold none. -/
theorem endFactor_three : endFactor 3 1 2 = -1 ∧ endFactor 3 1 3 = 1 ∧ endFactor 3 0 2 = 1 := by
  decide

/-- The number of a simplex grows with the simplex. -/
theorem barycentreNumber_lt_insert {N : ℕ} {s : Finset (Fin N)} {y : Fin N} (hy : y ∉ s) :
    barycentreNumber s < barycentreNumber (insert y s) := by
  simp [barycentreNumber, Finset.sum_insert hy]

/-- The vertices of the dual of `K` are the barycentres of the simplices of `K` of dimension at most
`n - c`. -/
theorem vertices_dualComplex {n N : ℕ} {D : DefectData.{u} n} (A : OrbifoldLabels D) (c : ℕ)
    (K : PreAbstractSimplicialComplex (Fin N)) (σ : Finset (Fin N) → ℤˣ) :
    (A.dualComplex c K σ).vertices =
      barycentreNumber '' {s | s ∈ K.faces ∧ s.card + c ≤ n + 1} := by
  ext m
  have h : m ∈ (A.dualComplex c K σ).vertices ↔
      IsNumberedChain K {m} ∧ ∀ s ∈ chainOf N {m}, s.card + c ≤ n + 1 := by
    change (A.dualLabel c K σ {m}).isSome ↔ _
    rw [dualLabel]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => rfl⟩
    · exact ⟨fun h' => by simp at h', fun h' => (h h').elim⟩
  rw [h, IsNumberedChain, chainOf, Finset.image_singleton]
  constructor
  · exact fun h => ⟨_, ⟨h.1.2.2.1 _ (by simp), h.2 _ (by simp)⟩, h.1.1 m (by simp)⟩
  · rintro ⟨s, hs, rfl⟩
    rw [vertexSetOf_barycentreNumber]
    refine ⟨⟨by simp [vertexSetOf_barycentreNumber], ?_⟩, by simpa using hs.2⟩
    exact ⟨by simp, by simpa using hs.1, by simp [IsChain]⟩

/-- The barycentres of a chain of simplices of allowed dimension carry the label of the dual
stratum of the least of them. -/
theorem label_chain {n N : ℕ} {D : DefectData.{u} n} (A : OrbifoldLabels D) (c : ℕ)
    {K : PreAbstractSimplicialComplex (Fin N)} (σ : Finset (Fin N) → ℤˣ) {s : Finset (Fin N)}
    {l : List (Finset (Fin N))} (hK : ∀ r ∈ s :: l, r ∈ K.faces)
    (hc : ∀ r ∈ s :: l, r.card + c ≤ n + 1) (hl : List.Pairwise (· ⊂ ·) (s :: l)) :
    (A.dualComplex c K σ).label ((s :: l).map barycentreNumber).toFinset =
        some (A.stratum s.card (σ s)) ∧
      dualCell (chainOf N ((s :: l).map barycentreNumber).toFinset) = s := by
  have hch : chainOf N ((s :: l).map barycentreNumber).toFinset = (s :: l).toFinset := by
    ext r
    simp only [chainOf, Finset.mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      rwa [vertexSetOf_barycentreNumber]
    · exact fun hr => ⟨_, ⟨r, hr, rfl⟩, vertexSetOf_barycentreNumber r⟩
  have hmin : ∀ r ∈ s :: l, s ⊆ r := by
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact subset_rfl
    · exact ((List.pairwise_cons.1 hl).1 r hr).1
  have hd : dualCell (chainOf N ((s :: l).map barycentreNumber).toFinset) = s := by
    rw [hch, dualCell, dif_pos ⟨s, by simp⟩]
    exact le_antisymm (Finset.inf'_le id (by simp))
      (Finset.le_inf' _ id fun r hr => hmin r (List.mem_toFinset.1 hr))
  refine ⟨(if_pos ⟨⟨fun m hm => ?_, ?_⟩, fun r hr => ?_⟩).trans (by rw [hd]), hd⟩
  · obtain ⟨q, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hm)
    rw [vertexSetOf_barycentreNumber]
  · rw [hch]
    refine ⟨⟨s, by simp⟩, fun r hr => hK r (List.mem_toFinset.1 hr), fun a ha b hb hne => ?_⟩
    have hsymm : ∀ {p q : Finset (Fin N)}, (p ⊆ q ∨ q ⊆ p) → (q ⊆ p ∨ p ⊆ q) := fun h => h.symm
    have : Std.Symm fun p q : Finset (Fin N) => p ⊆ q ∨ q ⊆ p := ⟨fun _ _ h => hsymm h⟩
    exact (hl.imp (S := fun p q : Finset (Fin N) => p ⊆ q ∨ q ⊆ p) fun h => Or.inl h.1).forall
      (List.mem_toFinset.1 (Finset.mem_coe.1 ha)) (List.mem_toFinset.1 (Finset.mem_coe.1 hb)) hne
  · rw [hch, List.mem_toFinset] at hr
    exact hc r hr

/-- Turning three distinct entries round keeps the sign of a listing. -/
theorem listingSign_rotate {N : ℕ} (σ : Finset (Fin N) → ℤˣ) {p q x : Fin N} (hpq : p ≠ q)
    (hpx : p ≠ x) (hqx : q ≠ x) : listingSign σ [p, q, x] = listingSign σ [x, p, q] := by
  have h : ([p, q, x].toFinset : Finset (Fin N)) = [x, p, q].toFinset := by
    ext r; simp; tauto
  rcases lt_or_gt_of_ne hpq with h₁ | h₁ <;> rcases lt_or_gt_of_ne hpx with h₂ | h₂ <;>
    rcases lt_or_gt_of_ne hqx with h₃ | h₃ <;>
    first
    | omega
    | simp [listingSign, inversions, h, h₁, h₂, h₃, h₁.le, h₂.le, h₃.le, pow_succ]

/-- Exchanging two distinct entries reverses the sign of a listing. -/
theorem listingSign_swap {N : ℕ} (σ : Finset (Fin N) → ℤˣ) {p q : Fin N} (hpq : p ≠ q) :
    listingSign σ [q, p] = -listingSign σ [p, q] := by
  rcases lt_or_gt_of_ne hpq with h | h <;>
    simp [listingSign, inversions, h, h.le, Finset.pair_comm]

/-- Exchanging two of three distinct entries reverses the sign of a listing. -/
theorem listingSign_swap₃ {N : ℕ} (σ : Finset (Fin N) → ℤˣ) {p q x : Fin N} (hpq : p ≠ q)
    (hpx : p ≠ x) (hqx : q ≠ x) : listingSign σ [x, q, p] = -listingSign σ [x, p, q] := by
  have h : ([x, q, p].toFinset : Finset (Fin N)) = [x, p, q].toFinset := by
    ext r; simp; tauto
  rcases lt_or_gt_of_ne hpq with h₁ | h₁ <;> rcases lt_or_gt_of_ne hpx with h₂ | h₂ <;>
    rcases lt_or_gt_of_ne hqx with h₃ | h₃ <;>
    first
    | omega
    | simp [listingSign, inversions, h, h₁, h₂, h₃, h₁.le, h₂.le, h₃.le, pow_succ]

/-- **The boundary of a surface.**  Let a triangle with the vertices `a`, `b`, `x` meet an end in
the edge `a b`, whose sign is `κ` times the one induced with the outward direction first, `κ` being
`-1` at an incoming and `1` at an outgoing end.  Then each piece of the dual of the end, the point
at the middle of the edge on its line and the halves of the edge in their regions, has the label of
the piece of the dual of the surface next to it, and, followed by the inward direction, `-κ` times
its orientation: the end is the boundary with the outward direction last. -/
theorem dualComplex_boundary {D : DefectData.{u} 2} (A : OrbifoldLabels D) {N : ℕ}
    {K E : PreAbstractSimplicialComplex (Fin N)} (σ τ : Finset (Fin N) → ℤˣ) {a b x : Fin N}
    (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x) (hK : {a, b, x} ∈ K.faces)
    (hE : {a, b} ∈ E.faces) (κ : ℤˣ)
    (h : listingSign τ [a, b] = κ * listingSign σ [x, a, b]) :
    let P := A.dualComplex 0 K σ
    let M := A.dualComplex 1 E τ
    let v := barycentreNumber {a}
    let e := barycentreNumber {a, b}
    let t := barycentreNumber {a, b, x}
    (P.label {e, t} = M.label {e} ∧
        P.orient {e, t} * shuffleSign {e} {t} = -κ * M.orient {e}) ∧
      P.label {v, e, t} = M.label {v, e} ∧
        P.orient {v, e, t} * shuffleSign {v, e} {t} =
          -κ * M.orient {v, e} := by
  intro P M v e t
  have hins : ({a, b, x} : Finset (Fin N)) = insert x {a, b} := by ext r; simp; tauto
  have hx : x ∉ ({a, b} : Finset (Fin N)) := by simp [hax.symm, hbx.symm]
  have hve : v < e := by
    have := barycentreNumber_lt_insert (s := {a}) (y := b) (by simp [hab.symm])
    rwa [show insert b ({a} : Finset (Fin N)) = {a, b} from Finset.pair_comm b a] at this
  have het : e < t := by
    have := barycentreNumber_lt_insert hx
    rwa [← hins] at this
  have s₁ : ({a} : Finset (Fin N)) ⊂ {a, b} := by
    rw [Finset.ssubset_iff_of_subset (by simp)]
    exact ⟨b, by simp, by simp [hab.symm]⟩
  have s₂ : ({a, b} : Finset (Fin N)) ⊂ {a, b, x} := by rw [hins]; exact Finset.ssubset_insert hx
  have hKsub : ∀ r : Finset (Fin N), r.Nonempty → r ⊆ {a, b, x} → r ∈ K.faces := fun r hr hsub =>
    (K.isRelLowerSet_faces hK).2 hsub hr
  have c₁ : ({a, b} : Finset (Fin N)).card = 2 := Finset.card_pair hab
  have c₂ : ({a, b, x} : Finset (Fin N)).card = 3 := by
    rw [hins, Finset.card_insert_of_notMem hx, c₁]
  obtain ⟨lP₁, dP₁⟩ := label_chain A 0 σ (K := K) (s := {a, b}) (l := [{a, b, x}])
    (by simpa using ⟨hKsub _ (by simp) s₂.1, hK⟩) (by simp [c₁, c₂]) (by simp [s₂])
  obtain ⟨lM₁, dM₁⟩ := label_chain A 1 τ (K := E) (s := {a, b}) (l := [])
    (by simpa using hE) (by simp [c₁]) (by simp)
  obtain ⟨lP₂, dP₂⟩ := label_chain A 0 σ (K := K) (s := {a}) (l := [{a, b}, {a, b, x}])
    (by simpa using ⟨hKsub _ (by simp) (by simp), hKsub _ (by simp) s₂.1, hK⟩)
    (by simp [c₁, c₂]) (by simp [s₁, s₂, s₁.trans s₂])
  obtain ⟨lM₂, dM₂⟩ := label_chain A 1 τ (K := E) (s := {a}) (l := [{a, b}])
    (by simpa using ⟨(E.isRelLowerSet_faces hE).2 s₁.1 (by simp), hE⟩) (by simp [c₁])
    (by simp [s₁])
  simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
    insert_empty_eq] at lP₁ dP₁ lM₁ dM₁ lP₂ dP₂ lM₂ dM₂
  have k₁ : ({e, t} : Finset ℕ).card = 2 := Finset.card_pair het.ne
  have k₂ : ({v, e, t} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hve.ne, (hve.trans het).ne]), k₁]
  have k₃ : ({v, e} : Finset ℕ).card = 2 := Finset.card_pair hve.ne
  have top : ∀ {c : ℕ} {L : PreAbstractSimplicialComplex (Fin N)} {ρ : Finset (Fin N) → ℤˣ}
      {u : Finset ℕ} {s : Finset (Fin N)},
      (A.dualComplex c L ρ).label u = some (A.stratum s.card (ρ s)) →
      u.card + c = ((A.stratum s.card (ρ s)).1 : ℕ) + 1 →
      dualCell (chainOf N u) = s →
      (A.dualComplex c L ρ).orient u = endFactor 2 c s.card *
        dualOrientation ρ ((u.sort (· ≤ ·)).map (vertexSetOf N)) := fun hl hk hd => by
    refine (if_pos ⟨_, hl, hk⟩).trans ?_
    rw [hd]
  have oP₁ := top lP₁ (by rw [k₁, c₁]; rfl) dP₁
  have oM₁ := top lM₁ (by rw [Finset.card_singleton, c₁]; rfl) dM₁
  have oP₂ := top lP₂ (by rw [k₂, Finset.card_singleton]; rfl) dP₂
  have oM₂ := top lM₂ (by rw [k₃, Finset.card_singleton]; rfl) dM₂
  have n₁ : ({e, t} : Finset ℕ).sort (· ≤ ·) = [e, t] := by
    rw [Finset.sort_insert (r := (· ≤ ·)) (by simp [het.le]) (by simp [het.ne]),
      Finset.sort_singleton]
  have n₂ : ({v, e, t} : Finset ℕ).sort (· ≤ ·) = [v, e, t] := by
    rw [Finset.sort_insert (r := (· ≤ ·)) (by simp [hve.le, (hve.trans het).le])
      (by simp [hve.ne, (hve.trans het).ne]), n₁]
  have n₃ : ({v, e} : Finset ℕ).sort (· ≤ ·) = [v, e] := by
    rw [Finset.sort_insert (r := (· ≤ ·)) (by simp [hve.le]) (by simp [hve.ne]),
      Finset.sort_singleton]
  have d₁ : ({a, b} : Finset (Fin N)) \ {a} = {b} := by
    ext r; simp; exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h, h ▸ hab.symm⟩⟩
  have d₂ : ({a, b, x} : Finset (Fin N)) \ {a, b} = {x} := by
    ext r
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => (h.1.resolve_left fun e => h.2 (Or.inl e)).resolve_left fun e => h.2 (Or.inr e),
      fun h => ⟨Or.inr (Or.inr h), fun e => e.elim (h ▸ hax.symm) (h ▸ hbx.symm)⟩⟩
  have sh₁ : shuffleSign {e} {t} = 1 := by
    rw [shuffleSign, Finset.singleton_product_singleton, Finset.filter_singleton,
      if_neg (not_lt.2 het.le)]
    rfl
  have sh₂ : shuffleSign {v, e} {t} = 1 := by
    rw [shuffleSign, Finset.filter_eq_empty_iff.2 fun p hp => ?_]
    · simp
    · simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hp
      omega
  have hl₁ : P.label {e, t} = M.label {e} := lP₁.trans (lM₁.trans (by rw [c₁]; rfl)).symm
  have hl₂ : P.label {v, e, t} = M.label {v, e} :=
    lP₂.trans (lM₂.trans (by rw [Finset.card_singleton]; rfl)).symm
  refine ⟨⟨hl₁, ?_⟩, hl₂, ?_⟩
  · rw [oP₁, oM₁, n₁, Finset.sort_singleton, sh₁, c₁]
    simp only [List.map_cons, List.map_nil, e, t, vertexSetOf_barycentreNumber, dualOrientation,
      flagSign, flagList, Finset.sdiff_empty, d₂, Finset.sort_singleton, List.append_nil,
      List.length_cons, List.length_nil, c₁]
    have key : ∀ p q : Fin N, p ≠ q → p ≠ x → q ≠ x →
        listingSign τ [p, q] = κ * listingSign σ [x, p, q] →
        ({p, q} : Finset (Fin N)).sort (· ≤ ·) = [p, q] →
        endFactor 2 0 2 * ((-1) ^ ((2 - 1) * (0 + 1)) *
          listingSign σ (({p, q} : Finset (Fin N)).sort (· ≤ ·) ++ [x])) * 1 =
        -κ * (endFactor 2 1 2 * ((-1) ^ ((2 - 1) * 0) *
          listingSign τ (({p, q} : Finset (Fin N)).sort (· ≤ ·)))) := by
      intro p q hpq hpx hqx hh hs
      rw [hs, hh, List.cons_append, List.cons_append, List.nil_append,
        listingSign_rotate σ hpq hpx hqx]
      simp [endFactor, ← mul_assoc]
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact key a b hab hax hbx h (by
        rw [Finset.sort_insert (r := (· ≤ ·)) (by simp [hlt.le]) (by simp [hlt.ne]),
          Finset.sort_singleton])
    · rw [Finset.pair_comm a b]
      refine key b a hab.symm hbx hax ?_ (by
        rw [Finset.sort_insert (r := (· ≤ ·)) (by simp [hlt.le]) (by simp [hlt.ne]),
          Finset.sort_singleton])
      rw [listingSign_swap τ hab, h, listingSign_swap₃ σ hab hax hbx, mul_neg]
  · rw [oP₂, oM₂, n₂, n₃, sh₂, Finset.card_singleton]
    simp only [List.map_cons, List.map_nil, v, e, t, vertexSetOf_barycentreNumber,
      dualOrientation, flagSign, flagList, Finset.sdiff_empty, d₁, d₂, Finset.sort_singleton,
      List.append_nil, List.cons_append, List.nil_append, Finset.card_singleton]
    rw [h, listingSign_rotate σ hab hax hbx]
    rcases Int.units_eq_one_or κ with rfl | rfl <;> simp [endFactor, pow_succ]

/-- The complex of one edge and its ends in a complex with four vertices. -/
def endEdge (p q : Fin 4) : PreAbstractSimplicialComplex (Fin 4) where
  faces := {s | s.Nonempty ∧ s ⊆ {p, q}}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht => ⟨ht, hts.trans hs.2⟩⟩

/-- **A cylinder over a segment.**  The square of the triangles `0 1 2` and `1 2 3`, oriented by
opposite signs, has the incoming edge `0 1` and the outgoing edge `2 3`, both with the sign of
the segment.  On both, the points on lines and the halves in regions of the dual of the end fit
the dual of the square as ends of a bordism. -/
theorem dualComplex_cylinder {D : DefectData.{u} 2} (A : OrbifoldLabels D)
    (σ : Finset (Fin 4) → ℤˣ) (hσ : σ {1, 2, 3} = -σ {0, 1, 2}) :
    let P := A.dualComplex 0 twoTriangles σ
    let I := A.dualComplex 1 (endEdge 0 1) fun _ => -σ {0, 1, 2}
    let O := A.dualComplex 1 (endEdge 2 3) fun _ => -σ {0, 1, 2}
    (P.label {3, 7} = I.label {3} ∧
        P.orient {3, 7} * shuffleSign {3} {7} = I.orient {3}) ∧
      (P.label {1, 3, 7} = I.label {1, 3} ∧
        P.orient {1, 3, 7} * shuffleSign {1, 3} {7} = I.orient {1, 3}) ∧
      (P.label {12, 14} = O.label {12} ∧
        P.orient {12, 14} * shuffleSign {12} {14} = -O.orient {12}) ∧
      P.label {4, 12, 14} = O.label {4, 12} ∧
        P.orient {4, 12, 14} * shuffleSign {4, 12} {14} =
          -O.orient {4, 12} := by
  intro P I O
  have hI := dualComplex_boundary A σ (fun _ => -σ {0, 1, 2}) (K := twoTriangles)
    (E := endEdge 0 1) (a := 0) (b := 1) (x := 2) (by decide) (by decide) (by decide)
    ⟨by simp, Or.inl (by simp)⟩ ⟨by simp, by simp⟩ (-1) (by simp [listingSign, inversions,
      show ([2, 0, 1] : List (Fin 4)).toFinset = {0, 1, 2} by decide])
  have hO := dualComplex_boundary A σ (fun _ => -σ {0, 1, 2}) (K := twoTriangles)
    (E := endEdge 2 3) (a := 2) (b := 3) (x := 1) (by decide) (by decide) (by decide)
    ⟨by simp, Or.inr (by decide)⟩ ⟨by simp, by simp⟩ 1
    (by simp [listingSign, inversions,
      show ([1, 2, 3] : List (Fin 4)).toFinset = {1, 2, 3} by decide, hσ])
  simp only [neg_neg, one_mul, show barycentreNumber ({0, 1} : Finset (Fin 4)) = 3 by decide,
    show barycentreNumber ({0, 1, 2} : Finset (Fin 4)) = 7 by decide,
    show barycentreNumber ({0} : Finset (Fin 4)) = 1 by decide] at hI
  simp only [neg_mul, one_mul, show barycentreNumber ({2, 3} : Finset (Fin 4)) = 12 by decide,
    show barycentreNumber ({2, 3, 1} : Finset (Fin 4)) = 14 by decide,
    show barycentreNumber ({2} : Finset (Fin 4)) = 4 by decide] at hO
  exact ⟨hI.1, hI.2, hO.1, hO.2⟩

/-- With the signs of the cylinder over the circle each edge of an end is induced from its
triangle, the vertex off the edge first: as it is at the top, reversed at the bottom. -/
theorem cylinderSign_boundary :
    listingSign cylinderSign [3, 0, 1] = -circleSign {0, 1} ∧
    listingSign cylinderSign [5, 1, 2] = -circleSign {1, 2} ∧
    listingSign cylinderSign [5, 0, 2] = -circleSign {0, 2} ∧
    listingSign cylinderSign [0, 3, 4] = circleSign {3, 4} ∧
    listingSign cylinderSign [1, 3, 5] = circleSign {3, 5} ∧
      listingSign cylinderSign [0, 4, 5] = circleSign {4, 5} := by
  decide +kernel

/-- The two triangles at each edge inside induce opposite signs on it: the signs orient the
cylinder. -/
theorem cylinderSign_interior :
    listingSign cylinderSign [1, 0, 3] = -listingSign cylinderSign [4, 0, 3] ∧
    listingSign cylinderSign [0, 1, 3] = -listingSign cylinderSign [5, 1, 3] ∧
    listingSign cylinderSign [2, 1, 5] = -listingSign cylinderSign [3, 1, 5] ∧
    listingSign cylinderSign [1, 2, 5] = -listingSign cylinderSign [0, 2, 5] ∧
    listingSign cylinderSign [2, 0, 5] = -listingSign cylinderSign [4, 0, 5] ∧
      listingSign cylinderSign [3, 0, 4] = -listingSign cylinderSign [5, 0, 4] := by
  decide +kernel

/-- **The cylinder `C_Σ` against its ends `τ` and `τ'`.**  For a circle with two triangulations in
different orders, every line and region of the dual of an end continues into that of the cylinder
in the stratum with the same label.  Followed by the inward direction it has the orientation of
the cylinder's stratum at the bottom and the opposite one at the top, so each end, followed by
the outward direction, is the boundary, the bottom reversed. -/
theorem dualComplex_circleCylinder {D : DefectData.{u} 2} (A : OrbifoldLabels D) :
    (∀ q ∈ bottomStrata,
      (A.dualComplex 1 bottomCircle circleSign).IsTop q.1.toFinset ∧
      (A.dualComplex 0 circleCylinder cylinderSign).IsTop (q.1 ++ [q.2]).toFinset ∧
      (A.dualComplex 0 circleCylinder cylinderSign).label (q.1 ++ [q.2]).toFinset =
        (A.dualComplex 1 bottomCircle circleSign).label q.1.toFinset ∧
      (A.dualComplex 0 circleCylinder cylinderSign).orient (q.1 ++ [q.2]).toFinset =
        (A.dualComplex 1 bottomCircle circleSign).orient q.1.toFinset) ∧
    ∀ q ∈ topStrata,
      (A.dualComplex 1 topCircle circleSign).IsTop q.1.toFinset ∧
      (A.dualComplex 0 circleCylinder cylinderSign).IsTop (q.1 ++ [q.2]).toFinset ∧
      (A.dualComplex 0 circleCylinder cylinderSign).label (q.1 ++ [q.2]).toFinset =
        (A.dualComplex 1 topCircle circleSign).label q.1.toFinset ∧
      (A.dualComplex 0 circleCylinder cylinderSign).orient (q.1 ++ [q.2]).toFinset =
        -(A.dualComplex 1 topCircle circleSign).orient q.1.toFinset := by
  let good : Finset (Finset (Fin 6)) → ℕ → List ℕ → Prop := fun tops c l =>
    l.Pairwise (· < ·) ∧ ((∀ m ∈ l.toFinset, barycentreNumber (vertexSetOf 6 m) = m) ∧
      (chainOf 6 l.toFinset).Nonempty ∧
      (∀ a ∈ chainOf 6 l.toFinset, ∀ b ∈ chainOf 6 l.toFinset, a ⊆ b ∨ b ⊆ a) ∧
      (∀ s ∈ chainOf 6 l.toFinset, s.card + c ≤ 2 + 1) ∧
      (dualCell (chainOf 6 l.toFinset)).card + l.toFinset.card + c = 4) ∧
    (∀ s ∈ chainOf 6 l.toFinset, s.Nonempty ∧ ∃ T ∈ tops, s ⊆ T) ∧
      1 ≤ (dualCell (chainOf 6 l.toFinset)).card ∧ (dualCell (chainOf 6 l.toFinset)).card ≤ 2
  have key : ∀ (tops ends : Finset (Finset (Fin 6))) (σ τ : Finset (Fin 6) → ℤˣ) (κ : ℤˣ)
      (q : List ℕ × ℕ), good ends 1 q.1 ∧ good tops 0 (q.1 ++ [q.2]) ∧
        dualCell (chainOf 6 (q.1 ++ [q.2]).toFinset) = dualCell (chainOf 6 q.1.toFinset) ∧
        listedOrientation σ ((q.1 ++ [q.2]).map (vertexSetOf 6)) =
          κ * (endFactor 2 1 (dualCell (chainOf 6 q.1.toFinset)).card *
            listedOrientation τ (q.1.map (vertexSetOf 6))) →
      (A.dualComplex 1 (spanned ends) τ).IsTop q.1.toFinset ∧
      (A.dualComplex 0 (spanned tops) σ).IsTop (q.1 ++ [q.2]).toFinset ∧
      (A.dualComplex 0 (spanned tops) σ).label (q.1 ++ [q.2]).toFinset =
        (A.dualComplex 1 (spanned ends) τ).label q.1.toFinset ∧
      (A.dualComplex 0 (spanned tops) σ).orient (q.1 ++ [q.2]).toFinset =
        κ * (A.dualComplex 1 (spanned ends) τ).orient q.1.toFinset := by
    rintro tops ends σ τ κ q ⟨⟨hl, ⟨a, b, d, e, f⟩, hK, hp1, hp2⟩,
      ⟨hl', ⟨a', b', d', e', f'⟩, hK', -, -⟩, hd, ho⟩
    obtain ⟨hv, hor⟩ := A.values_of_chain (K := spanned ends) (σ := τ) hl
      (p := (dualCell (chainOf 6 q.1.toFinset)).card) ⟨a, b, d, e, rfl⟩ hK
    obtain ⟨hv', hor'⟩ := A.values_of_chain (K := spanned tops) (σ := σ) hl'
      (p := (dualCell (chainOf 6 q.1.toFinset)).card) ⟨a', b', d', e', by rw [hd]⟩ hK'
    rw [hd] at hv' f'
    have hst : ∀ ε, A.stratum (dualCell (chainOf 6 q.1.toFinset)).card ε =
        A.stratum (dualCell (chainOf 6 q.1.toFinset)).card 1 := fun ε => by
      simp only [stratum, dif_pos hp2]
    have hidx : ((A.stratum (dualCell (chainOf 6 q.1.toFinset)).card 1).1 : ℕ) =
        3 - (dualCell (chainOf 6 q.1.toFinset)).card := by
      simp only [stratum, dif_pos hp2, dif_pos (show 0 < _ from hp1), Fin.val_succ]
      omega
    rw [hst] at hv hv'
    have ht : (A.dualComplex 1 (spanned ends) τ).IsTop q.1.toFinset :=
      ⟨_, hv, by rw [hidx]; omega⟩
    have ht' : (A.dualComplex 0 (spanned tops) σ).IsTop (q.1 ++ [q.2]).toFinset :=
      ⟨_, hv', by rw [hidx]; omega⟩
    refine ⟨ht, ht', hv'.trans hv.symm, ?_⟩
    rw [hor ht, hor' ht', show endFactor 2 0 _ = 1 from by simp, one_mul, ho]
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · have h := key {{0, 1, 3}, {0, 3, 4}, {1, 2, 5}, {1, 3, 5}, {0, 2, 5}, {0, 4, 5}}
      {{0, 1}, {1, 2}, {0, 2}} cylinderSign circleSign 1 q ⟨?_, ?_, ?_, ?_⟩
    · simp only [one_mul] at h
      exact h
    all_goals (try simp only [good]); (revert q); decide +kernel
  · have h := key {{0, 1, 3}, {0, 3, 4}, {1, 2, 5}, {1, 3, 5}, {0, 2, 5}, {0, 4, 5}}
      {{3, 4}, {3, 5}, {4, 5}} cylinderSign circleSign (-1) q ⟨?_, ?_, ?_, ?_⟩
    · simp only [neg_one_mul] at h
      exact h
    all_goals (try simp only [good]); (revert q); decide +kernel

/-- **A tetrahedron at the end of a bordism of dimension three.**  The tetrahedron on four
vertices meets an end in the triangle `0 1 2`, whose sign `-ε` is induced from it with the
fourth vertex first.  Every simplex of the dual of the end that is top in its line, surface or
volume continues through the middle `15` of the tetrahedron into one with the same label, and
followed by the inward direction it has the opposite orientation, as at an outgoing end.  The
middle is a point with the label and the orientation of the sign `ε`. -/
theorem dualComplex_tetrahedron {D : DefectData.{u} 3} (A : OrbifoldLabels D) (ε : ℤˣ) :
    let P := A.dualComplex 0 (spanned {({0, 1, 2, 3} : Finset (Fin 4))}) fun _ => ε
    let M := A.dualComplex 1 (spanned {({0, 1, 2} : Finset (Fin 4))}) fun _ => -ε
    (P.label {15} = some ⟨0, if ε = 1 then A.pos else A.neg⟩ ∧ P.orient {15} = ε) ∧
      ∀ l ∈ ([[7], [3, 7], [5, 7], [6, 7], [1, 3, 7], [2, 3, 7], [1, 5, 7], [4, 5, 7], [2, 6, 7],
          [4, 6, 7]] : List (List ℕ)),
        M.IsTop l.toFinset ∧ P.IsTop (l ++ [15]).toFinset ∧
        P.label (l ++ [15]).toFinset = M.label l.toFinset ∧
        P.orient (l ++ [15]).toFinset = -M.orient l.toFinset := by
  intro P M
  let good : Finset (Fin 4) → ℕ → List ℕ → Prop := fun T c l =>
    l.Pairwise (· < ·) ∧ ((∀ m ∈ l.toFinset, barycentreNumber (vertexSetOf 4 m) = m) ∧
      (chainOf 4 l.toFinset).Nonempty ∧
      (∀ a ∈ chainOf 4 l.toFinset, ∀ b ∈ chainOf 4 l.toFinset, a ⊆ b ∨ b ⊆ a) ∧
      ∀ s ∈ chainOf 4 l.toFinset, s.card + c ≤ 3 + 1) ∧
    (∀ s ∈ chainOf 4 l.toFinset, s.Nonempty ∧ s ⊆ T) ∧
      (dualCell (chainOf 4 l.toFinset)).card + l.toFinset.card + c = 5
  have val : ∀ (T : Finset (Fin 4)) (c : ℕ) (σ : Finset (Fin 4) → ℤˣ) (l : List ℕ) (p : ℕ),
      good T c l → (dualCell (chainOf 4 l.toFinset)).card = p → 1 ≤ p → p ≤ 4 →
      (A.dualComplex c (spanned {T}) σ).IsTop l.toFinset ∧
        (A.dualComplex c (spanned {T}) σ).label l.toFinset =
          some (A.stratum p (σ (dualCell (chainOf 4 l.toFinset)))) ∧
        (A.dualComplex c (spanned {T}) σ).orient l.toFinset =
          endFactor 3 c p * listedOrientation σ (l.map (vertexSetOf 4)) := by
    rintro T c σ l p ⟨hl, ⟨a, b, d, e⟩, hK, hc⟩ hp hp₁ hp₂
    obtain ⟨hv, hor⟩ := A.values_of_chain (K := spanned {T}) (σ := σ) hl ⟨a, b, d, e, hp⟩
      fun s hs => ⟨(hK s hs).1, T, Finset.mem_singleton_self T, (hK s hs).2⟩
    have ht : (A.dualComplex c (spanned {T}) σ).IsTop l.toFinset := by
      refine ⟨_, hv, ?_⟩
      rw [hp] at hc
      simp only [stratum]
      split_ifs <;> simp <;> omega
    exact ⟨ht, hv, hor ht⟩
  have h15 := val {0, 1, 2, 3} 0 (fun _ => ε) [15] 4 (by simp only [good]; decide +kernel)
    (by decide +kernel) (by decide) le_rfl
  refine ⟨⟨h15.2.1.trans (by simp [stratum]), h15.2.2.trans ?_⟩, fun l hl => ?_⟩
  · rcases Int.units_eq_one_or ε with rfl | rfl <;> decide +kernel
  obtain ⟨g, g', hd, hp₁, hp₂, ho⟩ : good {0, 1, 2} 1 l ∧ good {0, 1, 2, 3} 0 (l ++ [15]) ∧
      dualCell (chainOf 4 (l ++ [15]).toFinset) = dualCell (chainOf 4 l.toFinset) ∧
      1 ≤ (dualCell (chainOf 4 l.toFinset)).card ∧ (dualCell (chainOf 4 l.toFinset)).card ≤ 3 ∧
      ∀ e ∈ ([1, -1] : List ℤˣ),
        listedOrientation (fun _ => e) ((l ++ [15]).map (vertexSetOf 4)) =
        -(endFactor 3 1 (dualCell (chainOf 4 l.toFinset)).card *
          listedOrientation (fun _ => -e) (l.map (vertexSetOf 4))) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (try simp only [good]); (revert l); decide +kernel
  obtain ⟨t, v, o⟩ := val _ 1 (fun _ => -ε) l _ g rfl hp₁ (by omega)
  obtain ⟨t', v', o'⟩ := val _ 0 (fun _ => ε) (l ++ [15]) _ g' (congrArg Finset.card hd) hp₁
    (by omega)
  refine ⟨t, t', v'.trans (Eq.trans ?_ v.symm), ?_⟩
  · simp only [stratum, dif_pos hp₂]
  · refine o'.trans (Eq.trans ?_ (congrArg Neg.neg o).symm)
    rw [show endFactor 3 0 _ = 1 from by simp, one_mul]
    exact ho ε (by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp)

end DefectTQFT.DecorationSanity


end
