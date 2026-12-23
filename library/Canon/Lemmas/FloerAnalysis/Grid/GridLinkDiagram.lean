/-
The rolled link of a grid diagram is compatible with the grid diagram on the Clifford torus.
-/
import Canon.Lemmas.FloerAnalysis.Grid.CliffordDiagram
import Canon.Lemmas.FloerAnalysis.Grid.GridCurtains
import Canon.Lemmas.Grid.Transpose
import Canon.Manifold3.KnotDiagram
import Canon.Manifold3.LinkDiagram

/-!
# The grid diagram of a rolled grid link

The link of a grid diagram `G`, rolled around the Clifford torus, meets it in the centres of the
decorated squares and its curtains miss the grid circles of the solid torus they lie in.  So the
diagram of the transpose of `G` on the Clifford torus is a diagram of the rolled link
(Manolescu, Ozsváth and Sarkar, Section 3).  The transpose appears because the rolling map takes
the column of the picture to the second angle of the torus.

## Main results

* `FloerAnalysis.Grid.isLinkDiagram_rolled`: the diagram of the rolled link.
* `FloerAnalysis.Grid.isKnotDiagram_rolled`: the same for a knot.
-/

noncomputable section

open Set Metric HeegaardFloer
open scoped Manifold ContDiff Real

namespace FloerAnalysis.Grid

open _root_.Grid (Diagram)
open Manifold3 (cliffordLowerSide cliffordUpperSide circleSet)

variable {n l : ℕ}

/-- A point of the plane of the picture is rolled to the torus point with the row as first and
the column as second grid coordinate. -/
theorem rollMap_eq_cliffordInclusion {v : EuclideanSpace ℝ (Fin 3)} (hv : v 2 = 0) :
    rollMap n v = cliffordInclusion (gridPoint n (v 1, v 0)) := by
  have h2 : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
    rw [Real.sqrt_div_self']
  have h3 : ∀ t : ℝ, ((Circle.exp t : Circle) : ℂ).re = Real.cos t := fun t => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have h4 : ∀ t : ℝ, ((Circle.exp t : Circle) : ℂ).im = Real.sin t := fun t => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  refine Subtype.ext ?_
  rw [coe_rollMap, gridPoint, coe_cliffordInclusion]
  ext i
  fin_cases i <;>
    simp [rollVec, hv, Manifold3.cliffordAngle_zero, gridAngle, -Circle.coe_exp, h3, h4,
      Real.cos_pi_div_four, Real.sin_pi_div_four, h2, div_mul_eq_mul_div, inv_mul_eq_div]

/-- The centre of the square of column `j` and row `r` of the picture is rolled to the centre of
the transposed square. -/
theorem rollMap_squareMid (j r : Fin n) :
    rollMap n (squareMid j r) = cliffordInclusion (squareCentre n r j) := by
  rw [rollMap_eq_cliffordInclusion (by simp [squareMid])]
  simp [squareMid, squareCentre]

/-- A point over the middle line of a column is on no horizontal circle. -/
theorem rollMap_notMem_lowerGridCircle {v : EuclideanSpace ℝ (Fin 3)} {j : Fin n}
    (hv : v 0 = ((j : ℕ) : ℝ) + 1 / 2) : rollMap n v ∉ circleSet (lowerGridCircle n) := by
  rw [circleSet_lowerGridCircle]
  rintro ⟨p, hp, hpv⟩
  have h : rollMap n v ∈ cliffordLowerSide ∩ cliffordUpperSide := by
    rw [← hpv, ← range_cliffordInclusion]
    exact mem_range_self p
  have h2 : v 2 = 0 := le_antisymm ((rollMap_mem_cliffordUpperSide n v).1 h.2)
    ((rollMap_mem_cliffordLowerSide n v).1 h.1)
  rw [rollMap_eq_cliffordInclusion h2] at hpv
  rw [isEmbedding_cliffordInclusion.injective hpv, mem_circleSet_horizontal] at hp
  obtain ⟨k, hk⟩ := hp
  exact gridAngle_ne_of_mem_Ioo (i := j) ⟨by linarith, by linarith⟩ hk

/-- A point over the middle line of a row is on no vertical circle. -/
theorem rollMap_notMem_upperGridCircle {v : EuclideanSpace ℝ (Fin 3)} {r : Fin n}
    (hv : v 1 = ((r : ℕ) : ℝ) + 1 / 2) : rollMap n v ∉ circleSet (upperGridCircle n) := by
  rw [circleSet_upperGridCircle]
  rintro ⟨p, hp, hpv⟩
  have h : rollMap n v ∈ cliffordLowerSide ∩ cliffordUpperSide := by
    rw [← hpv, ← range_cliffordInclusion]
    exact mem_range_self p
  have h2 : v 2 = 0 := le_antisymm ((rollMap_mem_cliffordUpperSide n v).1 h.2)
    ((rollMap_mem_cliffordLowerSide n v).1 h.1)
  rw [rollMap_eq_cliffordInclusion h2] at hpv
  rw [isEmbedding_cliffordInclusion.injective hpv, mem_circleSet_vertical] at hp
  obtain ⟨k, hk⟩ := hp
  exact gridAngle_ne_of_mem_Ioo (i := r) ⟨by linarith, by linarith⟩ hk

/-- The diagram with the two kinds of decorations exchanged. -/
theorem isPointedHeegaardDiagram_cliffordGrid_black (G : Diagram n) (hn : n ≠ 0) :
    Manifold3.IsPointedHeegaardDiagram 1 n cliffordLowerSide cliffordUpperSide
      (lowerGridCircle n) (upperGridCircle n)
      (fun i => cliffordInclusion (squareCentre n i (G.X i))) :=
  isPointedHeegaardDiagram_cliffordGrid ⟨G.X, G.O, fun i h => G.O_ne_X i h.symm⟩ hn

variable {G : Diagram n} {start : Fin l → Fin n}
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l}
  {L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}

/-- **The grid diagram is a diagram of the rolled link**: the transpose of a grid diagram, drawn
on the Clifford torus, is compatible with the rolled link of the grid diagram. -/
theorem isLinkDiagram_rolled (hn : n ≠ 0) (hL : G.IsGridLink L start)
    (hroll : ∀ k t, L' k t = rollMap n (L k t)) :
    Manifold3.IsLinkDiagram 1 n cliffordLowerSide cliffordUpperSide (lowerGridCircle n)
      (upperGridCircle n) (cliffordInclusion ∘ whitePoint G.transpose)
      (fun i => cliffordInclusion (squareCentre n i (G.transpose.X i))) L' := by
  refine ⟨⟨isPointedHeegaardDiagram_cliffordGrid _ hn,
    isPointedHeegaardDiagram_cliffordGrid_black _ hn⟩, fun i => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨⟨c, s, ε₁, hε₁, hs, hs'⟩, -⟩ := exists_rolled_crossing hL hroll (G.O.symm i)
    obtain ⟨-, d, t, ε₂, hε₂, ht, ht'⟩ := exists_rolled_crossing hL hroll (G.X.symm i)
    rw [Equiv.apply_symm_apply, rollMap_squareMid] at hs ht
    exact ⟨c, d, s, t, min ε₁ ε₂, lt_min hε₁ hε₂, hs, ht, fun u hu =>
      ⟨(hs' u ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩).1,
        (hs' u ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩).2,
        (ht' u ⟨hu.1, hu.2.trans_le (min_le_right _ _)⟩).1,
        (ht' u ⟨hu.1, hu.2.trans_le (min_le_right _ _)⟩).2⟩⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨i, rfl⟩ ⟨i', hi'⟩
    obtain ⟨rfl, h⟩ := squareCentre_inj (isEmbedding_cliffordInclusion.injective hi')
    exact G.transpose.O_ne_X i' h.symm
  · rw [carrier_inter_torus hL hroll]
    refine congrArg₂ (· ∪ ·) ?_ ?_
    · refine Eq.trans ?_ (G.O.surjective.range_comp (cliffordInclusion ∘ whitePoint G.transpose))
      refine congrArg range (funext fun j => ?_)
      have hj : G.transpose.O (G.O j) = j := G.O.symm_apply_apply j
      rw [rollMap_squareMid]
      simp [whitePoint, hj]
    · refine Eq.trans ?_ (G.X.surjective.range_comp
        fun i => cliffordInclusion (squareCentre n i (G.transpose.X i)))
      refine congrArg range (funext fun j => ?_)
      have hj : G.transpose.X (G.X j) = j := G.X.symm_apply_apply j
      rw [rollMap_squareMid]
      simp [hj]
  · obtain ⟨D, hemb, hmid, hdis, hup, hcar, hcov⟩ := exists_lowerDiscs hL hroll
    refine ⟨D, fun j => ⟨hemb j, ?_⟩, hdis, hup, hcar, hcov⟩
    rintro _ ⟨x, rfl⟩
    obtain ⟨h1, v, hv, hv0, -⟩ := hmid j x
    exact ⟨h1, hv ▸ rollMap_notMem_lowerGridCircle hv0⟩
  · obtain ⟨D, hemb, hmid, hdis, hlow, hcar, hcov⟩ := exists_upperDiscs hL hroll
    refine ⟨D, fun j => ⟨hemb j, ?_⟩, hdis, hlow, hcar, hcov⟩
    rintro _ ⟨x, rfl⟩
    obtain ⟨h1, v, hv, hv1, -⟩ := hmid j x
    exact ⟨h1, hv ▸ rollMap_notMem_upperGridCircle hv1⟩

/-- A diagram of a link with one component is a diagram of the knot. -/
theorem isKnotDiagram_of_isLinkDiagram {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] {g k : ℕ} {H₁ H₂ : Set M}
    {α β : Fin (g + k - 1) → Circle → M} {w z : Fin k → M} {K : Knot.Link I M 1}
    (h : Manifold3.IsLinkDiagram g k H₁ H₂ α β w z K) :
    Manifold3.IsKnotDiagram g k H₁ H₂ α β w z K where
  isPointed := h.isPointed
  crosses i := by
    obtain ⟨c, d, s, t, ε, hε, hs, ht, hu⟩ := h.crosses i
    obtain rfl := Subsingleton.elim c 0
    obtain rfl := Subsingleton.elim d 0
    exact ⟨s, t, ε, hε, hs, ht, hu⟩
  disjoint_basepoints := h.disjoint_basepoints
  carrier_inter := h.carrier_inter
  lower_arcs := h.lower_arcs
  upper_arcs := h.upper_arcs

/-- **The grid diagram is a diagram of the rolled knot.** -/
theorem isKnotDiagram_rolled {start : Fin 1 → Fin n}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hn : n ≠ 0)
    (hL : G.IsGridLink L start) (hroll : ∀ k t, L' k t = rollMap n (L k t)) :
    Manifold3.IsKnotDiagram 1 n cliffordLowerSide cliffordUpperSide (lowerGridCircle n)
      (upperGridCircle n) (cliffordInclusion ∘ whitePoint G.transpose)
      (fun i => cliffordInclusion (squareCentre n i (G.transpose.X i))) L' :=
  isKnotDiagram_of_isLinkDiagram (isLinkDiagram_rolled hn hL hroll)

end FloerAnalysis.Grid
