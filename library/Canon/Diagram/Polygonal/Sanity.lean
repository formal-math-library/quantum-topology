/-
Tests for the link diagram of a polygonal link.
-/
import Canon.Diagram.Polygonal
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.NextOnCircle
import Canon.Lemmas.Diagram.Polygon
import Canon.Lemmas.Diagram.PolygonAddLoop
import Canon.Lemmas.Diagram.PolygonComponents
import Canon.Lemmas.Diagram.PolygonExamples
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.PolygonFamilies
import Canon.Lemmas.Diagram.PolygonRegular
import Canon.Lemmas.Diagram.PolygonRelabel
import Canon.Lemmas.Diagram.PolygonSmooth
import Canon.Lemmas.Diagram.PolygonStrands
import Canon.Lemmas.Diagram.PolygonUnique
import Canon.Lemmas.Diagram.PolygonWitness
import Canon.Lemmas.Diagram.Realization.Main
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests: diagrams of polygonal links

Explicit polygons, with their shadows computed in `Canon/Lemmas/Diagram/PolygonWitness.lean`, are
matched with the standard codes of `Canon/Diagram/Witnesses/Standard.lean`:

* a flat triangle draws the trivial knot diagram, and not the diagram of two loops;
* a twisted quadrilateral draws the diagram of the unknot with one negative crossing, and neither
  its mirror image nor the trivial diagram;
* two linked triangles draw the standard diagram of the Hopf link;
* a hexagon draws the standard diagram of the left-handed trefoil, and not that of the
  right-handed trefoil.

General facts link the diagram with the link: the polygons form a polygonal link, the diagram has
one component for each polygon, the crossings are the double points of the projection, two edges
cross at most once, the diagrams without crossings are those of the links with injective
projection, the diagrams of a link are exactly the relabellings of one code, and the mirror image
of the link has the mirror diagram.

The links that have a diagram are those in regular position, and every polygonal link is brought
into regular position by moving its vertices as little as wanted.

The helpers that read the arcs of the diagram off the polygon are tested on their own: opposite
darts share their passage and leave it in opposite directions, and the next place on a circle is
the first one met.

Further tests link the diagram of a polygonal link with the diagrams of smooth links
(`Diagram.PD.IsDiagramOf`): the diagram of a polygonal link is a diagram of the smooth links that
round its corners.

The last tests go from codes to polygons: a flat triangle far from a link adds a loop to its
diagram, and every link diagram is the diagram of some polygonal link.
-/

namespace Diagram.Polygonal

open Diagram PolygonWitness PolygonExamples

open scoped Manifold

/-! ### The helpers: darts and places -/

/-- The two darts opposite to each other at a crossing lie on the same passage. -/
theorem dartPassage_opp {k n : ℕ} {m : Fin k → ℕ}
    (a b : Fin n → (Σ j : Fin k, Fin (m j + 1)) × ℝ) (c : Fin n) (i : ZMod 4) :
    dartPassage a b (c, i + 2) = dartPassage a b (c, i) :=
  dartPassage_add_two a b c i

/-- The two darts opposite to each other at a crossing leave it in opposite directions along
their common passage. -/
theorem dartDirection_opp {k n : ℕ} {m : Fin k → ℕ}
    (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3))
    (a b : Fin n → (Σ j : Fin k, Fin (m j + 1)) × ℝ) (ε : Fin n → ℤˣ) (c : Fin n) (i : ZMod 4) :
    dartDirection v a b ε (c, i + 2) = -dartDirection v a b ε (c, i) :=
  dartDirection_add_two v a b ε c i

/-- On a circle of length `3` with places `0`, `1`, `2`, the place after `0` upwards is `1`. -/
theorem isNextOnCircle_up_example : IsNextOnCircle {0, 1, 2} 3 1 0 1 := by
  refine isNextOnCircle_up (by norm_num) fun s hs => ?_
  rcases hs with rfl | rfl | rfl <;> norm_num

/-- On a circle of length `3` with places `0`, `1`, `2`, the place `2` does not come next after
`0` upwards: the place `1` lies in between. -/
theorem not_isNextOnCircle_up_example : ¬ IsNextOnCircle {0, 1, 2} 3 1 0 2 := by
  rintro ⟨z, hz, h⟩
  have hz' : (0 : ℝ) < 2 + z * 3 := by simpa using hz
  have hz0 : 0 ≤ z := by
    by_contra hc
    have : (z : ℝ) ≤ -1 := by exact_mod_cast (by omega : z ≤ -1)
    linarith
  have hz1 : (0 : ℝ) ≤ z := by exact_mod_cast hz0
  refine h 1 (by simp) 0 ⟨by norm_num, ?_⟩
  push_cast
  linarith

/-- On a circle of length `3` with places `0`, `1`, `2`, the place after `0` downwards is `2`, and
the place after `2` upwards is `0`: the circle closes up. -/
theorem isNextOnCircle_wrap_example :
    IsNextOnCircle {0, 1, 2} 3 (-1) 0 2 ∧ IsNextOnCircle {0, 1, 2} 3 1 2 0 := by
  constructor
  · refine isNextOnCircle_down_wrap (by norm_num) fun s hs => ?_
    rcases hs with rfl | rfl | rfl <;> norm_num
  · refine isNextOnCircle_up_wrap (by norm_num) fun s hs => ?_
    rcases hs with rfl | rfl | rfl <;> norm_num

/-- The next place is unique: two places that both come next after `x` in the same direction
differ by a multiple of the period. -/
theorem isNextOnCircle_unique {S : Set ℝ} {T : ℝ} {τ : ℤ} {x y y' : ℝ} (hτ : τ = 1 ∨ τ = -1)
    (hy : y ∈ S) (hy' : y' ∈ S) (h : IsNextOnCircle S T τ x y) (h' : IsNextOnCircle S T τ x y') :
    ∃ n : ℤ, y' = y + n * T :=
  NextOnCircle.unique hτ hy hy' h h'

/-! ### Examples: one polygon -/

/-- A flat triangle is a simple closed polygon, no two of whose points have the same shadow. -/
theorem triangle_shadow_injOn :
    Set.InjOn (fun p => polygonShadow (polygonPoint (single triangle) p))
      (Set.univ ×ˢ Set.Ico (0 : ℝ) 1) := by
  intro p hp q hq h
  rw [param_eta p, param_eta q]
  obtain ⟨h1, h2⟩ := triangle_shadow p.1.2 q.1.2 p.2 q.2 hp.2 hq.2 (congrArg Prod.fst h)
    (congrArg Prod.snd h)
  rw [h1, h2]

/-- Example: a flat triangle draws the trivial knot diagram, a single loop without crossings. -/
theorem triangle_unknot : Example.unknot.IsDiagramOfPolygons (single triangle) := by
  refine ⟨fun p hp q hq h => triangle_shadow_injOn hp hq (congrArg polygonShadow h),
    fun c => c.elim0, fun c => c.elim0, fun c => c.elim0, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (x | x) <;> exact x.elim0
  · intro c
    exact c.elim0
  · intro p hp q hq hne h
    exact absurd (triangle_shadow_injOn hp hq h) hne
  · rintro ⟨c, -⟩
    exact c.elim0
  · rfl

/-- A single triangle does not draw the diagram of two separate loops: the number of loops of the
diagram is the number of polygons without crossings. -/
theorem triangle_not_unlink : ¬ (Example.unlink 2).IsDiagramOfPolygons (single triangle) := by
  rintro ⟨-, a, b, ε, -, -, -, -, hl⟩
  have hcard : (Finset.univ.filter fun j : Fin 1 => ∀ c, (a c).1.1 ≠ j ∧ (b c).1.1 ≠ j).card ≤ 1 :=
    (Finset.card_le_univ _).trans (by simp)
  have h2 : (Example.unlink 2).loops = 2 := rfl
  omega

/-- Example: the twisted quadrilateral `(0,0,0)`, `(2,2,0)`, `(2,0,1)`, `(0,2,1)` draws the
diagram of the unknot with one negative crossing.  Its third edge passes over its first edge. -/
theorem skewQuad_kinkNeg : Example.kinkNeg.IsDiagramOfPolygons (single skewQuad) :=
  PolygonExamples.skewQuad_isDiagramOfPolygons

/-- The twisted quadrilateral does not draw the diagram with one positive crossing, which is the
diagram of its mirror image: the heights of the two passages and the counterclockwise order of the
four darts decide between the two diagrams. -/
theorem skewQuad_not_kink : ¬ Example.kink.IsDiagramOfPolygons (single skewQuad) := by
  unfold Example.kink
  rintro ⟨-, a, b, ε, hinj, hc, -, hd, -⟩
  have hab : a 0 ≠ b 0 := fun h =>
    Sum.inl_ne_inr (hinj (a₁ := Sum.inl 0) (a₂ := Sum.inr 0) h)
  obtain ⟨ha, hb, hsh, -, hover⟩ := hc 0
  rcases skewQuad_coincidence ⟨trivial, ha.1.le, ha.2⟩ ⟨trivial, hb.1.le, hb.2⟩ hab hsh with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h0 := (hd (0, 0)).2.1
    have e0 : Example.kinkEdge (0, 0) = (0, 1) := rfl
    have h8 : SignType.sign (8 : ℝ) = 1 := by simp
    dsimp only at h0
    rw [e0, dartDirection_one, dartDirection_zero, h1, h2,
      polygonTurn_swap (single skewQuad) ⟨0, (2 : Fin 4)⟩ ⟨0, (0 : Fin 4)⟩, skewQuad_turn, neg_neg,
      h8] at h0
    have hε := Units.ne_zero (ε 0)
    simp at h0
    omega
  · rw [h1, h2, skewQuad_height_over, skewQuad_height_under] at hover
    norm_num [PD.oddOver, PD.overOfOdd] at hover

/-- The twisted quadrilateral does not draw the trivial knot diagram: two of its points have the
same shadow, and a diagram has a crossing for every such pair. -/
theorem skewQuad_not_unknot : ¬ Example.unknot.IsDiagramOfPolygons (single skewQuad) := by
  rintro ⟨-, a, b, ε, -, -, hsh, -, -⟩
  obtain ⟨c, -⟩ := hsh (⟨0, (0 : Fin 4)⟩, 1 / 2) ⟨trivial, by norm_num, by norm_num⟩
    (⟨0, (2 : Fin 4)⟩, 1 / 2) ⟨trivial, by norm_num, by norm_num⟩ (by simp)
    (Prod.ext ((skewQuad_under 0).trans (skewQuad_over 0).symm)
      ((skewQuad_under 1).trans (skewQuad_over 1).symm))
  exact c.elim0

/-- Example: the mirror image `(0,0,0)`, `(2,2,0)`, `(2,0,-1)`, `(0,2,-1)` of the twisted
quadrilateral draws the diagram of the unknot with one positive crossing. -/
theorem mirrorQuad_kink : Example.kink.IsDiagramOfPolygons (single mirrorQuad) :=
  PolygonExamples.mirrorQuad_isDiagramOfPolygons

/-! ### Examples: several crossings -/

/-- Example: the triangles `(0,0,-2)`, `(1,0,0)`, `(0,1,0)` and `(2,0,-1)`, `(0,-2,1)`, `(-2,1,1)`
are linked, and draw the standard diagram of the Hopf link with two crossings. -/
theorem hopfPair_hopf : Example.hopf.IsDiagramOfPolygons hopfPair :=
  PolygonExamples.hopfPair_isDiagramOfPolygons

/-- Example: the hexagon `(1,1,2)`, `(-3,-3,-3)`, `(1,-3,0)`, `(-1,1,0)`, `(-2,-1,1)`, `(1,-1,-2)`
draws the standard diagram of the left-handed trefoil with three crossings. -/
theorem trefoilHexagon_trefoilLeft :
    Example.trefoilLeft.IsDiagramOfPolygons (single trefoilHexagon) :=
  PolygonExamples.trefoilHexagon_isDiagramOfPolygons

/-- The same hexagon does not draw the standard diagram of the right-handed trefoil: the diagram
of a polygon records its handedness. -/
theorem trefoilHexagon_not_trefoilRight :
    ¬ Example.trefoilRight.IsDiagramOfPolygons (single trefoilHexagon) :=
  PolygonExamples.trefoilHexagon_not_isDiagramOfPolygons

/-! ### The link and its diagram -/

section General

variable {k : ℕ} {m : Fin k → ℕ} {D : PD}
  {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}

/-- The vertex lists of a link with a diagram describe simple, pairwise disjoint closed polygons:
their union is a polygonal link with one component for each list. -/
theorem isPolygonalLink_of_isDiagramOfPolygons (h : D.IsDiagramOfPolygons v) :
    Knot.IsPolygonalLink (polygonCarrier v) k :=
  isPolygonalLink_polygonCarrier h.1

/-- The diagram of a polygonal link has as many components as the link has polygons: following
the arcs of the diagram straight across the crossings follows the polygons. -/
theorem numComponents_eq_of_isDiagramOfPolygons (h : D.IsDiagramOfPolygons v) :
    D.numComponentsB = k :=
  h.numComponents_eq

/-- The crossings of the diagram of a polygonal link are the double points of its projection: the
diagram has one crossing for each point of the plane that is the shadow of two points of the
link. -/
theorem numCrossings_eq_ncard_of_isDiagramOfPolygons (h : D.IsDiagramOfPolygons v) :
    D.numCrossings = Set.ncard {x : ℝ × ℝ | ∃ p ∈ Set.univ ×ˢ Set.Ico (0 : ℝ) 1,
      ∃ q ∈ Set.univ ×ˢ Set.Ico (0 : ℝ) 1, p ≠ q ∧ polygonShadow (polygonPoint v p) = x ∧
        polygonShadow (polygonPoint v q) = x} :=
  h.numCrossings_eq_ncard

/-- A polygonal link with `N` edges has a diagram with at most `N (N - 1) / 2` crossings: two
edges cross at most once. -/
theorem numCrossings_le_of_isDiagramOfPolygons (h : D.IsDiagramOfPolygons v) :
    D.numCrossings ≤ (Fintype.card (Σ j : Fin k, Fin (m j + 1))).choose 2 :=
  h.numCrossings_le

/-- The codes without crossings that are the diagram of a polygonal link: the projection of the
link is injective, and the code has one loop for each polygon. -/
theorem isDiagramOfPolygons_iff_of_numCrossings_eq_zero (h0 : D.numCrossings = 0) :
    D.IsDiagramOfPolygons v ↔ D.loops = k ∧
      Set.InjOn (fun p => polygonShadow (polygonPoint v p)) (Set.univ ×ˢ Set.Ico (0 : ℝ) 1) :=
  ⟨fun h => ⟨h.loops_eq h0, h.shadow_injOn h0⟩,
    fun h => PD.isDiagramOfPolygons_of_shadow_injOn h0 h.1 h.2⟩

/-- A diagram with a crossing has fewer loops than the link has polygons. -/
theorem loops_lt_of_isDiagramOfPolygons (h : D.IsDiagramOfPolygons v) (hc : 0 < D.numCrossings) :
    D.loops < k :=
  h.loops_lt hc

/-- The diagram of a polygonal link is unique up to relabelling: two codes that are both the
diagram of the same polygons differ by a bijection of the crossings and a rotation of the four
darts at each crossing.  So the numbering of the crossings, the choice of the first dart at each
crossing and the directions of the polygons do not matter. -/
theorem iso_of_isDiagramOfPolygons {D' : PD} (h : D.IsDiagramOfPolygons v)
    (h' : D'.IsDiagramOfPolygons v) : D.Iso D' :=
  h.iso h'

/-- Conversely every relabelling of a diagram of a polygonal link is a diagram of the same link:
the codes that are the diagram of a given link form one class of relabellings. -/
theorem isDiagramOfPolygons_iff_of_iso {D' : PD} (hiso : D.Iso D') :
    D.IsDiagramOfPolygons v ↔ D'.IsDiagramOfPolygons v :=
  ⟨fun h => h.of_iso hiso, fun h => h.of_iso hiso.symm⟩

/-- The reflection of space in the horizontal plane carries a link with diagram `D` to a link
with the mirror image of `D` as its diagram: all crossings are changed. -/
theorem mirror_of_isDiagramOfPolygons (h : D.IsDiagramOfPolygons v) :
    D.mirror.IsDiagramOfPolygons fun j i => Knot.mirrorMap (v j i) :=
  h.mirror

end General

/-- The diagrams of the twisted quadrilateral are exactly the relabellings of the diagram of the
unknot with one negative crossing. -/
theorem skewQuad_iff_iso_kinkNeg {D : PD} :
    D.IsDiagramOfPolygons (single skewQuad) ↔ D.Iso Example.kinkNeg :=
  ⟨fun h => h.iso skewQuad_kinkNeg, fun h => skewQuad_kinkNeg.of_iso h.symm⟩

/-- Example: the quadrilateral `(0,0,0)`, `(2,0,2)`, `(2,-1,0)`, `(0,-1,2)`, a quarter turn of the
twisted quadrilateral, has an injective projection and draws the trivial knot diagram. -/
theorem turnedQuad_unknot : Example.unknot.IsDiagramOfPolygons (single turnedQuad) :=
  isDiagramOfPolygons_turnedQuad rfl rfl

/-- Example: two flat triangles far apart draw the diagram of two separate loops. -/
theorem triangles_unlink :
    (Example.unlink 2).IsDiagramOfPolygons (m := fun _ : Fin 2 => 2) ![triangle, farTriangle] :=
  isDiagramOfPolygons_triangle_farTriangle rfl rfl

/-- The standard diagram of the Hopf link is not the diagram of a single polygon, whatever its
vertices: the two arcs that leave the first crossing along one strand end on one strand of the
second crossing. -/
theorem hopf_not_isDiagramOfPolygons_single {n : ℕ}
    (w : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) :
    ¬ Example.hopf.IsDiagramOfPolygons (single w) := fun h =>
  absurd (h.two_le_of_edge (c := (0 : Fin 2)) (c' := (1 : Fin 2))
    (show (0 : Fin 2) ≠ 1 by decide) (i := 3) rfl rfl) (by norm_num)

/-! ### Polygons without a diagram -/

/-- A polygon with a vertex above a point of one of its edges has no diagram: its vertical
projection is not regular. -/
theorem vertexOver_not_isDiagramOfPolygons (D : PD) :
    ¬ D.IsDiagramOfPolygons (single vertexOver) := by
  rintro ⟨-, a, b, ε, -, hc, hsh, -, -⟩
  obtain ⟨c, ⟨h, -⟩ | ⟨h, -⟩⟩ := hsh (⟨0, (3 : Fin 5)⟩, 0) ⟨trivial, by norm_num, by norm_num⟩
    (⟨0, (0 : Fin 5)⟩, 1 / 2) ⟨trivial, by norm_num, by norm_num⟩ (by simp)
    (Prod.ext ((vertexOver_passages 0).1.trans (vertexOver_passages 0).2.symm)
      ((vertexOver_passages 1).1.trans (vertexOver_passages 1).2.symm))
  · have := (hc c).1.1
    rw [← h] at this
    exact lt_irrefl _ this
  · have := (hc c).2.1.1
    rw [← h] at this
    exact lt_irrefl _ this

/-- A polygon with a vertical edge has no diagram. -/
theorem verticalEdge_not_isDiagramOfPolygons (D : PD) :
    ¬ D.IsDiagramOfPolygons (single verticalEdge) := by
  rintro ⟨-, a, b, ε, -, hc, hsh, -, -⟩
  obtain ⟨c, ⟨h, -⟩ | ⟨h, -⟩⟩ := hsh (⟨0, (0 : Fin 4)⟩, 0) ⟨trivial, by norm_num, by norm_num⟩
    (⟨0, (0 : Fin 4)⟩, 1 / 2) ⟨trivial, by norm_num, by norm_num⟩ (by simp)
    (Prod.ext ((verticalEdge_edge_zero 0 0).trans (verticalEdge_edge_zero (1 / 2) 0).symm)
      ((verticalEdge_edge_zero 0 1).trans (verticalEdge_edge_zero (1 / 2) 1).symm))
  · have := (hc c).1.1
    rw [← h] at this
    exact lt_irrefl _ this
  · have := (hc c).2.1.1
    rw [← h] at this
    exact lt_irrefl _ this

/-- A closed polygon that meets itself has no diagram: it is not a knot. -/
theorem flatBowTie_not_isDiagramOfPolygons (D : PD) :
    ¬ D.IsDiagramOfPolygons (single flatBowTie) := by
  rintro ⟨hinj, -⟩
  have hpt : polygonPoint (single flatBowTie) (⟨0, (0 : Fin 4)⟩, 1 / 2) =
      polygonPoint (single flatBowTie) (⟨0, (2 : Fin 4)⟩, 1 / 2) := flatBowTie_midpoints
  have h := hinj ⟨trivial, by norm_num, by norm_num⟩ ⟨trivial, by norm_num, by norm_num⟩ hpt
  have h2 : (0 : Fin 4) = 2 := congrArg (fun p : (Σ _ : Fin 1, Fin (3 + 1)) × ℝ => p.1.2) h
  exact absurd h2 (by decide)

/-- A polygon with a diagram has at least three vertices on each component. -/
theorem two_le_of_isDiagramOfPolygons {k : ℕ} {m : Fin k → ℕ} {D : PD}
    {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)} (h : D.IsDiagramOfPolygons v)
    (j : Fin k) : 2 ≤ m j := by
  by_contra hlt
  have hm : m j = 0 ∨ m j = 1 := by omega
  have key : ∃ i i' : Fin (m j + 1), ∃ s s' : ℝ, s ∈ Set.Ico (0 : ℝ) 1 ∧ s' ∈ Set.Ico (0 : ℝ) 1 ∧
      (i ≠ i' ∨ s ≠ s') ∧ polygonPoint v (⟨j, i⟩, s) = polygonPoint v (⟨j, i'⟩, s') := by
    rcases hm with hm | hm
    · refine ⟨0, 0, 0, 1 / 2, by norm_num, by norm_num, Or.inr (by norm_num), ?_⟩
      have h1 : (0 : Fin (m j + 1)) + 1 = 0 := by
        apply Fin.ext
        simp [hm]
      rw [polygonPoint_eq, polygonPoint_eq, h1]
      module
    · have h0 : ((0 : Fin (m j + 1)) + 1) + 1 = 0 := by
        apply Fin.ext
        simp [Fin.val_add, hm]
      have hne : (0 : Fin (m j + 1)) ≠ 0 + 1 := by
        intro hc
        have := congrArg Fin.val hc
        simp [hm] at this
      refine ⟨0, 0 + 1, 1 / 2, 1 / 2, by norm_num, by norm_num, Or.inl hne, ?_⟩
      rw [polygonPoint_eq, polygonPoint_eq, h0]
      module
  obtain ⟨i, i', s, s', hs, hs', hne, hpt⟩ := key
  obtain ⟨hinj, -⟩ := h
  have := hinj (x₁ := (⟨j, i⟩, s)) (x₂ := (⟨j, i'⟩, s')) ⟨trivial, hs⟩ ⟨trivial, hs'⟩ hpt
  simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at this
  rcases hne with hne | hne
  · exact hne this.1
  · exact hne this.2

/-! ### Regular position -/

section RegularPosition

variable {k : ℕ} {m : Fin k → ℕ} {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}

/-- Every regular projection gives a diagram: a family of closed polygons has a diagram exactly
when it is a link in regular position.  The polygons are simple and pairwise disjoint, only
finitely many points of the link share their shadow with another point, none of these points is a
vertex, and no three points have the same shadow. -/
theorem exists_isDiagramOfPolygons_iff_regularPosition :
    (∃ D : PD, D.IsDiagramOfPolygons v) ↔
      Set.InjOn (polygonPoint v) (Set.univ ×ˢ Set.Ico (0 : ℝ) 1) ∧
      {p ∈ (Set.univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Set.Ico (0 : ℝ) 1 |
        ∃ q ∈ (Set.univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Set.Ico (0 : ℝ) 1, p ≠ q ∧
          polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q)}.Finite ∧
      ∀ p ∈ (Set.univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Set.Ico (0 : ℝ) 1,
        ∀ q ∈ (Set.univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Set.Ico (0 : ℝ) 1, p ≠ q →
        polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q) →
          p.2 ≠ 0 ∧ ∀ q' ∈ (Set.univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Set.Ico (0 : ℝ) 1,
            polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q') →
              q' = p ∨ q' = q :=
  exists_isDiagramOfPolygons_iff

/-- Every polygonal link can be brought into regular position: its vertices can be moved by less
than any given distance, through an ambient isotopy of the link, so that the new polygonal link has
a diagram.  So a link with a vertex over or under another of its points has no diagram itself, but
there are links with a diagram, of the same type, as near to it as wanted. -/
theorem exists_isDiagramOfPolygons_near
    (hv : Set.InjOn (polygonPoint v) (Set.univ ×ˢ Set.Ico (0 : ℝ) 1)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (v' : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)) (D : PD),
      (∀ j i, ‖v' j i - v j i‖ < δ) ∧
        Knot.AmbientIsotopic (polygonCarrier v) (polygonCarrier v') ∧ D.IsDiagramOfPolygons v' :=
  exists_near_isDiagramOfPolygons hv hδ

end RegularPosition

/-! ### Polygonal links and smooth links -/

/-- The link diagram of a polygonal link is, suitably directed, a diagram in the sense of smooth
links of one smooth link `L`, and every smooth link near enough to the polygons, parameter by
parameter and in direction, is isotopic to `L`. -/
theorem exists_isDiagramOf_of_isDiagramOfPolygons {k : ℕ} {m : Fin k → ℕ} {D : PD}
    {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)} (h : D.IsDiagramOfPolygons v) :
    ∃ (o : D.Orientation)
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k),
      D.IsDiagramOf o L ∧ Knot.NearIso (fun j => polygonLoop (v j)) L :=
  h.exists_isDiagramOf_nearIso

/-- Such smooth links exist as near to the polygons as wanted: within every distance `ε` of the
paths around the polygons, and moving in their directions at every scale `ρ`. -/
theorem exists_isDiagramOf_isNear_of_isDiagramOfPolygons {k : ℕ} {m : Fin k → ℕ} {D : PD}
    {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)} (h : D.IsDiagramOfPolygons v)
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ (o : D.Orientation)
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k),
      D.IsDiagramOf o L ∧ Knot.IsNear (fun j => polygonLoop (v j)) ρ ε L :=
  h.exists_isDiagramOf hρ hε

/-! ### From codes to polygons -/

/-- A flat triangle to the right of a polygonal link adds a loop to its diagram: if all the
vertices of the link have first coordinate less than `R`, the link together with the triangle
`(R,0,0)`, `(R+1,0,0)`, `(R,1,0)` draws the same code with one more loop. -/
theorem consTriangle_of_isDiagramOfPolygons {k : ℕ} {m : Fin k → ℕ} {D : PD}
    {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)} (h : D.IsDiagramOfPolygons v)
    {R : ℝ} (hR : ∀ j i, v j i 0 < R) :
    ({ D with loops := D.loops + 1 } : PD).IsDiagramOfPolygons (consTriangle R v) :=
  h.consTriangle hR

/-- Any number of loops may be added to the diagram of a polygonal link: the new code is the
diagram of the link together with as many triangles far away. -/
theorem exists_add_loops_of_isDiagramOfPolygons {k : ℕ} {m : Fin k → ℕ} {D : PD}
    {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)} (h : D.IsDiagramOfPolygons v)
    (l : ℕ) :
    ∃ (k' : ℕ) (m' : Fin k' → ℕ)
      (v' : (j : Fin k') → Fin (m' j + 1) → EuclideanSpace ℝ (Fin 3)),
      ({ D with loops := D.loops + l } : PD).IsDiagramOfPolygons v' :=
  h.exists_add_loops l

/-- Every link diagram is the diagram of a polygonal link: each code, being planar, is drawn by
suitable closed polygons in space. -/
theorem exists_isDiagramOfPolygons (D : PD) :
    ∃ (k : ℕ) (m : Fin k → ℕ)
      (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)),
      D.IsDiagramOfPolygons v :=
  D.isPlanar.exists_isDiagramOfPolygons

end Diagram.Polygonal
