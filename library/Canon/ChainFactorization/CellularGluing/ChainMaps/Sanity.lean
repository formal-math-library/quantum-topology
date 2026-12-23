/-
Tests for the boundary and the composition of the chains of cells.
-/
import Canon.ChainFactorization.CellularChains.Sanity
import Canon.ChainFactorization.CellularGluing.ChainMaps
import Canon.ChainFactorization.CellularGluing.Sanity
import Canon.ChainFactorization.OpenClosedCategory

/-!
# Tests for boundary and composition of chains

The maps are determined by their values at surfaces, also at those with small discs at nodes.  The
boundary lowers the degree by one and squares to zero.  The composition adds degrees, is associative
with the thin cells as units, and the boundary is a derivation for it.

With two branes `false` and `true`, or four on the square:

* the boundary of an annulus with two open boundaries is the difference of its two nodal annuli, and
  is not zero; that of the square is the difference of its two diagonals, the triangle has none, and
  a marked point in the gap of an annulus becomes parallel to either neighbour;
* an annulus with one open boundary and a cap make the disc, with two they make `0`, and with a free
  boundary instead of the cap they make the two discs with a node;
* two half discs make the disc without marked points; two of these on different branes, of odd
  degree with coefficients in `det`, stand with the later one in front, and their composite changes
  its sign with the order and is not zero.

For all branes and surfaces: the boundaries of discs and annuli are the sums of the source, and
gluing along open boundaries puts a node at each, where the discs with one or two marked points
forget a point, glue two points to each other or change nothing.
-/

namespace Supplements.ChainMapsTests

open ChainFactorization CellList CellularGluingTests
open CellularGluing.Sanity (openObject quad triangles)

/-! ### Laws -/

section Laws

variable (K : Type) [Field K] [CharZero K] {B : Type} (d : ℤ) {α β γ δ : OpenClosedBoundary B}

/-- The boundary map has the boundary of each surface as its value, and is the only such linear
map. -/
theorem boundaryChain_unique (F : SurfaceChains K d α β →ₗ[K] SurfaceChains K d α β) :
    F = boundaryChain K d α β ↔
      ∀ l : CellList α β, l.IsNodal → F (chainClass K d l) = boundarySum K d l :=
  ⟨fun h _ hl => h ▸ boundaryChain_chainClass hl, fun h => surfaceChains_ext fun l hl =>
    (h l hl).trans (boundaryChain_chainClass hl).symm⟩

/-- The composition has the composite of two surfaces as its value, and is the only such bilinear
map. -/
theorem glueChain_unique
    (F : SurfaceChains K d α β →ₗ[K] SurfaceChains K d β γ →ₗ[K] SurfaceChains K d α γ) :
    F = glueChain K d α β γ ↔ ∀ (l : CellList α β) (r : CellList β γ), l.IsNodal → r.IsNodal →
      F (chainClass K d l) (chainClass K d r) = glueSum K d l r :=
  ⟨fun h _ _ hl hr => h ▸ glueChain_chainClass hl hr, fun h => surfaceChains_ext fun l hl =>
    surfaceChains_ext fun r hr => (h l r hl hr).trans (glueChain_chainClass hl hr).symm⟩

/-- The boundary squares to zero. -/
theorem boundaryChain_square (x : SurfaceChains K d α β) :
    boundaryChain K d α β (boundaryChain K d α β x) = 0 :=
  boundaryChain_boundaryChain x

/-- The boundary lowers the degree by one and the composition adds the degrees. -/
theorem degrees {p q : ℤ} {x : SurfaceChains K d α β} {y : SurfaceChains K d β γ}
    (hx : x ∈ chainsOfDegree K d α β p) (hy : y ∈ chainsOfDegree K d β γ q) :
    boundaryChain K d α β x ∈ chainsOfDegree K d α β (p - 1) ∧
      glueChain K d α β γ x y ∈ chainsOfDegree K d α γ (p + q) :=
  ⟨boundaryChain_mem hx, glueChain_mem hx hy⟩

/-- The Leibniz rule: the later factor stands in front, so the boundary of the earlier one gets the
sign of the degree of the later one. -/
theorem boundaryChain_composite (x : SurfaceChains K d α β) {q : ℤ} {y : SurfaceChains K d β γ}
    (hy : y ∈ chainsOfDegree K d β γ q) :
    boundaryChain K d α γ (glueChain K d α β γ x y) =
      glueChain K d α β γ x (boundaryChain K d β γ y) +
        ((q.negOnePow : ℤ) : K) • glueChain K d α β γ (boundaryChain K d α β x) y :=
  boundaryChain_glueChain x hy

/-- Composition is associative. -/
theorem glueChain_associative (x : SurfaceChains K d α β) (y : SurfaceChains K d β γ)
    (z : SurfaceChains K d γ δ) :
    glueChain K d α γ δ (glueChain K d α β γ x y) z =
      glueChain K d α β δ x (glueChain K d β γ δ y z) :=
  glueChain_assoc x y z

/-- The thin strips and annuli are units on both sides. -/
theorem glueChain_units (x : SurfaceChains K d α β) :
    glueChain K d α α β (chainClass K d (relabelling α α (Equiv.refl _) (Equiv.refl _))) x = x ∧
      glueChain K d α β β x
        (chainClass K d (relabelling β β (Equiv.refl _) (Equiv.refl _))) = x :=
  ⟨surfaceId_comp x, glueChain_id x⟩

end Laws

/-! ### Boundaries -/

section Boundary

variable (K : Type) [Field K] [CharZero K] (d : ℤ)

/-- The boundary of the annulus with two open boundaries is the difference of the annuli with one
node, where the two boundaries meet in either cyclic order. -/
theorem boundaryChain_annulusTwo :
    boundaryChain K d loops circle (chainClass K d annulusTwo) =
      chainClass K d (annulusFace false (2, some true) (3, some false)) -
        chainClass K d (annulusFace true (3, some false) (2, some true)) :=
  (boundaryChain_chainClass (isNodal_of_fits _ (by decide))).trans ((boundaryTerms_annulus d).2 K)

/-- This boundary is not zero. -/
theorem boundaryChain_annulusTwo_ne_zero :
    boundaryChain K 0 loops circle (chainClass K 0 annulusTwo) ≠ 0 := fun h =>
  CellularChainsTests.boundarySum_annulusTwo_ne_zero K
    ((boundaryChain_chainClass (isNodal_of_fits _ (by decide))).symm.trans h)

/-- A marked point in the gap between two open boundaries of an annulus becomes parallel to either
of them, or the two meet while it stays in the gap. -/
theorem boundaryChain_annulusGap :
    boundaryChain K 0 loops circle (chainClass K 0 annulusGap) =
      -chainClass K 0 ([.annulus 0 [(4, some false), (0, some false)],
          .disc [(2, some true), (3, some false), (1, some false)], .edge 0 1,
          .disc [(5, some false)], .edge 4 5, .openIn 0 2, .openIn 1 3] : CellList loops circle) +
        (chainClass K 0 ([.annulus 0 [(0, some false), (2, some true)],
          .openIn 0 2, .openIn 1 0] : CellList loops circle) +
        chainClass K 0 annulusTwo) :=
  (boundaryChain_chainClass isNodal_annulusGap).trans (boundarySum_annulusGap K).2

/-- The boundary of the square is the difference of its two diagonals, the new node lying between
the branes that it separates. -/
theorem boundaryChain_quad :
    boundaryChain K d (openObject ![3, 0, 1, 2] ![0, 1, 2, 3]) (openObject ![] ![])
        (chainClass K d quad) =
      chainClass K d (triangles [(2, some 0), (3, some 1), (0, some 3)]
          [(4, some 2), (5, some 3), (1, some 1)]) -
        chainClass K d (triangles [(2, some 0), (0, some 2), (5, some 3)]
          [(3, some 1), (4, some 2), (1, some 0)]) :=
  (boundaryChain_chainClass (isNodal_of_fits _ (by decide))).trans
    ((CellularGluing.Sanity.boundary_quad_signs d).2 K)

/-- The disc with three open boundaries is a cycle. -/
theorem boundaryChain_triangle :
    boundaryChain K d (points 3) nothing (chainClass K d (polygon 3)) = 0 :=
  (boundaryChain_chainClass (isNodal_of_fits _ (by decide))).trans ((boundaryTerms_triangle d).2 K)

end Boundary

/-! ### Composites -/

section Composition

variable (K : Type) [Field K] [CharZero K]

/-- An annulus with one open boundary followed by a cap is the disc, with two it is `0`. -/
theorem glueChain_cap :
    glueChain K 1 loop circle nothing (chainClass K 1 annulusOne) (chainClass K 1 cap) =
        chainClass K 1 ([.disc [(0, some true)], .openIn 0 0] : CellList loop nothing) ∧
      glueChain K 1 loops circle nothing (chainClass K 1 annulusTwo) (chainClass K 1 cap) = 0 :=
  ⟨(glueChain_chainClass (isNodal_of_fits _ (by decide)) (isNodal_of_fits _ (by decide))).trans
    (glueTerms_annulus_cap.2 K),
  (glueChain_chainClass (isNodal_of_fits _ (by decide)) (isNodal_of_fits _ (by decide))).trans
    ((glueTerms_annulus_cap_eq_nil 1).2 K)⟩

/-- An annulus with two open boundaries followed by the annulus with a free boundary: the second
open boundary stands before or after the node. -/
theorem glueChain_rim :
    glueChain K 1 loops circle nothing (chainClass K 1 annulusTwo) (chainClass K 1 rim) =
      chainClass K 1 ([.disc [(0, some true), (3, some true), (5, some true), (2, some false)],
          .edge 3 5, .openIn 0 0, .openIn 1 2] : CellList loops nothing) +
        chainClass K 1 ([.disc [(0, some true), (2, some false), (3, some true), (5, some false)],
          .edge 3 5, .openIn 0 0, .openIn 1 2] : CellList loops nothing) :=
  (glueChain_chainClass (isNodal_of_fits _ (by decide)) (isNodal_of_fits _ (by decide))).trans
    (glueTerms_annulus_rim.2 K)

/-- Two discs with one open boundary each, glued there, are the disc without marked points. -/
theorem glueChain_two_discs (d : ℤ) :
    glueChain K d nothing loop nothing
        (chainClass K d ([.disc [(0, some true)], .openOut 0 0] : CellList nothing loop))
        (chainClass K d ([.disc [(0, some true)], .openIn 0 0] : CellList loop nothing)) =
      chainClass K d ([.freeDisc true] : CellList nothing nothing) :=
  (glueChain_chainClass (isNodal_of_fits _ (by decide)) (isNodal_of_fits _ (by decide))).trans
    (glueSum_two_discs K d)

end Composition

/-! ### The formulas of the source -/

section Formulas

open Supplements.CellularGluingTests Finset

variable (K : Type) [Field K] [CharZero K] {B : Type} (d : ℤ) {α β γ : OpenClosedBoundary B}

/-- The boundary of a disc: the sum of `± D(λ_j, …, λ_i) ∗ D(λ_i, …, λ_j)`. -/
theorem boundaryChain_disc {w : List (ℕ × Option B)} {l : CellList α β}
    (h : IsNodal (.disc w :: l)) (hl : ∀ x ∈ l, x.word = []) :
    boundaryChain K d α β (chainClass K d (.disc w :: l)) =
      ∑ i ∈ range w.length, ∑ j ∈ Ico (i + 2) w.length with (i, j) ≠ (0, w.length - 1),
        (((i + 1 + (j - i) * (w.length - j + d) : ℤ).negOnePow : ℤ) : K) •
          chainClass K d (discFace (up w) (l.map (CellItem.mapSlots (· + 2))) i j) :=
  (boundaryChain_chainClass h).trans (boundarySum_disc K d w hl)

/-- The boundary (6.3.1) of an annulus. -/
theorem boundaryChain_annulus {c : Fin β.numClosed} {w : List (ℕ × Option B)} {l : CellList α β}
    (h : IsNodal (.annulus c w :: l)) (hl : ∀ x ∈ l, x.word = []) :
    boundaryChain K d α β (chainClass K d (.annulus c w :: l)) =
      (∑ i ∈ range w.length, ∑ j ∈ Ico (i + 2) w.length,
        (((i + 1 + (j - i) * (w.length - j) : ℤ).negOnePow : ℤ) : K) •
          chainClass K d (annulusFace₁ c (up w) (l.map (CellItem.mapSlots (· + 2))) i j)) +
      ∑ j ∈ range w.length, ∑ i ∈ Ico j w.length with (j, i) ≠ (0, w.length - 1),
        ((((j + 1) * (w.length - j) + w.length - 1 - i : ℤ).negOnePow : ℤ) : K) •
          chainClass K d (annulusFace₂ c (up w) (l.map (CellItem.mapSlots (· + 2))) j i) :=
  (boundaryChain_chainClass h).trans (boundarySum_annulus K d c w hl)

/-- The boundary respects the filtration by the number of slots on annuli. -/
theorem boundaryChain_annulus_mem {c : Fin β.numClosed} {w : List (ℕ × Option B)}
    {l : CellList α β} (h : IsNodal (.annulus c w :: l)) (hl : ∀ x ∈ l, x.word = []) :
    boundaryChain K d α β (chainClass K d (.annulus c w :: l)) ∈
      Submodule.span K {x | ∃ t : CellList α β, x = chainClass K d t ∧
        ∀ c' w', .annulus c' w' ∈ t → w'.length < w.length} := by
  rw [boundaryChain_chainClass h]
  exact boundarySum_annulus_mem K d c w hl

/-- Along open boundaries, as in the source, the composite of two surfaces is the surface with a
node at each of them. -/
theorem glueChain_open (hβ : β.numClosed = 0) {l : CellList α β} {r : CellList β γ}
    (hl : l.IsNodal) (hr : r.IsNodal) :
    glueChain K d α β γ (chainClass K d l) (chainClass K d r) = chainClass K d (joined l r) :=
  (glueChain_chainClass hl hr).trans (glueSum_open K d hβ l r)

/-- The disc with two outgoing points glues the incoming points of a surface to each other. -/
theorem glueChain_discOut₂ (a b : B) (x y : ℕ)
    (l : List (CellItem B (Fin γ.numClosed) Empty Empty (Fin γ.numOpen)))
    (h : IsNodal (.openIn 0 x :: .openIn 1 y :: itemsOut l : CellList (intervals₂ a b) γ)) :
    glueChain K d noBoundary (intervals₂ a b) γ (chainClass K d (discOut₂ a b))
        (chainClass K d (.openIn 0 x :: .openIn 1 y :: itemsOut l)) =
      chainClass K d (itemsOut l ++ [.edge y x]) :=
  (glueChain_chainClass (isNodal_discs₂ a b).1 h).trans (glueSum_discOut₂ K d a b x y l h)

/-- So does the disc with two incoming points with the outgoing points of a surface. -/
theorem glueChain_discIn₂ (a b : B) (x y : ℕ)
    (l : List (CellItem B Empty (Fin α.numClosed) (Fin α.numOpen) Empty))
    (h : IsNodal (.openOut 0 x :: .openOut 1 y :: itemsIn l : CellList α (intervals₂ a b))) :
    glueChain K d α (intervals₂ a b) noBoundary
        (chainClass K d (.openOut 0 x :: .openOut 1 y :: itemsIn l))
        (chainClass K d (discIn₂ a b)) =
      chainClass K d (.edge y x :: itemsIn l) :=
  (glueChain_chainClass h (isNodal_discs₂ a b).2).trans (glueSum_discIn₂ K d a b x y l h)

/-- Glued at one point, as in figure 8, these two discs make the disc with an incoming and an
outgoing point. -/
theorem glueChain_discs (a b : B) :
    glueChain K d (interval a b) (intervals₃ a b) (interval a b) (chainClass K d (discsOut a b))
        (chainClass K d (discsIn a b)) = chainClass K d (discInOut a b) :=
  (glueChain_chainClass (isNodal_discs a b).1 (isNodal_discs a b).2).trans (glueSum_discs K d a b)

/-- That disc is the identity. -/
theorem glueChain_discInOut (a b : B) (x : SurfaceChains K d (interval a b) γ)
    (y : SurfaceChains K d α (interval a b)) :
    glueChain K d (interval a b) (interval a b) γ (chainClass K d (discInOut a b)) x = x ∧
      glueChain K d α (interval a b) (interval a b) y (chainClass K d (discInOut a b)) = y :=
  ⟨surfaceId_comp x, glueChain_id y⟩

/-- The disc with one outgoing point forgets a point of a triangle. -/
theorem glueChain_discOut (a : B) (x y : ℕ) (p : ℕ × Option B)
    (l : List (CellItem B (Fin γ.numClosed) Empty Empty (Fin γ.numOpen)))
    (h : IsNodal (.openIn 0 x :: .disc [(x, some a), p, (y, some a)] :: itemsOut l :
      CellList (interval a a) γ)) :
    glueChain K d noBoundary (interval a a) γ (chainClass K d (discOut a)) (chainClass K d
        (.openIn 0 x :: .disc [(x, some a), p, (y, some a)] :: itemsOut l)) =
      chainClass K d (.disc [p, (y, some a)] :: itemsOut l) :=
  (glueChain_chainClass (isNodal_discOut a) h).trans (glueSum_discOut K d a x y p l h)

/-- On a disc with more points, and on a point of an annulus other than the first, it gives
`0`. -/
theorem glueChain_discOut_eq_zero (a : B) (x : ℕ) (w : List (ℕ × Option B))
    (l : List (CellItem B (Fin γ.numClosed) Empty Empty (Fin γ.numOpen))) :
    (4 ≤ w.length → x ∈ w.map Prod.fst →
      glueChain K d noBoundary (interval a a) γ (chainClass K d (discOut a))
        (chainClass K d (.openIn 0 x :: .disc w :: itemsOut l)) = 0) ∧
    ∀ c, x ∈ w.tail.map Prod.fst →
      glueChain K d noBoundary (interval a a) γ (chainClass K d (discOut a))
        (chainClass K d (.openIn 0 x :: .annulus c w :: itemsOut l)) = 0 := by
  have h {r : CellList (interval a a) γ} (h0 : glueSum K d (discOut a) r = 0) :
      glueChain K d noBoundary (interval a a) γ (chainClass K d (discOut a)) (chainClass K d r) =
        0 := by
    by_cases hr : r.IsNodal
    · exact (glueChain_chainClass (isNodal_discOut a) hr).trans h0
    · rw [chainClass_eq_zero hr, map_zero]
  exact ⟨fun hw hx => h ((glueSum_discOut_eq_zero K d a x w l).1 hw hx),
    fun c hx => h ((glueSum_discOut_eq_zero K d a x w l).2 c hx)⟩

end Formulas

/-! ### The order of discs -/

/-- The sign of the order of two discs without marked points on different branes, `0` on other
surfaces. -/
def discOrder : CellList nothing nothing → ℚ
  | [.freeDisc true, .freeDisc false] => 1
  | [.freeDisc false, .freeDisc true] => -1
  | _ => 0

theorem discOrder_eq_zero {l : CellList nothing nothing} {x} (hx : x ∈ l)
    (h : ∀ b, x ≠ .freeDisc b) : discOrder l = 0 := by
  unfold discOrder
  split <;> simp_all

/-- For `d = 1` it changes with the orientation by its sign. -/
theorem discOrder_relation (m c : ℤ) (l l' : SurfaceCell 1 nothing nothing m)
    (hr : CellRelation 1 l.1 c l'.1) : discOrder l.1 = (c : ℚ) • discOrder l'.1 := by
  obtain ⟨f, rfl, h⟩ | ⟨pre, post, x, y, hl, rfl, h⟩ | ⟨pre, post, q, t, hl, -, h⟩ |
    ⟨pre, post, a, b, hl, -, h⟩ := relation_of_isSurface l.2.1 hr
  · by_cases hx : ∃ x ∈ l.1, ∀ b, x ≠ .freeDisc b
    · obtain ⟨x, hx, hb⟩ := hx
      rw [discOrder_eq_zero hx hb, h, discOrder_eq_zero (List.mem_map_of_mem hx), smul_zero]
      intro b
      cases x <;> simp_all [CellItem.mapSlots]
    · rw [h, List.map_congr_left (g := id), List.map_id, Int.cast_one, one_smul]
      intro x hx'
      cases x <;> first | rfl | exact absurd ⟨_, hx', by simp⟩ hx
  · rw [hl, h]
    rcases pre with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rcases post with _ | ⟨_, _⟩
    · rcases x with b | _ | _ | _ | _ | _ | _ <;> rcases y with b' | _ | _ | _ | _ | _ | _
      · cases b <;> cases b' <;>
          simp [discOrder, CellItem.degree, CellItem.cellDim, CellItem.detCount]
      all_goals simp [discOrder]
    all_goals simp [discOrder]
  · rw [discOrder_eq_zero (l := l.1) (x := .disc (q :: t)) (by simp [hl]) (by simp),
      discOrder_eq_zero (l := l'.1) (x := .disc (t ++ [q])) (by simp [h]) (by simp), smul_zero]
  · rw [discOrder_eq_zero (l := l.1) (x := .edge a b) (by simp [hl]) (by simp),
      discOrder_eq_zero (l := l'.1) (x := .edge b a) (by simp [h]) (by simp), smul_zero]

/-- With coefficients in `det` discs without marked points have odd degree.  In a composite the
later disc stands in front; with different branes the composite is not zero and changes its sign
with the order. -/
theorem glueChain_free_discs :
    glueChain ℚ 1 nothing nothing nothing
        (chainClass ℚ 1 ([.freeDisc false] : CellList nothing nothing))
        (chainClass ℚ 1 ([.freeDisc true] : CellList nothing nothing)) =
      chainClass ℚ 1 ([.freeDisc true, .freeDisc false] : CellList nothing nothing) ∧
    glueChain ℚ 1 nothing nothing nothing
        (chainClass ℚ 1 ([.freeDisc true] : CellList nothing nothing))
        (chainClass ℚ 1 ([.freeDisc false] : CellList nothing nothing)) =
      -chainClass ℚ 1 ([.freeDisc true, .freeDisc false] : CellList nothing nothing) ∧
    chainClass ℚ 1 ([.freeDisc true, .freeDisc false] : CellList nothing nothing) ≠ 0 := by
  have hn (b c : Bool) : CellList.IsNodal ([.freeDisc b, .freeDisc c] : CellList nothing nothing) :=
    isNodal_of_fits _ (by cases b <;> cases c <;> decide)
  have h (b c : Bool) : glueChain ℚ 1 nothing nothing nothing
      (chainClass ℚ 1 ([.freeDisc b] : CellList nothing nothing))
      (chainClass ℚ 1 ([.freeDisc c] : CellList nothing nothing)) =
      chainClass ℚ 1 ([.freeDisc c, .freeDisc b] : CellList nothing nothing) := by
    rw [glueChain_chainClass (isNodal_of_fits _ (by cases b <;> decide))
      (isNodal_of_fits _ (by cases c <;> decide)), glueSum,
      show glueTerms 1 ([.freeDisc b] : CellList nothing nothing)
        ([.freeDisc c] : CellList nothing nothing) = [(0, [.freeDisc c, .freeDisc b])] from rfl]
    simp [signedSum]
  refine ⟨h _ _, (h _ _).trans ?_, fun h0 => ?_⟩
  · obtain ⟨e, -⟩ := chainClass_step (K := ℚ) (hn false true) (CellRelation.exchange (d := 1)
      (α := nothing) (β := nothing) [] [] (.freeDisc false) (.freeDisc true))
    refine e.trans ?_
    simp [CellItem.degree, CellItem.cellDim, CellItem.detCount]
  · have h1 := restrictSurfaces_symm_chainClass (K := ℚ)
      (f := ⟨fun _ l => discOrder l.1, discOrder_relation⟩)
      ((hn true false).isSurface (by simp [IsStable]))
    rw [h0, map_zero] at h1
    simp [discOrder] at h1

end Supplements.ChainMapsTests
