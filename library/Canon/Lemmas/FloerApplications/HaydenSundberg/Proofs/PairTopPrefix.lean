/-
The moves that subdivide the polygons after the neck bands.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.PairTopRun
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.PairTopSubdivision
import Canon.Lemmas.FloerApplications.HaydenSundberg.SplitRun

/-!
# The class of the subdivided polygons

The further vertices of `pairTopSubdivided` lie inside edges of the polygons after the bands
and are put in one at a time.  So the subdivided polygons are embedded in the slab, and a link
rounded there by them is rounded there by the polygons after the bands, from which the moves to
the parallels of the cores start.

## Main results

* `FarFloer.HaydenSundberg.embedded_pairTopSubdivided`;
* `FarFloer.HaydenSundberg.IsRoundedWithin.pairTop_of_subdivided`.
-/

open Knot Knot.PolygonChain Set
open scoped Manifold

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Part 1 of the moves that put the further vertices in. -/
def pairTopSubdivisionSteps1 : List Step := [
  .insert 0 0 (62000000, 646000000, 0), .insert 0 2 (71000000, 644000000, 0),
  .insert 0 2 (80000000, 601000000, 100000), .insert 0 2 (90000000, 550000000, 200000),
  .insert 0 2 (100000000, 540000000, 200000), .insert 0 2 (110000000, 530000000, 200000),
  .insert 0 2 (120000000, 520000000, 200000), .insert 0 2 (130000000, 510000000, 200000),
  .insert 0 2 (140000000, 500000000, 0), .insert 0 2 (130000000, 490000000, -200000),
  .insert 0 2 (120000000, 480000000, 0), .insert 0 2 (130000000, 470000000, 200000),
  .insert 0 2 (140000000, 460000000, 0), .insert 0 2 (130000000, 450000000, -200000),
  .insert 0 2 (120000000, 360000000, 0), .insert 0 2 (110000000, 270000000, 200000),
  .insert 0 2 (100000000, 250000000, 200000), .insert 0 2 (90000000, 230000000, 200000),
  .insert 0 2 (80000000, 207000000, 100000), .insert 0 2 (60000000, 187000000, 0),
  .insert 0 2 (40000000, 177000000, 0), .insert 0 2 (20000000, 167000000, 0),
  .insert 0 2 (0, 89000000, 0), .insert 0 2 (10000000, 16000000, 0),
  .insert 0 2 (20000000, 19000000, 0), .insert 0 2 (40000000, 27000000, 0),
  .insert 0 2 (60000000, 37000000, 0), .insert 0 2 (80000000, 47000000, 0),
  .insert 0 2 (100000000, 57000000, 0), .insert 0 2 (120000000, 67000000, 0),
  .insert 0 2 (140000000, 77000000, 0), .insert 0 2 (160000000, 87000000, 0),
  .insert 0 2 (180000000, 97000000, 0), .insert 0 2 (200000000, 107000000, 0),
  .insert 0 2 (220000000, 137000000, 0), .insert 0 2 (240000000, 167000000, 0),
  .insert 0 2 (260000000, 177000000, 0), .insert 0 2 (280000000, 187000000, 0),
  .insert 0 2 (300000000, 400000000, 0), .insert 0 2 (280000000, 613000000, 0),
  .insert 0 2 (260000000, 623000000, 0), .insert 0 2 (240000000, 633000000, 0),
  .insert 0 2 (220000000, 683000000, 0), .insert 0 2 (200000000, 733000000, 0),
  .insert 0 2 (180000000, 743000000, 0), .insert 0 2 (160000000, 753000000, 0),
  .insert 0 2 (140000000, 763000000, 0), .insert 0 2 (120000000, 773000000, 0),
  .insert 0 2 (100000000, 783000000, 0), .insert 0 2 (80000000, 793000000, 0),
  .insert 0 2 (60000000, 803000000, 0), .insert 0 2 (40000000, 813000000, 0),
  .insert 0 2 (20000000, 821000000, 0), .insert 0 2 (10000000, 824000000, 0),
  .insert 0 2 (0, 768000000, 0), .insert 0 2 (17500000, 712000000, 0),
  .insert 0 2 (35000000, 711000000, 0), .insert 0 1 (35000000, 710000000, 0),
  .insert 0 1 (35000000, 709000000, 0), .insert 0 3 (0, 442000000, 0),
  .insert 0 2 (10000000, 176000000, 0), .insert 0 2 (20000000, 179000000, 0),
  .insert 0 2 (40000000, 187000000, 0), .insert 0 2 (60000000, 237000000, 100000),
  .insert 0 2 (70000000, 290000000, 200000), .insert 0 2 (80000000, 310000000, 200000),
  .insert 0 2 (90000000, 330000000, 200000), .insert 0 2 (100000000, 370000000, 0),
  .insert 0 2 (90000000, 410000000, -200000), .insert 0 2 (80000000, 420000000, -200000),
  .insert 0 2 (70000000, 430000000, -200000), .insert 0 2 (60000000, 543500000, -100000),
  .insert 0 2 (63000000, 649000000, 0), .insert 0 2 (66000000, 650500000, 0),
  .insert 0 2 (69500000, 652000000, 0), .insert 0 2 (75000000, 651000000, 0),
  .insert 0 1 (75000000, 650000000, 0), .insert 0 1 (75000000, 649000000, 0),
  .insert 1 0 (92000000, 654000000, 0), .insert 1 2 (76000000, 656000000, 0),
  .insert 1 2 (60000000, 680000000, 0), .insert 1 2 (55200000, 704000000, 0),
  .insert 1 2 (50400000, 707000000, 0), .insert 1 1 (50400000, 710000000, 0),
  .insert 1 1 (50400000, 713000000, 0), .insert 1 3 (60000000, 740000000, 0),
  .insert 1 2 (70000000, 764000000, 0), .insert 1 2 (80000000, 761000000, 0),
  .insert 1 2 (100000000, 753000000, 0), .insert 1 2 (120000000, 743000000, 0),
  .insert 1 2 (140000000, 733000000, 0), .insert 1 2 (160000000, 683000000, 0),
  .insert 1 2 (180000000, 633000000, 0), .insert 1 2 (200000000, 623000000, 0),
  .insert 1 2 (220000000, 613000000, 0), .insert 1 2 (240000000, 400000000, 0),
  .insert 1 2 (220000000, 187000000, 0), .insert 1 2 (200000000, 177000000, 0),
  .insert 1 2 (180000000, 167000000, 0), .insert 1 2 (160000000, 137000000, 0),
  .insert 1 2 (140000000, 107000000, 0), .insert 1 2 (120000000, 97000000, 0),
  .insert 1 2 (100000000, 87000000, 0), .insert 1 2 (80000000, 79000000, 0),
  .insert 1 2 (70000000, 76000000, 0), .insert 1 2 (60000000, 119000000, 0),
  .insert 1 2 (80000000, 167000000, 0), .insert 1 2 (100000000, 177000000, 0),
  .insert 1 2 (120000000, 187000000, 0), .insert 1 2 (140000000, 217000000, -100000),
  .insert 1 2 (130000000, 250000000, -200000), .insert 1 2 (120000000, 260000000, -200000),
  .insert 1 2 (110000000, 270000000, -200000), .insert 1 2 (100000000, 300000000, -200000),
  .insert 1 2 (90000000, 330000000, -200000), .insert 1 2 (80000000, 340000000, -200000),
  .insert 1 2 (70000000, 350000000, -200000), .insert 1 2 (60000000, 360000000, 0),
  .insert 1 2 (70000000, 370000000, 200000), .insert 1 2 (80000000, 390000000, 200000),
  .insert 1 2 (90000000, 410000000, 200000), .insert 1 2 (100000000, 470000000, 0),
  .insert 1 2 (110000000, 530000000, -200000), .insert 1 2 (120000000, 550000000, -200000),
  .insert 1 2 (130000000, 570000000, -200000), .insert 1 2 (140000000, 591000000, -100000),
  .insert 1 2 (150000000, 604000000, 0), .insert 1 2 (160000000, 398000000, 0),
  .insert 1 2 (140000000, 187000000, 0), .insert 1 2 (120000000, 177000000, 0),
  .insert 1 2 (100000000, 167000000, 0), .insert 1 2 (80000000, 129000000, 0),
  .insert 1 2 (90000000, 96000000, 0), .insert 1 2 (100000000, 99000000, 0),
  .insert 1 2 (120000000, 107000000, 0), .insert 1 2 (140000000, 137000000, 0),
  .insert 1 2 (160000000, 167000000, 0), .insert 1 2 (180000000, 177000000, 0),
  .insert 1 2 (200000000, 187000000, 0), .insert 1 2 (220000000, 400000000, 0),
  .insert 1 2 (200000000, 613000000, 0), .insert 1 2 (180000000, 623000000, 0),
  .insert 1 2 (160000000, 633000000, 0), .insert 1 2 (140000000, 683000000, 0),
  .insert 1 2 (120000000, 733000000, 0), .insert 1 2 (100000000, 741000000, 0),
  .insert 1 2 (90000000, 744000000, 0), .insert 1 2 (80000000, 729000000, 0),
  .insert 1 2 (66200000, 714000000, 0), .insert 1 2 (52400000, 712000000, 0),
  .insert 1 1 (52400000, 710000000, 0), .insert 1 1 (52400000, 708000000, 0),
  .insert 1 3 (80000000, 682000000, 0), .insert 1 2 (88000000, 658000000, 0),
  .insert 1 2 (96000000, 653000000, 0), .insert 1 2 (90500000, 648000000, 0),
  .insert 1 2 (83000000, 649000000, 0), .insert 1 1 (83000000, 650000000, 0),
  .insert 1 1 (83000000, 651000000, 0), .insert 2 0 (82500000, 708000000, 0),
  .insert 2 2 (65000000, 709000000, 0), .insert 2 1 (65000000, 710000000, 0),
  .insert 2 1 (65000000, 711000000, 0), .insert 2 3 (100000000, 718000000, 0),
  .insert 2 2 (110000000, 724000000, 0), .insert 2 2 (120000000, 681000000, 0),
  .insert 2 2 (140000000, 633000000, 0), .insert 2 2 (160000000, 623000000, 0),
  .insert 2 2 (180000000, 613000000, 0), .insert 2 2 (200000000, 400000000, 0)]

/-- Part 2 of the moves that put the further vertices in. -/
def pairTopSubdivisionSteps2 : List Step := [
  .insert 2 2 (180000000, 187000000, 0), .insert 2 2 (160000000, 177000000, 0),
  .insert 2 2 (140000000, 167000000, 0), .insert 2 2 (120000000, 139000000, 0),
  .insert 2 2 (110000000, 116000000, 0), .insert 2 2 (100000000, 139000000, 0),
  .insert 2 2 (120000000, 167000000, 0), .insert 2 2 (140000000, 177000000, 0),
  .insert 2 2 (160000000, 187000000, 0), .insert 2 2 (180000000, 400000000, 0),
  .insert 2 2 (160000000, 613000000, 0), .insert 2 2 (140000000, 621000000, 0),
  .insert 2 2 (130000000, 624000000, 0), .insert 2 2 (120000000, 611000000, -100000),
  .insert 2 2 (110000000, 590000000, -200000), .insert 2 2 (100000000, 570000000, -200000),
  .insert 2 2 (90000000, 550000000, -200000), .insert 2 2 (80000000, 490000000, 0),
  .insert 2 2 (70000000, 430000000, 200000), .insert 2 2 (60000000, 410000000, 200000),
  .insert 2 2 (50000000, 390000000, 200000), .insert 2 2 (40000000, 350000000, 0),
  .insert 2 2 (50000000, 310000000, -200000), .insert 2 2 (60000000, 300000000, -200000),
  .insert 2 2 (70000000, 290000000, -200000), .insert 2 2 (80000000, 260000000, -200000),
  .insert 2 2 (90000000, 230000000, -200000), .insert 2 2 (100000000, 220000000, -200000),
  .insert 2 2 (110000000, 210000000, -200000), .insert 2 2 (120000000, 197000000, -100000),
  .insert 2 2 (100000000, 187000000, 0), .insert 2 2 (80000000, 177000000, 0),
  .insert 2 2 (60000000, 167000000, 0), .insert 2 2 (40000000, 160000000, 100000),
  .insert 2 2 (30000000, 150000000, 200000), .insert 2 2 (20000000, 140000000, 0),
  .insert 2 2 (30000000, 130000000, -200000), .insert 2 2 (40000000, 89000000, -100000),
  .insert 2 2 (50000000, 56000000, 0), .insert 2 2 (60000000, 59000000, 0),
  .insert 2 2 (80000000, 67000000, 0), .insert 2 2 (100000000, 77000000, 0),
  .insert 2 2 (120000000, 87000000, 0), .insert 2 2 (140000000, 97000000, 0),
  .insert 2 2 (160000000, 107000000, 0), .insert 2 2 (180000000, 137000000, 0),
  .insert 2 2 (200000000, 167000000, 0), .insert 2 2 (220000000, 177000000, 0),
  .insert 2 2 (240000000, 187000000, 0), .insert 2 2 (260000000, 400000000, 0),
  .insert 2 2 (240000000, 613000000, 0), .insert 2 2 (220000000, 623000000, 0),
  .insert 2 2 (200000000, 633000000, 0), .insert 2 2 (180000000, 683000000, 0),
  .insert 2 2 (160000000, 733000000, 0), .insert 2 2 (140000000, 743000000, 0),
  .insert 2 2 (120000000, 753000000, 0), .insert 2 2 (100000000, 763000000, 0),
  .insert 2 2 (80000000, 773000000, 0), .insert 2 2 (60000000, 781000000, 0),
  .insert 2 2 (50000000, 784000000, 0), .insert 2 2 (40000000, 750000000, 0),
  .insert 2 2 (44800000, 716000000, 0), .insert 2 2 (49600000, 713000000, 0),
  .insert 2 1 (49600000, 710000000, 0), .insert 2 1 (49600000, 707000000, 0),
  .insert 2 3 (40000000, 701000000, -100000), .insert 2 2 (30000000, 690000000, -200000),
  .insert 2 2 (20000000, 680000000, 0), .insert 2 2 (30000000, 670000000, 200000),
  .insert 2 2 (40000000, 657600000, 193333), .insert 2 2 (55000000, 653200000, 186666),
  .insert 2 1 (70000000, 653200000, 186666), .insert 2 7 (85000000, 647200000, 110546),
  .insert 3 0 (50000000, 390000000, -200000), .insert 3 2 (60000000, 380000000, -200000),
  .insert 3 2 (70000000, 370000000, -200000), .insert 3 2 (80000000, 360000000, 0),
  .insert 3 2 (70000000, 350000000, 200000), .insert 3 2 (60000000, 330000000, 200000),
  .insert 3 2 (50000000, 310000000, 200000), .insert 3 2 (40000000, 249000000, 100000),
  .insert 3 2 (30000000, 196000000, 0), .insert 3 2 (20000000, 429000000, -100000),
  .insert 3 2 (30000000, 670000000, -200000), .insert 3 2 (40000000, 680000000, 0),
  .insert 3 2 (30000000, 690000000, 200000), .insert 3 2 (20000000, 702000000, 100000),
  .insert 3 2 (33800000, 706000000, 0), .insert 3 2 (47600000, 708000000, 0),
  .insert 3 1 (47600000, 710000000, 0), .insert 3 1 (47600000, 712000000, 0),
  .insert 3 3 (20000000, 759000000, 0), .insert 3 2 (30000000, 804000000, 0),
  .insert 3 2 (40000000, 801000000, 0), .insert 3 2 (60000000, 793000000, 0),
  .insert 3 2 (80000000, 783000000, 0), .insert 3 2 (100000000, 773000000, 0),
  .insert 3 2 (120000000, 763000000, 0), .insert 3 2 (140000000, 753000000, 0),
  .insert 3 2 (160000000, 743000000, 0), .insert 3 2 (180000000, 733000000, 0),
  .insert 3 2 (200000000, 683000000, 0), .insert 3 2 (220000000, 633000000, 0),
  .insert 3 2 (240000000, 623000000, 0), .insert 3 2 (260000000, 613000000, 0),
  .insert 3 2 (280000000, 400000000, 0), .insert 3 2 (260000000, 187000000, 0),
  .insert 3 2 (240000000, 177000000, 0), .insert 3 2 (220000000, 167000000, 0),
  .insert 3 2 (200000000, 137000000, 0), .insert 3 2 (180000000, 107000000, 0),
  .insert 3 2 (160000000, 97000000, 0), .insert 3 2 (140000000, 87000000, 0),
  .insert 3 2 (120000000, 77000000, 0), .insert 3 2 (100000000, 67000000, 0),
  .insert 3 2 (80000000, 57000000, 0), .insert 3 2 (60000000, 47000000, 0),
  .insert 3 2 (40000000, 39000000, 0), .insert 3 2 (30000000, 36000000, 0),
  .insert 3 2 (20000000, 79000000, 100000), .insert 3 2 (30000000, 130000000, 200000),
  .insert 3 2 (40000000, 140000000, 0), .insert 3 2 (30000000, 150000000, -200000),
  .insert 3 2 (20000000, 160000000, -100000), .insert 3 2 (40000000, 167000000, 0),
  .insert 3 2 (60000000, 177000000, 0), .insert 3 2 (80000000, 187000000, 0),
  .insert 3 2 (100000000, 197000000, 100000), .insert 3 2 (110000000, 210000000, 200000),
  .insert 3 2 (120000000, 230000000, 200000), .insert 3 2 (130000000, 250000000, 200000),
  .insert 3 2 (140000000, 350000000, 200000), .insert 3 2 (130000000, 450000000, 200000),
  .insert 3 2 (120000000, 460000000, 0), .insert 3 2 (130000000, 470000000, -200000),
  .insert 3 2 (140000000, 480000000, 0), .insert 3 2 (130000000, 490000000, 200000),
  .insert 3 2 (120000000, 500000000, 0), .insert 3 2 (130000000, 510000000, -200000),
  .insert 3 2 (140000000, 540000000, 0), .insert 3 2 (130000000, 570000000, 200000),
  .insert 3 2 (120000000, 580000000, 200000), .insert 3 2 (110000000, 590000000, 200000),
  .insert 3 2 (100000000, 622400000, 155636), .insert 3 2 (85000000, 646800000, 111272),
  .insert 3 7 (70000000, 652800000, 186060), .insert 3 1 (55000000, 652800000, 186060)]

/-- The moves that put the further vertices in. -/
def pairTopSubdivisionSteps : List Step :=
  pairTopSubdivisionSteps1 ++ pairTopSubdivisionSteps2

/-- The subdivided polygons with the first vertices where the moves leave them. -/
def pairTopSubdividedRotated : List (List Point) :=
  [
    (pairTopSubdivided.getD 0 []).rotate 151,
    (pairTopSubdivided.getD 1 []).rotate 156,
    (pairTopSubdivided.getD 2 []).rotate 170,
    (pairTopSubdivided.getD 3 []).rotate 149]

set_option maxRecDepth 100000 in
/-- The further vertices are put inside edges. -/
theorem pairTopSubdivision_splits :
    splitsB pairTopSubdivisionSteps pairTopDrawing pairTopSubdividedRotated = true := by
  decide +kernel

/-- A safe triangle of integer points lies in the slab. -/
theorem triangle_subset_slab_of_safe {A B C : Point} (h : SafeTriangle A B C) :
    PolyLink.triangle (point (1 / 200000) A) (point (1 / 200000) B) (point (1 / 200000) C) ⊆
      {p | pairSheet.slabFun p < 2} := by
  rintro x ⟨a, b, c, ha, hb, hc, habc, rfl⟩
  refine convexHull_subset_slab_of_safe h ?_
  have := (convex_convexHull ℝ
      {point (1 / 200000) A, point (1 / 200000) B, point (1 / 200000) C}).sum_mem
    (t := Finset.univ) (w := ![a, b, c])
    (z := ![point (1 / 200000) A, point (1 / 200000) B, point (1 / 200000) C])
    (fun i _ => by fin_cases i <;> assumption) (by simp [Fin.sum_univ_three, habc])
    (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp))
  simpa [Fin.sum_univ_three] using this

/-- The slab of the sheet is open. -/
theorem isOpen_pairSlab : IsOpen {p : E3 | pairSheet.slabFun p < 2} :=
  isOpen_lt pairSheet_isGood.contDiff_slabFun.continuous continuous_const

/-- Every component has five vertices or more, and there are four. -/
theorem length_pairTopSubdivided :
    pairTopSubdivided.length = 4 ∧ ∀ i : Fin 4, 5 ≤ (pairTopSubdivided.getD i []).length := by
  decide +kernel

/-- The rotation back to the first vertices of `pairTopSubdivided`. -/
theorem isRotated_pairTopSubdivided (i : Fin 4) :
    (polyLink 4 (1 / 200000) pairTopSubdividedRotated i).IsRotated
      (polyLink 4 (1 / 200000) pairTopSubdivided i) := by
  refine List.IsRotated.map ?_ _
  fin_cases i <;> simp [pairTopSubdividedRotated, List.IsRotated.forall]

/-- Rotated components give the same edges. -/
theorem edges_eq_of_isRotated {n : ℕ} {P Q : PolyLink n} (h : ∀ i, (P i).IsRotated (Q i)) :
    P.edges = Q.edges := by
  ext e
  exact exists_congr fun i => PolyLink.mem_edgeList_of_isRotated (h i)

/-- Rotated components keep an embedded link embedded. -/
theorem embedded_of_isRotated {n : ℕ} {P Q : PolyLink n} (h : ∀ i, (P i).IsRotated (Q i))
    (hP : P.Embedded) : Q.Embedded where
  three_le i := (h i).perm.length_eq ▸ hP.three_le i
  nodup i := (h i).perm.nodup_iff.1 (hP.nodup i)
  disjoint i j hij v hv hv' := hP.disjoint i j hij v ((h i).mem_iff.2 hv) ((h j).mem_iff.2 hv')
  inter := edges_eq_of_isRotated h ▸ hP.inter

/-- The subdivided polygons are embedded, lie in the slab and have the class of the polygons
after the bands there. -/
theorem pairTopSubdivided_spec :
    (polyLink 4 (1 / 200000) pairTopSubdivided).Embedded ∧
      (polyLink 4 (1 / 200000) pairTopSubdivided).carrier ⊆ {p | pairSheet.slabFun p < 2} ∧
      ∀ L : Link 𝓘(ℝ, E3) E3 4,
        IsRoundedWithin {p | pairSheet.slabFun p < 2}
          (polyLink 4 (1 / 200000) pairTopDrawing) L →
        IsRoundedWithin {p | pairSheet.slabFun p < 2}
          (polyLink 4 (1 / 200000) pairTopSubdivided) L := by
  obtain ⟨-, hE, hc, hclass⟩ := IsRoundedWithin.of_splits (n := 4) (s := 1 / 200000)
    (by norm_num) isOpen_pairSlab rfl embedded_pairTop carrier_pairTop_subset
    pairTopSubdivision_splits
  refine ⟨embedded_of_isRotated isRotated_pairTopSubdivided hE, ?_,
    fun L hL => (hclass L hL).of_isRotated isRotated_pairTopSubdivided⟩
  rwa [PolyLink.carrier, edges_eq_of_isRotated isRotated_pairTopSubdivided] at hc

/-- The subdivided polygons are embedded. -/
theorem embedded_pairTopSubdivided : (polyLink 4 (1 / 200000) pairTopSubdivided).Embedded :=
  pairTopSubdivided_spec.1

/-- **A link rounded in the slab by the subdivided polygons is rounded there by the polygons after
the bands.** -/
theorem IsRoundedWithin.pairTop_of_subdivided {L : Link 𝓘(ℝ, E3) E3 4}
    (h : IsRoundedWithin {p | pairSheet.slabFun p < 2}
      (polyLink 4 (1 / 200000) pairTopSubdivided) L) :
    IsRoundedWithin {p | pairSheet.slabFun p < 2}
      (polyLink 4 (1 / 200000) pairTopDrawing) L := by
  obtain ⟨L₀, h₀⟩ :=
    IsRoundedWithin.exists_link isOpen_pairSlab embedded_pairTop carrier_pairTop_subset
  obtain ⟨hE, hc, hclass⟩ := pairTopSubdivided_spec
  exact h₀.trans_isotopicWithin ((hclass L₀ h₀).isotopicWithin isOpen_pairSlab hE hc h)

end FarFloer.HaydenSundberg

end
