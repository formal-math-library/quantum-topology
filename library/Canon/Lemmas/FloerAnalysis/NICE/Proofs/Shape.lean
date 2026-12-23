/-
A positive domain of index one in a nice diagram is an empty embedded bigon or square.
-/
import Canon.Lemmas.FloerAnalysis.NICE.CellsIndex
import Canon.Lemmas.FloerAnalysis.NICE.Classify
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.CellsGrids

/-!
# The shape of a positive domain of index one

The classification gives a rectangle of squares, or the quotient of one by its half turn, on the
corners of the diagram.  Both are grids, whose cells glue to a closed disc, and the regions of the
cells are exactly those with coefficient one.  So the domain is an embedded disc with two or four
convex corners at the points of exactly one end, and every point of either end has a quarter
outside the domain.

## Main result

* `FloerAnalysis.Cells.isEmptyPolygon_of_index_one`: the domain is an empty bigon or square.
-/

noncomputable section

open Set Filter Metric Topology HeegaardFloer HeegaardFloer.CurveFamily
open scoped ComplexConjugate

namespace FloerAnalysis.Cells

namespace CurvePair

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {P : CurvePair S d} {f : S → ℤ}

/-- The darts at a vertex are those at its crossing. -/
theorem atVertex_iff_fst_eq {v k : P.Dart} : P.dartMap.AtVertex v k ↔ k.1 = v.1 := by
  refine ⟨?_, fun h => P.atVertex_of_fst_eq h⟩
  rintro (rfl | rfl | rfl | rfl) <;> rfl

/-- The coefficients around a tip add up to one. -/
theorem sum_eq_one_of_isTip {g : P.Dart → ℤ} {q : P.Dart} (h : P.dartMap.IsTip g q) :
    ∑ j, g (q.1, j) = 1 := by
  obtain ⟨p, i⟩ := q
  obtain ⟨h0, h1, h2, h3⟩ := h
  simp only [dartMap_rot] at h1 h2 h3
  rw [show ∑ j, g (p, j) = g (p, 0) + g (p, 1) + g (p, 2) + g (p, 3) from
    Fin.sum_univ_four (f := fun j : Fin 4 => g (p, j))]
  rcases Manifold3.quarter_cases i with rfl | rfl | rfl | rfl <;>
    simp only [show (0 : ZMod 4) + 1 = 1 from rfl, show (1 : ZMod 4) + 1 = 2 from rfl,
      show (2 : ZMod 4) + 1 = 3 from rfl, show (3 : ZMod 4) + 1 = 0 from rfl] at h1 h2 h3 <;>
    linarith

section Grid

variable [CompactSpace S] [PreconnectedSpace S] {W : Set S} {h : P.Dart} {L n : ℕ} {turn : Prop}

/-- A region constant function that is the indicator of a grid on corners and vanishes at the
marked points has the values zero and one, and the closure of the set where it is one is a closed
disc. -/
theorem IsGrid.exists_homeomorph (hA : P.IsGrid (P.dartMap.pos h) L n turn) (hn : P.IsNice W)
    (hf : P.IsRegionConstant f) (hW : ∀ q ∈ W, f q = 0)
    (hval : P.dartValue f = P.dartMap.indicator h L n) :
    (∀ q ∈ P.off, f q = 0 ∨ f q = 1) ∧
      Nonempty (↥(closure {q ∈ P.off | f q = 1}) ≃ₜ closedBall (0 : ℂ) 1) := by
  classical
  set a := P.dartMap.pos h
  have hone : ∀ j < L, ∀ s < n, P.dartValue f (a j s) = 1 := fun j hj s hs => by
    rw [hval, DartMap.indicator, if_pos ⟨j, hj, s, hs, Or.inl rfl⟩]
  have hunm : ∀ e, P.dartValue f e ≠ 0 → ¬ P.IsMarked W e := fun e he hm => by
    obtain ⟨q, hq, hqW⟩ := not_disjoint_iff.1 hm
    exact he (by rw [dartValue, ← hf _ (P.cornerPoint_mem_off e) q hq, hW q hqW])
  have hcorner : ∀ q ∈ P.off, f q ≠ 0 →
      ∃ e, P.cornerRegion e = P.regionOf q ∧ P.dartValue f e = f q := fun q hq hne => by
    have hd : Disjoint (P.regionOf q) W := by
      by_contra hd
      obtain ⟨r, hr, hrW⟩ := not_disjoint_iff.1 hd
      exact hne (by rw [← hf q hq r hr, hW r hrW])
    obtain ⟨e, he⟩ := hn.exists_corner hq hd
    exact ⟨e, he, hf q hq _ (P.cornerPoint_mem_regionOf_iff.2 he)⟩
  have h01 : ∀ q ∈ P.off, f q = 0 ∨ f q = 1 := fun q hq => by
    by_contra hc
    obtain ⟨e, -, he⟩ := hcorner q hq fun h0 => hc (Or.inl h0)
    rw [hval, DartMap.indicator] at he
    split_ifs at he <;> exact hc (by omega)
  have hset : {q ∈ P.off | f q = 1} = ⋃ j < L, ⋃ s < n, P.cornerRegion (a j s) := by
    ext q
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨hq, hq1⟩
      obtain ⟨e, he, hev⟩ := hcorner q hq (by omega)
      rw [hq1, hval, DartMap.indicator] at hev
      split_ifs at hev with hex
      swap
      · simp at hev
      obtain ⟨j, hj, s, hs, hk⟩ := hex
      obtain ⟨h1, h2, -, h3, -, -⟩ := hA.next_eq hj hs
      refine ⟨j, hj, s, hs, ?_⟩
      rw [show P.cornerRegion (a j s) = P.cornerRegion e by
        rcases hk with rfl | rfl | rfl | rfl
        · rfl
        · rw [← h1, P.cornerRegion_next]
        · rw [← h2, P.cornerRegion_next, P.cornerRegion_next]
        · rw [← h3, P.cornerRegion_next, P.cornerRegion_next, P.cornerRegion_next], he]
      exact mem_connectedComponentIn hq
    · rintro ⟨j, hj, s, hs, hq⟩
      refine ⟨connectedComponentIn_subset _ _ hq, ?_⟩
      rw [hf _ (P.cornerPoint_mem_off (a j s)) q hq]
      exact hone j hj s hs
  have hmk : ∀ j < L, ∀ s < n, ¬ P.IsMarked W (a j s) :=
    fun j hj s hs => hunm _ (by rw [hone j hj s hs]; exact one_ne_zero)
  obtain ⟨hdisc, hQ⟩ := hA.exists_cells hn hmk
  obtain ⟨e, hec, hei, heimg⟩ : ∃ e : ℂ → S, ContinuousOn e (closedBall 0 1) ∧
      InjOn e (closedBall 0 1) ∧
      e '' closedBall 0 1 = closure (⋃ j < L, ⋃ s < n, P.cornerRegion (a j s)) := by
    by_cases ht : turn
    · obtain ⟨e, -, -, -, -, h1, h2, h3, -⟩ := hA.exists_disc_bigon ht hdisc hQ
      exact ⟨e, h1, h2, h3⟩
    · obtain ⟨e, -, h1, h2, h3, -⟩ := hA.exists_disc_square ht hdisc hQ
      exact ⟨e, h1, h2, h3⟩
  refine ⟨h01, ?_⟩
  rw [hset, ← heimg]
  have hb := hei.bijOn_image
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := hb.equiv e)
    (hec.mapsToRestrict hb.mapsTo)).symm⟩

end Grid

/-- The four corners of a rectangle that is not folded are four crossings. -/
theorem IsGrid.encard_corners {a : ℕ → ℕ → P.Dart} {L n : ℕ} {turn : Prop}
    (hA : P.IsGrid a L n turn) (ht : ¬ turn) :
    ({(a 0 0).1, (a L 0).1, (a L n).1, (a 0 n).1} : Set P.Crossing).encard = 4 := by
  have hd : ∀ j j' s s', j ≤ L → j' ≤ L → s ≤ n → s' ≤ n → ¬ (j = j' ∧ s = s') →
      (a j s).1 ≠ (a j' s').1 := fun j j' s s' hj hj' hs hs' hne e =>
    hne ((hA.eq_of_fst_eq hj hj' hs hs' e).resolve_right fun h' => ht h'.1)
  have hL := hA.width_pos
  have hn := hA.height_pos
  rw [encard_insert_of_notMem (by
      simp [hd 0 L 0 0, hd 0 L 0 n, hd 0 0 0 n, hL.ne, hn.ne]),
    encard_insert_of_notMem (by simp [hd L L 0 n, hd L 0 0 n, hL.ne', hn.ne]),
    encard_pair (hd L 0 n n le_rfl (Nat.zero_le _) le_rfl le_rfl (by omega))]
  norm_num

variable {x y : SymmetricProductSpace S d}

/-- A nice domain with values zero and one, a closed disc as closure of the part where it is one
and convex corners exactly at the points of one end, that leaves a quarter free at every common
point of the ends, is an empty polygon. -/
theorem polygon_of_tips (hxT : x ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hyT : y ∈ torus (P.circles false) ∩ torus (P.circles true)) (hrc : P.IsRegionConstant f)
    {mk : P.Dart → Prop}
    (hN : P.dartMap.IsNiceDomain mk (P.vertexSet x) (P.vertexSet y) (P.dartValue f)) {r : ℕ}
    (hdisc : (∀ q ∈ P.off, f q = 0 ∨ f q = 1) ∧
      Nonempty (↥(closure {q ∈ P.off | f q = 1}) ≃ₜ closedBall (0 : ℂ) 1))
    (hboth : ∀ k, P.vertexSet x k → P.vertexSet y k → P.dartValue f k = 0)
    {T : Set P.Crossing} (hT : T.encard = (2 * r : ℕ))
    (htip : ∀ p ∈ T, ∃ q, q.1 = p ∧ P.dartMap.IsTip (P.dartValue f) q)
    (hC : ∀ k, ¬ (P.vertexSet x k ↔ P.vertexSet y k) ↔ k.1 ∈ T) :
    (∀ q ∈ P.off, f q = 0 ∨ f q = 1) ∧
      Nonempty (↥(closure {q ∈ P.off | f q = 1}) ≃ₜ closedBall (0 : ℂ) 1) ∧
      {p | IsCrossing (P.circles false) (P.circles true) p ∧
        pointMeasureAt (P.circles false) (P.circles true) f p = 1 / 4}.encard = (2 * r : ℕ) ∧
      (∀ p, IsCrossing (P.circles false) (P.circles true) p →
        pointMeasureAt (P.circles false) (P.circles true) f p ≠ 3 / 4) ∧
      ∀ p, p ∈ SymmetricProductSpace.points x ∨ p ∈ SymmetricProductSpace.points y →
        p ∉ interior (closure {q ∈ P.off | f q = 1}) := by
  have hD : ∀ e, P.dartValue f e = 0 ∨ P.dartValue f e = 1 :=
    fun e => hdisc.1 _ (P.cornerPoint_mem_off e)
  -- a crossing has one unit exactly at the corners, and an even number elsewhere
  have hmeas : ∀ p : P.Crossing, ∃ m : ℤ,
      pointMeasureAt (P.circles false) (P.circles true) f (p : S) =
          (m : ℚ) / 4 ∧
      (∑ j, P.dartValue f (p, j) = m) ∧ m ≠ 3 ∧ (p ∈ T ↔ m = 1) := by
    intro p
    refine ⟨_, CurvePair.pointMeasureAt_eq hrc p, rfl, ?_⟩
    by_cases hp : p ∈ T
    · obtain ⟨q, rfl, hq⟩ := htip p hp
      rw [CurvePair.sum_eq_one_of_isTip hq]
      simp [hp]
    · have hb := hN.balanced (p, 0) (not_not.1 fun h => hp ((hC (p, 0)).1 h))
      simp only [DartMap.Balanced, CurvePair.dartMap_rot, show (0 : ZMod 4) + 1 = 1 from rfl,
        show (1 : ZMod 4) + 1 = 2 from rfl, show (2 : ZMod 4) + 1 = 3 from rfl] at hb
      have hsum : ∑ j, P.dartValue f (p, j) =
          P.dartValue f (p, 0) + P.dartValue f (p, 1) +
          P.dartValue f (p, 2) + P.dartValue f (p, 3) :=
        Fin.sum_univ_four (f := fun j : Fin 4 => P.dartValue f (p, j))
      rw [hsum]
      have := hD (p, 0); have := hD (p, 1); have := hD (p, 2); have := hD (p, 3)
      exact ⟨by omega, iff_of_false hp (by omega)⟩
  refine ⟨hdisc.1, hdisc.2, ?_, fun p hp he => ?_, fun p hp hint => ?_⟩
  · rw [show {p | IsCrossing (P.circles false) (P.circles true) p ∧
        pointMeasureAt (P.circles false) (P.circles true) f p = 1 / 4} =
          Subtype.val '' T from ?_,
      Subtype.val_injective.injOn.encard_image, hT]
    ext p
    constructor
    · rintro ⟨hp, he⟩
      obtain ⟨m, hm, -, -, hiff⟩ := hmeas ⟨p, P.isCrossing_iff.1 hp⟩
      change pointMeasureAt (P.circles false) (P.circles true) f p = 1 / 4 at he
      rw [hm] at he
      exact ⟨_, hiff.2 (by
        have : (m : ℚ) = 1 := by linarith
        exact_mod_cast this), rfl⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨m, hm, -, -, hiff⟩ := hmeas q
      refine ⟨P.isCrossing_iff.2 q.2, ?_⟩
      rw [hm, hiff.1 hq, Int.cast_one]
  · obtain ⟨m, hm, -, h3, -⟩ := hmeas ⟨p, P.isCrossing_iff.1 hp⟩
    change pointMeasureAt (P.circles false) (P.circles true) f p = 3 / 4 at he
    rw [hm] at he
    exact h3 (by
      have : (m : ℚ) = 3 := by linarith
      exact_mod_cast this)
  · have hpc : p ∈ P.crossings := hp.elim
      (mem_crossings_of_mem_points (P := P) hxT)
      (mem_crossings_of_mem_points (P := P) hyT)
    obtain ⟨j, hj⟩ : ∃ j, P.dartValue f (⟨p, hpc⟩, j) = 0 := by
      by_cases hxy : P.vertexSet x (⟨p, hpc⟩, 0) ↔
          P.vertexSet y (⟨p, hpc⟩, 0)
      · exact ⟨0, hp.elim (fun h => hboth _ h (hxy.1 h)) fun h => hboth _ (hxy.2 h) h⟩
      · obtain ⟨q, hq, ht⟩ := htip _ ((hC _).1 hxy)
        exact ⟨q.2 + 1, (congrArg (fun z => P.dartValue f (z, q.2 + 1))
          hq).symm.trans ht.2.1⟩
    obtain ⟨q, hq, hqR⟩ := mem_closure_iff.1
      (P.mem_closure_cornerRegion (⟨p, hpc⟩, j)) _
      isOpen_interior hint
    obtain ⟨r', hr', -, hr1⟩ := mem_closure_iff.1 (interior_subset hq) _
      (P.isOpen_regionOf _) hqR
    change f r' = 1 at hr1
    rw [hrc _ (P.cornerPoint_mem_off _) r' hr'] at hr1
    change P.dartValue f (⟨p, hpc⟩, j) = 1 at hr1
    omega

/-- **A nice domain with index sum four is a bigon or a square.**  Its values are zero and one
and the closure of the part where it is one is an embedded empty polygon with two or four
convex corners. -/
theorem polygon_of_indexSum_eq_four [CompactSpace S] [PreconnectedSpace S] [Fintype P.Dart]
    {W : Set S} (hn : P.IsNice W) (hrc : P.IsRegionConstant f) (hW : ∀ q ∈ W, f q = 0)
    (hxT : x ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hyT : y ∈ torus (P.circles false) ∩ torus (P.circles true))
    [DecidablePred (P.vertexSet x)] [DecidablePred (P.vertexSet y)]
    (hN : P.dartMap.IsNiceDomain (P.IsMarked W) (P.vertexSet x) (P.vertexSet y) (P.dartValue f))
    (h4 : DartMap.indexSum P.dartMap (P.vertexSet x) (P.vertexSet y) (P.dartValue f) = 4) :
    ∃ r : ℕ, (r = 1 ∨ r = 2) ∧ (∀ q ∈ P.off, f q = 0 ∨ f q = 1) ∧
      Nonempty (↥(closure {q ∈ P.off | f q = 1}) ≃ₜ closedBall (0 : ℂ) 1) ∧
      {p | IsCrossing (P.circles false) (P.circles true) p ∧
        pointMeasureAt (P.circles false) (P.circles true) f p = 1 / 4}.encard = (2 * r : ℕ) ∧
      (∀ p, IsCrossing (P.circles false) (P.circles true) p →
        pointMeasureAt (P.circles false) (P.circles true) f p ≠ 3 / 4) ∧
      ∀ p, p ∈ SymmetricProductSpace.points x ∨ p ∈ SymmetricProductSpace.points y →
        p ∉ interior (closure {q ∈ P.off | f q = 1}) := by
  obtain ⟨hboth, hcases⟩ := hN.rectangle_or_bigon h4
  rcases hcases with ⟨h, L, n, -, t0, hR, hval, hC, tL, tT, tN⟩ |
    ⟨h, -, t0, c, hc, L, n, hR, hlift, hsym, hC, hne, tL⟩
  · refine ⟨2, Or.inr rfl, ?_⟩
    have hA := isGrid_of_rectangle hR
    refine polygon_of_tips hxT hyT hrc hN (hA.exists_homeomorph hn hrc hW hval) hboth
      (T := {h.1, (P.dartMap.pos h L 0).1, (P.dartMap.pos h L n).1,
        (P.dartMap.pos h 0 n).1}) ?_ ?_ ?_
    · exact hA.encard_corners not_false
    · rintro _ (rfl | rfl | rfl | rfl)
      exacts [⟨h, rfl, t0⟩, ⟨P.dartMap.rot _, rfl, tL⟩,
        ⟨P.dartMap.rot (P.dartMap.rot _), rfl, tT⟩,
        ⟨P.dartMap.rot (P.dartMap.rot (P.dartMap.rot _)),
          rfl, tN⟩]
    · intro k
      rw [hC]
      simp only [atVertex_iff_fst_eq, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨a, b, rfl | rfl, rfl | rfl, e⟩ <;> simp [e]
      · rintro (e | e | e | e)
        exacts [⟨0, 0, Or.inl rfl, Or.inl rfl, e⟩, ⟨L, 0, Or.inr rfl, Or.inl rfl, e⟩,
          ⟨L, n, Or.inr rfl, Or.inr rfl, e⟩, ⟨0, n, Or.inl rfl, Or.inr rfl, e⟩]
  · refine ⟨1, Or.inl rfl, ?_⟩
    have hA := isGrid_of_doubleCover hR hsym
    refine polygon_of_tips hxT hyT hrc hN
      (hA.exists_homeomorph hn hrc hW (eq_indicator_of_doubleCover hlift)) hboth
      (T := {h.1, (P.dartMap.pos h L 0).1}) ?_ ?_ ?_
    · rw [encard_pair fun e => hne (P.atVertex_of_fst_eq e.symm)]
      norm_num
    · rintro _ (rfl | rfl)
      exacts [⟨h, rfl, t0⟩, ⟨P.dartMap.rot _, rfl, tL⟩]
    · intro k
      rw [hC]
      simp [atVertex_iff_fst_eq]

end CurvePair

variable {D : PointedDiagram} {x y : D.Generator}
  {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
  {f : D.Surface → ℤ}

/-- **A positive domain of index one of a nice diagram is an empty bigon or square.** -/
theorem isEmptyPolygon_of_index_one
    (hnice : Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w))
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hpos : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f q)
    (hw : ∀ m, f (D.w m) = 0)
    (hindex : ((1 : ℤ) : ℚ) = eulerMeasure (range ∘ D.lower) (range ∘ D.upper) f +
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) f x.1 +
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) f y.1) :
    IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
      IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f := by
  classical
  have : Fintype (cellPair D).Dart := Fintype.ofFinite _
  have hW : ∀ q ∈ range D.w, f q = 0 := by rintro _ ⟨m, rfl⟩; exact hw m
  obtain ⟨r, hr, hshape⟩ := CurvePair.polygon_of_indexSum_eq_four (isNice_cellPair hnice)
    (CurvePair.isRegionConstant_of_isDomain hf) hW x.2 y.2 (isNiceDomain hnice hf hpos hw)
    (indexSum_eq_four hnice hf hw hindex rfl)
  rcases hr with rfl | rfl
  exacts [Or.inl ⟨⟨φ, hf⟩, hshape⟩, Or.inr ⟨⟨φ, hf⟩, hshape⟩]

end FloerAnalysis.Cells
