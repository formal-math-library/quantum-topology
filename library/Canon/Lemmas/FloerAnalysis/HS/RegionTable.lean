/-
The regions without a basepoint of two families of curves, listed with their corners.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainBoundary
import Canon.Lemmas.FloerAnalysis.IND.EulerMeasureSum
import Canon.Lemmas.Manifold3.CrossingChart
import Canon.Lemmas.SingularHomology.Betti
import Mathlib.Analysis.Convex.Contractible

/-!
# Tables of regions

For a diagram that is given by an explicit picture one knows the regions without a basepoint,
that they are discs, and for every crossing the regions of its four quarters in a positive
crossing chart.  From such a table we read off, for a function with one value on every region and
zero at the basepoints, its alternating sums and means around the crossings and its Euler
measure, and whether the diagram is nice.

## Main results

* `FloerAnalysis.RegionTable`: the table.
* `FloerAnalysis.RegionTable.eqOn_spread`: a function is given by its values on the listed
  regions.
* `FloerAnalysis.RegionTable.alternatingSum_eq`, `pointMeasureAt_eq`, `eulerMeasure_eq`: the sums.
* `FloerAnalysis.RegionTable.isNiceDiagram`: niceness.
-/

open Set Metric Manifold3 HeegaardFloer

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- A table of the regions of the curves `a`, `b` that miss the set `W`: each is an open disc, and
at every crossing, in a positive crossing chart, the region of each quarter is named, `none`
standing for a region that meets `W`. -/
structure RegionTable (a b : Fin d → Set S) (W : Set S) (κ C : Type*) where
  /-- The listed regions. -/
  region : κ → Set S
  /-- They are regions. -/
  region_mem : ∀ n, region n ∈ regions a b
  /-- Different names stand for different regions. -/
  region_injective : Function.Injective region
  /-- They are discs. -/
  disc : ∀ n, Nonempty (region n ≃ₜ ball (0 : ℂ) 1)
  /-- They miss the marked points. -/
  disjoint_marked : ∀ n, Disjoint (region n) W
  /-- Every region that misses the marked points is listed. -/
  exists_region : ∀ p ∈ offCurves a b,
    Disjoint (connectedComponentIn (offCurves a b) p) W → ∃ n, p ∈ region n
  /-- The crossings. -/
  crossing : C ≃ ↥(curveUnion a ∩ curveUnion b)
  /-- A chart at every crossing. -/
  chart : C → OpenPartialHomeomorph S ℂ
  /-- It is positive. -/
  straightening : ∀ c, IsStraightening 1 (crossing c : S) (chart c)
  /-- The curves are its axes. -/
  axes : ∀ c, ∀ z ∈ (chart c).source,
    (z ∈ curveUnion a ↔ (chart c z).im = 0) ∧ (z ∈ curveUnion b ↔ (chart c z).re = 0)
  /-- The names of the regions of the quarters. -/
  quarter : C → ZMod 4 → Option κ
  /-- A named quarter lies in its region. -/
  quarter_some : ∀ c j n, quarter c j = some n →
    quadrantPoint (CornerChart.onUniv (chart c)) j ∈ region n
  /-- A quarter without a name lies in a region with a marked point. -/
  quarter_none : ∀ c j, quarter c j = none → ∃ w ∈ W,
    w ∈ connectedComponentIn (offCurves a b) (quadrantPoint (CornerChart.onUniv (chart c)) j)

namespace RegionTable

variable {a b : Fin d → Set S} {W : Set S} {κ C : Type*} (T : RegionTable a b W κ C)

/-- The function with the given values on the listed regions and zero elsewhere. -/
def spread (v : κ → ℤ) (p : S) : ℤ :=
  open Classical in if h : ∃ n, p ∈ T.region n then v h.choose else 0

/-- The value at the quarter `j` of the crossing `c`. -/
def quarterValue (v : κ → ℤ) (c : C) (j : ZMod 4) : ℤ :=
  (T.quarter c j).elim 0 v

/-- The number of corners of a listed region. -/
def corners (n : κ) : ℕ :=
  {e : C × ZMod 4 | T.quarter e.1 e.2 = some n}.ncard

omit [ChartedSpace ℂ S] in
/-- A region is the component of each of its points. -/
theorem eq_component {R : Set S} (hR : R ∈ regions a b) {p : S} (hp : p ∈ R) :
    connectedComponentIn (offCurves a b) p = R := by
  obtain ⟨q, hq, rfl⟩ := hR
  exact (connectedComponentIn_eq hp).symm

omit [ChartedSpace ℂ S] in
/-- The points of a region are off the curves. -/
theorem mem_offCurves {R : Set S} (hR : R ∈ regions a b) {p : S} (hp : p ∈ R) :
    p ∈ offCurves a b := by
  obtain ⟨q, -, rfl⟩ := hR
  exact connectedComponentIn_subset _ _ hp

/-- A point lies in one listed region at most. -/
theorem region_eq {m n : κ} {p : S} (hm : p ∈ T.region m) (hn : p ∈ T.region n) : m = n :=
  T.region_injective ((eq_component (T.region_mem m) hm).symm.trans
    (eq_component (T.region_mem n) hn))

/-- A listed region is not empty. -/
theorem region_nonempty (n : κ) : (T.region n).Nonempty := by
  obtain ⟨p, hp, he⟩ := T.region_mem n
  exact ⟨p, he ▸ mem_connectedComponentIn hp⟩

/-- The spread function on a listed region. -/
theorem spread_apply (v : κ → ℤ) {n : κ} {p : S} (hp : p ∈ T.region n) : T.spread v p = v n := by
  have h : ∃ n, p ∈ T.region n := ⟨n, hp⟩
  rw [spread, dif_pos h, T.region_eq h.choose_spec hp]

/-- The spread function vanishes where the component reaches a marked point. -/
theorem spread_eq_zero (v : κ → ℤ) {p w : S} (hw : w ∈ W)
    (hwp : w ∈ connectedComponentIn (offCurves a b) p) : T.spread v p = 0 := by
  rw [spread, dif_neg]
  rintro ⟨n, hn⟩
  rw [eq_component (T.region_mem n) hn] at hwp
  exact Set.disjoint_left.1 (T.disjoint_marked n) hwp hw

/-- The spread function is constant on the regions. -/
theorem spread_constant (v : κ → ℤ) : ∀ z ∉ curveUnion a ∪ curveUnion b,
    ∀ y ∈ connectedComponentIn (curveUnion a ∪ curveUnion b)ᶜ z, T.spread v y = T.spread v z := by
  intro z hz y hy
  by_cases h : ∃ n, z ∈ T.region n
  · obtain ⟨n, hn⟩ := h
    rw [T.spread_apply v hn, T.spread_apply v (n := n) (by rwa [← eq_component (T.region_mem n) hn])]
  · rw [spread, spread, dif_neg h, dif_neg]
    rintro ⟨n, hn⟩
    refine h ⟨n, ?_⟩
    have hy' : connectedComponentIn (offCurves a b) y = connectedComponentIn (offCurves a b) z :=
      (connectedComponentIn_eq hy).symm
    rw [← eq_component (T.region_mem n) hn, hy']
    exact mem_connectedComponentIn hz

variable {f : S → ℤ} (hf : ∀ z ∉ curveUnion a ∪ curveUnion b,
  ∀ y ∈ connectedComponentIn (curveUnion a ∪ curveUnion b)ᶜ z, f y = f z) (hW : ∀ w ∈ W, f w = 0)

omit [ChartedSpace ℂ S] in
include hf in
/-- A function constant on the regions has one value on a listed region. -/
theorem apply_eq_regionValue {R : Set S} (hR : R ∈ regions a b) {p : S} (hp : p ∈ R) :
    f p = regionValue f R := by
  have hne : R.Nonempty := ⟨p, hp⟩
  rw [regionValue, dif_pos hne]
  refine (hf p (mem_offCurves hR hp) _ ?_).symm
  show hne.some ∈ connectedComponentIn (offCurves a b) p
  rw [eq_component hR hp]
  exact hne.some_mem

include hf hW in
/-- A function constant on the regions that vanishes at the marked points is the spread function
of its values on the listed regions. -/
theorem eqOn_spread : EqOn f (T.spread fun n => regionValue f (T.region n)) (offCurves a b) := by
  intro p hp
  by_cases h : Disjoint (connectedComponentIn (offCurves a b) p) W
  · obtain ⟨n, hn⟩ := T.exists_region p hp h
    rw [T.spread_apply _ hn, apply_eq_regionValue hf (T.region_mem n) hn]
  · obtain ⟨w, hwp, hw⟩ := Set.not_disjoint_iff.1 h
    rw [T.spread_eq_zero _ hw hwp, ← hf p hp w hwp, hW w hw]

/-- The crossing chart of the table. -/
theorem isCrossingChart (c : C) : IsCrossingChart univ (curveUnion a) (curveUnion b)
    (T.crossing c : S) (CornerChart.onUniv (T.chart c)) :=
  CornerChart.isCrossingChart_onUniv (T.straightening c).target_eq (T.straightening c).mem_source
    (T.straightening c).map_self (T.axes c)

/-- The listed crossings are crossings. -/
theorem isCrossing (c : C) : IsCrossing a b (T.crossing c : S) :=
  ⟨_, T.isCrossingChart c⟩

/-- Every crossing is listed. -/
def crossingEquiv : C ≃ {p : S // IsCrossing a b p} :=
  T.crossing.trans (Equiv.subtypeEquivRight fun p => by
    refine ⟨fun hp => ⟨CornerChart.onUniv (T.chart (T.crossing.symm ⟨p, hp⟩)), ?_⟩, ?_⟩
    · simpa using T.isCrossingChart (T.crossing.symm ⟨p, hp⟩)
    · rintro ⟨c, hc, hp, hax⟩
      have h := hax 0 (by simp)
      rw [hp] at h
      exact ⟨h.1.2 Complex.zero_im, h.2.2 Complex.zero_re⟩)

/-- The value of the spread function in a quarter. -/
theorem spread_quadrantPoint (v : κ → ℤ) (c : C) (j : ZMod 4) :
    T.spread v (quadrantPoint (CornerChart.onUniv (T.chart c)) j) = T.quarterValue v c j := by
  rw [quarterValue]
  rcases hq : T.quarter c j with _ | n
  · obtain ⟨w, hw, hwp⟩ := T.quarter_none c j hq
    exact T.spread_eq_zero v hw hwp
  · exact T.spread_apply v (T.quarter_some c j n hq)

/-- The alternating sum of a spread function around a crossing. -/
theorem alternatingSum_eq (v : κ → ℤ) (c : C) :
    CornerChart.alternatingSum (T.spread v) (CornerChart.onUniv (T.chart c)) =
      T.quarterValue v c 0 - T.quarterValue v c 1 + T.quarterValue v c 2 -
        T.quarterValue v c 3 := by
  simp only [CornerChart.alternatingSum, T.spread_quadrantPoint]

/-- The mean of a spread function around a crossing. -/
theorem pointMeasureAt_eq (v : κ → ℤ) (c : C) :
    pointMeasureAt a b (T.spread v) (T.crossing c : S) =
      ((∑ j, T.quarterValue v c j : ℤ) : ℚ) / 4 := by
  rw [pointMeasureAt, dif_pos (T.isCrossing c)]
  obtain ⟨e₁, e₂, h₁, h₂, h⟩ := CornerChart.exists_quarterFlip (T.spread_constant v)
    (Classical.choose_spec (T.isCrossing c)) (T.isCrossingChart c)
  congr 1
  rw [← Equiv.sum_comp (IND.involutive_quarterFlip h₁ h₂).toPerm fun j => T.quarterValue v c j,
    Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show crossingChart (T.isCrossing c) = Classical.choose (T.isCrossing c) from rfl, h j,
    T.spread_quadrantPoint]
  rfl

/-- Which quarters lie in a listed region. -/
theorem quadrantPoint_mem_region_iff (c : C) (j : ZMod 4) (n : κ) :
    quadrantPoint (CornerChart.onUniv (T.chart c)) j ∈ T.region n ↔ T.quarter c j = some n := by
  refine ⟨fun h => ?_, T.quarter_some c j n⟩
  rcases hq : T.quarter c j with _ | m
  · obtain ⟨w, hw, hwp⟩ := T.quarter_none c j hq
    rw [eq_component (T.region_mem n) h] at hwp
    exact absurd hw (Set.disjoint_left.1 (T.disjoint_marked n) hwp)
  · rw [T.region_eq (T.quarter_some c j m hq) h]

/-- The corners of a listed region. -/
theorem cornerCount_eq (n : κ) : cornerCount a b (T.region n) = T.corners n := by
  rw [IND.cornerCount_eq_ncard (T.region_mem n)
    (fun p => CornerChart.onUniv (T.chart (T.crossingEquiv.symm p))) fun p => ?_,
    ← ncard_image_of_injective _ (Equiv.prodCongr T.crossingEquiv.symm (Equiv.refl _)).injective,
    corners]
  · congr 1
    ext ⟨c, j⟩
    simp only [mem_image, mem_ofPred_eq, Equiv.prodCongr_apply, Equiv.coe_refl]
    constructor
    · rintro ⟨⟨p, j'⟩, h, he⟩
      simp only [Prod.map_apply, id, Prod.mk.injEq] at he
      rw [← he.1, ← he.2]
      exact (T.quadrantPoint_mem_region_iff _ _ _).1 h
    · intro h
      refine ⟨(T.crossingEquiv c, j), ?_, by simp⟩
      simpa using (T.quadrantPoint_mem_region_iff c j n).2 h
  · have h := T.isCrossingChart (T.crossingEquiv.symm p)
    have hp : (T.crossing (T.crossingEquiv.symm p) : S) = p.1 :=
      congrArg Subtype.val (T.crossingEquiv.apply_symm_apply p)
    rwa [hp] at h

omit [ChartedSpace ℂ S] in
/-- A disc has Euler characteristic one. -/
theorem eulerCharacteristic_eq_one {R : Set S} (h : Nonempty (R ≃ₜ ball (0 : ℂ) 1)) :
    AlgebraicTopology.eulerCharacteristic R = 1 := by
  have : ContractibleSpace ↥(ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  have : ContractibleSpace ↥R := h.some.contractibleSpace
  unfold AlgebraicTopology.eulerCharacteristic
  rw [finsum_eq_single _ 0 fun m hm => by
    rw [AlgebraicTopology.bettiNumber_of_contractibleSpace hm]; simp,
    AlgebraicTopology.bettiNumber_zero_of_pathConnectedSpace]
  simp

variable [Fintype κ]

/-- The Euler measure of a spread function. -/
theorem eulerMeasure_eq (v : κ → ℤ) :
    eulerMeasure a b (T.spread v) = ∑ n, (v n : ℚ) * (1 - (T.corners n : ℚ) / 4) := by
  classical
  rw [eulerMeasure, finsum_mem_eq_sum_of_subset _ (t := Finset.univ.image T.region) ?_ ?_,
    Finset.sum_image fun m _ n _ h => T.region_injective h]
  · refine Finset.sum_congr rfl fun n _ => ?_
    have hne : (T.region n).Nonempty := T.region_nonempty n
    rw [T.cornerCount_eq, eulerCharacteristic_eq_one (T.disc n), regionValue, dif_pos hne,
      T.spread_apply v hne.some_mem]
    push_cast
    ring
  · rintro R ⟨hR, hne⟩
    rw [Finset.coe_image, Finset.coe_univ, image_univ]
    obtain ⟨p, hp, rfl⟩ := hR
    by_contra hR
    refine hne (mul_eq_zero_of_left ?_ _)
    have hne' : (connectedComponentIn (offCurves a b) p).Nonempty :=
      ⟨p, mem_connectedComponentIn hp⟩
    rw [regionValue, dif_pos hne', spread, dif_neg]
    · simp
    rintro ⟨n, hn⟩
    refine hR ⟨n, ?_⟩
    rw [← eq_component (T.region_mem n) hn]
    exact (connectedComponentIn_eq hne'.some_mem).symm
  · rw [Finset.coe_image]
    exact image_subset_iff.2 fun n _ => T.region_mem n

omit [Fintype κ] in
/-- A table in which every region has two or four corners is one of a nice diagram. -/
theorem isNiceDiagram {α β : Fin d → Circle → S}
    (T : RegionTable (range ∘ α) (range ∘ β) W κ C) (h : ∀ n, T.corners n = 2 ∨ T.corners n = 4) :
    IsNiceDiagram (univ : Set S) α β W := by
  intro y hy hd
  have hoff : (univ : Set S) \ (circleSet α ∪ circleSet β) = offCurves (range ∘ α) (range ∘ β) := by
    rw [← compl_eq_univ_sdiff]; rfl
  rw [hoff] at hy hd
  obtain ⟨n, hn⟩ := T.exists_region y hy hd
  have hR := eq_component (T.region_mem n) hn
  have key : ∀ k : ℕ, T.corners n = k → IsPolygonRegion univ (circleSet α) (circleSet β) k
      (connectedComponentIn ((univ : Set S) \ (circleSet α ∪ circleSet β)) y) := by
    intro k hk
    refine ⟨⟨y, by rw [hoff]; exact hy, rfl⟩, by rw [hoff, hR]; exact T.disc n,
      fun p => CornerChart.onUniv (T.chart (T.crossing.symm p)),
      fun p => ?_, ?_⟩
    · have h := T.isCrossingChart (T.crossing.symm p)
      have he : (T.crossing (T.crossing.symm p) : S) = (p : S) :=
        congrArg Subtype.val (T.crossing.apply_symm_apply p)
      rwa [he] at h
    · have hfin : {e : C × ZMod 4 | T.quarter e.1 e.2 = some n}.Finite :=
        finite_of_ncard_ne_zero (by rw [← corners, hk]; rcases h n with h | h <;> omega)
      rw [hoff, hR, ← hk, corners, hfin.cast_ncard_eq]
      refine ((Equiv.prodCongr T.crossing.symm (Equiv.refl _)).injective.encard_image _).symm.trans
        (congrArg encard ?_)
      ext ⟨c, j⟩
      have hsub : cornerSet (CornerChart.onUniv (T.chart c)) j ⊆ T.region n ↔
          T.quarter c j = some n := by
        have hmem : quadrantPoint (CornerChart.onUniv (T.chart c)) j ∈
            cornerSet (CornerChart.onUniv (T.chart c)) j :=
          ⟨_, CornerChart.middle_mem_sector j, rfl⟩
        refine ⟨fun h => (T.quadrantPoint_mem_region_iff c j n).1 (h hmem), fun h => ?_⟩
        have hsub := (T.isCrossingChart c).cornerSet_subset j
        rw [← compl_eq_univ_sdiff] at hsub
        rw [← eq_component (T.region_mem n) (T.quarter_some c j n h)]
        exact ((T.isCrossingChart c).isPreconnected_cornerSet j).subset_connectedComponentIn
          hmem hsub
      simp only [mem_ofPred_eq]
      constructor
      · rintro ⟨⟨q, j'⟩, hq, he⟩
        simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact hsub.1 hq
      · intro h
        refine ⟨(T.crossing c, j), ?_, Prod.ext (T.crossing.symm_apply_apply c) rfl⟩
        show cornerSet (CornerChart.onUniv (T.chart (T.crossing.symm (T.crossing c)))) j ⊆ _
        rw [T.crossing.symm_apply_apply]
        exact hsub.2 h
  exact (h n).imp (key 2) (key 4)

end RegionTable

end FloerAnalysis
