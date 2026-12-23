/-
The domain of a class of discs of a nice pointed diagram as a nice domain on darts.
-/
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.NICE.CellsNoJump
import Canon.Lemmas.FloerAnalysis.NICE.Classify
import Canon.Lemmas.SymmetricProduct.Topology

/-!
# Nice domains of a pointed diagram

The circles of a pointed diagram are a crossing pair of curve families.  In a nice diagram the
non-negative domain of a class that avoids the basepoints is a nice domain on the darts of this
pair, with the points of the two generators as the marked vertices, and four times the sum of its
Euler measure and its two point measures is the index sum of the classification.

## Main results

* `FloerAnalysis.Cells.cellPair`: the curve pair of a pointed diagram.
* `FloerAnalysis.Cells.isNiceDomain`, `FloerAnalysis.Cells.indexSum_eq`.
-/

noncomputable section

open Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold Real

namespace FloerAnalysis.Cells

/-- The end opposite to an end leaves in the opposite direction. -/
theorem endForward_add_two (σ : Bool) (j : ZMod 4) :
    endForward σ (j + 1 + 1) = !endForward σ j := by
  cases σ <;> revert j <;> decide

/-- The end opposite to an end belongs to the same family. -/
theorem endFamily_add_two (j : ZMod 4) : endFamily (j + 1 + 1) = endFamily j := by
  rw [endFamily_add_one, endFamily_add_one, Bool.not_not]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

namespace CurvePair

variable (P : CurvePair S d)

/-- One step east runs on along the same curve in the same direction to the next crossing. -/
theorem east_spec (e : P.Dart) :
    P.family (P.dartMap.east e) = P.family e ∧ P.forward (P.dartMap.east e) = P.forward e ∧
      P.curveIndex (P.dartMap.east e) = P.curveIndex e ∧
      Circle.exp (P.angleOf (P.dartMap.east e)) = Circle.exp (P.farAngle e) := by
  obtain ⟨hc, hv, hi, he⟩ := P.flipDart_spec e
  have hE : P.dartMap.east e = ((P.flipDart e).1, (P.flipDart e).2 + 1 + 1) := rfl
  have hcE : P.family (P.dartMap.east e) = P.family (P.flipDart e) := by
    rw [hE]; exact endFamily_add_two _
  refine ⟨hcE.trans hc, ?_, ?_, ?_⟩
  · rw [hE, ← Bool.not_not (P.forward e), ← hv]
    exact endForward_add_two _ _
  · rw [← hi]
    unfold curveIndex
    rw [hcE]
    rfl
  · rw [← he]
    unfold angleOf
    rw [hcE]
    rfl

/-- All steps east stay on the curve. -/
theorem east_iterate_spec (e : P.Dart) : ∀ m : ℕ,
    P.family (P.dartMap.east^[m] e) = P.family e ∧
      P.curveIndex (P.dartMap.east^[m] e) = P.curveIndex e
  | 0 => ⟨rfl, rfl⟩
  | m + 1 => by
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := east_iterate_spec e m
    obtain ⟨g1, -, g2, -⟩ := P.east_spec (P.dartMap.east^[m] e)
    exact ⟨g1.trans h1, g2.trans h2⟩

/-- Going east reaches every crossing of the curve. -/
theorem exists_east_iterate (e : P.Dart) {φ : ℝ}
    (hφ : P.path (P.family e) (P.curveIndex e) φ ∈ P.crossings) :
    ∃ m : ℕ, ((P.dartMap.east^[m] e).1 : S) = P.path (P.family e) (P.curveIndex e) φ := by
  classical
  have : Fintype P.Dart := Fintype.ofFinite _
  have hne : (Finset.univ : Finset P.Dart).Nonempty := ⟨e, Finset.mem_univ e⟩
  set μ := (Finset.univ : Finset P.Dart).inf' hne P.len
  have hμ : 0 < μ := (Finset.lt_inf'_iff hne).2 fun a _ => (P.len_spec a).1
  suffices key : ∀ N : ℕ, ∀ a : P.Dart, ∀ ψ : ℝ, P.path (P.family a) (P.curveIndex a) ψ ∈ P.crossings →
      ∀ u : ℝ, 0 < u → u ≤ N * μ →
      Circle.exp (P.angleOf a + sgn (P.forward a) * u) = Circle.exp ψ →
      ∃ m : ℕ, ((P.dartMap.east^[m] a).1 : S) = P.path (P.family a) (P.curveIndex a) ψ by
    obtain ⟨n, hn⟩ := exists_int_gt (-(sgn (P.forward e) * (φ - P.angleOf e)) / (2 * π))
    rw [div_lt_iff₀ Real.two_pi_pos] at hn
    set u := sgn (P.forward e) * (φ - P.angleOf e) + n * (2 * π) with hu
    refine key ⌈u / μ⌉₊ e φ hφ u (by linarith) ?_ ?_
    · exact (div_le_iff₀ hμ).1 (Nat.le_ceil _)
    · rw [hu, Circle.exp_eq_exp, mul_add, ← mul_assoc, sgn_mul_self, one_mul]
      cases P.forward e
      · exact ⟨-n, by simp; ring⟩
      · exact ⟨n, by simp; ring⟩
  intro N
  induction N with
  | zero =>
    intro a ψ _ u hu hN
    simp only [Nat.cast_zero, zero_mul] at hN
    linarith
  | succ N ih =>
    intro a ψ hψ u hu hN hexp
    obtain ⟨hl, -, hno⟩ := P.len_spec a
    obtain ⟨hc, hv, hi, he⟩ := P.east_spec a
    rcases lt_trichotomy u (P.len a) with h | h | h
    · exact absurd (P.path_congr hexp ▸ hψ) (hno u ⟨hu, h⟩)
    · refine ⟨1, ?_⟩
      rw [Function.iterate_one, ← P.path_angleOf (P.dartMap.east a), hc, hi]
      refine P.path_congr (he.trans ?_)
      rw [farAngle, ← h, hexp]
    · have hmin : μ ≤ P.len a := Finset.inf'_le _ (Finset.mem_univ a)
      obtain ⟨m, hm⟩ := ih (P.dartMap.east a) ψ (by rwa [hc, hi]) (u - P.len a) (by linarith)
        (by push_cast at hN; linarith)
        (by
          rw [hv, Circle.exp_add, he, farAngle, ← Circle.exp_add, ← hexp]
          congr 1
          ring)
      exact ⟨m + 1, by rw [Function.iterate_succ_apply, hm, hc, hi]⟩

/-- Darts at one crossing are at one vertex. -/
theorem atVertex_of_fst_eq {h k : P.Dart} (hk : k.1 = h.1) : P.dartMap.AtVertex h k := by
  obtain ⟨p, j⟩ := h
  obtain ⟨q, l⟩ := k
  obtain rfl : q = p := hk
  have : l = j ∨ l = j + 1 ∨ l = j + 1 + 1 ∨ l = j + 1 + 1 + 1 := by revert j l; decide
  rcases this with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- The darts at the points of an unordered tuple. -/
def vertexSet (z : SymmetricProductSpace S d) (e : P.Dart) : Prop :=
  (e.1 : S) ∈ SymmetricProductSpace.points z

variable {P}

omit [RiemannSurface S] in
/-- A tuple on both tori has injective lifts, one on each family. -/
theorem exists_lift_of_mem_torus {z : SymmetricProductSpace S d} (c : Bool)
    (hz : z ∈ torus (P.circles c)) :
    ∃ p : Fin d → S, SymmetricProductSpace.mk p = z ∧ (∀ k, p k ∈ range (P.curve c k)) ∧
      Function.Injective p := by
  obtain ⟨p, hp, rfl⟩ := hz
  refine ⟨p, rfl, hp, fun k l h => ?_⟩
  by_contra hne
  exact Set.disjoint_left.1 ((P.isCurveFamily c).disjoint hne) (hp k) (h ▸ hp l)

omit [RiemannSurface S] in
/-- The points of a tuple on both tori are crossings. -/
theorem mem_crossings_of_mem_points {z : SymmetricProductSpace S d}
    (hz : z ∈ torus (P.circles false) ∩ torus (P.circles true)) {q : S}
    (hq : q ∈ SymmetricProductSpace.points z) : q ∈ P.crossings := by
  constructor
  · obtain ⟨p, hp, hp', -⟩ := exists_lift_of_mem_torus false hz.1
    rw [← hp, SymmetricProductSpace.mem_points_mk] at hq
    obtain ⟨k, rfl⟩ := hq
    exact mem_iUnion.2 ⟨k, hp' k⟩
  · obtain ⟨p, hp, hp', -⟩ := exists_lift_of_mem_torus true hz.2
    rw [← hp, SymmetricProductSpace.mem_points_mk] at hq
    obtain ⟨k, rfl⟩ := hq
    exact mem_iUnion.2 ⟨k, hp' k⟩

/-- A tuple on both tori meets the circle through a dart. -/
theorem exists_east_mem_vertexSet {z : SymmetricProductSpace S d}
    (hz : z ∈ torus (P.circles false) ∩ torus (P.circles true)) (e : P.Dart) :
    ∃ m : ℕ, P.vertexSet z (P.dartMap.east^[m] e) := by
  have hzc : z ∈ torus (P.circles (P.family e)) := by
    cases P.family e
    exacts [hz.1, hz.2]
  obtain ⟨p, hp, hp', -⟩ := exists_lift_of_mem_torus (P.family e) hzc
  obtain ⟨s, hs⟩ := hp' (P.curveIndex e)
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective s
  have hmem : P.path (P.family e) (P.curveIndex e) φ ∈ SymmetricProductSpace.points z := by
    rw [← hp, SymmetricProductSpace.mem_points_mk]
    exact ⟨_, hs.symm⟩
  obtain ⟨m, hm⟩ := P.exists_east_iterate e (mem_crossings_of_mem_points hz hmem)
  exact ⟨m, by rw [vertexSet, hm]; exact hmem⟩

/-- A tuple on both tori meets the circle through a dart in one vertex only. -/
theorem atVertex_of_mem_vertexSet {z : SymmetricProductSpace S d}
    (hz : z ∈ torus (P.circles false) ∩ torus (P.circles true)) (e : P.Dart) (m : ℕ)
    (he : P.vertexSet z e) (hm : P.vertexSet z (P.dartMap.east^[m] e)) :
    P.dartMap.AtVertex e (P.dartMap.east^[m] e) := by
  have hzc : z ∈ torus (P.circles (P.family e)) := by
    cases P.family e
    exacts [hz.1, hz.2]
  obtain ⟨p, hp, hp', -⟩ := exists_lift_of_mem_torus (P.family e) hzc
  have key : ∀ a : P.Dart, P.vertexSet z a → P.family a = P.family e →
      P.curveIndex a = P.curveIndex e → (a.1 : S) = p (P.curveIndex e) := by
    intro a ha hc hi
    rw [vertexSet, ← hp, SymmetricProductSpace.mem_points_mk] at ha
    obtain ⟨k, hk⟩ := ha
    have hon : (a.1 : S) ∈ range (P.curve (P.family e) (P.curveIndex e)) := by
      rw [← P.path_angleOf a, hc, hi]
      exact mem_range_self _
    obtain rfl : k = P.curveIndex e := by
      by_contra hne
      exact Set.disjoint_left.1 ((P.isCurveFamily _).disjoint hne) (hk ▸ hp' k) hon
    exact hk.symm
  obtain ⟨h1, h2⟩ := P.east_iterate_spec e m
  exact P.atVertex_of_fst_eq (Subtype.ext ((key _ hm h1 h2).trans (key e he rfl rfl).symm))

open Classical in
/-- The values at the corners at the points of a tuple on both tori sum to four times the point
measure. -/
theorem sum_vertexSet_eq [Fintype P.Dart] {f : S → ℤ} (hf : P.IsRegionConstant f)
    {z : SymmetricProductSpace S d}
    (hz : z ∈ torus (P.circles false) ∩ torus (P.circles true)) :
    ((∑ e with P.vertexSet z e, P.dartValue f e : ℤ) : ℚ) =
      4 * pointMeasure (P.circles false) (P.circles true) f z := by
  obtain ⟨p, hp, -, hinj⟩ := exists_lift_of_mem_torus false hz.1
  have hc : ∀ k, p k ∈ P.crossings := fun k => mem_crossings_of_mem_points hz
    (by rw [← hp, SymmetricProductSpace.mem_points_mk]; exact ⟨k, rfl⟩)
  have hsum : ∑ e with P.vertexSet z e, P.dartValue f e =
      ∑ a : Fin d × ZMod 4, P.dartValue f (⟨p a.1, hc a.1⟩, a.2) := by
    symm
    refine Finset.sum_bij' (fun a _ => (⟨p a.1, hc a.1⟩, a.2))
      (fun e he => (((SymmetricProductSpace.mem_points_mk).1 (by
        rw [hp]; exact (Finset.mem_filter.1 he).2)).choose, e.2)) ?_ ?_ ?_ ?_ ?_
    · intro a _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, vertexSet, ← hp,
        SymmetricProductSpace.mem_points_mk]
      exact ⟨a.1, rfl⟩
    · exact fun e _ => Finset.mem_univ _
    · exact fun a _ => Prod.ext (hinj (Exists.choose_spec (p := fun k => p k = p a.1) _)) rfl
    · intro e he
      exact Prod.ext (Subtype.ext (Exists.choose_spec (p := fun k => p k = (e.1 : S)) _)) rfl
    · exact fun a _ => rfl
  rw [hsum, Fintype.sum_prod_type, pointMeasure, ← hp, SymmetricProductSpace.points_mk,
    ← Fin.univ_val_map, Multiset.map_map]
  change _ = 4 * ∑ k, pointMeasureAt (P.circles false) (P.circles true) f (p k)
  rw [Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show p k = ((⟨p k, hc k⟩ : P.Crossing) : S) from rfl, pointMeasureAt_eq hf]
  push_cast
  ring

open Classical in
omit [RiemannSurface S] in
/-- The points of a tuple on both tori are not repeated. -/
theorem count_points {z : SymmetricProductSpace S d} (hz : z ∈ torus (P.circles false)) (p : S) :
    ((SymmetricProductSpace.points z).count p : ℤ) =
      if p ∈ SymmetricProductSpace.points z then 1 else 0 := by
  obtain ⟨q, hq, -, hinj⟩ := exists_lift_of_mem_torus false hz
  have hnd : (SymmetricProductSpace.points z).Nodup := by
    rw [← hq]; exact SymmetricProductSpace.nodup_points_mk.2 hinj
  split_ifs with h
  · exact_mod_cast Multiset.count_eq_one_of_mem hnd h
  · exact_mod_cast Multiset.count_eq_zero_of_notMem h

open Classical in
/-- A non-negative function constant on regions that vanishes at the marked points of a nice
pair and has defect the difference of two tuples at every crossing is a nice domain. -/
theorem isNiceDomain_of_defect [CompactSpace S] {W : Set S} (hn : P.IsNice W) (hW : W ⊆ P.off)
    (hcomp : ∀ c, ∀ q ∉ P.union c, ∃ w ∈ W, w ∈ connectedComponentIn (P.union c)ᶜ q)
    {x y : SymmetricProductSpace S d}
    (hx : x ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hy : y ∈ torus (P.circles false) ∩ torus (P.circles true))
    {f : S → ℤ} (hrc : P.IsRegionConstant f)
    (hdef : ∀ p, P.dartValue f (p, 1) + P.dartValue f (p, 3) -
      P.dartValue f (p, 0) - P.dartValue f (p, 2) =
      ((SymmetricProductSpace.points y).count (p : S) : ℤ) -
        (SymmetricProductSpace.points x).count (p : S))
    (hpos : ∀ q ∈ P.off, 0 ≤ f q) (hw : ∀ q ∈ W, f q = 0) :
    P.dartMap.IsNiceDomain (P.IsMarked W) (P.vertexSet x) (P.vertexSet y) (P.dartValue f) := by
  refine
    { faceConstant := hrc.isFaceConstant
      nonneg := fun e => hpos _ (P.cornerPoint_mem_off e)
      zero_of_marked := fun e he => ?_
      nice := fun e he => hn.square_or_bigon he
      eq_zero_of_no_jump := fun c g hg hgW hjump =>
        hn.eq_zero_of_no_jump hW (hcomp (!c)) hg hgW hjump
      fst_rot := fun e => Iff.rfl
      snd_rot := fun e => Iff.rfl
      fst_line := exists_east_mem_vertexSet hx
      snd_line := exists_east_mem_vertexSet hy
      fst_unique := atVertex_of_mem_vertexSet hx
      snd_unique := atVertex_of_mem_vertexSet hy
      balanced := ?_
      defect := ?_ }
  · obtain ⟨q, hq, hqW⟩ := not_disjoint_iff.1 he
    rw [dartValue, ← hrc _ (P.cornerPoint_mem_off e) _ hq, hw q hqW]
  · rintro ⟨p, j⟩ hxy
    have h := hdef p
    rw [count_points hy.1, count_points hx.1] at h
    simp only [vertexSet] at hxy
    simp only [hxy, sub_self] at h
    simp only [DartMap.Balanced, dartMap_rot]
    rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;>
      simp only [show (0 : ZMod 4) + 1 = 1 from rfl, show (1 : ZMod 4) + 1 = 2 from rfl,
        show (2 : ZMod 4) + 1 = 3 from rfl, show (3 : ZMod 4) + 1 = 0 from rfl] <;> omega
  · rintro ⟨p, j⟩ hxy
    have h := hdef p
    rw [count_points hy.1, count_points hx.1] at h
    simp only [vertexSet] at hxy
    have h1 : (if (p : S) ∈ SymmetricProductSpace.points y then (1 : ℤ) else 0) -
        (if (p : S) ∈ SymmetricProductSpace.points x then 1 else 0) = 1 ∨
      (if (p : S) ∈ SymmetricProductSpace.points y then (1 : ℤ) else 0) -
        (if (p : S) ∈ SymmetricProductSpace.points x then 1 else 0) = -1 := by
      split_ifs with a b b
      · exact absurd (iff_of_true b a) hxy
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd (iff_of_false b a) hxy
    simp only [dartMap_rot]
    rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;>
      simp only [show (0 : ZMod 4) + 1 = 1 from rfl, show (1 : ZMod 4) + 1 = 2 from rfl,
        show (2 : ZMod 4) + 1 = 3 from rfl, show (3 : ZMod 4) + 1 = 0 from rfl] <;> omega

end CurvePair

/-- The two families of circles of a pointed diagram as a crossing pair. -/
def cellPair (D : PointedDiagram) : CurvePair D.Surface D.d where
  curve c := if c then D.upper else D.lower
  isCurveFamily c := by
    cases c
    exacts [D.isCurveFamily_lower, D.isCurveFamily_upper]
  crosses := D.crosses

variable {D : PointedDiagram}

/-- The basepoints are off the curves of the pair. -/
theorem range_w_subset_off (D : PointedDiagram) : range D.w ⊆ (cellPair D).off := by
  rintro _ ⟨m, rfl⟩
  exact D.w_notMem m

/-- Every component of the complement of one family has a basepoint. -/
theorem exists_w_mem_component (D : PointedDiagram) (c : Bool) :
    ∀ q ∉ (cellPair D).union c,
      ∃ w ∈ range D.w, w ∈ connectedComponentIn ((cellPair D).union c)ᶜ q := by
  cases c
  · intro q hq
    obtain ⟨m, hm, -⟩ := D.lower_component q hq
    exact ⟨_, mem_range_self m, hm⟩
  · intro q hq
    obtain ⟨m, hm, -⟩ := D.upper_component q hq
    exact ⟨_, mem_range_self m, hm⟩

variable {x y : D.Generator}
  {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
  {f : D.Surface → ℤ}

open Classical in
/-- The points of a generator are not repeated. -/
theorem count_points (z : D.Generator) (p : D.Surface) :
    ((SymmetricProductSpace.points z.1).count p : ℤ) =
      if p ∈ SymmetricProductSpace.points z.1 then 1 else 0 :=
  CurvePair.count_points (P := cellPair D) z.2.1 p

/-- A nice diagram gives a nice pair. -/
theorem isNice_cellPair
    (hnice : Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w)) :
    (cellPair D).IsNice (range D.w) :=
  hnice

open Classical in
/-- A non-negative function constant on regions that vanishes at the basepoints of a nice diagram
and has defect the difference of two generators at every crossing is a nice domain. -/
theorem isNiceDomain_of_defect
    (hnice : Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w))
    (hrc : (cellPair D).IsRegionConstant f)
    (hdef : ∀ p, (cellPair D).dartValue f (p, 1) + (cellPair D).dartValue f (p, 3) -
      (cellPair D).dartValue f (p, 0) - (cellPair D).dartValue f (p, 2) =
      ((SymmetricProductSpace.points y.1).count (p : D.Surface) : ℤ) -
        (SymmetricProductSpace.points x.1).count (p : D.Surface))
    (hpos : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f q)
    (hw : ∀ m, f (D.w m) = 0) :
    (cellPair D).dartMap.IsNiceDomain ((cellPair D).IsMarked (range D.w))
      ((cellPair D).vertexSet x.1) ((cellPair D).vertexSet y.1) ((cellPair D).dartValue f) :=
  (cellPair D).isNiceDomain_of_defect (isNice_cellPair hnice) (range_w_subset_off D)
    (exists_w_mem_component D) x.2 y.2 hrc hdef hpos (by rintro _ ⟨m, rfl⟩; exact hw m)

open Classical in
/-- **The domain of a class on darts**: a non-negative domain that vanishes at the basepoints of
a nice diagram is a nice domain. -/
theorem isNiceDomain
    (hnice : Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w))
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hpos : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f q)
    (hw : ∀ m, f (D.w m) = 0) :
    (cellPair D).dartMap.IsNiceDomain ((cellPair D).IsMarked (range D.w))
      ((cellPair D).vertexSet x.1) ((cellPair D).vertexSet y.1) ((cellPair D).dartValue f) :=
  isNiceDomain_of_defect hnice (CurvePair.isRegionConstant_of_isDomain hf)
    (fun p => by convert CurvePair.dartValue_defect (P := cellPair D) hf p) hpos hw

open Classical in
/-- Four times the Euler measure and the two point measures of a function on regions that vanishes
at the basepoints is the index sum. -/
theorem indexSum_eq_of_isRegionConstant [Fintype (cellPair D).Dart]
    (hnice : Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w))
    (hrc : (cellPair D).IsRegionConstant f) (hw : ∀ m, f (D.w m) = 0) :
    ((DartMap.indexSum (cellPair D).dartMap ((cellPair D).vertexSet x.1)
        ((cellPair D).vertexSet y.1) ((cellPair D).dartValue f) : ℤ) : ℚ) =
      4 * (eulerMeasure (range ∘ D.lower) (range ∘ D.upper) f +
        pointMeasure (range ∘ D.lower) (range ∘ D.upper) f x.1 +
        pointMeasure (range ∘ D.lower) (range ∘ D.upper) f y.1) := by
  have he := CurvePair.eulerMeasure_eq (W := range D.w) (isNice_cellPair hnice) hrc
    (by rintro _ ⟨m, rfl⟩; exact hw m)
  have hx := CurvePair.sum_vertexSet_eq hrc x.2
  have hy := CurvePair.sum_vertexSet_eq hrc y.2
  rw [DartMap.indexSum, Int.cast_add, Int.cast_add, mul_add, mul_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · convert he.symm <;> rfl
  · convert hx <;> rfl
  · convert hy <;> rfl

open Classical in
/-- Four times the Euler measure and the two point measures of the domain of a class avoiding the
basepoints is the index sum. -/
theorem indexSum_eq [Fintype (cellPair D).Dart]
    (hnice : Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w))
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) (hw : ∀ m, f (D.w m) = 0) :
    ((DartMap.indexSum (cellPair D).dartMap ((cellPair D).vertexSet x.1)
        ((cellPair D).vertexSet y.1) ((cellPair D).dartValue f) : ℤ) : ℚ) =
      4 * (eulerMeasure (range ∘ D.lower) (range ∘ D.upper) f +
        pointMeasure (range ∘ D.lower) (range ∘ D.upper) f x.1 +
        pointMeasure (range ∘ D.lower) (range ∘ D.upper) f y.1) :=
  indexSum_eq_of_isRegionConstant hnice (CurvePair.isRegionConstant_of_isDomain hf) hw

end FloerAnalysis.Cells
