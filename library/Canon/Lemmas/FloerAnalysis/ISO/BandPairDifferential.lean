/-
The generators of a band pair and the index of their classes.
-/
import Canon.Lemmas.FloerAnalysis.HS.DomainCorners
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula
import Canon.Lemmas.FloerAnalysis.ISO.BandPair
import Canon.Lemmas.FloerAnalysis.ISO.LensTable
import Mathlib.Data.Fintype.BigOperators

/-!
# The generators of a band pair

The generators of a band pair choose one of the two crossings in every band.  A function on the
two lenses of every band has the corners of two of them exactly when in every band its two values
add up to the difference of the choices, and the index of its classes is the sum of all values.

## Main results

* `FloerAnalysis.Isotopy.PairRealisation`: a diagram with the table of a band pair.
* `FloerAnalysis.Isotopy.PairRealisation.bijective_generator`: the generators.
* `FloerAnalysis.Isotopy.PairRealisation.index_eq`: the index, by lens values.
-/

open Set Function HeegaardFloer Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Isotopy

/-- The diagram has the table of a band pair: the crossings `(i, s)` lie on the circles `i` of
both families and two opposite quarters at each are the lenses of the band `i`. -/
structure PairRealisation (D : PointedDiagram) where
  /-- The regions, crossings and quarters. -/
  table : RegionTable (range ∘ D.lower) (range ∘ D.upper) (range D.w) (Fin D.d × Bool)
    (Fin D.d × Bool)
  /-- The crossings lie on their circles. -/
  crossing_mem : ∀ c, (table.crossing c : D.Surface) ∈ range (D.lower c.1) ∩ range (D.upper c.1)
  /-- The quarters are the lenses. -/
  quarter_eq : ∀ c j, table.quarter c j = (lensQuarter c.2 j).map (Prod.mk c.1)

/-- A band pair has that table, with the lenses as regions and their corners as crossings. -/
theorem IsBandPair.exists_pairRealisation {D : PointedDiagram}
    {G : Fin D.d → ℝ × ℝ → D.Surface} (h : IsBandPair D G) :
    ∃ R : PairRealisation D, ∀ c, (R.table.crossing c : D.Surface) = G c.1 (cornerAngle c.2, 0) ∧
      R.table.region c = bandLenses (G c.1) c.2 :=
  let ⟨T, h1, h2, h3, h4⟩ := h.exists_table
  ⟨⟨T, h1, h4⟩, fun c => ⟨h2 c, h3 c⟩⟩

/-- The difference of two choices of crossings in a band, `true` being the one at which both
lenses begin. -/
def choiceDiff {ι : Type*} (x y : ι → Bool) (i : ι) : ℤ :=
  (if x i then 1 else 0) - (if y i then 1 else 0)

namespace PairRealisation

variable {D : PointedDiagram} (R : PairRealisation D)

/-- The alternating sum and the sum of the values around a crossing. -/
theorem quarterValue_sums (v : Fin D.d × Bool → ℤ) (c : Fin D.d × Bool) :
    R.table.quarterValue v c 0 - R.table.quarterValue v c 1 + R.table.quarterValue v c 2 -
        R.table.quarterValue v c 3 = (if c.2 then 1 else -1) * pairValue v c.1 ∧
      ∑ j : ZMod 4, R.table.quarterValue v c j = pairValue v c.1 :=
  LensTable.quarterValue_sums (e := id) R.quarter_eq v c

/-- A lens has two corners. -/
theorem corners_eq (n : Fin D.d × Bool) : R.table.corners n = 2 :=
  LensTable.corners_eq (e := id) R.quarter_eq (fun c hc => absurd ⟨c, rfl⟩ hc) injective_id n

/-- A band pair is a nice diagram. -/
theorem isNiceDiagram (R : PairRealisation D) :
    IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) :=
  R.table.isNiceDiagram fun n => Or.inl (R.corners_eq n)

/-- The points of a choice of crossings. -/
def tuple (x : Fin D.d → Bool) (k : Fin D.d) : D.Surface :=
  R.table.crossing (k, x k)

/-- The generator of a choice of one crossing in every band. -/
def generator (x : Fin D.d → Bool) : D.Generator :=
  ⟨SymmetricProductSpace.mk (R.tuple x),
    ⟨R.tuple x, fun k => (R.crossing_mem (k, x k)).1, rfl⟩,
    ⟨R.tuple x, fun k => (R.crossing_mem (k, x k)).2, rfl⟩⟩

/-- **The generators** of a band pair choose one crossing in every band. -/
theorem bijective_generator : Bijective R.generator := by
  constructor
  · intro x y h
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (congrArg Subtype.val h)
    funext k
    have hk := congrFun hσ k
    simp only [tuple, comp_apply, Subtype.val_injective.eq_iff,
      R.table.crossing.injective.eq_iff, Prod.mk.injEq] at hk
    obtain ⟨hk1, hk2⟩ := hk
    rw [← hk1] at hk2
    exact hk2.symm
  · rintro ⟨_, ⟨P, hP, rfl⟩, Q, hQ, hQP⟩
    obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hQP
    have hmem : ∀ k, P k ∈ curveUnion (range ∘ D.lower) ∩ curveUnion (range ∘ D.upper) := fun k =>
      ⟨mem_iUnion.2 ⟨k, hP k⟩, mem_iUnion.2 ⟨τ k, (congrFun hτ k).symm ▸ hQ (τ k)⟩⟩
    have hc : ∀ k, ∃ s, (R.table.crossing (k, s) : D.Surface) = P k := fun k => by
      obtain ⟨⟨l, s⟩, hc⟩ := R.table.crossing.surjective ⟨P k, hmem k⟩
      have hl : (R.table.crossing (l, s) : D.Surface) = P k := congrArg Subtype.val hc
      by_cases hlk : l = k
      · exact ⟨s, hlk ▸ hl⟩
      · exact absurd (hP k) (Set.disjoint_left.1 (D.lower_disjoint hlk)
          (hl ▸ (R.crossing_mem (l, s)).1))
    choose x hx using hc
    exact ⟨x, Subtype.ext (congrArg SymmetricProductSpace.mk (funext fun k => hx k))⟩

open Classical in
/-- How often a generator passes through a crossing. -/
theorem count_generator (x : Fin D.d → Bool) (c : Fin D.d × Bool) :
    ((SymmetricProductSpace.points (R.generator x).1).count (R.table.crossing c : D.Surface) : ℤ) =
      if x c.1 = c.2 then 1 else 0 := by
  obtain ⟨i, s⟩ := c
  show ((SymmetricProductSpace.points (SymmetricProductSpace.mk (R.tuple x))).count _ : ℤ) = _
  rw [DomainBoundary.count_points_mk]
  have he : (Finset.univ.filter fun k => R.tuple x k = (R.table.crossing (i, s) : D.Surface)) =
      if x i = s then {i} else ∅ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, tuple, Subtype.val_injective.eq_iff,
      R.table.crossing.injective.eq_iff, Prod.mk.injEq]
    split_ifs with h
    · rw [Finset.mem_singleton]
      exact ⟨And.left, fun hk => ⟨hk, hk ▸ h⟩⟩
    · simp only [Finset.notMem_empty, iff_false]
      exact fun hk => h (hk.1 ▸ hk.2)
  rw [he]
  split_ifs <;> simp

/-- The point measure of a spread function at a generator. -/
theorem pointMeasure_generator (v : Fin D.d × Bool → ℤ) (x : Fin D.d → Bool) :
    pointMeasure (range ∘ D.lower) (range ∘ D.upper) (R.table.spread v) (R.generator x).1 =
      ∑ k, (pairValue v k : ℚ) / 4 := by
  show pointMeasure _ _ _ (SymmetricProductSpace.mk (R.tuple x)) = _
  rw [pointMeasure, SymmetricProductSpace.points_mk, Multiset.map_coe, Multiset.sum_coe,
    List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [comp_apply, tuple]
  rw [R.table.pointMeasureAt_eq, (R.quarterValue_sums v _).2]

/-- A spread function vanishes at the basepoints. -/
theorem spread_w (v : Fin D.d × Bool → ℤ) (m : Fin D.k) : R.table.spread v (D.w m) = 0 :=
  R.table.spread_eq_zero v (mem_range_self m) (mem_connectedComponentIn (D.w_notMem m))

/-- The corners of a spread function are those of two generators exactly when in every band the
values add up to the difference of the choices. -/
theorem hasCorners_spread_iff (v : Fin D.d × Bool → ℤ) (x y : Fin D.d → Bool) :
    DomainBoundary.HasCorners (⋃ k, range (D.lower k)) (⋃ k, range (D.upper k))
        (R.table.spread v) (R.generator x).1 (R.generator y).1 ↔
      ∀ i, pairValue v i = choiceDiff x y i := by
  classical
  constructor
  · intro h i
    have := DomainBoundary.HasCorners.alternatingSum_eq h (R.table.spread_constant v)
      (R.table.crossing (i, true)).2 one_ne_zero (R.table.straightening (i, true))
      (R.table.axes (i, true))
    rw [R.count_generator, R.count_generator, R.table.alternatingSum_eq,
      (R.quarterValue_sums v (i, true)).1] at this
    simpa [choiceDiff] using this
  · intro h p hp
    obtain ⟨c, hc⟩ := R.table.crossing.surjective ⟨p, hp⟩
    have hcp : (R.table.crossing c : D.Surface) = p := congrArg Subtype.val hc
    subst hcp
    refine ⟨R.table.chart c, R.table.straightening c, R.table.axes c, ?_⟩
    rw [R.count_generator, R.count_generator, R.table.alternatingSum_eq,
      (R.quarterValue_sums v c).1, h c.1, choiceDiff]
    obtain ⟨i, s⟩ := c
    cases s <;> cases x i <;> cases y i <;> simp

/-- The index of a class is the sum of the values of its domain on the lenses. -/
theorem index_eq {x y : Fin D.d → Bool} {v : Fin D.d × Bool → ℤ}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (R.generator x).1 (R.generator y).1}
    (hφ : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ (R.table.spread v)) {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ) :
    μ = ∑ i, pairValue v i := by
  have h := D.maslovIndex_eq_measures _ _ hμ hφ
  rw [R.table.eulerMeasure_eq, R.pointMeasure_generator, R.pointMeasure_generator,
    Fintype.sum_prod_type, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at h
  have h' : (μ : ℚ) = ((∑ i, pairValue v i : ℤ) : ℚ) := by
    rw [h, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool, R.corners_eq, R.corners_eq, pairValue]
    push_cast
    ring
  exact_mod_cast h'

end PairRealisation

end FloerAnalysis.Isotopy
