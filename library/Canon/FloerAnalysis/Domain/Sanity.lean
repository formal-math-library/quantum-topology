/-
Tests for domains, the Euler measure, the point measures and empty embedded polygons.
-/
import Canon.AlgebraicTopology.EulerCharacteristic.Sanity
import Canon.FloerAnalysis.Diagram
import Canon.FloerAnalysis.Domain
import Canon.FloerAnalysis.Domain.Witnesses.Annulus
import Canon.FloerAnalysis.Domain.Witnesses.CompactSurface
import Canon.FloerAnalysis.Domain.Witnesses.HalfDisc
import Canon.Lemmas.BorderedFloer.RectangleCurve
import Canon.Lemmas.FurtherTheory.DomainMeasures.EvenCorners
import Canon.Lemmas.FurtherTheory.DomainMeasures.FoldedClasses
import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart
import Canon.Lemmas.FloerAnalysis.CLS.DiagramPeriodic
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.Diagram.GreatCircleAnnulus
import Canon.Lemmas.FloerAnalysis.Diagram.GreatCircleComplement
import Canon.Lemmas.FloerAnalysis.Diagram.GreatCircleCrossings
import Canon.Lemmas.FloerAnalysis.Diagram.GreatCircleDiscs
import Canon.Lemmas.FloerAnalysis.Diagram.TorusSquare
import Canon.Lemmas.FloerAnalysis.EN.Domain
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.Manifold3.CrossingChart
import Canon.Lemmas.FurtherNotions.BoundaryCrossing
import Canon.Lemmas.SingularHomology.EulerUnion
import Canon.Models.FloerAnalysis.SquareDomain

/-!
# Tests for domains

Independence of the choices (a point of a region, a crossing chart), additivity of the Euler
measure, the values `1 / 2` on a bigon region and `0` on a square region, the value on a region
with any number of corners, and the agreement with periodic domains and polygon regions of
Heegaard diagrams.

The multiplicity of a class off the curves is one integer, nonnegative when the class contains a
holomorphic disk; it is zero for a folded disk and at a double point.  On pointed diagrams the
points of a generator are crossings, regions have an even number of corners, so Euler measures are
half-integers, and the Maslov index is the Euler measure plus both point measures.

On the Riemann sphere cut by the real circle and the unit circle: two crossings, four bigon
regions of Euler measure `1 / 2` each and so `2` for the whole sphere, point measures `1 / 4` at
the two corners of a bigon, so that `e + n_x + n_y = 1`; the class of a bigon has the indicator of
its region as domain and this is an empty embedded bigon, not a square; it stops being empty when
a further point of the generators is put inside.  The other three regions together are the
domain of a class and a disc, but with two concave vertices, so they are no empty polygon; and a
disc with a region of coefficient minus one beside it is none either.  A bigon with a hole, round
which a further curve runs, has all that an empty bigon needs but the disc, and is none.

In the plane cut by two horizontal and two vertical lines, the class from `{0, 1 + i}` to `{1, i}`
in the symmetric square has the unit square as domain: four vertices of measure `1 / 4`, point
measures `1 / 2` at both ends, an empty embedded square and no bigon.

On the torus cut by a meridian and a longitude: one square with four corners at one crossing, of
Euler measure zero.  On the round sphere without curves the one region is the sphere, no disc,
and the Euler measure is twice the coefficient.

On a surface with boundary a curve that ends there has two corners at its end, the same ones in all
charts.  On the annulus cut by an arc between its boundary circles and by the circle in the middle:
two rectangles with two corners at the crossing and two at an end of the arc, of Euler measure zero.
By the arc alone: one rectangle with four corners on the boundary, of Euler measure zero.  On the
half-plane cut by a ray: two quarter-planes with one corner, of Euler measure `3 / 4`.

On the compact surface of a bordered diagram the Euler measure is the one that the diagram gives on
the surface with the puncture filled in.  For the solid torus, a torus without a disc with two arcs
and a circle, there are two regions with two corners at the crossing and four on the boundary, of
Euler measure `-1 / 2`; the whole surface has its Euler characteristic `-1` as Euler measure.
-/

noncomputable section

open Set Topology Manifold3 HeegaardFloer

namespace FloerAnalysis.DomainSanity

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {a b : Fin d → Set S} {f f' : S → ℤ}

omit [TopologicalSpace S] in
/-- The complement of the curves, as it occurs for diagrams on the whole surface. -/
theorem offCurves_eq : offCurves a b = univ \ (curveUnion a ∪ curveUnion b) :=
  Set.compl_eq_univ_sdiff _

/-- The regions are the components of the complement of the curves. -/
theorem mem_regions_iff {R : Set S} :
    R ∈ regions a b ↔ ∃ y ∈ univ \ (curveUnion a ∪ curveUnion b),
      R = connectedComponentIn (univ \ (curveUnion a ∪ curveUnion b)) y := by
  rw [regions, offCurves_eq]
  simp only [mem_image, eq_comm]

/-- The middle of the quarter `j` of a chart lies in the quarter. -/
theorem quadrantPoint_mem (c : OpenPartialHomeomorph (univ : Set S) ℂ) (j : ZMod 4) :
    quadrantPoint c j ∈ cornerSet c j := by
  refine ⟨(1 + Complex.I) / 2 * Complex.I ^ j.val, ?_, rfl⟩
  have hI : Complex.I ^ j.val * (-Complex.I) ^ j.val = 1 := by
    rw [← mul_pow]; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one, Complex.norm_def,
      Real.sqrt_lt' one_pos]
    norm_num [Complex.normSq_apply]
  · rw [mul_assoc, hI]; norm_num
  · rw [mul_assoc, hI]; norm_num

/-- The middle of a quarter lies off the curves. -/
theorem quadrantPoint_mem_offCurves {p : S} {c : OpenPartialHomeomorph (univ : Set S) ℂ}
    (hc : IsCrossingChart univ (curveUnion a) (curveUnion b) p c) (j : ZMod 4) :
    quadrantPoint c j ∈ offCurves a b := by
  rw [offCurves_eq]
  exact hc.cornerSet_subset j (quadrantPoint_mem c j)

/-- The middle of a quarter lies in a region exactly when the whole quarter does. -/
theorem quadrantPoint_mem_region_iff {p : S} {c : OpenPartialHomeomorph (univ : Set S) ℂ}
    (hc : IsCrossingChart univ (curveUnion a) (curveUnion b) p c) (j : ZMod 4) {R : Set S}
    (hR : R ∈ regions a b) : quadrantPoint c j ∈ R ↔ cornerSet c j ⊆ R := by
  obtain ⟨y, -, rfl⟩ := mem_regions_iff.1 hR
  refine ⟨fun h => ?_, fun h => h (quadrantPoint_mem c j)⟩
  exact (hc.cornerSet_subset_iff j y).2 ⟨_, quadrantPoint_mem c j, h⟩

/-- A boundary crossing is a point of a curve on the boundary of the surface. -/
theorem mem_of_isBoundaryCrossing {p : S} (h : IsBoundaryCrossing a b p) :
    p ∈ TopManifold.boundary 2 S ∩ (curveUnion a ∪ curveUnion b) := by
  obtain ⟨c, ht, rfl, hc⟩ := h
  exact ⟨HalfDisc.symm_zero_mem_boundary ht, (hc 0 HalfDisc.norm_zero_lt).2 rfl⟩

/-- The middle of a quarter of a half disc lies in the quarter. -/
theorem boundaryQuadrantPoint_mem (c : OpenPartialHomeomorph S (EuclideanHalfSpace 2))
    (j : Fin 2) : boundaryQuadrantPoint c j ∈ c.symm '' HalfDisc.quarter 1 j := by
  refine ⟨_, ⟨?_, ?_⟩, rfl⟩
  · rw [mem_ofPred_eq, EuclideanSpace.norm_eq, Real.sqrt_lt' one_pos, Fin.sum_univ_two]
    norm_num
  · fin_cases j <;> norm_num [HalfDisc.side]

/-- A quarter at a boundary crossing lies off the curves. -/
theorem quarter_subset_offCurves {p : S} {c : OpenPartialHomeomorph S (EuclideanHalfSpace 2)}
    (hc : IsBoundaryCrossingChart (curveUnion a ∪ curveUnion b) p c) (j : Fin 2) :
    c.symm '' HalfDisc.quarter 1 j ⊆ offCurves a b := by
  rintro _ ⟨v, hv, rfl⟩ h
  exact HalfDisc.notMem_ray_of_mem_side hv.2 ((hc.2.2 v hv.1).1 h)

/-- A quarter at a boundary crossing lies in a region as soon as it meets it. -/
theorem quarter_subset_region {p : S} {c : OpenPartialHomeomorph S (EuclideanHalfSpace 2)}
    (hc : IsBoundaryCrossingChart (curveUnion a ∪ curveUnion b) p c) {j : Fin 2} {R : Set S}
    (hR : R ∈ regions a b) {q : S} (hq : q ∈ c.symm '' HalfDisc.quarter 1 j) (hqR : q ∈ R) :
    c.symm '' HalfDisc.quarter 1 j ⊆ R := by
  obtain ⟨y, -, rfl⟩ := hR
  rw [connectedComponentIn_eq hqR]
  exact ((HalfDisc.isPreconnected_quarter 1 j).image _ (c.continuousOn_symm.mono fun v hv =>
    hc.1 ▸ hv.1)).subset_connectedComponentIn hq (quarter_subset_offCurves hc j)

/-- The two quarters at a boundary crossing do not depend on the chart, up to their order. -/
theorem exists_perm_boundaryQuadrantPoint {p : S}
    {c c' : OpenPartialHomeomorph S (EuclideanHalfSpace 2)}
    (hc : IsBoundaryCrossingChart (curveUnion a ∪ curveUnion b) p c)
    (hc' : IsBoundaryCrossingChart (curveUnion a ∪ curveUnion b) p c') :
    ∃ σ : Equiv.Perm (Fin 2), ∀ j, ∀ R ∈ regions a b,
      boundaryQuadrantPoint c j ∈ R ↔ boundaryQuadrantPoint c' (σ j) ∈ R := by
  obtain ⟨σ, hσ⟩ := HalfDisc.exists_perm hc.1 hc.2.1 hc.2.2 hc'.1 hc'.2.1 hc'.2.2
  refine ⟨σ, fun j R hR => ?_⟩
  obtain ⟨q, hq, hq'⟩ := hσ j
  exact ⟨fun h => quarter_subset_region hc' hR hq' (quarter_subset_region hc hR
      (boundaryQuadrantPoint_mem c j) h hq) (boundaryQuadrantPoint_mem c' (σ j)),
    fun h => quarter_subset_region hc hR hq (quarter_subset_region hc' hR
      (boundaryQuadrantPoint_mem c' (σ j)) h hq') (boundaryQuadrantPoint_mem c j)⟩

omit [TopologicalSpace S] in
/-- Two sets of pairs that correspond by a permutation of every fibre have equally many elements. -/
theorem ncard_eq_of_perm {ι κ : Type*} (π : ι → Equiv.Perm κ) {A B : Set (ι × κ)}
    (h : ∀ e, e ∈ A ↔ (e.1, π e.1 e.2) ∈ B) : A.ncard = B.ncard := by
  have hAB : A = Equiv.prodShear (Equiv.refl ι) π ⁻¹' B := ext h
  rw [hAB, ncard_preimage_of_injective_subset_range (Equiv.injective _)
    (by rw [Equiv.range_eq_univ]; exact subset_univ _)]

/-- The choice of charts does not matter: the corners of a region may be counted in any crossing
charts and any boundary crossing charts. -/
theorem cornerCount_eq_of_charts {R : Set S} (hR : R ∈ regions a b)
    {c : {p : S // IsCrossing a b p} → OpenPartialHomeomorph (univ : Set S) ℂ}
    (hc : ∀ p : {p : S // IsCrossing a b p},
      IsCrossingChart univ (curveUnion a) (curveUnion b) p.1 (c p))
    {c' : {p : S // IsBoundaryCrossing a b p} → OpenPartialHomeomorph S (EuclideanHalfSpace 2)}
    (hc' : ∀ p : {p : S // IsBoundaryCrossing a b p},
      IsBoundaryCrossingChart (curveUnion a ∪ curveUnion b) p.1 (c' p)) :
    cornerCount a b R =
      ncard {e : {p : S // IsCrossing a b p} × ZMod 4 | quadrantPoint (c e.1) e.2 ∈ R} +
        ncard {e : {p : S // IsBoundaryCrossing a b p} × Fin 2 |
          boundaryQuadrantPoint (c' e.1) e.2 ∈ R} := by
  have h0 : ∀ p : {p : S // IsCrossing a b p},
      IsCrossingChart univ (curveUnion a) (curveUnion b) p.1 (crossingChart p.2) :=
    fun p => Classical.choose_spec p.2
  have h0' : ∀ p : {p : S // IsBoundaryCrossing a b p},
      IsBoundaryCrossingChart (curveUnion a ∪ curveUnion b) p.1 (boundaryCrossingChart p.2) :=
    fun p => Classical.choose_spec p.2
  choose σ hσ using fun p => (h0 p).exists_perm (hc p)
  choose τ hτ using fun p => exists_perm_boundaryQuadrantPoint (h0' p) (hc' p)
  refine congrArg₂ (· + ·) (ncard_eq_of_perm σ fun e => ?_)
    (ncard_eq_of_perm τ fun e => hτ e.1 e.2 R hR)
  obtain ⟨y, -, hy⟩ := mem_regions_iff.1 hR
  refine (quadrantPoint_mem_region_iff (h0 e.1) e.2 hR).trans (Iff.trans ?_
    (quadrantPoint_mem_region_iff (hc e.1) (σ e.1 e.2) hR).symm)
  rw [hy]
  exact hσ e.1 e.2 y

/-- The complement of the curves has four corners at every crossing of the two families and two at
every crossing of a curve with the boundary. -/
theorem cornerCount_offCurves (a b : Fin d → Set S) : cornerCount a b (offCurves a b) =
    Nat.card {p // IsCrossing a b p} * 4 + Nat.card {p // IsBoundaryCrossing a b p} * 2 := by
  have h : {e : {p // IsCrossing a b p} × ZMod 4 |
      quadrantPoint (crossingChart e.1.2) e.2 ∈ offCurves a b} = univ :=
    eq_univ_of_forall fun e => quadrantPoint_mem_offCurves (Classical.choose_spec e.1.2) e.2
  have h' : {e : {p // IsBoundaryCrossing a b p} × Fin 2 |
      boundaryQuadrantPoint (boundaryCrossingChart e.1.2) e.2 ∈ offCurves a b} = univ :=
    eq_univ_of_forall fun e => quarter_subset_offCurves (Classical.choose_spec e.1.2) e.2
      (boundaryQuadrantPoint_mem _ e.2)
  rw [cornerCount, h, h', ncard_univ, ncard_univ, Nat.card_prod, Nat.card_prod, Nat.card_zmod,
    Nat.card_fin]

/-- Without curves of the second family there is no crossing of the two families. -/
theorem not_isCrossing_empty {p : S} : ¬ IsCrossing a (fun _ => ∅) p := by
  rintro ⟨c, hc⟩
  simpa [curveUnion] using (hc.2.2 0 (by simp)).2.2 rfl

omit [TopologicalSpace S] in
/-- The value of a function on a region does not depend on the chosen point. -/
theorem regionValue_eq {R : Set S} {p : S} (hp : p ∈ R) (hf : ∀ q ∈ R, f q = f p) :
    regionValue f R = f p := by
  rw [regionValue, dif_pos ⟨p, hp⟩]
  exact hf _ (Set.Nonempty.some_mem _)

/-- For a function that is constant on the regions the point measure is the mean of the values in
the quarters of any crossing chart. -/
theorem pointMeasureAt_eq {p : S} {c : OpenPartialHomeomorph (univ : Set S) ℂ}
    (hc : IsCrossingChart univ (curveUnion a) (curveUnion b) p c)
    (hf : ∀ R ∈ regions a b, ∀ q ∈ R, ∀ q' ∈ R, f q = f q') (q : ZMod 4 → S)
    (hq : ∀ j, q j ∈ cornerSet c j) :
    pointMeasureAt a b f p = (∑ j, (f (q j) : ℚ)) / 4 := by
  have h : IsCrossing a b p := ⟨c, hc⟩
  have hc₀ : IsCrossingChart univ (curveUnion a) (curveUnion b) p (crossingChart h) :=
    Classical.choose_spec h
  obtain ⟨σ, hσ⟩ := hc₀.exists_perm hc
  have key : ∀ j, f (quadrantPoint (crossingChart h) j) = f (q (σ j)) := by
    intro j
    have hy := hc.cornerSet_subset (σ j) (hq (σ j))
    set R := connectedComponentIn (univ \ (curveUnion a ∪ curveUnion b)) (q (σ j))
    have hR : R ∈ regions a b := mem_regions_iff.2 ⟨_, hy, rfl⟩
    have hsub : cornerSet c (σ j) ⊆ R :=
      (hc.cornerSet_subset_iff _ _).2 ⟨_, hq _, mem_connectedComponentIn hy⟩
    exact hf R hR _ ((hσ j _).2 hsub (quadrantPoint_mem _ _)) _ (mem_connectedComponentIn hy)
  rw [pointMeasureAt, dif_pos h]
  simp only [key]
  rw [Equiv.sum_comp σ fun j => (f (q j) : ℚ)]

/-- A constant domain has the constant as point measure at every crossing. -/
theorem pointMeasureAt_const {p : S} (h : IsCrossing a b p) (n : ℤ) :
    pointMeasureAt a b (fun _ => n) p = n := by
  rw [pointMeasureAt, dif_pos h]
  simp

/-- The point measure is additive. -/
theorem pointMeasureAt_add (p : S) :
    pointMeasureAt a b (f + f') p = pointMeasureAt a b f p + pointMeasureAt a b f' p := by
  by_cases h : IsCrossing a b p
  · simp only [pointMeasureAt, dif_pos h, Pi.add_apply, Int.cast_add, Finset.sum_add_distrib]
    ring
  · simp [pointMeasureAt, h]

/-- The point measure at a tuple is the sum over the points of the tuple, here for a tuple given
by its entries. -/
theorem pointMeasure_mk (q : Fin d → S) :
    pointMeasure a b f (SymmetricProductSpace.mk q) = ∑ k, pointMeasureAt a b f (q k) := by
  have h : SymmetricProductSpace.points (SymmetricProductSpace.mk q) =
      Finset.univ.val.map q := by
    rw [SymmetricProductSpace.points_mk, Fin.univ_val_map]
  rw [pointMeasure, h, Multiset.map_map]
  rfl

/-- At a generator a constant domain has `d` times its coefficient as point measure, as for the
whole surface. -/
theorem pointMeasure_const (q : Fin d → S) (hq : ∀ k, IsCrossing a b (q k)) (n : ℤ) :
    pointMeasure a b (fun _ => n) (SymmetricProductSpace.mk q) = (d : ℚ) * n := by
  rw [pointMeasure_mk]
  simp [pointMeasureAt_const (hq _)]

/-- At a crossing the alternating condition of periodic domains and the point measure see the
same four quarters. -/
theorem quadrantPoint_periodic {p : S} (h : IsCrossing a b p)
    (hp : IsPeriodicDomain univ (curveUnion a) (curveUnion b) ∅ f)
    (hmem : p ∈ curveUnion a ∩ curveUnion b) :
    pointMeasureAt a b f p = (f (quadrantPoint (crossingChart h) 0) +
      f (quadrantPoint (crossingChart h) 2) : ℚ) / 2 := by
  have h4 := hp.2.2 p hmem (crossingChart h) (Classical.choose_spec h)
    (fun j => quadrantPoint (crossingChart h) j) fun j => quadrantPoint_mem _ j
  have e : ∀ g : ZMod 4 → ℚ, ∑ j, g j = g 0 + g 1 + g 2 + g 3 := fun g => Fin.sum_univ_four g
  have h4' : ((∑ j : ZMod 4, (-1) ^ j.val * f (quadrantPoint (crossingChart h) j) : ℤ) : ℚ) = 0 :=
    by rw [h4]; simp
  push_cast at h4'
  rw [e] at h4'
  rw [pointMeasureAt, dif_pos h, e]
  simp [show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
    show (3 : ZMod 4).val = 3 from rfl, pow_succ] at h4'
  linarith

/-- The choice of charts does not matter for the Euler measure: the corners of the regions may be
counted in any crossing charts and any boundary crossing charts. -/
theorem eulerMeasure_eq_of_charts
    {c : {p : S // IsCrossing a b p} → OpenPartialHomeomorph (univ : Set S) ℂ}
    (hc : ∀ p : {p : S // IsCrossing a b p},
      IsCrossingChart univ (curveUnion a) (curveUnion b) p.1 (c p))
    {c' : {p : S // IsBoundaryCrossing a b p} → OpenPartialHomeomorph S (EuclideanHalfSpace 2)}
    (hc' : ∀ p : {p : S // IsBoundaryCrossing a b p},
      IsBoundaryCrossingChart (curveUnion a ∪ curveUnion b) p.1 (c' p)) :
    eulerMeasure a b f = ∑ᶠ R ∈ regions a b, (regionValue f R : ℚ) *
      ((AlgebraicTopology.eulerCharacteristic ↥R : ℚ) -
        ((ncard {e : {p : S // IsCrossing a b p} × ZMod 4 | quadrantPoint (c e.1) e.2 ∈ R} : ℚ) +
          ncard {e : {p : S // IsBoundaryCrossing a b p} × Fin 2 |
            boundaryQuadrantPoint (c' e.1) e.2 ∈ R}) / 4) :=
  finsum_mem_congr rfl fun R hR => by rw [cornerCount_eq_of_charts hR hc hc', Nat.cast_add]

/-- The Euler measure of the indicator of one region is `χ - c / 4`. -/
theorem eulerMeasure_region {R : Set S} (hR : R ∈ regions a b) :
    eulerMeasure a b (R.indicator 1) =
      (AlgebraicTopology.eulerCharacteristic ↥R : ℚ) - (cornerCount a b R : ℚ) / 4 := by
  have hne : ∀ R' ∈ regions a b, R'.Nonempty := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, mem_connectedComponentIn hy⟩
  have hdisj : ∀ R' ∈ regions a b, R' ≠ R → ∀ q ∈ R', q ∉ R := by
    obtain ⟨y, -, rfl⟩ := hR
    rintro _ ⟨y', -, rfl⟩ hne' q hq hq'
    exact hne' ((connectedComponentIn_eq hq).trans (connectedComponentIn_eq hq').symm)
  classical
  rw [eulerMeasure, finsum_eq_single _ R]
  · rw [finsum_eq_if, if_pos hR]
    obtain ⟨y, hy⟩ := hne R hR
    rw [regionValue_eq hy fun q hq => by simp [indicator, hq, hy]]
    simp [indicator, hy]
  · intro R' hne'
    by_cases hR' : R' ∈ regions a b
    · rw [finsum_eq_if, if_pos hR']
      obtain ⟨y, hy⟩ := hne R' hR'
      have h0 : ∀ q ∈ R', R.indicator (1 : S → ℤ) q = 0 := fun q hq => by
        simp [indicator, hdisj R' hR' hne' q hq]
      rw [regionValue_eq hy fun q hq => (h0 q hq).trans (h0 y hy).symm, h0 y hy]
      simp
    · rw [finsum_eq_if, if_neg hR']

/-- The Euler measure is additive, for finitely many regions. -/
theorem eulerMeasure_add (hfin : (regions a b).Finite) :
    eulerMeasure a b (f + f') = eulerMeasure a b f + eulerMeasure a b f' := by
  simp only [eulerMeasure]
  rw [← finsum_mem_add_distrib hfin]
  refine finsum_mem_congr rfl fun R hR => ?_
  have h : regionValue (f + f') R = regionValue f R + regionValue f' R := by
    unfold regionValue
    split_ifs <;> simp
  rw [h]
  push_cast
  ring

/-- Points off the curves are counted region by region. -/
theorem finsum_ncard_regions (hfin : (regions a b).Finite) {ι : Type*} [Finite ι] {g : ι → S}
    (hg : ∀ i, g i ∈ offCurves a b) :
    ∑ᶠ R ∈ regions a b, ncard {i | g i ∈ R} = Nat.card ι := by
  classical
  have := Fintype.ofFinite ι
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := fun i => connectedComponentIn (offCurves a b) (g i))
      (t := hfin.toFinset) fun i _ => by simpa using ⟨g i, hg i, rfl⟩]
  refine Finset.sum_congr rfl fun R hR => ?_
  obtain ⟨y, -, rfl⟩ := hfin.mem_toFinset.1 hR
  rw [← ncard_coe_finset, Finset.coe_filter_univ]
  refine congrArg ncard (ext fun i => ⟨fun h => (connectedComponentIn_eq h).symm, fun h => ?_⟩)
  exact (h : connectedComponentIn _ (g i) = _) ▸ mem_connectedComponentIn (hg i)

/-- The regions have together four corners at every crossing of the two families and two at every
crossing of a curve with the boundary. -/
theorem finsum_cornerCount (hfin : (regions a b).Finite) [Finite {p // IsCrossing a b p}]
    [Finite {p // IsBoundaryCrossing a b p}] : ∑ᶠ R ∈ regions a b, cornerCount a b R =
      Nat.card {p // IsCrossing a b p} * 4 + Nat.card {p // IsBoundaryCrossing a b p} * 2 := by
  have h4 : Nat.card (ZMod 4) = 4 := by simp
  have h2 : Nat.card (Fin 2) = 2 := by simp
  simp only [cornerCount]
  rw [finsum_mem_add_distrib hfin, finsum_ncard_regions hfin, finsum_ncard_regions hfin,
    Nat.card_prod, Nat.card_prod, h4, h2]
  · exact fun e => quarter_subset_offCurves (Classical.choose_spec e.1.2) e.2
      (boundaryQuadrantPoint_mem _ e.2)
  · exact fun e => quadrantPoint_mem_offCurves (Classical.choose_spec e.1.2) e.2

/-- The Euler measure of the whole surface is the sum of the Euler characteristics of the regions
less the number of the crossings and half the number of the ends on the boundary. -/
theorem eulerMeasure_one (hfin : (regions a b).Finite) [Finite {p // IsCrossing a b p}]
    [Finite {p // IsBoundaryCrossing a b p}] : eulerMeasure a b (fun _ => 1) =
      ∑ᶠ R ∈ regions a b, (AlgebraicTopology.eulerCharacteristic ↥R : ℚ) -
        Nat.card {p // IsCrossing a b p} - (Nat.card {p // IsBoundaryCrossing a b p} : ℚ) / 2 := by
  have h := congrArg (Nat.cast (R := ℚ)) (finsum_cornerCount hfin)
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at h
  push_cast at h
  have hone : ∀ R ∈ regions a b, regionValue (fun _ : S => 1) R = 1 := by
    rintro _ ⟨y, hy, rfl⟩
    exact regionValue_eq (mem_connectedComponentIn hy) fun _ _ => rfl
  rw [eulerMeasure, finsum_mem_eq_finite_toFinset_sum _ hfin,
    finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_congr rfl fun R hR => by
      rw [hone R (hfin.mem_toFinset.1 hR), Int.cast_one, one_mul], Finset.sum_sub_distrib,
    ← Finset.sum_div, h]
  ring

/-- On a surface without boundary the corners of a region are the quarters at the crossings of the
two families, as in closed Heegaard diagrams. -/
theorem cornerCount_eq_crossings [ChartedSpace ℂ S] (R : Set S) :
    cornerCount a b R = ncard {e : {p : S // IsCrossing a b p} × ZMod 4 |
      quadrantPoint (crossingChart e.1.2) e.2 ∈ R} :=
  FurtherNotions.cornerCount_eq_ncard_crossings a b R

/-- On a surface without boundary the corners are the quarters at the crossings of the two
families, as in closed Heegaard diagrams. -/
theorem eulerMeasure_eq_crossings [ChartedSpace ℂ S] :
    eulerMeasure a b f = ∑ᶠ R ∈ regions a b, (regionValue f R : ℚ) *
      ((AlgebraicTopology.eulerCharacteristic ↥R : ℚ) -
        (ncard {e : {p : S // IsCrossing a b p} × ZMod 4 |
          quadrantPoint (crossingChart e.1.2) e.2 ∈ R} : ℚ) / 4) :=
  finsum_mem_congr rfl fun R _ => by rw [cornerCount_eq_crossings]

/-- The number of corners of a polygon region in the sense of nice diagrams is its corner
count. -/
theorem cornerCount_eq [ChartedSpace ℂ S] {n : ℕ} {R : Set S}
    (h : IsPolygonRegion univ (curveUnion a) (curveUnion b) n R) : cornerCount a b R = n := by
  obtain ⟨hy, -, hall, hcount⟩ := isPolygonRegion_iff_forall.1 h
  have hR : R ∈ regions a b := mem_regions_iff.2 hy
  have hmem : ∀ p, IsCrossing a b p → p ∈ curveUnion a ∩ curveUnion b := by
    rintro p ⟨c, hc⟩
    have h0 := hc.2.2 0 (by simp)
    rw [hc.2.1] at h0
    exact ⟨h0.1.2 rfl, h0.2.2 rfl⟩
  let E : {p : S // IsCrossing a b p} ≃ ↥(curveUnion a ∩ curveUnion b) :=
    Equiv.subtypeEquivRight fun p => ⟨hmem p, fun hp => hall p hp⟩
  let c := fun p : ↥(curveUnion a ∩ curveUnion b) => crossingChart (E.symm p).2
  have hc : ∀ p : ↥(curveUnion a ∩ curveUnion b),
      IsCrossingChart univ (curveUnion a) (curveUnion b) p (c p) :=
    fun p => Classical.choose_spec (E.symm p).2
  have hset : {e : {p : S // IsCrossing a b p} × ZMod 4 |
      quadrantPoint (crossingChart e.1.2) e.2 ∈ R} = (E.prodCongr (Equiv.refl _)) ⁻¹'
        {e | cornerSet (c e.1) e.2 ⊆ R} := by
    ext ⟨p, j⟩
    exact quadrantPoint_mem_region_iff (Classical.choose_spec p.2) j hR
  rw [cornerCount_eq_crossings, hset, Set.ncard_preimage_of_injective_subset_range
    (Equiv.injective _) (by rw [Equiv.range_eq_univ]; exact subset_univ _), Set.ncard, hcount c hc,
    ENat.toNat_natCast]

/-- A region that is an open disc has Euler characteristic one. -/
theorem eulerCharacteristic_disc {R : Set S} (h : Nonempty (R ≃ₜ Metric.ball (0 : ℂ) 1)) :
    AlgebraicTopology.eulerCharacteristic ↥R = 1 := by
  obtain ⟨e⟩ := h
  have : ContractibleSpace ↥(Metric.ball (0 : ℂ) 1) :=
    (convex_ball 0 1).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace ↥R := e.toHomotopyEquiv.contractibleSpace
  exact AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_contractible _

/-- A region that is a disc with `2 n` corners has Euler measure `1 - n / 2`: a bigon one half,
a square zero. -/
theorem eulerMeasure_polygon [ChartedSpace ℂ S] {n : ℕ} {R : Set S}
    (h : IsPolygonRegion univ (curveUnion a) (curveUnion b) (2 * n) R) :
    eulerMeasure a b (R.indicator 1) = 1 - (n : ℚ) / 2 := by
  rw [eulerMeasure_region (mem_regions_iff.2 h.1), cornerCount_eq h,
    eulerCharacteristic_disc h.2.1]
  push_cast
  ring

/-- Four times an Euler measure is an integer: a region counts by its Euler characteristic and
by quarters at its corners. -/
theorem exists_int_four_mul_eulerMeasure (a b : Fin d → Set S) (f : S → ℤ) :
    ∃ m : ℤ, 4 * eulerMeasure a b f = m := by
  refine finsum_mem_induction (fun q : ℚ => ∃ m : ℤ, 4 * q = m) ⟨0, by simp⟩ ?_ ?_
  · rintro x y ⟨m, hm⟩ ⟨m', hm'⟩
    exact ⟨m + m', by push_cast; rw [mul_add, hm, hm']⟩
  · intro R _
    refine ⟨regionValue f R *
      (4 * AlgebraicTopology.eulerCharacteristic ↥R - (cornerCount a b R : ℤ)), ?_⟩
    push_cast
    ring

/-- A bigon region has Euler measure `1 / 2`. -/
theorem eulerMeasure_bigon [ChartedSpace ℂ S] {R : Set S}
    (h : IsPolygonRegion univ (curveUnion a) (curveUnion b) 2 R) :
    eulerMeasure a b (R.indicator 1) = 1 / 2 := by
  rw [eulerMeasure_polygon (n := 1) h]; norm_num

/-- A square region has Euler measure zero. -/
theorem eulerMeasure_square [ChartedSpace ℂ S] {R : Set S}
    (h : IsPolygonRegion univ (curveUnion a) (curveUnion b) 4 R) :
    eulerMeasure a b (R.indicator 1) = 0 := by
  rw [eulerMeasure_polygon (n := 2) h]; norm_num

variable [ChartedSpace ℂ S] {x y : SymmetricProductSpace S d}
  {φ : WhitneyClass (torus a) (torus b) x y}

/-- The coefficients of an empty polygon at basepoints off the curves are zero. -/
theorem eq_zero_of_isEmptyPolygon {k n : ℕ} {w : Fin k → S} (hw : ∀ i, w i ∈ offCurves a b)
    (h : IsEmptyPolygon a b w n x y f) (i : Fin k) : f (w i) = 0 := by
  obtain ⟨-, ψ, hψ, hfree⟩ := h
  exact (hfree i _).1 ((hψ _ (hw i) _).2 rfl)

/-- Without basepoints an empty polygon is a polygon domain. -/
theorem isEmptyPolygon_noBasepoints {n : ℕ} :
    IsEmptyPolygon a b (Fin.elim0 : Fin 0 → S) n x y f ↔ IsPolygonDomain a b n x y f :=
  ⟨And.left, fun h => ⟨h, h.1.imp fun _ hφ => ⟨hφ, fun i => i.elim0⟩⟩⟩

/-- A class has at most one domain off the curves. -/
theorem isDomain_unique (h : IsDomain a b φ f) (h' : IsDomain a b φ f') :
    ∀ p ∈ offCurves a b, f p = f' p :=
  fun p hp => (h' p hp _).1 ((h p hp _).2 rfl)

/-- For basepoints off the curves a class is `w`-free exactly when its domain vanishes at
them. -/
theorem isWFree_iff {k : ℕ} {w : Fin k → S} (hw : ∀ i, w i ∈ offCurves a b)
    (h : IsDomain a b φ f) : IsWFree a b w φ ↔ ∀ i, f (w i) = 0 := by
  refine ⟨fun hφ i => ((hφ i _).1 ((h _ (hw i) _).2 rfl)), fun h0 i n => ?_⟩
  rw [h _ (hw i) n, h0 i]

/-- An empty polygon has a coefficient one: the zero domain is none. -/
theorem exists_eq_one_of_isEmptyPolygon {n : ℕ} (h : IsPolygonDomain a b n x y f) :
    ∃ p ∈ offCurves a b, f p = 1 := by
  obtain ⟨-, -, ⟨e⟩, -⟩ := h
  by_contra hne
  push Not at hne
  have hempty : {p ∈ offCurves a b | f p = 1} = ∅ :=
    eq_empty_of_forall_notMem fun p hp => hne p hp.1 hp.2
  have := (e.symm ⟨0, Metric.mem_closedBall_self zero_le_one⟩).2
  simp [hempty] at this

/-- The whole surface, with coefficient one everywhere, is no bigon and no square: it has no
convex vertex. -/
theorem not_isEmptyPolygon_of_eq_one {n : ℕ} (hn : 0 < n) (hf : ∀ p ∈ offCurves a b, f p = 1) :
    ¬ IsPolygonDomain a b n x y f := by
  rintro ⟨-, -, -, hcard, -, -⟩
  have hempty : {p | IsCrossing a b p ∧ pointMeasureAt a b f p = 1 / 4} = ∅ := by
    refine eq_empty_of_forall_notMem fun p ⟨hp, hp'⟩ => ?_
    rw [pointMeasureAt, dif_pos hp] at hp'
    have hq : ∀ j, f (quadrantPoint (crossingChart hp) j) = 1 := fun j =>
      hf _ (quadrantPoint_mem_offCurves (Classical.choose_spec hp) j)
    simp only [hq] at hp'
    norm_num [Finset.sum_const] at hp'
  rw [hempty, encard_empty] at hcard
  have h2 : 2 * n = 0 := by exact_mod_cast hcard.symm
  omega

/-- Off the curves a class has at most one multiplicity, so that a value at a point is the
coefficient of its domain there as soon as the class has a domain. -/
theorem isClassMultiplicity_unique {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {a b : Fin d → Set S} {p : S} (hp : p ∈ offCurves a b)
    {x y : SymmetricProductSpace S d} {φ : WhitneyClass (torus a) (torus b) x y} {m m' : ℤ}
    (h : IsClassMultiplicity a b p φ m) (h' : IsClassMultiplicity a b p φ m') : m = m' :=
  DiagramClasses.hasClassMultiplicity_unique (fun k hk => hp (Or.inl (mem_iUnion.2 ⟨k, hk⟩)))
    (fun k hk => hp (Or.inr (mem_iUnion.2 ⟨k, hk⟩))) h h'

/-- Off the curves every class has exactly one multiplicity, whatever the representative that it is
read from. -/
theorem existsUnique_isClassMultiplicity {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {a b : Fin d → Set S} {p : S} (hp : p ∈ offCurves a b)
    {x y : SymmetricProductSpace S d} (φ : WhitneyClass (torus a) (torus b) x y) :
    ∃! n, IsClassMultiplicity a b p φ n :=
  CLS.existsUnique_hasClassMultiplicity (fun k hk => hp (Or.inl (mem_iUnion.2 ⟨k, hk⟩)))
    (fun k hk => hp (Or.inr (mem_iUnion.2 ⟨k, hk⟩))) φ

open scoped Manifold in
/-- The sign: a class that contains a holomorphic disk has no negative multiplicity off the
curves. -/
theorem isClassMultiplicity_nonneg {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {a b : Fin d → Set S} (ha : ∀ k, IsClosed (a k))
    (hb : ∀ k, IsClosed (b k)) {x y : SymmetricProductSpace S d}
    {φ : WhitneyClass (torus a) (torus b) x y}
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : ∀ s x, ∀ v : Fin d → ℂ, J s x v = Complex.I • v)
    (h : (moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ).Nonempty) {p : S}
    (hp : p ∈ offCurves a b) {n : ℤ} (hn : IsClassMultiplicity a b p φ n) : 0 ≤ n := by
  obtain ⟨u, hu⟩ := h
  refine hasClassMultiplicity_nonneg ha hb (B := univ)
    (fun z hz => ⟨z, mem_univ z, mem_connectedComponentIn hz⟩) isOpen_univ (subset_univ _)
    (fun s _ x _ => hJ s x) hu (fun hmem => hp ?_) hn
  obtain ⟨k, hk | hk⟩ := mem_iUnion.1 hmem
  exacts [Or.inl (mem_iUnion.2 ⟨k, hk⟩), Or.inr (mem_iUnion.2 ⟨k, hk⟩)]

section Folds

open FurtherTheory.FoldedDisks TriangleModel

/-- The fold `x + i y ↦ x² + i y` passes twice, with opposite signs, through the points on one side
of the imaginary axis and touches the axis: off the parabola that carries its boundary its class
has multiplicity zero and no other. -/
theorem isClassMultiplicity_foldClass_iff {w : ℂ} (hw : w ∉ parabola) {n : ℤ} :
    IsClassMultiplicity (single parabola) (single parabola) w foldClass n ↔ n = 0 :=
  hasClassMultiplicity_foldClass_iff hw

/-- The disk `z ↦ {z, conj z}` of the symmetric square has the double point `{0, 0}` at the centre,
which is no transverse crossing: its class has multiplicity zero at `0` and no other. -/
theorem isClassMultiplicity_pairClass_iff {n : ℤ} :
    IsClassMultiplicity circlePairs circlePairs (0 : ℂ) pairClass n ↔ n = 0 :=
  hasClassMultiplicity_pairClass_iff

end Folds

/-- Multiplicities add when classes are juxtaposed. -/
theorem isClassMultiplicity_juxtapose {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {a b : Fin d → Set S} {p : S} (hp : p ∈ offCurves a b)
    {x y z : SymmetricProductSpace S d} (hx : x ∈ torus a ∩ torus b) (hy : y ∈ torus a ∩ torus b)
    (hz : z ∈ torus a ∩ torus b) {φ : WhitneyClass (torus a) (torus b) x y}
    {ψ : WhitneyClass (torus a) (torus b) y z} {n m : ℤ}
    (hn : IsClassMultiplicity a b p φ n) (hm : IsClassMultiplicity a b p ψ m) :
    IsClassMultiplicity a b p (juxtapose φ ψ) (n + m) :=
  FloerAnalysis.isClassMultiplicity_juxtapose hp hx hy hz hn hm

/-- Domains add when classes are juxtaposed. -/
theorem isDomain_juxtapose {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {a b : Fin d → Set S} {f g : S → ℤ}
    {x y z : SymmetricProductSpace S d} (hx : x ∈ torus a ∩ torus b) (hy : y ∈ torus a ∩ torus b)
    (hz : z ∈ torus a ∩ torus b) {φ : WhitneyClass (torus a) (torus b) x y}
    {ψ : WhitneyClass (torus a) (torus b) y z}
    (hf : IsDomain a b φ f) (hg : IsDomain a b ψ g) :
    IsDomain a b (juxtapose φ ψ) (f + g) := by
  intro p hp n
  have h := isClassMultiplicity_juxtapose hp hx hy hz ((hf p hp _).2 rfl) ((hg p hp _).2 rfl)
  exact ⟨fun hn => isClassMultiplicity_unique hp hn h, fun hn => hn ▸ h⟩

/-- Classes that avoid the basepoints juxtapose to one that avoids them. -/
theorem isWFree_juxtapose {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {a b : Fin d → Set S} {k : ℕ} {w : Fin k → S}
    (hw : ∀ i, w i ∈ offCurves a b)
    {x y z : SymmetricProductSpace S d} (hx : x ∈ torus a ∩ torus b) (hy : y ∈ torus a ∩ torus b)
    (hz : z ∈ torus a ∩ torus b) {φ : WhitneyClass (torus a) (torus b) x y}
    {ψ : WhitneyClass (torus a) (torus b) y z}
    (hφ : IsWFree a b w φ) (hψ : IsWFree a b w ψ) : IsWFree a b w (juxtapose φ ψ) :=
  ((FloerAnalysis.isWFree_juxtapose_iff hw hx hy hz φ ψ).1 hφ).2 hψ

section GreatCircles

open GreatCircles HeegaardFloer.SphereMaslov Canon.Models.RiemannSphereOnePoint Metric

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- A family of one set has that set as union. -/
theorem curveUnion_fin_one {T : Type*} (γ : Fin 1 → Set T) : curveUnion γ = γ 0 := by
  ext x
  simp [curveUnion, Fin.exists_fin_one]

/-- The complement of the two great circles. -/
theorem offCurves_greatCircles : offCurves realCircle unitCircle = offCircles := by
  rw [offCurves_eq, curveUnion_fin_one, curveUnion_fin_one, offCircles]

/-- The regions of the two great circles are the four bigons. -/
theorem regions_greatCircles : regions realCircle unitCircle = range sphereRegion := by
  rw [regions, offCurves_greatCircles]
  ext R
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (iUnion_sphereRegion ▸ hx)
    exact ⟨i, (connectedComponentIn_offCircles hi).symm⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨x, hx⟩ := upperHalf_nonempty
    have h : (moved i x : OnePoint ℂ) ∈ sphereRegion i := ⟨_, moved_mem_regionSet hx, rfl⟩
    exact ⟨_, iUnion_sphereRegion ▸ mem_iUnion.2 ⟨i, h⟩, connectedComponentIn_offCircles h⟩

/-- The charts at the two crossings are crossing charts of the two families. -/
theorem isCrossingChart_greatCircles {s : ℂ} (hs : s = 1 ∨ s = -1) :
    IsCrossingChart univ (curveUnion realCircle) (curveUnion unitCircle) (s : OnePoint ℂ)
      (crossingChartAt s (by rcases hs with rfl | rfl <;> simp)) := by
  rw [curveUnion_fin_one, curveUnion_fin_one]
  exact isCrossingChart_crossingMap hs

/-- The crossings of the two great circles are `1` and `-1`. -/
theorem isCrossing_greatCircles_iff {x : OnePoint ℂ} :
    IsCrossing realCircle unitCircle x ↔
      x = ((1 : ℂ) : OnePoint ℂ) ∨ x = ((-1 : ℂ) : OnePoint ℂ) := by
  constructor
  · rintro ⟨c, hc⟩
    have h0 := hc.2.2 0 (by simp)
    rw [hc.2.1, curveUnion_fin_one, curveUnion_fin_one] at h0
    exact mem_both_iff.1 ⟨h0.1.2 rfl, h0.2.2 rfl⟩
  · rintro (rfl | rfl)
    · exact ⟨_, isCrossingChart_greatCircles (Or.inl rfl)⟩
    · exact ⟨_, isCrossingChart_greatCircles (Or.inr rfl)⟩

/-- The indicator of a bigon is constant on every region. -/
theorem indicator_constant (i : Fin 4) :
    ∀ R ∈ regions realCircle unitCircle, ∀ q ∈ R, ∀ q' ∈ R,
      (sphereRegion i).indicator (1 : OnePoint ℂ → ℤ) q = (sphereRegion i).indicator 1 q' := by
  rw [regions_greatCircles]
  rintro _ ⟨j, rfl⟩ q hq q' hq'
  by_cases h : j = i
  · subst h; simp [indicator, hq, hq']
  · simp [indicator, disjoint_left.1 (disjoint_sphereRegion h) hq,
      disjoint_left.1 (disjoint_sphereRegion h) hq']

/-- At `1` and at `-1` every bigon has point measure one quarter. -/
theorem pointMeasureAt_indicator (i : Fin 4) {s : ℂ} (hs : s = 1 ∨ s = -1) :
    pointMeasureAt realCircle unitCircle ((sphereRegion i).indicator 1) (s : OnePoint ℂ) =
      1 / 4 := by
  rw [pointMeasureAt_eq (isCrossingChart_greatCircles hs) (indicator_constant i)
    (fun j => quadrantPoint (crossingChartAt s (by rcases hs with rfl | rfl <;> simp)) j)
    (fun j => quadrantPoint_mem _ j)]
  have key : ∀ (t : ZMod 4 → Fin 4), Function.Injective t → ∀ q : ZMod 4 → OnePoint ℂ,
      (∀ j, q j ∈ sphereRegion (t j)) →
      ∑ j, (((sphereRegion i).indicator (1 : OnePoint ℂ → ℤ) (q j) : ℤ) : ℚ) = 1 := by
    intro t ht q hq
    obtain ⟨j₀, hj₀⟩ := (Finite.injective_iff_surjective_of_equiv
      (ZMod.finEquiv 4).toEquiv.symm).1 ht i
    rw [Finset.sum_eq_single j₀]
    · simp [indicator, hj₀ ▸ hq j₀]
    · intro j _ hj
      have : t j ≠ i := fun h => hj (ht (h.trans hj₀.symm))
      simp [indicator, disjoint_left.1 (disjoint_sphereRegion this) (hq j)]
    · exact fun h => absurd (Finset.mem_univ _) h
  rcases hs with rfl | rfl
  · rw [key quarterRegionOne (by decide) (fun j => quadrantPoint (crossingChartAt 1 (by simp)) j)
      fun j => (crossingMap_quarter_mem j).1]
  · rw [key quarterRegionNegOne (by decide)
      (fun j => quadrantPoint (crossingChartAt (-1) (by simp)) j)
      fun j => (crossingMap_quarter_mem j).2]

/-- Every bigon region has two corners. -/
theorem isPolygonRegion_sphereRegion (i : Fin 4) :
    IsPolygonRegion univ (curveUnion realCircle) (curveUnion unitCircle) 2 (sphereRegion i) := by
  have hR : sphereRegion i ∈ regions realCircle unitCircle := by
    rw [regions_greatCircles]; exact mem_range_self i
  refine isPolygonRegion_iff_forall.2 ⟨mem_regions_iff.1 hR, ?_, ?_, ?_⟩
  · have hopen : IsOpen GreatCircles.upperHalf := 
        (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt continuous_norm continuous_const)
    have ho : interior GreatCircles.upperHalf = GreatCircles.upperHalf := hopen.interior_eq
    obtain ⟨h, hint, -, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
      convex_upperHalf (ho.symm ▸ upperHalf_nonempty)
      ((isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset
        fun _ hv => mem_closedBall_zero_iff.2 hv.2.le)
    rw [ho] at hint
    exact ⟨(sphereRegionHomeomorph i).trans ((h.image GreatCircles.upperHalf).trans
      (Homeomorph.setCongr hint))⟩
  · rintro p hp
    rw [curveUnion_fin_one, curveUnion_fin_one] at hp
    exact isCrossing_greatCircles_iff.2 (mem_both_iff.1 hp)
  · intro c hc
    have hmem : ∀ s : ℂ, s = 1 ∨ s = -1 →
        (s : OnePoint ℂ) ∈ curveUnion realCircle ∩ curveUnion unitCircle := fun s hs => by
      rw [curveUnion_fin_one, curveUnion_fin_one]
      exact mem_both_iff.2 (by rcases hs with rfl | rfl <;> simp)
    have hone : ∀ e : ↥(curveUnion realCircle ∩ curveUnion unitCircle),
        ∃! j, cornerSet (c e) j ⊆ sphereRegion i := by
      rintro ⟨x, hx⟩
      have hx' := hx
      rw [curveUnion_fin_one, curveUnion_fin_one] at hx'
      obtain ⟨s, hs, rfl⟩ : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ (s : OnePoint ℂ) = x := by
        rcases mem_both_iff.1 hx' with h | h
        · exact ⟨1, Or.inl rfl, h.symm⟩
        · exact ⟨-1, Or.inr rfl, h.symm⟩
      have hm := pointMeasureAt_indicator i hs
      rw [pointMeasureAt_eq (hc ⟨_, hx⟩) (indicator_constant i)
        (fun j => quadrantPoint (c ⟨_, hx⟩) j) (fun j => quadrantPoint_mem _ j)] at hm
      classical
      have hcard : (Finset.univ.filter fun j =>
          quadrantPoint (c ⟨_, hx⟩) j ∈ sphereRegion i).card = 1 := by
        simp only [indicator_apply, Pi.one_apply, Int.cast_ite, Int.cast_one, Int.cast_zero,
          Finset.sum_boole] at hm
        exact_mod_cast (by linarith : ((Finset.univ.filter fun j =>
          quadrantPoint (c ⟨_, hx⟩) j ∈ sphereRegion i).card : ℚ) = 1)
      obtain ⟨j, hj⟩ := Finset.card_eq_one.1 hcard
      refine ⟨j, (quadrantPoint_mem_region_iff (hc ⟨_, hx⟩) j hR).1 ?_, fun j' hj' => ?_⟩
      · have := Finset.mem_singleton_self j
        rw [← hj, Finset.mem_filter] at this
        exact this.2
      · have : j' ∈ Finset.univ.filter fun j =>
            quadrantPoint (c ⟨_, hx⟩) j ∈ sphereRegion i :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hj' (quadrantPoint_mem _ _)⟩
        rw [hj, Finset.mem_singleton] at this
        exact this
    choose J hJ hJu using hone
    have hset : {e : ↥(curveUnion realCircle ∩ curveUnion unitCircle) × ZMod 4 |
        cornerSet (c e.1) e.2 ⊆ sphereRegion i} = range fun e => (e, J e) := by
      ext ⟨e, j⟩
      exact ⟨fun h => ⟨e, by rw [hJu e j h]⟩, fun ⟨e', he⟩ => by
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
        exact hJ e'⟩
    have hinj : Function.Injective fun e => (e, J e) := fun _ _ h => (Prod.ext_iff.1 h).1
    rw [hset, ← image_univ, hinj.injOn.encard_image, Set.encard_univ]
    have hpair : curveUnion realCircle ∩ curveUnion unitCircle =
        {((1 : ℂ) : OnePoint ℂ), ((-1 : ℂ) : OnePoint ℂ)} := by
      ext x
      rw [curveUnion_fin_one, curveUnion_fin_one]
      exact mem_both_iff
    rw [ENat.card_coe_set_eq, hpair, Set.encard_pair (by
      intro h
      have := OnePoint.coe_injective h
      norm_num at this)]
    rfl

/-- Every bigon region has Euler measure one half. -/
theorem eulerMeasure_sphereRegion (i : Fin 4) :
    eulerMeasure realCircle unitCircle ((sphereRegion i).indicator 1) = 1 / 2 :=
  eulerMeasure_bigon (isPolygonRegion_sphereRegion i)

/-- The whole sphere has Euler measure two, its Euler characteristic. -/
theorem eulerMeasure_sphere : eulerMeasure realCircle unitCircle (fun _ => 1) = 2 := by
  rw [eulerMeasure, regions_greatCircles]
  have hinj : Function.Injective sphereRegion := by
    intro i j hij
    by_contra hne
    obtain ⟨x, hx⟩ := upperHalf_nonempty
    have hm : (moved i x : OnePoint ℂ) ∈ sphereRegion i := ⟨_, moved_mem_regionSet hx, rfl⟩
    exact disjoint_left.1 (disjoint_sphereRegion hne) hm (hij ▸ hm)
  rw [finsum_mem_range hinj, finsum_eq_sum_of_fintype]
  have hterm : ∀ i : Fin 4, (regionValue (fun _ : OnePoint ℂ => (1 : ℤ)) (sphereRegion i) : ℚ) *
      ((AlgebraicTopology.eulerCharacteristic (sphereRegion i) : ℚ) -
        (cornerCount realCircle unitCircle (sphereRegion i) : ℚ) / 4) = 1 / 2 := by
    intro i
    obtain ⟨x, hx⟩ := upperHalf_nonempty
    have hm : (moved i x : OnePoint ℂ) ∈ sphereRegion i := ⟨_, moved_mem_regionSet hx, rfl⟩
    rw [regionValue_eq (f := fun _ : OnePoint ℂ => (1 : ℤ)) hm (fun _ _ => rfl),
      eulerCharacteristic_disc (isPolygonRegion_sphereRegion i).2.1,
      cornerCount_eq (isPolygonRegion_sphereRegion i)]
    norm_num
  simp only [hterm]
  norm_num

/-- The point measure of a bigon at each of its corners, as a generator, is one quarter. -/
theorem pointMeasure_bigon {s : ℂ} (hs : s = 1 ∨ s = -1) :
    pointMeasure realCircle unitCircle bigonWeight (SymmetricProductSpace.mk (pt s)) = 1 / 4 := by
  rw [pointMeasure_mk, Fin.sum_univ_one]
  exact pointMeasureAt_indicator 0 hs

/-- On the bigon `e + n_x + n_y = 1`, the Maslov index of its class. -/
theorem euler_add_pointMeasures_bigon :
    eulerMeasure realCircle unitCircle bigonWeight +
        pointMeasure realCircle unitCircle bigonWeight (SymmetricProductSpace.mk (pt (-1))) +
        pointMeasure realCircle unitCircle bigonWeight (SymmetricProductSpace.mk (pt 1)) = 1 := by
  rw [pointMeasure_bigon (Or.inr rfl), pointMeasure_bigon (Or.inl rfl)]
  simp only [bigonWeight, eulerMeasure_sphereRegion]
  norm_num

/-- The class of the bigon has the indicator of its region as domain. -/
theorem isDomain_bigon : IsDomain realCircle unitCircle bigonClassOne bigonWeight := by
  intro x hx n
  rw [offCurves_greatCircles] at hx
  exact hasClassMultiplicity_bigonOne_iff hx n

/-- The value one is taken inside the bigon. -/
theorem bigonWeight_inside : bigonWeight ((regionPoint 0 : ℂ) : OnePoint ℂ) = 1 :=
  indicator_of_mem (f := (1 : OnePoint ℂ → ℤ))
    (show ((regionPoint 0 : ℂ) : OnePoint ℂ) ∈ sphereRegion 0 from
      ⟨_, ⟨im_regionPoint_ne_zero 0, norm_regionPoint_ne_one 0, Iff.rfl, Iff.rfl⟩, rfl⟩) 

/-- A basepoint outside the bigon leaves its class free; one inside does not, even with a second
one outside. -/
theorem isWFree_bigon_iff (i : Fin 4) :
    IsWFree realCircle unitCircle ![((regionPoint i : ℂ) : OnePoint ℂ),
        ((regionPoint 1 : ℂ) : OnePoint ℂ)] bigonClassOne ↔ i ≠ 0 := by
  have hw : ∀ j, (![((regionPoint i : ℂ) : OnePoint ℂ), ((regionPoint 1 : ℂ) : OnePoint ℂ)] :
      Fin 2 → OnePoint ℂ) j ∈ offCurves realCircle unitCircle := by
    rw [offCurves_greatCircles]
    intro j
    fin_cases j <;>
      exact coe_mem_offCircles.2 ⟨im_regionPoint_ne_zero _, norm_regionPoint_ne_one _⟩
  have hout : ∀ j : Fin 4, j ≠ 0 → bigonWeight ((regionPoint j : ℂ) : OnePoint ℂ) = 0 :=
    fun j hj => indicator_of_notMem (disjoint_left.1 (disjoint_sphereRegion hj)
      ⟨_, ⟨im_regionPoint_ne_zero j, norm_regionPoint_ne_one j, Iff.rfl, Iff.rfl⟩, rfl⟩)
      (1 : OnePoint ℂ → ℤ)
  rw [isWFree_iff hw isDomain_bigon]
  refine ⟨fun h hi => ?_, fun hi j => ?_⟩
  · subst hi
    exact one_ne_zero (bigonWeight_inside.symm.trans (h 0))
  · fin_cases j
    · exact hout i hi
    · exact hout 1 (by decide)

/-- The support of the bigon. -/
theorem support_bigonWeight :
    {q ∈ offCurves realCircle unitCircle | bigonWeight q = 1} = sphereRegion 0 := by
  rw [offCurves_greatCircles]
  ext q
  constructor
  · rintro ⟨-, h⟩
    by_contra hq
    simp [bigonWeight, indicator, hq] at h
  · intro h
    exact ⟨iUnion_sphereRegion ▸ mem_iUnion.2 ⟨0, h⟩, by simp [bigonWeight, indicator, h]⟩

/-- The two crossings are the vertices of the bigon. -/
theorem vertices_bigonWeight :
    {p | IsCrossing realCircle unitCircle p ∧
      pointMeasureAt realCircle unitCircle bigonWeight p = 1 / 4} =
      {((1 : ℂ) : OnePoint ℂ), ((-1 : ℂ) : OnePoint ℂ)} := by
  ext p
  refine ⟨fun h => isCrossing_greatCircles_iff.1 h.1,
    fun h => ⟨isCrossing_greatCircles_iff.2 h, ?_⟩⟩
  rcases h with rfl | rfl
  · exact pointMeasureAt_indicator 0 (Or.inl rfl)
  · exact pointMeasureAt_indicator 0 (Or.inr rfl)

/-- The region of the upper half disc is an empty embedded bigon from `-1` to `1`. -/
theorem isEmptyPolygon_bigon :
    IsPolygonDomain realCircle unitCircle 1 (SymmetricProductSpace.mk (pt (-1)))
      (SymmetricProductSpace.mk (pt 1)) bigonWeight := by
  refine ⟨⟨bigonClassOne, isDomain_bigon⟩, fun p _ => ?_, ?_, ?_, fun p hp => ?_,
    fun p hp hint => ?_⟩
  · by_cases h : p ∈ sphereRegion 0 <;> simp [bigonWeight, indicator, h]
  · rw [support_bigonWeight]; exact nonempty_closure_sphereRegion_homeomorph 0
  · rw [vertices_bigonWeight, Set.encard_pair (fun h => by
      have := OnePoint.coe_injective h
      norm_num at this)]
    rfl
  · have hm : pointMeasureAt realCircle unitCircle bigonWeight p = 1 / 4 := by
      rcases isCrossing_greatCircles_iff.1 hp with rfl | rfl
      · exact pointMeasureAt_indicator 0 (Or.inl rfl)
      · exact pointMeasureAt_indicator 0 (Or.inr rfl)
    rw [hm]; norm_num
  · rw [support_bigonWeight] at hint
    have hp' : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ p = (s : OnePoint ℂ) := by
      simp only [SymmetricProductSpace.points_mk, Multiset.mem_coe, List.mem_ofFn] at hp
      rcases hp with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨-1, Or.inr rfl, rfl⟩
      · exact ⟨1, Or.inl rfl, rfl⟩
    obtain ⟨s, hs, rfl⟩ := hp'
    obtain ⟨j, hj⟩ : ∃ j : ZMod 4, quadrantPoint (crossingChartAt s
        (by rcases hs with rfl | rfl <;> simp)) j ∈ sphereRegion 3 := by
      rcases hs with rfl | rfl
      · exact ⟨3, (crossingMap_quarter_mem 3).1⟩
      · exact ⟨0, (crossingMap_quarter_mem 0).2⟩
    have hc := isCrossingChart_greatCircles hs
    have hR : sphereRegion 3 ∈ regions realCircle unitCircle := by
      rw [regions_greatCircles]; exact mem_range_self 3
    have hcor := (quadrantPoint_mem_region_iff hc j hR).1 hj
    have hcl : (s : OnePoint ℂ) ∈ closure (sphereRegion 3) := by
      refine closure_mono hcor ?_
      set c := crossingChartAt s (by rcases hs with rfl | rfl <;> simp) with hcdef
      have hz : (0 : ℂ) ∈ closure (sector j) := by
        refine Metric.mem_closure_iff.2 fun ε hε => ?_
        obtain ⟨z, hz, hzε⟩ := exists_mem_sector_inter_ball j hε
        exact ⟨z, hz, by rw [dist_comm]; exact mem_ball.1 hzε⟩
      rw [← hc.2.1]
      refine (ContinuousWithinAt.mem_closure_image ?_ hz)
      exact ((continuous_subtype_val.continuousAt).comp
        (c.continuousAt_symm (by rw [hc.1]; simp))).continuousWithinAt
    obtain ⟨x, hx0, hx3⟩ := mem_closure_iff.1 hcl (interior (closure (sphereRegion 0)))
      isOpen_interior hint
    obtain ⟨y, hy3, hy0⟩ := mem_closure_iff.1 (interior_subset hx0) (sphereRegion 3)
      (isOpen_sphereRegion 3) hx3
    exact disjoint_left.1 (disjoint_sphereRegion (by decide)) hy3 hy0

/-- The bigon is not an embedded square. -/
theorem not_isEmptyPolygon_square :
    ¬ IsPolygonDomain realCircle unitCircle 2 (SymmetricProductSpace.mk (pt (-1)))
      (SymmetricProductSpace.mk (pt 1)) bigonWeight := by
  rintro ⟨-, -, -, h, -, -⟩
  rw [vertices_bigonWeight, Set.encard_pair (fun h => by
    have := OnePoint.coe_injective h
    norm_num at this)] at h
  exact absurd h (by decide)

/-- The whole sphere is no embedded bigon, whatever the two tuples are. -/
theorem not_isEmptyPolygon_sphere (x y : SymmetricProductSpace (OnePoint ℂ) 1) :
    ¬ IsPolygonDomain realCircle unitCircle 1 x y (fun _ => 1) := by
  rintro ⟨-, -, -, h, -, -⟩
  have h0 : {p | IsCrossing realCircle unitCircle p ∧
      pointMeasureAt realCircle unitCircle (fun _ => 1) p = 1 / 4} = ∅ := by
    refine eq_empty_of_forall_notMem fun p hp => ?_
    rw [mem_ofPred_eq, pointMeasureAt_const hp.1] at hp
    norm_num at hp
  rw [h0, Set.encard_empty] at h
  exact absurd h (by decide)

/-- The corners of the complement of a bigon are concave. -/
theorem pointMeasureAt_complement {s : ℂ} (hs : s = 1 ∨ s = -1) :
    pointMeasureAt realCircle unitCircle complementWeight (s : OnePoint ℂ) = 3 / 4 := by
  have hc : IsCrossing realCircle unitCircle (s : OnePoint ℂ) :=
    ⟨_, isCrossingChart_greatCircles hs⟩
  have h := pointMeasureAt_add (a := realCircle) (b := unitCircle) (f := complementWeight)
    (f' := (sphereRegion 0).indicator 1) (s : OnePoint ℂ)
  rw [pointMeasureAt_indicator 0 hs,
    show complementWeight + (sphereRegion 0).indicator 1 = fun _ => (1 : ℤ) from
      funext fun q => sub_add_cancel _ _,
    pointMeasureAt_const hc] at h
  push_cast at h
  linarith

/-- The complement of a bigon is the domain of a class and a disc with coefficient one. -/
theorem isDomain_and_disc_complement :
    (∃ φ : WhitneyClass (torus realCircle) (torus unitCircle)
        (SymmetricProductSpace.mk (pt 1)) (SymmetricProductSpace.mk (pt (-1))),
      IsDomain realCircle unitCircle φ complementWeight) ∧
      Nonempty (↥(closure {q ∈ offCurves realCircle unitCircle | complementWeight q = 1}) ≃ₜ
        Metric.closedBall (0 : ℂ) 1) := by
  obtain ⟨φ, hφ⟩ := exists_class_complement
  rw [offCurves_greatCircles]
  exact ⟨⟨φ, fun p hp n => hφ p (offCurves_greatCircles ▸ hp) n⟩,
    nonempty_closure_complement_homeomorph⟩

/-- The complement of a bigon is no empty polygon, with any number of vertices: its two vertices
are concave. -/
theorem not_isEmptyPolygon_concave (n : ℕ) :
    ¬ IsPolygonDomain realCircle unitCircle n (SymmetricProductSpace.mk (pt 1))
      (SymmetricProductSpace.mk (pt (-1))) complementWeight := by
  rintro ⟨-, -, -, -, h, -⟩
  exact h _ ⟨_, isCrossingChart_greatCircles (Or.inl rfl)⟩ (pointMeasureAt_complement (Or.inl rfl))

/-- The crossings are convex corners of the combination of three bigons with a coefficient minus
one. -/
theorem pointMeasureAt_signed {s : ℂ} (hs : s = 1 ∨ s = -1) :
    pointMeasureAt realCircle unitCircle signedWeight (s : OnePoint ℂ) = 1 / 4 := by
  have h := pointMeasureAt_add (a := realCircle) (b := unitCircle) (f := signedWeight)
    (f' := (sphereRegion 2).indicator 1) (s : OnePoint ℂ)
  rw [pointMeasureAt_indicator 2 hs,
    show signedWeight + (sphereRegion 2).indicator 1 =
        (sphereRegion 0).indicator (1 : OnePoint ℂ → ℤ) + (sphereRegion 1).indicator 1 from
      funext fun q => sub_add_cancel _ _,
    pointMeasureAt_add, pointMeasureAt_indicator 0 hs, pointMeasureAt_indicator 1 hs] at h
  linarith

/-- A function that is one on a closed disc with two convex corners and minus one on a region
outside it is the domain of a class, but is no empty bigon: coefficients are zero and one only. -/
theorem not_isEmptyPolygon_signed :
    (∃ φ : WhitneyClass (torus realCircle) (torus unitCircle)
        (SymmetricProductSpace.mk (pt (-1))) (SymmetricProductSpace.mk (pt 1)),
      IsDomain realCircle unitCircle φ signedWeight) ∧
      ¬ IsPolygonDomain realCircle unitCircle 1 (SymmetricProductSpace.mk (pt (-1)))
        (SymmetricProductSpace.mk (pt 1)) signedWeight := by
  obtain ⟨φ, hφ⟩ := exists_class_signed
  refine ⟨⟨φ, fun p hp n => hφ p (offCurves_greatCircles ▸ hp) n⟩, ?_⟩
  rintro ⟨-, h, -⟩
  have hR : ((regionPoint 2 : ℂ) : OnePoint ℂ) ∈ sphereRegion 2 :=
    ⟨_, ⟨im_regionPoint_ne_zero 2, norm_regionPoint_ne_one 2, Iff.rfl, Iff.rfl⟩, rfl⟩
  have h' := h _ (offCurves_greatCircles ▸ iUnion_sphereRegion ▸ mem_iUnion.2 ⟨2, hR⟩)
  rw [signedWeight_of_mem hR] at h'
  simp at h'

/-- A class may have a negative multiplicity: crossings are counted with their signs. -/
theorem exists_isClassMultiplicity_neg :
    ∃ φ : WhitneyClass (torus realCircle) (torus unitCircle)
        (SymmetricProductSpace.mk (pt (-1))) (SymmetricProductSpace.mk (pt 1)),
      IsClassMultiplicity realCircle unitCircle ((regionPoint 2 : ℂ) : OnePoint ℂ) φ (-1) := by
  obtain ⟨φ, hφ⟩ := exists_class_signed
  have hR : ((regionPoint 2 : ℂ) : OnePoint ℂ) ∈ sphereRegion 2 :=
    ⟨_, ⟨im_regionPoint_ne_zero 2, norm_regionPoint_ne_one 2, Iff.rfl, Iff.rfl⟩, rfl⟩
  exact ⟨φ, (hφ _ (iUnion_sphereRegion ▸ mem_iUnion.2 ⟨2, hR⟩) _).2 (signedWeight_of_mem hR).symm⟩

/-- The source's bigon without basepoints: with the basepoint outside, the bigon is an empty
polygon and its class is free of the basepoint. -/
theorem isEmptyPolygon_and_isWFree_bigon {i : Fin 4} (hi : i ≠ 0) :
    IsPolygonDomain realCircle unitCircle 1 (SymmetricProductSpace.mk (pt (-1)))
        (SymmetricProductSpace.mk (pt 1)) bigonWeight ∧
      IsWFree realCircle unitCircle ![((regionPoint i : ℂ) : OnePoint ℂ),
        ((regionPoint 1 : ℂ) : OnePoint ℂ)] bigonClassOne :=
  ⟨isEmptyPolygon_bigon, (isWFree_bigon_iff i).2 hi⟩

/-- The bigon is an empty embedded bigon of the circles with two basepoints exactly when neither
basepoint lies in it. -/
theorem isEmptyPolygon_bigon_iff (i : Fin 4) :
    IsEmptyPolygon realCircle unitCircle ![((regionPoint i : ℂ) : OnePoint ℂ),
        ((regionPoint 1 : ℂ) : OnePoint ℂ)] 1 (SymmetricProductSpace.mk (pt (-1)))
      (SymmetricProductSpace.mk (pt 1)) bigonWeight ↔ i ≠ 0 := by
  refine ⟨fun ⟨_, φ, hφ, hw⟩ hi => ?_, fun hi => ⟨isEmptyPolygon_bigon, bigonClassOne,
    isDomain_bigon, (isWFree_bigon_iff i).2 hi⟩⟩
  subst hi
  have hx : ((regionPoint 0 : ℂ) : OnePoint ℂ) ∈ offCurves realCircle unitCircle := by
    rw [offCurves_greatCircles]
    exact coe_mem_offCircles.2 ⟨im_regionPoint_ne_zero 0, norm_regionPoint_ne_one 0⟩
  exact one_ne_zero
    (bigonWeight_inside.symm.trans ((hw 0 _).1 ((hφ _ hx _).2 rfl)))

/-- With a fixed second point `p` the curves are the two circles and `p`. -/
theorem offCurves_addPoint (p : OnePoint ℂ) :
    offCurves (realAndPoint p) (unitAndPoint p) = offCircles \ {p} := by
  ext x
  simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, Fin.exists_fin_two,
    realAndPoint, unitAndPoint, offCircles, mem_sdiff, mem_univ, true_and, mem_singleton_iff,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  tauto

/-- With a fixed second point, the class of the bigon still has the bigon as domain. -/
theorem isDomain_bigonTwo (p : OnePoint ℂ) :
    IsDomain (realAndPoint p) (unitAndPoint p) (bigonClassTwo p) bigonWeight := by
  intro x hx n
  rw [offCurves_addPoint] at hx
  exact hasClassMultiplicity_bigonTwo_iff hx.1 hx.2 n

/-- A bigon with a further point of its generators in the interior is not empty. -/
theorem not_isEmptyPolygon_interior {p : OnePoint ℂ} (hp : p ∈ sphereRegion 0) :
    ¬ IsPolygonDomain (realAndPoint p) (unitAndPoint p) 1 (addPoint p (pt (-1)))
      (addPoint p (pt 1)) bigonWeight := by
  rintro ⟨-, -, -, -, -, h⟩
  refine h p (Or.inl ?_) ?_
  · simp [addPoint, SymmetricProductSpace.points_mk]
  · have hs : {q ∈ offCurves (realAndPoint p) (unitAndPoint p) | bigonWeight q = 1} =
        sphereRegion 0 \ {p} := by
      rw [offCurves_addPoint, ← support_bigonWeight, offCurves_greatCircles]
      ext q
      exact ⟨fun hq => ⟨⟨hq.1.1, hq.2⟩, hq.1.2⟩, fun hq => ⟨⟨hq.1.1, hq.2⟩, hq.1.2⟩⟩
    rw [hs, closure_sphereRegion_diff]
    exact interior_maximal subset_closure (isOpen_sphereRegion 0) hp

/-- Whatever the basepoints, none of three domains on the sphere is an empty embedded polygon:
the complement of a bigon, with concave corners; the combination with a coefficient minus one;
a bigon with a point of its generators inside. -/
theorem not_isEmptyPolygon_examples {k : ℕ} (w : Fin k → OnePoint ℂ) {p : OnePoint ℂ}
    (hp : p ∈ sphereRegion 0) :
    (∀ n, ¬ IsEmptyPolygon realCircle unitCircle w n (SymmetricProductSpace.mk (pt 1))
      (SymmetricProductSpace.mk (pt (-1))) complementWeight) ∧
    ¬ IsEmptyPolygon realCircle unitCircle w 1 (SymmetricProductSpace.mk (pt (-1)))
      (SymmetricProductSpace.mk (pt 1)) signedWeight ∧
    ¬ IsEmptyPolygon (realAndPoint p) (unitAndPoint p) w 1 (addPoint p (pt (-1)))
      (addPoint p (pt 1)) bigonWeight :=
  ⟨fun n h => not_isEmptyPolygon_concave n h.1, fun h => not_isEmptyPolygon_signed.2 h.1,
    fun h => not_isEmptyPolygon_interior hp h.1⟩

/-- The hypothesis of the previous test holds for the middle of the upper half disc. -/
theorem regionPoint_mem_sphereRegion :
    ((regionPoint 0 : ℂ) : OnePoint ℂ) ∈ sphereRegion 0 :=
  ⟨_, ⟨im_regionPoint_ne_zero 0, norm_regionPoint_ne_one 0, Iff.rfl, Iff.rfl⟩, rfl⟩

/-- The class of the bigon has multiplicity one inside and no other. -/
theorem isClassMultiplicity_bigon (n : ℤ) :
    IsClassMultiplicity realCircle unitCircle ((regionPoint 0 : ℂ) : OnePoint ℂ) bigonClassOne n ↔
      n = 1 := by
  have hx : ((regionPoint 0 : ℂ) : OnePoint ℂ) ∈ offCircles :=
    coe_mem_offCircles.2 ⟨im_regionPoint_ne_zero 0, norm_regionPoint_ne_one 0⟩
  exact (hasClassMultiplicity_bigonOne_iff hx n).trans (by rw [bigonWeight_inside])

/-- With a fixed point outside the bigon, on the imaginary axis, the two vertices keep their point
measure. -/
theorem pointMeasureAt_bigonTwo {s : ℂ} (hs : s = 1 ∨ s = -1) {p : ℂ} (hp : p.re = 0) :
    pointMeasureAt (realAndPoint (p : OnePoint ℂ)) (unitAndPoint (p : OnePoint ℂ)) bigonWeight
      (s : OnePoint ℂ) = 1 / 4 := by
  have hc : IsCrossingChart univ (curveUnion (realAndPoint (p : OnePoint ℂ)))
      (curveUnion (unitAndPoint (p : OnePoint ℂ))) (s : OnePoint ℂ)
      (crossingChartAt s (by rcases hs with rfl | rfl <;> simp)) := by
    rw [curveUnion, curveUnion, iUnion_realAndPoint, iUnion_unitAndPoint]
    exact isCrossingChart_union_point hs hp
  have hconst : ∀ R ∈ regions (realAndPoint (p : OnePoint ℂ)) (unitAndPoint (p : OnePoint ℂ)),
      ∀ q ∈ R, ∀ q' ∈ R, bigonWeight q = bigonWeight q' := by
    rintro _ ⟨y, -, rfl⟩ q hq q' hq'
    rw [offCurves_addPoint] at hq hq'
    have h := connectedComponentIn_mono y (sdiff_subset (s := offCircles) (t := {(p : OnePoint ℂ)}))
    obtain ⟨i, hi⟩ := mem_iUnion.1
      (iUnion_sphereRegion ▸ (connectedComponentIn_subset _ _ (h hq) : q ∈ offCircles))
    have hq'i : q' ∈ sphereRegion i := by
      rw [← connectedComponentIn_offCircles hi, ← connectedComponentIn_eq (h hq)]
      exact h hq'
    exact indicator_constant 0 (sphereRegion i)
      (by rw [regions_greatCircles]; exact mem_range_self i) q hi q' hq'i
  have hone := pointMeasureAt_indicator 0 hs
  rw [pointMeasureAt_eq hc hconst _ fun j => quadrantPoint_mem _ j]
  rw [pointMeasureAt_eq (isCrossingChart_greatCircles hs) (indicator_constant 0) _
    fun j => quadrantPoint_mem _ j] at hone
  exact hone

/-- The second point is no crossing. -/
theorem isCrossing_bigonTwo_iff {p : ℂ} (hp : p.re = 0)
    (hoff : (p : OnePoint ℂ) ∈ offCircles) {x : OnePoint ℂ} :
    IsCrossing (realAndPoint (p : OnePoint ℂ)) (unitAndPoint (p : OnePoint ℂ)) x ↔
      x = ((1 : ℂ) : OnePoint ℂ) ∨ x = ((-1 : ℂ) : OnePoint ℂ) := by
  constructor
  · rintro ⟨c, hc⟩
    have h0 := hc.2.2 0 (by simp)
    rw [hc.2.1] at h0
    rw [curveUnion, curveUnion, iUnion_realAndPoint, iUnion_unitAndPoint] at hc h0
    have hA := h0.1.2 rfl
    have hB := h0.2.2 rfl
    by_cases hx : x = (p : OnePoint ℂ)
    · exact absurd (hx ▸ hc) (not_isCrossingChart_point hoff c)
    · exact mem_both_iff.1 ⟨hA.resolve_right hx, hB.resolve_right hx⟩
  · intro hx
    obtain ⟨s, hs, rfl⟩ : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ (s : OnePoint ℂ) = x := by
      rcases hx with rfl | rfl
      · exact ⟨1, Or.inl rfl, rfl⟩
      · exact ⟨-1, Or.inr rfl, rfl⟩
    refine ⟨crossingChartAt s (by rcases hs with rfl | rfl <;> simp), ?_⟩
    rw [curveUnion, curveUnion, iUnion_realAndPoint, iUnion_unitAndPoint]
    exact isCrossingChart_union_point hs hp

/-- With the further point of its generators outside, here `2 i`, the bigon is empty. -/
theorem isEmptyPolygon_bigonTwo :
    IsPolygonDomain (realAndPoint ((2 * Complex.I : ℂ) : OnePoint ℂ))
      (unitAndPoint ((2 * Complex.I : ℂ) : OnePoint ℂ)) 1
      (addPoint ((2 * Complex.I : ℂ) : OnePoint ℂ) (pt (-1)))
      (addPoint ((2 * Complex.I : ℂ) : OnePoint ℂ) (pt 1)) bigonWeight := by
  set p : OnePoint ℂ := ((2 * Complex.I : ℂ) : OnePoint ℂ) with hp
  have hre : (2 * Complex.I).re = 0 := by simp
  have hoff : p ∈ offCircles := coe_mem_offCircles.2 ⟨by simp, by norm_num⟩
  have hout : p ∉ sphereRegion 0 := fun h => two_mul_I_notMem_closure (subset_closure h)
  have hs : {q ∈ offCurves (realAndPoint p) (unitAndPoint p) | bigonWeight q = 1} =
      {q ∈ offCurves realCircle unitCircle | bigonWeight q = 1} := by
    rw [offCurves_addPoint, offCurves_greatCircles]
    ext q
    refine ⟨fun hq => ⟨hq.1.1, hq.2⟩, fun hq => ⟨⟨hq.1, fun h => ?_⟩, hq.2⟩⟩
    have := hq.2
    rw [show q = p from h, bigonWeight, indicator_of_notMem hout] at this
    norm_num at this
  have hpm : ∀ q, IsCrossing (realAndPoint p) (unitAndPoint p) q →
      pointMeasureAt (realAndPoint p) (unitAndPoint p) bigonWeight q = 1 / 4 := fun q hq => by
    rcases (isCrossing_bigonTwo_iff hre hoff).1 hq with rfl | rfl
    · exact pointMeasureAt_bigonTwo (Or.inl rfl) hre
    · exact pointMeasureAt_bigonTwo (Or.inr rfl) hre
  obtain ⟨-, h01, hdisc, henc, -, hint⟩ := isEmptyPolygon_bigon
  refine ⟨⟨_, isDomain_bigonTwo p⟩, fun q _ => ?_, hs.symm ▸ hdisc, ?_,
    fun q hq => by rw [hpm q hq]; norm_num, fun q hq => ?_⟩
  · by_cases h : q ∈ sphereRegion 0 <;> simp [bigonWeight, indicator, h]
  · rw [← henc]
    congr 1
    ext q
    rw [mem_ofPred_eq, mem_ofPred_eq, isCrossing_bigonTwo_iff hre hoff,
      isCrossing_greatCircles_iff]
    refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, hpm q ((isCrossing_bigonTwo_iff hre hoff).2 h.1)⟩⟩
    rcases h.1 with rfl | rfl
    · exact pointMeasureAt_indicator 0 (Or.inl rfl)
    · exact pointMeasureAt_indicator 0 (Or.inr rfl)
  · rw [hs]
    simp only [addPoint, SymmetricProductSpace.points_mk, Multiset.mem_coe, List.mem_ofFn] at hq
    rcases hq with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> fin_cases k
    · exact hint _ (Or.inl (by simp [SymmetricProductSpace.points_mk]))
    · rw [support_bigonWeight]
      exact fun h => two_mul_I_notMem_closure (interior_subset h)
    · exact hint _ (Or.inr (by simp [SymmetricProductSpace.points_mk]))
    · rw [support_bigonWeight]
      exact fun h => two_mul_I_notMem_closure (interior_subset h)

/-- With a small circle about `i / 2` as a further curve beside the real circle, and its left point
as one beside the unit circle, the curves are the two circles and the small one. -/
theorem offCurves_annulus : offCurves realAndCircle (unitAndPoint (holePoint : OnePoint ℂ)) =
    offCircles \ ((↑) : ℂ → OnePoint ℂ) '' sphere (Complex.I / 2) (1 / 4) := by
  have hq : (holePoint : OnePoint ℂ) ∈
      ((↑) : ℂ → OnePoint ℂ) '' sphere (Complex.I / 2) (1 / 4) := ⟨_, holePoint_mem, rfl⟩
  rw [offCurves, curveUnion, curveUnion, iUnion_realAndCircle, iUnion_unitAndPoint]
  ext x
  simp only [offCircles, mem_compl_iff, mem_union, mem_singleton_iff, mem_sdiff, mem_univ, true_and]
  constructor
  · exact fun h => ⟨fun h' => h (h'.imp Or.inl Or.inl), fun h' => h (Or.inl (Or.inr h'))⟩
  · rintro ⟨h1, h2⟩ ((h | h) | (h | h))
    exacts [h1 (Or.inl h), h2 h, h1 (Or.inr h), h2 (h ▸ hq)]

/-- The upper half disc without the small disc has two vertices, both convex. -/
theorem vertices_annulus :
    {p | IsCrossing realAndCircle (unitAndPoint (holePoint : OnePoint ℂ)) p} =
        {((1 : ℂ) : OnePoint ℂ), ((-1 : ℂ) : OnePoint ℂ)} ∧
      ∀ p, IsCrossing realAndCircle (unitAndPoint (holePoint : OnePoint ℂ)) p →
        pointMeasureAt realAndCircle (unitAndPoint (holePoint : OnePoint ℂ)) annulusWeight p =
          1 / 4 := by
  have hcr : ∀ {p}, IsCrossing realAndCircle (unitAndPoint (holePoint : OnePoint ℂ)) p →
      p = ((1 : ℂ) : OnePoint ℂ) ∨ p = ((-1 : ℂ) : OnePoint ℂ) := fun ⟨_, hc⟩ =>
    eq_of_isCrossingChart_annulus hc
  refine ⟨Subset.antisymm (fun p hp => hcr hp) fun p hp => ?_, fun p hp => ?_⟩
  · rcases hp with rfl | rfl
    · exact (exists_isCrossingChart_annulus (Or.inl rfl)).imp fun _ ⟨_, hc, _⟩ => hc
    · exact (exists_isCrossingChart_annulus (Or.inr rfl)).imp fun _ ⟨_, hc, _⟩ => hc
  · obtain ⟨s, hs, rfl⟩ : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ (s : OnePoint ℂ) = p := by
      rcases hcr hp with rfl | rfl
      exacts [⟨1, Or.inl rfl, rfl⟩, ⟨-1, Or.inr rfl, rfl⟩]
    have h : ∑ j, annulusWeight (quadrantPoint (crossingChart hp) j) = 1 :=
      sum_annulusWeight_quarters hs (Classical.choose_spec hp)
    rw [pointMeasureAt, dif_pos hp, ← Int.cast_sum, h, Int.cast_one]

/-- A bigon with a hole is no empty polygon, whatever the basepoints: it is the domain of a class,
with coefficients zero and one, two convex vertices and no point of the generators inside, but an
annulus and no disc. -/
theorem not_isEmptyPolygon_annulus :
    (∃ φ : WhitneyClass (torus realAndCircle) (torus (unitAndPoint (holePoint : OnePoint ℂ)))
        (addPoint (holePoint : OnePoint ℂ) (pt (-1))) (addPoint (holePoint : OnePoint ℂ) (pt 1)),
      IsDomain realAndCircle (unitAndPoint (holePoint : OnePoint ℂ)) φ annulusWeight) ∧
    ∀ {k : ℕ} (w : Fin k → OnePoint ℂ) (n : ℕ),
      ¬ IsEmptyPolygon realAndCircle (unitAndPoint (holePoint : OnePoint ℂ)) w n
        (addPoint (holePoint : OnePoint ℂ) (pt (-1))) (addPoint (holePoint : OnePoint ℂ) (pt 1))
        annulusWeight := by
  refine ⟨exists_class_annulus.imp fun φ hφ p hp => hφ p (offCurves_annulus ▸ hp), ?_⟩
  rintro k w n ⟨⟨-, -, ⟨e⟩, -⟩, -⟩
  rw [offCurves_annulus, support_annulusWeight] at e
  exact isEmpty_closure_annulusRegion_homeomorph.false e

end GreatCircles

section TorusSquare

open TorusCross TorusCircles

/-- One region with four quarters at the one crossing has four corners and Euler measure zero. -/
theorem eulerMeasure_torusSquare (u v : Circle) :
    cornerCount (range ∘ meridianCurve v) (range ∘ longitudeCurve u)
        (offCurves (range ∘ meridianCurve v) (range ∘ longitudeCurve u)) = 4 ∧
      eulerMeasure (range ∘ meridianCurve v) (range ∘ longitudeCurve u)
        ((offCurves (range ∘ meridianCurve v) (range ∘ longitudeCurve u)).indicator 1) = 0 := by
  have h : IsPolygonRegion univ (curveUnion (range ∘ meridianCurve v))
      (curveUnion (range ∘ longitudeCurve u)) 4
      (offCurves (range ∘ meridianCurve v) (range ∘ longitudeCurve u)) := by
    rw [offCurves_eq]
    exact isPolygonRegion_cross u v
  exact ⟨cornerCount_eq h, eulerMeasure_square h⟩

/-- The point measure of the square at its crossing is one: all four quarters. -/
theorem pointMeasureAt_torusSquare (u v : Circle) :
    pointMeasureAt (range ∘ meridianCurve v) (range ∘ longitudeCurve u) (fun _ => 1)
      (AngleTorus.mk u v) = 1 := by
  have h : IsCrossing (range ∘ meridianCurve v) (range ∘ longitudeCurve u) (AngleTorus.mk u v) :=
    ⟨_, isCrossingChart_crossChart u v⟩
  exact_mod_cast pointMeasureAt_const h 1

end TorusSquare

section HalfPlane

open HalfDisc

/-- In the half-plane the middle ray and its part near the edge have one boundary crossing, where
they start. -/
theorem isBoundaryCrossing_part_iff {A : Set (EuclideanHalfSpace 2)} (hA : A ⊆ ray)
    (hA' : ∀ v ∈ ray, ‖v.val‖ < 1 → v ∈ A) {p : EuclideanHalfSpace 2} :
    IsBoundaryCrossing (fun _ : Fin 1 => A) (fun _ => ∅) p ↔ p = 0 := by
  have hu : curveUnion (fun _ : Fin 1 => A) ∪ curveUnion (fun _ : Fin 1 => ∅) = A := by
    rw [curveUnion_fin_one, curveUnion_fin_one, union_empty]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := mem_of_isBoundaryCrossing h
    rw [hu] at h2
    rw [TopManifold.boundary_halfSpace] at h1
    exact Subtype.ext (PiLp.ext fun i => by fin_cases i <;> [exact h1; exact hA h2])
  · rintro rfl
    exact ⟨planeChart, hu.symm ▸ ⟨rfl, rfl, fun v hv => ⟨fun h => hA h, fun h => hA' v h hv⟩⟩⟩

/-- The ray orthogonal to the edge of the half-plane has one boundary crossing, where it starts:
points of the edge off the ray are none, and points of the ray off the edge neither. -/
theorem isBoundaryCrossing_ray_iff (p : EuclideanHalfSpace 2) : IsBoundaryCrossing
    (fun _ : Fin 1 => {v : EuclideanHalfSpace 2 | v.val 1 = 0}) (fun _ => ∅) p ↔ p = 0 :=
  isBoundaryCrossing_part_iff (A := ray) subset_rfl fun _ hv _ => hv

/-- The half-plane cut by a ray orthogonal to its edge: each of the two quarter-planes has one
corner, where the ray starts, and so Euler measure three quarters. -/
theorem eulerMeasure_quarterPlane (j : Fin 2) :
    eulerMeasure (fun _ : Fin 1 => {v : EuclideanHalfSpace 2 | v.val 1 = 0}) (fun _ => ∅)
      ({v | 0 < (-1 : ℝ) ^ j.val * v.val 1}.indicator 1) = 3 / 4 := by
  change eulerMeasure (fun _ : Fin 1 => ray) _ ((side j).indicator 1) = _
  have h0 : IsBoundaryCrossingChart (curveUnion (fun _ : Fin 1 => ray) ∪
      curveUnion (fun _ : Fin 1 => ∅)) 0 planeChart := by
    rw [curveUnion_fin_one, curveUnion_fin_one, union_empty]
    exact ⟨rfl, rfl, fun _ _ => Iff.rfl⟩
  have hp := fun p => (isBoundaryCrossing_ray_iff p).1
  have hR : side j ∈ regions (fun _ : Fin 1 => ray) (fun _ => ∅) := by
    rw [regions, offCurves, curveUnion_fin_one, curveUnion_fin_one, union_empty, components_ray]
    exact mem_range_self j
  have := contractibleSpace_side j
  have : IsEmpty {p // IsCrossing (fun _ : Fin 1 => ray) (fun _ => ∅) p} :=
    ⟨fun p => not_isCrossing_empty p.2⟩
  have hcount : cornerCount (fun _ : Fin 1 => ray) (fun _ => ∅) (side j) = 1 := by
    rw [cornerCount_eq_of_charts hR (fun p => Classical.choose_spec p.2)
      (c' := fun _ => planeChart) fun p => by rw [hp p p.2]; exact h0]
    rw [eq_empty_of_isEmpty {e : _ × ZMod 4 | _}, ncard_empty, zero_add, ncard_eq_one]
    refine ⟨(⟨0, _, h0⟩, j), ext fun e => ?_⟩
    have he : boundaryQuadrantPoint planeChart e.2 ∈ side e.2 := by
      obtain ⟨w, hw, h⟩ := boundaryQuadrantPoint_mem planeChart e.2
      exact h ▸ hw.2
    constructor
    · exact fun h => Prod.ext (Subtype.ext (hp e.1 e.1.2)) (eq_of_mem_side he h)
    · rintro rfl
      exact he
  rw [eulerMeasure_region hR, hcount,
    AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_contractible]
  norm_num

/-- The half-plane cut along a slit that starts at its edge: one region with two corners, so that
its Euler measure is one half.  At the end of the slit in the interior there is no corner. -/
theorem eulerMeasure_slit (n : ℤ) :
    eulerMeasure (fun _ : Fin 1 => {v : EuclideanHalfSpace 2 | v.val 1 = 0 ∧ v.val 0 ≤ 1})
      (fun _ => ∅) (fun _ => n) = n / 2 := by
  change eulerMeasure (fun _ : Fin 1 => slit) _ _ = _
  have hp : ∀ p, IsBoundaryCrossing (fun _ : Fin 1 => slit) (fun _ => ∅) p ↔ p = 0 := fun _ =>
    isBoundaryCrossing_part_iff (A := slit) (fun _ hv => hv.1) fun v hv h =>
      ⟨hv, (le_abs_self _).trans ((PiLp.norm_apply_le v.val 0).trans h.le)⟩
  have hoff : offCurves (fun _ : Fin 1 => slit) (fun _ => ∅) = slitᶜ := by
    rw [offCurves, curveUnion_fin_one, curveUnion_fin_one, union_empty]
  have := contractibleSpace_compl_slit
  have hne : slitᶜ.Nonempty := nonempty_coe_sort.1 inferInstance
  have hconn : IsPreconnected slitᶜ := isPreconnected_iff_preconnectedSpace.2 inferInstance
  have hreg : regions (fun _ : Fin 1 => slit) (fun _ => ∅) = {slitᶜ} := by
    rw [regions, hoff]
    exact (image_congr fun v hv => hconn.connectedComponentIn hv).trans (hne.image_const _)
  have : IsEmpty {p // IsCrossing (fun _ : Fin 1 => slit) (fun _ => ∅) p} :=
    ⟨fun p => not_isCrossing_empty p.2⟩
  have : Unique {p // IsBoundaryCrossing (fun _ : Fin 1 => slit) (fun _ => ∅) p} :=
    ⟨⟨0, (hp 0).2 rfl⟩, fun p => Subtype.ext ((hp p).1 p.2)⟩
  have hcount : cornerCount (fun _ : Fin 1 => slit) (fun _ => ∅) slitᶜ = 2 := by
    rw [← hoff, cornerCount_offCurves, Nat.card_of_isEmpty, Nat.card_unique]
  rw [eulerMeasure, hreg, finsum_mem_singleton, hcount, regionValue, dif_pos hne,
    AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_contractible]
  push_cast
  ring

end HalfPlane

section Annulus

open Annulus

/-- The boundary crossings of the arc in the annulus are its two ends, also when curves in the
interior are there. -/
theorem isBoundaryCrossing_arc_iff {B : Set Surface} (hB : B ⊆ core) {p : Surface} :
    IsBoundaryCrossing (fun _ : Fin 1 => arc) (fun _ => B) p ↔ ∃ upper, p = endPoint upper := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := mem_of_isBoundaryCrossing h
    rw [curveUnion_fin_one, curveUnion_fin_one] at h2
    rw [boundary_surface] at h1
    have h3 : p.1 = 0 := h2.resolve_right fun h => by
      have := hB h
      rcases h1 with h1 | h1 <;> norm_num [core, h1] at this
    exact h1.elim (fun h => ⟨false, Prod.ext h3 h⟩) fun h => ⟨true, Prod.ext h3 h⟩
  · rintro ⟨upper, rfl⟩
    exact ⟨endChart upper, by
      rw [curveUnion_fin_one, curveUnion_fin_one]; exact endChart_spec upper hB⟩

/-- The arc and the circle in the middle of the annulus have one crossing. -/
theorem isCrossing_arc_core_iff {p : Surface} :
    IsCrossing (fun _ : Fin 1 => arc) (fun _ => core) p ↔ p = crossing := by
  constructor
  · rintro ⟨c, hc⟩
    have h0 := hc.2.2 0 (by simp)
    rw [hc.2.1, curveUnion_fin_one, curveUnion_fin_one] at h0
    exact Prod.ext (h0.1.2 rfl) (Subtype.ext (h0.2.2 rfl))
  · rintro rfl
    exact ⟨_, by rw [curveUnion_fin_one, curveUnion_fin_one]; exact isCrossingChart_middleChart⟩

/-- The annulus cut along the arc and the circle in the middle has two regions, each a rectangle
with two corners at the crossing and two at an end of the arc, so of Euler measure zero. -/
theorem eulerMeasure_rectangle (upper : Bool) :
    cornerCount (fun _ : Fin 1 => arc) (fun _ => core) (slab (half upper)) = 4 ∧
      eulerMeasure (fun _ : Fin 1 => arc) (fun _ => core)
        ((slab (half upper)).indicator 1) = 0 := by
  have hu (A : Set Surface) : curveUnion (fun _ : Fin 1 => A) = A := curveUnion_fin_one _
  have := contractibleSpace_slab (convex_half upper) (half_nonempty upper)
  obtain ⟨y, hy⟩ : (slab (half upper)).Nonempty := nonempty_coe_sort.1 inferInstance
  have hR : slab (half upper) ∈ regions (fun _ : Fin 1 => arc) (fun _ => core) := by
    have h := connectedComponentIn_arc_core hy
    rw [regions, offCurves, hu, hu]
    exact ⟨y, connectedComponentIn_subset _ _ (h.symm ▸ hy), h⟩
  have hcount : cornerCount (fun _ : Fin 1 => arc) (fun _ => core) (slab (half upper)) = 4 := by
    have hc : ∀ p : {p // IsCrossing (fun _ : Fin 1 => arc) (fun _ => core) p}, IsCrossingChart univ
        (curveUnion fun _ : Fin 1 => arc) (curveUnion fun _ : Fin 1 => core) p.1
          ((Homeomorph.Set.univ Surface).toOpenPartialHomeomorph.trans middleChart) := fun p => by
      rw [hu, hu, isCrossing_arc_core_iff.1 p.2]
      exact isCrossingChart_middleChart
    choose side hside using fun p : {p // IsBoundaryCrossing (fun _ : Fin 1 => arc)
      (fun _ => core) p} => (isBoundaryCrossing_arc_iff subset_rfl).1 p.2
    rw [cornerCount_eq_of_charts hR hc (c' := fun p => endChart (side p)) fun p => by
      rw [hu, hu, hside p]; exact endChart_spec (side p) subset_rfl]
    have hP : {e : {p // IsCrossing (fun _ : Fin 1 => arc) (fun _ => core) p} × ZMod 4 |
        quadrantPoint ((Homeomorph.Set.univ Surface).toOpenPartialHomeomorph.trans middleChart)
          e.2 ∈ slab (half upper)} =
            {(⟨crossing, isCrossing_arc_core_iff.2 rfl⟩, if upper then 0 else 1),
              (⟨crossing, isCrossing_arc_core_iff.2 rfl⟩, if upper then 3 else 2)} := by
      ext ⟨p, j⟩
      have hp : p = ⟨crossing, isCrossing_arc_core_iff.2 rfl⟩ :=
        Subtype.ext (isCrossing_arc_core_iff.1 p.2)
      have hz : ‖(1 + Complex.I) / 2 * Complex.I ^ j.val‖ < 1 := by
        rw [norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one, Complex.norm_def,
          Real.sqrt_lt' one_pos]
        norm_num [Complex.normSq_apply]
      refine Iff.trans (middlePoint_mem_slab_iff hz ?_ upper) ?_ <;>
        rcases quarter_cases j with rfl | rfl | rfl | rfl <;> cases upper <;>
        norm_num [hp, pow_succ, show (1 : ZMod 4).val = 1 from rfl,
          show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl] <;> decide
    have hQ : {e : {p // IsBoundaryCrossing (fun _ : Fin 1 => arc) (fun _ => core) p} × Fin 2 |
        boundaryQuadrantPoint (endChart (side e.1)) e.2 ∈ slab (half upper)} =
          {(⟨endPoint upper, (isBoundaryCrossing_arc_iff subset_rfl).2 ⟨upper, rfl⟩⟩, 0),
            (⟨endPoint upper, (isBoundaryCrossing_arc_iff subset_rfl).2 ⟨upper, rfl⟩⟩, 1)} := by
      ext ⟨p, j⟩
      obtain ⟨w, hw, h⟩ := boundaryQuadrantPoint_mem (endChart (side p)) j
      have hp : p = ⟨endPoint upper, (isBoundaryCrossing_arc_iff subset_rfl).2 ⟨upper, rfl⟩⟩ ↔
          side p = upper := by
        rw [Subtype.ext_iff, hside p]
        cases upper <;> cases side p <;> simp [endPoint]
      rw [mem_ofPred_eq, ← h,
        endChart_symm_mem_slab_iff hw.1 (HalfDisc.notMem_ray_of_mem_side hw.2), ← hp]
      fin_cases j <;> simp
    rw [hP, hQ, ncard_pair, ncard_pair]
    · simp
    · cases upper <;> simp <;> decide
  refine ⟨hcount, ?_⟩
  rw [eulerMeasure_region hR, hcount,
    AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_contractible]
  norm_num

/-- The annulus cut along the arc alone is one region, with two corners at either end of the arc:
its Euler measure is zero, the Euler characteristic of the annulus. -/
theorem eulerMeasure_annulus_arc (n : ℤ) :
    eulerMeasure (fun _ : Fin 1 => arc) (fun _ => ∅) (fun _ => n) = 0 := by
  have hoff : offCurves (fun _ : Fin 1 => arc) (fun _ => ∅) = arcᶜ := by
    rw [offCurves, curveUnion_fin_one, curveUnion_fin_one, union_empty]
  have := contractibleSpace_slab convex_univ univ_nonempty
  have : IsEmpty {p // IsCrossing (fun _ : Fin 1 => arc) (fun _ => ∅) p} :=
    ⟨fun p => not_isCrossing_empty p.2⟩
  have hcount : cornerCount (fun _ : Fin 1 => arc) (fun _ => ∅) (slab univ) = 4 := by
    have hset : {p | IsBoundaryCrossing (fun _ : Fin 1 => arc) (fun _ => ∅) p} =
        {endPoint false, endPoint true} :=
      ext fun p => (isBoundaryCrossing_arc_iff (empty_subset _)).trans (by simp)
    rw [← compl_arc, ← hoff, cornerCount_offCurves, Nat.card_of_isEmpty]
    change 0 * 4 + Nat.card ↥{p | IsBoundaryCrossing (fun _ : Fin 1 => arc) (fun _ => ∅) p} * 2 = 4
    rw [hset, Nat.card_coe_set_eq, ncard_pair (by simp [endPoint])]
  rw [eulerMeasure, regions, hoff, components_arc, finsum_mem_singleton, hcount,
    AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_contractible]
  norm_num

end Annulus

section Bordered

open CompactSurface BorderedFloer BorderedFloer.AnalyticDiagramTest

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- On the compact surface of a bordered diagram a region has the quarters at the crossings of the
diagram as corners, and one more on either side of every end of an arc. -/
theorem cornerCount_compactSurface {R : Set H.Surface}
    (hR : R ∈ regions (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet)) :
    cornerCount (alpha H) (beta H) ((↑) ⁻¹' R) =
      cornerCount (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) R +
        (ncard {q : Fin (4 * k) | H.sectorPoint q.castSucc ∈ R} +
          ncard {q : Fin (4 * k) | H.sectorPoint q.succ ∈ R}) := by
  have h0 : ∀ p : {p // IsCrossing (fun _ : Fin 1 => H.alphaSet) (fun _ => H.betaSet) p},
      IsCrossingChart univ (curveUnion fun _ : Fin 1 => H.alphaSet)
        (curveUnion fun _ : Fin 1 => H.betaSet) p.1 (crossingChart p.2) := fun p =>
    Classical.choose_spec p.2
  have h1 := h0
  rw [(EmbeddedDomain.curveUnion_curves H).1, (EmbeddedDomain.curveUnion_curves H).2] at h1
  choose c hc hcorner using fun p : {p : surface H // IsCrossing (alpha H) (beta H) p} =>
    exists_isCrossingChart_preimage (h1 (crossingEquiv p))
  choose e he h0e hA hside using exists_endChart (H := H)
  obtain ⟨x, hx, hRx⟩ := FloerTheory.BorderedNice.exists_eq_component hR
  rw [cornerCount_eq_of_charts (bijOn_regions.mapsTo hR)
    (fun p => by rw [curveUnion_eq.1, curveUnion_eq.2]; exact hc p)
    (c' := fun p => e (endEquiv.symm p)) (fun p => by
      rw [curveUnion_eq.1, curveUnion_eq.2, ← preimage_union]
      exact ⟨he _, (h0e _).trans (congrArg Subtype.val (endEquiv.apply_symm_apply p)), hA _⟩),
    cornerCount_eq_crossings]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    refine Nat.card_congr ((crossingEquiv.prodCongr (Equiv.refl _)).subtypeEquiv fun d => ?_)
    have hd := hcorner d.1 d.2
    refine Iff.trans ⟨fun h => ?_, fun h => h hd⟩
      (quadrantPoint_mem_region_iff (h0 (crossingEquiv d.1)) d.2 hR).symm
    obtain ⟨y, -, rfl⟩ := mem_regions_iff.1 hR
    exact ((h0 (crossingEquiv d.1)).cornerSet_subset_iff d.2 y).2 ⟨_, hd, h⟩
  · have hset : {d : {p // IsBoundaryCrossing (alpha H) (beta H) p} × Fin 2 |
        boundaryQuadrantPoint (e (endEquiv.symm d.1)) d.2 ∈ ((↑) ⁻¹' R : Set (surface H))} =
        (fun q => (endEquiv q, 0)) '' {q | H.sectorPoint q.castSucc ∈ R} ∪
          (fun q => (endEquiv q, 1)) '' {q | H.sectorPoint q.succ ∈ R} := by
      ext ⟨p, j⟩
      obtain ⟨q, rfl⟩ := endEquiv.surjective p
      have h := hside q j x
      rw [← hRx] at h
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;> simpa using h
    rw [hset, ncard_union_eq, ncard_image_of_injective, ncard_image_of_injective]
    · exact fun q q' h => endEquiv.injective (congrArg Prod.fst h)
    · exact fun q q' h => endEquiv.injective (congrArg Prod.fst h)
    · rw [disjoint_left]
      rintro _ ⟨q, -, rfl⟩ ⟨q', -, h⟩
      exact absurd (congrArg Prod.snd h) (by simp)

/-- **Bordered diagrams.**  The Euler measure of a domain on the compact surface with boundary of a
bordered diagram is the one that the diagram gives on the surface with the puncture filled in. -/
theorem eulerMeasure_compactSurface {n : H.Surface → ℤ}
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a) :
    eulerMeasure (alpha H) (beta H) (fun x => n x) = H.eulerMeasure n := by
  classical
  rw [FloerTheory.BorderedNice.eulerMeasure_eq_sum hn, eulerMeasure,
    ← finsum_mem_eq_finite_toFinset_sum]
  symm
  refine finsum_mem_eq_of_bijOn _ bijOn_regions fun R hR => ?_
  have hcard (f : Fin (4 * k) → H.Surface) :
      ncard {q | f q ∈ R} = (Finset.univ.filter fun q => f q ∈ R).card := by
    rw [← Set.ncard_coe_finset, Finset.coe_filter_univ]
  obtain ⟨x, hx, hRx⟩ := FloerTheory.BorderedNice.exists_eq_component hR
  have hy : push H 1 x ∈ R := hRx ▸ push_mem_component (mem_connectedComponentIn hx) (by simp)
  have hconst : ∀ q ∈ R, ∀ q' ∈ R, n q = n q' := fun q hq q' hq' => by
    rw [hRx] at hq hq'
    rw [hn x hx q hq, hn x hx q' hq']
  have hval : regionValue (fun x : surface H => n x) ((↑) ⁻¹' R) = regionValue n R :=
    (regionValue_eq (S := surface H) (R := Subtype.val ⁻¹' R)
      (p := ⟨push H 1 x, push_one_mem (ne_puncture hx)⟩) hy
      fun q hq => hconst q hq _ hy).trans (regionValue_eq hy fun q hq => hconst q hq _ hy).symm
  rw [hval, cornerCount_compactSurface hR, FloerTheory.BorderedNice.regionMeasure, hcard, hcard]
  subst hRx
  rw [eulerCharacteristic_preimage]
  push_cast
  ring

/-- On the standard diagram of the solid torus half of the square is a disc with two corners at the
crossing and four on the boundary, so its Euler measure is `-1 / 2`. -/
theorem eulerMeasure_solidTorus : eulerMeasure (alpha solidTorus) (beta solidTorus)
    (fun x => RectangleCurve.multiplicity x) = -1 / 2 :=
  (eulerMeasure_compactSurface RectangleCurve.isDomain_rectangle.1).trans
    RectangleCurve.eulerMeasure_rectangle

/-- On the diagram of the torus with a diagonal circle half of the square is a disc with two corners
at crossings and two on the boundary, so its Euler measure is zero. -/
theorem eulerMeasure_diagonalTorus : eulerMeasure (alpha diagonalTorus) (beta diagonalTorus)
    (fun x => TriangleCurve.multiplicity x) = 0 :=
  (eulerMeasure_compactSurface TriangleCurve.isDomain_triangle.1).trans
    TriangleCurve.eulerMeasure_triangle

open RectangleCurve ConformalRectangle

/-- The lower and the upper half of the square, on the torus. -/
def half (upper : Bool) : Set solidTorus.Surface :=
  AngleTorus.proj '' if upper then upperRect else openRect

/-- The halves are the regions of the standard diagram of the solid torus, and discs. -/
theorem half_spec (upper : Bool) : half upper ∈
    regions (fun _ : Fin 1 => solidTorus.alphaSet) (fun _ : Fin 1 => solidTorus.betaSet) ∧
      AlgebraicTopology.eulerCharacteristic ↥(half upper) = 1 := by
  have hπ := Real.pi_pos
  obtain ⟨T, hT, hhalf, z, hz⟩ : ∃ T, (T = openRect ∨ T = upperRect) ∧
      half upper = AngleTorus.proj '' T ∧ T.Nonempty := by
    cases upper
    · exact ⟨_, Or.inl rfl, rfl, ⟨Real.pi, -Real.pi / 2⟩, ⟨hπ, by simp only; linarith⟩,
        by simp only; linarith, by simp only; linarith⟩
    · exact ⟨_, Or.inr rfl, rfl, ⟨Real.pi, Real.pi / 2⟩, ⟨hπ, by simp only; linarith⟩,
        by simp only; linarith, by simp only; linarith⟩
  rw [hhalf]
  refine ⟨⟨AngleTorus.proj z, ?_, ?_⟩, EmbeddedDomain.eulerCharacteristic_proj (pieces_spec hT).1
    (pieces_spec hT).2.1 ⟨z, hz⟩ (pieces_spec hT).2.2.1⟩ <;> rw [BorderedFloer.offCurves_eq]
  · exact (pieces_spec hT).2.2.2 ⟨z, hz, rfl⟩
  · exact connectedComponentIn_piece hT ⟨z, hz, rfl⟩

/-- The standard diagram of the solid torus has no other regions. -/
theorem regions_solidTorus : regions (fun _ : Fin 1 => solidTorus.alphaSet)
    (fun _ : Fin 1 => solidTorus.betaSet) = {half false, half true} := by
  refine Subset.antisymm (fun R hR => ?_) (pair_subset (half_spec _).1 (half_spec _).1)
  obtain ⟨x, hx, rfl⟩ := FloerTheory.BorderedNice.exists_eq_component hR
  exact (exists_piece hx).imp (connectedComponentIn_piece (Or.inl rfl))
    (connectedComponentIn_piece (Or.inr rfl))

/-- The whole torus without a disc has the Euler measure `-1`, which is its Euler characteristic. -/
theorem eulerMeasure_solidTorus_one :
    eulerMeasure (alpha solidTorus) (beta solidTorus) (fun _ => 1) = -1 := by
  have hsum : ∑ᶠ R ∈ regions (alpha solidTorus) (beta solidTorus),
      (AlgebraicTopology.eulerCharacteristic ↥R : ℚ) = 2 := by
    rw [← finsum_mem_eq_of_bijOn (f := fun R : Set solidTorus.Surface =>
      (AlgebraicTopology.eulerCharacteristic ↥R : ℚ)) _ bijOn_regions fun R hR => ?_,
      regions_solidTorus, finsum_mem_pair, (half_spec _).2, (half_spec _).2]
    · norm_num
    · obtain ⟨x, hx, h⟩ := (half_spec false).1
      have hne : (half false).Nonempty := h ▸ ⟨x, mem_connectedComponentIn hx⟩
      exact disjoint_pieces.ne hne.ne_empty
    · obtain ⟨x, hx, rfl⟩ := FloerTheory.BorderedNice.exists_eq_component hR
      rw [eulerCharacteristic_preimage]
  have hcross : Nat.card {p // IsCrossing (alpha solidTorus) (beta solidTorus) p} = 1 := by
    rw [Nat.card_congr crossingEquiv, Nat.card_eq_one_iff_exists]
    refine ⟨⟨SolidTorusCrossing.point, EmbeddedDomain.isCrossing_of_chart solidTorus
      SolidTorusCrossing.isCrossingChart⟩, fun p => Subtype.ext ?_⟩
    obtain ⟨hA, hB⟩ := EmbeddedDomain.mem_of_isCrossing solidTorus p.2
    have h2 := (mem_alphaSet_iff _).2.1 hB
    exact Prod.ext (((mem_alphaSet_iff _).1.1 hA).resolve_right fun h =>
      exp_pi_ne_one (h2.symm.trans h)) h2
  have : Finite {p // IsCrossing (alpha solidTorus) (beta solidTorus) p} :=
    Nat.finite_of_card_ne_zero (by rw [hcross]; exact one_ne_zero)
  have : Finite {p // IsBoundaryCrossing (alpha solidTorus) (beta solidTorus) p} :=
    Finite.of_equiv _ endEquiv
  have hfin : (regions (alpha solidTorus) (beta solidTorus)).Finite :=
    bijOn_regions.image_eq ▸ (BorderedFloer.finite_regions (H := solidTorus)).image _
  rw [eulerMeasure_one hfin, hsum, hcross, Nat.card_congr endEquiv.symm, Nat.card_fin]
  norm_num

end Bordered

section Diagrams

open scoped Manifold

/-- On a pointed diagram every point common to the two families is a crossing: no point of a
generator falls under the default value of the point measure. -/
theorem isCrossing_of_mem (D : PointedDiagram) {p : D.Surface}
    (hp : p ∈ curveUnion (range ∘ D.lower) ∩ curveUnion (range ∘ D.upper)) :
    IsCrossing (range ∘ D.lower) (range ∘ D.upper) p := by
  obtain ⟨hp₁, hp₂⟩ := hp
  obtain ⟨i, s, hs⟩ := mem_iUnion.1 hp₁
  obtain ⟨j, t, ht⟩ := mem_iUnion.1 hp₂
  obtain ⟨θ, rfl⟩ := CurveFamily.isQuotientMap_exp.surjective s
  obtain ⟨φ, rfl⟩ := CurveFamily.isQuotientMap_exp.surjective t
  have ha := Diag.isCurveFamily_of_isSmoothEmbedding D.lower_isSmoothEmbedding D.lower_disjoint
  have hb := Diag.isCurveFamily_of_isSmoothEmbedding D.upper_isSmoothEmbedding D.upper_disjoint
  obtain ⟨r, σ, Ψ, -, -, -, -, hΨ, -, -, -, hax⟩ := exists_straightening_crossing one_ne_zero
    ha hb D.transverse ha.contMDiff hb.contMDiff (i := i) (j := j) (θ := θ) (φ := φ)
    (hs.trans ht.symm) Filter.univ_mem
  refine ⟨CornerChart.onUniv Ψ, ?_⟩
  have hps := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
  rwa [hs] at hps

/-- Every point of a generator of a pointed diagram is a crossing. -/
theorem isCrossing_of_mem_generator (D : PointedDiagram) (x : D.Generator) {p : D.Surface}
    (hp : p ∈ SymmetricProductSpace.points x.1) :
    IsCrossing (range ∘ D.lower) (range ∘ D.upper) p := by
  obtain ⟨⟨q, hq, h⟩, q', hq', h'⟩ := x.2
  obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 (h ▸ hp)
  obtain ⟨k', hk'⟩ := SymmetricProductSpace.mem_points_mk.1 (h' ▸ hp)
  exact isCrossing_of_mem D ⟨mem_iUnion.2 ⟨k, hq k⟩, mem_iUnion.2 ⟨k', hk' ▸ hq' k'⟩⟩

/-- A region of a pointed diagram has an even number of corners: round its boundary the two
families of circles take turns. -/
theorem even_cornerCount (D : PointedDiagram) {R : Set D.Surface}
    (hR : R ∈ regions (range ∘ D.lower) (range ∘ D.upper)) :
    Even (cornerCount (range ∘ D.lower) (range ∘ D.upper) R) :=
  FurtherTheory.DomainMeasures.even_cornerCount D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses hR

/-- On a pointed diagram twice an Euler measure is an integer. -/
theorem exists_int_two_mul_eulerMeasure (D : PointedDiagram) (f : D.Surface → ℤ) :
    ∃ m : ℤ, 2 * eulerMeasure (range ∘ D.lower) (range ∘ D.upper) f = m := by
  refine finsum_mem_induction (fun q : ℚ => ∃ m : ℤ, 2 * q = m) ⟨0, by simp⟩ ?_ ?_
  · rintro x y ⟨m, hm⟩ ⟨m', hm'⟩
    exact ⟨m + m', by push_cast; rw [mul_add, hm, hm']⟩
  · intro R hR
    obtain ⟨c, hc⟩ := even_cornerCount D hR
    refine ⟨regionValue f R * (2 * AlgebraicTopology.eulerCharacteristic ↥R - (c : ℤ)), ?_⟩
    rw [hc]
    push_cast
    ring

/-- The index formula: on a pointed diagram the Maslov index of a class of disks between two
generators is the Euler measure of its domain plus the point measures at both ends. -/
theorem maslovIndex_eq (D : PointedDiagram) (x y : D.Generator)
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1} {μ : ℤ}
    {f : D.Surface → ℤ} (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) :
    (μ : ℚ) = eulerMeasure (range ∘ D.lower) (range ∘ D.upper) f +
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) f x.1 +
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) f y.1 :=
  D.maslovIndex_eq_measures x y hμ hf

/-- On a pointed diagram the domain of a class is constant on every region, so the choices of a
point in a region and in a quarter do not matter. -/
theorem regionValue_domain (D : PointedDiagram) {x y : SymmetricProductSpace D.Surface D.d}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y}
    {f : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    {R : Set D.Surface} (hR : R ∈ regions (range ∘ D.lower) (range ∘ D.upper)) {s : D.Surface}
    (hs : s ∈ R) : regionValue f R = f s :=
  (hf.eqOn_region
    (fun k => (isCompact_range (D.lower_isSmoothEmbedding k).isEmbedding.continuous).isClosed)
    (fun k => (isCompact_range (D.upper_isSmoothEmbedding k).isEmbedding.continuous).isClosed)
    hR hs).symm

/-- Every class of a pointed diagram has a domain. -/
theorem exists_isDomain_diagram (D : PointedDiagram) [Nonempty D.Surface]
    {x y : SymmetricProductSpace D.Surface D.d}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y) :
    ∃ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f :=
  exists_isDomain φ

/-- The domain of a periodic class is a periodic domain. -/
theorem isPeriodicDomain_of_isWFree (D : PointedDiagram) [Nonempty D.Surface]
    {x : SymmetricProductSpace D.Surface D.d}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x x}
    {f : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (h : ∀ m, f (D.w m) = 0) :
    Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower) (Manifold3.circleSet D.upper)
      (range D.w) f := by
  simpa using D.isPeriodicDomain_sub_const hf h

end Diagrams

section NoCurves

open AlgebraicTopology

/-- On the round sphere without curves the only region is the whole sphere, so the Euler measure
is the coefficient times the Euler characteristic two: regions need not be discs. -/
theorem eulerMeasure_noCurves (n : ℤ) :
    eulerMeasure (Fin.elim0 : Fin 0 → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      Fin.elim0 (fun _ => n) = 2 * n := by
  set cs : Fin 0 → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := Fin.elim0
  have hc : curveUnion cs = ∅ := by simp [curveUnion]
  have hoff : offCurves cs cs = univ := by simp [offCurves, hc]
  have hconn : IsPreconnected (univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
    have := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere
      (E := EuclideanSpace ℝ (Fin 3))
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
    exact isPreconnected_univ
  let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hreg : regions cs cs = {univ} := by
    rw [regions, hoff]
    ext R
    simp only [mem_image, mem_univ, true_and, mem_singleton_iff]
    refine ⟨?_, fun h => ⟨p, ?_⟩⟩
    · rintro ⟨q, rfl⟩
      exact eq_univ_of_univ_subset (hconn.subset_connectedComponentIn (mem_univ q) subset_rfl)
    · rw [h]
      exact eq_univ_of_univ_subset (hconn.subset_connectedComponentIn (mem_univ p) subset_rfl)
  have hcor : cornerCount cs cs (univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      = 0 := by
    have : ∀ q, ¬IsCrossing cs cs q := by
      rintro q ⟨c, h1, h2, h3⟩
      have h0 := ((h3 0 (by simp)).1).2 (by simp)
      simp [hc] at h0
    have : IsEmpty {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 //
        IsCrossing cs cs q} := ⟨fun q => this q.1 q.2⟩
    have : IsEmpty {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 //
        IsBoundaryCrossing cs cs q} :=
      ⟨fun q => by simpa [hc] using (mem_of_isBoundaryCrossing q.2).2⟩
    simp [cornerCount]
  have hchi : eulerCharacteristic ↥(univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      = 2 := by
    rw [eulerCharacteristic_eq_of_homotopyEquiv (Homeomorph.Set.univ _).toHomotopyEquiv,
      ← eulerCharacteristic_eq_of_homotopyEquiv (Homeomorph.punitProd.{0} _).toHomotopyEquiv,
      ((isHomologyFinite_of_contractibleSpace (X := PUnit.{1})).prod_sphere 2).2,
      EulerCharacteristicSanity.eulerCharacteristic_contractible PUnit.{1}]
    norm_num
  rw [eulerMeasure, hreg, finsum_mem_singleton, hcor, hchi,
    regionValue_eq (f := fun _ => n) (mem_univ p) (fun _ _ => rfl)]
  push_cast
  ring

end NoCurves

section PlaneSquare

open PlaneSquare HeegaardFloer.SquareModel

/-- At each corner of the square its indicator has point measure one quarter. -/
theorem pointMeasureAt_squareWeight {s : ℂ} (hs : PlaneSquare.IsCorner s) :
    pointMeasureAt hLines vLines squareWeight s = 1 / 4 := by
  have hcl : ∀ k, IsClosed (hLines k) ∧ IsClosed (vLines k) := fun k => by
    fin_cases k <;> exact ⟨isClosed_eq Complex.continuous_im continuous_const,
      isClosed_eq Complex.continuous_re continuous_const⟩
  rw [pointMeasureAt_eq (isCrossingChart_cornerChart hs) (fun R hR q hq q' hq' => by
    rw [isDomain_squareClass.eqOn_region (fun k => (hcl k).1) (fun k => (hcl k).2) hR hq,
      isDomain_squareClass.eqOn_region (fun k => (hcl k).1) (fun k => (hcl k).2) hR hq'])
    (quadrantPoint (cornerChart s)) (quadrantPoint_mem _)]
  have e : ∀ g : ZMod 4 → ℚ, ∑ j, g j = g 0 + g 1 + g 2 + g 3 := fun g => Fin.sum_univ_four g
  simp only [e, quadrantPoint, cornerChart_symm]
  obtain ⟨h | h, h' | h'⟩ := hs <;>
    norm_num [squareWeight, openSquare, Set.indicator, h, h', pow_succ, Complex.I_re, Complex.I_im,
      show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
      show (3 : ZMod 4).val = 3 from rfl]

/-- The vertices of the square are its four corners. -/
theorem vertices_squareWeight :
    {p | IsCrossing hLines vLines p ∧ pointMeasureAt hLines vLines squareWeight p = 1 / 4} =
      {0, 1, Complex.I, 1 + Complex.I} := by
  ext p
  have h : PlaneSquare.IsCorner p ↔ p ∈ ({0, 1, Complex.I, 1 + Complex.I} : Set ℂ) := by
    simp [PlaneSquare.IsCorner, Complex.ext_iff]
    tauto
  exact ⟨fun hp => h.1 (isCrossing_iff.1 hp.1),
    fun hp => ⟨isCrossing_iff.2 (h.2 hp), pointMeasureAt_squareWeight (h.2 hp)⟩⟩

/-- At both ends the point measure of the square is one half. -/
theorem pointMeasure_squareWeight :
    pointMeasure hLines vLines squareWeight (SymmetricProductSpace.mk ![0, 1 + Complex.I]) = 1 / 2 ∧
      pointMeasure hLines vLines squareWeight
        (SymmetricProductSpace.mk ![1, Complex.I]) = 1 / 2 := by
  constructor <;>
  · rw [pointMeasure_mk, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [pointMeasureAt_squareWeight (by simp [PlaneSquare.IsCorner]),
      pointMeasureAt_squareWeight (by simp [PlaneSquare.IsCorner])]
    norm_num

/-- The unit square is an empty embedded square from `{0, 1 + i}` to `{1, i}`. -/
theorem isEmptyPolygon_square :
    IsPolygonDomain hLines vLines 2 (SymmetricProductSpace.mk ![0, 1 + Complex.I])
      (SymmetricProductSpace.mk ![1, Complex.I]) squareWeight := by
  have hsupp : {q ∈ offCurves hLines vLines | squareWeight q = 1} = openSquare := by
    ext q
    by_cases hq : q ∈ openSquare
    · simp [squareWeight, hq, openSquare_props.2.2 hq]
    · simp [squareWeight, hq]
  refine ⟨⟨squareClass, isDomain_squareClass⟩, fun p _ => ?_, ?_, ?_, fun p hp => ?_,
    fun p hp hint => ?_⟩
  · by_cases h : p ∈ openSquare <;> simp [squareWeight, h]
  · rw [hsupp]; exact nonempty_closure_homeomorph
  · rw [vertices_squareWeight, Set.encard_insert_of_notMem (by simp [Complex.ext_iff]),
      Set.encard_insert_of_notMem (by simp [Complex.ext_iff]),
      Set.encard_pair (by simp)]
    norm_num
  · rw [pointMeasureAt_squareWeight (isCrossing_iff.1 hp)]; norm_num
  · rw [hsupp, openSquare_props.2.1.interior_closure_eq_interior_of_nonempty_interior,
      openSquare_props.1.interior_eq] at hint
    · have hp' : PlaneSquare.IsCorner p := by
        simp only [SymmetricProductSpace.mem_points_mk] at hp
        rcases hp with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> fin_cases k <;> simp [PlaneSquare.IsCorner]
      rcases hp'.1 with h | h
      · linarith [hint.2.1]
      · linarith [hint.2.2]
    · exact ⟨1 / 2 + Complex.I / 2, by
        rw [openSquare_props.1.interior_eq]; norm_num [openSquare]⟩

/-- With the basepoint `2 + 2 i` outside it the unit square is an empty embedded square; with the
basepoint in its middle it is none. -/
theorem isEmptyPolygon_square_basepoint :
    IsEmptyPolygon hLines vLines ![(2 + 2 * Complex.I : ℂ)] 2
        (SymmetricProductSpace.mk ![0, 1 + Complex.I])
        (SymmetricProductSpace.mk ![1, Complex.I]) squareWeight ∧
      ¬ IsEmptyPolygon hLines vLines ![(1 + Complex.I) / 2] 2
        (SymmetricProductSpace.mk ![0, 1 + Complex.I])
        (SymmetricProductSpace.mk ![1, Complex.I]) squareWeight := by
  have hout : (2 + 2 * Complex.I : ℂ) ∈ offCurves hLines vLines := by
    norm_num [offCurves, curveUnion, hLines, vLines, Fin.exists_fin_two]
  have hmid : ((1 + Complex.I) / 2 : ℂ) ∈ openSquare := by norm_num [openSquare]
  refine ⟨⟨isEmptyPolygon_square, squareClass, isDomain_squareClass, fun i n => ?_⟩, ?_⟩
  · fin_cases i
    refine (isDomain_squareClass _ hout n).trans ?_
    norm_num [squareWeight, openSquare]
  · rintro ⟨-, ψ, hψ, hfree⟩
    have h0 := (hfree 0 _).1 ((hψ _ (openSquare_props.2.2 hmid) _).2 rfl)
    simp [squareWeight, hmid] at h0

/-- The unit square is no embedded bigon. -/
theorem not_isEmptyPolygon_bigon_square :
    ¬ IsPolygonDomain hLines vLines 1 (SymmetricProductSpace.mk ![0, 1 + Complex.I])
      (SymmetricProductSpace.mk ![1, Complex.I]) squareWeight := by
  rintro ⟨-, -, -, h, -, -⟩
  obtain ⟨-, -, -, h', -, -⟩ := isEmptyPolygon_square
  exact absurd (h.symm.trans h') (by decide)

/-- Some function is an empty embedded square from `{0, 1 + i}` to `{1, i}`: a square has four
vertices, and the lines have no more crossings. -/
theorem exists_isEmptyPolygon_square :
    ∃ f, IsPolygonDomain hLines vLines 2 (SymmetricProductSpace.mk ![0, 1 + Complex.I])
      (SymmetricProductSpace.mk ![1, Complex.I]) f :=
  ⟨squareWeight, isEmptyPolygon_square⟩

end PlaneSquare

end FloerAnalysis.DomainSanity

end
