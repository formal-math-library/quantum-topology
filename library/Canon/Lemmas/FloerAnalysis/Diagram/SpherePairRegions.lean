/-
The regions and periodic domains of the sphere diagram with two basepoints.
-/
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram
import Canon.Lemmas.FloerAnalysis.Diagram.GreatCircleCrossings
import Canon.Lemmas.FloerAnalysis.Diagram.SpherePair

/-!
# Periodic domains on the sphere diagram

The two great circles of `SpherePair.diagram` cut the sphere into four regions, of which two
hold the basepoints.  The periodic domains that vanish at the basepoints are the multiples of the
difference of the other two regions, the bigons.  So the diagram is admissible although it has a
non-zero periodic domain.

## Main results

* `FloerAnalysis.SpherePair.add_eq_zero_of_isPeriodicDomain`: a periodic domain takes opposite
  values on the two bigons.
* `FloerAnalysis.SpherePair.isPeriodicDomain_bigonDifference`: their difference is periodic.
* `FloerAnalysis.SpherePair.isAdmissible`: the diagram is admissible.
-/

open Set Topology OnePoint HeegaardFloer HeegaardFloer.SphereMaslov
open Canon.Models.RiemannSphereOnePoint

noncomputable section

namespace FloerAnalysis.SpherePair

/-- The reference point of the region `i`, as a point of the sphere. -/
def regionMark (i : Fin 4) : OnePoint ℂ := ((regionPoint i : ℂ) : OnePoint ℂ)

/-- The union of the lower circles is the real circle. -/
theorem circleSet_lower : Manifold3.circleSet diagram.lower = realCircle 0 :=
  (iUnion_range diagram.lower).trans GreatCircles.range_realCurve

/-- The union of the upper circles is the unit circle. -/
theorem circleSet_upper : Manifold3.circleSet diagram.upper = unitCircle 0 :=
  (iUnion_range diagram.upper).trans GreatCircles.range_unitCurve

/-- The points off both circles. -/
theorem offCircles_eq :
    (univ : Set (OnePoint ℂ)) \ (realCircle 0 ∪ unitCircle 0) = GreatCircles.offCircles := rfl

/-- A reference point lies in its region. -/
theorem regionMark_mem (i : Fin 4) : regionMark i ∈ GreatCircles.sphereRegion i :=
  ⟨regionPoint i, ⟨im_regionPoint_ne_zero i, norm_regionPoint_ne_one i,
    sameRegion_regionPoint_iff.2 rfl⟩, rfl⟩

/-- A point off both circles lies in one of the four regions. -/
theorem exists_mem_sphereRegion {y : OnePoint ℂ}
    (hy : y ∈ (univ : Set (OnePoint ℂ)) \ (realCircle 0 ∪ unitCircle 0)) :
    ∃ i, y ∈ GreatCircles.sphereRegion i :=
  mem_iUnion.1 (GreatCircles.iUnion_sphereRegion ▸ offCircles_eq ▸ hy)

/-- A periodic domain has on a region the value that it has at the reference point. -/
theorem eq_at_regionMark {b : Set (OnePoint ℂ)} {P : OnePoint ℂ → ℤ}
    (h : Manifold3.IsPeriodicDomain univ (realCircle 0) (unitCircle 0) b P) {i : Fin 4}
    {x : OnePoint ℂ} (hx : x ∈ GreatCircles.sphereRegion i) : P x = P (regionMark i) := by
  refine h.1 (regionMark i) ?_ x ?_
  · rw [offCircles_eq, ← GreatCircles.iUnion_sphereRegion]
    exact mem_iUnion.2 ⟨i, regionMark_mem i⟩
  · rw [offCircles_eq, GreatCircles.connectedComponentIn_offCircles (regionMark_mem i)]
    exact hx

/-- At the crossing `1` a periodic domain has the same sum on the two pairs of opposite
regions. -/
theorem corner_relation {b : Set (OnePoint ℂ)} {P : OnePoint ℂ → ℤ}
    (h : Manifold3.IsPeriodicDomain univ (realCircle 0) (unitCircle 0) b P) :
    P (regionMark 1) + P (regionMark 2) = P (regionMark 0) + P (regionMark 3) := by
  have hc := GreatCircles.isCrossingChart_crossingMap (s := 1) (Or.inl rfl)
  have hmid : ∀ j : ZMod 4, (1 + Complex.I) / 2 * Complex.I ^ j.val ∈ sector j :=
    fun j => by
      have hr : Complex.I ^ j.val * (-Complex.I) ^ j.val = 1 := by
        rw [← mul_pow]; simp
      simp only [sector, mem_ofPred_eq]
      refine ⟨?_, ?_, ?_⟩
      · rw [norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one, Complex.norm_def,
          Real.sqrt_lt' one_pos]
        norm_num [Complex.normSq_apply]
      all_goals rw [mul_assoc, hr, mul_one]; norm_num
  have h0 := h.2.2 _ (mem_both_iff.2 (Or.inl rfl)) _ hc
    (fun j => (((GreatCircles.crossingChartAt 1 one_ne_zero).symm
      ((1 + Complex.I) / 2 * Complex.I ^ j.val) : (univ : Set (OnePoint ℂ))) : OnePoint ℂ))
    (fun j => ⟨_, hmid j, rfl⟩)
  rw [Manifold3.sum_neg_one_pow_mul_quarter (fun j => P _),
    eq_at_regionMark h (GreatCircles.crossingMap_quarter_mem 0).1,
    eq_at_regionMark h (GreatCircles.crossingMap_quarter_mem 1).1,
    eq_at_regionMark h (GreatCircles.crossingMap_quarter_mem 2).1,
    eq_at_regionMark h (GreatCircles.crossingMap_quarter_mem 3).1] at h0
  simp only [GreatCircles.quarterRegionOne] at h0
  change P (regionMark 2) - P (regionMark 0) + P (regionMark 1) - P (regionMark 3) = 0 at h0
  omega

/-- A periodic domain that vanishes at the basepoints takes opposite values on the two bigons. -/
theorem add_eq_zero_of_isPeriodicDomain {P : OnePoint ℂ → ℤ}
    (h : Manifold3.IsPeriodicDomain univ (realCircle 0) (unitCircle 0) (range diagram.w) P) :
    P (regionMark 1) + P (regionMark 2) = 0 := by
  have h0 : P (regionMark 0) = 0 := h.2.1 _ ⟨(0 : Fin 2), rfl⟩
  have h3 : P (regionMark 3) = 0 := h.2.1 _ ⟨(1 : Fin 2), rfl⟩
  rw [corner_relation h, h0, h3, add_zero]

/-- The characteristic function of an open set `U` is constant on the components of the
complement of `A` when `U ∪ A` is closed. -/
theorem indicator_eq_of_mem_component {U A : Set (OnePoint ℂ)} (hU : IsOpen U)
    (hUA : IsClosed (U ∪ A)) {x y : OnePoint ℂ} (hx : x ∈ univ \ A)
    (hy : y ∈ connectedComponentIn (univ \ A) x) :
    U.indicator (1 : OnePoint ℂ → ℤ) y = U.indicator 1 x := by
  have hsub : connectedComponentIn (univ \ A) x ⊆ U ∪ (U ∪ A)ᶜ := fun z hz => by
    rcases em (z ∈ U) with h | h
    · exact Or.inl h
    · exact Or.inr fun h' => h'.elim h (connectedComponentIn_subset _ _ hz).2
  have hd : Disjoint U (U ∪ A)ᶜ := disjoint_left.2 fun z h h' => h' (Or.inl h)
  have hmem := mem_connectedComponentIn hx
  by_cases hxU : x ∈ U
  · have hin := isPreconnected_connectedComponentIn.subset_left_of_subset_union hU
      hUA.isOpen_compl hd hsub ⟨x, hmem, hxU⟩
    simp [hxU, hin hy]
  · have hxV : x ∈ (U ∪ A)ᶜ := fun h => h.elim hxU hx.2
    have hin := isPreconnected_connectedComponentIn.subset_left_of_subset_union hUA.isOpen_compl
      hU hd.symm (by rwa [union_comm]) ⟨x, hmem, hxV⟩
    have hyU : y ∉ U := fun h => hin hy (Or.inl h)
    simp [hxU, hyU]

/-- The half of the sphere above the real circle. -/
def upperHalfSphere : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' {v | 0 < v.im}

/-- The disc inside the unit circle. -/
def innerDisc : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' Metric.ball 0 1

/-- The difference of the two bigons: the upper half less the inner disc. -/
def bigonDifference (x : OnePoint ℂ) : ℤ :=
  upperHalfSphere.indicator 1 x - innerDisc.indicator 1 x

/-- The values of the difference of the bigons at the four reference points. -/
theorem bigonDifference_regionMark (i : Fin 4) :
    bigonDifference (regionMark i) = ![0, -1, 1, 0] i := by
  fin_cases i <;>
    simp [bigonDifference, upperHalfSphere, innerDisc, regionMark, regionPoint,
      OnePoint.coe_injective.mem_set_image] <;> norm_num

/-- The difference of the bigons is a periodic domain that vanishes at the basepoints. -/
theorem isPeriodicDomain_bigonDifference :
    Manifold3.IsPeriodicDomain univ (realCircle 0) (unitCircle 0) (range diagram.w)
      bigonDifference := by
  have hU : IsClosed (upperHalfSphere ∪ realCircle 0) := by
    rw [← isOpen_compl_iff]
    have h : (upperHalfSphere ∪ realCircle 0)ᶜ = ((↑) : ℂ → OnePoint ℂ) '' {v | v.im < 0} := by
      ext x
      induction x using OnePoint.rec with
      | infty => simp [upperHalfSphere, infty_mem_realCircle]
      | coe v =>
        simp only [upperHalfSphere, mem_compl_iff, mem_union, coe_mem_realCircle,
          OnePoint.coe_injective.mem_set_image, mem_ofPred_eq, not_or, not_lt]
        exact ⟨fun h => lt_of_le_of_ne h.1 h.2, fun h => ⟨h.le, h.ne⟩⟩
    rw [h]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _
      (isOpen_lt Complex.continuous_im continuous_const)
  have hD : IsClosed (innerDisc ∪ unitCircle 0) := by
    have h : innerDisc ∪ unitCircle 0 =
        ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (0 : ℂ) 1 := by
      ext x
      induction x using OnePoint.rec with
      | infty => simp [innerDisc, infty_notMem_unitCircle]
      | coe v => simp [innerDisc, coe_mem_unitCircle, OnePoint.coe_injective.mem_set_image,
          le_iff_lt_or_eq]
    rw [h]
    exact ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  have hu := Manifold3.isPeriodicDomain_of_forall_lower_component (S := univ) (A := realCircle 0)
    (B := unitCircle 0) (b := ∅) (φ := upperHalfSphere.indicator 1)
    (fun x hx y hy => indicator_eq_of_mem_component (OnePoint.isOpenEmbedding_coe.isOpenMap _
      (isOpen_lt continuous_const Complex.continuous_im)) hU hx hy) (fun y hy => hy.elim)
  have hd := Manifold3.isPeriodicDomain_of_forall_upper_component (S := univ) (A := realCircle 0)
    (B := unitCircle 0) (b := ∅) (φ := innerDisc.indicator 1)
    (fun x hx y hy => indicator_eq_of_mem_component
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball) hD hx hy) (fun y hy => hy.elim)
  refine ⟨fun x hx y hy => congrArg₂ (· - ·) (hu.1 x hx y hy) (hd.1 x hx y hy), ?_,
    fun p hp c hc q hq => ?_⟩
  · rintro _ ⟨m, rfl⟩
    exact (bigonDifference_regionMark (![0, 3] m)).trans (by fin_cases m <;> rfl)
  · simp only [bigonDifference, mul_sub, Finset.sum_sub_distrib, hu.2.2 p hp c hc q hq,
      hd.2.2 p hp c hc q hq, sub_zero]

/-- The two points in the bigons. -/
def bigonPoints : Finset diagram.Surface :=
  open Classical in ({regionMark 1, regionMark 2} : Finset (OnePoint ℂ))

/-- The diagram is admissible. -/
theorem isAdmissible : diagram.IsAdmissible := by
  intro P hP hpos y hy
  rw [circleSet_lower, circleSet_upper] at hP hpos hy
  have hoff : ∀ i, regionMark i ∈ (univ : Set (OnePoint ℂ)) \ (realCircle 0 ∪ unitCircle 0) :=
    fun i => by
      rw [offCircles_eq, ← GreatCircles.iUnion_sphereRegion]
      exact mem_iUnion.2 ⟨i, regionMark_mem i⟩
  obtain ⟨i, hi⟩ := exists_mem_sphereRegion hy
  rw [eq_at_regionMark hP hi]
  have h := add_eq_zero_of_isPeriodicDomain hP
  have h1 := hpos _ (hoff 1)
  have h2 := hpos _ (hoff 2)
  fin_cases i
  · exact hP.2.1 _ ⟨(0 : Fin 2), rfl⟩
  · simp only [Fin.mk_one] at *; linarith
  · change P (regionMark 2) = 0; linarith
  · exact hP.2.1 _ ⟨(1 : Fin 2), rfl⟩

end FloerAnalysis.SpherePair
