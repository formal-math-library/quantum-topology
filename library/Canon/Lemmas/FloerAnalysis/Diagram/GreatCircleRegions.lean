/-
The four regions cut out of the Riemann sphere by the real circle and the unit circle.
-/
import Canon.Lemmas.HeegaardFloer.SphereBigons
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# The regions of two great circles on the Riemann sphere

The real line with the point at infinity and the unit circle cut the Riemann sphere into four
regions.  Each of them is the image, under one of the four symmetries `v ↦ v`, `-v`, `-v⁻¹`,
`v⁻¹`, of the open upper half of the unit disc, so it is connected and contractible.  These facts
serve as an example for the notions about the regions of a Heegaard diagram.

## Main results

* `FloerAnalysis.GreatCircles.connectedComponentIn_offCircles`: the component of a point off the
  two circles is the region of the point.
* `FloerAnalysis.GreatCircles.contractibleSpace_sphereRegion`: every region is contractible.
-/

open Set Topology Metric Complex OnePoint

namespace FloerAnalysis

namespace GreatCircles

open HeegaardFloer HeegaardFloer.SphereMaslov

/-- The points of the sphere off the real circle and the unit circle. -/
def offCircles : Set (OnePoint ℂ) := univ \ (realCircle 0 ∪ unitCircle 0)

/-- The region of the reference point `i`, as a set of complex numbers. -/
def regionSet (i : Fin 4) : Set ℂ :=
  {v | v.im ≠ 0 ∧ ‖v‖ ≠ 1 ∧ SameRegion (regionPoint i) v}

/-- The region of the reference point `i`, as a set of points of the sphere. -/
def sphereRegion (i : Fin 4) : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' regionSet i

/-- A point of the plane is off the two circles exactly when it is not real and not of modulus
one. -/
theorem coe_mem_offCircles {v : ℂ} : (v : OnePoint ℂ) ∈ offCircles ↔ v.im ≠ 0 ∧ ‖v‖ ≠ 1 := by
  simp [offCircles, coe_mem_realCircle, coe_mem_unitCircle]

/-- The point at infinity is not off the circles. -/
theorem infty_notMem_offCircles : (∞ : OnePoint ℂ) ∉ offCircles := by
  simp [offCircles, infty_mem_realCircle]

/-- The open upper half of the unit disc. -/
def upperHalf : Set ℂ := {v | 0 < v.im ∧ ‖v‖ < 1}

/-- The upper half of the unit disc is convex. -/
theorem convex_upperHalf : Convex ℝ upperHalf := by
  have : upperHalf = {v : ℂ | 0 < v.im} ∩ ball 0 1 := by
    ext v; simp [upperHalf]
  rw [this]
  exact (convex_halfSpace_gt Complex.imLm.isLinear 0).inter (convex_ball 0 1)

/-- The upper half of the unit disc is not empty. -/
theorem upperHalf_nonempty : upperHalf.Nonempty :=
  ⟨I / 2, by simp, by norm_num⟩

/-- A point of the upper half of the unit disc is not zero. -/
theorem ne_zero_of_mem_upperHalf {v : ℂ} (h : v ∈ upperHalf) : v ≠ 0 :=
  fun h0 => by simp [upperHalf, h0] at h

/-- A point of a region is not zero. -/
theorem ne_zero_of_mem_regionSet {i : Fin 4} {v : ℂ} (h : v ∈ regionSet i) : v ≠ 0 :=
  fun h0 => h.1 (by simp [h0])

/-- A symmetry carries its region into the upper half of the unit disc. -/
theorem moved_mem_upperHalf {i : Fin 4} {v : ℂ} (h : v ∈ regionSet i) : moved i v ∈ upperHalf :=
  (sameRegion_iff_moved i h.1 h.2.1).1 h.2.2

/-- A symmetry carries the upper half of the unit disc into its region. -/
theorem moved_mem_regionSet {i : Fin 4} {v : ℂ} (h : v ∈ upperHalf) :
    moved i v ∈ regionSet i := by
  obtain ⟨hr, hn⟩ := moved_offCircles i h.1.ne' h.2.ne
  exact ⟨hr, hn, (sameRegion_iff_moved i hr hn).2 (by rw [moved_moved]; exact h)⟩

/-- The symmetries are continuous away from zero. -/
theorem continuousOn_moved (i : Fin 4) : ContinuousOn (moved i) {v : ℂ | v ≠ 0} := by
  fin_cases i <;> simp [moved] <;> first
    | exact continuousOn_id
    | exact continuous_neg.continuousOn
    | exact continuousOn_inv₀.neg
    | exact continuousOn_inv₀

/-- A region is homeomorphic to the upper half of the unit disc. -/
noncomputable def regionSetHomeomorph (i : Fin 4) : regionSet i ≃ₜ upperHalf where
  toFun v := ⟨moved i v, moved_mem_upperHalf v.2⟩
  invFun v := ⟨moved i v, moved_mem_regionSet v.2⟩
  left_inv v := Subtype.ext (moved_moved i v)
  right_inv v := Subtype.ext (moved_moved i v)
  continuous_toFun := ((continuousOn_moved i).mono fun _ h => ne_zero_of_mem_regionSet h).domRestrict
    |>.subtype_mk _
  continuous_invFun := ((continuousOn_moved i).mono fun _ h => ne_zero_of_mem_upperHalf h).domRestrict
    |>.subtype_mk _

/-- A region, as a set of points of the sphere, is homeomorphic to the upper half of the unit
disc. -/
noncomputable def sphereRegionHomeomorph (i : Fin 4) : sphereRegion i ≃ₜ upperHalf :=
  ((OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage (regionSet i)).symm).trans
    (regionSetHomeomorph i)

/-- Every region is contractible. -/
theorem contractibleSpace_sphereRegion (i : Fin 4) : ContractibleSpace (sphereRegion i) :=
  haveI := convex_upperHalf.contractibleSpace upperHalf_nonempty
  (sphereRegionHomeomorph i).contractibleSpace

/-- Every region is connected. -/
theorem isPreconnected_sphereRegion (i : Fin 4) : IsPreconnected (sphereRegion i) := by
  have := contractibleSpace_sphereRegion i
  exact isPreconnected_iff_preconnectedSpace.2 inferInstance

/-- Every region is open. -/
theorem isOpen_sphereRegion (i : Fin 4) : IsOpen (sphereRegion i) := by
  refine OnePoint.isOpenEmbedding_coe.isOpenMap _ ?_
  have h0 : IsOpen {v : ℂ | v ≠ 0} := isOpen_ne
  have : regionSet i = {v : ℂ | v ≠ 0} ∩ moved i ⁻¹' upperHalf := by
    ext v
    refine ⟨fun h => ⟨ne_zero_of_mem_regionSet h, moved_mem_upperHalf h⟩, fun h => ?_⟩
    have := moved_mem_regionSet (i := i) h.2
    rwa [moved_moved] at this
  rw [this]
  refine (continuousOn_moved i).isOpen_inter_preimage h0 ?_
  exact (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt continuous_norm continuous_const)

/-- Distinct regions are disjoint. -/
theorem disjoint_sphereRegion {i j : Fin 4} (h : i ≠ j) :
    Disjoint (sphereRegion i) (sphereRegion j) := by
  rw [disjoint_left]
  rintro _ ⟨v, hv, rfl⟩ ⟨v', hv', hvv⟩
  obtain rfl := OnePoint.coe_injective hvv
  refine h (sameRegion_regionPoint_iff.1 ?_)
  exact ⟨hv.2.2.1.trans hv'.2.2.1.symm, hv.2.2.2.trans hv'.2.2.2.symm⟩

/-- The regions fill the complement of the two circles. -/
theorem iUnion_sphereRegion : (⋃ i, sphereRegion i) = offCircles := by
  ext x
  induction x using OnePoint.rec with
  | infty => simp [infty_notMem_offCircles, sphereRegion]
  | coe v =>
    rw [mem_iUnion, coe_mem_offCircles]
    constructor
    · rintro ⟨i, w, hw, hwv⟩
      obtain rfl := OnePoint.coe_injective hwv
      exact ⟨hw.1, hw.2.1⟩
    · rintro ⟨hr, hn⟩
      obtain ⟨i, hi⟩ := exists_sameRegion hr hn
      exact ⟨i, v, ⟨hr, hn, hi⟩, rfl⟩

/-- The component of a point off the two circles is the region of the point. -/
theorem connectedComponentIn_offCircles {i : Fin 4} {x : OnePoint ℂ} (hx : x ∈ sphereRegion i) :
    connectedComponentIn offCircles x = sphereRegion i := by
  have hsub : sphereRegion i ⊆ offCircles := iUnion_sphereRegion ▸ subset_iUnion _ i
  refine Subset.antisymm ?_
    ((isPreconnected_sphereRegion i).subset_connectedComponentIn hx hsub)
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (isOpen_sphereRegion i) (isOpen_biUnion fun j (_ : j ≠ i) => isOpen_sphereRegion j)
    (disjoint_iUnion₂_right.2 fun j hj => disjoint_sphereRegion (Ne.symm hj)) ?_
    ⟨x, mem_connectedComponentIn (hsub hx), hx⟩
  refine (connectedComponentIn_subset _ _).trans ?_
  rw [← iUnion_sphereRegion, iUnion_subset_iff]
  intro j
  by_cases hj : j = i
  · exact hj ▸ subset_union_left
  · exact subset_union_of_subset_right (subset_biUnion_of_mem (u := sphereRegion) hj) _

/-- A symmetry of the sphere on the plane, as a map into the sphere. -/
noncomputable def symmetryMap (i : Fin 4) (v : ℂ) : OnePoint ℂ := toBigon i (v : OnePoint ℂ)

/-- The symmetry map is continuous. -/
theorem continuous_symmetryMap (i : Fin 4) : Continuous (symmetryMap i) :=
  (continuous_toBigon i).comp OnePoint.continuous_coe

/-- The symmetry map is injective. -/
theorem injective_symmetryMap (i : Fin 4) : Function.Injective (symmetryMap i) :=
  fun _ _ h => OnePoint.coe_injective
    ((Function.LeftInverse.injective (toBigon_toBigon i)) h)

/-- A region is the image of the upper half of the unit disc under its symmetry. -/
theorem sphereRegion_eq_image (i : Fin 4) : sphereRegion i = symmetryMap i '' upperHalf := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨moved i v, moved_mem_upperHalf hv, ?_⟩
    rw [symmetryMap, toBigon_coe i (moved_ne_zero i (ne_zero_of_mem_regionSet hv)), moved_moved]
  · rintro ⟨v, hv, rfl⟩
    exact ⟨moved i v, moved_mem_regionSet hv,
      (toBigon_coe i (ne_zero_of_mem_upperHalf hv)).symm⟩

/-- The closure of the upper half of the unit disc is compact. -/
theorem isCompact_closure_upperHalf : IsCompact (closure upperHalf) :=
  (isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset
    (fun _ hv => mem_closedBall_zero_iff.2 hv.2.le) |>.isCompact_closure

/-- The closure of a region is the image of the closed half disc. -/
theorem closure_sphereRegion (i : Fin 4) :
    closure (sphereRegion i) = symmetryMap i '' closure upperHalf := by
  rw [sphereRegion_eq_image,
    image_closure_of_isCompact isCompact_closure_upperHalf (continuous_symmetryMap i).continuousOn]

/-- The closure of a region is a closed disc. -/
theorem nonempty_closure_sphereRegion_homeomorph (i : Fin 4) :
    Nonempty (closure (sphereRegion i) ≃ₜ closedBall (0 : ℂ) 1) := by
  have hne : (interior upperHalf).Nonempty := by
    have ho : IsOpen upperHalf := (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt continuous_norm continuous_const)
    rw [ho.interior_eq]; exact upperHalf_nonempty
  obtain ⟨h, -, hcl, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    convex_upperHalf hne ((isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset
      fun _ hv => mem_closedBall_zero_iff.2 hv.2.le)
  have := isCompact_iff_compactSpace.1 isCompact_closure_upperHalf
  have e : closure upperHalf ≃ₜ symmetryMap i '' closure upperHalf :=
    (((continuous_symmetryMap i).comp continuous_subtype_val).isClosedEmbedding
      ((injective_symmetryMap i).comp Subtype.val_injective)).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (by rw [range_comp, Subtype.range_val]))
  exact ⟨((Homeomorph.setCongr (closure_sphereRegion i)).trans e.symm).trans
    ((h.image (closure upperHalf)).trans (Homeomorph.setCongr hcl))⟩

/-- A point above the unit circle is outside the closed first region. -/
theorem two_mul_I_notMem_closure :
    ((2 * I : ℂ) : OnePoint ℂ) ∉ closure (sphereRegion 0) := by
  rw [closure_sphereRegion]
  rintro ⟨v, hv, he⟩
  have hv' : v = 2 * I := OnePoint.coe_injective he
  have : upperHalf ⊆ closedBall (0 : ℂ) 1 := fun _ h => mem_closedBall_zero_iff.2 h.2.le
  have h := mem_closedBall_zero_iff.1 (isClosed_closedBall.closure_subset_iff.2 this hv)
  rw [hv'] at h
  norm_num at h

/-- Removing one point does not change the closure of a region. -/
theorem closure_sphereRegion_diff (i : Fin 4) (x : OnePoint ℂ) :
    closure (sphereRegion i \ {x}) = closure (sphereRegion i) := by
  refine Subset.antisymm (closure_mono sdiff_subset) (closure_minimal ?_ isClosed_closure)
  rw [sphereRegion_eq_image]
  rintro _ ⟨v, hv, rfl⟩
  have ho : IsOpen upperHalf := (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt continuous_norm continuous_const)
  by_cases hx : symmetryMap i v = x
  · have h1 : v ∈ closure (upperHalf ∩ {v}ᶜ) :=
      (dense_compl_singleton v).open_subset_closure_inter ho hv
    refine closure_mono ?_ (image_closure_subset_closure_image (continuous_symmetryMap i) ⟨v, h1, rfl⟩)
    rintro _ ⟨w, ⟨hw, hne⟩, rfl⟩
    exact ⟨⟨w, hw, rfl⟩, fun h => hne (injective_symmetryMap i (h.trans hx.symm))⟩
  · exact subset_closure ⟨⟨v, hv, rfl⟩, hx⟩

end GreatCircles

end FloerAnalysis
