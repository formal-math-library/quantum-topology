/-
The two sides of the outside of the shell, read in the three-sphere.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.OuterGraph

/-!
# The two sides of the outside of the shell

The outside of the shell has two components: the closed ball inside the inner sphere and what is
outside the open ball of the outer sphere, with the point at infinity.

## Main definitions

* `DefectTQFT.FRS.SphereSketch.outerRegion`: a component read in the three-sphere.
* `DefectTQFT.FRS.SphereSketch.innerRegion`: the rest of the three-sphere, with the sphere.
* `DefectTQFT.FRS.SphereSketch.outerSide`: the side of a point of the outside.

## Main results

* `DefectTQFT.FRS.SphereSketch.image_outerSide`: the reading of a component.
* `DefectTQFT.FRS.SphereSketch.exists_inEnd_eq`: a region and the rest meet in the end.
-/

open BordismB RibbonGraphB Set Function Real
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open DGGPR.StateSpace.SphereGluing (near far turnInv)
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.SphereSketch

/-- The points of the three-sphere over those of space whose distance from the centre of the
shell is in a set. -/
def nearShells (R : Set ℝ) : Set (BordismB.sphere 2).carrier :=
  near '' {q | ‖Skein.ofCoords3 q - shellCentre‖ ∈ R}

/-- **A component of the outside of the shell** in the three-sphere. -/
def outerRegion (above : Bool) : Set (BordismB.sphere 2).carrier :=
  if above then (nearShells (Iio (exp (1 / 4))))ᶜ else nearShells (Iic 1)

/-- The rest of the three-sphere, with the sphere of the side. -/
def innerRegion (above : Bool) : Set (BordismB.sphere 2).carrier :=
  if above then nearShells (Iic (exp (1 / 4))) else (nearShells (Iio 1))ᶜ

theorem mem_nearShells_iff {R : Set ℝ} (v : ℝ × ℝ × ℝ) :
    near v ∈ nearShells R ↔ ‖Skein.ofCoords3 v - shellCentre‖ ∈ R :=
  DGGPR.StateSpace.SphereGluing.injective_near.mem_set_image

theorem far_zero_notMem_nearShells (R : Set ℝ) : far 0 ∉ nearShells R := by
  rintro ⟨v, -, e⟩
  exact (DGGPR.StateSpace.SphereGluing.compl_range_near.ge (mem_singleton (far 0))) ⟨v, e⟩

theorem isOpen_nearShells {R : Set ℝ} (hR : IsOpen R) : IsOpen (nearShells R) :=
  DGGPR.StateSpace.SphereGluing.isLocalDiffeomorph_near.isLocalHomeomorph.isOpenMap _
    (hR.preimage ((Skein.ofCoords3.continuous.sub continuous_const).norm))

theorem isClosed_nearShells (a : ℝ) : IsClosed (nearShells (Iic a)) := by
  refine (IsCompact.image ?_ DGGPR.StateSpace.SphereGluing.isLocalDiffeomorph_near.contMDiff.continuous).isClosed
  have : IsCompact (Knot.coords3 '' Metric.closedBall shellCentre a) :=
    (isCompact_closedBall _ _).image Knot.coords3.continuous
  refine this.of_isClosed_subset
    (isClosed_Iic.preimage ((Skein.ofCoords3.continuous.sub continuous_const).norm)) fun q hq => ?_
  exact ⟨Skein.ofCoords3 q, mem_closedBall_iff_norm.2 hq, Skein.coords3_ofCoords3 q⟩

theorem disjoint_outerRegion : Disjoint (outerRegion true) (outerRegion false) := by
  simp only [outerRegion, if_true, Bool.false_eq_true, if_false]
  refine disjoint_compl_left_iff_subset.2 (image_mono fun q hq => ?_)
  exact lt_of_le_of_lt (show ‖_‖ ≤ (1 : ℝ) from hq) (one_lt_exp_iff.2 (by norm_num))

theorem mem_inside_shell_iff (v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ shell.inside ↔ ‖v - shellCentre‖ ∈ Ioo 1 (exp (1 / 4)) := by
  have h1 := image_zero_sideCollar true
  have h2 := image_zero_sideCollar false
  simp only [sheetRadius, if_true, Bool.false_eq_true, if_false] at h1 h2
  have key : v ∈ shellCollar '' {p | p.2 = 0} ↔
      ‖v - shellCentre‖ = exp (1 / 4) ∨ ‖v - shellCentre‖ = 1 := by
    constructor
    · rintro ⟨⟨y | y, t⟩, ht, rfl⟩
      · exact .inl (h1.subset ⟨(y, t), ht, rfl⟩)
      · exact .inr (h2.subset ⟨(y, t), ht, rfl⟩)
    · rintro (h | h)
      · obtain ⟨⟨y, t⟩, ht, e⟩ := h1.ge h
        exact ⟨(.inl y, t), ht, e⟩
      · obtain ⟨⟨y, t⟩, ht, e⟩ := h2.ge h
        exact ⟨(.inr y, t), ht, e⟩
  show v ∈ shellSet ∧ v ∉ shellCollar '' {p | p.2 = 0} ↔ _
  rw [key, show v ∈ shellSet ↔ ‖v - shellCentre‖ ∈ Icc 1 (exp (1 / 4)) from Iff.rfl]
  simp only [mem_Icc, mem_Ioo, lt_iff_le_and_ne, not_or, ne_comm (a := (1 : ℝ))]
  tauto

/-- The outside fills both components. -/
theorem range_shellReading : range shellReading = outerRegion true ∪ outerRegion false := by
  have hr : range shellReading = far '' {q | q = 0 ∨ turnInv q ∉ Skein.ofCoords3 ⁻¹' shell.inside} :=
    (range_comp far _).trans (congrArg (image far) (SpaceDomain.range_toOutside _ _ _ _))
  ext p
  rw [hr]
  simp only [outerRegion, if_true, Bool.false_eq_true, if_false, mem_union, mem_compl_iff]
  by_cases hp : p ∈ range near
  · obtain ⟨v, rfl⟩ := hp
    rw [mem_nearShells_iff, mem_nearShells_iff, mem_Iio, mem_Iic, not_lt]
    constructor
    · rintro ⟨q, hq, e⟩
      rcases eq_or_ne q 0 with rfl | hq0
      · exact absurd ⟨v, e.symm⟩ (DGGPR.StateSpace.SphereGluing.compl_range_near.ge
          (mem_singleton (far 0)))
      · obtain rfl := DGGPR.StateSpace.SphereGluing.injective_near
          ((DGGPR.StateSpace.SphereGluing.far_eq_near hq0).symm.trans e)
        have h := mt (mem_inside_shell_iff _).2 (hq.resolve_left hq0)
        rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
        exact h.symm
    · intro h
      have hn : Skein.ofCoords3 v ∉ shell.inside := fun hm => by
        have := (mem_inside_shell_iff _).1 hm
        rcases h with h | h <;> linarith [this.1, this.2]
      have hv : v ≠ 0 := fun e => hn (by
        rw [e, map_zero]
        exact shell.zero_mem_inside zero_mem_shellSet zero_notMem_range_shellCollar)
      exact ⟨turnInv v, Or.inr (by
        rw [DGGPR.StateSpace.SphereGluing.turnInv_turnInv]; exact hn),
        SpaceDomain.far_turnInv hv⟩
  · obtain rfl : p = far 0 := DGGPR.StateSpace.SphereGluing.compl_range_near.subset hp
    exact iff_of_true ⟨0, Or.inl rfl, rfl⟩ (Or.inl (far_zero_notMem_nearShells _))

open Classical in
/-- **The side of a point of the outside**: `true` outside the outer sphere. -/
def outerSide (w : outerShell.carrier) : Bool :=
  decide (shellReading w ∈ outerRegion true)

theorem mem_outerRegion_outerSide (w : outerShell.carrier) :
    shellReading w ∈ outerRegion (outerSide w) := by
  classical
  by_cases h : shellReading w ∈ outerRegion true
  · simp [outerSide, h]
  · simpa [outerSide, h] using (range_shellReading.subset (mem_range_self w)).resolve_left h

theorem outerSide_eq_iff (w : outerShell.carrier) (above : Bool) :
    outerSide w = above ↔ shellReading w ∈ outerRegion above := by
  refine ⟨fun h => h ▸ mem_outerRegion_outerSide w, fun h => ?_⟩
  by_contra hne
  have h' := mem_outerRegion_outerSide w
  cases above <;> rw [Bool.eq_not.2 hne] at h'
  · exact disjoint_left.1 disjoint_outerRegion h' h
  · exact disjoint_left.1 disjoint_outerRegion h h'

theorem isClosed_outerRegion (above : Bool) : IsClosed (outerRegion above) := by
  cases above
  · exact isClosed_nearShells 1
  · exact (isOpen_nearShells isOpen_Iio).isClosed_compl

theorem continuous_outerSide : Continuous outerSide := by
  refine continuous_discrete_rng.2 fun b => ?_
  have h : outerSide ⁻¹' {b} = (shellReading ⁻¹' outerRegion (!b))ᶜ := by
    ext w
    rw [mem_compl_iff, mem_preimage, mem_preimage, mem_singleton_iff, ← outerSide_eq_iff]
    cases outerSide w <;> cases b <;> simp
  rw [h]
  exact ((isClosed_outerRegion _).preimage
    SpaceDomain.contMDiff_outerReading.continuous).isOpen_compl

theorem image_outerSide (above : Bool) :
    shellReading '' (outerSide ⁻¹' {above}) = outerRegion above := by
  ext p
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (outerSide_eq_iff w above).1 hw
  · intro hp
    obtain ⟨w, rfl⟩ := range_shellReading.ge (show p ∈ outerRegion true ∪ outerRegion false by
      cases above
      exacts [Or.inr hp, Or.inl hp])
    exact ⟨w, (outerSide_eq_iff w above).2 hp, rfl⟩

theorem innerRegion_union_outerRegion (above : Bool) :
    innerRegion above ∪ outerRegion above = univ := by
  refine eq_univ_of_forall fun p => ?_
  cases above <;> simp only [innerRegion, outerRegion, if_true, Bool.false_eq_true, if_false]
  · refine (em (p ∈ nearShells (Iio 1))).elim (fun h => Or.inr ?_) Or.inl
    exact image_mono (fun q hq => le_of_lt (show ‖_‖ < (1 : ℝ) from hq)) h
  · refine (em (p ∈ nearShells (Iio (exp (1 / 4))))).elim (fun h => Or.inl ?_) Or.inr
    exact image_mono (fun q hq => le_of_lt (show ‖_‖ < exp (1 / 4) from hq)) h

/-- **The two regions of a side meet in its end.** -/
theorem exists_inEnd_eq {above : Bool} {p : (BordismB.sphere 2).carrier}
    (hi : p ∈ innerRegion above) (ho : p ∈ outerRegion above) :
    ∃ y : S2, shellReading (outerShell.inEnd (if above then Sum.inl y else Sum.inr y)) = p := by
  obtain ⟨v, rfl, hv⟩ : ∃ v, near v = p ∧ ‖Skein.ofCoords3 v - shellCentre‖ = sheetRadius above := by
    cases above <;>
      simp only [innerRegion, outerRegion, if_true, Bool.false_eq_true, if_false] at hi ho
    · obtain ⟨v, hv, rfl⟩ := ho
      refine ⟨v, rfl, le_antisymm hv (not_lt.1 fun h => hi ⟨v, h, rfl⟩)⟩
    · obtain ⟨v, hv, rfl⟩ := hi
      refine ⟨v, rfl, le_antisymm hv (not_lt.1 fun h => ho ⟨v, h, rfl⟩)⟩
  obtain ⟨⟨y, t⟩, ht, e⟩ := (image_zero_sideCollar above).ge hv
  obtain rfl : t = 0 := ht
  refine ⟨y, ?_⟩
  refine (SpaceDomain.outerReading_inCollar (Manifold.halfLineMk 0) _).trans ?_
  rw [show (Manifold.halfLineMk 0).1 0 = (0 : ℝ) from
    Manifold.halfLineCoord_mk_of_nonneg le_rfl, neg_zero]
  refine congrArg near ((congrArg Knot.coords3 (Eq.trans ?_ e)).trans (Skein.coords3_ofCoords3 v))
  cases above <;> rfl

theorem outerSide_inEnd (y : twoSpheres.carrier) : outerSide (outerShell.inEnd y) = y.isLeft := by
  rw [outerSide_eq_iff]
  have h : shellReading (outerShell.inEnd y) = near (Knot.coords3 (shellCollar (y, 0))) := by
    refine (SpaceDomain.outerReading_inCollar (Manifold.halfLineMk 0) _).trans ?_
    rw [show (Manifold.halfLineMk 0).1 0 = (0 : ℝ) from
      Manifold.halfLineCoord_mk_of_nonneg le_rfl, neg_zero]
    rfl
  rw [h]
  rcases y with y | y
  all_goals simp only [Sum.isLeft_inl, Sum.isLeft_inr, outerRegion, if_true, Bool.false_eq_true,
    if_false, mem_compl_iff, mem_nearShells_iff, Skein.ofCoords3_coords3, mem_Iio, mem_Iic]
  · exact not_lt.2 ((image_zero_sideCollar true).subset ⟨(y, 0), rfl, rfl⟩).ge
  · exact ((image_zero_sideCollar false).subset ⟨(y, 0), rfl, rfl⟩).le

end DefectTQFT.FRS.SphereSketch

end
