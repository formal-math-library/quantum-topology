/-
The fusion of a standard marking of a torus with two holes.
-/
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Lego.FourHoledChart
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.BoundaryBraiding
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Edges
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.FusionCharts
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TwoHoledClasses

/-!
# The fusion of a torus with two holes

Two pairs of pants whose holes are matched crosswise by the mirror form a torus with two holes.  Off
the first of their two common curves they are the two halves of a four-holed sphere, whose chart
comes from those of the pairs of pants, each turned by one third.  The fusion there gives a marking
with one pair of pants on both sides of the first curve and another one at the boundary.

## Main results

* `AdditionalLemmas.Lego.IsGluing.exists_fusion`: the marking, and standard charts of its pairs of pants.
-/

open scoped Manifold ContDiff ComplexConjugate
open Metric Set Surface Surface.Planar StableMappingClass
open BordismPresentation BordismPresentation.Markings BordismPresentation.GenusZero
open Path.Homotopic.Quotient renaming mk → classOf

noncomputable section

namespace AdditionalLemmas.Lego

open PantsPaths hiding mem_closedPants

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M N : Marking X} {D : Set (Set S)} {V : Set S} {f : Bool → ℂ → S}
  {ρ : ℂ → ℂ} {χ : ℂ ≃ₜ ℂ}

/-! ### The turn by one third -/

/-- The values of the turn on the three circles. -/
theorem turn_apply (hρ : EqOn ρ boundaryTurn (holedDisc 2 pantsHoles \ openHoledDisc 2 pantsHoles))
    (z : ℂ) : (‖z - 1‖ = 1 / 2 → ρ z = z - 2) ∧ (‖z + 1‖ = 1 / 2 → ρ z = -4 * conj (z + 1)) ∧
      (‖z‖ = 2 → ρ z = 1 - conj z / 4) := by
  have h : ∀ C ∈ circles 2 pantsHoles, z ∈ C → ρ z = boundaryTurn z := fun C hC hz =>
    hρ ⟨circle_subset hC hz, fun ho => by
      have := mem_openHoledDisc_pants.1 ho
      rcases mem_pantsCircles.1 hC with rfl | rfl | rfl <;>
        simp only [mem_sphere_iff_norm, sub_zero, sub_neg_eq_add] at hz <;>
        linarith [this.1, this.2.1, this.2.2]⟩
  have := boundaryTurn_circles z
  refine ⟨fun hz => (h _ right_mem_circles (mem_sphere_iff_norm.2 hz)).trans (this.1 hz).1,
    fun hz => (h _ left_mem_circles (mem_sphere_iff_norm.2 (by rwa [sub_neg_eq_add]))).trans
      (this.2.1 hz).1, fun hz => (h _ outer_mem_circles (mem_sphere_zero_iff_norm.2 hz)).trans
        (this.2.2 hz).1⟩

/-- Standard charts may be turned. -/
theorem isStandardChart_comp_turn {φ : ℂ → S} (hφ : M.IsStandardChart φ)
    (hρc : ContinuousOn ρ (holedDisc 2 pantsHoles))
    (hρb : BijOn ρ (holedDisc 2 pantsHoles) (holedDisc 2 pantsHoles))
    (hρo : BijOn ρ (openHoledDisc 2 pantsHoles) (openHoledDisc 2 pantsHoles))
    (hρp : ∀ z ∈ openHoledDisc 2 pantsHoles, IsOrientationPreservingAt ρ z)
    (hρt : EqOn ρ boundaryTurn (holedDisc 2 pantsHoles \ openHoledDisc 2 pantsHoles))
    (hρs : (fun s => ρ '' s) '' standardSeams = standardSeams) : M.IsStandardChart (φ ∘ ρ) := by
  obtain ⟨h0, h1, h2, v0, v1, v2⟩ := image_circles_of_eqOn_boundaryTurn hρt
  refine isStandardChart_comp_symmetry hφ hρc hρb hρo hρp (fun C hC => ?_) ?_ hρs
  · rcases mem_pantsCircles.1 hC with rfl | rfl | rfl
    · exact h0 ▸ right_mem_circles
    · exact h2 ▸ outer_mem_circles
    · exact h1 ▸ left_mem_circles
  · rw [PantsModel.vertices_eq]
    rintro z (rfl | rfl | rfl) <;> simp [v0, v1, v2]

/-! ### The four-holed sphere -/

/-- The holes lie over curves. -/
theorem IsGluing.image_mem (hf : IsGluing X D V (!·) f) (i : Bool) {C : Set ℂ}
    (hC : C ∈ circles 2 pantsHoles) {z : ℂ} (hz : z ∈ C) (h : IsHole z) : f i '' C ∈ D := by
  refine ((hf.isPieceChart i).2.2.2.2.1 C hC).2.resolve_right ?_
  rintro ⟨y, -, hy⟩
  exact hf.hole_notMem i z h (connectedComponentIn_subset _ y (hy ▸ mem_image_of_mem _ hz))

/-- The lowest points of the holes. -/
theorem norm_points : ‖leftPoint + 1‖ = 1 / 2 ∧ ‖rightPoint - 1‖ = 1 / 2 := by
  constructor
  · rw [leftPoint, show -1 - Complex.I / 2 + 1 = -(Complex.I / 2) by ring]
    simp
  · simp [rightPoint]

/-- The holes lie over curves. -/
theorem IsGluing.holeCircle_mem (hf : IsGluing X D V (!·) f) (i : Bool) :
    f i '' holeCircle (-1) ∈ D ∧ f i '' holeCircle 1 ∈ D :=
  ⟨hf.image_mem i left_mem_circles (mem_sphere_iff_norm.2 (by
    rw [sub_neg_eq_add, norm_points.1])) (.inr norm_points.1),
    hf.image_mem i right_mem_circles (mem_sphere_iff_norm.2 norm_points.2) (.inl norm_points.2)⟩

/-- **The four-holed sphere** of two pairs of pants: the pairs of pants and the second curve. -/
theorem IsGluing.exists_fourHoled (hf : IsGluing X N.curves (N.points ∪ X.markedPoints) (!·) f) :
    ∃ U, N.IsAdapted U ∧ outer N U = N.curves \ {f true '' holeCircle (-1)} ∧
      U = f true '' openHoledDisc 2 pantsHoles ∪ f true '' holeCircle (-1) ∪
        f false '' openHoledDisc 2 pantsHoles := by
  have hl := norm_points.1
  have hl' : leftPoint ∈ holeCircle (-1) := mem_sphere_iff_norm.2 (by rwa [sub_neg_eq_add])
  have hc := (hf.holeCircle_mem true).1
  obtain ⟨U, hU, hcU, hin, -⟩ := exists_isMovePiece_of_curve hc
  refine ⟨U, hU, ?_, Subset.antisymm (fun x hx => ?_) ?_⟩
  · ext d
    refine ⟨fun hd => ⟨hd.1, fun e => hd.2 (e ▸ hcU)⟩, fun hd => ⟨hd.1, fun h => hd.2 ?_⟩⟩
    exact hin.subset ⟨hd.1, h⟩
  · obtain ⟨i, z, hz, rfl⟩ := hf.exists_eq x
    rcases open_or_outer_or_hole hz with h | h | h
    · cases i
      exacts [Or.inr (mem_image_of_mem _ h), Or.inl (Or.inl (mem_image_of_mem _ h))]
    · exact absurd (hf.outer_mem i z h) (notMem_boundary_of_isAdapted hU hx)
    · -- a curve which meets the piece is the second one
      obtain ⟨C, hC, hzC⟩ := h.exists_circle
      have hD := hf.image_mem i hC hzC h
      have := hin.subset ⟨hD, (curve_subset_or_disjoint hU hD).resolve_right fun hd =>
        disjoint_left.1 hd (mem_image_of_mem _ hzC) hx⟩
      exact Or.inl (Or.inr (this ▸ mem_image_of_mem _ hzC))
  · have key : ∀ i z, IsHole z → f i z ∈ f true '' holeCircle (-1) →
        f i '' openHoledDisc 2 pantsHoles ⊆ U := fun i z h hz => by
      refine (IsPants.subset_or_disjoint (hf.isPieceChart i).2.2.1 hU).resolve_right fun hd => ?_
      obtain ⟨C, hC, hzC⟩ := h.exists_circle
      have hzK := circle_subset hC hzC
      obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 (ContinuousWithinAt.mem_closure_image
        (((hf.isPieceChart i).1 z hzK).mono (openHoledDisc_subset 2 _)) (mem_closure_open hzK)) U
        (isOpen_of_isAdapted hU) (hcU hz)
      exact disjoint_left.1 hd hy' hy
    refine union_subset (union_subset (key true _ (.inr hl) (mem_image_of_mem _ hl')) hcU)
      (key false (mirror leftPoint) (IsHole.mirror (.inr hl)) ?_)
    rw [show f false (mirror leftPoint) = f true leftPoint from hf.map_mirror true _ (.inr hl)]
    exact mem_image_of_mem _ hl'

/-- The turn by two thirds, on the three circles. -/
theorem turn_turn_apply
    (hρ : EqOn ρ boundaryTurn (holedDisc 2 pantsHoles \ openHoledDisc 2 pantsHoles)) (z : ℂ) :
    (‖z - 1‖ = 1 / 2 → ρ (ρ z) = -4 * conj (z - 1)) ∧ (‖z + 1‖ = 1 / 2 → ρ (ρ z) = z + 2) ∧
      (‖z‖ = 2 → ρ (ρ z) = -1 - conj z / 4) := by
  refine ⟨fun hz => ?_, fun hz => ?_, fun hz => ?_⟩
  · rw [(turn_apply hρ z).1 hz, (turn_apply hρ _).2.1 (by rwa [show z - 2 + 1 = z - 1 by ring]),
      show z - 2 + 1 = z - 1 by ring]
  · rw [(turn_apply hρ z).2.1 hz, (turn_apply hρ _).2.2 (by
      rw [norm_mul, RCLike.norm_conj, hz]
      norm_num)]
    simp [map_ofNat]
    ring
  · rw [(turn_apply hρ z).2.2 hz, (turn_apply hρ _).1 (by
      rw [show 1 - conj z / 4 - 1 = -(conj z / 4) by ring, norm_neg, norm_div, RCLike.norm_conj, hz]
      norm_num)]
    ring

/-- The standard seams of the four-holed sphere are those of its two pairs of pants. -/
theorem fusionSeams_eq_union (hs : (fun A => χ '' A) '' standardSeams = {FusionWitness.bent,
      segment ℝ fusionPoint (-4 * Complex.I), segment ℝ (2 - Complex.I / 2) (-4 * Complex.I)}) :
    fusionSeams = (fun s => (fun z => z - 1) '' s) '' standardSeams ∪
      (fun s => χ '' s) '' standardSeams := by
  rw [FusionWitness.fusionSeams_eq, hs, FusionWitness.outerSeams]
  simp only [image_insert_eq, image_singleton, image_image, Homeomorph.apply_symm_apply, image_id']
  rfl

variable [FiniteDimensional ℝ E]

/-- **The chart of the four-holed sphere** of two pairs of pants.  The first one, turned by two
thirds, is inside the fusion curve, and the second one, likewise turned, is outside. -/
theorem IsGluing.exists_chart (hf : IsGluing X N.curves (N.points ∪ X.markedPoints) (!·) f)
    (hst : ∀ i, N.IsStandardChart (f i ∘ ρ ∘ ρ))
    (hρo : BijOn ρ (openHoledDisc 2 pantsHoles) (openHoledDisc 2 pantsHoles))
    (hρt : EqOn ρ boundaryTurn (holedDisc 2 pantsHoles \ openHoledDisc 2 pantsHoles))
    (hχo : ∀ z, IsOrientationPreservingAt χ z) (hl : ∀ z : ℂ, ‖z + 1‖ ≤ 1 / 2 → χ z = 4 * z + 3)
    (hr : ∀ z : ℂ, ‖z - 1‖ ≤ 1 / 2 → χ z = z + 1) (ho : ∀ z : ℂ, 2 ≤ ‖z‖ → χ z = 2 * z)
    (hs : (fun A => χ '' A) '' standardSeams = {FusionWitness.bent,
      segment ℝ fusionPoint (-4 * Complex.I), segment ℝ (2 - Complex.I / 2) (-4 * Complex.I)}) :
    ∃ φ : ℂ → S, (IsPieceChart X (N.curves \ {f true '' holeCircle (-1)})
        (N.points ∪ X.markedPoints) 4 fourHoles φ ∧ φ '' fusionCurve = f true '' holeCircle (-1) ∧
        φ fusionPoint ∈ N.points ∧ seamsIn N.seams (φ '' openHoledDisc 4 fourHoles) =
          (fun s => φ '' s) '' fusionSeams) ∧
      ∀ z ∈ holedDisc 2 pantsHoles,
        φ (z - 1) = f true (ρ (ρ z)) ∧ φ (χ z) = f false (ρ (ρ z)) := by
  have := X.t2Space
  obtain ⟨h0, h1, -, v0, v1, -⟩ := image_circles_of_eqOn_boundaryTurn hρt
  obtain ⟨U, hU, hout, hUeq⟩ := hf.exists_fourHoled
  have himg : ∀ i, (f i ∘ ρ ∘ ρ) '' openHoledDisc 2 pantsHoles =
      f i '' openHoledDisc 2 pantsHoles := fun i => by
    rw [image_comp, image_comp, hρo.image_eq, hρo.image_eq]
  have hP : ∀ i, IsPants N (f i '' openHoledDisc 2 pantsHoles) := fun i => (hf.isPieceChart i).2.2.1
  -- the parameters match on the curve
  have hmatch : ∀ x, (f true ∘ ρ ∘ ρ) (GenusZero.circlePoint 0 2 x) =
      (f false ∘ ρ ∘ ρ) (GenusZero.circlePoint (-1) (1 / 2) x) := fun x => by
    have e : GenusZero.circlePoint 0 2 x = 4 * (GenusZero.circlePoint (-1) (1 / 2) x + 1) := by
      rw [GenusZero.circlePoint, GenusZero.circlePoint]
      push_cast
      ring
    have hw : ‖GenusZero.circlePoint (-1) (1 / 2) x + 1‖ = 1 / 2 := by
      rw [← sub_neg_eq_add, norm_circlePoint_sub _ (by norm_num)]
    rw [e]
    generalize GenusZero.circlePoint (-1) (1 / 2) x = w at hw
    have h : ‖-1 - conj (4 * (w + 1)) / 4 + 1‖ = 1 / 2 := by
      rw [show -1 - conj (4 * (w + 1)) / 4 + 1 = -(conj (4 * (w + 1)) / 4) by ring, norm_neg,
        norm_div, RCLike.norm_conj, norm_mul, hw]
      norm_num
    show f true (ρ (ρ _)) = f false (ρ (ρ _))
    rw [(turn_turn_apply hρt _).2.2 (by rw [norm_mul, hw]; norm_num),
      (turn_turn_apply hρt w).2.1 hw, ← hf.map_mirror true _ (.inr h)]
    congr 1
    simp [mirror, map_ofNat]
    ring
  obtain ⟨φ, hφ, hφU, hin, hgt⟩ := exists_glueChart hχo hl hr ho hU hUeq
    (hf.pairwise_disjoint (by simp)) (hf.holeCircle_mem true).1 (hP true) (hP false) (hst true).1
    (hst false).1 (himg true) (himg false) (by
      rw [image_comp, image_comp, h0, h1]
      rfl) isPantsSymmetry_refl isPantsSymmetry_refl isOrientationPreservingAt_id hmatch
  have hval : ∀ z ∈ holedDisc 2 pantsHoles,
      φ (z - 1) = f true (ρ (ρ z)) ∧ φ (χ z) = f false (ρ (ρ z)) := fun z hz => by
    refine ⟨?_, ?_⟩
    · have := hin (z - 1) (by
        rw [sub_add_cancel]
        exact mem_closedBall_zero_iff.1 hz.1)
      rwa [sub_add_cancel] at this
    · have := hgt (χ z) (((fusionChart_sides hl hr ho _).1.1.1 (by rwa [χ.symm_apply_apply])).2.1)
      rwa [χ.symm_apply_apply] at this
  refine ⟨φ, ⟨hout ▸ hφ, ?_, ?_, ?_⟩, hval⟩
  · have e : fusionCurve = (fun z => z - 1) '' sphere (0 : ℂ) 2 := by
      ext z
      exact ⟨fun hz => ⟨z + 1, by simpa [fusionCurve] using hz, add_sub_cancel_right z 1⟩, by
        rintro ⟨w, hw, rfl⟩
        simpa [fusionCurve] using hw⟩
    rw [e, image_image, image_congr fun z hz => (hval z (circle_subset outer_mem_circles hz)).1,
      ← image_image (f true), ← image_image ρ ρ, h0, h1]
    rfl
  · have h := (hval outerPoint (circle_subset outer_mem_circles (by simp [outerPoint]))).1
    rw [v0, v1, show outerPoint - 1 = fusionPoint by rw [outerPoint, fusionPoint]; ring] at h
    rw [h]
    refine ((hf.isPieceChart true).2.2.2.2.2 (by simp [PantsModel.vertices_eq])).resolve_right
      fun hm => hf.hole_notMem true _ (.inr norm_points.1) (X.markedPoints_subset hm)
  · -- the seams are those of the two pairs of pants
    have hsub : ∀ s ∈ standardSeams, s ⊆ holedDisc 2 pantsHoles := fun s hs =>
      PantsModel.carrier_eq ▸ (PantsModel.seams_subset isPantsSeams_standardSeams hs).1
    have hseam : ∀ i, seamsIn N.seams (f i '' openHoledDisc 2 pantsHoles) =
        (fun s => (f i ∘ ρ ∘ ρ) '' s) '' standardSeams := fun i => himg i ▸ (hst i).2
    rw [fusionSeams_eq_union hs, image_union, image_image, image_image]
    have h1 : (fun s => φ '' ((fun z => z - 1) '' s)) '' standardSeams =
        seamsIn N.seams (f true '' openHoledDisc 2 pantsHoles) := by
      rw [hseam]
      refine image_congr fun s hs => ?_
      rw [image_image]
      exact image_congr fun z hz => (hval z (hsub s hs hz)).1
    have h2 : (fun s => φ '' (χ '' s)) '' standardSeams =
        seamsIn N.seams (f false '' openHoledDisc 2 pantsHoles) := by
      rw [hseam]
      refine image_congr fun s hs => ?_
      rw [image_image]
      exact image_congr fun z hz => (hval z (hsub s hs hz)).2
    rw [h1, h2, hφU]
    ext A
    rw [mem_seamsIn_iff_exists_isPants hU]
    constructor
    · rintro ⟨P, hP', hPU, hA⟩
      obtain ⟨x, hx⟩ := (isConnected_of_isCutComponent hP').nonempty
      have key : ∀ i, x ∈ f i '' openHoledDisc 2 pantsHoles →
          A ∈ seamsIn N.seams (f i '' openHoledDisc 2 pantsHoles) := fun i hi =>
        ((eq_or_disjoint (hP i) hP').resolve_right fun hd => disjoint_left.1 hd hx hi) ▸ hA
      rcases hUeq.subset (hPU hx) with (h | h) | h
      · exact .inl (key true h)
      · exact absurd h ((mem_region.1 (subset_region hP' hx)).2 _ (hf.holeCircle_mem true).1)
      · exact .inr (key false h)
    · rintro (h | h)
      exacts [⟨_, hP true, hUeq ▸ fun x hx => .inl (.inl hx), h⟩,
        ⟨_, hP false, hUeq ▸ fun x hx => .inr hx, h⟩]

omit [FiniteDimensional ℝ E] in
/-- The pairs of pants inside and outside the mirror image of the fusion curve. -/
theorem mem_four_of_mem_pants (hl : ∀ z : ℂ, ‖z + 1‖ ≤ 1 / 2 → χ z = 4 * z + 3)
    (hr : ∀ z : ℂ, ‖z - 1‖ ≤ 1 / 2 → χ z = z + 1) (ho : ∀ z : ℂ, 2 ≤ ‖z‖ → χ z = 2 * z) {z : ℂ} :
    (z ∈ holedDisc 2 pantsHoles → z + 1 ∈ FusionWitness.sphere4.carrier ∧
      mirror (χ (mirror z)) ∈ FusionWitness.sphere4.carrier) ∧
    (z ∈ openHoledDisc 2 pantsHoles → z + 1 ∈ openHoledDisc 4 fourHoles ∧
      mirror (χ (mirror z)) ∈ openHoledDisc 4 fourHoles ∧ 2 < ‖mirror (χ (mirror z)) - 1‖) := by
  have hm := (fusionChart_sides hl hr ho (χ (mirror z))).1
  rw [χ.symm_apply_apply] at hm
  have h1 := norm_sub_le (χ (mirror z) + 2) (1 : ℂ)
  have h2 := norm_add_le (χ (mirror z)) (1 : ℂ)
  rw [show χ (mirror z) + 2 - 1 = χ (mirror z) + 1 by ring, norm_one] at h1
  rw [norm_one] at h2
  have h3 := norm_add_le z (1 : ℂ)
  have h4 := norm_sub_le (z + 3) z
  rw [norm_one] at h3
  rw [add_sub_cancel_left, Complex.norm_ofNat] at h4
  have e : z + 1 + 2 = z + 3 ∧ z + 1 - 2 = z - 1 := by constructor <;> ring
  refine ⟨fun hz => ⟨?_, mirror_mem_carrier ?_⟩, fun hz => ⟨?_, ?_, ?_⟩⟩
  · rw [FusionWitness.carrier_eq, mem_four_iff]
    rw [PantsPaths.mem_closedPants] at hz
    rw [e.1, e.2]
    exact ⟨by linarith, by linarith, hz.2⟩
  · have := hm.1.1 ((isPantsSymmetry_mirror.mem_iff z).2 hz)
    rw [FusionWitness.carrier_eq, mem_four_iff]
    exact ⟨this.1, by linarith, by linarith, this.2.2⟩
  · rw [mem_openHoledDisc_pants] at hz
    rw [FusionWitness.mem_openHoledDisc_iff, e.1, e.2]
    exact ⟨by linarith, by linarith, hz.2⟩
  · have := hm.2.1 ((isPantsSymmetry_mirror.mem_open_iff z).2 hz)
    rw [← FusionWitness.inner_eq, FusionWitness.mirror_mem_inner, FusionWitness.inner_eq,
      FusionWitness.mem_openHoledDisc_iff]
    exact ⟨this.1, by linarith, by linarith, this.2.2⟩
  · rw [(norm_mirror _).1]
    exact (hm.2.1 ((isPantsSymmetry_mirror.mem_open_iff z).2 hz)).2.1

/-- **The fusion** of a standard marking of a torus with two holes.  The chart `ψ` has the boundary
circles as holes, and both holes of `φ` lie over the first curve.  The four equations write the
crossings between the old pairs of pants and the loops around two holes with the new seams. -/
theorem IsGluing.exists_fusion {N : StandardMarking X}
    (hf : IsGluing X N.1.curves (N.1.points ∪ X.markedPoints) (!·) f)
    (hs : ∀ i, N.1.IsStandardChart (f i)) :
    ∃ (M : StandardMarking X) (φ ψ : ℂ → S) (Φ Ψ : C(closedPants, S)),
      N.1.IsFusionMove M.1 ∧ M.1.IsStandardChart φ ∧ M.1.IsStandardChart ψ ∧
      f true '' holeCircle 1 ∈ M.1.curves ∧
      (∀ a ∈ pantsHoles, φ '' holeCircle a = f true '' holeCircle 1) ∧
      (∀ z, ‖z‖ = 2 → φ z ∉ f true '' holeCircle 1) ∧ (∀ z, IsHole z → φ (mirror z) = φ z) ∧
      Disjoint (φ '' openHoledDisc 2 pantsHoles) (ψ '' openHoledDisc 2 pantsHoles) ∧
      (∀ z, ‖z + 1‖ = 1 / 2 → ψ z = f true (-4 * conj (z + 1))) ∧
      (∀ z, ‖z - 1‖ = 1 / 2 → ψ z = f false (-4 * conj (z - 1))) ∧
      (∀ z : closedPants, Φ z = φ z) ∧ (∀ z : closedPants, Ψ z = ψ z) ∧
      ∃ (hl : Ψ left = hf.map true outer) (hr : Ψ right = hf.map false outer)
        (ho : Ψ outer = Φ outer) (hc : Φ left = Φ right),
      crossing (hf.map true) (hf.map false) (hf.isNext true).right_eq =
        (mapClass Ψ hl ho (classOf leftOuter)).trans
          ((mapClass Φ rfl rfl (classOf rightOuter)).symm.trans
            ((mapClass Φ hc rfl (classOf leftOuter)).trans
              (mapClass Ψ hr ho (classOf rightOuter)).symm)) ∧
      crossing (hf.map false) (hf.map true) (hf.isNext false).right_eq =
        (mapClass Ψ hl hr (classOf leftRight)).symm ∧
      rightTail (hf.map true) = (mapClass Ψ hl ho (classOf leftOuter)).trans
        ((rightTail Φ).trans (mapClass Ψ hl ho (classOf leftOuter)).symm) ∧
      mapClass Ψ hr hr (classOf rightLoop) = (rim (hf.map false)).symm := by
  have := X.t2Space
  obtain ⟨ρ, hρc, hρb, hρo, hρp, hρi, hρt, hρs⟩ := exists_axialPantsRotation
  obtain ⟨ν, hνp, hνc, hνi, hνl, hνr, hνo, hνs⟩ := GenusZero.exists_fusionChart
  have hturn : ∀ {M : Marking X} {φ : ℂ → S}, M.IsStandardChart φ → M.IsStandardChart (φ ∘ ρ) :=
    fun h => isStandardChart_comp_turn h hρc hρb hρo hρp hρt hρs
  obtain ⟨χ, ⟨hχ, hχc, hχp, hχs⟩, hval⟩ :=
    hf.exists_chart (fun i => hturn (hturn (hs i))) hρo hρt hνp hνl hνr hνo hνs
  obtain ⟨hπ, -, hcur, hpt, hseam⟩ := exists_push_fusion (hf.holeCircle_mem true).1 hχ hχc hχp hχs
  have hmem := fun {z : ℂ} => mem_four_of_mem_pants hνl hνr hνo (z := z)
  -- the charts
  let M : Marking X := hπ.push FusionWitness.mirrorMarking
  let φ : ℂ → S := (fun z => χ (FusionWitness.lift (mirror (ν (mirror z))))) ∘ ρ
  let ψ : ℂ → S := fun z => χ (FusionWitness.lift (z + 1))
  have hφ : M.IsStandardChart φ :=
    hturn (hπ.isStandardChart_comp (isStandardChart_outside hνp hνl hνr hνo hνs))
  have hψ : M.IsStandardChart ψ := hπ.isStandardChart_comp isStandardChart_inside
  have hφv : ∀ z ∈ holedDisc 2 pantsHoles, φ z = χ (mirror (ν (mirror (ρ z)))) := fun z hz =>
    congrArg χ (FusionWitness.val_lift (hmem.1 (hρb.mapsTo hz)).2)
  have hψv : ∀ z ∈ holedDisc 2 pantsHoles, ψ z = χ (z + 1) := fun z hz =>
    congrArg χ (FusionWitness.val_lift (hmem.1 hz).1)
  have hM : M.IsStandard := hπ.isStandard_push N.2 FusionEdge.isStandard_mirrorMarking
  let Φ : C(closedPants, S) :=
    ⟨fun z => φ z, hφ.1.1.comp_continuous continuous_subtype_val Subtype.prop⟩
  let Ψ : C(closedPants, S) :=
    ⟨fun z => ψ z, hψ.1.1.comp_continuous continuous_subtype_val Subtype.prop⟩
  -- their values on the circles
  have hsub : ∀ {z : ℂ}, ‖z‖ = 2 ∨ ‖z + 1‖ = 1 / 2 ∨ ‖z - 1‖ = 1 / 2 → z ∈ holedDisc 2 pantsHoles :=
    fun {z} h => by
      rcases h with h | h | h
      exacts [circle_subset outer_mem_circles (mem_sphere_zero_iff_norm.2 h),
        circle_subset left_mem_circles (mem_sphere_iff_norm.2 (by rwa [sub_neg_eq_add])),
        circle_subset right_mem_circles (mem_sphere_iff_norm.2 h)]
  have hφr : ∀ z, ‖z - 1‖ = 1 / 2 → φ z = f true z := fun z hz => by
    have h : ‖z - 2 + 1‖ = 1 / 2 := by rwa [show z - 2 + 1 = z - 1 by ring]
    rw [hφv z (hsub (.inr (.inr hz))), (turn_apply hρt z).1 hz,
      hνr _ (by rw [(norm_mirror _).1, h]), show mirror (mirror (z - 2) + 1) = z - 2 - 1 by
        simp [mirror, map_ofNat]; ring, (hval _ (hsub (.inr (.inl h)))).1,
      (turn_turn_apply hρt _).2.1 h, sub_add_cancel]
  have hφl : ∀ z, ‖z + 1‖ = 1 / 2 → φ z = f false z := fun z hz => by
    have h : ‖-4 * conj (z + 1)‖ = 2 := by
      rw [norm_mul, RCLike.norm_conj, hz]
      norm_num
    have h' : ‖mirror (-4 * conj (z + 1))‖ = 2 := by rw [mirror, norm_neg, RCLike.norm_conj, h]
    rw [hφv z (hsub (.inr (.inl hz))), (turn_apply hρt z).2.1 hz, hνo _ h'.ge,
      show mirror (2 * mirror (-4 * conj (z + 1))) = 2 * (-4 * conj (z + 1)) by
        simp [mirror, map_ofNat], ← hνo _ h.ge, (hval _ (hsub (.inl h))).2,
      (turn_turn_apply hρt _).2.2 h]
    congr 1
    simp [map_ofNat]
    ring
  have hφo : ∀ z, ‖z‖ = 2 → φ z = χ (mirror z + 1) := fun z hz => by
    rw [hφv z (hsub (.inl hz)), (turn_apply hρt z).2.2 hz, hνl _ (by
      rw [(norm_mirror _).2, show 1 - conj z / 4 - 1 = -(conj z / 4) by ring, norm_neg, norm_div,
        RCLike.norm_conj, hz]
      norm_num)]
    congr 1
    simp [mirror, map_ofNat]
    ring
  -- the two curves differ
  have hc : f true '' holeCircle 1 ∈ N.1.curves \ {f true '' holeCircle (-1)} := by
    refine ⟨(hf.holeCircle_mem true).2, fun e => ?_⟩
    obtain ⟨w, hw, h⟩ := (Set.ext_iff.1 e _).1
      (mem_image_of_mem _ (mem_sphere_iff_norm.2 norm_points.2))
    have hw' : ‖w + 1‖ = 1 / 2 := by rwa [← sub_neg_eq_add, ← mem_sphere_iff_norm]
    obtain rfl := hf.injOn (i := true) (by simp) (hsub (.inr (.inl hw'))) (hsub (.inr (.inr
      norm_points.2))) h
    have := norm_sub_le (rightPoint + 1) (rightPoint - 1)
    rw [show rightPoint + 1 - (rightPoint - 1) = (2 : ℂ) by ring, Complex.norm_ofNat, hw',
      norm_points.2] at this
    norm_num at this
  refine ⟨⟨M, hM⟩, φ, ψ, Φ, Ψ,
    ⟨_, (hf.holeCircle_mem true).1, χ, hχ, hχc, hχp, hχs, hcur, hpt, hseam⟩, hφ, hψ,
    hcur.symm.subset (mem_insert_of_mem _ hc), ?_, ?_, ?_, ?_, ?_, ?_, fun _ => rfl, fun _ => rfl, ?_⟩
  · have h1 : φ '' holeCircle 1 = f true '' holeCircle 1 :=
      image_congr fun z hz => hφr z (mem_sphere_iff_norm.1 hz)
    have h2 : φ '' holeCircle (-1) = f true '' holeCircle 1 := by
      have e : holeCircle 1 = mirror '' holeCircle (-1) := by
        rw [holeCircle, holeCircle, FusionWitness.mirror_image_sphere]
        simp [mirror]
      rw [e, image_image]
      refine image_congr fun z hz => ?_
      have hz' : ‖z + 1‖ = 1 / 2 := by rwa [← sub_neg_eq_add, ← mem_sphere_iff_norm]
      exact (hφl z hz').trans (hf.map_mirror false z (.inr hz')).symm
    intro a ha
    simp only [pantsHoles, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    exacts [h2, h1]
  · intro z hz h
    rw [hφo z hz] at h
    refine (mem_region.1 (subset_region hχ.2.2.1 (mem_image_of_mem χ ?_))).2 _ hc h
    rw [← FusionWitness.inner_eq, show mirror z + 1 = mirror (z - 1) by simp [mirror]; ring]
    exact FusionWitness.isCut_mirror.1 (mem_image_of_mem mirror (by simpa [fusionCurve] using hz))
  · rintro z (hz | hz)
    · rw [hφr z hz, hφl _ (by rw [(norm_mirror z).2, hz])]
      exact hf.map_mirror true z (.inl hz)
    · rw [hφl z hz, hφr _ (by rw [(norm_mirror z).1, hz])]
      exact hf.map_mirror false z (.inr hz)
  · rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    rw [hφv z (openHoledDisc_subset 2 _ hz), hψv w (openHoledDisc_subset 2 _ hw)] at e
    have h1 := hmem.2 hw
    have h2 := hmem.2 (hρo.mapsTo hz)
    have := hχ.2.1 h1.1 h2.2.1 e
    rw [← this, add_sub_cancel_right] at h2
    linarith [(mem_openHoledDisc_pants.1 hw).1, h2.2.2]
  · intro z hz
    have h : ‖z + 2 - 1‖ = 1 / 2 := by rwa [show z + 2 - 1 = z + 1 by ring]
    rw [hψv z (hsub (.inr (.inl hz))), show z + 1 = z + 2 - 1 by ring,
      (hval _ (hsub (.inr (.inr h)))).1, (turn_turn_apply hρt _).1 h]
  · intro z hz
    rw [hψv z (hsub (.inr (.inr hz))), ← hνr z hz.le, (hval _ (hsub (.inr (.inr hz)))).2,
      (turn_turn_apply hρt _).1 hz]
  · exact hf.classes_of_chart hχ.1 hρc hρb hρi hρt hνc hνi hνl hνr hνo (fun z hz => (hval z hz).1)
      (fun z hz => (hval z hz).2) (fun z => hψv z z.2) (fun z => hφv z z.2)

end AdditionalLemmas.Lego
