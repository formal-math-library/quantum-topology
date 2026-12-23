/-
A chart of a four-holed sphere made of two pairs of pants of a standard marking.
-/
import Canon.BordismPresentation.GenusZero.Proofs.Fusion
import Canon.BordismPresentation.GenusZero.Witnesses.FusionChart
import Canon.Lemmas.BordismPresentation.GenusZero.CircleCompare
import Canon.Lemmas.BordismPresentation.GenusZero.Decomposition
import Canon.Lemmas.BordismPresentation.GenusZero.PantsReparam
import Canon.Lemmas.BordismPresentation.Markings.Lego.PieceCases

/-!
# The chart of a four-holed piece

A piece of type `(0, 4)` of a standard marking consists of a curve and two pairs of pants.  Their
charts, one with the curve outside and the other with it about the left hole, after the
parameters on the curve are matched, are together a chart of the piece by the standard four-holed
sphere.  The two pants then meet on opposite sides of the curve, so orientation is kept across it.

## Main results

* `BordismPresentation.Markings.exists_fourHoledChart`
-/

open scoped Manifold ContDiff Topology
open Set Metric Surface Filter

noncomputable section

namespace BordismPresentation.Markings

open GenusZero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M : Marking X} {U P Q c : Set S}

omit [FiniteDimensional ℝ E] in
/-- A pair of pants of a standard marking has a standard chart with a given neighbouring curve
outside. -/
theorem exists_outerChart (hM : M.IsStandard) (hP : IsPants M P) (hc : c ∈ M.curves)
    (hcP : c ⊆ closure P) :
    ∃ φ : ℂ → S, M.IsStandardChart φ ∧ φ '' Planar.openHoledDisc 2 Planar.pantsHoles = P ∧
      φ '' sphere 0 2 = c := by
  have := X.t2Space
  obtain ⟨x, hx⟩ := (isConnected_of_isCutComponent hP).nonempty
  obtain ⟨φ₀, hφ₀, hx₀⟩ := hM x (subset_region hP hx)
  have hφP : φ₀ '' Planar.openHoledDisc 2 Planar.pantsHoles = P :=
    (eq_connectedComponentIn_of_mem hφ₀.1.2.2.1 hx₀).trans
      (eq_connectedComponentIn_of_mem hP hx).symm
  have hclK : closure P ⊆ φ₀ '' Planar.holedDisc 2 Planar.pantsHoles :=
    closure_minimal (hφP.symm.subset.trans (image_mono (openHoledDisc_subset 2 _)))
      (isCompact_closedPants.image_of_continuousOn hφ₀.1.1).isClosed
  obtain ⟨y, hy⟩ := (M.isSimpleClosedCurve c hc).isConnected.nonempty
  obtain ⟨z, hz, rfl⟩ := hclK (hcP hy)
  rcases GenusZero.mem_pants_iff.1 hz with hz' | ⟨C, hC, hzC⟩
  · exact absurd hy
      ((mem_region.1 (subset_region hP (hφP ▸ mem_image_of_mem φ₀ hz'))).2 c hc)
  · have hCc : φ₀ '' C = c := by
      rcases (hφ₀.1.2.2.2.2.1 C hC).2 with h | ⟨w, -, hw⟩
      · by_contra hne
        exact disjoint_left.1 (M.pairwise_disjoint h hc hne) (mem_image_of_mem φ₀ hzC) hy
      · exact absurd (connectedComponentIn_subset _ _ (hw ▸ mem_image_of_mem φ₀ hzC))
          (disjoint_left.1 (M.disjoint_boundary c hc) hy)
    obtain ⟨φ, hφ, himg, hout⟩ := exists_standardChart_outer hφ₀ hC
    exact ⟨φ, hφ, himg.trans hφP, hout.trans hCc⟩

omit [FiniteDimensional ℝ E] in
/-- A pair of pants of a standard marking has a standard chart with a given neighbouring curve
about the left hole. -/
theorem exists_leftChart (hM : M.IsStandard) (hP : IsPants M P) (hc : c ∈ M.curves)
    (hcP : c ⊆ closure P) :
    ∃ φ : ℂ → S, M.IsStandardChart φ ∧ φ '' Planar.openHoledDisc 2 Planar.pantsHoles = P ∧
      φ '' sphere (-1) (1 / 2) = c := by
  obtain ⟨φ, hφ, himg, hout⟩ := exists_outerChart hM hP hc hcP
  obtain ⟨ρ, hρc, hb, hbo, ho, h0, h1, h2, v0, v1, v2, hs⟩ := exists_pantsRotation
  refine ⟨φ ∘ ρ, isStandardChart_comp_symmetry hφ hρc hb hbo ho (fun D hD => ?_) ?_ hs, ?_, ?_⟩
  · rcases mem_pantsCircles.1 hD with rfl | rfl | rfl
    · exact h0 ▸ mem_pantsCircles.2 (Or.inr (Or.inr rfl))
    · exact h2 ▸ mem_pantsCircles.2 (Or.inl rfl)
    · exact h1 ▸ mem_pantsCircles.2 (Or.inr (Or.inl rfl))
  · rw [PantsModel.vertices_eq]
    rintro z (rfl | rfl | rfl) <;> simp [v0, v1, v2]
  · rw [image_comp, hbo.image_eq, himg]
  · rw [image_comp, h2, hout]

/-- The outer piece of the fusion model: how its chart carries the three circles of the standard
pair of pants. -/
theorem fusionChart_sides {χ : ℂ ≃ₜ ℂ} (hl : ∀ z : ℂ, ‖z + 1‖ ≤ 1 / 2 → χ z = 4 * z + 3)
    (hr : ∀ z : ℂ, ‖z - 1‖ ≤ 1 / 2 → χ z = z + 1) (ho : ∀ z : ℂ, 2 ≤ ‖z‖ → χ z = 2 * z)
    (z : ℂ) :
    ((χ.symm z ∈ Planar.holedDisc 2 Planar.pantsHoles ↔
        ‖z‖ ≤ 4 ∧ 2 ≤ ‖z + 1‖ ∧ 1 / 2 ≤ ‖z - 2‖) ∧
      (χ.symm z ∈ Planar.openHoledDisc 2 Planar.pantsHoles ↔
        ‖z‖ < 4 ∧ 2 < ‖z + 1‖ ∧ 1 / 2 < ‖z - 2‖)) ∧
      (‖z‖ = 4 → χ.symm z ∈ sphere 0 2) ∧ (‖z - 2‖ = 1 / 2 → χ.symm z ∈ sphere 1 (1 / 2)) ∧
      (‖z + 1‖ ≤ 2 → χ.symm z = (z - 3) / 4) := by
  set w := χ.symm z with hw
  have hz : χ w = z := χ.apply_symm_apply z
  have h4 : (4 ≤ ‖z‖ → w = z / 2) ∧ (‖z + 1‖ ≤ 2 → w = (z - 3) / 4) ∧
      (‖z - 2‖ ≤ 1 / 2 → w = z - 1) := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [hw, Homeomorph.symm_apply_eq]
    · rw [ho _ (by rw [norm_div, Complex.norm_ofNat]; linarith)]
      ring
    · rw [hl _ (by
        rw [show (z - 3) / 4 + 1 = (z + 1) / 4 by ring, norm_div, Complex.norm_ofNat]
        linarith)]
      ring
    · rw [hr _ (by rwa [show z - 1 - 1 = z - 2 by ring])]
      ring
  have h2 : (2 ≤ ‖w‖ → ‖z‖ = 2 * ‖w‖) ∧ (4 ≤ ‖z‖ → ‖z‖ = 2 * ‖w‖) := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← hz, ho w h, norm_mul, Complex.norm_ofNat]
    · rw [h4.1 h, norm_div, Complex.norm_ofNat]
      ring
  have hL : (‖w + 1‖ ≤ 1 / 2 → ‖z + 1‖ = 4 * ‖w + 1‖) ∧
      (‖z + 1‖ ≤ 2 → ‖z + 1‖ = 4 * ‖w + 1‖) := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← hz, hl w h, show 4 * w + 3 + 1 = 4 * (w + 1) by ring, norm_mul, Complex.norm_ofNat]
    · rw [h4.2.1 h, show (z - 3) / 4 + 1 = (z + 1) / 4 by ring, norm_div, Complex.norm_ofNat]
      ring
  have hR : (‖w - 1‖ ≤ 1 / 2 → ‖z - 2‖ = ‖w - 1‖) ∧ (‖z - 2‖ ≤ 1 / 2 → ‖z - 2‖ = ‖w - 1‖) := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← hz, hr w h, show w + 1 - 2 = w - 1 by ring]
    · rw [h4.2.2 h, show z - 1 - 1 = z - 2 by ring]
  refine ⟨⟨?_, ?_⟩, fun h => ?_, fun h => ?_, h4.2.1⟩
  · simp only [Planar.holedDisc, Planar.pantsHoles, Set.mem_sdiff, mem_closedBall, dist_eq_norm,
      sub_zero, Finset.mem_insert, Finset.mem_singleton, iUnion_iUnion_eq_or_left,
      iUnion_iUnion_eq_left, mem_union, mem_ball, not_or, not_lt, sub_neg_eq_add]
    constructor
    · rintro ⟨h1, h3, h5⟩
      refine ⟨?_, ?_, ?_⟩ <;> by_contra h <;> rw [not_le] at h
      exacts [absurd (h2.2 h.le) (by intro e; linarith),
        absurd (hL.2 h.le) (by intro e; linarith), absurd (hR.2 h.le) (by intro e; linarith)]
    · rintro ⟨h1, h3, h5⟩
      refine ⟨?_, ?_, ?_⟩ <;> by_contra h <;> rw [not_le] at h
      exacts [absurd (h2.1 h.le) (by intro e; linarith),
        absurd (hL.1 h.le) (by intro e; linarith), absurd (hR.1 h.le) (by intro e; linarith)]
  · rw [Planar.mem_openHoledDisc_pants]
    constructor
    · rintro ⟨h1, h3, h5⟩
      refine ⟨?_, ?_, ?_⟩ <;> by_contra h <;> rw [not_lt] at h
      exacts [absurd (h2.2 h) (by intro e; linarith), absurd (hL.2 h) (by intro e; linarith),
        absurd (hR.2 h) (by intro e; linarith)]
    · rintro ⟨h1, h3, h5⟩
      refine ⟨?_, ?_, ?_⟩ <;> by_contra h <;> rw [not_lt] at h
      exacts [absurd (h2.1 h) (by intro e; linarith), absurd (hL.1 h) (by intro e; linarith),
        absurd (hR.1 h) (by intro e; linarith)]
  · rw [mem_sphere_zero_iff_norm]
    linarith [h2.2 h.ge]
  · rw [mem_sphere_iff_norm]
    linarith [hR.2 h.le]

/-- A symmetry of the standard pair of pants: a homeomorphism of the plane which keeps it, its
interior, its outer circle, its set of circles and its set of lowest points. -/
structure IsPantsSymmetry (J : ℂ ≃ₜ ℂ) : Prop where
  mem_iff : ∀ w, J w ∈ Planar.holedDisc 2 Planar.pantsHoles ↔
    w ∈ Planar.holedDisc 2 Planar.pantsHoles
  mem_open_iff : ∀ w, J w ∈ Planar.openHoledDisc 2 Planar.pantsHoles ↔
    w ∈ Planar.openHoledDisc 2 Planar.pantsHoles
  image_outer : J '' sphere 0 2 = sphere 0 2
  image_circle : ∀ C ∈ Planar.circles 2 Planar.pantsHoles,
    J '' C ∈ Planar.circles 2 Planar.pantsHoles
  mapsTo_vertices : MapsTo J (Planar.vertices 2 Planar.pantsHoles)
    (Planar.vertices 2 Planar.pantsHoles)

/-- The identity is a symmetry. -/
theorem isPantsSymmetry_refl : IsPantsSymmetry (Homeomorph.refl ℂ) where
  mem_iff _ := Iff.rfl
  mem_open_iff _ := Iff.rfl
  image_outer := image_id _
  image_circle C hC := (image_id C).symm ▸ hC
  mapsTo_vertices := mapsTo_id _

/-- The mirror as a homeomorphism. -/
def mirrorHomeo : ℂ ≃ₜ ℂ :=
  Complex.conjLIE.toHomeomorph.trans (Homeomorph.neg ℂ)

/-- The mirror, spelt out. -/
theorem mirrorHomeo_apply (z : ℂ) : mirrorHomeo z = -(starRingEnd ℂ) z := rfl

/-- The mirror is a symmetry. -/
theorem isPantsSymmetry_mirror : IsPantsSymmetry mirrorHomeo := by
  have hn : ∀ w, ‖mirrorHomeo w‖ = ‖w‖ ∧ ‖mirrorHomeo w + 1‖ = ‖w - 1‖ ∧
      ‖mirrorHomeo w - 1‖ = ‖w + 1‖ := fun w => by
    refine ⟨by simp [mirrorHomeo_apply], ?_, ?_⟩
    · rw [mirrorHomeo_apply, show -(starRingEnd ℂ) w + 1 = -(starRingEnd ℂ) (w - 1) by simp; ring,
        norm_neg, Complex.norm_conj]
    · rw [mirrorHomeo_apply, show -(starRingEnd ℂ) w - 1 = -(starRingEnd ℂ) (w + 1) by simp; ring,
        norm_neg, Complex.norm_conj]
  have hinv : ∀ w, mirrorHomeo (mirrorHomeo w) = w := fun w => by simp [mirrorHomeo_apply]
  have himg : ∀ {A B : Set ℂ}, (∀ w, w ∈ A ↔ mirrorHomeo w ∈ B) → mirrorHomeo '' A = B :=
    fun {A B} h => Subset.antisymm (image_subset_iff.2 fun w hw => (h w).1 hw)
      fun w hw => ⟨mirrorHomeo w, (h _).2 ((hinv w).symm ▸ hw), hinv w⟩
  have hout : mirrorHomeo '' sphere 0 2 = sphere 0 2 :=
    himg fun w => by simp [(hn w).1]
  refine ⟨fun w => ?_, fun w => ?_, hout, fun C hC => ?_, ?_⟩
  · simp [Planar.holedDisc, Planar.pantsHoles, dist_eq_norm, hn]
    tauto
  · simp only [Planar.mem_openHoledDisc_pants, hn]
    tauto
  · rcases mem_pantsCircles.1 hC with rfl | rfl | rfl
    · rwa [hout]
    · exact mem_pantsCircles.2 (Or.inr (Or.inr (himg fun w => by
        simp [mem_sphere_iff_norm, (hn w).2.2])))
    · exact mem_pantsCircles.2 (Or.inr (Or.inl (himg fun w => by
        simp [mem_sphere_iff_norm, (hn w).2.1])))
  · rw [PantsModel.vertices_eq]
    rintro z (rfl | rfl | rfl) <;>
      simp [mirrorHomeo_apply, Planar.leftPoint, Planar.rightPoint, Planar.outerPoint,
        map_ofNat] <;> norm_num [Complex.ext_iff]

/-- Charts of two pants on the two sides of a curve, agreeing on it, give a chart of the piece
which they form with it: the first one inside the fusion curve, the second one outside it. -/
theorem exists_glueChart [T2Space S] {χ : ℂ ≃ₜ ℂ} (hχo : ∀ z, IsOrientationPreservingAt χ z)
    (hl : ∀ z : ℂ, ‖z + 1‖ ≤ 1 / 2 → χ z = 4 * z + 3) (hr : ∀ z : ℂ, ‖z - 1‖ ≤ 1 / 2 → χ z = z + 1)
    (ho : ∀ z : ℂ, 2 ≤ ‖z‖ → χ z = 2 * z) (hU : M.IsAdapted U) (hUeq : U = P ∪ c ∪ Q)
    (hPQ : Disjoint P Q) (hc : c ∈ M.curves) (hP : IsPants M P) (hQ : IsPants M Q) {φP φQ : ℂ → S}
    (hφP : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 Planar.pantsHoles φP)
    (hφQ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 Planar.pantsHoles φQ)
    (himgP : φP '' Planar.openHoledDisc 2 Planar.pantsHoles = P)
    (himgQ : φQ '' Planar.openHoledDisc 2 Planar.pantsHoles = Q)
    (hout : φP '' sphere 0 2 = c) {J R : ℂ ≃ₜ ℂ} (hJ : IsPantsSymmetry J)
    (hR : IsPantsSymmetry R) (hRo : ∀ w, IsOrientationPreservingAt R w)
    (hmatch : ∀ x, φP (J (circlePoint 0 2 x)) = φQ (R (circlePoint (-1) (1 / 2) x))) :
    ∃ φ : ℂ → S, IsPieceChart X (outer M U) (M.points ∪ X.markedPoints) 4 Planar.fourHoles φ ∧
      φ '' Planar.openHoledDisc 4 Planar.fourHoles = U ∧
      (∀ z, ‖z + 1‖ ≤ 2 → φ z = φP (J (z + 1))) ∧ ∀ z, 2 ≤ ‖z + 1‖ → φ z = φQ (R (χ.symm z)) := by
  classical
  have hside := fun z => fusionChart_sides hl hr ho z
  let F : ℂ → S := fun z => if ‖z + 1‖ ≤ 2 then φP (J (z + 1)) else φQ (R (χ.symm z))
  have hin : ∀ z, ‖z + 1‖ ≤ 2 → F z = φP (J (z + 1)) := fun z h => if_pos h
  have hon : ∀ z, ‖z + 1‖ = 2 → φP (J (z + 1)) = φQ (R (χ.symm z)) := by
    intro z hz
    obtain ⟨x, hx⟩ : z + 1 ∈ range (circlePoint 0 2) := by
      rw [range_circlePoint 0 (by norm_num : (0 : ℝ) ≤ 2)]
      exact mem_sphere_zero_iff_norm.2 hz
    rw [← hx, hmatch, (hside z).2.2.2 hz.le, eq_sub_of_add_eq hx.symm,
      GenusZero.circlePoint, GenusZero.circlePoint]
    congr 2
    push_cast
    ring
  have hgt : ∀ z, 2 ≤ ‖z + 1‖ → F z = φQ (R (χ.symm z)) := fun z h => by
    rcases h.eq_or_lt with h | h
    · rw [hin z h.symm.le, hon z h.symm]
    · exact if_neg h.not_ge
  -- the two halves of the model
  have hmem4 : ∀ z, (z ∈ Planar.holedDisc 4 Planar.fourHoles ↔
      ‖z‖ ≤ 4 ∧ 1 / 2 ≤ ‖z + 2‖ ∧ 1 / 2 ≤ ‖z‖ ∧ 1 / 2 ≤ ‖z - 2‖) ∧
      (z ∈ Planar.openHoledDisc 4 Planar.fourHoles ↔
      ‖z‖ < 4 ∧ 1 / 2 < ‖z + 2‖ ∧ 1 / 2 < ‖z‖ ∧ 1 / 2 < ‖z - 2‖) := fun z => by
    constructor <;> simp [Planar.holedDisc, Planar.openHoledDisc, Planar.fourHoles, dist_eq_norm,
      not_lt, not_le]
  have hmem2 : ∀ w, (w ∈ Planar.holedDisc 2 Planar.pantsHoles ↔
      ‖w‖ ≤ 2 ∧ 1 / 2 ≤ ‖w + 1‖ ∧ 1 / 2 ≤ ‖w - 1‖) := fun w => by
    simp [Planar.holedDisc, Planar.pantsHoles, dist_eq_norm, not_lt]
  have hsh : ∀ z : ℂ, z + 1 + 1 = z + 2 ∧ z + 1 - 1 = z := fun z => by constructor <;> ring
  have hnear : ∀ z : ℂ, ‖z + 1‖ ≤ 2 → ‖z‖ ≤ 3 ∧ 1 ≤ ‖z - 2‖ := fun z hz => by
    have h1 := norm_sub_le (z + 1) 1
    have h2 := norm_sub_le (z + 1) (z - 2)
    rw [add_sub_cancel_right, norm_one] at h1
    rw [show z + 1 - (z - 2) = 3 by ring, Complex.norm_ofNat] at h2
    exact ⟨by linarith, by linarith⟩
  have hfar : ∀ z : ℂ, 2 ≤ ‖z + 1‖ → 1 ≤ ‖z + 2‖ ∧ 1 ≤ ‖z‖ := fun z hz => by
    have h1 := norm_sub_le (z + 2) (1 : ℂ)
    have h2 := norm_add_le z (1 : ℂ)
    rw [show z + 2 - 1 = z + 1 by ring, norm_one] at h1
    rw [norm_one] at h2
    exact ⟨by linarith, by linarith⟩
  have hP4 : ∀ z, ‖z + 1‖ ≤ 2 →
      (z ∈ Planar.holedDisc 4 Planar.fourHoles ↔
        J (z + 1) ∈ Planar.holedDisc 2 Planar.pantsHoles) ∧
      (‖z + 1‖ < 2 → (z ∈ Planar.openHoledDisc 4 Planar.fourHoles ↔
        J (z + 1) ∈ Planar.openHoledDisc 2 Planar.pantsHoles)) := fun z hz => by
    obtain ⟨a, b⟩ := hnear z hz
    refine ⟨?_, fun hlt => ?_⟩
    · rw [(hmem4 z).1, hJ.mem_iff, hmem2, (hsh z).1, (hsh z).2]
      exact ⟨fun h => ⟨hz, h.2.1, h.2.2.1⟩, fun h => ⟨by linarith, h.2.1, h.2.2, by linarith⟩⟩
    · rw [(hmem4 z).2, hJ.mem_open_iff, Planar.mem_openHoledDisc_pants, (hsh z).1, (hsh z).2]
      exact ⟨fun h => ⟨hlt, h.2.1, h.2.2.1⟩, fun h => ⟨by linarith, h.2.1, h.2.2, by linarith⟩⟩
  have hQ4 : ∀ z, 2 ≤ ‖z + 1‖ →
      (z ∈ Planar.holedDisc 4 Planar.fourHoles ↔
        R (χ.symm z) ∈ Planar.holedDisc 2 Planar.pantsHoles) ∧
      (2 < ‖z + 1‖ → (z ∈ Planar.openHoledDisc 4 Planar.fourHoles ↔
        R (χ.symm z) ∈ Planar.openHoledDisc 2 Planar.pantsHoles)) := fun z hz => by
    obtain ⟨a, b⟩ := hfar z hz
    refine ⟨?_, fun hlt => ?_⟩
    · rw [(hmem4 z).1, hR.mem_iff, (hside z).1.1]
      exact ⟨fun h => ⟨h.1, hz, h.2.2.2⟩, fun h => ⟨h.1, by linarith, by linarith, h.2.2⟩⟩
    · rw [(hmem4 z).2, hR.mem_open_iff, (hside z).1.2]
      exact ⟨fun h => ⟨h.1, hlt, h.2.2.2⟩, fun h => ⟨h.1, by linarith, by linarith, h.2.2⟩⟩
  have hFc : ContinuousOn F (Planar.holedDisc 4 Planar.fourHoles) := by
    have h1 : ContinuousOn (fun z => φP (J (z + 1)))
        (Planar.holedDisc 4 Planar.fourHoles ∩ {z | ‖z + 1‖ ≤ 2}) :=
      hφP.1.comp (J.continuous.comp (continuous_id.add continuous_const)).continuousOn
        fun z hz => ((hP4 z hz.2).1).1 hz.1
    have h2 : ContinuousOn (fun z => φQ (R (χ.symm z)))
        (Planar.holedDisc 4 Planar.fourHoles ∩ {z | 2 ≤ ‖z + 1‖}) :=
      hφQ.1.comp (R.continuous.comp χ.symm.continuous).continuousOn
        fun z hz => ((hQ4 z hz.2).1).1 hz.1
    have hcl : IsClosed (Planar.holedDisc 4 Planar.fourHoles) :=
      isClosed_closedBall.sdiff (isOpen_biUnion fun _ _ => isOpen_ball)
    have h := (h1.congr fun z hz => hin z hz.2).union_of_isClosed (h2.congr fun z hz => hgt z hz.2)
      (hcl.inter (isClosed_le (by fun_prop) continuous_const))
      (hcl.inter (isClosed_le continuous_const (by fun_prop)))
    refine h.mono fun z hz => ?_
    rcases le_total ‖z + 1‖ 2 with h | h
    exacts [Or.inl ⟨hz, h⟩, Or.inr ⟨hz, h⟩]
  -- where the interior goes
  have hkind : ∀ z ∈ Planar.openHoledDisc 4 Planar.fourHoles,
      (‖z + 1‖ < 2 ∧ F z ∈ P) ∨ (‖z + 1‖ = 2 ∧ F z ∈ c) ∨ (2 < ‖z + 1‖ ∧ F z ∈ Q) := by
    intro z hz
    rcases lt_trichotomy ‖z + 1‖ 2 with h | h | h
    · refine Or.inl ⟨h, ?_⟩
      rw [hin z h.le, ← himgP]
      exact mem_image_of_mem φP (((hP4 z h.le).2 h).1 hz)
    · refine Or.inr (Or.inl ⟨h, ?_⟩)
      rw [hin z h.le, ← hout]
      exact mem_image_of_mem φP (hJ.image_outer.subset
        (mem_image_of_mem J (mem_sphere_zero_iff_norm.2 h)))
    · refine Or.inr (Or.inr ⟨h, ?_⟩)
      rw [hgt z h.le, ← himgQ]
      exact mem_image_of_mem φQ (((hQ4 z h.le).2 h).1 hz)
  have hPc : ∀ x ∈ P, x ∉ c := fun x hx => (mem_region.1 (subset_region hP hx)).2 c hc
  have hQc : ∀ x ∈ Q, x ∉ c := fun x hx => (mem_region.1 (subset_region hQ hx)).2 c hc
  have hFi : InjOn F (Planar.openHoledDisc 4 Planar.fourHoles) := by
    intro a ha b hb e
    rcases hkind a ha with ⟨hna, hia⟩ | ⟨hna, hia⟩ | ⟨hna, hia⟩ <;>
      rcases hkind b hb with ⟨hnb, hib⟩ | ⟨hnb, hib⟩ | ⟨hnb, hib⟩
    · rw [hin a hna.le, hin b hnb.le] at e
      simpa using J.injective
        (hφP.2.1 (((hP4 a hna.le).2 hna).1 ha) (((hP4 b hnb.le).2 hnb).1 hb) e)
    · exact absurd (e ▸ hib) (hPc _ hia)
    · exact absurd (e ▸ hib) (disjoint_left.1 hPQ hia)
    · exact absurd (e ▸ hia) (hPc _ hib)
    · rw [hin a hna.le, hin b hnb.le] at e
      have hC : sphere (0 : ℂ) 2 ∈ Planar.circles 2 Planar.pantsHoles :=
        mem_pantsCircles.2 (Or.inl rfl)
      have hm : ∀ {z : ℂ}, ‖z + 1‖ = 2 → J (z + 1) ∈ sphere (0 : ℂ) 2 := fun h =>
        hJ.image_outer.subset (mem_image_of_mem J (mem_sphere_zero_iff_norm.2 h))
      simpa using J.injective ((hφP.2.2.2.2.1 _ hC).1 (hm hna) (hm hnb) e)
    · exact absurd (e ▸ hia) (hQc _ hib)
    · exact absurd hia (disjoint_left.1 hPQ (e ▸ hib))
    · exact absurd (e ▸ hib) (hQc _ hia)
    · rw [hgt a hna.le, hgt b hnb.le] at e
      exact χ.symm.injective (R.injective
        (hφQ.2.1 (((hQ4 a hna.le).2 hna).1 ha) (((hQ4 b hnb.le).2 hnb).1 hb) e))
  have hFU : F '' Planar.openHoledDisc 4 Planar.fourHoles = U := by
    rw [hUeq]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      rcases hkind z hz with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
      exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h]
    · rintro x ((hx | hx) | hx)
      · obtain ⟨w, hw, rfl⟩ := himgP.symm.subset hx
        set z := J.symm w - 1 with hz
        have hzw : J (z + 1) = w := by simp [hz]
        have hlt : ‖z + 1‖ < 2 := by
          have := Planar.mem_openHoledDisc_pants.1 ((hJ.mem_open_iff _).1 (hzw ▸ hw))
          exact this.1
        exact ⟨z, ((hP4 z hlt.le).2 hlt).2 (hzw ▸ hw), by rw [hin z hlt.le, hzw]⟩
      · obtain ⟨v, hv, rfl⟩ := hout.symm.subset hx
        obtain ⟨u, hu, rfl⟩ := hJ.image_outer.symm.subset hv
        rw [mem_sphere_zero_iff_norm] at hu
        obtain ⟨a, b⟩ := hnear (u - 1) (by rw [sub_add_cancel, hu])
        obtain ⟨d, e⟩ := hfar (u - 1) (by rw [sub_add_cancel, hu])
        exact ⟨u - 1, (hmem4 _).2.2 ⟨by linarith, by linarith, by linarith, by linarith⟩,
          by rw [hin _ (by rw [sub_add_cancel, hu]), sub_add_cancel]⟩
      · obtain ⟨w, hw, rfl⟩ := himgQ.symm.subset hx
        set z := χ (R.symm w) with hz
        have hzw : R (χ.symm z) = w := by simp [hz]
        have hlt : 2 < ‖z + 1‖ := (((hside z).1.2).1 ((hR.mem_open_iff _).1 (hzw ▸ hw))).2.1
        exact ⟨z, ((hQ4 z hlt.le).2 hlt).2 (hzw ▸ hw), by rw [hgt z hlt.le, hzw]⟩
  -- the boundary circles miss the piece
  have hopen : IsOpen (Planar.openHoledDisc 4 Planar.fourHoles) :=
    isOpen_ball.sdiff (isClosed_biUnion_finset fun _ _ => isClosed_closedBall)
  have hmiss : ∀ b ∈ Planar.holedDisc 4 Planar.fourHoles,
      b ∉ Planar.openHoledDisc 4 Planar.fourHoles →
      b ∈ closure (Planar.openHoledDisc 4 Planar.fourHoles) → F b ∉ U := by
    intro b hb hbo hbc hbU
    obtain ⟨z, hz, hzb⟩ := hFU.symm.subset hbU
    obtain ⟨A, B, hA, hB, hzA, hbB, hAB⟩ := t2_separation (fun e : z = b => hbo (e ▸ hz))
    have hO : IsOpen (F '' (A ∩ Planar.openHoledDisc 4 Planar.fourHoles)) :=
      isOpen_image_of_injOn (hA.inter hopen)
        (hFc.mono (inter_subset_right.trans (openHoledDisc_subset 4 _)))
        (hFi.mono inter_subset_right) fun a ha => isPlanarAt_of_notMem_boundary X
          (notMem_boundary_of_isAdapted hU (hFU.subset (mem_image_of_mem F ha.2)))
    have hev := (hFc b hb).preimage_mem_nhdsWithin
      (hO.mem_nhds (hzb ▸ mem_image_of_mem F ⟨hzA, hz⟩))
    rw [mem_nhdsWithin] at hev
    obtain ⟨W, hW, hbW, hWsub⟩ := hev
    obtain ⟨v, ⟨hvW, hvB⟩, hvo⟩ := mem_closure_iff.1 hbc (W ∩ B) (hW.inter hB) ⟨hbW, hbB⟩
    obtain ⟨a, ⟨haA, hao⟩, e⟩ := hWsub ⟨hvW, openHoledDisc_subset 4 _ hvo⟩
    exact disjoint_left.1 hAB (hFi hao hvo e ▸ haA) hvB
  have hclo : Planar.holedDisc 4 Planar.fourHoles ⊆
      closure (Planar.openHoledDisc 4 Planar.fourHoles) := fun z hz => by
    rcases le_total ‖z + 1‖ 2 with h | h
    · let g : ℂ ≃ₜ ℂ := (Homeomorph.addRight (1 : ℂ)).trans J
      have hmem : z ∈ g ⁻¹' closure (Planar.openHoledDisc 2 Planar.pantsHoles) := by
        rw [mem_preimage, closure_pants]
        exact (hP4 z h).1.1 hz
      rw [g.preimage_closure] at hmem
      refine closure_mono (fun v hv => ?_) hmem
      have hlt : ‖v + 1‖ < 2 := (Planar.mem_openHoledDisc_pants.1 ((hJ.mem_open_iff _).1 hv)).1
      exact ((hP4 v hlt.le).2 hlt).2 hv
    · let g : ℂ ≃ₜ ℂ := χ.symm.trans R
      have hmem : z ∈ g ⁻¹' closure (Planar.openHoledDisc 2 Planar.pantsHoles) := by
        rw [mem_preimage, closure_pants]
        exact (hQ4 z h).1.1 hz
      rw [g.preimage_closure] at hmem
      refine closure_mono (fun v hv => ?_) hmem
      have hlt : 2 < ‖v + 1‖ := ((hside v).1.2.1 ((hR.mem_open_iff _).1 hv)).2.1
      exact ((hQ4 v hlt.le).2 hlt).2 hv
  -- orientation
  have hpres : ∀ z ∈ Planar.openHoledDisc 4 Planar.fourHoles,
      PreservesOrientationAt X.orientation F z := by
    intro z hz
    have h3 : ‖(3 * Complex.I : ℂ)‖ = 3 := by simp
    have hw0 : (3 * Complex.I : ℂ) ∈ Planar.openHoledDisc 4 Planar.fourHoles ∧
        2 < ‖(3 * Complex.I : ℂ) + 1‖ := by
      have e : ∀ a : ℝ, ‖(3 * Complex.I : ℂ) + (a : ℂ)‖ = √(a ^ 2 + 9) := fun a => by
        rw [Complex.norm_def, Complex.normSq_apply]
        simp
        ring_nf
      have e1 := e 1
      have e2 := e 2
      have e3 := e (-2)
      norm_num at e1 e2 e3
      rw [← sub_eq_add_neg] at e3
      have h10 : (3 : ℝ) < √10 := by rw [Real.lt_sqrt] <;> norm_num
      have h13 : (3 : ℝ) < √13 := by rw [Real.lt_sqrt] <;> norm_num
      refine ⟨(hmem4 _).2.2 ⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> linarith
    refine preservesOrientationAt_of_isPreconnected X.finrank_eq_two hopen
      (hFc.mono (openHoledDisc_subset 4 _)) hFi isPreconnected_openHoledDisc_four Subset.rfl
      hw0.1 ?_ hz
    have hρ : IsOrientationPreservingAt (fun v => R (χ.symm v)) (3 * Complex.I) :=
      (hRo _).comp (isOrientationPreservingAt_symm hχo _)
    refine ((hφQ.2.2.2.1 _ (((hQ4 _ hw0.2.le).2 hw0.2).1 hw0.1)).comp_right
      (g := fun v => R (χ.symm v)) (z := (3 * Complex.I : ℂ)) hρ).congr ?_
    filter_upwards [(isOpen_lt continuous_const
      (by fun_prop : Continuous fun v : ℂ => ‖v + 1‖)).mem_nhds hw0.2] with v hv
    exact (hgt v hv.le).symm
  -- the circles
  have hcircle : ∀ {φ : ℂ → S} {C : Set ℂ} {g : ℂ → ℂ} {D : Set ℂ},
      IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 Planar.pantsHoles φ →
      C ∈ Planar.circles 2 Planar.pantsHoles → g '' D ⊆ C → C ⊆ g '' D → InjOn g D →
      (∀ z ∈ D, F z = φ (g z)) → (∀ z ∈ D, F z ∉ U) →
      InjOn F D ∧ (F '' D ∈ outer M U ∨ IsBoundaryCircle I (F '' D)) := by
    intro φ C g D hφ hC h1 h2 hg hF hU'
    have himg : F '' D = φ '' C := by
      rw [image_congr hF, ← image_image φ g, Subset.antisymm h1 h2]
    refine ⟨fun a ha b hb e => hg ha hb ((hφ.2.2.2.2.1 C hC).1 (h1 (mem_image_of_mem g ha))
      (h1 (mem_image_of_mem g hb)) (by rw [← hF a ha, ← hF b hb, e])), ?_⟩
    rw [himg]
    refine (hφ.2.2.2.2.1 C hC).2.imp_left fun h => ⟨h, fun hsub => ?_⟩
    obtain ⟨y, hy⟩ := (M.isSimpleClosedCurve _ h).isConnected.nonempty
    obtain ⟨a, ha, rfl⟩ := himg.symm.subset hy
    exact hU' a ha (hsub hy)
  have hout4 : ∀ D ∈ Planar.circles 4 Planar.fourHoles, ∀ z ∈ D,
      z ∈ Planar.holedDisc 4 Planar.fourHoles ∧
        z ∉ Planar.openHoledDisc 4 Planar.fourHoles := fun D hD z hz => by
    rw [FusionWitness.circles_eq] at hD
    obtain ⟨k, rfl⟩ := hD
    rw [← FusionWitness.carrier_eq, ← FusionWitness.inner_eq]
    exact FusionWitness.sphere4.mem_sdiff_inner.2 ⟨k, hz⟩
  have hmissD : ∀ D ∈ Planar.circles 4 Planar.fourHoles, ∀ z ∈ D, F z ∉ U := fun D hD z hz =>
    hmiss z (hout4 D hD z hz).1 (hout4 D hD z hz).2 (hclo (hout4 D hD z hz).1)
  refine ⟨F, ⟨hFc, hFi, hFU.symm ▸ isCutComponent_outer hU, hpres, fun D hD => ?_, ?_⟩, hFU, hin,
    hgt⟩
  · have hmissD' := hmissD D hD
    simp only [Planar.circles, Planar.fourHoles, Finset.coe_insert, Finset.coe_singleton,
      image_insert_eq, image_singleton, mem_insert_iff, mem_singleton_iff] at hD
    rcases hD with rfl | rfl | rfl | rfl
    · refine hcircle hφQ (C := R '' sphere 0 2) (g := fun z => R (χ.symm z))
        (hR.image_circle _ (mem_pantsCircles.2 (Or.inl rfl))) ?_ ?_
        (fun a _ b _ e => χ.symm.injective (R.injective e)) (fun z hz => hgt z ?_) hmissD'
      · rintro _ ⟨z, hz, rfl⟩
        exact mem_image_of_mem R ((hside z).2.1 (mem_sphere_zero_iff_norm.1 hz))
      · rintro _ ⟨w, hw, rfl⟩
        rw [mem_sphere_zero_iff_norm] at hw
        exact ⟨2 * w, by simp [hw]; norm_num,
          congrArg R ((Homeomorph.symm_apply_eq χ).2 (ho w hw.ge).symm)⟩
      · have := norm_sub_le (z + 1) (1 : ℂ)
        rw [add_sub_cancel_right, mem_sphere_zero_iff_norm.1 hz, norm_one] at this
        linarith
    · refine hcircle hφP (C := J '' sphere (-1) (1 / 2)) (g := fun z => J (z + 1))
        (hJ.image_circle _ (mem_pantsCircles.2 (Or.inr (Or.inl rfl)))) ?_ ?_
        (fun a _ b _ e => add_right_cancel (J.injective e)) (fun z hz => hin z ?_) hmissD'
      · rintro _ ⟨z, hz, rfl⟩
        refine mem_image_of_mem J ?_
        rw [mem_sphere_iff_norm] at hz ⊢
        rwa [show z + 1 - -1 = z - -2 by ring]
      · rintro _ ⟨w, hw, rfl⟩
        refine ⟨w - 1, ?_, by simp⟩
        rw [mem_sphere_iff_norm] at hw ⊢
        rwa [show w - 1 - -2 = w - -1 by ring]
      · rw [mem_sphere_iff_norm] at hz
        have := norm_sub_le (z - -2) (1 : ℂ)
        rw [show z - -2 - 1 = z + 1 by ring, norm_one, hz] at this
        linarith
    · refine hcircle hφP (C := J '' sphere 1 (1 / 2)) (g := fun z => J (z + 1))
        (hJ.image_circle _ (mem_pantsCircles.2 (Or.inr (Or.inr rfl)))) ?_ ?_
        (fun a _ b _ e => add_right_cancel (J.injective e)) (fun z hz => hin z ?_) hmissD'
      · rintro _ ⟨z, hz, rfl⟩
        refine mem_image_of_mem J ?_
        simpa [mem_sphere_iff_norm] using hz
      · rintro _ ⟨w, hw, rfl⟩
        exact ⟨w - 1, by simpa [mem_sphere_iff_norm] using hw, by simp⟩
      · rw [mem_sphere_zero_iff_norm] at hz
        have := norm_add_le z (1 : ℂ)
        rw [norm_one, hz] at this
        linarith
    · refine hcircle hφQ (C := R '' sphere 1 (1 / 2)) (g := fun z => R (χ.symm z))
        (hR.image_circle _ (mem_pantsCircles.2 (Or.inr (Or.inr rfl)))) ?_ ?_
        (fun a _ b _ e => χ.symm.injective (R.injective e)) (fun z hz => hgt z ?_) hmissD'
      · rintro _ ⟨z, hz, rfl⟩
        exact mem_image_of_mem R ((hside z).2.2.1 (mem_sphere_iff_norm.1 hz))
      · rintro _ ⟨w, hw, rfl⟩
        rw [mem_sphere_iff_norm] at hw
        exact ⟨w + 1, by rw [mem_sphere_iff_norm, show w + 1 - 2 = w - 1 by ring, hw],
          congrArg R ((Homeomorph.symm_apply_eq χ).2 (hr w hw.le).symm)⟩
      · rw [mem_sphere_iff_norm] at hz
        have := norm_sub_le (z + 1) (z - 2)
        rw [show z + 1 - (z - 2) = 3 by ring, Complex.norm_ofNat, hz] at this
        linarith
  · -- the lowest points
    have hvR := fun {v : ℂ} (hv : v ∈ Planar.vertices 2 Planar.pantsHoles) =>
      hφQ.2.2.2.2.2 (hR.mapsTo_vertices hv)
    have hvJ := fun {v : ℂ} (hv : v ∈ Planar.vertices 2 Planar.pantsHoles) =>
      hφP.2.2.2.2.2 (hJ.mapsTo_vertices hv)
    rw [PantsModel.vertices_eq] at hvR hvJ
    intro v hv
    simp only [Planar.vertices, Planar.fourHoles, Finset.coe_insert, Finset.coe_singleton,
      image_insert_eq, image_singleton, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · have hn : ‖(-((4 : ℝ) : ℂ) * Complex.I)‖ = 4 := by simp
      have := norm_sub_le (-((4 : ℝ) : ℂ) * Complex.I + 1) (1 : ℂ)
      rw [add_sub_cancel_right, hn, norm_one] at this
      rw [hgt _ (by linarith), show χ.symm (-((4 : ℝ) : ℂ) * Complex.I) = Planar.outerPoint by
        rw [Homeomorph.symm_apply_eq, ho _ (by simp [Planar.outerPoint]), Planar.outerPoint]
        push_cast
        ring]
      exact hvR (by simp)
    · rw [hin _ (by
        have := norm_sub_le (-1 : ℂ) (Complex.I / 2)
        norm_num at this
        rw [show (-2 : ℂ) - Complex.I / 2 + 1 = -1 - Complex.I / 2 by ring]
        linarith), show (-2 : ℂ) - Complex.I / 2 + 1 = Planar.leftPoint by
          rw [Planar.leftPoint]; ring]
      exact hvJ (by simp)
    · rw [hin _ (by
        have := norm_sub_le (1 : ℂ) (Complex.I / 2)
        norm_num at this
        rw [show (0 : ℂ) - Complex.I / 2 + 1 = 1 - Complex.I / 2 by ring]
        linarith), show (0 : ℂ) - Complex.I / 2 + 1 = Planar.rightPoint by
          rw [Planar.rightPoint]; ring]
      exact hvJ (by simp)
    · rw [hgt _ (by
        have := norm_sub_le ((3 : ℂ) - Complex.I / 2) (-(Complex.I / 2))
        norm_num at this
        rw [show (2 : ℂ) - Complex.I / 2 + 1 = 3 - Complex.I / 2 by ring]
        linarith), show χ.symm ((2 : ℂ) - Complex.I / 2) = Planar.rightPoint by
          rw [Homeomorph.symm_apply_eq, hr _ (by simp [Planar.rightPoint]), Planar.rightPoint]
          ring]
      exact hvR (by simp)

/-- **The chart of a four-holed piece** of a standard marking. -/
theorem exists_fourHoledChart (hM : M.IsStandard) (hU : M.IsAdapted U)
    (hT : IsOfType ↥U 0 0 4) :
    ∃ φ : ℂ → S, IsPieceChart X (outer M U) (M.points ∪ X.markedPoints) 4 Planar.fourHoles φ ∧
      φ '' Planar.openHoledDisc 4 Planar.fourHoles = U := by
  have := X.t2Space
  obtain ⟨χ, hχo, -, -, hl, hr, ho, -⟩ := exists_fusionChart
  obtain ⟨c, s, t, -, h, hne, hUeq⟩ := exists_areOpposite_of_fourHoled hU hT
  obtain ⟨φP, hφP, himgP, hout⟩ :=
    exists_outerChart hM s.1.2 h.mem (h.left ▸ sideCurve_subset_closure s)
  obtain ⟨φQ, hφQ, himgQ, hleft⟩ :=
    exists_leftChart hM t.1.2 h.mem (h.right ▸ sideCurve_subset_closure t)
  have hPQ : Disjoint s.1.1 t.1.1 :=
    (eq_or_disjoint t.1.2 s.1.2).resolve_left fun e => hne (Subtype.ext e)
  have hC : sphere (0 : ℂ) 2 ∈ Planar.circles 2 Planar.pantsHoles :=
    mem_pantsCircles.2 (Or.inl rfl)
  have hD : sphere (-1 : ℂ) (1 / 2) ∈ Planar.circles 2 Planar.pantsHoles :=
    mem_pantsCircles.2 (Or.inr (Or.inl rfl))
  have hsub : ∀ {C : Set ℂ}, C ∈ Planar.circles 2 Planar.pantsHoles →
      C ⊆ Planar.holedDisc 2 Planar.pantsHoles := fun hC z hz =>
    GenusZero.mem_pants_iff.2 (Or.inr ⟨_, hC, hz⟩)
  -- both lowest points go to the point of the curve
  have h0 : φQ (circlePoint (-1) (1 / 2) 0) = φP (circlePoint 0 2 0) := by
    have hpt : ∀ {φ : ℂ → S} {a : ℂ} {r : ℝ}, M.IsStandardChart φ → 0 ≤ r →
        φ '' sphere a r = c → a - r * Complex.I ∈ Planar.vertices 2 Planar.pantsHoles →
        φ (circlePoint a r 0) ∈ M.points ∧ φ (circlePoint a r 0) ∈ c := by
      intro φ a r hφ hr himg hv
      have hy : φ (circlePoint a r 0) ∈ c := himg ▸ mem_image_of_mem φ
        ((range_circlePoint a hr).subset (mem_range_self 0))
      rw [circlePoint_zero] at hy ⊢
      exact ⟨(hφ.1.2.2.2.2.2 hv).resolve_right fun hm =>
        disjoint_left.1 (M.disjoint_boundary c h.mem) hy (X.markedPoints_subset hm), hy⟩
    exact (M.existsUnique_point c h.mem).unique
      (hpt hφQ (by norm_num) hleft
        (by
          rw [PantsModel.vertices_eq]
          refine Or.inr (Or.inl ?_)
          rw [Planar.leftPoint]
          push_cast
          ring))
      (hpt hφP (by norm_num) hout
        (by
          rw [PantsModel.vertices_eq]
          refine Or.inl ?_
          rw [Planar.outerPoint]
          push_cast
          ring))
  obtain ⟨G, hG⟩ := exists_circleLift_compare (f := φQ) (g := φP) (a := (-1 : ℂ)) (b := (0 : ℂ))
    (r := 1 / 2) (s := 2) (by norm_num) two_pos (hφQ.1.1.mono (hsub hD))
    (hφQ.1.2.2.2.2.1 _ hD).1 (hφP.1.1.mono (hsub hC)) (hφP.1.2.2.2.2.1 _ hC).1
    (by rw [hout, hleft]) h0
  have key : ∀ (J : ℂ ≃ₜ ℂ), IsPantsSymmetry J → ∀ G' : CircleLift,
      (∀ x, φP (J (circlePoint 0 2 x)) = φQ (circlePoint (-1) (1 / 2) (G'.toFun x))) →
      ∃ φ : ℂ → S, IsPieceChart X (outer M U) (M.points ∪ X.markedPoints) 4 Planar.fourHoles φ ∧
        φ '' Planar.openHoledDisc 4 Planar.fourHoles = U := by
    intro J hJ G' hG'
    obtain ⟨R, hRo, hRm, hRi, hRC, hRs, -, hRl, -⟩ :=
      exists_pants_reparam CircleLift.refl G' CircleLift.refl
    have hR : IsPantsSymmetry R :=
      ⟨hRm, hRi, hRC _ hC, fun C hC' => (hRC C hC').symm ▸ hC', by
        rw [PantsModel.vertices_eq]
        rintro v (rfl | rfl | rfl)
        · rw [hRs _ (Or.inr (Or.inl rfl)) _ (right_mem_segment ℝ _ _)]; simp
        · rw [hRs _ (Or.inl rfl) _ (left_mem_segment ℝ _ _)]; simp
        · rw [hRs _ (Or.inl rfl) _ (right_mem_segment ℝ _ _)]; simp⟩
    obtain ⟨φ, hφ, hφU, -⟩ := exists_glueChart hχo hl hr ho hU hUeq hPQ h.mem s.1.2 t.1.2 hφP.1
      hφQ.1 himgP himgQ hout hJ hR hRo fun x => by rw [hRl, hG']
    exact ⟨φ, hφ, hφU⟩
  rcases hG with hG | hG
  · exact key _ isPantsSymmetry_refl G hG
  · refine key mirrorHomeo isPantsSymmetry_mirror
      ⟨fun x => -G.toFun (-x), by have := G.continuous; fun_prop,
        fun a b hab => neg_lt_neg (G.strictMono (neg_lt_neg hab)), fun x => ?_,
        by simp [G.map_zero]⟩
      fun x => ?_
    · have := G.map_add_one (-(x + 1))
      rw [show -(x + 1) + 1 = -x by ring] at this
      linarith
    · have e : mirrorHomeo (circlePoint 0 2 x) = circlePoint 0 2 (-x) := by
        rw [mirrorHomeo_apply, GenusZero.circlePoint, GenusZero.circlePoint, zero_add, zero_add,
          map_mul, ← Complex.exp_conj]
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
        rw [show ((2 * Real.pi * -x - Real.pi / 2 : ℝ) : ℂ) * Complex.I =
            ((2 * Real.pi * x - Real.pi / 2 : ℝ) : ℂ) * -Complex.I + -(Real.pi * Complex.I) by
          push_cast; ring, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
        norm_num
      rw [e, hG]

end BordismPresentation.Markings
