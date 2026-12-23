/-
Room for bands along the seams of a union.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.SeamBands
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.UnionNetwork

/-!
# Room along the seams

Coordinates along a common circle stay, for small heights, in the open strips of that circle and
off the points of the pieces which stay, and off every leg after its start.  The legs over a
common circle are embedded regular curves in its open strip which meet the points that stay only
at their ends.

## Main results

* `FieldTheoryResults.RTDefect.SeamBands.exists_bandRoom`: the room in the strips.
* `FieldTheoryResults.RTDefect.SeamBands.exists_legCurve_avoid`: the room beside the legs.
* `FieldTheoryResults.RTDefect.SeamPieces.eq_of_legCurve_mem_core`: legs meet the pieces at their ends.
-/

open Set Filter Topology DefectTQFT DefectTQFT.FRS DefectTQFT.RTDefect CategoryTheory
  MonoidalCategory
open RibbonGraphB (level unitSquare)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {Y : WorldSheet k A}

namespace SeamPieces

variable (S : SeamPieces Y)

/-- **The leg of a circle runs in its open strip.** -/
theorem legCurve_mem_openStrip (l : S.Seam) (s : Bool) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    S.legCurve l s u ∈ S.openStrip l := by
  have hl := S.isBoundaryLeg_leg l s
  have hlt := depth_leg_lt_one (S.isFRS _) (S.shifted _) hl hu (S.union.isCollar _)
  refine mem_iUnion.2 ⟨s, _, ⟨⟨hlt.le, ?_⟩, hlt⟩, rfl⟩
  rw [S.union.range_rim, ← S.bdryPt_port]
  exact proj_leg_mem (S.isFRS _) (S.union.isCollar _) (S.shifted _) hl hu

/-- **The leg of a circle meets the points which stay only at its end.** -/
theorem eq_of_legCurve_mem_core {l : S.Seam} {s : Bool} {i : S.Index} {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (h : S.legCurve l s u ∈ S.union.map i '' S.core i) :
    i = S.union.own l s ∧ u = 1 := by
  obtain ⟨x, hx, e⟩ := h
  obtain ⟨rfl, e'⟩ := Sigma.mk.inj_iff.1 (S.eq_of_map_core hx e)
  obtain rfl := eq_of_heq e'
  refine ⟨rfl, ?_⟩
  have hp := S.isPlacedPiece (S.union.own l s)
  rcases hx with hx | hx
  · obtain ⟨c, q, hq, e⟩ := mem_iUnion.1 hx
    obtain ⟨b, top, hmem, hlev, -⟩ := (S.net _).strand_plaque (S.leg l s) c u hu q hq
      (Prod.ext e.symm (hp.slice _ u hu))
    cases b
    · obtain rfl : top = true := by simpa using hp.upward c top _ hmem
      exact absurd hmem ((((S.isFRS _).1.2.2.2.2.2 _ false).2
        ⟨rfl, Or.inr ⟨_, S.isBoundaryLeg_leg l s⟩⟩).2 c true)
    · exact hlev
  · obtain ⟨r, hr, w, hw, e⟩ := mem_iUnion₂.1 hx
    obtain rfl := ((S.net _).strand_injective r (S.leg l s) w hw u hu
      (Prod.ext e ((hp.slice r w hw).trans (hp.slice _ u hu).symm))).1
    exact absurd (S.mem_range_slotRibbon.2 ⟨l, s, rfl⟩) hr

/-- After its start the leg is on no common circle. -/
theorem legCurve_ne_rim (l : S.Seam) (s : Bool) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (m : S.Seam)
    (t : Bool) (z : Circle) : S.legCurve l s u ≠ S.union.map _ (S.union.rim m t z) := fun e => by
  have hne := S.ne_rim_of_interior
    (((S.isFRS (S.union.own l s)).2.1.1 (S.leg l s) (isPlanar_of_isEmpty _)).2 u hu)
  exact hne m t z (S.union.eq_of_map_eq (p := ⟨_, _⟩) (q := ⟨_, _⟩) e hne).symm

/-- The legs are smooth. -/
theorem contMDiffOn_legCurve (l : S.Seam) (s : Bool) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (S.legCurve l s) (Icc 0 1) :=
  (S.isPlacedPiece _).contMDiffOn_core _

/-- They are regular. -/
theorem legCurve_regular (l : S.Seam) (s : Bool) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (S.legCurve l s) (Icc 0 1) u 1 ≠ 0 :=
  (S.isPlacedPiece _).core_regular (S.leg l s) hu

/-- They are embedded. -/
theorem injOn_legCurve (l : S.Seam) (s : Bool) : InjOn (S.legCurve l s) (Icc 0 1) :=
  fun u hu w hw e => by
  have hp := S.isPlacedPiece (S.union.own l s)
  exact ((S.net _).strand_injective _ _ u hu w hw (Prod.ext
    (hp.injOn (Or.inr (mem_iUnion.2 ⟨_, mem_image_of_mem _ hu⟩))
      (Or.inr (mem_iUnion.2 ⟨_, mem_image_of_mem _ hw⟩)) e)
    ((hp.slice _ u hu).trans (hp.slice _ w hw).symm))).2

/-- The points which stay in a piece form a compact set. -/
theorem isCompact_core (i : S.Index) : IsCompact (S.core i) :=
  (isCompact_iUnion fun c => (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      ((S.net i).plaque_contMDiffOn c).continuousOn).union
    ((Set.toFinite _).isCompact_biUnion fun r _ => isCompact_Icc.image_of_continuousOn
      (contMDiffOn_fst_strand (S.net i) r).continuousOn)

end SeamPieces

namespace SeamBands

variable {S : SeamPieces Y} (B : SeamBands S)

/-- An open set around a circle holds the band for small heights. -/
theorem eventually_band_mem {l : S.Seam} {W : Set Y.carrier} (hW : IsOpen W)
    (h : ∀ z, B.band l (0, z) ∈ W) : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z, B.band l (t, z) ∈ W :=
  (isCompact_univ.eventually_forall_of_forall_eventually (P := fun t z => B.band l (t, z) ∈ W)
    fun z _ => (B.regular l 0 z (by simpa using B.width_pos)).contMDiffAt.continuousAt.eventually
      (hW.mem_nhds (h z))).mono fun _ ht z => ht z (mem_univ z)

/-- **Room in the strips**: for small heights the bands stay in the open strips of their circles
and off the points which stay. -/
theorem exists_bandRoom : ∃ d > 0, d ≤ B.width ∧ ∀ l t z, |t| < d →
    B.band l (t, z) ∈ S.openStrip l ∧ ∀ i, B.band l (t, z) ∉ S.union.map i '' S.core i := by
  have key : ∀ l, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z,
      B.band l (t, z) ∈ S.openStrip l ∧ ∀ i, B.band l (t, z) ∉ S.union.map i '' S.core i := by
    intro l
    refine (B.eventually_band_mem (l := l) ((S.union.isOpen_annulus l).sdiff
      (isClosed_iUnion_of_finite fun i =>
        ((S.isCompact_core i).image (S.union.continuous_map i)).isClosed)) fun z => ?_).mono
      fun t ht z => ?_
    · refine ⟨⟨(0, z), ⟨by norm_num, trivial⟩, ?_⟩, fun hm => ?_⟩
      · obtain ⟨g1, g2, g3⟩ := S.union.lift_spec l false (q := (0, z))
          (left_mem_Icc.2 zero_le_one)
        rw [B.band_zero l false z]
        simp only [PieceUnion.annulusMap, le_refl, if_true, neg_zero]
        exact congrArg _ ((S.union.isCollar _).2.2.2.2.injOn g1.1 (S.union.rim_mem_strip l _ z).1
          (Prod.ext (g3.trans ((S.union.isCollar _).2.2.1 _ (S.union.rim_mem_boundary l _ z)).symm)
            (g2.trans (((S.union.isCollar _).1.eq_zero_iff _).2
              (S.union.rim_mem_boundary l _ z)).symm)))
      · obtain ⟨i, x, hx, e⟩ := mem_iUnion.1 hm
        rw [B.band_zero l false z] at e
        exact S.core_ne_rim hx l false z (S.eq_of_map_core hx e).symm
    · obtain ⟨⟨⟨v, w⟩, ⟨⟨h0, h1⟩, -⟩, e⟩, hn⟩ := ht z
      refine ⟨e ▸ ?_, fun i hi => hn (mem_iUnion.2 ⟨i, hi⟩)⟩
      rcases le_total v 0 with hv | hv
      · obtain ⟨g1, g2, -⟩ := S.union.lift_spec l false (q := (-v, w))
          ⟨neg_nonneg.2 hv, by linarith⟩
        rw [show S.union.annulusMap l (v, w) = S.union.map _ (S.union.lift l false (-v, w)) by
          simp [PieceUnion.annulusMap, hv]]
        exact mem_iUnion.2 ⟨false, _, ⟨g1, by rw [g2]; linarith⟩, rfl⟩
      · obtain ⟨g1, g2, -⟩ := S.union.lift_spec l true (q := (v, w)) ⟨hv, h1.le⟩
        rw [S.union.annulusMap_of_nonneg l hv]
        exact mem_iUnion.2 ⟨true, _, ⟨g1, by rw [g2]; exact h1⟩, rfl⟩
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 key)
  exact ⟨min ε B.width, lt_min hε B.width_pos, min_le_right _ _, fun l t z ht =>
    h (by simpa using ht.trans_le (min_le_left _ _)) l z⟩

/-- **Room beside a leg**: after its start it avoids the band of small heights. -/
theorem exists_legCurve_avoid (l : S.Seam) (s : Bool) {u₁ : ℝ} (hu : 0 < u₁) :
    ∃ d > 0, ∀ u ∈ Icc u₁ 1, ∀ t z, |t| < d → S.legCurve l s u ≠ B.band l (t, z) := by
  have hsub : Icc u₁ 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hu.le
  obtain ⟨d, hd, h⟩ := Metric.eventually_nhds_iff.1 (B.eventually_band_mem (l := l)
    ((isCompact_Icc.image_of_continuousOn
      ((S.contMDiffOn_legCurve l s).continuousOn.mono hsub)).isClosed.isOpen_compl) fun z => by
    rintro ⟨u, hu', e⟩
    rw [B.band_zero l false z] at e
    exact S.legCurve_ne_rim l s ⟨hu.trans_le hu'.1, hu'.2⟩ l false z e)
  exact ⟨d, hd, fun u hu' t z ht e => h (by simpa using ht) z ⟨u, hu', e⟩⟩

end SeamBands

end FieldTheoryResults.RTDefect

end
