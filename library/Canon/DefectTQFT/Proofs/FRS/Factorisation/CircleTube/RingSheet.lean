/-
The sheet's figure in the band that the tube of radius one takes up.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.OutsideTube
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.RingPoints
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.SiteCoupons
import Canon.Lemmas.DefectTQFT.FRS.Existence.SheetPartRestrict

/-!
# The figure round the circle in the band

Over the band `|a| ≤ ringHeight 1` a network spliced from the figure round the circle has only
the loop outside its rectangles and the two lines, all in the slice, and as coupons the four
rectangles with the morphisms of their sites.

Everything here is a helper for the factorisation of the correlators.

## Main definitions

* `DefectTQFT.FRS.levelPoints p V`: a ribbon in the slice at one place.
* `DefectTQFT.FRS.ringStrands f r l`: the ribbons round the circle.

## Main results

* `DefectTQFT.FRS.BandFill.IsRing.strandFigure_band`,
  `DefectTQFT.FRS.BandFill.IsRing.mem_strandFigure`: the figure in the band.
* `DefectTQFT.FRS.BandFill.IsRing.couponFigure_band`: the coupons.
-/

open CategoryTheory RibbonGraphB Set Real
open scoped Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- The points of a ribbon of colour `A` in the slice over `p`, running along `V`, framed
upright. -/
def levelPoints (p : X.carrier) (V : EuclideanSpace ℝ (Fin 2)) :
    Set (Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) :=
  {z | ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ, z = ⟨(p, 0), a • ((V, 0) :
    EuclideanSpace ℝ (Fin 2) × ℝ), b • ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) +
      c • ((V, 0) : EuclideanSpace ℝ (Fin 2) × ℝ), A⟩}

omit [RightRigidCategory C] in
/-- Only the ray of the direction matters. -/
theorem levelPoints_smul (p : X.carrier) (V : EuclideanSpace ℝ (Fin 2)) {κ : ℝ} (hκ : 0 < κ) :
    levelPoints p (κ • V) = levelPoints p V := by
  have e : ∀ c : ℝ, c • ((κ • V, 0) : EuclideanSpace ℝ (Fin 2) × ℝ) =
      (c * κ) • ((V, 0) : EuclideanSpace ℝ (Fin 2) × ℝ) := fun c => by simp [smul_smul]
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨a, ha, b, hb, c, rfl⟩
    exact ⟨a * κ, mul_pos ha hκ, b, hb, c * κ,
      Network.figurePoint_ext rfl (e a) (congrArg (b • _ + ·) (e c))⟩
  · rintro ⟨a, ha, b, hb, c, rfl⟩
    refine ⟨a / κ, div_pos ha hκ, b, hb, c / κ, Network.figurePoint_ext rfl ?_ ?_⟩ <;>
      simp only [e, div_mul_cancel₀ _ hκ.ne']

omit [RightRigidCategory C] in
/-- The figure of a ribbon in the slice, place by place. -/
theorem ribbonPoints_level {h : X.carrier → ℝ} {cv : ℝ → X.carrier}
    (hcv : ∀ s ∈ Icc (0 : ℝ) 1, MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) cv (Icc 0 1) s) {z}
    (hz : z ∈ ribbonPoints h (fun s => (cv s, (0 : ℝ))) (fun _ => (0, 1)) A) :
    ∃ s ∈ Icc (0 : ℝ) 1, z ∈ levelPoints (cv s)
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) cv (Icc 0 1) s 1) := by
  obtain ⟨s, hs, -, a, ha, b, hb, c, rfl⟩ := hz
  refine ⟨s, hs, a, ha, b, hb, c, ?_⟩
  rw [curveVelocity_slice hs (hcv s hs)]
  rfl

omit [RightRigidCategory C] in
/-- A place of a ribbon in the slice inside the region is in its figure. -/
theorem mem_ribbonPoints_level {h : X.carrier → ℝ} {cv : ℝ → X.carrier} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hcv : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) cv (Icc 0 1) s)
    (hh : 0 < h (cv s)) {z}
    (hz : z ∈ levelPoints (cv s) (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) cv (Icc 0 1) s 1)) :
    z ∈ ribbonPoints h (fun s => (cv s, (0 : ℝ))) (fun _ => (0, 1)) A := by
  obtain ⟨a, ha, b, hb, c, rfl⟩ := hz
  refine ⟨s, hs, by simpa using hh, a, ha, b, hb, c, ?_⟩
  rw [curveVelocity_slice hs hcv]
  rfl

/-- **The ribbons round the circle**: the loop outside its rectangles, and the two lines. -/
def ringStrands (f : ℝ × ℝ × ℝ → X.carrier) (r l : ℝ) :
    Set (Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) :=
  (⋃ t ∈ {t | CapPiece.loop t ∉ ⋃ i, apexInside i}, levelPoints (ringFrame f r l (CapPiece.loop t))
    (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) (ringFrame f r l) (CapPiece.loop t)
      (CapPiece.loopVel t 1 • CapPiece.loopVel t))) ∪
  ⋃ b, ⋃ x ∈ lineReach l b, levelPoints (bandLine f r (sideAngle b) (ringHeight x))
    (side b • (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (bandLine f r (sideAngle b)) (ringHeight x) (1 : ℝ) :
      EuclideanSpace ℝ (Fin 2)))

theorem ringHeight_one_lt : ringHeight 1 < 3 / 8 := by
  have h : (4 / 3 : ℝ) < √(1 + 1 ^ 2) := (lt_sqrt (by norm_num)).2 (by norm_num)
  rw [ringHeight, div_lt_iff₀ (by positivity)]
  linarith

/-- The odd height takes every value of the band of the tube of radius one. -/
theorem exists_ringHeight_eq {a : ℝ} (ha : |a| ≤ ringHeight 1) :
    ∃ x, |x| ≤ 1 ∧ ringHeight x = a := by
  have hneg : ringHeight (-1) = -ringHeight 1 := by simp [ringHeight, neg_div]
  obtain ⟨x, hx, e⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
    contDiff_ringHeight.continuous.continuousOn
    (show a ∈ Icc (ringHeight (-1)) (ringHeight 1) from hneg ▸ abs_le.1 ha)
  exact ⟨x, abs_le.2 hx, e⟩

/-- Inside the tube of radius one the heights stay in that band. -/
theorem abs_ringHeight_le {x : ℝ} (hx : |x| ≤ 1) : |ringHeight x| ≤ ringHeight 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  have hneg : ringHeight (-1) = -ringHeight 1 := by simp [ringHeight, neg_div]
  exact abs_le.2 ⟨hneg ▸ strictMono_ringHeight.monotone h1, strictMono_ringHeight.monotone h2⟩

variable {f : ℝ × ℝ × ℝ → X.carrier} {ε : ℝ} {hf : IsCircleCollar X f ε} {D : Double X}

namespace BandLayout

variable (B : BandLayout hf D)

omit [RightRigidCategory C] in
theorem bandSet_ringHeight_subset :
    bandSet f B.width (ringHeight 1) ⊆ bandSet f B.width (13 / 16) := by
  rintro _ ⟨q, ⟨h1, h2⟩, rfl⟩
  exact mem_image_of_mem _ ⟨h1, h2.trans (ringHeight_one_lt.le.trans (by norm_num))⟩

omit [RightRigidCategory C] in
/-- The collar leaves the free band in place. -/
theorem push_of_mem_band {x : X.carrier} (hx : x ∈ bandSet f B.width (13 / 16)) :
    B.collar.push x = x :=
  Manifold.collarTwist_of_notMem_range (fun h => disjoint_left.1 B.collar_free h hx) _

omit [RightRigidCategory C] in
/-- The outside of the band keeps its points. -/
theorem outsidePart_apply (x : X.carrier) : B.outsidePart.toPart x = x :=
  congrFun (SheetPart.coe_ofOpen _ _ _ _) x

omit [RightRigidCategory C] in
/-- The outside of the band keeps the collar. -/
theorem mapCollar_outsidePart (hc : range B.collar.map ⊆ B.outsidePart.toPart.source) :
    B.outsidePart.mapCollar B.collar hc = B.collar :=
  SheetPart.mapCollar_ofOpen _ _ _ _ B.collar hc

omit [RightRigidCategory C] in
/-- The outside of the band keeps the figures. -/
theorem movePoint_outsidePart (z : Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) :
    movePoint (fun y : X.carrier × ℝ => (B.outsidePart.toPart y.1, y.2)) z = z := by
  show movePoint id z = z
  refine Network.figurePoint_ext rfl ?_ ?_ <;> rw [mfderiv_id] <;> rfl

omit [RightRigidCategory C] in
/-- The band of the tube of radius one is inside the region. -/
theorem height_pos_of_mem_band {x : X.carrier} (hx : x ∈ bandSet f B.width (13 / 16)) :
    0 < D.height x :=
  (D.isBoundaryDefining.nonneg _).lt_of_ne' fun h0 =>
    disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary
      (hf.bandSet_subset_interior B.width_pos ((mul_le_mul_of_nonneg_left
        (by norm_num : (13 / 16 : ℝ) ≤ 3) B.width_pos.le).trans_lt B.width_mul) hx)
      ((D.isBoundaryDefining.eq_zero_iff _).1 h0)

omit [RightRigidCategory C] in
/-- The edge is above the band of the tube of radius one. -/
theorem edge_image_notMem_band {x : X.carrier} (hx : x ∈ B.edge.piece.part.image) :
    x ∉ bandSet f B.width (ringHeight 1) := fun hb => by
  have h13 := B.bandSet_ringHeight_subset hb
  rcases B.edge.piece.image_subset hx with ⟨u, hu, rfl⟩ | ⟨hd, -⟩
  · rw [B.push_eq_self_of_mem_band h13] at hb
    obtain ⟨⟨φ, a⟩, ⟨-, ha⟩, eu⟩ :=
      B.edge.carrier_subset (B.edge.disc.openPart_subset_carrier hu)
    obtain ⟨⟨φ', a'⟩, ⟨-, ha'⟩, eu'⟩ := hb
    obtain ⟨h1, -⟩ := B.eq_of_bandMap_eq (q := (φ', a')) (q' := (φ, a))
      ((show |a'| ≤ ringHeight 1 from ha').trans (ringHeight_one_lt.le.trans (by norm_num)))
      (abs_le.2 (by constructor <;> linarith [(abs_le.1 ha).1, (abs_le.1 ha).2]))
      (eu'.trans eu.symm)
    obtain rfl : a' = a := h1
    linarith [(abs_le.1 ha).2, (abs_le.1 (show |a'| ≤ ringHeight 1 from ha')).1, ringHeight_one_lt]
  · exact B.notMem_band_of_depth_lt hd h13

end BandLayout

namespace BandFill

variable {B : BandLayout hf D} {hc : range B.collar.map ⊆ B.outsidePart.toPart.source}
  {F : BandFill B B.outsidePart hc} {l : ℝ} {e : F.Inner ≃ Fin 4}
  {g : ∀ s, (B.layout.piece s).part.Inner → ℝ → X.carrier × ℝ}
  {ν : ∀ s, (B.layout.piece s).part.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
  (h : ∀ s, (B.layout.piece s).part.IsDrawn D B.chart B.domain (g s) (ν s))
  (T : F.splice.NewDrawing D)

omit [RightRigidCategory C] in
/-- The figure round the circle is in the narrow band. -/
theorem ringFrame_loop_mem_band (hl : 0 < l) (hl' : l ≤ 1 / 32) (t : ℝ) :
    ringFrame f B.width l (CapPiece.loop t) ∈ bandSet f B.width (13 / 16) := by
  obtain ⟨q, ⟨h1, h2⟩, e⟩ := IsCircleCollar.ringFrame_mem_bandSet (f := f) (r := B.width) hl hl'
    (CapPiece.loop_mem_window true t)
  exact ⟨q, ⟨h1, h2.trans (by norm_num)⟩, e⟩

omit [RightRigidCategory C] in
/-- The velocity on a segment of the loop. -/
theorem IsRing.segment_props (hF : F.IsRing l e) (hl : 0 < l) (hl' : l ≤ 1 / 32)
    (σ : F.InnerSeg) :
    ∃ σ' : Fin 4, (∀ s, B.collar.push (F.curve σ s) =
        ringFrame f B.width l (CapPiece.loop (CapPiece.segTime true σ' s))) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s => B.collar.push (F.curve σ s)) (Icc 0 1) s ∧
        ∃ κ > (0 : ℝ), (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s => B.collar.push (F.curve σ s))
            (Icc 0 1) s 1 : EuclideanSpace ℝ (Fin 2)) = κ •
          (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) (ringFrame f B.width l)
            (CapPiece.loop (CapPiece.segTime true σ' s))
            (CapPiece.loopVel (CapPiece.segTime true σ' s) 1 •
              CapPiece.loopVel (CapPiece.segTime true σ' s)) : EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨g', hg'⟩ := hF.exists_segments
  obtain ⟨hsm, hv⟩ := CapPiece.segCurve_props (ring := true) (Ψ := ringFrame f B.width l)
    (fun z hz => hf.isLocalDiffeomorphAt_ringFrame B.width_pos B.width_mul hl fun h => hz.2 h)
    (g' σ)
  have hfun : (fun s => B.collar.push (F.curve σ s)) =
      ringFrame f B.width l ∘ fun s => CapPiece.loop (CapPiece.segTime true (g' σ) s) :=
    funext fun s => by
      rw [hg' σ]
      exact B.push_of_mem_band (ringFrame_loop_mem_band hl hl' _)
  refine ⟨g' σ, fun s => congrFun hfun s, fun s hs => ?_⟩
  rw [hfun]
  refine ⟨(hsm s hs).mdifferentiableWithinAt (by simp), ?_⟩
  set t := CapPiece.segTime true (g' σ) s
  have hpos := CapPiece.segDir_mul_loopVel_pos (g' σ) hs
  have hne : CapPiece.loopVel t 1 ≠ 0 := fun h0 => by
    rw [h0, MulZeroClass.mul_zero] at hpos
    exact lt_irrefl _ hpos
  refine ⟨CapPiece.segDir (g' σ) * CapPiece.segLength true (g' σ) / CapPiece.loopVel t 1, ?_, ?_⟩
  · have hsq : 0 < CapPiece.loopVel t 1 * CapPiece.loopVel t 1 := mul_self_pos.2 hne
    rw [← mul_div_mul_right _ _ hne]
    exact div_pos (by nlinarith [CapPiece.segLength_pos true (g' σ)]) hsq
  · refine (hv s hs).trans ?_
    refine (congrArg _
      (show _ = (_ : ℝ) • (CapPiece.loopVel t 1 • CapPiece.loopVel t) from ?_)).trans
      (map_smul _ _ _)
    rw [smul_smul, div_mul_cancel₀ _ hne]

omit [RightRigidCategory C] in
/-- The lines on the two sides in the band. -/
theorem IsRing.line_props (hF : F.IsRing l e) (b : Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ha : |between (F.top b) (B.lineStop (some b)) s| ≤ ringHeight 1) :
    B.collar.push (F.lineSeg (some b) s) =
        bandLine f B.width (sideAngle b) (between (F.top b) (B.lineStop (some b)) s) ∧
      MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2)
        (fun s => B.collar.push (F.lineSeg (some b) s)) (Icc 0 1) s ∧
      ∃ κ > (0 : ℝ), (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s => B.collar.push (F.lineSeg (some b) s))
          (Icc 0 1) s 1 : EuclideanSpace ℝ (Fin 2)) = κ • side b •
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (bandLine f B.width (sideAngle b))
          (between (F.top b) (B.lineStop (some b)) s) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) := by
  set bt := between (F.top b) (B.lineStop (some b)) with hbt
  have ha13 : |bt s| < 13 / 16 := ha.trans_lt (ringHeight_one_lt.trans (by norm_num))
  have hev : (fun s => B.collar.push (F.lineSeg (some b) s)) =ᶠ[𝓝 s]
      bandLine f B.width (sideAngle b) ∘ bt := by
    filter_upwards [(contDiff_between (F.top b) (B.lineStop (some b))).continuous.abs.continuousAt
      |>.eventually (Iio_mem_nhds ha13)] with u hu
    show B.collar.push (F.line b (bt u)) = bandLine f B.width (sideAngle b) (bt u)
    rw [hF.line_eq b]
    exact B.push_of_mem_band (bandMap_mem_bandSet f B.width (q := (sideAngle b, bt u))
      (le_of_lt hu))
  have hL := (hf.contMDiffAt_bandLine B.width_pos B.width_mul (sideAngle b)
    (ha13.le.trans (by norm_num : (13 / 16 : ℝ) ≤ 3))).mdifferentiableAt (by simp)
  refine ⟨hev.self_of_nhds, ?_, (B.lineStop (some b) - F.top b) * side b, ?_, ?_⟩
  · refine (MDifferentiableAt.congr_of_eventuallyEq ?_ hev).mdifferentiableWithinAt
    exact hL.comp s (hasDerivAt_between _ _ s).differentiableAt.mdifferentiableAt
  · have := F.lineSign_mul_pos (some b)
    rwa [mul_comm] at this
  · refine ((congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1)
      ((hev.filter_mono nhdsWithin_le_nhds).mfderivWithin_eq hev.self_of_nhds)).trans
        (mfderivWithin_comp_between hL hs)).trans ?_
    rw [smul_smul, _root_.mul_assoc, side_mul_self, _root_.mul_one]

include h in
/-- **The figure in the band of the tube of radius one.** -/
theorem IsRing.strandFigure_band (hF : F.IsRing l e) (hl : 0 < l) (hl' : l ≤ 1 / 32) {z}
    (hb : z.1.1 ∈ bandSet f B.width (ringHeight 1))
    (hz : z ∈ (F.splice.splicedNetwork (SheetPart.matches_ofOpen _ _ _ _ D) B.chart_apart
        B.isFieldChart B.chart_mapsTo_outsidePart (fun s _ => h s) T).strandFigure D.height) :
    z ∈ ringStrands f B.width l := by
  have h13 := B.bandSet_ringHeight_subset hb
  rw [F.strandFigure_spliced h (SheetPart.matches_ofOpen _ _ _ _ D) B.chart_mapsTo_outsidePart T]
    at hz
  rcases hz with ((hz | hz) | (hz | hz))
  · obtain ⟨i, ρ, z₀, hz₀, rfl⟩ := mem_iUnion₂.1 hz
    rw [B.movePoint_outsidePart] at h13
    obtain ⟨s, hs, -, a, -, b, -, c, rfl⟩ := hz₀
    refine absurd (show (g i ρ s).1 ∈ bandSet f B.width (13 / 16) from h13) ?_
    by_cases hv : ∃ p above, (B.layout.piece i).part.IsVertical p above ρ
    · obtain ⟨p, above, hp⟩ := hv
      exact disjoint_left.1 (B.chart_free p) (((h i).column p above ρ hp).2.2.1 s hs)
    · simp only [not_exists] at hv
      rw [(h i).planar ρ hv]
      exact B.image_notMem_band i ((B.layout.piece i).part.core_mem_image ρ hs)
  · obtain ⟨n, r, hz⟩ := mem_iUnion₂.1 hz
    rcases n with _ | n
    · rw [(F.edge_drawn T r).1] at hz
      obtain ⟨s, hs, -, a, -, b, -, c, rfl⟩ := hz
      exact absurd hb (B.edge_image_notMem_band (B.edge.piece.part.core_mem_image r hs))
    · exact (hF.isEmpty_inner n).elim r
  · obtain ⟨σ, z₀, hz₀, rfl⟩ := mem_iUnion.1 hz
    rw [B.movePoint_outsidePart] at h13
    obtain ⟨s, hs, -, a, -, b, -, c, rfl⟩ := hz₀
    exact absurd (B.push_eq_self_of_mem_band h13 ▸ h13) (B.curve_notMem σ.2 hs)
  · obtain ⟨τ, hz⟩ := mem_iUnion.1 hz
    rcases τ with σ | o
    · obtain ⟨σ', heq, hd⟩ := hF.segment_props hl hl' σ
      rw [F.segColour_curve σ] at hz
      simp only [B.mapCollar_outsidePart] at hz
      obtain ⟨s, hs, hz⟩ := ribbonPoints_level (cv := fun s => B.collar.push (F.curve σ s))
        (fun s hs => (hd s hs).1) hz
      obtain ⟨κ, hκ, hv⟩ := (hd s hs).2
      rw [hv] at hz
      have hz := (levelPoints_smul _ _ hκ).subset hz
      rw [heq] at hz
      refine Or.inl (mem_iUnion₂.2 ⟨_, ?_, hz⟩)
      simp only [mem_ofPred_eq, mem_iUnion, not_exists, mem_apexInside_iff]
      exact CapPiece.notMem_apex_segTime σ' hs
    · rw [F.segColour_line o] at hz
      simp only [B.mapCollar_outsidePart] at hz
      obtain ⟨s, hs, -, α, hα, β, hβ, c, rfl⟩ := hz
      set a := between (F.lineStart o) (B.lineStop o) s with hadef
      have hspan := F.between_mem_bandLineSpan o hs
      have habs : |a| ≤ 1 := by
        obtain ⟨h1, h2⟩ := hspan
        have := F.top_lt (lineSide o)
        have hle := between_mem_uIcc (lo := F.lineStart o) (hi := B.lineStop o) hs
        have h0 := B.height_zero
        have he1 := B.height_one
        have ha0 := edge_a_mem (B := B) 0
        have ha1 := edge_a_mem (B := B) 1
        have hf' := F.top_lt false
        have ht' := F.top_lt true
        have hte : ∀ b, |F.top b| < 1 / 2 := fun b => by
          rw [hF.top_eq]
          exact abs_ringHeight_lt _
        have hte0 := abs_lt.1 (hte false)
        have hte1 := abs_lt.1 (hte true)
        rw [abs_le]
        rcases o with _ | _ | _ <;>
          simp only [lineSide, lineStart, BandLayout.lineStop, Option.getD, side, hadef,
            if_true, Bool.false_eq_true, if_false] at h1 h2 hf' ht' hle ⊢ <;>
          rcases mem_uIcc.1 hle with ⟨p, q⟩ | ⟨p, q⟩ <;> constructor <;>
          linarith [h0.1, h0.2, he1.1, he1.2, ha0.1, ha0.2, ha1.1, ha1.2, hte0.1, hte0.2, hte1.1,
            hte1.2]
      have hpush : B.collar.push (F.line (lineSide o) a) =
          bandLine f B.width (sideAngle (lineSide o)) a := by
        refine (B.push_eq_self_of_mem_band (x := F.line (lineSide o) a) h13).trans ?_
        rw [hF.line_eq]
      obtain ⟨⟨φ, a'⟩, ⟨-, ha'⟩, hq⟩ := hb
      obtain ⟨hea, -⟩ := B.eq_of_bandMap_eq (q := (φ, a')) (q' := (sideAngle (lineSide o), a))
        ((show |a'| ≤ ringHeight 1 from ha').trans (ringHeight_one_lt.le.trans (by norm_num)))
        (habs.trans (by norm_num)) (hq.trans hpush)
      obtain rfl : a' = a := hea
      have hle : |a| ≤ ringHeight 1 := ha'
      rcases o with _ | b
      · have h0 := B.height_zero
        have ha1 := edge_a_mem (B := B) 1
        have hle' : a ∈ uIcc (F.lineStart none) (B.lineStop none) := between_mem_uIcc hs
        simp only [lineStart, BandLayout.lineStop] at hle'
        obtain ⟨q1, q2⟩ := abs_le.1 hle
        rcases mem_uIcc.1 hle' with ⟨-, q⟩ | ⟨-, q⟩ <;>
          linarith [h0.2, ha1.1, ringHeight_one_lt]
      obtain ⟨heq, hd, κ, hκ, hv⟩ := hF.line_props b hs hle
      obtain ⟨x, hx, hxa⟩ := exists_ringHeight_eq hle
      refine Or.inr (mem_iUnion.2 ⟨b, mem_iUnion₂.2 ⟨x, ⟨hx, ?_⟩, ?_⟩⟩)
      · have h1 : side b * F.top b ≤ side b * a := hspan.1
        rw [hF.top_eq b, exitHeight, ← hxa] at h1
        cases b <;> simp only [side, if_true, Bool.false_eq_true, if_false] at h1 ⊢
        · have := strictMono_ringHeight.le_iff_le.1 (show ringHeight x ≤
            ringHeight (l * (2 + -1 * CapPiece.apexHeight (exitSite false))) by linarith)
          linarith
        · have := strictMono_ringHeight.le_iff_le.1 (show
            ringHeight (l * (2 + 1 * CapPiece.apexHeight (exitSite true))) ≤ ringHeight x by
              linarith)
          linarith
      · rw [hxa, show bandLine f B.width (sideAngle b) a = B.collar.push (F.lineSeg (some b) s)
          from heq.symm]
        refine (levelPoints_smul _ _ hκ).subset ?_
        refine (congrArg (levelPoints (B.collar.push (F.lineSeg (some b) s))) hv).subset ?_
        refine ⟨α, hα, β, hβ, c, ?_⟩
        exact Network.figurePoint_ext rfl (congrArg (α • ·) (curveVelocity_slice hs hd))
          (congrArg (fun v => β • ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) + c • v)
            (curveVelocity_slice hs hd))

include h in
/-- **The ribbons round the circle are in the figure.** -/
theorem IsRing.mem_strandFigure (hF : F.IsRing l e) (hl : 0 < l) (hl' : l ≤ 1 / 32) {z}
    (hz : z ∈ ringStrands f B.width l) :
    z ∈ (F.splice.splicedNetwork (SheetPart.matches_ofOpen _ _ _ _ D) B.chart_apart
        B.isFieldChart B.chart_mapsTo_outsidePart (fun s _ => h s) T).strandFigure D.height := by
  rw [F.strandFigure_spliced h (SheetPart.matches_ofOpen _ _ _ _ D) B.chart_mapsTo_outsidePart T]
  rcases hz with hz | hz
  · obtain ⟨t, ht, hz⟩ := mem_iUnion₂.1 hz
    obtain ⟨σ₀, s, hs, et, ev⟩ := exists_segTime_of_notMem ht
    obtain ⟨g', hg'⟩ := hF.exists_segments
    obtain ⟨σ', heq, hd⟩ := hF.segment_props hl hl' (g'.symm σ₀)
    have hσ : CapPiece.loop (CapPiece.segTime true σ' s) =
        CapPiece.loop (CapPiece.segTime true σ₀ s) := by
      have e1 := heq s
      rw [hg' (g'.symm σ₀), Equiv.apply_symm_apply] at e1
      refine (hf.injOn_ringFrame B.width_pos B.width_mul hl ?_ ?_ ?_)
      · exact fun hc => (CapPiece.loop_mem_window true _).2 hc
      · exact fun hc => (CapPiece.loop_mem_window true _).2 hc
      · rw [← e1]
        exact B.push_of_mem_band (ringFrame_loop_mem_band hl hl' _)
    have hσv : CapPiece.loopVel (CapPiece.segTime true σ' s) = CapPiece.loopVel t := by
      have e0 := congrArg (fun z : Plane => z 0) (hσ.trans et)
      have e1 := congrArg (fun z : Plane => z 1) (hσ.trans et)
      simp [CapPiece.loop] at e0 e1
      rw [e0] at e1
      simp [CapPiece.loopVel, e0,
        mul_left_cancel₀ two_ne_zero (add_left_cancel (add_right_cancel e1))]
    obtain ⟨κ, hκ, hv⟩ := (hd s hs).2
    refine Or.inr (Or.inr (mem_iUnion.2 ⟨.inl (g'.symm σ₀), ?_⟩))
    rw [F.segColour_curve]
    refine mem_ribbonPoints_level (cv := fun s => B.collar.push (F.curve (g'.symm σ₀) s)) hs
      (hd s hs).1 ?_ ?_
    · exact B.height_pos_of_mem_band
        (show B.collar.push _ ∈ _ by rw [heq]; exact ringFrame_loop_mem_band hl hl' _)
    · rw [hv]
      refine (levelPoints_smul _ _ hκ).symm.subset ?_
      rw [heq, hσv, hσ.trans et]
      exact hz
  · obtain ⟨b, hz⟩ := mem_iUnion.1 hz
    obtain ⟨x, ⟨hx, hxr⟩, hz⟩ := mem_iUnion₂.1 hz
    have hle := abs_ringHeight_le hx
    have htop : side b * F.top b ≤ side b * ringHeight x := by
      rw [hF.top_eq, exitHeight]
      cases b <;> simp only [side, if_true, Bool.false_eq_true, if_false] at hxr ⊢
      · linarith [strictMono_ringHeight.monotone
          (show x ≤ l * (2 + -1 * CapPiece.apexHeight (exitSite false)) by linarith)]
      · linarith [strictMono_ringHeight.monotone
          (show l * (2 + 1 * CapPiece.apexHeight (exitSite true)) ≤ x by linarith)]
    obtain ⟨s, hs, hsa⟩ := exists_between_eq (show ringHeight x ∈
        uIcc (F.top b) (B.lineStop (some b)) by
      obtain ⟨q1, q2⟩ := abs_le.1 hle
      have h1 := B.height_one
      have ha0 := edge_a_mem (B := B) 0
      cases b <;> simp [side, BandLayout.lineStop] at htop ⊢ <;> rw [mem_uIcc]
      · exact Or.inr ⟨by linarith [ha0.2, ringHeight_one_lt], htop⟩
      · exact Or.inl ⟨htop, by linarith [h1.1, ringHeight_one_lt]⟩)
    obtain ⟨heq, hd, κ, hκ, hv⟩ := hF.line_props b hs (hsa ▸ hle)
    refine Or.inr (Or.inr (mem_iUnion.2 ⟨.inr (some b), ?_⟩))
    rw [F.segColour_line]
    refine mem_ribbonPoints_level (cv := fun s => B.collar.push (F.lineSeg (some b) s)) hs hd
      ?_ ?_
    · show 0 < D.height (B.collar.push (F.lineSeg (some b) s))
      rw [heq, hsa]
      exact B.height_pos_of_mem_band
        (bandMap_mem_bandSet f B.width (q := (sideAngle b, ringHeight x))
          (hle.trans (ringHeight_one_lt.le.trans (by norm_num))))
    · rw [hv]
      refine (levelPoints_smul _ _ hκ).symm.subset ?_
      rw [heq, hsa]
      exact hz

omit [RightRigidCategory C] in
/-- The morphism at a rectangle. -/
theorem IsRing.morph_eq (hF : F.IsRing l e) (n : F.Inner) (d : (F.piece n).part.Coupon) :
    (F.piece n).part.morph d = siteMorphism A (e n) :=
  F.morph_site_of_isEmpty (hF.isEmpty_inner n) (hF.marks_eq n) (hF.out_eq n) d

include h in
/-- **The coupons in the band of the tube of radius one are the four rectangles.** -/
theorem IsRing.couponFigure_band (hF : F.IsRing l e)
    {w : (unitSquare → X.carrier × ℝ) × Arrow C} :
    w ∈ (F.splice.splicedNetwork (SheetPart.matches_ofOpen _ _ _ _ D) B.chart_apart B.isFieldChart
        B.chart_mapsTo_outsidePart (fun s _ => h s) T).couponFigure →
      (∀ q, (w.1 q).1 ∉ bandSet f B.width (ringHeight 1)) ∨
      ∃ i, w.2 = siteMorphism A i ∧ IsSameCoupon (fun q : unitSquare => (ringFrame f B.width l
        (affineSquare (apexCorner i) (apexBase i) (apexSide i) q), (0 : ℝ))) w.1 := by
  rw [F.couponFigure_spliced h (SheetPart.matches_ofOpen _ _ _ _ D) B.chart_mapsTo_outsidePart T]
  rintro (⟨i, d, -, h2⟩ | ⟨n, d, h1, h2⟩)
  · refine Or.inl fun q hq => ?_
    simp only [B.outsidePart_apply] at h2
    obtain ⟨q', hq'⟩ := h2.range_eq.subset (mem_range_self q)
    rw [← hq'] at hq
    exact B.image_notMem_band i ((B.layout.piece i).part.plaque_mem_image d q'.2)
      (B.bandSet_ringHeight_subset hq)
  rcases n with _ | n
  · refine Or.inl fun q hq => ?_
    obtain ⟨q', hq'⟩ := h2.range_eq.subset (mem_range_self q)
    rw [← hq'] at hq
    exact B.edge_image_notMem_band (B.edge.piece.part.plaque_mem_image d q'.2) hq
  · refine Or.inr ⟨e n, h1.trans (hF.morph_eq n d), ?_⟩
    rwa [show (fun q : unitSquare => (ringFrame f B.width l (affineSquare (apexCorner (e n))
        (apexBase (e n)) (apexSide (e n)) q), (0 : ℝ))) = fun q : unitSquare =>
        (((F.newPiece (some n)).part.plaque d q), (0 : ℝ)) from funext fun q => by
      rw [affineSquare_apex]; exact Prod.ext (hF.plaque_eq n d q q.2).symm rfl]

include h in
/-- The four rectangles are coupons of the network. -/
theorem IsRing.mem_couponFigure (hF : F.IsRing l e) (i : Fin 4)
    {w : unitSquare → X.carrier × ℝ} (hw : IsSameCoupon (fun q : unitSquare =>
      (ringFrame f B.width l (affineSquare (apexCorner i) (apexBase i) (apexSide i) q), (0 : ℝ)))
      w) :
    (w, siteMorphism A i) ∈ (F.splice.splicedNetwork (SheetPart.matches_ofOpen _ _ _ _ D)
      B.chart_apart B.isFieldChart B.chart_mapsTo_outsidePart (fun s _ => h s) T).couponFigure := by
  rw [F.couponFigure_spliced h (SheetPart.matches_ofOpen _ _ _ _ D) B.chart_mapsTo_outsidePart T]
  obtain ⟨d⟩ := hF.nonempty_coupon (e.symm i)
  refine Or.inr ⟨some (e.symm i), d, ?_, ?_⟩
  · exact ((hF.morph_eq (e.symm i) d).trans
      (congrArg (siteMorphism A) (e.apply_symm_apply i))).symm
  · rwa [show (fun q : unitSquare => ((F.newPiece (some (e.symm i))).part.plaque d q, (0 : ℝ))) =
        fun q : unitSquare => (ringFrame f B.width l
          (affineSquare (apexCorner i) (apexBase i) (apexSide i) q), (0 : ℝ)) from
      funext fun q => by
      rw [affineSquare_apex]
      refine Prod.ext ((hF.plaque_eq _ d q q.2).trans ?_) rfl
      rw [e.apply_symm_apply]]

end BandFill

end DefectTQFT.FRS

end
