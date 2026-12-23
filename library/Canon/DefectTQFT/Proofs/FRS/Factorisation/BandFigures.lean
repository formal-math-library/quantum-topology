/-
The figures of fills of a band over the outside of the band.
-/
import Canon.DefectTQFT.Proofs.FRS.Existence.DrawnFigure
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleNetworks
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BandFillSplice

/-!
# The figures outside a band

A band layout with a drawing of its pieces has a figure outside the band `|a| ≤ 1/4`: the old
ribbons, the segments kept, the edge on the arc and the arc on both sides.  Over the image of
the outside every network spliced from a fill of the band has the image of this figure and of
the coupons there; elsewhere its points lie in the slice or on the curves of the new pieces, and
its coupons are wholly elsewhere.

## Main definitions

* `DefectTQFT.FRS.BandLayout.outerStrands`, `DefectTQFT.FRS.BandLayout.outerCoupons`: the figure
  outside the band.

## Main results

* `DefectTQFT.FRS.BandFill.movePoint_mem_strandFigure`,
  `DefectTQFT.FRS.BandFill.strandFigure_cases`: the figure of a spliced network.
* `DefectTQFT.FRS.BandFill.mem_couponFigure_of_outer`,
  `DefectTQFT.FRS.BandFill.couponFigure_cases`: its coupons.
-/

open CategoryTheory RibbonGraphB Set
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X Y : WorldSheet k A}
  {f : ℝ × ℝ × ℝ → X.carrier} {ε : ℝ} {hf : IsCircleCollar X f ε} {D : Double X}
  {D' : Double Y}

omit [RightRigidCategory C] in
/-- A piece over a region off a patch lies off the patch. -/
theorem Piece.image_notMem_target {P : SheetPatch X Y} {c : BoundaryCollar X.carrier}
    {c' : BoundaryCollar Y.carrier} (hc : P.Follows c c') {G U : Set Y.carrier} {M : Set Y.Bulk}
    {q : Y.carrier} {W : Net.Disc Y.carrier} {n : ℕ} {θ : Fin n → ℝ → ℝ}
    (F : Piece c' G U M q W θ) (hU : Disjoint U P.toPart.target) {y : Y.carrier}
    (hy : y ∈ F.part.image) : y ∉ P.toPart.target := fun ht => by
  rcases F.image_subset hy with ⟨u, hu, rfl⟩ | ⟨hd, hp⟩
  · exact disjoint_left.1 hU hu (hc.push_target u ht)
  · obtain ⟨x, hx, rfl⟩ := P.toPart.image_source_eq_target.ge ht
    have hlt : c.depth x < 2 := by
      rw [← hc.depth_eq x hx]
      exact hd.trans one_lt_two
    obtain ⟨h1, h2⟩ := hc.proj_eq x hx hlt
    exact disjoint_left.1 hU hp (h2 ▸ P.toPart.map_source h1)

namespace BandLayout

variable (B : BandLayout hf D) (g : ∀ s, (B.layout.piece s).part.Inner → ℝ → X.carrier × ℝ)
  (ν : ∀ s, (B.layout.piece s).part.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ)

/-- The directions in which the three lines of a fill run through the heights. -/
def lineSign : Option Bool → ℝ
  | none => 1
  | some b => side b

/-- The heights outside the band `|a| ≤ 1/4` on the three lines of a fill. -/
def lineHeights : Option Bool → Set ℝ
  | none => Icc (B.height 0) (B.lineStop none)
  | some false => Ico (B.lineStop (some false)) (-1 / 4)
  | some true => Ioc (1 / 4) (B.lineStop (some true))

/-- The arc, moved off the boundary. -/
def pushedArc (a : ℝ) : X.carrier :=
  B.collar.push (B.arc a)

/-- The velocity of the pushed arc in the direction of a line. -/
def lineVel (o : Option Bool) (a : ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  ((lineSign o • (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) B.pushedArc a (1 : ℝ) : EuclideanSpace ℝ (Fin 2))), 0)

/-- The figure of a line outside the band `|a| ≤ 1/4`. -/
def outerLine (o : Option Bool) :
    Set (Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) :=
  {z | ∃ a ∈ B.lineHeights o, (0 : ℝ) ^ 2 < D.height (B.pushedArc a) ∧
    ∃ α > (0 : ℝ), ∃ β > (0 : ℝ), ∃ c : ℝ,
      z = ⟨(B.pushedArc a, 0), α • B.lineVel o a,
        β • ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) + c • B.lineVel o a, A⟩}

/-- **The figure outside the band**: the old ribbons, the kept segments, the edge and the arc. -/
def outerStrands :
    Set (Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) :=
  (⋃ i, ⋃ ρ, ribbonPoints D.height (g i ρ) (ν i ρ) ((B.layout.piece i).part.colour ρ)) ∪
    (⋃ σ : {σ // σ ≠ B.seg}, ribbonPoints D.height
      (fun s => (B.collar.push (B.layout.curve σ.1 s), (0 : ℝ))) (fun _ => (0, 1))
      (B.layout.gluing.segColour σ.1)) ∪
    (⋃ r, ribbonPoints D.height (fun s => (B.edge.piece.part.core r s, (0 : ℝ)))
      (fun _ => (0, 1)) (B.edge.piece.part.colour r)) ∪
    ⋃ o, B.outerLine o

/-- The coupons outside the band: those of the pieces and of the edge. -/
def outerCoupons : Set ((unitSquare → X.carrier × ℝ) × Arrow C) :=
  {w | (∃ i d, w.2 = (B.layout.piece i).part.morph d ∧
      IsSameCoupon (fun q : unitSquare => ((B.layout.piece i).part.plaque d q, (0 : ℝ))) w.1) ∨
    ∃ d, w.2 = B.edge.piece.part.morph d ∧
      IsSameCoupon (fun q : unitSquare => (B.edge.piece.part.plaque d q, (0 : ℝ))) w.1}

omit [RightRigidCategory C] in
theorem collar_subset_source : range B.collar.map ⊆ B.outsidePart.toPart.source := by
  rw [B.source_outsidePart]
  exact B.range_collar_subset

omit [RightRigidCategory C] in
theorem push_mem_outside_iff {x : X.carrier} : B.collar.push x ∈ B.outside ↔ x ∈ B.outside := by
  have h := (B.outsidePart.follows_mapCollar B.collar_subset_source).push_mem_iff x
  rwa [B.source_outsidePart] at h

omit [RightRigidCategory C] in
theorem image_subset_outside (i : B.layout.Site) :
    (B.layout.piece i).part.image ⊆ B.outside := by
  rw [← B.source_outsidePart]
  exact (B.layout.piece i).image_subset_source B.outsidePart.toSheetPatch
    (B.outsidePart.follows_mapCollar B.collar_subset_source)
    ((B.region_subset i).trans B.source_outsidePart.ge)

omit [RightRigidCategory C] in
theorem edge_image_subset_outside : B.edge.piece.part.image ⊆ B.outside := by
  rw [← B.source_outsidePart]
  exact B.edge.piece.image_subset_source B.outsidePart.toSheetPatch
    (B.outsidePart.follows_mapCollar B.collar_subset_source)
    (fun x hx => B.source_outsidePart.ge
      (BandFill.edge_carrier_subset (B.edge.disc.openPart_subset_carrier hx)).1)

omit [RightRigidCategory C] in
theorem abs_of_mem_lineHeights {o : Option Bool} {a : ℝ} (ha : a ∈ B.lineHeights o) :
    side (BandFill.lineSide o) * a ∈ Ioo (1 / 4) 1 ∧ 1 / 4 < |a| ∧ |a| ≤ 3 := by
  obtain ⟨h0, h0'⟩ := B.height_zero
  obtain ⟨h1, h1'⟩ := B.height_one
  obtain ⟨ha0, ha0'⟩ := BandFill.edge_a_mem (B := B) 0
  obtain ⟨ha1, ha1'⟩ := BandFill.edge_a_mem (B := B) 1
  rcases o with _ | _ | _ <;>
    simp only [lineHeights, lineStop, mem_Icc, mem_Ico, mem_Ioc, BandFill.lineSide,
      Option.getD, side, if_true, Bool.false_eq_true, if_false] at ha ⊢
  · rw [abs_of_neg (by linarith [ha.1, ha.2])]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [ha.1, ha.2]
  · rw [abs_of_neg (by linarith [ha.1, ha.2])]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [ha.1, ha.2]
  · rw [abs_of_pos (by linarith [ha.1, ha.2])]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [ha.1, ha.2]

omit [RightRigidCategory C] in
theorem pushedArc_mem_outside {o : Option Bool} {a : ℝ} (ha : a ∈ B.lineHeights o) :
    B.pushedArc a ∈ B.outside :=
  B.push_mem_outside_iff.2
    (B.notMem_bandSet_of_abs_lt (B.abs_of_mem_lineHeights ha).2.1
      (B.abs_of_mem_lineHeights ha).2.2)

omit [RightRigidCategory C] in
theorem contMDiffAt_pushedArc {a : ℝ} (ha : |a| ≤ 3) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ B.pushedArc a :=
  (B.collar.contMDiff_push _).comp a (hf.contMDiffAt_arcPoint B.width_pos B.width_mul ha)

/-- The old curves run over the outside. -/
theorem curve_mem_outside (h : ∀ s, (B.layout.piece s).part.IsDrawn D B.chart B.domain (g s) (ν s))
    (i : B.layout.Site) (ρ : (B.layout.piece i).part.Inner) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (g i ρ s).1 ∈ B.outside := by
  by_cases hv : ∃ p above, (B.layout.piece i).part.IsVertical p above ρ
  · obtain ⟨p, above, hp⟩ := hv
    obtain ⟨-, -, hmem, -⟩ := (h i).column p above ρ hp
    obtain ⟨q, hq, e⟩ := hmem s hs
    rw [← e]
    exact B.mem_outside_of_notMem fun h' =>
      disjoint_left.1 (B.chart_free p) (mem_image_of_mem _ hq) h'
  · simp only [not_exists] at hv
    rw [(h i).planar ρ hv]
    exact B.image_subset_outside i ((B.layout.piece i).part.core_mem_image ρ hs)

omit [RightRigidCategory C] in
/-- The old curves are smooth. -/
theorem contMDiffOn_curve (h : ∀ s, (B.layout.piece s).part.IsDrawn D B.chart B.domain (g s) (ν s))
    (i : B.layout.Site) (ρ : (B.layout.piece i).part.Inner) :
    ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (g i ρ) (Icc 0 1) := by
  by_cases hv : ∃ p above, (B.layout.piece i).part.IsVertical p above ρ
  · obtain ⟨p, above, hp⟩ := hv
    exact ((h i).column p above ρ hp).1
  · simp only [not_exists] at hv
    rw [(h i).planar ρ hv]
    exact ((B.layout.piece i).part.core_smooth ρ).prodMk contMDiffOn_const

/-- The points of the figure outside lie over the outside, inside the region. -/
theorem outerStrands_mem (h : ∀ s, (B.layout.piece s).part.IsDrawn D B.chart B.domain (g s) (ν s))
    {z} (hz : z ∈ B.outerStrands g ν) : z.1.1 ∈ B.outside ∧ z.1.2 ^ 2 < D.height z.1.1 := by
  rcases hz with ((hz | hz) | hz) | hz
  · obtain ⟨i, ρ, s, hs, hin, a, -, b, -, c, rfl⟩ := mem_iUnion₂.1 hz
    exact ⟨B.curve_mem_outside g ν h i ρ hs, hin⟩
  · obtain ⟨σ, s, hs, hin, a, -, b, -, c, rfl⟩ := mem_iUnion.1 hz
    exact ⟨B.push_mem_outside_iff.2 (B.kept_subset σ.2 hs), hin⟩
  · obtain ⟨r, s, hs, hin, a, -, b, -, c, rfl⟩ := mem_iUnion.1 hz
    exact ⟨B.edge_image_subset_outside (B.edge.piece.part.core_mem_image r hs), hin⟩
  · obtain ⟨o, a, ha, hin, α, -, β, -, c, rfl⟩ := mem_iUnion.1 hz
    exact ⟨B.pushedArc_mem_outside ha, hin⟩

/-- The coupons outside lie over the outside, in the slice. -/
theorem outerCoupons_mem {w} (hw : w ∈ B.outerCoupons) (q : unitSquare) :
    (w.1 q).1 ∈ B.outside ∧ (w.1 q).2 = 0 := by
  have key : ∀ {p : unitSquare → X.carrier}, (∀ q, p q ∈ B.outside) →
      IsSameCoupon (fun q => (p q, (0 : ℝ))) w.1 → (w.1 q).1 ∈ B.outside ∧ (w.1 q).2 = 0 := by
    intro p hp hsame
    obtain ⟨q', hq'⟩ := hsame.range_eq.subset (mem_range_self q)
    rw [← hq']
    exact ⟨hp q', rfl⟩
  rcases hw with ⟨i, d, -, hs⟩ | ⟨d, -, hs⟩
  · exact key (fun q => B.image_subset_outside i
      ((B.layout.piece i).part.plaque_mem_image d q.2)) hs
  · exact key (fun q => B.edge_image_subset_outside (B.edge.piece.part.plaque_mem_image d q.2)) hs

end BandLayout

namespace BandFill

variable {B : BandLayout hf D} {P : SheetPart X Y} {hc : range B.collar.map ⊆ P.toPart.source}
  (F : BandFill B P hc) {g : ∀ s, (B.layout.piece s).part.Inner → ℝ → X.carrier × ℝ}
  {ν : ∀ s, (B.layout.piece s).part.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
  (h : ∀ s, (B.layout.piece s).part.IsDrawn D B.chart B.domain (g s) (ν s))
  (hP : P.toSheetPatch.Matches D D') (hO : ∀ p, MapsTo (B.chart p) (B.domain p) P.toPart.source)
  (T : F.splice.NewDrawing D')

/-- The edge has no vertical ribbon and no leg of a boundary field. -/
theorem edge_planar (r : (F.newPiece none).part.Inner) :
    (∀ p above, ¬ (F.newPiece none).part.IsVertical p above r) ∧
      ∀ b, ¬ (F.newPiece none).part.IsLeg b r := by
  constructor
  · rintro p above ⟨d, hd, -⟩
    have := (F.newPiece none).bulk_at p d (Or.inl hd)
    simp [newMarks] at this
  · rintro b ⟨d, hd, -⟩
    have hint : B.edge.disc.centrePt ∈ (𝓡∂ 2).interior X.carrier := by
      obtain ⟨-, hband⟩ := edge_carrier_subset
        (B.edge.disc.openPart_subset_carrier B.edge.disc.centrePt_mem_openPart)
      exact hf.bandSet_subset_interior B.width_pos
        ((mul_le_mul_of_nonneg_left (by norm_num : (13 / 16 : ℝ) ≤ 3) B.width_pos.le).trans_lt
          B.width_mul) hband
    have hsrc : B.edge.disc.centrePt ∈ P.toPart.source := F.mem_source (edge_carrier_subset
      (B.edge.disc.openPart_subset_carrier B.edge.disc.centrePt_mem_openPart)).1
    have hb : Y.bdryPt b = P.toPart B.edge.disc.centrePt :=
      (F.newPiece none).boundaryField_at b d hd
    exact disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary hint
      ((P.boundary_iff _ hsrc).1 (hb ▸ Y.bdryPt_boundary b))

/-- On the edge a new drawing is the carried one. -/
theorem edge_drawn (r : (F.newPiece none).part.Inner) :
    T.curve none r = (fun s => (P.toPart (B.edge.piece.part.core r s), (0 : ℝ))) ∧
      T.framing none r = fun _ => (0, 1) := by
  obtain ⟨hv, hl⟩ := F.edge_planar r
  exact ⟨(T.drawn none).planar r hv, (T.drawn none).straight r hv fun b hb => absurd hb (hl b)⟩

include F in
omit [RightRigidCategory C] in
/-- A pushed kept segment is the image of the pushed old one. -/
theorem push_kept {σ : B.layout.Seg} (hσ : σ ≠ B.seg) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (P.mapCollar B.collar hc).push (P.toPart (B.layout.curve σ s)) =
      P.toPart (B.collar.push (B.layout.curve σ s)) :=
  (P.follows_mapCollar hc).push_eq _ (F.mem_source (B.kept_subset hσ hs))

omit [RightRigidCategory C] in
/-- Near a height over the outside a pushed line is the image of the pushed arc. -/
theorem push_line_eq {b : Bool} {a : ℝ} (ha : side b * a ∈ Ioo (1 / 4) 1) :
    (P.mapCollar B.collar hc).push (F.line b a) = P.toPart (B.pushedArc a) := by
  rw [F.line_old b a ha]
  refine (P.follows_mapCollar hc).push_eq _ (F.mem_source (B.notMem_bandSet_of_abs_lt ?_ ?_))
  · cases b <;> simp [side] at ha
    · rw [abs_of_neg (by linarith [ha.1])]; linarith [ha.1]
    · rw [abs_of_pos (by linarith [ha.1])]; linarith [ha.1]
  · cases b <;> simp [side] at ha <;> rw [abs_le] <;> constructor <;> linarith [ha.1, ha.2]

omit [RightRigidCategory C] in
/-- The sign of the speed of a new segment on a line. -/
theorem lineSign_mul_pos (o : Option Bool) :
    0 < BandLayout.lineSign o * (B.lineStop o - F.lineStart o) := by
  have h0 := B.height_zero
  have h1 := B.height_one
  have ha0 := edge_a_mem (B := B) 0
  have ha1 := edge_a_mem (B := B) 1
  have hf' := F.top_lt false
  have ht' := F.top_lt true
  simp only [side, if_true, Bool.false_eq_true, if_false] at hf' ht'
  rcases o with _ | _ | _ <;>
    simp only [BandLayout.lineSign, BandLayout.lineStop, lineStart, side, if_true,
      Bool.false_eq_true, if_false] <;> linarith [h0.2, h1.1, ha0.2, ha1.2]

omit [RightRigidCategory C] in
/-- The heights over the outside which a new segment on a line takes. -/
theorem mem_lineHeights_iff (o : Option Bool) {a : ℝ}
    (ha : a ∈ uIcc (F.lineStart o) (B.lineStop o)) :
    a ∈ B.lineHeights o ↔ 1 / 4 < side (lineSide o) * a := by
  have h0 := B.height_zero
  have h1 := B.height_one
  have ha0 := edge_a_mem (B := B) 0
  have ha1 := edge_a_mem (B := B) 1
  have hf' := F.top_lt false
  have ht' := F.top_lt true
  simp only [side, if_true, Bool.false_eq_true, if_false] at hf' ht'
  refine ⟨fun h => (B.abs_of_mem_lineHeights h).1.1, fun h => ?_⟩
  rcases o with _ | _ | _ <;>
    simp only [BandLayout.lineHeights, BandLayout.lineStop, lineStart, lineSide, Option.getD, side,
      mem_Icc, mem_Ico, mem_Ioc, if_true, Bool.false_eq_true, if_false] at ha h ⊢ <;>
    rcases mem_uIcc.1 ha with ⟨hl, hu⟩ | ⟨hl, hu⟩ <;>
    constructor <;> linarith [h0.2, h1.1, ha0.2, ha1.2]

omit [RightRigidCategory C] in
/-- Every height over the outside on a line is taken. -/
theorem lineHeights_subset (o : Option Bool) :
    B.lineHeights o ⊆ uIcc (F.lineStart o) (B.lineStop o) := by
  have h0 := B.height_zero
  have h1 := B.height_one
  have ha0 := edge_a_mem (B := B) 0
  have hf' := F.top_lt false
  have ht' := F.top_lt true
  simp only [side, if_true, Bool.false_eq_true, if_false] at hf' ht'
  intro a ha
  rcases o with _ | _ | _ <;>
    simp only [BandLayout.lineHeights, BandLayout.lineStop, lineStart, mem_Icc, mem_Ico, mem_Ioc,
      if_true, Bool.false_eq_true, if_false] at ha ⊢ <;> rw [mem_uIcc]
  · exact Or.inl ha
  · exact Or.inr ⟨ha.1, by linarith⟩
  · exact Or.inl ⟨by linarith, ha.2⟩

omit [RightRigidCategory C] in
/-- **A line over the outside** has the image of the figure of the arc. -/
theorem lineSeg_points (o : Option Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ha : 1 / 4 < side (lineSide o) * between (F.lineStart o) (B.lineStop o) s) {α β c : ℝ}
    {z : Σ y : Y.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) y ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) y × C}
    (hz : z = ⟨((P.mapCollar B.collar hc).push (F.lineSeg o s), (0 : ℝ)),
      α • curveVelocity (fun u => ((P.mapCollar B.collar hc).push (F.lineSeg o u), (0 : ℝ))) s,
      β • ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) +
        c • curveVelocity (fun u => ((P.mapCollar B.collar hc).push (F.lineSeg o u), (0 : ℝ))) s,
      A⟩) :
    z = movePoint (fun y : X.carrier × ℝ => (P.toPart y.1, y.2))
      ⟨(B.pushedArc (between (F.lineStart o) (B.lineStop o) s), 0),
        (α * (|B.lineStop o - F.lineStart o|)) •
          B.lineVel o (between (F.lineStart o) (B.lineStop o) s),
        β • ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) + (c * |B.lineStop o - F.lineStart o|) •
          B.lineVel o (between (F.lineStart o) (B.lineStop o) s), A⟩ := by
  subst hz
  set a := between (F.lineStart o) (B.lineStop o) s with hadef
  have hspan := F.between_mem_bandLineSpan o hs
  rw [← hadef] at hspan
  have hio : side (lineSide o) * a ∈ Ioo (1 / 4) 1 := ⟨ha, hspan.2⟩
  have habs : |a| ≤ 3 :=
    (B.abs_of_mem_lineHeights ((F.mem_lineHeights_iff o (between_mem_uIcc hs)).2 ha)).2.2
  have hsrc : B.pushedArc a ∈ P.toPart.source := F.mem_source
    (B.pushedArc_mem_outside ((F.mem_lineHeights_iff o (between_mem_uIcc hs)).2 ha))
  have hev : (fun u => (P.mapCollar B.collar hc).push (F.lineSeg o u)) =ᶠ[𝓝[Icc 0 1] s]
      P.toPart ∘ (B.pushedArc ∘ between (F.lineStart o) (B.lineStop o)) := by
    refine nhdsWithin_le_nhds ?_
    filter_upwards [(isOpen_Ioo.preimage (continuous_const.mul
      (contDiff_between (F.lineStart o) (B.lineStop o)).continuous)).mem_nhds
        (show s ∈ (fun u => side (lineSide o) * between (F.lineStart o) (B.lineStop o) u) ⁻¹'
          Ioo (1 / 4) 1 from hio)] with u hu
    exact F.push_line_eq hu
  have hG := (B.contMDiffAt_pushedArc habs).mdifferentiableAt (by simp)
  have hGb : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2)
      (B.pushedArc ∘ between (F.lineStart o) (B.lineStop o)) (Icc 0 1) s :=
    (hG.comp s (hasDerivAt_between _ _ s).differentiableAt.mdifferentiableAt
      ).mdifferentiableWithinAt
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) s :=
    (uniqueDiffOn_Icc zero_lt_one s hs).uniqueMDiffWithinAt
  have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2)
      (fun u => (P.mapCollar B.collar hc).push (F.lineSeg o u)) (Icc 0 1) s := by
    refine ((HasMFDerivAt.comp_hasMFDerivWithinAt (f := B.pushedArc ∘
      between (F.lineStart o) (B.lineStop o)) s (P.hasMFDerivAt hsrc)
      hGb.hasMFDerivWithinAt).congr_of_eventuallyEq hev
      (hev.self_of_nhdsWithin hs)).mdifferentiableWithinAt
  have hvel : curveVelocity (fun u => ((P.mapCollar B.collar hc).push (F.lineSeg o u), (0 : ℝ))) s
      = (P.deriv (B.pushedArc a) ((B.lineStop o - F.lineStart o) •
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) B.pushedArc a (1 : ℝ) : EuclideanSpace ℝ (Fin 2))), 0) := by
    rw [curveVelocity_slice hs hd, hev.mfderivWithin_eq (hev.self_of_nhdsWithin hs)]
    refine Prod.ext ((P.mfderivWithin_comp hGb hu hsrc).trans ?_) rfl
    rw [mfderivWithin_comp_between hG hs]
    rfl
  have habsign : |B.lineStop o - F.lineStart o| * BandLayout.lineSign o =
      B.lineStop o - F.lineStart o := by
    have hpos := F.lineSign_mul_pos o
    rcases o with _ | _ | _ <;>
      simp only [BandLayout.lineSign, side, if_true, Bool.false_eq_true, if_false] at hpos ⊢
    · rw [abs_of_pos (by linarith)]; ring
    · rw [abs_of_neg (by linarith)]; ring
    · rw [abs_of_pos (by linarith)]; ring
  obtain ⟨h1, h2⟩ := map_combination ((P.deriv (B.pushedArc a)).prodMap
    (ContinuousLinearMap.id ℝ ℝ)) (α * |B.lineStop o - F.lineStart o|) β
    (c * |B.lineStop o - F.lineStart o|) (B.lineVel o a)
    ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)
  have hmul : ∀ t : ℝ, (t * |B.lineStop o - F.lineStart o|) •
      ((P.deriv (B.pushedArc a)).prodMap (ContinuousLinearMap.id ℝ ℝ)) (B.lineVel o a) =
      t • curveVelocity (fun u => ((P.mapCollar B.collar hc).push (F.lineSeg o u), (0 : ℝ))) s :=
    fun t => by
      rw [hvel, mul_smul]
      congr 1
      refine Prod.ext ?_ (smul_zero _)
      show |B.lineStop o - F.lineStart o| • P.deriv (B.pushedArc a) (BandLayout.lineSign o • _) = _
      exact (map_smul _ _ _).symm.trans
        (congrArg (P.deriv _) ((smul_smul _ _ _).trans (congrArg (· • _) habsign)))
  refine Network.figurePoint_ext (Prod.ext (hev.self_of_nhdsWithin hs) rfl) ?_ ?_ <;>
    rw [(P.hasMFDerivAt_prod (z := (B.pushedArc a, (0 : ℝ))) hsrc).mfderiv]
  · exact ((hmul α).symm.trans h1.symm)
  · refine Eq.trans ?_ h2.symm
    rw [hmul c]
    congr 1
    refine congrArg (β • ·) ?_
    exact Prod.ext (map_zero (P.deriv (B.pushedArc a))).symm rfl

/-- The colour of a new segment on a line. -/
theorem segColour_line (o : Option Bool) :
    F.splice.layout.gluing.segColour (.inr (.inr o)) = A := by
  have hint : F.lineSeg o 0 ∉ (𝓡∂ 2).boundary Y.carrier := fun hb =>
    disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary
      (F.newCurve_mem (.inr o) (left_mem_Icc.2 zero_le_one)).2.1 hb
  refine (F.splice.layout.piece _).col_interior _ ?_
  rw [← F.splice.layout.cuts.point (.inr (.inr o)) false]
  exact hint

/-- The colour of a new segment off the lines. -/
theorem segColour_curve (σ : F.InnerSeg) :
    F.splice.layout.gluing.segColour (.inr (.inl σ)) = A := by
  have hint : F.curve σ 0 ∉ (𝓡∂ 2).boundary Y.carrier := fun hb =>
    disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary
      (F.curve_mem σ 0 (left_mem_Icc.2 zero_le_one)).2.1 hb
  refine (F.splice.layout.piece _).col_interior _ ?_
  rw [← F.splice.layout.cuts.point (.inr (.inl σ)) false]
  exact hint

include h in
/-- The parts of the figure of a spliced network. -/
theorem strandFigure_spliced :
    (F.splice.splicedNetwork hP B.chart_apart B.isFieldChart hO (fun s _ => h s) T).strandFigure
        D'.height =
      ((⋃ i, ⋃ ρ, movePoint (fun y : X.carrier × ℝ => (P.toPart y.1, y.2)) ''
          ribbonPoints D.height (g i ρ) (ν i ρ) ((B.layout.piece i).part.colour ρ)) ∪
        (⋃ n, ⋃ r, ribbonPoints D'.height (T.curve n r) (T.framing n r)
          ((F.newPiece n).part.colour r))) ∪
        ((⋃ σ : {σ // σ ≠ B.seg}, movePoint (fun y : X.carrier × ℝ => (P.toPart y.1, y.2)) ''
          ribbonPoints D.height (fun s => (B.collar.push (B.layout.curve σ.1 s), (0 : ℝ)))
            (fun _ => (0, 1)) (B.layout.gluing.segColour σ.1)) ∪
        ⋃ τ, ribbonPoints D'.height
          (fun s => ((P.mapCollar B.collar hc).push (F.newCurve τ s), (0 : ℝ))) (fun _ => (0, 1))
          (F.splice.layout.gluing.segColour (.inr τ))) := by
  rw [Layout.Splice.splicedNetwork, Layout.strandFigure_drawnNetwork]
  have hkept : ∀ σ : {σ // σ ≠ B.seg},
      movePoint (fun y : X.carrier × ℝ => (P.toPart y.1, y.2)) ''
          ribbonPoints D.height (fun s => (B.collar.push (B.layout.curve σ.1 s), (0 : ℝ)))
            (fun _ => (0, 1)) (B.layout.gluing.segColour σ.1) =
        ribbonPoints D'.height
          (fun s => ((P.mapCollar B.collar hc).push (P.toPart (B.layout.curve σ.1 s)), (0 : ℝ)))
          (fun _ => (0, 1)) (B.layout.gluing.segColour σ.1) := fun σ => by
    have hsm : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun s => (B.collar.push (B.layout.curve σ.1 s), (0 : ℝ))) (Icc 0 1) :=
      (B.collar.contMDiff_push.comp_contMDiffOn (B.layout.cuts.smooth σ.1)).prodMk
        contMDiffOn_const
    rw [P.image_movePoint_ribbonPoints hP.height hsm
      fun s hs => F.mem_source (B.push_mem_outside_iff.2 (B.kept_subset σ.2 hs))]
    simp only [map_zero]
    refine ribbonPoints_congr (fun s hs => ?_) _ _
    exact Prod.ext (F.push_kept σ.2 hs).symm rfl
  have hold : ∀ i ρ, movePoint (fun y : X.carrier × ℝ => (P.toPart y.1, y.2)) ''
      ribbonPoints D.height (g i ρ) (ν i ρ) ((B.layout.piece i).part.colour ρ) =
      ribbonPoints D'.height (fun u => (P.toPart (g i ρ u).1, (g i ρ u).2))
        (fun u => (P.deriv (g i ρ u).1 (ν i ρ u).1, (ν i ρ u).2))
        ((B.layout.piece i).part.colour ρ) := fun i ρ =>
    P.image_movePoint_ribbonPoints hP.height (B.contMDiffOn_curve g ν h i ρ)
      (fun s hs => F.mem_source (B.curve_mem_outside g ν h i ρ hs)) _ _
  simp only [hkept, hold]
  refine congrArg₂ (· ∪ ·) ?_ ?_
  · refine Set.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · obtain ⟨i | n, ρ, hz⟩ := mem_iUnion₂.1 hz
      exacts [Or.inl (mem_iUnion₂.2 ⟨i.1, ρ, hz⟩), Or.inr (mem_iUnion₂.2 ⟨n, ρ, hz⟩)]
    · rcases hz with hz | hz
      · obtain ⟨i, ρ, hz⟩ := mem_iUnion₂.1 hz
        exact mem_iUnion₂.2 ⟨.inl ⟨i, notMem_empty i⟩, ρ, hz⟩
      · obtain ⟨n, ρ, hz⟩ := mem_iUnion₂.1 hz
        exact mem_iUnion₂.2 ⟨.inr n, ρ, hz⟩
  · refine Set.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · obtain ⟨σ | τ, hz⟩ := mem_iUnion.1 hz
      exacts [Or.inl (mem_iUnion.2 ⟨⟨σ.1, σ.2⟩, hz⟩), Or.inr (mem_iUnion.2 ⟨τ, hz⟩)]
    · rcases hz with hz | hz
      · obtain ⟨σ, hz⟩ := mem_iUnion.1 hz
        exact mem_iUnion.2 ⟨.inl ⟨σ.1, σ.2⟩, hz⟩
      · obtain ⟨τ, hz⟩ := mem_iUnion.1 hz
        exact mem_iUnion.2 ⟨.inr τ, hz⟩

include h in
/-- **The figure outside the band is in every spliced network.** -/
theorem movePoint_mem_strandFigure {z} (hz : z ∈ B.outerStrands g ν) :
    movePoint (fun y : X.carrier × ℝ => (P.toPart y.1, y.2)) z ∈
      (F.splice.splicedNetwork hP B.chart_apart B.isFieldChart hO (fun s _ => h s)
        T).strandFigure D'.height := by
  rw [F.strandFigure_spliced h hP hO T]
  rcases hz with ((hz | hz) | hz) | hz
  · obtain ⟨i, ρ, hz⟩ := mem_iUnion₂.1 hz
    exact Or.inl (Or.inl (mem_iUnion₂.2 ⟨i, ρ, mem_image_of_mem _ hz⟩))
  · obtain ⟨σ, hz⟩ := mem_iUnion.1 hz
    exact Or.inr (Or.inl (mem_iUnion.2 ⟨σ, mem_image_of_mem _ hz⟩))
  · obtain ⟨r, hz⟩ := mem_iUnion.1 hz
    refine Or.inl (Or.inr (mem_iUnion₂.2 ⟨none, r, ?_⟩))
    have hm := mem_image_of_mem (movePoint (fun y : X.carrier × ℝ => (P.toPart y.1, y.2))) hz
    rw [P.image_movePoint_ribbonPoints hP.height
      ((B.edge.piece.part.core_smooth r).prodMk contMDiffOn_const)
      fun s hs => F.mem_source (B.edge_image_subset_outside
        (B.edge.piece.part.core_mem_image r hs))] at hm
    simp only [map_zero] at hm
    rw [(F.edge_drawn T r).1, (F.edge_drawn T r).2]
    exact hm
  · obtain ⟨o, a, ha, hin, α, hα, β, hβ, c, rfl⟩ := mem_iUnion.1 hz
    obtain ⟨s, hs, hsa⟩ := exists_between_eq (F.lineHeights_subset o ha)
    refine Or.inr (Or.inr (mem_iUnion.2 ⟨.inr o, ?_⟩))
    rw [F.segColour_line o]
    have hpos : 0 < |B.lineStop o - F.lineStart o| :=
      abs_pos.2 (sub_ne_zero.2 (F.lineStart_ne_lineStop o).symm)
    have hio := (B.abs_of_mem_lineHeights ha).1
    refine ⟨s, hs, ?_, α / |B.lineStop o - F.lineStart o|, div_pos hα hpos, β, hβ,
      c / |B.lineStop o - F.lineStart o|, ?_⟩
    · show (0 : ℝ) ^ 2 < D'.height ((P.mapCollar B.collar hc).push
        (F.line (lineSide o) (between (F.lineStart o) (B.lineStop o) s)))
      rw [hsa, F.push_line_eq hio, hP.height _ (F.mem_source (B.pushedArc_mem_outside ha))]
      exact hin
    · symm
      refine (F.lineSeg_points o hs (hsa.symm ▸ hio.1) rfl).trans ?_
      rw [hsa, div_mul_cancel₀ _ hpos.ne', div_mul_cancel₀ _ hpos.ne']

include h in
/-- **A point of the figure of a spliced network** is over the image of the outside in the image
of the figure there, and elsewhere is in the slice or on a curve of a new piece. -/
theorem strandFigure_cases {z}
    (hz : z ∈ (F.splice.splicedNetwork hP B.chart_apart B.isFieldChart hO (fun s _ => h s)
      T).strandFigure D'.height) :
    (∃ z₀ ∈ B.outerStrands g ν,
        movePoint (fun y : X.carrier × ℝ => (P.toPart y.1, y.2)) z₀ = z) ∨
      z.1.1 ∉ P.toPart.target ∧
        (z.1.2 = 0 ∨ ∃ n r, ∃ s ∈ Icc (0 : ℝ) 1, T.curve n r s = z.1) := by
  rw [F.strandFigure_spliced h hP hO T] at hz
  rcases hz with (hz | hz) | (hz | hz)
  · obtain ⟨i, ρ, z₀, hz₀, e⟩ := mem_iUnion₂.1 hz
    exact Or.inl ⟨z₀, Or.inl (Or.inl (Or.inl (mem_iUnion₂.2 ⟨i, ρ, hz₀⟩))), e⟩
  · obtain ⟨n, r, hz⟩ := mem_iUnion₂.1 hz
    rcases n with _ | n
    · rw [(F.edge_drawn T r).1, (F.edge_drawn T r).2] at hz
      have hm := P.image_movePoint_ribbonPoints hP.height
        ((B.edge.piece.part.core_smooth r).prodMk (contMDiffOn_const (c := (0 : ℝ))))
        (fun s hs => F.mem_source (B.edge_image_subset_outside
          (B.edge.piece.part.core_mem_image r hs))) (fun _ => (0, 1))
        (B.edge.piece.part.colour r)
      simp only [map_zero] at hm
      obtain ⟨z₀, hz₀, e⟩ := hm.ge hz
      exact Or.inl ⟨z₀, Or.inl (Or.inr (mem_iUnion.2 ⟨r, hz₀⟩)), e⟩
    · obtain ⟨s, hs, -, a, -, b, -, c, rfl⟩ := hz
      refine Or.inr ⟨?_, Or.inr ⟨some n, r, s, hs, rfl⟩⟩
      show (T.curve (some n) r s).1 ∉ P.toPart.target
      by_cases hv : ∃ p above, (F.piece n).part.IsVertical p above r
      · obtain ⟨p, above, hp⟩ := hv
        obtain ⟨-, -, hmem, -⟩ := (T.drawn (some n)).column p above r hp
        obtain ⟨d, hd, -⟩ := id hp
        exact disjoint_left.1 (T.outside p (F.splice.notMem_range_bulk (n := some n) hd))
          (hmem s hs)
      · simp only [not_exists] at hv
        rw [(T.drawn (some n)).planar r hv]
        exact (F.piece n).image_notMem_target (P.follows_mapCollar hc) (F.region_outside n)
          ((F.piece n).part.core_mem_image r hs)
  · obtain ⟨σ, z₀, hz₀, e⟩ := mem_iUnion.1 hz
    exact Or.inl ⟨z₀, Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨σ, hz₀⟩))), e⟩
  · obtain ⟨τ, s, hs, hin, a, ha, b, hb, c, rfl⟩ := mem_iUnion.1 hz
    rcases τ with σ | o
    · exact Or.inr ⟨fun ht => (F.curve_mem σ s hs).2.2.2
        ((P.follows_mapCollar hc).push_target _ ht), Or.inl rfl⟩
    by_cases hle : 1 / 4 < side (lineSide o) * between (F.lineStart o) (B.lineStop o) s
    · have hmem := (F.mem_lineHeights_iff o (between_mem_uIcc hs)).2 hle
      have hpos : 0 < |B.lineStop o - F.lineStart o| :=
        abs_pos.2 (sub_ne_zero.2 (F.lineStart_ne_lineStop o).symm)
      refine Or.inl ⟨_, Or.inr (mem_iUnion.2 ⟨o, _, hmem, ?_,
        a * |B.lineStop o - F.lineStart o|, mul_pos ha hpos, b, hb,
        c * |B.lineStop o - F.lineStart o|, rfl⟩),
        (F.lineSeg_points o hs hle (by rw [F.segColour_line o]; rfl)).symm⟩
      rw [← hP.height _ (F.mem_source (B.pushedArc_mem_outside hmem)),
        ← F.push_line_eq (B.abs_of_mem_lineHeights hmem).1]
      exact hin
    · exact Or.inr ⟨fun ht => F.line_outside _ _ (F.between_mem_bandLineSpan o hs)
        (not_lt.1 hle) ((P.follows_mapCollar hc).push_target _ ht), Or.inl rfl⟩

include h in
/-- The coupons of a spliced network. -/
theorem couponFigure_spliced :
    (F.splice.splicedNetwork hP B.chart_apart B.isFieldChart hO (fun s _ => h s) T).couponFigure =
      {w | (∃ i d, w.2 = (B.layout.piece i).part.morph d ∧ IsSameCoupon
          (fun q : unitSquare => (P.toPart ((B.layout.piece i).part.plaque d q), (0 : ℝ))) w.1) ∨
        ∃ n d, w.2 = (F.newPiece n).part.morph d ∧ IsSameCoupon
          (fun q : unitSquare => ((F.newPiece n).part.plaque d q, (0 : ℝ))) w.1} := by
  rw [Layout.Splice.splicedNetwork, Layout.couponFigure_drawnNetwork]
  refine Set.ext fun w => ⟨?_, ?_⟩
  · rintro ⟨i | n, d, h1, h2⟩
    exacts [Or.inl ⟨i.1, d, h1, h2⟩, Or.inr ⟨n, d, h1, h2⟩]
  · rintro (⟨i, d, h1, h2⟩ | ⟨n, d, h1, h2⟩)
    exacts [⟨.inl ⟨i, notMem_empty i⟩, d, h1, h2⟩, ⟨.inr n, d, h1, h2⟩]

include h in
/-- **The coupons outside the band are in every spliced network.** -/
theorem mem_couponFigure_of_outer {w} (hw : w ∈ B.outerCoupons) :
    (((fun y : X.carrier × ℝ => (P.toPart y.1, y.2)) ∘ w.1, w.2) :
        (unitSquare → Y.carrier × ℝ) × Arrow C) ∈
      (F.splice.splicedNetwork hP B.chart_apart B.isFieldChart hO (fun s _ => h s)
        T).couponFigure := by
  rw [F.couponFigure_spliced h hP hO T]
  rcases hw with ⟨i, d, h1, h2⟩ | ⟨d, h1, h2⟩
  · exact Or.inl ⟨i, d, h1, h2.comp_left (fun y : X.carrier × ℝ => (P.toPart y.1, y.2))⟩
  · exact Or.inr ⟨none, d, h1, h2.comp_left (fun y : X.carrier × ℝ => (P.toPart y.1, y.2))⟩

include h in
/-- **A coupon of a spliced network** is the image of one outside the band or a coupon of a new
piece. -/
theorem couponFigure_pieces {w}
    (hw : w ∈ (F.splice.splicedNetwork hP B.chart_apart B.isFieldChart hO (fun s _ => h s)
      T).couponFigure) :
    (∃ w₀ ∈ B.outerCoupons,
        (((fun y : X.carrier × ℝ => (P.toPart y.1, y.2)) ∘ w₀.1, w₀.2) :
          (unitSquare → Y.carrier × ℝ) × Arrow C) = w) ∨
      ∃ n d, w.2 = (F.piece n).part.morph d ∧
        IsSameCoupon (fun q : unitSquare => ((F.piece n).part.plaque d q, (0 : ℝ))) w.1 := by
  rw [F.couponFigure_spliced h hP hO T] at hw
  have back : ∀ {p : unitSquare → X.carrier},
      IsSameCoupon (fun q => (P.toPart (p q), (0 : ℝ))) w.1 →
      ∃ w₁, IsSameCoupon (fun q => (p q, (0 : ℝ))) w₁ ∧
        (fun y : X.carrier × ℝ => (P.toPart y.1, y.2)) ∘ w₁ = w.1 := by
    rintro p ⟨ρ, hρ, hρ'⟩
    exact ⟨fun q => (p (ρ q), 0), ⟨ρ, fun _ => rfl, hρ'⟩, funext fun q => (hρ q).symm⟩
  rcases hw with ⟨i, d, h1, h2⟩ | ⟨n, d, h1, h2⟩
  · obtain ⟨w₁, hw₁, e⟩ := back h2
    exact Or.inl ⟨(w₁, w.2), Or.inl ⟨i, d, h1, hw₁⟩, Prod.ext e rfl⟩
  rcases n with _ | n
  · obtain ⟨w₁, hw₁, e⟩ := back (p := fun q : unitSquare => B.edge.piece.part.plaque d q) h2
    exact Or.inl ⟨(w₁, w.2), Or.inr ⟨d, h1, hw₁⟩, Prod.ext e rfl⟩
  · exact Or.inr ⟨n, d, h1, h2⟩

include h in
/-- So it is the image of one outside the band or lies in the slice off the image of the
outside. -/
theorem couponFigure_cases {w}
    (hw : w ∈ (F.splice.splicedNetwork hP B.chart_apart B.isFieldChart hO (fun s _ => h s)
      T).couponFigure) :
    (∃ w₀ ∈ B.outerCoupons,
        (((fun y : X.carrier × ℝ => (P.toPart y.1, y.2)) ∘ w₀.1, w₀.2) :
          (unitSquare → Y.carrier × ℝ) × Arrow C) = w) ∨
      ∀ q, (w.1 q).1 ∉ P.toPart.target ∧ (w.1 q).2 = 0 := by
  refine (F.couponFigure_pieces h hP hO T hw).imp_right fun ⟨n, d, _, h2⟩ q => ?_
  obtain ⟨q', hq'⟩ := h2.range_eq.subset (mem_range_self q)
  rw [← hq']
  exact ⟨(F.piece n).image_notMem_target (P.follows_mapCollar hc) (F.region_outside n)
    ((F.piece n).part.plaque_mem_image d q'.2), rfl⟩

end BandFill

end DefectTQFT.FRS

end
