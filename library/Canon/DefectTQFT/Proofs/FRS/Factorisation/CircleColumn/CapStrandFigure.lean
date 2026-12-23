/-
The ribbons in the caps of a network spliced from the figures in the caps.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BandFigures
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleColumn.CapColumns
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleColumn.CouponSides
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapFill

/-!
# The ribbons in the caps

In each cap a network spliced from the figures in the caps has the four segments of the loop, the
link, the line to the band and the two columns.  Its other ribbons lie over the outside, off the
band which the tube lies over.

Everything here is a helper for the factorisation of the correlators.

## Main definitions

* `DefectTQFT.FRS.BandFill.capRibbons`: the ribbons in a cap.

## Main results

* `DefectTQFT.FRS.BandFill.IsCap.strandFigure_inside`: the other ribbons are off the band.
* `DefectTQFT.FRS.BandFill.IsCap.capRibbons_subset`: the ribbons in the caps are in the network.
-/

open CategoryTheory MonoidalCategory MonObj RibbonGraphB Set Filter Real
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

namespace LocalPart

variable {n : ℕ} {pt : Fin n → X.carrier} {vec : Fin n → EuclideanSpace ℝ (Fin 2)}
  {out : Fin n → Bool} {col : Fin n → C} {L : LocalPart X n pt vec out col}

omit [RightRigidCategory C] in
/-- A vertical ribbon has the colour of its side of the insertion. -/
theorem IsVertical.colour_eq {p : X.Bulk} {above : Bool} {r : L.Inner}
    (hr : L.IsVertical p above r) (hL : L.HasShapes) :
    L.colour r = if above then X.bulkLeft p else X.bulkRight p := by
  obtain ⟨d, hd, hget⟩ := hr
  have h := congrArg (fun xs : List C => xs[if above then 0 else 2]?) (hL d).1
  rw [List.getElem?_map, hget, hd] at h
  cases above <;> simpa [CouponKind.bottom] using h

end LocalPart

variable {f : ℝ × ℝ × ℝ → X.carrier} {ε : ℝ} {hf : IsCircleCollar X f ε} {D : Double X}
  {i j i' j' : C} {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'}

namespace BandLayout

variable (B : BandLayout hf D)

/-- The old curves avoid the free band. -/
theorem curve_notMem_band {g : ∀ s, (B.layout.piece s).part.Inner → ℝ → X.carrier × ℝ}
    {ν : ∀ s, (B.layout.piece s).part.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    (h : ∀ s, (B.layout.piece s).part.IsDrawn D B.chart B.domain (g s) (ν s))
    (i₀ : B.layout.Site) (ρ : (B.layout.piece i₀).part.Inner) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (g i₀ ρ t).1 ∉ bandSet f B.width (13 / 16) := by
  by_cases hv : ∃ p above, (B.layout.piece i₀).part.IsVertical p above ρ
  · obtain ⟨p, above, hp⟩ := hv
    exact disjoint_left.1 (B.chart_free p) (((h i₀).column p above ρ hp).2.2.1 t ht)
  · simp only [not_exists] at hv
    rw [(h i₀).planar ρ hv]
    exact B.image_notMem_band i₀ ((B.layout.piece i₀).part.core_mem_image ρ ht)

end BandLayout

namespace BandFill

variable {B : BandLayout hf D} {Y : CircleCut X f ε i j i' j' φ φ'}
  {hc : range B.collar.map ⊆ (B.cutPart Y).toPart.source} (F : BandFill B (B.cutPart Y) hc)

omit [RightRigidCategory C] in
/-- The moved collar leaves the points off the image of the outside. -/
theorem push_eq_self_of_notMem_target {y : Y.sheet.carrier}
    (hy : y ∉ (B.cutPart Y).toPart.target) :
    ((B.cutPart Y).mapCollar B.collar hc).push y = y :=
  Manifold.collarTwist_of_notMem_range (fun ⟨p, hp⟩ => hy
    (hp ▸ (B.cutPart Y).toPart.map_source (hc (mem_range_self p)))) _

omit [RightRigidCategory C] in
/-- The segment below the edge is over the outside, off the band which the tube lies over. -/
theorem lineSeg_none_outside {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ x, B.pushedArc x ∈ B.outside ∧
      ((B.cutPart Y).mapCollar B.collar hc).push (F.lineSeg none t) =
        (B.cutPart Y).toPart (B.pushedArc x) ∧
      B.pushedArc x ∉ bandSet f B.width (9 / 25) := by
  set x := between (F.lineStart none) (B.lineStop none) t
  have hx : x ∈ B.lineHeights none := by
    have hlt := F.lineSign_mul_pos none
    rw [BandLayout.lineSign, _root_.one_mul] at hlt
    rcases mem_uIcc.1 (between_mem_uIcc (lo := F.lineStart none) (hi := B.lineStop none) ht) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [⟨h1, h2⟩, absurd (h1.trans h2) (by linarith)]
  refine ⟨x, B.pushedArc_mem_outside hx,
    F.push_line_eq (b := lineSide none) (B.abs_of_mem_lineHeights hx).1, fun hb => ?_⟩
  have hmono : bandSet f B.width (9 / 25) ⊆ bandSet f B.width (13 / 16) :=
    image_mono fun p hp => ⟨hp.1, hp.2.trans (by norm_num)⟩
  have e : B.collar.push (B.arc x) = B.arc x := B.push_eq_self_of_mem_band (hmono hb)
  rw [BandLayout.pushedArc, e] at hb
  obtain ⟨q, hq, eq'⟩ := hb
  obtain ⟨e₂, -⟩ := B.eq_of_bandMap_eq (q' := (crossingAngle x, x))
    (hq.2.trans (by norm_num)) (B.abs_of_mem_lineHeights hx).2.2 eq'
  have h2 := (abs_le.1 hq.2).1
  rw [e₂] at h2
  have h3 : x ≤ -1 / 2 - B.edge.piece.a 1 := hx.2
  linarith [(edge_a_mem (B := B) 1).1]

/-- The colour of a column: that of its side of the insertion at the pole. -/
def columnColour (Y : CircleCut X f ε i j i' j' φ φ') (c above : Bool) : C :=
  if above then Y.sheet.bulkLeft (Y.bulkEquiv (Sum.inr c))
  else Y.sheet.bulkRight (Y.bulkEquiv (Sum.inr c))

/-- The ribbons in the cap `c`: the segments of the loop, the link, the line to the band and the
columns. -/
def capRibbons (D' : Double Y.sheet) (l s₀ : ℝ) (c : Bool) :
    Set (Σ y : Y.sheet.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) y ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) y × C) :=
  {y | (∃ σ, y ∈ ribbonPoints D'.height
      (fun u => (Y.capFrame l c (CapPiece.loop (CapPiece.segTime false σ u)), (0 : ℝ)))
      (fun _ => (0, 1)) A) ∨
    y ∈ ribbonPoints D'.height
      (fun u => (Y.capFrame l c (CapPiece.loop (CapPiece.linkTime u)), (0 : ℝ)))
      (fun _ => (0, 1)) A ∨
    y ∈ ribbonPoints D'.height
      (fun u => (((B.cutPart Y).mapCollar B.collar hc).push (F.lineSeg (some (!c)) u), (0 : ℝ)))
      (fun _ => (0, 1)) A ∨
    ∃ above, y ∈ ribbonPoints D'.height
      (CircleColumn.columnLift D'.height (Y.capFrame l c ∘ CapPiece.fieldMap) above s₀)
      (CircleColumn.columnLiftFraming D'.height (Y.capFrame l c ∘ CapPiece.fieldMap) l above s₀)
      (columnColour Y c above)}

namespace IsCap

variable {F} {l : ℝ} {n : F.Inner ≃ Bool × Fin 4} (hF : F.IsCap l n) {m : F.Inner}

include hF

omit [RightRigidCategory C] in
/-- The insertions of a piece at the bottom are the one of its cap. -/
theorem eq_pole_of_kind {p : Y.sheet.Bulk} {d : (F.piece m).part.Coupon}
    (hd : (F.piece m).part.kind d = .bulkField p) :
    (n m).2 = 0 ∧ p = Y.bulkEquiv (Sum.inr (n m).1) := by
  have hp := (F.piece m).bulk_at p d (Or.inl hd)
  rw [hF.marks_eq] at hp
  split_ifs at hp with h0
  · exact ⟨h0, hp⟩
  · exact hp.elim

omit [RightRigidCategory C] in
/-- The legs of the field at the bottom are inner ribbons. -/
theorem exists_field_leg (h0 : (n m).2 = 0) (t : Fin 3) :
    ∃ d r, (F.piece m).part.kind d = .bulkField (Y.bulkEquiv (Sum.inr (n m).1)) ∧
      ((F.piece m).part.legs d false)[(t : ℕ)]? = some (.inl r) := by
  obtain ⟨d, hd, -⟩ := (F.piece m).bulkField (Y.bulkEquiv (Sum.inr (n m).1))
    (by rw [hF.marks_eq, if_pos h0]; rfl)
  have hlen : ((F.piece m).part.legs d false).length = 3 := by
    have h := congrArg List.length ((F.piece m).shapes d).1
    rw [List.length_map, hd] at h
    simpa [CouponKind.bottom] using h
  have ht : (t : ℕ) < ((F.piece m).part.legs d false).length := by rw [hlen]; exact t.2
  rcases hx : ((F.piece m).part.legs d false)[(t : ℕ)] with r | slot
  · exact ⟨d, r, hd, by rw [List.getElem?_eq_getElem ht, hx]⟩
  · have hmem := List.getElem_mem ht
    rw [hx] at hmem
    have h := (F.piece m).part.legs_out d false slot hmem
    rw [hF.out_eq, h0] at h
    simp at h

omit [RightRigidCategory C] in
/-- The places of the figures in the caps are inside the sheet. -/
theorem point_mem_interior (hl : 0 < l) (hl' : l ≤ 1 / 32) :
    F.point m ∈ (𝓡∂ 2).interior Y.sheet.carrier := by
  rw [hF.point_eq]
  refine Y.capFrame_mem_interior hf.width.1 hl hl' ?_
  rw [← CapPiece.loop_vertexAngle]
  exact CapPiece.loop_mem_box _

omit [RightRigidCategory C] in
/-- There are no legs of boundary fields. -/
theorem not_isLeg (hl : 0 < l) (hl' : l ≤ 1 / 32) (b : Y.sheet.Bdry)
    (r : (F.piece m).part.Inner) : ¬ (F.piece m).part.IsLeg b r := by
  rintro ⟨d, hd, -⟩
  refine disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary
    (hF.point_mem_interior (m := m) hl hl') ?_
  rw [← (F.piece m).boundaryField_at b d hd]
  exact Y.sheet.bdryPt_boundary b

omit [RightRigidCategory C] in
/-- A ribbon which is not vertical has the colour of the algebra. -/
theorem colour_eq_of_not_isVertical (hl : 0 < l) (hl' : l ≤ 1 / 32) {r : (F.piece m).part.Inner}
    (hv : ∀ p above, ¬ (F.piece m).part.IsVertical p above r) :
    (F.piece m).part.colour r = A := by
  have hfree := ((F.piece m).free r false).not.2 fun ⟨_, h⟩ => h.elim
    (fun ⟨p, above, h⟩ => hv p above h) fun ⟨b, h⟩ => hF.not_isLeg hl hl' b r h
  simp only [Bool.not_false, not_forall, not_not] at hfree
  obtain ⟨d, hd⟩ := hfree
  obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 hd
  obtain ⟨p, hk, rfl, -⟩ := (F.piece m).top_inner d t r ht
  have h := congrArg (fun xs : List C => xs[0]?) ((F.piece m).shapes d).2.1
  rw [List.getElem?_map, ht, hk] at h
  simpa [CouponKind.top] using h

variable {g : ∀ s, (B.layout.piece s).part.Inner → ℝ → X.carrier × ℝ}
  {ν : ∀ s, (B.layout.piece s).part.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
  (h : ∀ s, (B.layout.piece s).part.IsDrawn D B.chart B.domain (g s) (ν s)) {D' : Double Y.sheet}
  (hP : (Y.sheetPart hf).toSheetPatch.Matches D D') (T : F.splice.NewDrawing D')
  (hl : 0 < l) (hl' : l ≤ 1 / 32) {s₀ : ℝ}
  (hcols : ∀ m, (n m).2 = 0 → ∀ above r₀,
    (F.piece m).part.IsVertical (Y.bulkEquiv (Sum.inr (n m).1)) above r₀ →
    T.curve (some m) r₀ = CircleColumn.columnLift D'.height
        (Y.capFrame l (n m).1 ∘ CapPiece.fieldMap) above s₀ ∧
      T.framing (some m) r₀ = CircleColumn.columnLiftFraming D'.height
        (Y.capFrame l (n m).1 ∘ CapPiece.fieldMap) l above s₀)

include hl hl' hcols

/-- **The ribbons in the caps are in the spliced network.** -/
theorem capRibbons_subset (c : Bool) :
    F.capRibbons D' l s₀ c ⊆ (F.splice.splicedNetwork
      ((Y.sheetPart hf).matches_restrict _ _ _ _ hP) B.chart_apart B.isFieldChart
      (B.chart_mapsTo_cutPart Y) (fun s _ => h s) T).strandFigure D'.height := by
  obtain ⟨m, hm⟩ := n.surjective (c, 0)
  have h0 : (n m).2 = 0 := by rw [hm]
  have hb : (n m).1 = c := by rw [hm]
  rw [F.strandFigure_spliced h _ (B.chart_mapsTo_cutPart Y) T]
  rintro y (⟨σ, hy⟩ | hy | hy | ⟨above, hy⟩)
  · obtain ⟨G, hG⟩ := hF.exists_segments
    refine Or.inr (Or.inr (mem_iUnion.2 ⟨.inl (G.symm (c, σ)), ?_⟩))
    rw [F.segColour_curve]
    have heq : EqOn
        (fun u => (((B.cutPart Y).mapCollar B.collar hc).push
          (F.newCurve (.inl (G.symm (c, σ))) u), (0 : ℝ)))
        (fun u => (Y.capFrame l c (CapPiece.loop (CapPiece.segTime false σ u)), (0 : ℝ)))
        (Icc 0 1) := fun u hu => Prod.ext (by
      show ((B.cutPart Y).mapCollar B.collar hc).push (F.curve (G.symm (c, σ)) u) = _
      rw [push_eq_self_of_notMem_target (F.curve_mem _ u hu).2.2.2, hG, G.apply_symm_apply]
      rfl) rfl
    exact (ribbonPoints_congr heq _ _).symm.subset hy
  · obtain ⟨d, r, hd, hr⟩ := hF.exists_field_leg h0 1
    have hv : ∀ p above, ¬ (F.piece m).part.IsVertical p above r := by
      rintro p above ⟨d', hd', hr'⟩
      obtain rfl := (F.piece m).part.legs_unique d d' false _ (List.mem_of_getElem? hr)
        (List.mem_of_getElem? hr')
      obtain ⟨h₁, e₁⟩ := List.getElem?_eq_some_iff.1 hr
      obtain ⟨h₂, e₂⟩ := List.getElem?_eq_some_iff.1 hr'
      have e := ((F.piece m).part.legs_nodup d false).getElem_inj_iff.1 (e₁.trans e₂.symm)
      cases above <;> simp at e
    refine Or.inl (Or.inr (mem_iUnion₂.2 ⟨some m, r, ?_⟩))
    rw [(T.drawn (some m)).planar r hv,
      (T.drawn (some m)).straight r hv fun b hb => absurd hb (hF.not_isLeg hl hl' b r),
      show (F.newPiece (some m)).part.colour r = A from hF.colour_eq_of_not_isVertical hl hl' hv]
    have heq : EqOn (fun u => ((F.piece m).part.core r u, (0 : ℝ)))
        (fun u => (Y.capFrame l c (CapPiece.loop (CapPiece.linkTime u)), (0 : ℝ))) (Icc 0 1) :=
      fun u hu => Prod.ext ((hF.core_link m h0 r hv hu).trans (by rw [hb])) rfl
    exact (ribbonPoints_congr heq _ _).symm.subset hy
  · refine Or.inr (Or.inr (mem_iUnion.2 ⟨.inr (some (!c)), ?_⟩))
    rw [F.segColour_line]
    exact hy
  · obtain ⟨d, r, hd, hr⟩ := hF.exists_field_leg h0 (if above then 0 else 2)
    have hv : (F.piece m).part.IsVertical (Y.bulkEquiv (Sum.inr (n m).1)) above r :=
      ⟨d, hd, by cases above <;> exact hr⟩
    refine Or.inl (Or.inr (mem_iUnion₂.2 ⟨some m, r, ?_⟩))
    obtain ⟨e₁, e₂⟩ := hcols m h0 above r hv
    rw [e₁, e₂, show (F.newPiece (some m)).part.colour r = columnColour Y (n m).1 above from
      hv.colour_eq (F.piece m).shapes, hb]
    exact hy

/-- **A ribbon of a new piece** is a column or the link of its cap. -/
theorem newPiece_ribbon {r : (F.piece m).part.Inner} {y}
    (hy : y ∈ ribbonPoints D'.height (T.curve (some m) r) (T.framing (some m) r)
      ((F.piece m).part.colour r)) : y ∈ F.capRibbons D' l s₀ (n m).1 := by
  by_cases h0 : (n m).2 = 0
  swap
  · exact (hF.isEmpty_inner m h0).elim r
  by_cases hv : ∃ p above, (F.piece m).part.IsVertical p above r
  · obtain ⟨p, above, hv⟩ := hv
    obtain ⟨d, hd, -⟩ := id hv
    obtain ⟨-, rfl⟩ := hF.eq_pole_of_kind hd
    obtain ⟨e₁, e₂⟩ := hcols m h0 above r hv
    rw [e₁, e₂, hv.colour_eq (F.piece m).shapes] at hy
    exact Or.inr (Or.inr (Or.inr ⟨above, hy⟩))
  · simp only [not_exists] at hv
    rw [(T.drawn (some m)).planar r hv,
      (T.drawn (some m)).straight r hv fun b hb => absurd hb (hF.not_isLeg hl hl' b r),
      hF.colour_eq_of_not_isVertical hl hl' hv] at hy
    have heq : EqOn (fun u => ((F.piece m).part.core r u, (0 : ℝ)))
        (fun u => (Y.capFrame l (n m).1 (CapPiece.loop (CapPiece.linkTime u)), (0 : ℝ)))
        (Icc 0 1) :=
      fun u hu => Prod.ext (hF.core_link m h0 r hv hu) rfl
    exact Or.inr (Or.inl ((ribbonPoints_congr heq _ _).subset hy))

/-- **A ribbon of the spliced network** is in a cap or over the outside, off the band which the
tube lies over. -/
theorem strandFigure_inside {y}
    (hy : y ∈ (F.splice.splicedNetwork ((Y.sheetPart hf).matches_restrict _ _ _ _ hP)
      B.chart_apart B.isFieldChart (B.chart_mapsTo_cutPart Y) (fun s _ => h s) T).strandFigure
        D'.height) :
    (∃ c, y ∈ F.capRibbons D' l s₀ c) ∨
      ∃ a : X.carrier × ℝ, a.1 ∈ B.outside ∧ a.1 ∉ bandSet f B.width (9 / 25) ∧
        a.2 ^ 2 ≤ D.height a.1 ∧ y.1 = ((B.cutPart Y).toPart a.1, a.2) := by
  have hmono : bandSet f B.width (9 / 25) ⊆ bandSet f B.width (13 / 16) :=
    image_mono fun p hp => ⟨hp.1, hp.2.trans (by norm_num)⟩
  rw [F.strandFigure_spliced h _ (B.chart_mapsTo_cutPart Y) T] at hy
  rcases hy with ((hy | hy) | (hy | hy))
  · obtain ⟨i₀, ρ, _, ⟨t, ht, hin, a, -, b, -, e, rfl⟩, rfl⟩ := mem_iUnion₂.1 hy
    exact Or.inr ⟨g i₀ ρ t, B.curve_mem_outside g ν h i₀ ρ ht,
      fun hb => B.curve_notMem_band h i₀ ρ ht (hmono hb), hin.le, rfl⟩
  · obtain ⟨m, r, hy⟩ := mem_iUnion₂.1 hy
    rcases m with _ | m
    · rw [(F.edge_drawn T r).1] at hy
      obtain ⟨t, ht, -, a, -, b, -, e, rfl⟩ := hy
      have hcore := B.edge.piece.part.core_mem_image r ht
      exact Or.inr ⟨(B.edge.piece.part.core r t, 0), B.edge_image_subset_outside hcore,
        B.edge_image_notMem_bandSet hcore,
        by rw [zero_pow two_ne_zero]; exact D.isBoundaryDefining.nonneg _, rfl⟩
    exact Or.inl ⟨_, hF.newPiece_ribbon T hl hl' hcols hy⟩
  · obtain ⟨σ, _, ⟨t, ht, hin, a, -, b, -, e, rfl⟩, rfl⟩ := mem_iUnion.1 hy
    refine Or.inr ⟨(B.collar.push (B.layout.curve σ.1 t), 0),
      B.push_mem_outside_iff.2 (B.kept_subset σ.2 ht), fun hb => ?_, hin.le, rfl⟩
    exact B.curve_notMem σ.2 ht (B.push_eq_self_of_mem_band (hmono hb) ▸ hmono hb)
  · obtain ⟨τ₀, hy⟩ := mem_iUnion.1 hy
    rcases τ₀ with σ | o
    · obtain ⟨G, hG⟩ := hF.exists_segments
      rw [F.segColour_curve] at hy
      have heq : EqOn
          (fun u => (((B.cutPart Y).mapCollar B.collar hc).push (F.newCurve (.inl σ) u), (0 : ℝ)))
          (fun u => (Y.capFrame l (G σ).1 (CapPiece.loop (CapPiece.segTime false (G σ).2 u)),
            (0 : ℝ))) (Icc 0 1) := fun u hu => Prod.ext (by
        show ((B.cutPart Y).mapCollar B.collar hc).push (F.curve σ u) = _
        rw [push_eq_self_of_notMem_target (F.curve_mem _ u hu).2.2.2, hG]
        rfl) rfl
      exact Or.inl ⟨(G σ).1, Or.inl ⟨(G σ).2, (ribbonPoints_congr heq _ _).subset hy⟩⟩
    rw [F.segColour_line] at hy
    rcases o with _ | b
    swap
    · exact Or.inl ⟨!b, Or.inr (Or.inr (Or.inl (by rw [Bool.not_not]; exact hy)))⟩
    obtain ⟨t, ht, -, a, -, b, -, e, rfl⟩ := hy
    obtain ⟨x, hx, e₁, hband⟩ := F.lineSeg_none_outside ht
    exact Or.inr ⟨(B.pushedArc x, 0), hx, hband,
      by rw [zero_pow two_ne_zero]; exact D.isBoundaryDefining.nonneg _, Prod.ext e₁ rfl⟩

end IsCap

end BandFill

end DefectTQFT.FRS

end
