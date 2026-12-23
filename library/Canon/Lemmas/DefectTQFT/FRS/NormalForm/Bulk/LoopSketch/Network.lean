/-
The loop part drawn in a frame.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.LoopSketch.Draw
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.LoopSketch.Part
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.Straight

/-!
# The network of a loop in a frame

The loop of the sketch, sheared and drawn in a frame at a bulk insertion, is a planar network of
vertices and edges.  Its points are the images of the places of the loop in the plane of the
sketch, read in the disc of the insertion.

## Main definitions

* `DefectTQFT.FRS.loopPlaces`: the places of the loop in the plane of the sketch.
* `DefectTQFT.FRS.BulkFrame.loopPoint`: where a place is drawn.
* `DefectTQFT.FRS.BulkFrame.loopNetwork`: the network.

## Main results

* `DefectTQFT.FRS.BulkFrame.loopNetwork_strand`, `DefectTQFT.FRS.BulkFrame.trace_loopNetwork`:
  its ribbons and points.
* `DefectTQFT.FRS.BulkFrame.isPlanarIn_loopNetwork`: planarity.
* `DefectTQFT.FRS.BulkFrame.rebend_mem_openRing`, `DefectTQFT.FRS.BulkFrame.coord_symm_polar`:
  rings and polar coordinates of the disc of the insertion.
-/

open CategoryTheory MonoidalCategory Set Real Metric Clasper
open RibbonGraphB (level unitSquare)
open scoped Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane)
open GraphSketch (planePoint)

/-- The places of the loop in the plane of the sketch. -/
def loopPlaces : Set (ℝ × ℝ) :=
  {p | ∃ r ∈ LoopRibbon.loop, p.2 ∈ Icc r.loopStart r.levels.2 ∧ p.1 = r.place p.2} ∪
    {p | ∃ c ∈ LoopCoupon.loop,
      p.1 ∈ Icc c.rect.1.1 c.rect.1.2 ∧ p.2 ∈ Icc c.rect.2.1 c.rect.2.2}

theorem loopBox_mem (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 5) (y : ℝ)
    (hy : y ∈ Icc (1 - 6 * chartEps) (19 / 4)) : (!₂[x, y] : Plane) ∈ loopBox := by
  have := chartEps_pos
  have := chartEps_le
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- The places of the loop are in the window. -/
theorem mem_loopBox_of_mem_loopPlaces {p : ℝ × ℝ} (hp : p ∈ loopPlaces) :
    (!₂[p.1, p.2] : Plane) ∈ loopBox := by
  rcases hp with ⟨r, hr, hy, hx⟩ | ⟨c, hc, hx, hy⟩
  · obtain ⟨h1, -, h2, h3⟩ := LoopRibbon.loopStart_spec hr
    have hm := r.place_bounds (y := p.2) ⟨h1.trans hy.1, hy.2⟩
    rw [hx]
    exact loopBox_mem _ ⟨hm.1.le, hm.2.le⟩ _ ⟨h2.trans hy.1, hy.2.trans h3⟩
  · obtain ⟨h1, h2, -⟩ := LoopCoupon.rect_mem_loop hc
    obtain ⟨b1, -, b2, -⟩ := c.rect_bounds
    exact loopBox_mem _ ⟨b1.le.trans hx.1, hx.2.trans b2.le⟩ _ ⟨h1.trans hy.1, hy.2.trans h2⟩

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {b : X.Bulk}

namespace BulkFrame

variable (F : BulkFrame X b)

omit [RightRigidCategory C] in
/-- The coordinates in the disc of a point of the frame. -/
theorem coord_rebend {w : ℝ × ℝ} (h : w.1 ^ 2 + w.2 ^ 2 ≤ 576 / 25) :
    F (rebend w) ∈ F.insertionDisc.carrier ∧
      F.insertionDisc.coord (F (rebend w)) = !₂[w.1 + 6, w.2] := by
  have hd : discSq (rebend w) = w.1 ^ 2 + w.2 ^ 2 := by simp [discSq, rebend]
  obtain ⟨-, -, hcar, -, hco⟩ := F.insertionDisc_spec
  refine ⟨hcar.symm ▸ ⟨rebend w, hd.trans_le h, rfl⟩, ?_⟩
  rw [hco _ (by rw [hd]; linarith)]
  simp [insertionPoint, rebend]

omit [RightRigidCategory C] in
/-- The distance from the centre of a point with given coordinates. -/
theorem dist_coord_rebend {w : ℝ × ℝ} (h : w.1 ^ 2 + w.2 ^ 2 ≤ 576 / 25) :
    dist (F.insertionDisc.coord (F (rebend w))) F.insertionDisc.centre =
      √(w.1 ^ 2 + w.2 ^ 2) := by
  rw [(F.coord_rebend h).2, F.insertionDisc_spec.1, dist_eq_norm, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, discCentre]

omit [RightRigidCategory C] in
/-- **The rings of the disc** in the coordinates of the frame. -/
theorem rebend_mem_openRing {w : ℝ × ℝ} (hw : rebend w ∈ F.dom) {a c : ℝ} (ha : 0 ≤ a)
    (hac : a < c) (hc : c ≤ 24 / 5) :
    F (rebend w) ∈ F.insertionDisc.openRing a c ↔
      w.1 ^ 2 + w.2 ^ 2 ∈ Ioo (a ^ 2) (c ^ 2) := by
  have hd : discSq (rebend w) = w.1 ^ 2 + w.2 ^ 2 := by simp [discSq, rebend]
  by_cases h : w.1 ^ 2 + w.2 ^ 2 ≤ 576 / 25
  · refine ⟨fun hx => ?_, fun hx => ⟨(F.coord_rebend h).1.1, ?_⟩⟩
    · have h1 : dist (F.insertionDisc.coord (F (rebend w))) F.insertionDisc.centre ∈ Ioo a c := hx.2
      rw [F.dist_coord_rebend h] at h1
      exact ⟨(Real.lt_sqrt ha).1 h1.1, (Real.sqrt_lt' (by linarith)).1 h1.2⟩
    · show dist _ _ ∈ Ioo a c
      rw [F.dist_coord_rebend h]
      exact ⟨(Real.lt_sqrt ha).2 hx.1, (Real.sqrt_lt' (by linarith)).2 hx.2⟩
  · refine iff_of_false (fun hx => h ?_) fun hx => h ?_
    · have h2 : dist (F.insertionDisc.coord (F (rebend w))) F.insertionDisc.centre ≤
          F.insertionDisc.radius := by
        rw [F.insertionDisc_spec.2.1]
        exact hx.2.2.le.trans hc
      rw [← hd]
      exact (F.mem_insertionDisc hw).1.1 ⟨hx.1, mem_closedBall.2 h2⟩
    · nlinarith [hx.2]

omit [RightRigidCategory C] in
/-- **Polar coordinates** in the frame. -/
theorem coord_symm_polar {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) (24 / 5)) (α : ℝ) :
    F.insertionDisc.coord.symm (Net.polar F.insertionDisc.centre ρ α) =
      F (rebend (ρ * cos α, ρ * sin α)) := by
  have hq : discSq (rebend (ρ * cos α, ρ * sin α)) ≤ 576 / 25 := by
    have e : discSq (rebend (ρ * cos α, ρ * sin α)) = ρ ^ 2 := by
      simp [discSq, rebend]
      nlinarith [sin_sq_add_cos_sq α]
    rw [e]
    nlinarith [hρ.1, hρ.2]
  rw [← F.coord_symm_insertionDisc hq, F.insertionDisc_spec.1]
  congr 1
  ext i
  fin_cases i <;> simp [Net.polar, insertionPoint, rebend, discCentre]
  ring

/-- Where a place of the loop is drawn. -/
def loopPoint (φ : SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (p : ℝ × ℝ) : X.carrier :=
  F (rebend (φ.toFun 1 (unbend (warp p))))

variable {φ : SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)} (hφ : IsLoopShear φ) {U V : C}
  (f : (U ⊗ A) ⊗ V ⟶ A)

omit [RightRigidCategory C] in
/-- The shear keeps the domain of the frame. -/
theorem shear_mem_dom (hφ : IsLoopShear φ) {q : ℝ × ℝ} (hq : q ∈ F.dom) :
    rebend (φ.toFun 1 (unbend q)) ∈ F.dom := by
  obtain ⟨ψ, -, hψ⟩ := F.exists_loopShear_push φ hφ.support
  exact (hψ 1 q hq).1

omit [RightRigidCategory C] in
/-- The places of the loop are drawn in the frame. -/
theorem loopPoint_mem_dom (hφ : IsLoopShear φ) {p : ℝ × ℝ} (hp : p ∈ loopPlaces) :
    rebend (φ.toFun 1 (unbend (warp p))) ∈ F.dom := by
  have h := F.loopPlane_mem_dom (φ := φ) (fun q hq => F.shear_mem_dom hφ hq)
    (mem_loopBox_of_mem_loopPlaces hp)
  simpa [loopPlane, planePair_apply] using h

omit [RightRigidCategory C] in
/-- Distinct places are drawn at distinct points. -/
theorem injOn_loopPoint (hφ : IsLoopShear φ) : InjOn (F.loopPoint φ) loopPlaces := by
  intro p hp p' hp' e
  have h := congrArg unbend (F.injOn (F.loopPoint_mem_dom hφ hp) (F.loopPoint_mem_dom hφ hp') e)
  simp only [unbend_rebend] at h
  have h' := congrArg rebend ((φ.diffeo 1).injective h)
  rw [rebend_unbend, rebend_unbend] at h'
  exact warp_injective h'

omit [RightRigidCategory C] in
theorem loopDrawing_planePoint (x y : ℝ) :
    F.loopDrawing φ (planePoint (-1) 6 (loopPlace x) y) = F.loopPoint φ (x, y) := by
  rw [planePoint_loopPlace]
  simp [loopDrawing, loopPoint, loopPlane, planePair_apply]

/-- **The network of the loop.** -/
def loopNetwork : Network X :=
  (loopPart A f).drawnNetwork (loopKind A X) (-1) (by norm_num : (0 : ℝ) < 6)
    (F.isDrawingMap_loopDrawing (fun _ hq => F.shear_mem_dom hφ hq) hφ.fst hφ.deriv_pos)
    (fun _ hz _ _ hab =>
      F.isPositivePair_loopDrawing (fun _ hq => F.shear_mem_dom hφ hq) hφ.fst hφ.deriv_pos hz hab)
    (F.mapsTo_loopDrawing fun _ hq => F.shear_mem_dom hφ hq)
    (loopPart_mem A f loopBox_mem).1 (loopPart_mem A f loopBox_mem).2

/-- **The ribbons**, in the slice, framed upwards and coloured by the algebra. -/
theorem loopNetwork_strand (i : Fin (F.loopNetwork hφ f).graph.ribbons) :
    ∃ r ∈ LoopRibbon.loop, (F.loopNetwork hφ f).strand i = (fun s =>
        (F.loopPoint φ (r.place (r.loopStart + s * (r.levels.2 - r.loopStart)),
          r.loopStart + s * (r.levels.2 - r.loopStart)), (0 : ℝ))) ∧
      (F.loopNetwork hφ f).framing i = (fun _ => (0, 1)) ∧
      (F.loopNetwork hφ f).colouring.ribbon i = A := by
  obtain ⟨⟨r, hr⟩, rfl⟩ := (loopPart A f).exists_ribbonIndex _ _ _ _ _ _ _ _ i
  obtain ⟨h1, h2, h3⟩ := (loopPart A f).drawnNetwork_ribbon (loopKind A X) (-1)
    (by norm_num : (0 : ℝ) < 6) (F.isDrawingMap_loopDrawing (fun _ hq => F.shear_mem_dom hφ hq)
      hφ.fst hφ.deriv_pos) (fun _ hz _ _ hab =>
      F.isPositivePair_loopDrawing (fun _ hq => F.shear_mem_dom hφ hq) hφ.fst hφ.deriv_pos hz hab)
    (F.mapsTo_loopDrawing fun _ hq => F.shear_mem_dom hφ hq)
    (loopPart_mem A f loopBox_mem).1 (loopPart_mem A f loopBox_mem).2 ⟨r, hr⟩
  refine ⟨r, hr, h1.trans (funext fun s => ?_), h2, h3.trans (loopPart_colour A f hr)⟩
  rw [← F.loopDrawing_planePoint]
  rfl

/-- **The points.** -/
theorem trace_loopNetwork :
    (F.loopNetwork hφ f).trace = F.loopPoint φ '' loopPlaces := by
  refine ((loopPart A f).trace_drawnNetwork _ _ _ _ _ _ _ _).trans ?_
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    rcases hz with hz | hz
    · obtain ⟨⟨c, hc⟩, q, hq, rfl⟩ := mem_iUnion.1 hz
      obtain ⟨hp, hy⟩ := GraphSketch.PlaneSelection.rect_mem (S := loopSketch A f) c hq
      obtain ⟨x, hx⟩ := exists_loopPlace
        (p := (loopSketch A f).left c + q.1 * ((loopSketch A f).right c - (loopSketch A f).left c))
      refine ⟨(x, (loopSketch A f).bot c + q.2 * ((loopSketch A f).top c - (loopSketch A f).bot c)),
        Or.inr ⟨c, hc, ⟨loopPlace_le.1 (hx ▸ hp.1), loopPlace_le.1 (hx ▸ hp.2)⟩, hy⟩, ?_⟩
      rw [← F.loopDrawing_planePoint, ← hx]
      exact congrArg _
        (GraphSketch.PlaneSelection.affineSquare_rect (S := loopSketch A f) _ _ _ _).symm
    · obtain ⟨⟨r, hr⟩, s, hs, rfl⟩ := mem_iUnion.1 hz
      refine ⟨(r.place ((loopPart A f).height r s), (loopPart A f).height r s),
        Or.inl ⟨r, hr, (loopPart A f).height_mem hr hs, rfl⟩, ?_⟩
      rw [← F.loopDrawing_planePoint]
      rfl
  · rintro _ ⟨⟨x, y⟩, hp, rfl⟩
    rw [← F.loopDrawing_planePoint]
    refine mem_image_of_mem _ ?_
    rcases hp with ⟨r, hr, hy, hx⟩ | ⟨c, hc, hx, hy⟩
    · obtain ⟨-, hlt, -⟩ := LoopRibbon.loopStart_spec hr
      dsimp only at hx hy
      refine Or.inr (mem_iUnion.2 ⟨⟨r, hr⟩, (y - r.loopStart) / (r.levels.2 - r.loopStart),
        ⟨div_nonneg (by linarith [hy.1]) (by linarith), ?_⟩, ?_⟩)
      · rw [div_le_one (by linarith)]
        linarith [hy.2]
      · show planePoint (-1) 6 (loopPlace (r.place _)) _ = _
        have e : (loopPart A f).height r ((y - r.loopStart) / (r.levels.2 - r.loopStart)) = y := by
          show r.loopStart + _ * (r.levels.2 - r.loopStart) = y
          rw [div_mul_cancel₀ _ (by linarith : r.levels.2 - r.loopStart ≠ 0)]
          ring
        rw [e, hx]
    · have hl := sub_pos.2 ((loopSketch A f).left_lt_right c)
      have ht := sub_pos.2 ((loopSketch A f).bot_lt_top c)
      refine Or.inl (mem_iUnion.2 ⟨⟨c, hc⟩,
        ((loopPlace x - (loopSketch A f).left c) /
            ((loopSketch A f).right c - (loopSketch A f).left c),
          (y - (loopSketch A f).bot c) / ((loopSketch A f).top c - (loopSketch A f).bot c)), ?_,
            ?_⟩)
      · exact ⟨⟨div_nonneg (sub_nonneg.2 (loopPlace_le.2 hx.1)) hl.le,
          (div_le_one hl).2 (sub_le_sub_right (loopPlace_le.2 hx.2) _)⟩,
          div_nonneg (sub_nonneg.2 hy.1) ht.le, (div_le_one ht).2 (sub_le_sub_right hy.2 _)⟩
      · refine (GraphSketch.PlaneSelection.affineSquare_rect (S := loopSketch A f) _ _ _ _).trans ?_
        dsimp only
        rw [div_mul_cancel₀ _ hl.ne', div_mul_cancel₀ _ ht.ne', add_sub_cancel, add_sub_cancel]

/-- **The loop is planar** over every set which holds the coupons meeting it. -/
theorem isPlanarIn_loopNetwork {S : Set X.carrier}
    (hS : ∀ c ∈ LoopCoupon.loop, ∀ p : ℝ × ℝ, p.1 ∈ Icc c.rect.1.1 c.rect.1.2 →
      p.2 ∈ Icc c.rect.2.1 c.rect.2.2 → F.loopPoint φ p ∈ S) :
    (F.loopNetwork hφ f).IsPlanarIn S := by
  refine ⟨fun i q hq _ => ?_, fun i q hq _ => ?_, fun i s hs _ => ?_, fun i s hs _ => ?_,
    fun i s hs _ => ?_⟩
  · obtain ⟨⟨c, hc⟩, rfl⟩ := (loopPart A f).exists_couponIndex _ _ _ _ _ _ _ _ i
    rintro _ ⟨q', hq', rfl⟩
    unfold loopNetwork
    erw [((loopPart A f).drawnNetwork_coupon _ _ _ _ _ _ _ _ ⟨c, hc⟩).1]
    obtain ⟨hp, hy⟩ := GraphSketch.PlaneSelection.rect_mem (S := loopSketch A f) c hq'
    obtain ⟨x, hx⟩ := exists_loopPlace
      (p := (loopSketch A f).left c + q'.1 * ((loopSketch A f).right c - (loopSketch A f).left c))
    rw [hx] at hp
    dsimp only
    rw [hx, F.loopDrawing_planePoint]
    exact hS c hc _ ⟨loopPlace_le.1 hp.1, loopPlace_le.1 hp.2⟩ hy
  · exact isFanOrEdge_loopPart A f _ _ _ loopBox_mem i
  all_goals obtain ⟨r, -, h1, h2, h3⟩ := F.loopNetwork_strand hφ f i
  · rw [h1]
  · rw [h2]
  · exact h3

end BulkFrame

end DefectTQFT.FRS

end
