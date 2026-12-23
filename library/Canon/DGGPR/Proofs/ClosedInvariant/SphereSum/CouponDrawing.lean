/-
A flat coupon with straight legs drawn in the cube.
-/
import Canon.Lyubashenko.Proofs.Bichrome.CouponPairCube

/-!
# A coupon with straight legs is a drawing of its diagram

A flat square in the cube with vertical lines from its places to the faces below and above draws
the diagram of its coupon.

## Main results

* `Canon.Skein.RibbonLevel.isDrawing_straightCoupon`
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.Skein.RibbonLevel

open RibbonExamples (Space framedPoint)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- **A coupon with straight legs.**  The square of left corner `c`, width `r` and heights `a'` to
`b'` with the lines through its places down to the floor and up to the ceiling draws the diagram of
its coupon. -/
theorem isDrawing_straightCoupon {s t : List (TangleEnd κ)} (box : Coupon s t) {c r : ℝ}
    (hr : 0 < r) (hc : -1 < c) (hcr : c + r < 1) {a' b' : ℝ} (ha : -1 < a') (hab : a' < b')
    (hb : b' < 1) :
    IsDrawing
      ((lineRibbons s (portLane c r s.length) (Icc (-1) a') ∪
          lineRibbons t (portLane c r t.length) (Icc b' 1),
          {(fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon !₂[c, a', 0] r (b' - a') p,
            (⟨s, t, box⟩ : CouponLabel κ Coupon))}) : SpacePicture κ Coupon)
      (SlicedTangle.couponDiagram box) := by
  set Q₀ : FlatSquare κ Coupon :=
    { corner := !₂[c, a', 0], width := r, height := b' - a', label := ⟨s, t, box⟩
      width_pos := hr, height_pos := by linarith } with hQ₀
  set Q : Fin 1 → FlatSquare κ Coupon := fun _ => Q₀
  have h₁ : -1 + 3 * (a' - -1) / 4 < a' := by linarith
  have h₂ : b' + 3 * (1 - b') / 4 < 1 := by linarith
  set u := portLane c r s.length
  set v := portLane c r t.length
  set S : Fin (s.length + t.length) → StepStrand κ :=
    Fin.append (fun i => slabStrand (s.get i) ha h₁ (u i) (u i) 0)
      fun j => slabStrand (t.get j) hb h₂ (v j) (v j) 0
  have hSl : ∀ i, S (Fin.castAdd _ i) = slabStrand (s.get i) ha h₁ (u i) (u i) 0 :=
    fun i => Fin.append_left _ _ i
  have hSr : ∀ j, S (Fin.natAdd _ j) = slabStrand (t.get j) hb h₂ (v j) (v j) 0 :=
    fun j => Fin.append_right _ _ j
  have hxl : ∀ i y, (S (Fin.castAdd t.length i)).x y = u i := fun i y => by
    simp [hSl, slabStrand, wall]
  have hxr : ∀ j y, (S (Fin.natAdd s.length j)).x y = v j := fun j y => by
    simp [hSr, slabStrand, wall]
  have hw : ∀ i y, (S i).w y = 0 := by
    refine Fin.addCases (fun i y => ?_) fun j y => ?_
    · simp [hSl, slabStrand]
    · simp [hSr, slabStrand]
  have hu : ∀ i, u i ∈ Ioo c (c + r) := portLane_mem c hr
  have hv : ∀ j, v j ∈ Ioo c (c + r) := portLane_mem c hr
  have hbd : ∀ i, -1 ≤ (S i).lo ∧ (S i).hi ≤ 1 ∧ (∀ y, |(S i).x y| < 1) ∧
      ((S i).lo < 1 ∧ -1 < (S i).hi) := by
    refine Fin.addCases (fun i => ?_) fun j => ?_
    · refine ⟨by simp [hSl, slabStrand], by simp [hSl, slabStrand]; linarith, fun y => ?_,
        by simp [hSl, slabStrand], by simp [hSl, slabStrand]; linarith⟩
      rw [hxl, abs_lt]
      exact ⟨by linarith [(hu i).1], by linarith [(hu i).2]⟩
    · refine ⟨by simp [hSr, slabStrand]; linarith, by simp [hSr, slabStrand], fun y => ?_,
        by simp [hSr, slabStrand]; linarith, by simp [hSr, slabStrand]⟩
      rw [hxr, abs_lt]
      exact ⟨by linarith [(hv j).1], by linarith [(hv j).2]⟩
  have hne : ∀ i j, i ≠ j → ∀ y, y ∈ Icc (S i).lo (S i).hi → y ∈ Icc (S j).lo (S j).hi →
      (S i).point y ≠ (S j).point y := by
    intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro hij y hy hy' he <;>
      have e := congrArg (fun z : Space => z 0) he
    · simp only [StepStrand.point_apply_zero, hxl] at e
      exact hij (congrArg _ ((portLane_strictMono c hr _).injective e))
    · simp only [hSl, hSr, slabStrand] at hy hy'
      linarith [hy.2, hy'.1]
    · simp only [hSl, hSr, slabStrand] at hy hy'
      linarith [hy.1, hy'.2]
    · simp only [StepStrand.point_apply_zero, hxr] at e
      exact hij (congrArg _ ((portLane_strictMono c hr _).injective e))
  have hP : ((lineRibbons s u (Icc (-1) a') ∪ lineRibbons t v (Icc b' 1),
      {(fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon !₂[c, a', 0] r (b' - a') p,
        (⟨s, t, box⟩ : CouponLabel κ Coupon))}) : SpacePicture κ Coupon) = stepPicture S Q := by
    refine Prod.ext (Set.ext fun d => ?_) (Set.ext fun q => ?_)
    · rw [show d ∈ (stepPicture S Q).1 ↔ _ from mem_ribbons_stepPicture S Q]
      constructor
      · rintro (⟨k, h⟩ | ⟨k, h⟩)
        · exact ⟨Fin.castAdd _ k, by rw [hSl]; exact (mem_lineRibbons_slabStrand ha h₁).2 h⟩
        · exact ⟨Fin.natAdd _ k, by rw [hSr]; exact (mem_lineRibbons_slabStrand hb h₂).2 h⟩
      · rintro ⟨i, h⟩
        revert h
        refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> intro h
        · rw [hSl] at h
          exact .inl ⟨k, (mem_lineRibbons_slabStrand ha h₁).1 h⟩
        · rw [hSr] at h
          exact .inr ⟨k, (mem_lineRibbons_slabStrand hb h₂).1 h⟩
    · exact ⟨fun h => ⟨0, (mem_singleton_iff.1 h).symm⟩, fun ⟨_, h⟩ => h.symm⟩
  have hsq : ∀ p : Icc (0 : ℝ × ℝ) 1, Q₀.map p 0 ∈ Icc c (c + r) ∧ Q₀.map p 1 ∈ Icc a' b' ∧
      Q₀.map p 2 = 0 := fun p => by
    obtain ⟨h0, h1, h2⟩ := Q₀.map_mem p
    simp [Q₀] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  have hpts : ∀ z ∈ (stepPicture S Q).points, |z 0| < 1 ∧ |z 1| ≤ 1 ∧ |z 2| < 1 := by
    rintro z (⟨d, hd, rfl⟩ | hz)
    · obtain ⟨i, t, ht, ρ, -, rfl⟩ := (mem_ribbons_stepPicture S Q).1 hd
      obtain ⟨hlo, hhi, hx, -⟩ := hbd i
      have hh := (S i).bijOn_height.mapsTo ht
      show |(S i).point ((S i).height t) 0| < 1 ∧ |(S i).point ((S i).height t) 1| ≤ 1 ∧
        |(S i).point ((S i).height t) 2| < 1
      simp only [StepStrand.point]
      simp [hw]
      exact ⟨hx _, abs_le.2 ⟨hlo.trans hh.1, hh.2.trans hhi⟩⟩
    · obtain ⟨q, ⟨-, rfl⟩, p, rfl⟩ := mem_iUnion₂.1 hz
      obtain ⟨h0, h1, h2⟩ := hsq p
      exact ⟨abs_lt.2 ⟨by linarith [h0.1], by linarith [h0.2]⟩,
        abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩, by rw [h2]; simp⟩
  have hall : (stepPicture S Q).restrict {z | z 1 ∈ Icc (-1 : ℝ) 1} = stepPicture S Q :=
    RibbonPicture.restrict_eq_self fun z hz => abs_le.1 (hpts z hz).2.1
  rw [hP, ← hall]
  refine isDrawing_restrict (fun z hz => hpts z (RibbonPicture.points_restrict_subset _ _ hz)) ?_
    (isOfArcs_restrict_stepPicture (by norm_num) (fun i _ _ => (hbd i).2.2.2) hne)
  rw [show (SlicedTangle.couponDiagram box).slices = [⟨[], .coupon box, []⟩] by
    simp [SlicedTangle.ofGenerator]]
  refine ⟨(b' + 1) / 2, ⟨by linarith, by linarith⟩, isSlice_coupon_places (p := fun _ => -1)
    (q := fun _ => 1) continuousOn_const continuousOn_const (0 : Fin 1)
    (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) (Fin.castAdd _) (Fin.natAdd _) rfl
    ⟨by simpa [Q, Q₀] using ha, by simp [Q, Q₀]; linarith⟩
    ⟨fun i => i.elim0, fun i => i.elim0⟩ ⟨fun i => i.elim0, fun i => i.elim0⟩
    (fun i => i.elim0) (fun i => i.elim0) (fun y _ => ?_) (fun i => ?_) (fun j => ?_) ?_
    (fun j hj => absurd (Subsingleton.elim j 0) hj),
    ?_⟩
  · simp [Q, Q₀]
    exact ⟨hc, hcr⟩
  · refine ⟨by simp [hSl, slabStrand, StepStrand.tip], by simp [hSl, slabStrand],
      by simp [hSl, slabStrand, Q, Q₀], by simp [hw, Q, Q₀], fun y _ => ?_⟩
    rw [hxl]
    simp [Q, Q₀, u, portLane]
  · refine ⟨by simp [hSr, slabStrand, StepStrand.tip], by simp [hSr, slabStrand]; linarith,
      by simp [hSr, slabStrand, Q, Q₀], by simp [hw, Q, Q₀], fun y _ => ?_⟩
    rw [hxr]
    simp [Q, Q₀, v, portLane]
  · exact Fin.addCases (fun k _ _ => .inr (.inr (.inl ⟨k, rfl⟩)))
      fun k _ _ => .inr (.inr (.inr ⟨k, rfl⟩))
  · have hrow : IsRow S t.get (Fin.natAdd s.length) ((b' + 1) / 2) 1 := by
      refine ⟨fun i => ⟨?_, ?_, ?_⟩, fun i j hij y _ => ?_⟩
      · simp [hSr, slabStrand, StepStrand.tip]
      · simp [hSr, slabStrand]; linarith
      · simp [hSr, slabStrand]
      · rw [hxr, hxr]
        exact portLane_strictMono c hr _ hij
    have htop : ∀ i, (S i).lo ≤ 1 → (b' + 1) / 2 ≤ (S i).hi → i ∈ range (Fin.natAdd s.length) :=
      Fin.addCases (fun k _ h2 => by simp [hSl, slabStrand] at h2; linarith)
        fun k _ _ => ⟨k, rfl⟩
    simpa [SlicedTangle.Slice.tgt, SlicedTangle.Generator.tgt] using
      isWordPicture_nil_stepPicture (Q := Q) _ hrow htop fun _ => .inl
        (show a' + (b' - a') < (b' + 1) / 2 by linarith)

end Canon.Skein.RibbonLevel

end
