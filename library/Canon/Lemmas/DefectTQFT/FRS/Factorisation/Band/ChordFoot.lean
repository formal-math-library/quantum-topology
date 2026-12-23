/-
The pieces at the ends of the cut interval in the uncut sheet.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.FreeStarts
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.StripNet

/-!
# Pieces at the ends of the interval

At an end of the interval the piece is a rectangle of the strip which the line of depth `1`
crosses at two thirds: it is the coupon of a boundary vertex, left across its upper side by that
line and by the edge, entered across the lower one by the line.

## Main definitions

* `DefectTQFT.FRS.footSquare right`: the rectangle.
* `DefectTQFT.FRS.footAngle`, `DefectTQFT.FRS.footSlot right`: the rays and the slots on them.

## Main results

* `DefectTQFT.FRS.IsChordCollar.exists_chordFoot`: the pieces.
-/

open CategoryTheory MonoidalCategory Set Filter Metric
open RibbonGraphB (level outward unitSquare)
open scoped Manifold ContDiff Topology Real

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane Disc polar dir)

/-- The rectangle at an end, seen from it. -/
def footSquare (right : Bool) : ℝ × ℝ → Plane :=
  affineSquare !₂[10 - 2 * footWidth right / 3, -1] !₂[footWidth right, 0] !₂[0, 2]

/-- The directions of the rays at an end: along the boundary, and along the edge. -/
def footAngle : Fin 3 → ℝ := ![π / 2, -(π / 2), 0]

/-- The radii of the slots at an end. -/
def footSlot (right : Bool) : Fin 3 → ℝ := ![1 / 20, 1 / 20, footWidth right / 3]

theorem footSquare_apply (right : Bool) (q : ℝ × ℝ) :
    footSquare right q 0 = 10 - 2 * footWidth right / 3 + footWidth right * q.1 ∧
      footSquare right q 1 = 2 * q.2 - 1 := by
  constructor <;> simp [footSquare, affineSquare] <;> ring

theorem footSquare_mem (right : Bool) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    footSquare right q 0 ∈ Icc (10 - 2 * footWidth right / 3) (10 + footWidth right / 3) ∧
      |footSquare right q 1| ≤ 1 := by
  obtain ⟨h0, h1⟩ := footSquare_apply right q
  obtain ⟨hk1, hk2⟩ := footWidth_mem right
  obtain ⟨⟨h10, h11⟩, h20, h21⟩ := hq
  rw [h0, h1, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

theorem footSquare_symm (right : Bool) (z : Plane) :
    footSquare right ((z 0 - (10 - 2 * footWidth right / 3)) / footWidth right, (z 1 + 1) / 2) =
      z := by
  have hk : footWidth right ≠ 0 := by linarith [(footWidth_mem right).1]
  obtain ⟨h0, h1⟩ := footSquare_apply right
    ((z 0 - (10 - 2 * footWidth right / 3)) / footWidth right, (z 1 + 1) / 2)
  ext i
  fin_cases i
  · refine h0.trans ?_
    show _ = z 0
    field_simp
    ring
  · refine h1.trans ?_
    show _ = z 1
    dsimp only
    ring

theorem exists_footSquare_eq (right : Bool) {z : Plane}
    (h0 : z 0 ∈ Icc (10 - 2 * footWidth right / 3) (10 + footWidth right / 3))
    (h1 : |z 1| ≤ 1) : ∃ q ∈ unitSquare, footSquare right q = z := by
  have hk : 0 < footWidth right := by linarith [(footWidth_mem right).1]
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  refine ⟨_, ⟨⟨div_nonneg (by linarith [h0.1]) hk.le, ?_⟩, ?_, ?_⟩, footSquare_symm right z⟩
  · rw [div_le_one hk]; linarith [h0.2]
  all_goals linarith

theorem injective_footSquare (right : Bool) : Function.Injective (footSquare right) := by
  refine affineSquare_injective ?_
  simp [area]
  linarith [(footWidth_mem right).1]

theorem footSquare_mem_stripWindow (right : Bool) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    footSquare right q ∈ stripWindow := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := footSquare_mem right hq
  obtain ⟨hk1, hk2⟩ := footWidth_mem right
  exact ⟨by rw [abs_lt]; constructor <;> linarith, by linarith⟩

theorem footSquare_bounds (right : Bool) {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    footSquare right p 0 ∈ Icc (6 : ℝ) 12 ∧ |footSquare right p 1| ≤ 80 := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := footSquare_mem right hp
  obtain ⟨hk1, hk2⟩ := footWidth_mem right
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

theorem footSquare_le_ten_iff (right : Bool) (p : ℝ × ℝ) :
    footSquare right p 0 ≤ 10 ↔ p.1 ≤ 2 / 3 := by
  rw [(footSquare_apply right p).1]
  have hk := (footWidth_mem right).1
  constructor <;> intro h <;> nlinarith

theorem footSlot_mem (right : Bool) (j : Fin 3) : footSlot right j ∈ Ioo (0 : ℝ) (5 / 2) := by
  obtain ⟨hk1, hk2⟩ := footWidth_mem right
  fin_cases j <;> simp [footSlot] <;> norm_num
  exact ⟨by linarith, by linarith⟩

/-- The three rays of a foot are the edge of the half plane and the line inwards. -/
theorem mem_footRays_iff {z : Plane}
    (hz : z ∈ closedBall (!₂[0, 0] : Plane) (5 / 2) ∩ Net.upper) :
    z ∈ Net.rays !₂[0, 0] (fun j (_ : ℝ) => footAngle j) (5 / 2) ↔
      |10 + -1 * z 0| = 10 ∨ z 1 = 0 := by
  obtain ⟨hzb, hz0⟩ := hz
  have hz0' : (0 : ℝ) ≤ z 0 := hz0
  have hd := mem_closedBall.1 hzb
  have h0 := (PiLp.dist_apply_le (p := 2) z (!₂[0, 0] : Plane) 0).trans hd
  have h1 := (PiLp.dist_apply_le (p := 2) z (!₂[0, 0] : Plane) 1).trans hd
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sub_zero] at h0 h1
  constructor
  · intro hm
    rcases mem_insert_iff.1 hm with rfl | hm
    · exact Or.inr rfl
    obtain ⟨j, ρ, hρ, rfl⟩ := mem_iUnion.1 hm
    fin_cases j <;> simp [polar, footAngle]
  · rintro (h | h)
    · have hz00 : z 0 = 0 := by
        rw [abs_eq (by norm_num)] at h
        rcases h with h | h <;> linarith [(abs_le.1 h0).2]
      refine mem_insert_of_mem _ (mem_iUnion.2 ?_)
      rcases le_total 0 (z 1) with hs | hs
      · refine ⟨0, |z 1|, ⟨abs_nonneg _, h1⟩, ?_⟩
        ext i
        fin_cases i <;> simp [polar, footAngle, hz00, abs_of_nonneg hs]
      · refine ⟨1, |z 1|, ⟨abs_nonneg _, h1⟩, ?_⟩
        ext i
        fin_cases i <;> simp [polar, footAngle, hz00, abs_of_nonpos hs]
    · refine mem_insert_of_mem _ (mem_iUnion.2 ⟨2, z 0, ⟨hz0', (le_abs_self _).trans h0⟩, ?_⟩)
      ext i
      fin_cases i <;> simp [polar, footAngle, h]

theorem injective_dir_footAngle : Function.Injective fun j => dir (footAngle j) := by
  intro i j h
  have e0 := congrArg (fun v : Plane => v 0) h
  have e1 := congrArg (fun v : Plane => v 1) h
  fin_cases i <;> fin_cases j <;> simp [footAngle] at e0 e1 ⊢ <;> linarith

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier}
  {ε : ℝ} {M N : Mod C A} {c : BoundaryCollar X.carrier} {r : ℝ → ℝ} {a φ₁ b : ℝ}

namespace IsChordCollar

variable (hc : IsChordCollar f c r a φ₁) (hr : IsLineRadius r) (hφ₁ : φ₁ ∈ Ioo 0 ε)
  (hf : IsIntervalCollar X f ε M N) (hb : b ∈ Ioc 0 (φ₁ / 100))

include hc hr hφ₁ hf in
omit [RightRigidCategory C] in
/-- The end of the interval is pushed to the line of depth `1`. -/
theorem push_end (right : Bool) :
    f (side right, 0) ∈ (𝓡∂ 2).boundary X.carrier ∧
      c.push (f (side right, 0)) = stripDraw f b right !₂[10, 0] := by
  have hsq : side right ^ 2 + (0 : ℝ) ^ 2 = 1 := by cases right <;> simp [side]
  have hstrip : ((side right, 0) : ℝ × ℝ) ∈ discStrip ε :=
    ⟨hsq.le, by rw [abs_zero]; exact hf.width.1⟩
  have hbd := (hf.boundary _ hstrip).2 hsq
  refine ⟨hbd, ?_⟩
  obtain ⟨t, ht, m, he, -, -, h1⟩ := hc.exists_line hr hφ₁ hf (z := (side right, 0)) hstrip.1
    (by rw [abs_zero]; linarith [hφ₁.1]) (by rw [abs_side]; norm_num)
  obtain rfl : t = 0 := by
    obtain ⟨m', hm'⟩ := c.mem_boundary_iff.1 (he ▸ hbd)
    exact (c.point_injective le_rfl ht.1 hm').1.symm
  rw [← he, c.push_point_of_le le_rfl zero_le_one, _root_.zero_add, h1, stripDraw_apply]
  simp [abs_side]
  ring_nf

include hc hr hφ₁ hf hb in
omit [RightRigidCategory C] in
/-- Across the line of depth `1` the depth falls, and is constant along it. -/
theorem mfderiv_depth_foot (right : Bool) {y : ℝ} (hy : |y| < 80) :
    ∃ L : Plane →L[ℝ] ℝ, L !₂[1, 0] ≤ 0 ∧ L !₂[0, 1] = 0 ∧
      ∀ u, (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) c.depth (stripDraw f b right !₂[10, y])
        (drawDeriv (stripDraw f b right) stripWindow !₂[10, y] u)) = L u := by
  set z₀ : Plane := !₂[10, y] with hz₀
  obtain ⟨hD, -⟩ := stripDrawing hφ₁ hf hb right
  have hz : z₀ ∈ stripWindow :=
    ⟨by show |(10 : ℝ)| < 13; norm_num, by show |y| < 81; linarith⟩
  have hnb := isOpen_stripWindow.mem_nhds hz
  set L : Plane →L[ℝ] ℝ := (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) c.depth (stripDraw f b right z₀)).comp
    (drawDeriv (stripDraw f b right) stripWindow z₀) with hL
  set F : Plane → ℝ := c.depth ∘ stripDraw f b right with hF
  have hLd : HasFDerivAt F L z₀ :=
    ((c.contMDiff_depth.mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt z₀
      (hD.hasMFDerivWithinAt hz)).hasFDerivWithinAt.hasFDerivAt hnb
  have hline : ∀ v : Plane, HasDerivAt (fun s : ℝ => F (z₀ + s • v)) (L v) 0 := fun v => by
    have hg : HasDerivAt (fun s : ℝ => z₀ + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z₀
    exact ((show HasFDerivAt F L (z₀ + (0 : ℝ) • v) by simpa using hLd)).comp_hasDerivAt 0 hg
  have hone : ∀ s, |y + s| ≤ 80 → F (z₀ + s • !₂[0, 1]) = 1 := fun s hs => by
    refine ((hc.depth_stripDraw hr hφ₁ hf hb right ?_ ?_).2.1).2 ?_
    all_goals simp [hz₀]
    exact hs
  refine ⟨L, ?_, ?_, fun u => rfl⟩
  · refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 (hline _)).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun s (hs : 0 < s) => hs.ne')) ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iic_mem_nhds (show (0 : ℝ) < 3 by norm_num))] with s hs hs3
    have hs' : (0 : ℝ) < s := hs
    have hs3' : s ≤ 3 := hs3
    have h0 : F (z₀ + (0 : ℝ) • !₂[1, 0]) = 1 := by
      have := hone 0 (by rw [_root_.add_zero]; exact hy.le)
      simpa using this
    have hlt : F (z₀ + s • !₂[1, 0]) < 1 := by
      refine (hc.depth_stripDraw_outside hr hφ₁ hf hb right ?_ ?_).1
      · simp [hz₀]
        rw [abs_of_pos (by linarith)]
        constructor <;> linarith
      · simp [hz₀]
        exact hy.le
    rw [slope_def_field, h0, sub_zero]
    exact (div_neg_of_neg_of_pos (by linarith) hs').le
  · refine (hline _).unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [(continuous_const.add continuous_id).abs.continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (show |y + (0 : ℝ)| < 80 by rw [_root_.add_zero]; exact hy))] with s hs
    exact hone s (le_of_lt (show |y + s| < 80 from hs))

include hc hr hφ₁ hf hb in
omit [RightRigidCategory C] in
/-- The rectangle crosses the depth `1` at two thirds. -/
theorem depth_footSquare (right : Bool) {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    (c.depth (stripDraw f b right (footSquare right p)) = 1 ↔ p.1 = 2 / 3) ∧
      (c.depth (stripDraw f b right (footSquare right p)) < 1 ↔ 2 / 3 < p.1) := by
  set k' := footWidth right with hk'
  have hk0 : k' ≠ 0 := by linarith [(footWidth_mem right).1]
  have hside := footSquare_le_ten_iff right p
  obtain ⟨h0, h1⟩ := footSquare_bounds right hp
  have hp0 := (footSquare_apply right p).1
  rw [← hk'] at hp0
  rcases le_or_gt (footSquare right p 0) 10 with hle | hgt
  · obtain ⟨hd1, hd2, -⟩ := hc.depth_stripDraw hr hφ₁ hf hb right
      (z := footSquare right p) (by rw [abs_of_nonneg (by linarith [h0.1])]; exact hle) h1
    refine ⟨hd2.trans ?_, iff_of_false (not_lt.2 hd1) (not_lt.2 (hside.1 hle))⟩
    rw [abs_of_nonneg (by linarith [h0.1]), hp0]
    constructor
    · intro h
      have h' : k' * p.1 = k' * (2 / 3) := by linarith
      exact mul_left_cancel₀ hk0 h'
    · intro h
      rw [h]
      ring
  · have hd := (hc.depth_stripDraw_outside hr hφ₁ hf hb right (z := footSquare right p)
      ⟨by rw [abs_of_nonneg (by linarith [h0.1])]; exact hgt,
        by rw [abs_of_nonneg (by linarith [h0.1])]; linarith [h0.2]⟩ h1).1
    have hgt' : 2 / 3 < p.1 := not_le.1 fun h => hgt.not_ge (hside.2 h)
    exact ⟨iff_of_false hd.ne hgt'.ne', iff_of_true hd hgt'⟩

variable {e : ℝ → ℝ} {G : Set X.carrier}
  (hG : ∀ z ∈ unitDisc, |z.2| ≤ φ₁ / 8 → (f z ∈ G ↔ f z ∈ (𝓡∂ 2).boundary X.carrier ∨
    ∃ u ∈ Icc (10 : ℝ) 30, c.push (f z) = f (stripPoint b (u, e u))))
  (he : IsEdgeHeight e)

include hc hr hφ₁ hf hb hG he in
omit [RightRigidCategory C] in
/-- The points of the set moved into the rectangle. -/
theorem push_eq_footSquare (right : Bool) {x : X.carrier} (hx : x ∈ G) {p : ℝ × ℝ}
    (hp : p ∈ unitSquare) (hpx : c.push x = stripDraw f b right (footSquare right p)) :
    footSquare right p 0 ≤ 10 ∧ (footSquare right p 0 = 10 ∨
      footSquare right p 0 ∈ Icc (10 - footWidth right / 3) 10 ∧
        footSquare right p 1 = edgeHeightFrom e right (footSquare right p 0)) := by
  set k' := footWidth right with hk'
  obtain ⟨-, -, -, habove⟩ := he.foot right
  rw [← hk'] at habove
  have hle : footSquare right p 0 ≤ 10 := (footSquare_le_ten_iff right p).2 (not_lt.1 fun hlt => by
    have h1 : 1 ≤ c.depth (c.push x) := c.range_push.le (mem_range_self x)
    rw [hpx] at h1
    exact ((hc.depth_footSquare hr hφ₁ hf hb right hp).2.2 hlt).not_ge h1)
  obtain ⟨⟨hlo, -⟩, hv⟩ := footSquare_mem right hp
  obtain ⟨h0, h1⟩ := footSquare_bounds right hp
  rw [← hk'] at hlo
  refine ⟨hle, ?_⟩
  have hiff := (hc.mem_iff hr hφ₁ hf hb hG he hpx
    (by rw [abs_of_nonneg (by linarith [h0.1])]; exact hle) h1).1.1 hx
  rw [abs_of_nonneg (by linarith [h0.1] : (0 : ℝ) ≤ footSquare right p 0)] at hiff
  refine hiff.imp id fun hcurve => ⟨⟨?_, hle⟩, hcurve⟩
  by_contra hlt
  have := habove _ ⟨hlo, not_le.1 hlt⟩
  rw [← hcurve] at this
  linarith [le_abs_self (footSquare right p 1)]

include hc hr hφ₁ hf hb hG he in
omit [RightRigidCategory C] in
/-- The moved part of the rectangle may be filled in beside the boundary. -/
theorem fills_footSquare (right : Bool) :
    Net.Fills G (c.push ⁻¹' ((stripDraw f b right ∘ footSquare right) '' unitSquare)) := by
  set k' := footWidth right with hk'
  obtain ⟨hk1, hk2⟩ := footWidth_mem right
  rw [← hk'] at hk1 hk2
  have hk0 : k' ≠ 0 := by linarith
  set h := edgeHeightFrom e right with hh
  obtain ⟨hhA, -, hin, -⟩ := he.foot right
  rw [← hk', ← hh] at hhA hin
  obtain ⟨hD, -⟩ := stripDrawing hφ₁ hf hb right
  set Φ := stripDraw f b right with hΦ
  set T : ℝ × ℝ → ℝ × ℝ := fun p => (2 / 3 * (1 - p.1), p.2) with hT
  set g : ℝ × ℝ → X.carrier := c.unpush ∘ Φ ∘ footSquare right ∘ T with hg
  have hTmem : ∀ p ∈ unitSquare, T p ∈ unitSquare ∧ (T p).1 ≤ 2 / 3 := fun p hp => by
    refine ⟨⟨⟨?_, ?_⟩, hp.2⟩, ?_⟩ <;> simp only [hT] <;> linarith [hp.1.1, hp.1.2]
  have hgpush : ∀ p ∈ unitSquare, c.push (g p) = Φ (footSquare right (T p)) := fun p hp => by
    obtain ⟨hTp, hTle⟩ := hTmem p hp
    obtain ⟨h0, h1⟩ := footSquare_bounds right hTp
    exact c.push_unpush (hc.depth_stripDraw hr hφ₁ hf hb right
      (by rw [abs_of_nonneg (by linarith [h0.1])]; exact (footSquare_le_ten_iff right _).2 hTle)
      h1).1
  have hTinj : Function.Injective T := fun p p' e => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact Prod.ext (by linarith) e2
  have hset : c.push ⁻¹' ((Φ ∘ footSquare right) '' unitSquare) = g '' unitSquare := by
    ext y
    constructor
    · rintro ⟨p, hp, hpe⟩
      have h1 : 1 ≤ c.depth (c.push y) := c.range_push.le (mem_range_self y)
      rw [← hpe] at h1
      have hle : p.1 ≤ 2 / 3 := not_lt.1 fun h =>
        ((hc.depth_footSquare hr hφ₁ hf hb right hp).2.2 h).not_ge h1
      have hp' : (1 - 3 / 2 * p.1, p.2) ∈ unitSquare :=
        ⟨⟨by linarith, by linarith [hp.1.1]⟩, hp.2⟩
      refine ⟨_, hp', c.injective_push ?_⟩
      rw [hgpush _ hp', ← hpe]
      simp [hT]
      ring_nf
    · rintro ⟨p, hp, rfl⟩
      exact ⟨T p, (hTmem p hp).1, (hgpush p hp).symm⟩
  rw [hset]
  have hind : Topology.IsInducing c.push :=
    (c.contMDiff_push.continuous.isClosedEmbedding c.injective_push).isInducing
  refine Net.fills_halfSquare ?_ ?_ ?_ ?_ ?_
  · refine hind.continuousOn_iff.2 (ContinuousOn.congr ?_ fun p hp => hgpush p hp)
    refine hD.smooth.continuousOn.comp ((contDiff_affineSquare _ _ _).continuous.comp
      (by fun_prop : Continuous T)).continuousOn fun p hp =>
        footSquare_mem_stripWindow right (hTmem p hp).1
  · intro p hp p' hp' e
    have e' := congrArg c.push e
    rw [hgpush p hp, hgpush p' hp'] at e'
    exact hTinj (injective_footSquare right (hD.injOn
      (footSquare_mem_stripWindow right (hTmem p hp).1)
      (footSquare_mem_stripWindow right (hTmem p' hp').1) e'))
  · set O : Set Plane := {z | z 0 ∈ Ioo (10 - 2 * k' / 3) 10 ∧ |z 1| < 1} with hO
    have hOo : IsOpen O := (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ (0 : Fin 2))).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ (1 : Fin 2)).abs continuous_const)
    have himg : g '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = c.push ⁻¹' (Φ '' O) := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        have hp' : p ∈ unitSquare := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
        refine ⟨_, ⟨?_, ?_⟩, (hgpush p hp').symm⟩
        · rw [(footSquare_apply right _).1, ← hk']
          simp only [hT]
          constructor <;> nlinarith [hp.1.1, hp.1.2]
        · rw [(footSquare_apply right _).2, abs_lt]
          simp only [hT]
          constructor <;> linarith [hp.2.1, hp.2.2]
      · rintro ⟨z, ⟨hz0, hz1⟩, hze⟩
        obtain ⟨p, hp, rfl⟩ := exists_footSquare_eq right
          (z := z) ⟨hz0.1.le, by linarith [hz0.2]⟩ hz1.le
        rw [(footSquare_apply right p).1, ← hk'] at hz0
        rw [(footSquare_apply right p).2, abs_lt] at hz1
        have hp' : ((1 - 3 / 2 * p.1, p.2) : ℝ × ℝ) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 :=
          ⟨⟨by nlinarith [hz0.2], by nlinarith [hz0.1]⟩, by linarith, by linarith⟩
        refine ⟨_, hp', c.injective_push ?_⟩
        rw [hgpush _ ⟨Ioo_subset_Icc_self hp'.1, Ioo_subset_Icc_self hp'.2⟩, ← hze]
        simp [hT]
        ring_nf
    rw [himg]
    refine (isOpen_image_stripDraw hφ₁ hf hb right hOo ?_).preimage c.contMDiff_push.continuous
    exact fun z hz => ⟨abs_lt.2 ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2]⟩
  · intro y hy
    have hp : ((0 : ℝ), y) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, hy⟩
    obtain ⟨h0, h1⟩ := footSquare_bounds right (hTmem _ hp).1
    have h10' : footSquare right (T (0, y)) 0 = 10 := by
      rw [(footSquare_apply right _).1]
      simp [hT]
      ring
    exact ((hc.mem_iff hr hφ₁ hf hb hG he (hgpush _ hp) (by rw [h10']; norm_num) h1).1).2
      (Or.inl (by rw [h10']; norm_num))
  · refine (finite_singleton (5 / 2 : ℝ)).subset ?_
    rintro t ⟨ht, htG⟩
    have hmem : Net.threeSides t ∈ unitSquare := Net.closedBall_squareCentre ▸
      sphere_subset_closedBall (Net.threeSides_mem (Ioo_subset_Icc_self ht))
    have hTm := hTmem _ hmem
    obtain ⟨hle, hcase⟩ := hc.push_eq_footSquare hr hφ₁ hf hb hG he right htG hTm.1 (hgpush _ hmem)
    have hz0 := (footSquare_apply right (T (Net.threeSides t))).1
    have hz1 := (footSquare_apply right (T (Net.threeSides t))).2
    rw [← hk'] at hz0
    simp only [hT] at hz0 hz1
    have hp1 : 0 < (Net.threeSides t).1 :=
      show 0 < min 1 (min t (3 - t)) from lt_min one_pos (lt_min ht.1 (by linarith [ht.2]))
    rw [← hh, ← hk'] at hcase
    rcases hcase with h10' | ⟨⟨hw1, hw2⟩, hcurve⟩
    · nlinarith [mul_pos (show 0 < k' by linarith) hp1]
    have hw2' : footSquare right (T (Net.threeSides t)) 0 < 10 := by
      nlinarith [mul_pos (show 0 < k' by linarith) hp1]
    have hw1' : k' / 3 * 2 * (Net.threeSides t).1 ≤ k' / 3 := by
      simp only [hT] at hw1
      nlinarith
    have hp1' : (Net.threeSides t).1 ≤ 1 / 2 := by nlinarith
    have hcases : (Net.threeSides t).2 = 0 ∨ t = 3 - (Net.threeSides t).1 ∧
        (Net.threeSides t).2 = 1 := by
      rcases le_or_gt t 1 with ht1 | ht1
      · exact Or.inl (max_eq_left ((min_le_right _ _).trans (by linarith)))
      rcases lt_or_ge t 2 with ht2 | ht2
      · have : (Net.threeSides t).1 = 1 :=
          min_eq_left (le_min ht1.le (by linarith))
        linarith
      · refine Or.inr ⟨?_, ?_⟩
        · show t = 3 - min 1 (min t (3 - t))
          rw [min_eq_right (show 3 - t ≤ t by linarith), min_eq_right (by linarith)]
          ring
        · show max 0 (min 1 (t - 1)) = 1
          rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    have hval : footSquare right (T (Net.threeSides t)) 1 =
        2 * (Net.threeSides t).2 - 1 := by simp only [hT]; exact hz1
    rcases hw1.lt_or_eq with hlt | heq
    · obtain ⟨hl, hu⟩ := hin _ ⟨hlt, hw2⟩
      rw [← hcurve, hval] at hl hu
      rcases hcases with h2 | ⟨-, h2⟩ <;> rw [h2] at hl hu <;> linarith
    · rw [← heq, hhA, hval] at hcurve
      rcases hcases with h2 | ⟨ht', -⟩
      · linarith
      · simp only [hT] at heq
        have : (Net.threeSides t).1 = 1 / 2 := by
          have h' : k' * (Net.threeSides t).1 = k' * (1 / 2) := by linarith
          exact mul_left_cancel₀ hk0 h'
        rw [mem_singleton_iff, ht', this]
        norm_num

include hc hr hφ₁ hf hb hG he in
omit [RightRigidCategory C] in
/-- **The piece at an end of the interval.** -/
theorem exists_chordFoot
    (hins : ∀ β, ∀ z ∈ unitDisc, |z.2| ≤ φ₁ / 8 → X.bdryPt β ≠ f z) (right : Bool) :
    ∃ (W : Disc X.carrier) (P : Piece c G (stripRegion c f b right (11 / 2) 10) ∅
        (f (side right, 0)) W (fun j (_ : ℝ) => footAngle j)),
      W.centre = !₂[0, 0] ∧ W.radius = 5 / 2 ∧ W.centrePt = f (side right, 0) ∧
      Net.IsStar G W (fun j (_ : ℝ) => footAngle j) ∧
      W.carrier ⊆ stripRegion c f b right (11 / 2) 10 ∧ P.part.HasTwists ∧
      IsEmpty P.part.Inner ∧ P.a = footSlot right ∧ (∀ j, P.out j = decide (j ≠ 1)) ∧
      (∀ d, P.part.plaque d = stripDraw f b right ∘ footSquare right) ∧
      ∀ z ∈ closedBall (!₂[0, 0] : Plane) (5 / 2) ∩ Net.upper,
        c.push (W.coord.symm z) =
          stripDraw f b right (edgeShear (edgeHeightFrom e right) 10 (-1) z) := by
  classical
  obtain ⟨hk1, hk2⟩ := footWidth_mem right
  set k' := footWidth right with hk'
  set h := edgeHeightFrom e right with hh
  obtain ⟨hhA, hdA, hin, habove⟩ := he.foot right
  rw [← hk', ← hh] at hhA hin habove
  rw [← hk'] at hdA
  set dA := deriv e (20 + side right * (10 - k' / 3)) with hdAdef
  have h10 : h 10 = 0 := he.from_ten right
  obtain ⟨hD, hpos⟩ := stripDrawing hφ₁ hf hb right
  -- the disc
  obtain ⟨W, hWc, hWR, hS, hWpush⟩ := hc.exists_edgeDisc hr hφ₁ hf hb hG he right
    (q := 10) (s := -1) (p₀ := 0) (by norm_num) (Or.inl rfl)
    (fun t ht ht0 => by
      rw [sub_zero, abs_of_nonneg ht0] at ht
      rw [show 10 + -1 * t = 10 - t by ring, abs_of_nonneg (by linarith)]
      exact ⟨by linarith, ⟨fun h => by linarith, fun h => by linarith⟩⟩)
    (by norm_num : 0 < 3) footAngle
    (fun j _ => by fin_cases j <;> simp [footAngle])
    injective_dir_footAngle fun z hz => mem_footRays_iff hz
  set Φ := stripDraw f b right with hΦ
  set γ : Fin 3 → ℝ → Plane :=
    fun j ρ => edgeShear h 10 (-1) (polar W.centre ρ (footAngle j)) with hγdef
  have hγ0 : ∀ ρ, γ 0 ρ = !₂[10, 20 * ρ] := fun ρ => by
    ext i
    fin_cases i <;> simp [hγdef, hWc, edgeShear, polar, footAngle, h10]
  have hγ1 : ∀ ρ, γ 1 ρ = !₂[10, -(20 * ρ)] := fun ρ => by
    ext i
    fin_cases i <;> simp [hγdef, hWc, edgeShear, polar, footAngle, h10]
  have hγ2 : ∀ ρ, γ 2 ρ = !₂[10 - ρ, h (10 - ρ)] := fun ρ => by
    ext i
    fin_cases i <;> simp [hγdef, hWc, edgeShear, polar, footAngle, sub_eq_add_neg]
  have hball : ∀ j, ∀ ρ ∈ Icc (0 : ℝ) (5 / 2),
      polar W.centre ρ (footAngle j) ∈ closedBall (!₂[0, 0] : Plane) (5 / 2) ∩ Net.upper := by
    intro j ρ hρ
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, ← hWc, Net.dist_polar, abs_of_nonneg hρ.1]
      exact hρ.2
    · show (0 : ℝ) ≤ polar W.centre ρ (footAngle j) 0
      fin_cases j <;> simp [hWc, polar, footAngle, hρ.1]
  have hray : ∀ j, ∀ ρ ∈ Icc (0 : ℝ) (5 / 2),
      c.push (W.rayCurve (fun j (_ : ℝ) => footAngle j) j ρ) = Φ (γ j ρ) := fun j ρ hρ =>
    (hWpush _ (hball j ρ hρ)).1
  set aa := footSlot right with haa
  have ha : ∀ j, aa j ∈ Icc (0 : ℝ) (5 / 2) := fun j => Ioo_subset_Icc_self (footSlot_mem right j)
  -- the centre
  obtain ⟨hqb, hqpush⟩ := hc.push_end hr hφ₁ hf (b := b) right
  set q₀ := f (side right, 0) with hq₀
  have hcen : W.centrePt = q₀ := by
    refine c.injective_push (Eq.trans ?_ hqpush.symm)
    have := hray 2 0 ⟨le_rfl, by norm_num⟩
    rw [hγ2, sub_zero, h10] at this
    simpa [Disc.rayCurve, Disc.centrePt] using this
  have hwin : ∀ z : Plane, z 0 ∈ Icc (0 : ℝ) 12 → |z 1| ≤ 80 → z ∈ stripWindow := fun z h0 h1 =>
    ⟨by rw [abs_of_nonneg h0.1]; linarith [h0.2], by linarith⟩
  -- the region
  set U := stripRegion c f b right (11 / 2) 10 with hUdef
  have hUf : U ⊆ f '' {z ∈ unitDisc | |z.2| ≤ φ₁ / 8} :=
    hc.stripRegion_subset hr hφ₁ hf hb right (by norm_num) le_rfl
  have hWU : W.carrier ⊆ U := by
    rw [W.carrier_eq_image, hWc, hWR]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hp, h0, h1⟩ := hWpush z hz
    refine mem_stripRegion hp ⟨?_, (abs_le.1 h0).2⟩ h1
    have hd := (PiLp.dist_apply_le (p := 2) z (!₂[0, 0] : Plane) 0).trans (mem_closedBall.1 hz.1)
    simp only [Matrix.cons_val_zero, Real.dist_eq, sub_zero] at hd
    show (11 / 2 : ℝ) ≤ 10 + -1 * z 0
    linarith [le_abs_self (z 0)]
  have hnoins : ∀ x ∈ U, x ∉ range X.bdryPt := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := hUf hx
    rintro ⟨β, hβ⟩
    exact hins β z hz.1 hz.2 hβ
  have hrayU : ∀ j, ∀ ρ ∈ Icc (0 : ℝ) (5 / 2),
      W.rayCurve (fun j (_ : ℝ) => footAngle j) j ρ ∈ U := fun j ρ hρ =>
    hWU (hS.rayCurve_mem (hWR.symm ▸ hρ)).2
  have hqU : q₀ ∈ U := hcen ▸ hWU (W.openPart_subset_carrier W.centrePt_mem_openPart)
  have hq : q₀ ∈ (𝓡∂ 2).boundary X.carrier \ range X.bdryPt := ⟨hqb, hnoins _ hqU⟩
  -- the slots and the boundary
  have hγwin : ∀ j, ∀ ρ ∈ Icc (0 : ℝ) (5 / 2), |γ j ρ 0| ≤ 10 ∧ |γ j ρ 1| ≤ 80 := fun j ρ hρ =>
    (hWpush _ (hball j ρ hρ)).2
  have hbd : ∀ j, ∀ ρ ∈ Icc (0 : ℝ) (5 / 2),
      (W.rayCurve (fun j (_ : ℝ) => footAngle j) j ρ ∈ (𝓡∂ 2).boundary X.carrier ↔
        j ≠ 2 ∨ ρ = 0) := fun j ρ hρ => by
    rw [(hc.mem_iff hr hφ₁ hf hb hG he (hray j ρ hρ) (hγwin j ρ hρ).1 (hγwin j ρ hρ).2).2]
    fin_cases j
    · simp [hγ0]
    · simp [hγ1]
    · simp [hγ2]
      constructor
      · intro h
        rw [abs_of_nonneg (by linarith [hρ.2])] at h
        linarith
      · rintro rfl
        simp
  have hbd' : ∀ j, (W.rayCurve (fun j (_ : ℝ) => footAngle j) j (aa j) ∈
      (𝓡∂ 2).boundary X.carrier ↔ j ≠ 2) := fun j => by
    rw [hbd j _ (ha j)]
    exact or_iff_left (footSlot_mem right j).1.ne'
  -- the part
  set M' := (X.segmentLabel ⟨q₀, hq⟩).X with hM'
  set kd : CouponKind X := .boundaryVertex ⟨q₀, hq⟩ with hkd
  set pts : Fin 3 → Plane := fun j => γ j (aa j) with hpts
  set vs : Fin 3 → Plane := ![!₂[0, 20], !₂[0, -20], !₂[-1, -dA]] with hvs
  set out : Fin 3 → Bool := fun j => decide (j ≠ 1) with hout
  set col : Fin 3 → C := fun j => if j = 2 then A else M' with hcol
  have hk0 : k' ≠ 0 := by linarith
  have hpts0 : pts 0 = footSquare right (2 / 3, level true) := by
    simp only [hpts, hγ0]
    obtain ⟨e0, e1⟩ := footSquare_apply right (2 / 3, level true)
    ext i
    fin_cases i
    · refine Eq.trans ?_ e0.symm
      show (10 : ℝ) = _
      ring
    · refine Eq.trans ?_ e1.symm
      show (20 : ℝ) * aa 0 = _
      norm_num [haa, footSlot, level]
  have hpts1 : pts 1 = footSquare right (2 / 3, level false) := by
    simp only [hpts, hγ1]
    obtain ⟨e0, e1⟩ := footSquare_apply right (2 / 3, level false)
    ext i
    fin_cases i
    · refine Eq.trans ?_ e0.symm
      show (10 : ℝ) = _
      ring
    · refine Eq.trans ?_ e1.symm
      show -((20 : ℝ) * aa 1) = _
      norm_num [haa, footSlot, level]
  have hpts2 : pts 2 = footSquare right (1 / 3, level true) := by
    simp only [hpts, hγ2]
    obtain ⟨e0, e1⟩ := footSquare_apply right (1 / 3, level true)
    ext i
    fin_cases i
    · refine Eq.trans ?_ e0.symm
      show (10 : ℝ) - aa 2 = _
      simp [haa, footSlot, ← hk']
      ring
    · refine Eq.trans ?_ e1.symm
      show h (10 - aa 2) = _
      simp [haa, footSlot, ← hk', hhA, level]
      norm_num
  have hleave : ∀ j, LeavesSide (!₂[k', 0] : Plane) !₂[0, 2] (out j) (vs j) := fun j => by
    fin_cases j
    · exact ⟨0, 10, by norm_num, by ext i; fin_cases i <;> norm_num [hvs, hout, outward]⟩
    · exact ⟨0, 10, by norm_num, by ext i; fin_cases i <;> norm_num [hvs, hout, outward]⟩
    · refine ⟨-1 / k', -dA / 2, by linarith, ?_⟩
      ext i
      fin_cases i <;> simp [hvs, hout, outward]
      field_simp
  set Lp : PlanePart X stripWindow 1 3 pts vs out col :=
    { Coupon := Unit
      Inner := Empty
      colour := Empty.elim
      kind := fun _ => kd
      corner := fun _ => !₂[10 - 2 * k' / 3, -1]
      base := fun _ => !₂[k', 0]
      height := fun _ => !₂[0, 2]
      core := Empty.elim
      legs := fun _ t => if t then [.inr 2, .inr 0] else [.inr 1]
      morph := fun _ => kd.morphism
      morph_left := fun _ => by
        simp [hkd, hM', hcol, CouponKind.morphism, RibbonGraphB.tensorList]
      morph_right := fun _ => by
        simp [hkd, hM', hcol, CouponKind.morphism, RibbonGraphB.tensorList]
      positive := fun _ => by
        simp [area]
        linarith
      square_mem := fun _ p hp => footSquare_mem_stripWindow right hp
      square_disjoint := fun d d' hne => absurd (Subsingleton.elim d d') hne
      core_smooth := fun e => e.elim
      core_mem := fun e => e.elim
      core_regular := fun e => e.elim
      core_injective := fun e => e.elim
      core_square := fun e => e.elim
      pt_mem := fun j => by
        obtain ⟨h0, h1⟩ := hγwin j (aa j) (ha j)
        exact ⟨lt_of_le_of_lt h0 (by norm_num), lt_of_le_of_lt h1 (by norm_num)⟩
      core_pt := fun e => e.elim
      legs_nodup := fun _ t => by cases t <;> simp
      legs_unique := fun d d' _ _ _ _ => Subsingleton.elim d d'
      legs_out := fun _ t j hj => by
        cases t <;> simp at hj
        · simp [hout, hj]
        · rcases hj with rfl | rfl <;> simp [hout]
      slot_leg := fun j => ⟨(), by fin_cases j <;> simp [hout]⟩
      legs_attached := fun _ t => by
        cases t
        · refine ⟨[2 / 3], by simp [List.sortedLT_iff_pairwise], by norm_num, ?_⟩
          exact List.Forall₂.cons ⟨hpts1, hleave 1⟩ List.Forall₂.nil
        · refine ⟨[1 / 3, 2 / 3], by simp [List.sortedLT_iff_pairwise]; norm_num,
            by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl)
               exacts [⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩], ?_⟩
          exact List.Forall₂.cons ⟨hpts2, hleave 2⟩
            (List.Forall₂.cons ⟨hpts0, hleave 0⟩ List.Forall₂.nil) } with hLp
  have hint : ∀ p ∈ unitSquare, Φ (footSquare right p) ∈ (𝓡∂ 2).interior X.carrier := fun p hp => by
    rw [← ModelWithCorners.compl_boundary]
    intro hb'
    obtain ⟨h1, h2⟩ := stripWindow_mem hφ₁ hf hb right (footSquare_mem_stripWindow right hp)
    rw [hΦ, stripDraw_apply] at hb'
    exact h2.ne ((hf.boundary _ h1).1 hb')
  set part := Lp.toLocalPart hD (fun z hz u v huv => (hpos z hz u v).2 (by simpa using huv))
    (fun _ p hp => hint p hp) with hpart
  have hplaque : ∀ d : part.Coupon, part.plaque d = Φ ∘ footSquare right := fun _ => rfl
  have himage : part.image = (Φ ∘ footSquare right) '' unitSquare := by
    have : IsEmpty part.Inner := inferInstanceAs (IsEmpty Empty)
    have : Nonempty part.Coupon := ⟨()⟩
    rw [LocalPart.image, iUnion_of_empty (fun e : part.Inner => part.core e '' Icc (0 : ℝ) 1),
      union_empty, iUnion_congr fun d => congrArg (· '' unitSquare) (hplaque d), iUnion_const]
  -- the rectangle in the collar
  have hdepth := fun {p : ℝ × ℝ} (hp : p ∈ unitSquare) =>
    hc.depth_footSquare hr hφ₁ hf hb right (p := p) hp
  have hmeet := fun {x : X.carrier} (hx : x ∈ G) {p : ℝ × ℝ} (hp : p ∈ unitSquare) =>
    hc.push_eq_footSquare hr hφ₁ hf hb hG he right hx (p := p) hp
  have habs : ∀ p ∈ unitSquare, footSquare right p 0 ∈ Icc (6 : ℝ) 12 ∧
      |footSquare right p 1| ≤ 80 := fun p hp => footSquare_bounds right hp
  have hgood : ∀ p ∈ unitSquare, Φ (footSquare right p) ∈
      c.push '' U ∪ {x | c.depth x < 1 ∧ c.proj x ∈ U} := fun p hp => by
    obtain ⟨h0, h1⟩ := habs p hp
    rcases le_or_gt (footSquare right p 0) 10 with hle | hgt
    · obtain ⟨hd1, -, -, -⟩ := hc.depth_stripDraw hr hφ₁ hf hb right
        (z := footSquare right p) (by rw [abs_of_nonneg (by linarith [h0.1])]; exact hle) h1
      exact Or.inl ⟨_, mem_stripRegion (c.push_unpush hd1) ⟨by linarith [h0.1], hle⟩ h1,
        c.push_unpush hd1⟩
    · have habs0 : |footSquare right p 0| = footSquare right p 0 :=
        abs_of_nonneg (by linarith [h0.1])
      obtain ⟨hd, hproj⟩ := hc.depth_stripDraw_outside hr hφ₁ hf hb right
        (z := footSquare right p) ⟨habs0.symm ▸ hgt, by rw [habs0]; linarith [h0.2]⟩ h1
      refine Or.inr ⟨hd, mem_stripRegion hproj ?_ ?_⟩
      · rw [habs0]
        simp [(show footSquare right p 0 ≠ 0 by linarith)]
        norm_num
      · rw [habs0, PiLp.smul_apply, smul_eq_mul, abs_mul,
          abs_of_nonneg (div_nonneg (by norm_num) (by linarith) : (0 : ℝ) ≤ 10 / _)]
        exact (mul_le_of_le_one_left (abs_nonneg _)
          ((div_le_one (by linarith)).2 hgt.le)).trans h1
  have hvel : ∀ j, derivWithin (γ j) (Icc 0 (5 / 2)) (aa j) = vs j := fun j => by
    have hu := uniqueDiffOn_Icc (show (0 : ℝ) < 5 / 2 by norm_num) _ (ha j)
    have hpair : ∀ (g₁ g₂ : ℝ → ℝ) (d₁ d₂ t : ℝ), HasDerivAt g₁ d₁ t → HasDerivAt g₂ d₂ t →
        HasDerivWithinAt (fun ρ => (!₂[g₁ ρ, g₂ ρ] : Plane)) !₂[d₁, d₂] (Icc 0 (5 / 2)) t := by
      intro g₁ g₂ d₁ d₂ t h₁ h₂
      rw [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
      intro i
      fin_cases i
      · refine h₁.hasDerivWithinAt.hasFDerivWithinAt.congr_fderiv ?_
        ext
        simp
      · refine h₂.hasDerivWithinAt.hasFDerivWithinAt.congr_fderiv ?_
        ext
        simp
    refine HasDerivWithinAt.derivWithin ?_ hu
    fin_cases j
    · refine ((hpair _ _ 0 20 _ (hasDerivAt_const _ (10 : ℝ))
        (by simpa using (hasDerivAt_id (aa 0)).const_mul (20 : ℝ))).congr
        (fun ρ _ => hγ0 ρ) (hγ0 _)).congr_deriv ?_
      simp [hvs]
    · refine ((hpair _ _ 0 (-20) _ (hasDerivAt_const _ (10 : ℝ))
        (by simpa [Pi.neg_def] using ((hasDerivAt_id (aa 1)).const_mul (20 : ℝ)).neg)).congr
        (fun ρ _ => hγ1 ρ) (hγ1 _)).congr_deriv ?_
      simp [hvs]
    · have h2 : HasDerivAt (fun ρ => h (10 - ρ)) (-dA) (aa 2) := by
        have := (he.hasDerivAt_from right (10 - aa 2)).comp (aa 2)
          ((hasDerivAt_id (aa 2)).const_sub 10)
        simp [haa, footSlot, ← hk', ← hh] at this ⊢
        simpa [hdAdef, Function.comp_def] using this
      refine ((hpair _ _ (-1) (-dA) _ (by simpa using (hasDerivAt_id (aa 2)).const_sub (10 : ℝ))
        h2).congr (fun ρ _ => hγ2 ρ) (hγ2 _)).congr_deriv ?_
      simp [hvs]
  have hγs : ∀ j, ContDiffOn ℝ ∞ (γ j) (Icc 0 (5 / 2)) := fun j =>
    (contDiff_edgeShear (he.contDiff_from right) 10 (-1)).comp_contDiffOn
      (Net.contDiffOn_polar contDiffOn_const _)
  refine ⟨W, {
    a := aa
    pt := fun j => Φ (pts j)
    vec := fun j => drawDeriv Φ stripWindow (pts j) (vs j)
    out := out
    col := col
    part := part
    a_mem := fun j => hWR.symm ▸ footSlot_mem right j
    pt_eq := fun j => (hray j _ (ha j)).symm
    vec_eq := fun j => ⟨1, one_pos, ?_⟩
    col_interior := fun j hj => if_pos (by_contra fun h => hj ((hbd' j).2 h))
    col_boundary := ?_
    out_boundary := ?_
    image_subset := ?_
    meet := ?_
    covered := ?_
    shapes := fun d => ⟨?_, ?_, rfl⟩
    top_slot := ?_
    top_inner := fun d i e => e.elim
    bottom_slot := ?_
    line_bottom := fun d _ => ⟨1, rfl, (hbd' 1).2 (by decide)⟩
    free := fun e => e.elim
    inner := fun e => e.elim
    crosses := fun d _ => ⟨2 / 3, ⟨by norm_num, by norm_num⟩, fun p hp => hdepth hp,
      fun y hy => ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩⟩
    deeper := fun d hd => absurd (Or.inl ⟨_, rfl⟩) hd
    collar := fun β hβ => absurd ⟨β, hβ⟩ hq.2
    bulk_at := fun β d h => by rcases h with h | h <;> exact absurd h (by simp [hkd, part, Lp,
      PlanePart.toLocalPart])
    bulkField := fun β hβ => hβ.elim
    pair := fun β hβ => hβ.elim
    boundaryField_at := fun β d h => absurd h (by simp [hkd, part, Lp, PlanePart.toLocalPart])
    boundaryField := fun β hβ => absurd ⟨β, hβ⟩ hq.2
    fills := fun d => ?_ },
    hWc, hWR, hcen, hS, hWU, Piece.hasTwists _ fun β hβ => hq.2 ⟨β, hβ⟩,
    (inferInstanceAs (IsEmpty Empty) : IsEmpty part.Inner), rfl, fun _ => rfl, fun _ => rfl,
    fun z hz => (hWpush z hz).1⟩
  · rw [one_smul, ← hvel j, hWR]
    refine hD.mfderivWithin_eq_of_eventually (footSlot_mem right j) (hγs j) ?_
      (mem_of_superset (Icc_mem_nhds (footSlot_mem right j).1 (footSlot_mem right j).2)
        fun ρ hρ => hray j ρ hρ)
    obtain ⟨h0, h1⟩ := hγwin j (aa j) (ha j)
    exact isOpen_stripWindow.mem_nhds
      ⟨lt_of_le_of_lt h0 (by norm_num), lt_of_le_of_lt h1 (by norm_num)⟩
  · intro j y hy
    have hj : j ≠ 2 := (hbd' j).1 (hy ▸ y.2.1)
    simp only [hcol]
    rw [if_neg hj]
    have hmem : ∀ ρ ∈ Icc (0 : ℝ) (5 / 2), W.rayCurve (fun j (_ : ℝ) => footAngle j) j ρ ∈
        (𝓡∂ 2).boundary X.carrier \ range X.bdryPt := fun ρ hρ =>
      ⟨(hbd j ρ hρ).2 (Or.inl hj), hnoins _ (hrayU j ρ hρ)⟩
    set g : Icc (0 : ℝ) (5 / 2) → ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt) := fun ρ =>
      ⟨W.rayCurve (fun j (_ : ℝ) => footAngle j) j ρ, hmem ρ ρ.2⟩
    have hcont : ContinuousOn (W.rayCurve (fun j (_ : ℝ) => footAngle j) j) (Icc 0 (5 / 2)) :=
      hWR ▸ hS.continuousOn_rayCurve j
    have hgc : Continuous g := hcont.domRestrict.subtype_mk _
    have : PreconnectedSpace (Icc (0 : ℝ) (5 / 2)) :=
      Subtype.preconnectedSpace isPreconnected_Icc
    have h0 : g ⟨0, le_rfl, by norm_num⟩ = ⟨q₀, hq⟩ := Subtype.ext <| by
      show W.rayCurve (fun j (_ : ℝ) => footAngle j) j 0 = q₀
      rw [← hcen]
      simp [Disc.rayCurve, Disc.centrePt]
    rw [show y = g ⟨aa j, ha j⟩ from Subtype.ext hy, hM', ← h0]
    exact congrArg (fun S => S.X)
      ((X.isLocallyConstant_segmentLabel.comp_continuous hgc).apply_eq_of_preconnectedSpace _ _)
  · intro j hj v hv
    have hj' := (hbd' j).1 hj
    have hpj : pts j ∈ stripWindow := Lp.pt_mem j
    obtain ⟨u, rfl⟩ := (LinearMap.injective_iff_surjective
      (f := (drawDeriv Φ stripWindow (pts j)).toLinearMap)).1 (hD.injective_drawDeriv hpj) v
    erw [← map_smul]
    refine (hpos _ hpj _ _).2 ?_
    have key : ∀ y : ℝ, |y| < 80 → pts j = !₂[10, y] → 0 < u 0 := by
      intro y hy hpy
      obtain ⟨L, hL0, hL1, hL⟩ := hc.mfderiv_depth_foot hr hφ₁ hf hb right hy
      have hneg : L u < 0 := by
        rw [← hL u, ← hpy]
        exact hv
      have hLu : L u = u 0 * L !₂[1, 0] := by
        conv_lhs => rw [show u = u 0 • !₂[1, 0] + u 1 • !₂[0, 1] by
          ext i; fin_cases i <;> simp]
        rw [map_add, map_smul, map_smul, hL1]
        simp
      by_contra hu
      rw [hLu] at hneg
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hu) hL0]
    fin_cases j
    · have := key _ (by norm_num [haa, footSlot]) (hγ0 (aa 0))
      simp [area, hvs, hout]
      linarith
    · have := key _ (by norm_num [haa, footSlot]) (hγ1 (aa 1))
      simp [area, hvs, hout]
      linarith
    · exact absurd rfl hj'
  · rw [himage]
    rintro _ ⟨p, hp, rfl⟩
    exact hgood p hp
  · intro x hx hxi
    rw [himage] at hxi
    obtain ⟨p, hp, hpx⟩ := hxi
    obtain ⟨hle, hcase⟩ := hmeet hx hp hpx.symm
    have hrayx : ∀ j ρ, ρ ∈ Icc (0 : ℝ) (5 / 2) → footSquare right p = γ j ρ →
        x = W.rayCurve (fun j (_ : ℝ) => footAngle j) j ρ := fun j ρ hρ e =>
      c.injective_push (hpx.symm.trans ((congrArg Φ e).trans (hray j ρ hρ).symm))
    have hv := (footSquare_mem right hp).2
    rw [← hh, ← hk'] at hcase
    rcases hcase with h10' | ⟨⟨hw, -⟩, hcurve⟩
    · rcases lt_trichotomy (footSquare right p 1) 0 with hs | hs | hs
      · refine Or.inr ⟨1, -(footSquare right p 1) / 20, ⟨by linarith, ?_⟩, hrayx 1 _ ?_ ?_⟩
        · show _ ≤ (1 / 20 : ℝ)
          linarith [(abs_le.1 hv).1]
        · constructor <;> linarith [(abs_le.1 hv).1]
        · rw [hγ1]
          ext i
          fin_cases i
          · simpa using h10'
          · simp
            ring
      · refine Or.inl (c.injective_push (hpx.symm.trans (Eq.trans ?_ hqpush.symm)))
        refine congrArg Φ ?_
        ext i
        fin_cases i
        · simpa using h10'
        · simpa using hs
      · refine Or.inr ⟨0, footSquare right p 1 / 20, ⟨by linarith, ?_⟩, hrayx 0 _ ?_ ?_⟩
        · show _ ≤ (1 / 20 : ℝ)
          linarith [(abs_le.1 hv).2]
        · constructor <;> linarith [(abs_le.1 hv).2]
        · rw [hγ0]
          ext i
          fin_cases i
          · simpa using h10'
          · simp
            ring
    · rcases hle.lt_or_eq with hlt | heq
      · refine Or.inr ⟨2, 10 - footSquare right p 0, ⟨by linarith, ?_⟩, hrayx 2 _ ?_ ?_⟩
        · show _ ≤ k' / 3
          linarith
        · constructor <;> linarith
        · rw [hγ2, sub_sub_cancel]
          ext i
          fin_cases i
          · simp
          · simpa using hcurve
      · refine Or.inl (c.injective_push (hpx.symm.trans (Eq.trans ?_ hqpush.symm)))
        refine congrArg Φ ?_
        ext i
        fin_cases i
        · simpa using heq
        · rw [heq, h10] at hcurve
          simpa using hcurve
  · intro j ρ hρ
    refine Or.inl ⟨(), ?_⟩
    show c.push _ ∈ (Φ ∘ footSquare right) '' unitSquare
    rw [hray j ρ ⟨hρ.1, hρ.2.trans (ha j).2⟩, image_comp]
    refine mem_image_of_mem _ ?_
    suffices hmem : γ j ρ 0 ∈ Icc (10 - 2 * k' / 3) (10 + k' / 3) ∧ |γ j ρ 1| ≤ 1 by
      obtain ⟨p, hp, e⟩ := exists_footSquare_eq right hmem.1 hmem.2
      exact ⟨p, hp, e⟩
    fin_cases j
    · have hρ' : ρ ≤ 1 / 20 := hρ.2
      simp [hγ0]
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rw [abs_of_nonneg hρ.1]
      linarith
    · have hρ' : ρ ≤ 1 / 20 := hρ.2
      simp [hγ1]
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rw [abs_of_nonneg hρ.1]
      linarith
    · have hρ' : ρ ≤ k' / 3 := hρ.2
      simp [hγ2]
      refine ⟨⟨by linarith, by linarith [hρ.1]⟩, ?_⟩
      rcases hρ'.lt_or_eq with hlt | rfl
      · obtain ⟨h1, h2⟩ := hin (10 - ρ) ⟨by linarith, by linarith [hρ.1]⟩
        exact abs_le.2 ⟨h1.le, h2.le⟩
      · simp [hhA]
  · simp [hkd, hM', hcol, part, Lp, PlanePart.toLocalPart, CouponKind.bottom]
  · simp [hkd, hM', hcol, part, Lp, PlanePart.toLocalPart, CouponKind.top]
  · intro d i j hi
    change ([Sum.inr 2, Sum.inr 0] : List (Empty ⊕ Fin 3))[i]? = some (Sum.inr j) at hi
    rcases i with _ | _ | i <;> simp at hi
    · subst hi
      exact ⟨⟨fun _ h => (hbd' 2).1 h rfl, fun _ => trivial⟩, by simp [hkd, part, Lp,
        PlanePart.toLocalPart]⟩
    · subst hi
      refine ⟨⟨fun h => absurd h ?_, fun h => absurd ((hbd' 0).2 (by decide)) h⟩, ?_⟩ <;>
        simp [hkd, part, Lp, PlanePart.toLocalPart, CouponKind.RunsToEdge]
  · intro j hj
    obtain rfl : j = 1 := by simpa [hout] using hj
    exact ⟨(), fun _ => ⟨Or.inl ⟨_, rfl⟩, rfl⟩, fun h => absurd ((hbd' 1).2 (by decide)) h⟩
  · obtain rfl : y = ⟨q₀, hq⟩ := by simpa [hkd, part, Lp, PlanePart.toLocalPart, eq_comm] using hy
    show c.proj (Φ (footSquare right (2 / 3, 1 / 2))) = q₀
    rw [show footSquare right (2 / 3, 1 / 2) = !₂[10, 0] by
      obtain ⟨e0, e1⟩ := footSquare_apply right (2 / 3, 1 / 2)
      ext i
      fin_cases i
      · refine e0.trans ?_
        show _ = (10 : ℝ)
        ring
      · refine e1.trans ?_
        norm_num, show Φ !₂[10, 0] = c.push q₀ from hqpush.symm]
    exact (c.push_boundary hqb).2
  · rw [hplaque]
    exact hc.fills_footSquare hr hφ₁ hf hb hG he right

end IsChordCollar

end DefectTQFT.FRS

end
