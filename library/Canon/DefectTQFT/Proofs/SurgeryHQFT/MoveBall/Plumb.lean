/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ColumnGaps
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.DrawnBranches

/-!
# Systems that stand plumb in a column of bands

In a column of bands a system stands plumb when every leg away from the band of its cell is
vertical over one place of the plane, and in the band it stays on the side of its port, no farther
along the direction of the band than that place.  When the legs moreover rise with their
directions, each leg is one
branch of the drawing, and two strands are seen at one place only where two verticals cross.

## Main definitions

* `DefectTQFT.TetraSystem.IsPlumbed`: standing plumb.
* `DefectTQFT.TetraSystem.IsRising`: the legs rise with their directions.
* `DefectTQFT.TetraSystem.IsDrawnBy.risingBranch`: the branch of a leg.

## Main results

* `DefectTQFT.TetraSystem.IsDrawnBy.along_eq_zero_of_same_place`: the double points.
* `DefectTQFT.TetraSystem.IsDrawnBy.sidePlace_lt_of_along`,
  `DefectTQFT.TetraSystem.IsDrawnBy.depth_sub_of_same_place`: order and depth at a height.
* `DefectTQFT.TetraSystem.IsDrawnBy.isRowOf_risingBranch`: the rows.
* `DefectTQFT.TetraSystem.IsDrawnBy.deriv_height_ne_zero`: nothing is horizontal.
* `DefectTQFT.TetraSystem.IsDrawnBy.hasSlabValue_crossing_risingBranch`: the slab of a crossing.
* `DefectTQFT.TetraSystem.IsDrawnBy.isCoveredBy_risingBranch`: the legs cover the drawing.
-/

open Set Function CategoryTheory MonoidalCategory RibbonGraphB Autonomous
open TangleB.RibbonCat (signedObj)
open DefectTQFT.MoveBall (Bands EndTurns bandHeight)

universe v u

noncomputable section

namespace DefectTQFT.TetraSystem

variable {K : Set (ℝ × ℝ × ℝ)} (T : TetraSystem K (Subtype.val ⁻¹' frontier K))

/-- The point of space of a point of a leg. -/
def legSpace (c : Fin T.card × Fin 4) (u : ℝ) : ℝ × ℝ × ℝ :=
  T.spaceChart c.1 (DualModel.leg c.2 u)

/-- The parameters of a leg up to its end or its cut. -/
def legTimes (cut : Fin T.card × Fin 4 → ℝ) (c : Fin T.card × Fin 4) : Set ℝ :=
  {u ∈ Icc (0 : ℝ) 1 | T.mate c = none → u ≤ cut c}

/-- **A system stands plumb in a column of bands**: away from the band of its cell a leg is
vertical over its spot, in the band it is seen strictly on the side of its port, and along the
direction of the band it is no farther from the centre than its spot. -/
structure IsPlumbed (b : Bands) (E : EndTurns) (cut : Fin T.card × Fin 4 → ℝ)
    (band : Fin T.card → Fin 5) (spot : Fin T.card × Fin 4 → ℝ × ℝ) : Prop where
  band_injective : Function.Injective band
  plumb : ∀ c, ∀ u ∈ T.legTimes cut c,
    1 / 50 ≤ |(T.legSpace c u).2.2 - bandHeight (band c.1)| →
      T.legSpace c u = ((spot c).1, (spot c).2, (T.legSpace c u).2.2)
  near : ∀ c, ∀ u ∈ T.legTimes cut c,
    |(T.legSpace c u).2.2 - bandHeight (band c.1)| < 1 / 50 →
      0 < DualModel.side c.2 * (b.shape.sidePlace (T.legSpace c u) -
        b.port (bandHeight (band c.1)) (b.centre (band c.1))) ∧
      |b.along (bandHeight (band c.1))
          (((T.legSpace c u).1, (T.legSpace c u).2.1) - b.centre (band c.1))| ≤
        |b.along (bandHeight (band c.1)) (spot c - b.centre (band c.1))|
  start : ∀ c, |(T.legSpace c 0).2.2 - bandHeight (band c.1)| < 1 / 50
  seen : ∀ c, ∀ u ∈ T.legTimes cut c,
    (b.shape.turnedRead E (T.legSpace c u)).2.1 = b.shape.sidePlace (T.legSpace c u)

/-- **The legs rise with their directions** in a reading. -/
def IsRising (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (cut : Fin T.card × Fin 4 → ℝ) : Prop :=
  ∀ c, ∀ u ∈ T.legTimes cut c, u < 1 → 0 < outward (T.outgoing c) * deriv (T.legHeight f c) u

variable {T} {C : Type u} [Category.{v} C] [MonoidalCategory C] {d : T.DualData C}
  {A B : Boundary C} {cut : Fin T.card × Fin 4 → ℝ}

/-- A curve that is up to a point a function of its height stands still where its height
does. -/
theorem eq_zero_of_eventuallyEq_comp_height {γ φ : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {w₀ : ℝ}
    (hγ : HasDerivAt γ v w₀) (hφ : Differentiable ℝ φ)
    (he : ∀ᶠ w in nhdsWithin w₀ (Iic w₀), γ w = φ (γ w).2.2) (h0 : v.2.2 = 0) : v = 0 := by
  have hz : HasDerivAt (fun w => (γ w).2.2) v.2.2 w₀ :=
    (hasFDerivAt_snd.comp_hasDerivAt w₀ (hasFDerivAt_snd.comp_hasDerivAt w₀ hγ) :)
  have hrhs : HasDerivAt (fun w => φ (γ w).2.2) (v.2.2 • deriv φ (γ w₀).2.2) w₀ :=
    (hφ _).hasDerivAt.scomp (h := fun w => (γ w).2.2) w₀ hz
  rw [(uniqueDiffOn_Iic w₀ w₀ self_mem_Iic).eq_deriv _ hγ.hasDerivWithinAt
    (hrhs.hasDerivWithinAt.congr_of_eventuallyEq he (he.self_of_nhdsWithin self_mem_Iic)),
    h0, zero_smul]

namespace IsDrawnBy

section Rising

variable {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (h : T.IsDrawnBy f cut d A B) (hr : T.IsRising f cut)

/-- The last parameter of a leg in the drawing. -/
def legEnd (c : Fin T.card × Fin 4) : ℝ :=
  (T.mate c).elim (cut c) fun _ => 1

include h

theorem legEnd_mem (c : Fin T.card × Fin 4) :
    0 < legEnd (cut := cut) c ∧ legEnd (cut := cut) c ∈ T.legTimes cut c := by
  cases hm : T.mate c with
  | none =>
    have := h.cut_mem c hm
    simp [legEnd, legTimes, hm, this.1, this.1.le, this.2.le]
  | some b => simp [legEnd, legTimes, hm]

theorem mem_legTimes_iff (c : Fin T.card × Fin 4) {u : ℝ} :
    u ∈ T.legTimes cut c ↔ u ∈ Icc 0 (legEnd (cut := cut) c) := by
  cases hm : T.mate c with
  | none =>
    have := h.cut_mem c hm
    simp only [legTimes, legEnd, hm, Option.elim, mem_ofPred_eq, mem_Icc, forall_true_left]
    exact ⟨fun hu => ⟨hu.1.1, hu.2⟩, fun hu => ⟨⟨hu.1, hu.2.trans this.2.le⟩, hu.2⟩⟩
  | some b => simp [legTimes, legEnd, hm]

include hr

variable [RightRigidCategory C]

/-- **The branch of a leg.** -/
def risingBranch (c : Fin T.card × Fin 4) : h.drawing.Branch :=
  h.legBranch c (h.legEnd_mem c).1 le_rfl (h.legEnd_mem c).2.1.2 (h.legEnd_mem c).2.2
    (T.outgoing c) fun u hu => hr c u ((h.mem_legTimes_iff c).2 (Ioo_subset_Icc_self hu))
      (hu.2.trans_le (h.legEnd_mem c).2.1.2)

/-- Every branch of a leg points up. -/
theorem sign_risingBranch (c : Fin T.card × Fin 4) : (h.risingBranch hr c).sign = true := by
  rw [risingBranch, sign_legBranch]
  exact beq_self_eq_true _

theorem colour_risingBranch (c : Fin T.card × Fin 4) :
    h.drawing.colouring.ribbon (h.risingBranch hr c).ribbon = d.obj c :=
  h.colour_legBranch c _ _ _ _ _ _

theorem bottom_risingBranch (c : Fin T.card × Fin 4) : (h.risingBranch hr c).bottom =
    T.legHeight f c (if T.outgoing c then 0 else legEnd (cut := cut) c) :=
  h.bottom_legBranch c _ _ _ _ _ _

theorem top_risingBranch (c : Fin T.card × Fin 4) : (h.risingBranch hr c).top =
    T.legHeight f c (if T.outgoing c then legEnd (cut := cut) c else 0) :=
  h.top_legBranch c _ _ _ _ _ _

/-- A point of the branch of a leg is the point of the leg. -/
theorem exists_point_risingBranch (c : Fin T.card × Fin 4) {s : ℝ}
    (hs : s ∈ Icc (h.risingBranch hr c).start (h.risingBranch hr c).stop) :
    ∃ u ∈ T.legTimes cut c, s = T.readParam cut c u ∧
      h.drawing.strand (h.risingBranch hr c).ribbon s = f (T.legSpace c u) := by
  obtain ⟨u, hu, rfl⟩ := (h.mem_legBranch_iff c _ _ _ _ _ _).1 hs
  have hu' := (h.mem_legTimes_iff c).2 hu
  exact ⟨u, hu', rfl, (h.strand_readParam c hu'.1 hu'.2).2⟩

/-- **The legs cover the drawing.** -/
theorem isCoveredBy_risingBranch : h.drawing.IsCoveredBy 0 1 (h.risingBranch hr) :=
  h.isCoveredBy_drawing _ fun c u hu hle _ => ⟨c, rfl,
    (h.mem_legBranch_iff c _ _ _ _ _ _).2 ⟨u, (h.mem_legTimes_iff c).1 ⟨hu, hle⟩, rfl⟩⟩

omit [RightRigidCategory C] in
/-- The height on a rising leg is monotone up to its end. -/
theorem strictMonoOn_legHeight (c : Fin T.card × Fin 4) :
    StrictMonoOn (fun u => outward (T.outgoing c) * T.legHeight f c u) (T.legTimes cut c) := by
  have hset : T.legTimes cut c = Icc 0 (legEnd (cut := cut) c) :=
    ext fun u => h.mem_legTimes_iff c
  rw [hset]
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ fun u hu => ?_
  · intro u hu
    obtain ⟨k, l, -, hkl⟩ := readParam_affine (cut := cut) h.cut_mem c
    have hu' := (h.mem_legTimes_iff c).2 hu
    have hcont : Continuous fun u => outward (T.outgoing c) *
        (h.strand (T.arcEquiv (T.arcOf c)) (k * u + l)).2.2 :=
      continuous_const.mul ((continuous_snd.comp continuous_snd).comp
        ((h.contDiff_strand _).continuous.comp (by fun_prop)))
    refine hcont.continuousWithinAt.congr (fun w hw => ?_) ?_
    · have hw' := (h.mem_legTimes_iff c).2 hw
      rw [← hkl, (h.strand_readParam c hw'.1 hw'.2).2]
      rfl
    · rw [← hkl, (h.strand_readParam c hu'.1 hu'.2).2]
      rfl
  · rw [interior_Icc] at hu
    rw [deriv_const_mul_field]
    exact hr c u ((h.mem_legTimes_iff c).2 (Ioo_subset_Icc_self hu))
      (hu.2.trans_le (h.legEnd_mem c).2.1.2)

omit [RightRigidCategory C] in
/-- The legs of one cell to one side leave its coupon to different sides in height. -/
theorem legHeight_ne_of_port {c c' : Fin T.card × Fin 4} (ht : c.1 = c'.1) (hne : c.2 ≠ c'.2)
    (hside : DualModel.side c.2 = DualModel.side c'.2) {u u' : ℝ} (hu : u ∈ T.legTimes cut c)
    (hu' : u' ∈ T.legTimes cut c') : T.legHeight f c u ≠ T.legHeight f c' u' := by
  have hup : T.outgoing c = !T.outgoing c' := by
    obtain ⟨t, j⟩ := c
    obtain ⟨t', j'⟩ := c'
    obtain rfl : t = t' := ht
    revert hne hside
    fin_cases j <;> fin_cases j' <;> cases hp : T.positive t <;>
      simp [outgoing, hp, DualModel.side, DualModel.isUpper] <;> norm_num
  have hle : ∀ (c : Fin T.card × Fin 4) (u : ℝ), u ∈ T.legTimes cut c →
      outward (T.outgoing c) * T.legHeight f c 0 ≤ outward (T.outgoing c) * T.legHeight f c u :=
    fun c u hu => (h.strictMonoOn_legHeight hr c).monotoneOn
      ((h.mem_legTimes_iff c).2 (left_mem_Icc.2 (h.legEnd_mem c).1.le)) hu hu.1.1
  have hbase : ∀ c, T.legHeight f c 0 =
      (T.readSquare f c.1 (level (T.outgoing c), level (T.outgoing c))).2.2 := by
    intro c
    have hp : (DualModel.port c.2, level (T.outgoing c)) ∈ unitSquare := by
      refine ⟨?_, by cases T.outgoing c <;> simp [level]⟩
      generalize c.2 = j
      fin_cases j <;> norm_num [DualModel.port, DualModel.side]
    have hd : (level (T.outgoing c), level (T.outgoing c)) ∈ unitSquare := by
      cases T.outgoing c <;> simp [unitSquare, level]
    have e : T.legHeight f c 0 =
        (T.readSquare f c.1 (DualModel.port c.2, level (T.outgoing c))).2.2 := by
      rw [legHeight, readSquare, DualModel.leg_zero]
      cases hq' : T.positive c.1 <;> cases hu' : DualModel.isUpper c.2 <;>
        simp [outgoing, hq', hu', level]
    rw [e, (h.upright c.1).2.2 _ hp, (h.upright c.1).2.2 _ hd]
    rfl
  have h₁ := hle c u hu
  have h₂ := hle c' u' hu'
  have hlt := (h.upright c.1).2.1
  intro e
  rw [hbase] at h₁ h₂
  rw [← ht, ← e] at h₂
  rw [hup] at h₁
  cases hc : T.outgoing c' <;> simp [hc, outward, level] at h₁ h₂ <;> linarith

end Rising

variable {b : Bands} {E : EndTurns}

/-- At a common face away from a height where it stands over one place of the plane a ribbon is
not horizontal. -/
theorem deriv_height_ne_zero_face (h : T.IsDrawnBy (b.shape.turnedRead E) cut d A B)
    (c : Fin T.card × Fin 4) (hm : T.mate c ≠ none) (p : ℝ × ℝ) (m : ℝ)
    (hface : 1 / 50 < |(T.legSpace c 1).2.2 - m|)
    (hvert : ∀ w ∈ Icc (0 : ℝ) 1, 1 / 50 ≤ |(T.legSpace c w).2.2 - m| →
      T.legSpace c w = (p.1, p.2, (T.legSpace c w).2.2)) :
    (deriv (h.strand (T.arcEquiv (T.arcOf c))) (T.readParam cut c 1)).2.2 ≠ 0 := by
  intro h0
  obtain ⟨k, l, hk, hkl⟩ := readParam_affine (cut := cut) h.cut_mem c
  have hk₀ : k ≠ 0 := fun e => by simp [e] at hk
  have hv := (h.contDiff_strand (T.arcEquiv (T.arcOf c))).differentiable (by simp)
  have hin : HasDerivAt (fun w => h.strand (T.arcEquiv (T.arcOf c)) (k * w + l))
      (k • deriv (h.strand (T.arcEquiv (T.arcOf c))) (k * 1 + l)) 1 :=
    (hv _).hasDerivAt.scomp 1
      (by simpa using ((hasDerivAt_id (1 : ℝ)).const_mul k).add_const l)
  have hpt : ∀ w ∈ Icc (0 : ℝ) 1, h.strand (T.arcEquiv (T.arcOf c)) (k * w + l) =
      b.shape.turnedRead E (T.legSpace c w) := fun w hw => by
    rw [← hkl]
    exact (h.strand_readParam c hw fun hn => absurd hn hm).2
  let φ : ℝ → ℝ × ℝ × ℝ := fun x =>
    b.shape.turnedRead E (p.1, p.2, b.shape.levelHomeomorph.symm x)
  have hφ : Differentiable ℝ φ :=
    ((contDiffOn_univ.1 (b.shape.isPositiveMap_turnedRead E).contDiffOn).differentiable
      (by simp)).comp ((differentiable_const _).prodMk ((differentiable_const _).prodMk
        (b.shape.contDiff_levelHomeomorph_symm.differentiable (by simp))))
  rw [hkl] at h0
  have key : deriv (h.strand (T.arcEquiv (T.arcOf c))) (k * 1 + l) = 0 := by
    refine (smul_eq_zero.1 (?_ : k • _ = (0 : ℝ × ℝ × ℝ))).resolve_left hk₀
    refine eq_zero_of_eventuallyEq_comp_height hin hφ ?_
      ((congrArg (k * ·) h0).trans (mul_zero k))
    have hcont : ContinuousWithinAt (fun w => (T.legSpace c w).2.2) (Iic 1) 1 := by
      refine ((b.shape.levelHomeomorph.symm.continuous.comp
        ((continuous_snd.comp continuous_snd).comp (hv.continuous.comp
          (by fun_prop : Continuous fun w : ℝ => k * w + l)))).continuousWithinAt
        ).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [Icc_mem_nhdsLE (show (0 : ℝ) < 1 by norm_num)] with w hw
        exact ((congrArg (fun x : ℝ × ℝ × ℝ => b.shape.levelHomeomorph.symm x.2.2)
          (hpt w hw)).trans (b.shape.symm_level _)).symm
      · exact ((congrArg (fun x : ℝ × ℝ × ℝ => b.shape.levelHomeomorph.symm x.2.2)
          (hpt 1 ⟨zero_le_one, le_rfl⟩)).trans (b.shape.symm_level _)).symm
    filter_upwards [(continuous_abs.continuousAt.comp_continuousWithinAt
        (hcont.sub continuousWithinAt_const)).eventually
          (lt_mem_nhds hface),
      Icc_mem_nhdsLE (show (0 : ℝ) < 1 by norm_num)] with w hfar hw
    rw [hpt w hw]
    show _ = b.shape.turnedRead E
      (_, _, b.shape.levelHomeomorph.symm (b.shape.level (T.legSpace c w).2.2))
    rw [b.shape.symm_level, ← hvert w hw hfar.le]
  exact h.immersed _ (by rw [← hkl]; exact (h.strand_readParam c ⟨zero_le_one, le_rfl⟩
      fun hn => absurd hn hm).1) (congrArg Prod.snd key)

variable {band : Fin T.card → Fin 5}
  {spot : Fin T.card × Fin 4 → ℝ × ℝ} (hp : T.IsPlumbed b E cut band spot)
include hp

/-- Two verticals of one height in the order of their pairings with the direction. -/
theorem sidePlace_lt_of_along {c c' : Fin T.card × Fin 4} {u u' z : ℝ}
    (hu : u ∈ T.legTimes cut c) (hu' : u' ∈ T.legTimes cut c') (hz : (T.legSpace c u).2.2 = z)
    (hz' : (T.legSpace c' u').2.2 = z) (hfar : 1 / 50 ≤ |z - bandHeight (band c.1)|)
    (hfar' : 1 / 50 ≤ |z - bandHeight (band c'.1)|)
    (halong : b.along z (spot c - spot c') < 0) :
    (b.shape.turnedRead E (T.legSpace c u)).2.1 <
      (b.shape.turnedRead E (T.legSpace c' u')).2.1 := by
  rw [hp.seen c u hu, hp.seen c' u' hu', hp.plumb c u hu (hz.symm ▸ hfar),
    hp.plumb c' u' hu' (hz'.symm ▸ hfar'), hz, hz']
  linarith [b.sidePlace_sub (spot c) (spot c') z]

/-- **A crossing of two verticals**: between the ends, the one with the greater pairing with the
direction at a right angle is nearer to the viewer. -/
theorem depth_sub_of_same_place {c c' : Fin T.card × Fin 4} {u u' z : ℝ}
    (hu : u ∈ T.legTimes cut c) (hu' : u' ∈ T.legTimes cut c') (hz : (T.legSpace c u).2.2 = z)
    (hz' : (T.legSpace c' u').2.2 = z) (hfar : 1 / 50 ≤ |z - bandHeight (band c.1)|)
    (hfar' : 1 / 50 ≤ |z - bandHeight (band c'.1)|) (hmid : z ∈ Icc (17 / 40 : ℝ) (143 / 40))
    (halong : b.along z (spot c - spot c') = 0) :
    (b.shape.turnedRead E (T.legSpace c u)).1 - (b.shape.turnedRead E (T.legSpace c' u')).1 =
      b.aside z (spot c - spot c') / 256 := by
  rw [hp.plumb c u hu (hz.symm ▸ hfar), hp.plumb c' u' hu' (hz'.symm ▸ hfar'), hz, hz',
    b.turnedRead_middle E hmid, b.turnedRead_middle E hmid]
  refine b.read_sub ?_
  linarith [b.sidePlace_sub (spot c) (spot c') z]

variable (h : T.IsDrawnBy (b.shape.turnedRead E) cut d A B)
  (hr : T.IsRising (b.shape.turnedRead E) cut)
include h hr

/-- **The double points**: two points of the legs seen at one place are one point of space, or
two verticals that cross at their height. -/
theorem along_eq_zero_of_same_place
    (hclear : ∀ c c', c.1 ≠ c'.1 → ∀ u' ∈ T.legTimes cut c',
      |(T.legSpace c' u').2.2 - bandHeight (band c.1)| < 1 / 50 →
        |b.along (bandHeight (band c.1)) (spot c - b.centre (band c.1))| <
          |b.along (bandHeight (band c.1)) (spot c' - b.centre (band c.1))|)
    {c c' : Fin T.card × Fin 4} {u u' : ℝ} (hu : u ∈ T.legTimes cut c)
    (hu' : u' ∈ T.legTimes cut c')
    (he : (b.shape.turnedRead E (T.legSpace c u)).2 =
      (b.shape.turnedRead E (T.legSpace c' u')).2) :
    T.legSpace c u = T.legSpace c' u' ∨
      spot c ≠ spot c' ∧ (T.legSpace c u).2.2 = (T.legSpace c' u').2.2 ∧
      1 / 50 ≤ |(T.legSpace c u).2.2 - bandHeight (band c.1)| ∧
      1 / 50 ≤ |(T.legSpace c' u').2.2 - bandHeight (band c'.1)| ∧
      b.along (T.legSpace c u).2.2 (spot c - spot c') = 0 := by
  have hz : (T.legSpace c u).2.2 = (T.legSpace c' u').2.2 :=
    b.shape.strictMono_level.injective (congrArg Prod.snd he)
  have hX : b.shape.sidePlace (T.legSpace c u) = b.shape.sidePlace (T.legSpace c' u') := by
    rw [← hp.seen c u hu, ← hp.seen c' u' hu']
    exact congrArg Prod.fst he
  have hcon : ∀ c c' u u', c.1 ≠ c'.1 → u ∈ T.legTimes cut c → u' ∈ T.legTimes cut c' →
      (T.legSpace c u).2.2 = (T.legSpace c' u').2.2 →
      b.shape.sidePlace (T.legSpace c u) = b.shape.sidePlace (T.legSpace c' u') →
      |(T.legSpace c u).2.2 - bandHeight (band c.1)| < 1 / 50 →
      1 / 50 ≤ |(T.legSpace c' u').2.2 - bandHeight (band c'.1)| → False := by
    intro c c' u u' ht hu hu' hz hX hn hn'
    have hfar := hp.plumb c' u' hu' hn'
    have hsub := b.sidePlace_sub ((T.legSpace c u).1, (T.legSpace c u).2.1) (spot c')
      (T.legSpace c u).2.2
    rw [show ((spot c').1, (spot c').2, (T.legSpace c u).2.2) = T.legSpace c' u' by
      rw [hz]; exact hfar.symm] at hsub
    have hal : ∀ v, b.along (T.legSpace c u).2.2 v = b.along (bandHeight (band c.1)) v := by
      intro v
      simp only [Bands.along, b.dirAt_band (hn.le.trans (by norm_num : (1 : ℝ) / 50 ≤ 1 / 25)),
        b.dirAt_band (show |bandHeight (band c.1) - bandHeight (band c.1)| ≤ 1 / 25 by simp)]
    rw [hal, hX, sub_self] at hsub
    have e : b.along (bandHeight (band c.1)) (spot c' - b.centre (band c.1)) =
        b.along (bandHeight (band c.1))
          (((T.legSpace c u).1, (T.legSpace c u).2.1) - b.centre (band c.1)) := by
      simp only [Bands.along, Prod.fst_sub, Prod.snd_sub] at hsub ⊢
      linarith
    have := hclear c c' ht u' hu' (hz ▸ hn)
    rw [e] at this
    exact absurd ((hp.near c u hu hn).2) (not_le.2 this)
  by_cases hn : |(T.legSpace c u).2.2 - bandHeight (band c.1)| < 1 / 50 <;>
    by_cases hn' : |(T.legSpace c' u').2.2 - bandHeight (band c'.1)| < 1 / 50
  · have hk : band c.1 = band c'.1 := by
      obtain ⟨a₀, a₁⟩ := abs_lt.1 hn
      obtain ⟨b₀, b₁⟩ := abs_lt.1 (hz.symm ▸ hn')
      revert a₀ a₁ b₀ b₁
      generalize band c.1 = k, band c'.1 = k', (T.legSpace c u).2.2 = z
      intro a₀ a₁ b₀ b₁
      fin_cases k <;> fin_cases k' <;>
        first
          | rfl
          | (exfalso; norm_num [bandHeight] at a₀ a₁ b₀ b₁; linarith)
    have ht : c.1 = c'.1 := hp.band_injective hk
    by_cases hj : c.2 = c'.2
    · obtain rfl : c = c' := Prod.ext ht hj
      refine Or.inl (congrArg (T.legSpace c) ?_)
      refine (h.strictMonoOn_legHeight hr c).injOn hu hu' ?_
      exact congrArg (fun x => outward (T.outgoing c) * x)
        (congrArg (fun x : ℝ × ℝ => x.2) he)
    · exfalso
      have h₁ := (hp.near c u hu hn).1
      have h₂ := (hp.near c' u' hu' hn').1
      rw [← hk, ← hX] at h₂
      refine h.legHeight_ne_of_port hr ht hj ?_ hu hu' (congrArg (fun x : ℝ × ℝ => x.2) he)
      revert h₁ h₂
      generalize c.2 = j, c'.2 = j'
      intro h₁ h₂
      fin_cases j <;> fin_cases j' <;> simp [DualModel.side] at h₁ h₂ ⊢ <;> linarith
  · by_cases ht : c.1 = c'.1
    · exact absurd (ht ▸ hz ▸ hn) hn'
    exact (hcon c c' u u' ht hu hu' hz hX hn (not_lt.1 hn')).elim
  · by_cases ht : c'.1 = c.1
    · exact absurd (ht ▸ hz.symm ▸ hn') hn
    exact (hcon c' c u' u ht hu' hu hz.symm hX.symm hn' (not_lt.1 hn)).elim
  · have e := hp.plumb c u hu (not_lt.1 hn)
    have e' := hp.plumb c' u' hu' (not_lt.1 hn')
    by_cases hs : spot c = spot c'
    · exact Or.inl (e.trans (by rw [hs, hz, ← e']))
    refine Or.inr ⟨hs, hz, not_lt.1 hn, not_lt.1 hn', ?_⟩
    have := b.sidePlace_sub (spot c) (spot c') (T.legSpace c u).2.2
    rw [← e] at this
    rw [hz, ← e', hX, sub_self] at this
    rw [hz]
    linarith

variable [RightRigidCategory C]

/-- **A row of the drawing at a height outside the bands**: the legs that cross it, ordered by
their pairings with the direction. -/
theorem isRowOf_risingBranch {z : ℝ} (hz : MoveBall.columnLevel z ∈ Icc (0 : ℝ) 1) {n : ℕ}
    (e : Fin n → Fin T.card × Fin 4)
    (hcross : ∀ i, (h.risingBranch hr (e i)).Crosses (MoveBall.columnLevel z))
    (hoff : ∀ c, c ∉ range e → MoveBall.columnLevel z ∉
      Icc (h.risingBranch hr c).bottom (h.risingBranch hr c).top)
    (hfar : ∀ i, 1 / 50 ≤ |z - bandHeight (band (e i).1)|)
    (hord : ∀ i j, i < j → b.along z (spot (e i) - spot (e j)) < 0) :
    h.drawing.IsRowOf (MoveBall.columnLevel z) (h.risingBranch hr ∘ e) := by
  refine (h.isCoveredBy_risingBranch hr).isRowOf hz e hcross hoff
    fun i j hij s hs s' hs' hzs hzs' => ?_
  obtain ⟨u, hu, -, hpt⟩ := h.exists_point_risingBranch hr (e i) hs
  obtain ⟨u', hu', -, hpt'⟩ := h.exists_point_risingBranch hr (e j) hs'
  simp only [Diagram.Branch.height] at hzs hzs'
  rw [hpt] at hzs ⊢
  rw [hpt'] at hzs' ⊢
  exact sidePlace_lt_of_along hp hu hu' (b.shape.strictMono_level.injective hzs)
    (b.shape.strictMono_level.injective hzs') (hfar i) (hfar j) (hord i j hij)

omit [RightRigidCategory C] in
/-- **A rising system that stands plumb is nowhere horizontal**: at a common face outside the
band the ribbon is vertical, and it is immersed. -/
theorem deriv_height_ne_zero
    (hface : ∀ c, T.mate c ≠ none →
      1 / 50 < |(T.legSpace c 1).2.2 - bandHeight (band c.1)|)
    (r : Fin T.dualGraph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (deriv (h.strand r) s).2.2 ≠ 0 := by
  intro h0
  obtain ⟨c, u, hu, hle, -, rfl, rfl⟩ := h.exists_point r hs
  rcases hu.2.lt_or_eq with hlt | rfl
  · obtain ⟨k, hk, e⟩ := h.exists_deriv_height c ⟨hu.1, hlt⟩ hle
    have hd := hr c u ⟨hu, hle⟩ hlt
    rw [e] at h0
    rcases mul_eq_zero.1 h0 with e' | e'
    · simp [e'] at hk
    · simp [e'] at hd
  cases hm : T.mate c with
  | none => linarith [hle hm, (h.cut_mem c hm).2]
  | some a =>
    exact h.deriv_height_ne_zero_face c (by simp [hm]) (spot c) _ (hface c (by simp [hm]))
      (fun w hw hfar => hp.plumb c w ⟨hw, fun hn => by simp [hm] at hn⟩ hfar) h0

/-- **Who is in front in a slab away from the bands**: where two branches of a row are seen at
one place, the pairing at a right angle to the direction tells. -/
theorem front_risingBranch {z z' : ℝ} {n : ℕ} {e : Fin n → Fin T.card × Fin 4}
    (hfar : ∀ i, ∀ x ∈ Icc z z', 1 / 50 ≤ |x - bandHeight (band (e i).1)|)
    (q : Fin n → Fin n → Prop)
    (hpair : ∀ i i', i ≠ i' → ∀ x ∈ Icc z z', b.along x (spot (e i) - spot (e i')) = 0 →
      x ∈ Icc (17 / 40 : ℝ) (143 / 40) ∧ (b.aside x (spot (e i) - spot (e i')) < 0 → q i i'))
    (i i' : Fin n) (s : ℝ)
    (hs : s ∈ Icc (h.risingBranch hr (e i)).start (h.risingBranch hr (e i)).stop) (s' : ℝ)
    (hs' : s' ∈ Icc (h.risingBranch hr (e i')).start (h.risingBranch hr (e i')).stop)
    (hz : (h.risingBranch hr (e i)).height s ∈
      Icc (MoveBall.columnLevel z) (MoveBall.columnLevel z'))
    (heq : (h.drawing.strand (h.risingBranch hr (e i)).ribbon s).2 =
      (h.drawing.strand (h.risingBranch hr (e i')).ribbon s').2)
    (hlt' : (h.drawing.strand (h.risingBranch hr (e i)).ribbon s).1 <
      (h.drawing.strand (h.risingBranch hr (e i')).ribbon s').1) : q i i' := by
  obtain ⟨u, hu, -, hpt⟩ := h.exists_point_risingBranch hr (e i) hs
  obtain ⟨u', hu', -, hpt'⟩ := h.exists_point_risingBranch hr (e i') hs'
  simp only [Diagram.Branch.height, hpt, hpt'] at hz heq hlt'
  have hne : i ≠ i' := fun e' => by
    subst e'
    have := (h.risingBranch hr (e i)).injOn hs hs' (by
      simp only [Diagram.Branch.height, hpt, hpt', heq])
    subst this
    rw [hpt.symm.trans hpt'] at hlt'
    exact lt_irrefl _ hlt'
  set x := (T.legSpace (e i) u).2.2
  have hx' : (T.legSpace (e i') u').2.2 = x :=
    (b.shape.strictMono_level.injective (congrArg Prod.snd heq)).symm
  have hx : x ∈ Icc z z' :=
    ⟨b.shape.strictMono_level.le_iff_le.1 hz.1, b.shape.strictMono_level.le_iff_le.1 hz.2⟩
  have halong : b.along x (spot (e i) - spot (e i')) = 0 := by
    have h₁ := congrArg Prod.fst heq
    rw [hp.seen _ _ hu, hp.seen _ _ hu', hp.plumb _ _ hu (hfar i x hx),
      hp.plumb _ _ hu' (hx'.symm ▸ hfar i' x hx), hx'] at h₁
    linarith [b.sidePlace_sub (spot (e i)) (spot (e i')) x]
  obtain ⟨hmid, hspec⟩ := hpair i i' hne x hx halong
  refine hspec ?_
  have := depth_sub_of_same_place hp hu hu' rfl hx' (hfar i x hx) (hfar i' x hx) hmid halong
  linarith

/-- **A slab with one crossing of neighbours**, away from the bands: only where two verticals
have equal pairings is anything seen at one place. -/
theorem hasSlabValue_crossing_risingBranch [Preadditive C] [MonoidalPreadditive C]
    [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {hθ : TensorCat.IsRibbon θ} {W : Finset (ℝ × ℝ)}
    {L : Set ℝ} {z z' : ℝ} (hlt : z < z') {n m : ℕ} {e : Fin n → Fin T.card × Fin 4}
    {e' : Fin m → Fin T.card × Fin 4}
    (hP : h.drawing.IsRowOf (MoveBall.columnLevel z) (h.risingBranch hr ∘ e))
    (hQ : h.drawing.IsRowOf (MoveBall.columnLevel z') (h.risingBranch hr ∘ e'))
    (hface : ∀ c, T.mate c ≠ none →
      1 / 50 < |(T.legSpace c 1).2.2 - bandHeight (band c.1)|)
    (hcoupon : ∀ t, ∀ q ∈ unitSquare, (T.drawnPlaque (b.shape.turnedRead E) t q).2.2 ∉
      Icc (MoveBall.columnLevel z) (MoveBall.columnLevel z'))
    (p : Bool) {Lc Rc : List (C × Bool)} {y t : C × Bool}
    (hyp : hP.row.word = Lc ++ y :: t :: Rc) (hyq : hQ.row.word = Lc ++ t :: y :: Rc)
    (hswap : ∀ (i : Fin n) (j : Fin m),
      j.1 = Equiv.swap Lc.length (Lc.length + 1) i.1 → e' j = e i)
    (hfar : ∀ i, ∀ x ∈ Icc z z', 1 / 50 ≤ |x - bandHeight (band (e i).1)|)
    (hpair : ∀ i i', i ≠ i' → ∀ x ∈ Icc z z', b.along x (spot (e i) - spot (e i')) = 0 →
      x ∈ Icc (17 / 40 : ℝ) (143 / 40) ∧ (b.aside x (spot (e i) - spot (e i')) < 0 →
        i.1 = (if p then Lc.length + 1 else Lc.length) ∧
          i'.1 = if p then Lc.length else Lc.length + 1)) :
    Diagram.HasSlabValue hθ h.drawing W L hP.row hQ.row ((castIso signedObj hyp).hom ≫
      listWhiskerLeft signedObj Lc (passMap signedObj p y [t] Rc) ≫
        (castIso signedObj hyq).inv) := by
  refine Diagram.hasSlabValue_crossing_of_branches hP hQ (b.shape.strictMono_level hlt) hcoupon
    (fun r s hs _ => deriv_height_ne_zero hp h hr hface r hs) p hyp hyq
    (fun i j hij => congrArg (h.risingBranch hr) (hswap i j hij))
    (front_risingBranch hp h hr hfar _ hpair)

end IsDrawnBy

end DefectTQFT.TetraSystem

end
