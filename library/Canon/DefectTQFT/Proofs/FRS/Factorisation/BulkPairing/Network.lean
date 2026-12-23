/-
The network of the round sphere with two bulk insertions.
-/
import Canon.DefectTQFT.FRS.Network
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SphereSketch.Sketch
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SphereSketch.World
import Canon.Lemmas.DefectTQFT.FRS.SurfacePairs

/-!
# The network of the two-point sphere

The sketch of the two-point sphere above the level `-2`, read in the round sphere times the line,
is a network of that world sheet: six squares in the slice, six planar ribbons, and over each
insertion the two columns from the poles of the double to their slots.  All framings are the
images of the direction out of the plane of the screen.

## Main definitions

* `DefectTQFT.FRS.SphereSketch.network`: the network.
* `DefectTQFT.FRS.SphereSketch.core`: the ribbons in the coordinates of the drawing.
-/

open CategoryTheory MonoidalCategory MonObj Set RibbonGraphB Filter
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.SphereSketch

namespace Ribbon

/-- The level on which a ribbon of the network starts: a column starts at its pole. -/
def origin : Ribbon → ℝ
  | column b _ => poleLevel b
  | r => r.ends.1

theorem origin_mem (r : Ribbon) : r.origin ∈ Ico r.ends.1 r.ends.2 := by
  rcases r with ⟨_ | _, _ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;>
    norm_num [origin, ends, poleLevel, scale]

/-- The length of a ribbon of the network, on the levels. -/
def reach (r : Ribbon) : ℝ :=
  r.ends.2 - r.origin

theorem reach_pos (r : Ribbon) : 0 < r.reach :=
  sub_pos.2 r.origin_mem.2

/-- The level of a ribbon of the network at a time. -/
def levelAt (r : Ribbon) (s : ℝ) : ℝ :=
  r.origin + r.reach * s

theorem levelAt_one (r : Ribbon) : r.levelAt 1 = r.ends.2 := by
  simp [levelAt, reach]

theorem levelAt_zero (r : Ribbon) : r.levelAt 0 = r.origin := by
  simp [levelAt]

theorem levelAt_mem (r : Ribbon) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    r.levelAt s ∈ Icc r.ends.1 r.ends.2 := by
  have h := r.origin_mem
  have h1 := mul_nonneg r.reach_pos.le hs.1
  have h2 := mul_le_of_le_one_right r.reach_pos.le hs.2
  refine ⟨by simp only [levelAt]; linarith [h.1], ?_⟩
  simp only [levelAt, reach] at h2 ⊢
  linarith

/-- A ribbon of the network at a time, in the coordinates of the drawing. -/
def core (r : Ribbon) (s : ℝ) : ℝ × ℝ × ℝ :=
  (r.elevation (r.levelAt s), r.place (r.levelAt s), r.levelAt s)

theorem contDiff_core (r : Ribbon) : ContDiff ℝ ∞ r.core := by
  have h : ContDiff ℝ ∞ r.levelAt := contDiff_const.add (contDiff_const.mul contDiff_id)
  exact (r.contDiff_elevation.comp h).prodMk ((r.contDiff_place.comp h).prodMk h)

theorem deriv_core (r : Ribbon) (s : ℝ) :
    deriv r.core s = (deriv r.elevation (r.levelAt s) * r.reach,
      deriv r.place (r.levelAt s) * r.reach, r.reach) := by
  have h : HasDerivAt r.levelAt r.reach s :=
    (((hasDerivAt_id s).const_mul r.reach).const_add r.origin).congr_deriv (_root_.mul_one _)
  exact ((((r.contDiff_elevation.differentiable (by simp) _).hasDerivAt).comp s h).prodMk
    ((((r.contDiff_place.differentiable (by simp) _).hasDerivAt).comp s h).prodMk h)).deriv

theorem elevation_eq_zero {r : Ribbon} (hr : ∀ b a, r ≠ column b a) : r.elevation = fun _ => 0 := by
  rcases r with ⟨b, a⟩ | b | b | b
  exacts [absurd rfl (hr b a), rfl, rfl, rfl]

/-- At the end of a ribbon of the network its height is stationary. -/
theorem deriv_elevation_end (r : Ribbon) : deriv r.elevation r.ends.2 = 0 := by
  by_cases hr : ∀ b a, r ≠ column b a
  · rw [elevation_eq_zero hr, deriv_const]
  push Not at hr
  obtain ⟨b, a, rfl⟩ := hr
  have h0 : (column b a).elevation (column b a).ends.2 = 0 := by
    have hs : segment b (poleLevel b + scale) = 1 := by
      rw [segment, add_sub_cancel_left, div_self scale_pos.ne']
    show SphereSketch.level a (segment b (column b a).ends.2) = 0
    rw [show (column b a).ends.2 = poleLevel b + scale by cases a <;> rfl, hs,
      level_of_ge a (by norm_num), height_of_ge le_rfl, mul_zero]
  cases a
  · refine IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun Z => ?_)
    rw [h0]
    show SphereSketch.level false (segment b Z) ≤ 0
    rw [level_false]
    linarith [level_nonneg (segment b Z)]
  · refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun Z => ?_)
    rw [h0]
    exact level_nonneg _

end Ribbon

namespace Rect

/-- The affine square on a rectangle, in the coordinates of the plane. -/
def square (c : Rect) (q : ℝ × ℝ) : ℝ × ℝ :=
  (c.sides.1.1 + (c.sides.1.2 - c.sides.1.1) * q.1, c.sides.2.1 + (c.sides.2.2 - c.sides.2.1) * q.2)

theorem contDiff_square (c : Rect) : ContDiff ℝ ∞ c.square := by
  unfold square
  fun_prop

theorem fderiv_square (c : Rect) (q v : ℝ × ℝ) :
    fderiv ℝ c.square q v =
      ((c.sides.1.2 - c.sides.1.1) * v.1, (c.sides.2.2 - c.sides.2.1) * v.2) := by
  have h : HasFDerivAt c.square
      (((c.sides.1.2 - c.sides.1.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((c.sides.2.2 - c.sides.2.1) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    ((hasFDerivAt_fst.const_mul _).const_add _).prodMk
      ((hasFDerivAt_snd.const_mul _).const_add _)
  rw [h.fderiv]
  rfl

theorem square_mem (c : Rect) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    c.square q ∈ Icc c.sides.1.1 c.sides.1.2 ×ˢ Icc c.sides.2.1 c.sides.2.2 := by
  obtain ⟨-, h1, -, h2⟩ := c.sides_mem
  obtain ⟨⟨a, b⟩, a', b'⟩ := hq
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [square] <;> nlinarith

theorem square_injective (c : Rect) : Function.Injective c.square := fun q q' h => by
  obtain ⟨-, h1, -, h2⟩ := c.sides_mem
  simp only [square, Prod.mk.injEq, add_right_inj, mul_eq_mul_left_iff, sub_eq_zero] at h
  exact Prod.ext (h.1.resolve_right h1.ne') (h.2.resolve_right h2.ne')

end Rect

/-- The velocity of a smooth curve of the drawing read in the sheet times the line. -/
theorem curveVelocity_world {c : ℝ → ℝ × ℝ × ℝ} (hc : ContDiff ℝ ∞ c) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    curveVelocity (fun t => world (c t)) s =
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) world (c s) (deriv c s) :
        EuclideanSpace ℝ (Fin 2) × ℝ) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) s :=
    ((uniqueDiffOn_Icc zero_lt_one) s hs).uniqueMDiffWithinAt
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) c s :=
    hc.contMDiff.mdifferentiableAt (by simp)
  have hw : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) world (c s) :=
    contMDiff_world.mdifferentiableAt (by simp)
  unfold curveVelocity
  erw [mfderivWithin_eq_mfderiv hu (hw.comp s hd), mfderiv_comp_apply s hw hd 1]
  rw [mfderiv_eq_fderiv]
  exact congrArg _ (fderiv_apply_one_eq_deriv (f := c) (x := s))

/-- The derivative of an affine square of the plane on the sheet. -/
theorem squareDeriv_worldPt (c : Rect) {q : ℝ × ℝ} (hq : q ∈ unitSquare) (v : ℝ × ℝ) :
    squareDeriv (fun p => worldPt (c.square p)) q v =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt (c.square q)
        ((c.sides.1.2 - c.sides.1.1) * v.1, (c.sides.2.2 - c.sides.2.1) * v.2) :
          EuclideanSpace ℝ (Fin 2)) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) unitSquare q :=
    (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq).uniqueMDiffWithinAt
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) c.square q :=
    c.contDiff_square.contMDiff.mdifferentiableAt (by simp)
  have hw : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt (c.square q) :=
    contMDiff_worldPt.mdifferentiableAt (by simp)
  unfold squareDeriv
  erw [mfderivWithin_eq_mfderiv hu (hw.comp q hd), mfderiv_comp_apply q hw hd v]
  rw [mfderiv_eq_fderiv]
  exact congrArg _ (c.fderiv_square q v)

/-- **The squares are positive in the sheet.** -/
theorem isPositivePair_square (c : Rect) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    IsPositivePair sheetOrientation (worldPt (c.square q))
      (squareDeriv (fun p => worldPt (c.square p)) q (1, 0))
      (squareDeriv (fun p => worldPt (c.square p)) q (0, 1)) := by
  obtain ⟨-, hw, -, hh⟩ := c.sides_mem
  obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair sheetOrientation (worldPt (c.square q))
  have h := (hσ _ _).1 (isPositivePair_worldPt (c.square q))
  let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt (c.square q)
  refine (hσ _ _).2 ?_
  rw [squareDeriv_worldPt c hq, squareDeriv_worldPt c hq]
  show 0 < σ * area (L _) (L _)
  rw [show ((c.sides.1.2 - c.sides.1.1) * 1, (c.sides.2.2 - c.sides.2.1) * 0) =
      (c.sides.1.2 - c.sides.1.1) • ((1, 0) : ℝ × ℝ) by simp,
    show ((c.sides.1.2 - c.sides.1.1) * 0, (c.sides.2.2 - c.sides.2.1) * 1) =
      (c.sides.2.2 - c.sides.2.1) • ((0, 1) : ℝ × ℝ) by simp, map_smul, map_smul]
  have h' : 0 < σ * area (L (1, 0)) (L (0, 1)) := h
  simp only [area, PiLp.smul_apply, smul_eq_mul] at h' ⊢
  nlinarith [mul_pos (mul_pos (sub_pos.2 hw) (sub_pos.2 hh)) h']

/-- The framing of the drawing. -/
def drawFraming (r : Ribbon) (s : ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) world (r.core s) ((1, 0, 0) : ℝ × ℝ × ℝ)

/-- Its classes are smooth. -/
theorem contMDiff_drawFraming (r : Ribbon) :
    ContMDiff 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).tangent ∞ (fun s => (⟨world (r.core s),
      drawFraming r s⟩ : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Sheet × ℝ))) := by
  have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent ∞ (fun s => (⟨r.core s, (1, 0, 0)⟩ :
      TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))) := fun s => by
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨r.contDiff_core.contMDiff.contMDiffAt, ?_⟩
    simpa [TangentBundle.trivializationAt_apply] using contMDiffAt_const
  have ht : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ).tangent ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).tangent ∞
      (tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) world) :=
    contMDiff_world.contMDiff_tangentMap (m := ∞) (by simp)
  exact (ht.comp h).congr fun s => rfl

/-- The slice is stationary where a ribbon of the network meets a square. -/
theorem Ribbon.deriv_elevation_origin {r : Ribbon} (hr : r.origin = r.ends.1) :
    deriv r.elevation r.origin = 0 := by
  rcases r with ⟨b, _ | _⟩ | b | b | b
  · cases b <;> norm_num [Ribbon.origin, Ribbon.ends, poleLevel] at hr
  · cases b <;> norm_num [Ribbon.origin, Ribbon.ends, poleLevel] at hr
  all_goals exact deriv_const _ _

/-- **A ribbon leaves or enters its square in the slice, across the base, framed upwards.** -/
theorem isAttachedAt_square (c : Rect) (r : Ribbon) (top : Bool)
    (hr : r ∈ cond top c.above c.below) (ho : top = true → r.origin = r.ends.1) :
    IsAttachedAt (fun s => world (r.core s)) (drawFraming r) (fun q => worldPt (c.square q))
      (!top) top ((r.place (cond top c.sides.2.2 c.sides.2.1) - c.sides.1.1) /
        (c.sides.1.2 - c.sides.1.1)) := by
  obtain ⟨-, hw, -, hh⟩ := c.sides_mem
  have hW : 0 < c.sides.1.2 - c.sides.1.1 := sub_pos.2 hw
  have hH : 0 < c.sides.2.2 - c.sides.2.1 := sub_pos.2 hh
  set Z0 := cond top c.sides.2.2 c.sides.2.1 with hZ0
  set x := (r.place Z0 - c.sides.1.1) / (c.sides.1.2 - c.sides.1.1) with hx
  have hxI : x ∈ Ioo (0 : ℝ) 1 := by
    have hp : r.place Z0 ∈ Ioo c.sides.1.1 c.sides.1.2 := by
      cases top
      exacts [(c.finish_below r hr).2, (c.start_above r hr).2]
    exact ⟨div_pos (sub_pos.2 hp.1) hW, (div_lt_one hW).2 (by linarith [hp.2])⟩
  have hq : (x, RibbonGraphB.level top) ∈ unitSquare :=
    ⟨Ioo_subset_Icc_self hxI, by cases top <;> simp [RibbonGraphB.level]⟩
  have hl : r.levelAt (RibbonGraphB.level !top) = Z0 := by
    cases top
    · simpa [RibbonGraphB.level, r.levelAt_one, hZ0] using (c.finish_below r hr).1
    · simpa [RibbonGraphB.level, r.levelAt_zero, hZ0, ho rfl] using (c.start_above r hr).1
  have hsI : RibbonGraphB.level (!top) ∈ Icc (0 : ℝ) 1 := by
    cases top <;> simp [RibbonGraphB.level]
  have h0 : r.elevation Z0 = 0 ∧ deriv r.elevation Z0 = 0 := by
    cases top
    · obtain ⟨e, -⟩ := c.finish_below r hr
      simp only [cond] at hZ0
      rw [hZ0, ← e]
      refine ⟨?_, r.deriv_elevation_end⟩
      rcases r with ⟨b, a⟩ | b | b | b
      · have hs : segment b (poleLevel b + scale) = 1 := by
          rw [segment, add_sub_cancel_left, div_self scale_pos.ne']
        show SphereSketch.level a (segment b _) = 0
        rw [show (Ribbon.column b a).ends.2 = poleLevel b + scale by cases a <;> rfl, hs,
          level_of_ge a (by norm_num), height_of_ge le_rfl, mul_zero]
      all_goals rfl
    · obtain ⟨e, -⟩ := c.start_above r hr
      simp only [cond] at hZ0
      rw [hZ0, ← e, ← ho rfl]
      refine ⟨?_, Ribbon.deriv_elevation_origin (ho rfl)⟩
      rcases r with ⟨b, _ | _⟩ | b | b | b
      · cases b <;> norm_num [Ribbon.origin, Ribbon.ends, poleLevel] at ho
      · cases b <;> norm_num [Ribbon.origin, Ribbon.ends, poleLevel] at ho
      all_goals rfl
  have hcore : r.core (RibbonGraphB.level !top) = (0, r.place Z0, Z0) := by
    simp only [Ribbon.core, hl, h0.1]
  have hsq : c.square (x, RibbonGraphB.level top) = (r.place Z0, Z0) := by
    refine Prod.ext ?_ ?_
    · show c.sides.1.1 + (c.sides.1.2 - c.sides.1.1) * x = r.place Z0
      rw [hx, mul_div_cancel₀ _ hW.ne']
      ring
    · cases top <;> simp [Rect.square, RibbonGraphB.level, hZ0]
  have hworld : world (0, r.place Z0, Z0) = (worldPt (r.place Z0, Z0), 0) := by
    simp only [world, shear_zero, sub_zero]
  refine ⟨?_, ⟨-outward (!top) * (deriv r.place Z0 * r.reach) / (c.sides.1.2 - c.sides.1.1),
    r.reach / (c.sides.2.2 - c.sides.2.1), div_pos r.reach_pos hH, ?_⟩, ?_⟩
  · show world (r.core _) = (worldPt (c.square _), 0)
    rw [hcore, hworld, hsq]
  · rw [curveVelocity_world r.contDiff_core hsI, squareDeriv_worldPt c hq,
      squareDeriv_worldPt c hq]
    erw [r.deriv_core, hl, h0.2, hcore, hsq, mfderiv_world]
    simp only [deriv_shear_zero, zero_mul, sub_zero]
    erw [show r.place Z0 - shear 0 = r.place Z0 by rw [shear_zero, sub_zero]]
    let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt (r.place Z0, Z0)
    refine Prod.ext ?_ (mul_zero _)
    show (-outward (!top)) • L (deriv r.place Z0 * r.reach, r.reach) =
      (-outward (!top) * (deriv r.place Z0 * r.reach) / (c.sides.1.2 - c.sides.1.1)) •
          L ((c.sides.1.2 - c.sides.1.1) * 1, (c.sides.2.2 - c.sides.2.1) * 0) +
        (r.reach / (c.sides.2.2 - c.sides.2.1) * outward top) •
          L ((c.sides.1.2 - c.sides.1.1) * 0, (c.sides.2.2 - c.sides.2.1) * 1)
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add]
    refine congrArg L (Prod.ext ?_ ?_)
    · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
      field_simp
      ring
    · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      field_simp
      cases top
      · simp [outward]
        ring
      · simp [outward]
  · show drawFraming r _ = _
    rw [drawFraming, hcore]
    erw [mfderiv_world]
    simp only [deriv_shear_zero, zero_mul, sub_zero]
    exact Prod.ext (map_zero _) rfl

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {l r : Bool → C}
  (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A) (hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b))
  (a : 𝟙_ C ⟶ l true ⊗ l false) (c : 𝟙_ C ⟶ r true ⊗ r false)

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] in
/-- Every ribbon of the sketch passes the levels of the network. -/
theorem ribbon_span (x : Ribbon) :
    (sketch A φ a c).start x < 19 / 10 ∧ -2 < (sketch A φ a c).finish x := by
  show x.ends.1 < 19 / 10 ∧ -2 < x.ends.2
  rcases x with ⟨_ | _, _ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;>
    norm_num [Ribbon.ends, poleLevel, scale]

/-- The ribbon of the sketch with a number. -/
def ribbonOf (n : Fin ((sketch A φ a c).graph (-2) (19 / 10)).ribbons) : Ribbon :=
  (((sketch A φ a c).ribbonNo (-2) (19 / 10)).symm n).1

/-- The rectangle of the sketch with a number. -/
def rectOf (n : Fin ((sketch A φ a c).graph (-2) (19 / 10)).coupons) : Rect :=
  (((sketch A φ a c).couponNo (-2) (19 / 10)).symm n).1

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] in
theorem ribbonOf_injective : Function.Injective (ribbonOf φ a c) :=
  Subtype.val_injective.comp (Equiv.injective _)

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] in
theorem rectOf_injective : Function.Injective (rectOf φ a c) :=
  Subtype.val_injective.comp (Equiv.injective _)

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] in
theorem ribbonOf_surjective : Function.Surjective (ribbonOf φ a c) := fun x =>
  ⟨(sketch A φ a c).ribbonNo _ _ ⟨x, ribbon_span φ a c x⟩, by
    simp [ribbonOf, Equiv.symm_apply_apply]⟩

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] in
/-- No column leaves a square of the network. -/
theorem origin_of_mem_above {m : Fin ((sketch A φ a c).graph (-2) (19 / 10)).coupons}
    {x : Ribbon} (h : x ∈ (rectOf φ a c m).above) : x.origin = x.ends.1 := by
  have hb : -2 < (rectOf φ a c m).sides.2.1 :=
    (((sketch A φ a c).couponNo (-2) (19 / 10)).symm m).2.1
  generalize rectOf φ a c m = R at h hb
  rcases R with ⟨_ | _⟩ | ⟨u⟩ | ⟨u⟩ | ⟨u⟩
  · norm_num [Rect.sides] at hb
  · norm_num [Rect.sides] at hb
  all_goals
    simp only [Rect.above, List.mem_cons, List.not_mem_nil, or_false] at h
  · rcases h with rfl | rfl <;> rfl
  · subst h
    rfl

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] in
theorem mem_legs_iff (m : Fin ((sketch A φ a c).graph (-2) (19 / 10)).coupons) (top : Bool)
    (n : Fin ((sketch A φ a c).graph (-2) (19 / 10)).ribbons) (e : Bool) :
    (n, e) ∈ ((sketch A φ a c).graph (-2) (19 / 10)).legs m top ↔
      e = !top ∧ ribbonOf φ a c n ∈ cond top (rectOf φ a c m).above (rectOf φ a c m).below := by
  constructor
  · intro h
    obtain ⟨x, hx, he⟩ := List.mem_map.1 h
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    refine ⟨h2.symm, ?_⟩
    have := (sketch A φ a c).mem_baseRibbons.1 hx
    obtain rfl : x = ((sketch A φ a c).ribbonNo (-2) (19 / 10)).symm n := (Equiv.eq_symm_apply _).2 h1
    exact this
  · rintro ⟨rfl, h⟩
    exact List.mem_map.2 ⟨((sketch A φ a c).ribbonNo (-2) (19 / 10)).symm n,
      (sketch A φ a c).mem_baseRibbons.2 h, Prod.ext (Equiv.apply_symm_apply _ n) rfl⟩

/-- The kind of a rectangle. -/
def kindOf : Rect → CouponKind (spherePair φ hφ)
  | .pair b => .pair b
  | .field b => .bulkField b
  | _ => .edge

omit [RightRigidCategory C] in
/-- Its velocity is not tangent to the framing. -/
theorem independent_drawFraming (x : Ribbon) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![curveVelocity (fun t => world (x.core t)) s, drawFraming x s] := by
  rw [curveVelocity_world x.contDiff_core hs]
  refine LinearIndependent.pair_iff.2 fun p q e => ?_
  let L : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) world (x.core s)
  have e' : L (p • deriv x.core s + q • ((1, 0, 0) : ℝ × ℝ × ℝ)) = L 0 := by
    rw [map_add, map_smul, map_smul, map_zero]
    exact e
  have h := injective_mfderiv_world _ e'
  rw [x.deriv_core] at h
  have h1 : p * (deriv x.elevation (x.levelAt s) * x.reach) + q * 1 = 0 := congrArg Prod.fst h
  have h2 : p * x.reach + q * 0 = 0 := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) h
  have hp : p = 0 := (mul_eq_zero.1 (by linarith : p * x.reach = 0)).resolve_right x.reach_pos.ne'
  exact ⟨hp, by simpa [hp] using h1⟩

/-- **The network of the two-point sphere.** -/
def network : Network (spherePair φ hφ) where
  graph := (sketch A φ a c).graph (-2) (19 / 10)
  colouring :=
    { ribbon := fun n => (sketch A φ a c).colour (ribbonOf φ a c n)
      coupon := fun m => eqToHom ((sketch A φ a c).baseColour_eq _ _ m false) ≫
        (sketch A φ a c).morph (rectOf φ a c m) ≫
          eqToHom ((sketch A φ a c).baseColour_eq _ _ m true).symm }
  kind m := kindOf φ hφ (rectOf φ a c m)
  strand n s := world ((ribbonOf φ a c n).core s)
  framing n := drawFraming (ribbonOf φ a c n)
  plaque m q := worldPt ((rectOf φ a c m).square q)
  dir_eq _ := rfl
  annular_eq _ := rfl
  strand_contMDiffOn n :=
    (contMDiff_world.comp (ribbonOf φ a c n).contDiff_core.contMDiff).contMDiffOn
  framing_continuousOn n := (contMDiff_drawFraming (ribbonOf φ a c n)).continuous.continuousOn
  framing_independent n _ hs := independent_drawFraming _ hs
  plaque_contMDiffOn m :=
    (contMDiff_worldPt.comp (rectOf φ a c m).contDiff_square.contMDiff).contMDiffOn
  plaque_interior _ _ _ := BoundarylessManifold.isInteriorPoint (M := Sheet) (I := 𝓡∂ 2)
  plaque_positive m _ hq := isPositivePair_square _ hq
  plaque_injective m m' q hq q' hq' e := by
    have he := worldPt_injective e
    obtain rfl : m = m' := rectOf_injective φ a c (by
      by_contra hne
      have h1 := ((rectOf φ a c m).square_mem hq).2
      have h2 := ((rectOf φ a c m').square_mem hq').2
      rw [he] at h1
      rcases Rect.sides_disjoint hne with h | h <;> linarith [h1.1, h1.2, h2.1, h2.2])
    exact ⟨rfl, (rectOf φ a c m).square_injective he⟩
  strand_injective n n' s hs s' hs' e := by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (world_injective e)
    obtain ⟨h2, h3⟩ := Prod.mk.inj h2
    have hm := (ribbonOf φ a c n).levelAt_mem hs
    have hm' := (ribbonOf φ a c n').levelAt_mem hs'
    rw [← h3] at hm' h1 h2
    obtain rfl := ribbonOf_injective φ a c (Ribbon.apart _ _ hm hm'
      (by simp only [Ribbon.depth]; rw [h1, h2]) h2)
    exact ⟨rfl, mul_left_cancel₀ (Ribbon.reach_pos _).ne' (add_left_cancel h3)⟩
  strand_plaque n m s hs q hq e := by
    obtain ⟨h1, h0⟩ := Prod.mk.inj e
    have h1' := worldPt_injective h1
    obtain ⟨hX, hZ⟩ := Prod.mk.inj h1'
    change (ribbonOf φ a c n).elevation _ = 0 at h0
    simp only [Ribbon.core] at hX hZ
    rw [h0, shear_zero, sub_zero] at hX
    have hsq := (rectOf φ a c m).square_mem hq
    have hl := (ribbonOf φ a c n).levelAt_mem hs
    obtain ⟨-, -, -, hh⟩ := (rectOf φ a c m).sides_mem
    rcases Rect.avoid _ _ hl (by rw [hZ]; exact hsq.2) (by rw [hX]; exact hsq.1) with ⟨hm, he⟩ | ⟨hm, he⟩
    · refine ⟨true, false, (mem_legs_iff φ a c m false n true).2 ⟨rfl, hm⟩, ?_, ?_⟩
      · simp only [RibbonGraphB.level, if_true]
        have : (ribbonOf φ a c n).reach * s = (ribbonOf φ a c n).reach * 1 := by
          rw [_root_.mul_one]
          simp only [Ribbon.levelAt, Ribbon.reach] at he ⊢
          linarith
        exact mul_left_cancel₀ (Ribbon.reach_pos _).ne' this
      · rw [he, (Rect.finish_below _ _ hm).1] at hZ
        simp only [left_eq_add, mul_eq_zero] at hZ
        exact hZ.resolve_left (sub_ne_zero.2 hh.ne')
    · refine ⟨false, true, (mem_legs_iff φ a c m true n false).2 ⟨rfl, hm⟩, ?_, ?_⟩
      · simp only [RibbonGraphB.level, Bool.false_eq_true, if_false]
        have ho := (ribbonOf φ a c n).origin_mem.1
        have hr := Ribbon.reach_pos (ribbonOf φ a c n)
        simp only [Ribbon.levelAt] at he
        nlinarith [hs.1, mul_nonneg hr.le hs.1]
      · rw [he, (Rect.start_above _ _ hm).1] at hZ
        have : ((rectOf φ a c m).sides.2.2 - (rectOf φ a c m).sides.2.1) * q.2 =
          ((rectOf φ a c m).sides.2.2 - (rectOf φ a c m).sides.2.1) * 1 := by linarith
        simp only [RibbonGraphB.level, if_true]
        exact mul_left_cancel₀ (sub_ne_zero.2 hh.ne') this
  legs_attached m top := by
    obtain ⟨-, hw, -, -⟩ := (rectOf φ a c m).sides_mem
    have hW : 0 < (rectOf φ a c m).sides.1.2 - (rectOf φ a c m).sides.1.1 := sub_pos.2 hw
    set L := (sketch A φ a c).baseRibbons (((sketch A φ a c).couponNo (-2) (19 / 10)).symm m) top
      with hL
    set xOf : Ribbon → ℝ := fun x =>
      (x.place (cond top (rectOf φ a c m).sides.2.2 (rectOf φ a c m).sides.2.1) -
        (rectOf φ a c m).sides.1.1) /
          ((rectOf φ a c m).sides.1.2 - (rectOf φ a c m).sides.1.1) with hxOf
    refine ⟨L.map fun x => xOf x.1, ?_, ?_, ?_⟩
    · rw [List.sortedLT_iff_pairwise, List.pairwise_map]
      have hp : (L.map fun x => x.1).Pairwise fun x y => xOf x < xOf y := by
        erw [hL, (sketch A φ a c).map_baseRibbons]
        cases top
        · exact (Rect.below_sorted (rectOf φ a c m)).imp fun h =>
            (div_lt_div_iff_of_pos_right hW).2 (sub_lt_sub_right h _)
        · exact (Rect.above_sorted (rectOf φ a c m)).imp fun h =>
            (div_lt_div_iff_of_pos_right hW).2 (sub_lt_sub_right h _)
      exact (List.pairwise_map.1 hp :)
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
      have hm := (sketch A φ a c).mem_baseRibbons.1 hx
      obtain ⟨h1, h2⟩ : x.1.place (cond top (rectOf φ a c m).sides.2.2
          (rectOf φ a c m).sides.2.1) ∈ Ioo (rectOf φ a c m).sides.1.1
            (rectOf φ a c m).sides.1.2 := by
        cases top
        exacts [(Rect.finish_below _ _ hm).2, (Rect.start_above _ _ hm).2]
      exact ⟨div_pos (by linarith) hW, (div_lt_one hW).2 (by linarith)⟩
    · refine List.forall₂_map_right_iff.2 (List.forall₂_map_left_iff.2 ?_)
      refine List.forall₂_same.2 fun x hx => ?_
      have hm := (sketch A φ a c).mem_baseRibbons.1 hx
      have e : ribbonOf φ a c ((sketch A φ a c).ribbonNo _ _ x) = x.1 :=
        congrArg Subtype.val (Equiv.symm_apply_apply _ x)
      show IsAttachedAt (fun s => world ((ribbonOf φ a c _).core s)) (drawFraming _) _ _ _ _
      rw [e]
      refine isAttachedAt_square _ _ top hm fun ht => ?_
      subst ht
      exact origin_of_mem_above φ a c hm

end DefectTQFT.FRS.SphereSketch

end
