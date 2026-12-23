/-
The ribbons and squares of contents in the columns of a seam.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.SeamFigure

/-!
# Ribbons of contents in the columns of a seam

The ribbons of contents of the columns, parametrised over the unit interval, are smooth framed
regular curves inside the cylinder up to the far ends of the legs; they and the rectangles meet
only at the legs of the rectangles, where they leave across the bases, framed on the front.

## Main definitions

* `FieldTheoryResults.RTDefect.seamTime`, `FieldTheoryResults.RTDefect.seamStrand`.

## Main results

* `FieldTheoryResults.RTDefect.seamSquare_inj`, `FieldTheoryResults.RTDefect.seamStrand_eq_square`.
* `FieldTheoryResults.RTDefect.seamStrand_leg`.

This file is a lemma library.
-/

open Set Function Filter Topology Manifold CategoryTheory MonoidalCategory BordismB
  DefectTQFT DefectTQFT.RTDefect DefectTQFT.FRS
open RibbonGraphB (unitSquare outward level)
open DGGPR.Spanning (column)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S : BordismB.ExtendedSurface} (P : CircleModel θ S)
  (a : Fin P.count) (T : StraightData (P.algebra a).obj)

/-- The parameter at which a ribbon of the contents ends. -/
def seamEnd (r : T.Ribbon) : ℝ :=
  if 1 < (T.levels r).2 then 1 else seamAngle (T.levels r).2

/-- The parameter of a ribbon at a time of the unit interval. -/
def seamTime (r : T.Ribbon) (s : ℝ) : ℝ :=
  seamAngle (T.levels r).1 + (seamEnd P a T r - seamAngle (T.levels r).1) * s

/-- A ribbon over the unit interval. -/
def seamStrand (r : T.Ribbon) (s : ℝ) : (BordismB.cylinder S.surface).carrier :=
  seamCurve P a T r (seamTime P a T r s)

variable {a T} (hT : IsSeamContent T)
include hT

/-- The parameters of a ribbon increase. -/
theorem seamTime_length_pos (r : T.Ribbon) :
    0 < seamEnd P a T r - seamAngle (T.levels r).1 := by
  have := (hT.start_mem r).2
  have := T.levels_lt r
  simp only [seamEnd]
  split <;> simp only [seamAngle] <;> linarith

/-- The parameters of a ribbon. -/
theorem seamTime_mem (r : T.Ribbon) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    seamTime P a T r s ∈ Icc (seamAngle (T.levels r).1) (seamEnd P a T r) := by
  have h := seamTime_length_pos P hT r
  constructor <;> simp only [seamTime] <;> nlinarith [hs.1, hs.2]

omit hT in
/-- The ends. -/
theorem seamTime_level (r : T.Ribbon) (e : Bool) :
    seamTime P a T r (level e) = cond e (seamEnd P a T r) (seamAngle (T.levels r).1) := by
  cases e <;> simp [seamTime, level]

/-- A time gives the parameter once. -/
theorem seamTime_inj (r : T.Ribbon) {s s' : ℝ}
    (h : seamTime P a T r s = seamTime P a T r s') : s = s' :=
  mul_left_cancel₀ (seamTime_length_pos P hT r).ne' (add_left_cancel h)

/-- The parameters reach at most to the ends of the legs. -/
theorem seamTime_le_one (r : T.Ribbon) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    seamTime P a T r s ≤ 1 ∧ -1 ≤ seamTime P a T r s ∧
      (seamTime P a T r s = 1 → 1 < (T.levels r).2 ∧ s = 1) := by
  obtain ⟨h0, h1⟩ := seamTime_mem P hT r hs
  have hst := (hT.start_mem r).1
  have hlo : -1 ≤ seamAngle (T.levels r).1 := by simp only [seamAngle]; linarith
  by_cases h : 1 < (T.levels r).2
  · simp only [seamEnd, h, if_true] at h1
    refine ⟨h1, hlo.trans h0, fun e => ⟨h, seamTime_inj P hT r (s' := 1) ?_⟩⟩
    rw [e]
    simp [seamTime, seamEnd, h]
  · simp only [seamEnd, h, if_false] at h1
    have h2 : seamTime P a T r s < 1 := h1.trans_lt (by
      simp only [seamAngle]; linarith [not_lt.1 h])
    exact ⟨h2.le, hlo.trans h0, fun e => absurd e h2.ne⟩

/-- A point of a ribbon is in the column, or on a leg above it. -/
theorem seamTime_cases (r : T.Ribbon) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∃ z ∈ Icc (0 : ℝ) 2, z ∈ Icc (T.levels r).1 (T.levels r).2 ∧
        seamTime P a T r s = seamAngle z) ∨
      (1 < (T.levels r).2 ∧ 2 / 5 < seamTime P a T r s) := by
  obtain ⟨h1, -, heq⟩ := seamTime_le_one P hT r hs
  rcases eq_or_lt_of_le h1 with e | hlt
  · exact Or.inr ⟨(heq e).1, by rw [e]; norm_num⟩
  · have hmem : seamTime P a T r s ∈ seamTimes P a T r := by
      obtain ⟨m0, m1⟩ := seamTime_mem P hT r hs
      by_cases h : 1 < (T.levels r).2
      · simp only [seamTimes, h, if_true]
        exact ⟨m0, hlt⟩
      · simp only [seamTimes, h, if_false]
        simp only [seamEnd, h, if_false] at m1
        exact ⟨m0, m1⟩
    rcases seamTimes_cases P hT hmem with h | ⟨h, h', -⟩
    exacts [Or.inl h, Or.inr ⟨h, h'⟩]

omit hT in
/-- The height is smooth on the parameters. -/
theorem contDiffAt_seamCurveHeight (r : T.Ribbon) {s : ℝ} (hs : s ≤ 1) :
    ContDiffAt ℝ ∞ (seamCurveHeight P a T r) s := by
  unfold seamCurveHeight
  split
  · exact contDiffAt_flipHeight _ hs
  · exact contDiffAt_const

omit hT in
/-- The angle is smooth. -/
theorem contDiff_seamCurveTurn (r : T.Ribbon) : ContDiff ℝ ∞ (seamCurveTurn P a T r) := by
  unfold seamCurveTurn
  split
  · exact contDiff_flipTurn
  · exact contDiff_id

omit hT in
/-- The height is in the cylinder. -/
theorem seamCurveHeight_mem (r : T.Ribbon) {s : ℝ} (hs : s ≤ 1) :
    seamCurveHeight P a T r s ∈ Icc (0 : ℝ) 1 ∧
      ((s < 1 ∨ ¬ 1 < (T.levels r).2) → seamCurveHeight P a T r s ∈ Ioo (0 : ℝ) 1) := by
  obtain ⟨p0, p1⟩ := seamHeight_mem (Ioo_subset_Icc_self (T.place_mem r))
  by_cases h : 1 < (T.levels r).2
  · simp only [seamCurveHeight, h, if_true, not_true, or_false]
    exact ⟨flipHeight_mem_Icc _ hs, flipHeight_mem_Ioo _⟩
  · simp only [seamCurveHeight, h, if_false]
    exact ⟨⟨by linarith, by linarith⟩, fun _ => ⟨by linarith, by linarith⟩⟩

omit hT in
/-- The height or the angle moves. -/
theorem deriv_seamCurve_ne_zero (r : T.Ribbon) {s : ℝ} (hs : s ≤ 1) :
    deriv (seamCurveHeight P a T r) s ≠ 0 ∨ deriv (seamCurveTurn P a T r) s ≠ 0 := by
  by_cases h : 1 < (T.levels r).2
  · have e1 : seamCurveHeight P a T r = flipHeight (seamSide (T.place r)) :=
      funext fun u => if_pos h
    have e2 : seamCurveTurn P a T r = flipTurn := funext fun u => if_pos h
    rw [e1, e2]
    exact deriv_flip_ne_zero _ hs
  · have e2 : seamCurveTurn P a T r = id := funext fun u => if_neg h
    rw [e2]
    exact Or.inr (by simp)

/-- The height along a ribbon is smooth. -/
theorem contMDiffOn_seamHeightTime (r : T.Ribbon) :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun s => seamCurveHeight P a T r (seamTime P a T r s)) (Icc 0 1) := fun s hs =>
  (((contDiffAt_seamCurveHeight P r (seamTime_le_one P hT r hs).1).comp s
    (show ContDiff ℝ ∞ (seamTime P a T r) by
      unfold seamTime
      fun_prop).contDiffAt)).contMDiffAt.contMDiffWithinAt

omit hT in
/-- The angle along a ribbon is smooth. -/
theorem contMDiff_seamTurnTime (r : T.Ribbon) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s => seamCurveTurn P a T r (seamTime P a T r s)) :=
  ((contDiff_seamCurveTurn P r).comp (show ContDiff ℝ ∞ (seamTime P a T r) by
    unfold seamTime
    fun_prop)).contMDiff

/-- A ribbon is smooth. -/
theorem contMDiffOn_seamStrand (r : T.Ribbon) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ (seamStrand P a T r) (Icc 0 1) :=
  contMDiffOn_bandCurve P a (contMDiffOn_seamHeightTime P hT r)
    (fun _ hs => (seamCurveHeight_mem P r (seamTime_le_one P hT r hs).1).1)
    (contMDiff_seamTurnTime P r)

/-- Its framing is smooth. -/
theorem contMDiffOn_seamFraming (r : T.Ribbon) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞
      (fun s => (⟨seamStrand P a T r s, seamFraming P a T r (seamTime P a T r s)⟩ :
        TangentBundle (𝓡∂ (2 + 1)) (BordismB.cylinder S.surface).carrier)) (Icc 0 1) :=
  contMDiffOn_bandFrame P a (contMDiffOn_seamHeightTime P hT r)
    (fun _ hs => (seamCurveHeight_mem P r (seamTime_le_one P hT r hs).1).1)
    (contMDiff_seamTurnTime P r)

/-- It is independent of the velocity. -/
theorem linearIndependent_seamStrand (r : T.Ribbon) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![(mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (seamStrand P a T r) (Icc 0 1) s
      (1 : ℝ) : EuclideanSpace ℝ (Fin (2 + 1))), seamFraming P a T r (seamTime P a T r s)] := by
  set u := seamTime P a T r s
  set k := seamEnd P a T r - seamAngle (T.levels r).1
  have hk : k ≠ 0 := (seamTime_length_pos P hT r).ne'
  have hd : HasDerivAt (seamTime P a T r) k s :=
    (((hasDerivAt_id s).const_mul k).const_add _).congr_deriv (mul_one k)
  have hu := (seamTime_le_one P hT r hs).1
  have hH := (((contDiffAt_seamCurveHeight P r hu).differentiableAt (by simp)).hasDerivAt).comp s hd
  have hW := (((contDiff_seamCurveTurn P r).differentiable (by simp) u).hasDerivAt).comp s hd
  refine linearIndependent_bandFrame P a (contMDiffOn_seamHeightTime P hT r)
    (fun _ h => (seamCurveHeight_mem P r (seamTime_le_one P hT r h).1).1)
    (contMDiff_seamTurnTime P r) hs hH hW ?_
  exact (deriv_seamCurve_ne_zero P r hu).imp (fun h => mul_ne_zero h hk) fun h => mul_ne_zero h hk

omit hT in
/-- A ribbon before the far end of a leg is differentiable. -/
theorem mdifferentiableAt_seamCurve (r : T.Ribbon) {s : ℝ} (hs : s ≤ 1)
    (h : s < 1 ∨ ¬ 1 < (T.levels r).2) :
    MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (seamCurve P a T r) s :=
  ((contMDiffAt_bandPoint P a (p := (seamCurveHeight P a T r s, seamCurveTurn P a T r s, 0))
    ((seamCurveHeight_mem P r hs).2 h)).comp
    (f := fun u => (seamCurveHeight P a T r u, seamCurveTurn P a T r u, (0 : ℝ))) s
    (((contDiffAt_seamCurveHeight P r hs).prodMk ((contDiff_seamCurveTurn P r).contDiffAt.prodMk
      contDiffAt_const)).contMDiffAt)).mdifferentiableAt (by simp)

/-- The velocity over the unit interval. -/
theorem mfderivWithin_seamStrand (r : T.Ribbon) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : seamTime P a T r s < 1 ∨ ¬ 1 < (T.levels r).2) :
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (seamStrand P a T r) (Icc 0 1) s (1 : ℝ) :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      (seamEnd P a T r - seamAngle (T.levels r).1) •
        curveVel (𝓡∂ (2 + 1)) (seamCurve P a T r) (seamTime P a T r s) := by
  set k := seamEnd P a T r - seamAngle (T.levels r).1
  have hd : HasDerivAt (seamTime P a T r) k s :=
    (((hasDerivAt_id s).const_mul k).const_add _).congr_deriv (mul_one k)
  have hc := mdifferentiableAt_seamCurve P r (seamTime_le_one P hT r hs).1 h
  have hm : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (seamStrand P a T r) (Icc 0 1) s _ :=
    (hc.hasMFDerivAt.comp s hd.hasFDerivAt.hasMFDerivAt).hasMFDerivWithinAt
  refine (DFunLike.congr_fun (hm.mfderivWithin
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one s hs)))
      (1 : ℝ)).trans ?_
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (seamCurve P a T r) (seamTime P a T r s)
  show L ((1 : ℝ) • k) = k • L 1
  rw [one_smul, ← map_smul, smul_eq_mul, mul_one]

/-- A ribbon is inside the cylinder except at the far end of a leg. -/
theorem seamStrand_mem_interior (r : T.Ribbon) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : 1 < (T.levels r).2 → s ≠ 1) :
    seamStrand P a T r s ∈ (𝓡∂ (2 + 1)).interior (BordismB.cylinder S.surface).carrier := by
  obtain ⟨h1, -, he⟩ := seamTime_le_one P hT r hs
  refine bandPoint_mem_interior P a ((seamCurveHeight_mem P r h1).2 (Or.inl
    (lt_of_le_of_ne h1 fun e => h (he e).1 (he e).2)))

/-- A point of the rectangles of the contents in the column. -/
theorem seamSquare_eq (c : T.Coupon) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ∃ x ∈ Icc (T.rect c).1.1 (T.rect c).1.2, ∃ z ∈ Icc (T.rect c).2.1 (T.rect c).2.2,
      seamSquare P a T c q = seamColumn P a (1 / 2, x, z) ∧
      ((1 / 2 : ℝ), x, z) ∈ column ∧ x = (T.rect c).1.1 + ((T.rect c).1.2 - (T.rect c).1.1) * q.1 ∧
      z = (T.rect c).2.1 + ((T.rect c).2.2 - (T.rect c).2.1) * q.2 := by
  obtain ⟨hx0, hx1, hx2, hx3⟩ := T.rect_mem c
  obtain ⟨hz0, hz1⟩ := hT.rect_level c
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hq
  refine ⟨(T.rect c).1.1 + ((T.rect c).1.2 - (T.rect c).1.1) * q.1,
    ⟨by nlinarith, by nlinarith⟩,
    (T.rect c).2.1 + ((T.rect c).2.2 - (T.rect c).2.1) * q.2, ⟨by nlinarith, by nlinarith⟩,
    congrArg (seamColumn P a) (by simp [GraphSketch.cubeSquare]), ?_, rfl, rfl⟩
  exact ⟨⟨⟨by norm_num, by norm_num⟩, by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩

/-- Ribbons meet only when their circles, places and parameters agree. -/
theorem seamStrand_eq_seamStrand {a' : Fin P.count} {T' : StraightData (P.algebra a').obj}
    (hT' : IsSeamContent T') {r : T.Ribbon} {r' : T'.Ribbon} {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : seamStrand P a T r s = seamStrand P a' T' r' s') :
    a = a' ∧ T.place r = T'.place r' ∧ seamTime P a T r s = seamTime P a' T' r' s' := by
  unfold seamStrand at h
  have hcol : ∀ {a : Fin P.count} {T : StraightData (P.algebra a).obj}, IsSeamContent T →
      ∀ (r : T.Ribbon) {z : ℝ}, z ∈ Icc (0 : ℝ) 2 →
        seamCurve P a T r (seamAngle z) ∈ seamColumn P a '' column := fun hT r z hz =>
    ⟨_, ⟨⟨⟨by norm_num, by norm_num⟩, Ioo_subset_Icc_self (StraightData.place_mem _ r)⟩,
      by linarith [hz.1], hz.2⟩, (seamCurve_eq_seamColumn P hT r hz.2).1.symm⟩
  rcases seamTime_cases P hT r hs with ⟨z, hz, -, e⟩ | ⟨hr, h5⟩ <;>
    rcases seamTime_cases P hT' r' hs' with ⟨z', hz', -, e'⟩ | ⟨hr', h5'⟩
  · rw [e, e', (seamCurve_eq_seamColumn P hT r hz.2).1,
      (seamCurve_eq_seamColumn P hT' r' hz'.2).1] at h
    obtain ⟨ha, hx⟩ := seamColumn_inj P (mem_seamDomain P r ⟨by linarith [hz.1], hz.2⟩)
      (mem_seamDomain P r' ⟨by linarith [hz'.1], hz'.2⟩) h
    simp only [Prod.mk.injEq] at hx
    exact ⟨ha, hx.2.1, by rw [e, e', hx.2.2]⟩
  · rw [(seamCurve_of_through P hr').1, e] at h
    exact absurd (h ▸ hcol hT r hz) (flipStrand_notMem_seamColumn P _ a h5'
      (seamTime_le_one P hT' r' hs').1)
  · rw [(seamCurve_of_through P hr).1, e'] at h
    exact absurd (h.symm ▸ hcol hT' r' hz') (flipStrand_notMem_seamColumn P _ a' h5
      (seamTime_le_one P hT r hs).1)
  · rw [(seamCurve_of_through P hr).1, (seamCurve_of_through P hr').1] at h
    obtain ⟨hb, he⟩ := flipStrand_inj P ⟨by linarith, (seamTime_le_one P hT r hs).1⟩
      ⟨by linarith, (seamTime_le_one P hT' r' hs').1⟩ h
    obtain ⟨-, side, hside⟩ := hT.through r hr
    obtain ⟨-, side', hside'⟩ := hT'.through r' hr'
    simp only [Prod.mk.injEq, hside, hside', seamSide_legPlace] at hb
    exact ⟨hb.1, by rw [hside, hside', hb.2], he⟩

/-- A ribbon meets a rectangle only over its circle, at a level of both. -/
theorem seamStrand_eq_seamSquare {a' : Fin P.count} {T' : StraightData (P.algebra a').obj}
    (hT' : IsSeamContent T') {r : T.Ribbon} {c : T'.Coupon} {s : ℝ} {q : ℝ × ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hq : q ∈ unitSquare)
    (h : seamStrand P a T r s = seamSquare P a' T' c q) :
    a = a' ∧ T.place r ∈ Icc (T'.rect c).1.1 (T'.rect c).1.2 ∧
      ∃ z ∈ Icc (T.levels r).1 (T.levels r).2, z ∈ Icc (T'.rect c).2.1 (T'.rect c).2.2 ∧
        seamTime P a T r s = seamAngle z ∧
        z = (T'.rect c).2.1 + ((T'.rect c).2.2 - (T'.rect c).2.1) * q.2 := by
  obtain ⟨x, hx, w, hw, he, hcol, -, hwq⟩ := seamSquare_eq P hT' c hq
  rw [he] at h
  unfold seamStrand at h
  rcases seamTime_cases P hT r hs with ⟨z, hz, hzl, e⟩ | ⟨hr, h5⟩
  · rw [e, (seamCurve_eq_seamColumn P hT r hz.2).1] at h
    obtain ⟨ha, hxx⟩ := seamColumn_inj P (mem_seamDomain P r ⟨by linarith [hz.1], hz.2⟩)
      (column_subset_seamDomain hcol) h
    simp only [Prod.mk.injEq] at hxx
    obtain ⟨-, rfl, rfl⟩ := hxx
    exact ⟨ha, hx, z, hzl, hw, e, hwq⟩
  · rw [(seamCurve_of_through P hr).1] at h
    exact absurd ⟨_, hcol, h.symm⟩ (flipStrand_notMem_seamColumn P _ a' h5
      (seamTime_le_one P hT r hs).1)

/-- **A ribbon meets a rectangle of its contents only at an end on a base.** -/
theorem seamStrand_eq_square {r : T.Ribbon} {c : T.Coupon} {s : ℝ} {q : ℝ × ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hq : q ∈ unitSquare)
    (h : seamStrand P a T r s = seamSquare P a T c q) :
    (r ∈ T.below c ∧ s = 1 ∧ q.2 = 0) ∨ (r ∈ T.above c ∧ s = 0 ∧ q.2 = 1) := by
  obtain ⟨-, hp, z, hzl, hzr, ht, hzq⟩ := seamStrand_eq_seamSquare P hT hT hs hq h
  have hd : 0 < (T.rect c).2.2 - (T.rect c).2.1 := sub_pos.2 (T.rect_mem c).2.2.2
  rcases T.apart r c with hm | hm | hm | hm | hm | hm
  · have hf := (T.below_end c r hm).1
    obtain rfl : z = (T.rect c).2.1 := le_antisymm (hf ▸ hzl.2) hzr.1
    refine Or.inl ⟨hm, seamTime_inj P hT r (s' := 1) ?_, ?_⟩
    · rw [ht, show (1 : ℝ) = level true from rfl, seamTime_level, cond, seamEnd,
        if_neg (hT.finish_of_below hm), hf]
    · exact (mul_eq_zero.1 (by linarith : ((T.rect c).2.2 - (T.rect c).2.1) * q.2 = 0)
        ).resolve_left hd.ne'
  · have hf := (T.above_end c r hm).1
    obtain rfl : z = (T.rect c).2.2 := le_antisymm hzr.2 (hf ▸ hzl.1)
    refine Or.inr ⟨hm, seamTime_inj P hT r (s' := 0) ?_, ?_⟩
    · rw [ht, show (0 : ℝ) = level false from rfl, seamTime_level, cond, hf]
    · exact mul_left_cancel₀ hd.ne' (by linarith)
  all_goals exfalso
  · linarith [hp.1]
  · linarith [hp.2]
  · linarith [hzl.2, hzr.1]
  · linarith [hzl.1, hzr.2]

/-- A point of a rectangle in the domain of the column. -/
theorem cubeSquare_mem_seamDomain (c : T.Coupon) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    T.sketch.cubeSquare 0 1 c q ∈ seamDomain := by
  have h := T.sketch.cubeSquare_mem zero_lt_one (c := c) (hT.rect_level c) hq
  exact column_subset_seamDomain ⟨⟨Ioo_subset_Icc_self h.1.1, Ioo_subset_Icc_self h.1.2⟩,
    by linarith [h.2.1], by linarith [h.2.2]⟩

/-- The differential of a rectangle. -/
theorem mfderiv_seamSquare (c : T.Coupon) {q : ℝ × ℝ} (hq : q ∈ unitSquare) (v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (seamSquare P a T c) q v :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (seamColumn P a) (T.sketch.cubeSquare 0 1 c q)
        (((0 : ℝ), ((T.rect c).1.2 - (T.rect c).1.1) * v.1,
          ((T.rect c).2.2 - (T.rect c).2.1) * v.2)) := by
  have hd : DifferentiableAt ℝ (T.sketch.cubeSquare 0 1 c) q := by
    unfold GraphSketch.cubeSquare
    fun_prop
  refine (mfderiv_comp_apply q (g := seamColumn P a) (f := T.sketch.cubeSquare 0 1 c)
    ((isSpaceChart_seamColumn P a).mdifferentiableAt (cubeSquare_mem_seamDomain P hT c hq))
    hd.mdifferentiableAt v).trans ?_
  rw [mfderiv_eq_fderiv]
  exact congrArg _ ((GraphSketch.fderiv_cubeSquare T.sketch 0 1 c q v).trans
    (by simp))

/-- A rectangle is smooth on an open set around the unit square. -/
theorem contMDiffOn_seamSquare (c : T.Coupon) : ∃ O, IsOpen O ∧ unitSquare ⊆ O ∧
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (seamSquare P a T c) O := by
  have hc : ContDiff ℝ ∞ (T.sketch.cubeSquare 0 1 c) := by
    unfold GraphSketch.cubeSquare
    fun_prop
  exact ⟨_, isOpen_seamDomain.preimage hc.continuous,
    fun _ hq => cubeSquare_mem_seamDomain P hT c hq,
    (isSpaceChart_seamColumn P a).contMDiffOn.comp hc.contMDiff.contMDiffOn fun _ h => h⟩

/-- It is immersed. -/
theorem injective_mfderiv_seamSquare (c : T.Coupon) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (seamSquare P a T c) q) := fun v w h => by
  have h' := (mfderiv_seamSquare P hT c hq v).symm.trans (h.trans (mfderiv_seamSquare P hT c hq w))
  obtain ⟨A, hA, -⟩ :=
    (isSpaceChart_seamColumn P a).preservesAt _ (cubeSquare_mem_seamDomain P hT c hq)
  have h'' := A.injective ((hA _).trans (h'.trans (hA _).symm))
  exact Prod.ext (mul_left_cancel₀ (sub_pos.2 (T.rect_mem c).2.1).ne'
      (congrArg (fun u : ℝ × ℝ × ℝ => u.2.1) h''))
    (mul_left_cancel₀ (sub_pos.2 (T.rect_mem c).2.2.2).ne'
      (congrArg (fun u : ℝ × ℝ × ℝ => u.2.2) h''))

/-- It is inside the cylinder. -/
theorem seamSquare_mem_interior (c : T.Coupon) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    seamSquare P a T c q ∈ (𝓡∂ (2 + 1)).interior (BordismB.cylinder S.surface).carrier :=
  bandPoint_mem_interior P a (p := seamBox (T.sketch.cubeSquare 0 1 c q))
    (cubeSquare_mem_seamDomain P hT c hq).1

/-- Rectangles meet only as themselves. -/
theorem seamSquare_inj {c c' : T.Coupon} {q q' : ℝ × ℝ} (hq : q ∈ unitSquare)
    (hq' : q' ∈ unitSquare) (h : seamSquare P a T c q = seamSquare P a T c' q') :
    c = c' ∧ q = q' := by
  obtain ⟨x, hx, z, hz, he, hcol, hxq, hzq⟩ := seamSquare_eq P hT c hq
  obtain ⟨x', hx', z', hz', he', hcol', hxq', hzq'⟩ := seamSquare_eq P hT c' hq'
  rw [he, he'] at h
  obtain ⟨-, hxx⟩ := seamColumn_inj P (column_subset_seamDomain hcol)
    (column_subset_seamDomain hcol') h
  simp only [Prod.mk.injEq] at hxx
  obtain ⟨-, rfl, rfl⟩ := hxx
  obtain rfl : c = c' := by
    by_contra hne
    rcases T.rect_disjoint c c' hne with h | h | h | h
    · linarith [hx.2, hx'.1]
    · linarith [hx.1, hx'.2]
    · linarith [hz.2, hz'.1]
    · linarith [hz.1, hz'.2]
  exact ⟨rfl, Prod.ext
    (mul_left_cancel₀ (sub_pos.2 (T.rect_mem c).2.1).ne' (by linarith [hxq.symm.trans hxq']))
    (mul_left_cancel₀ (sub_pos.2 (T.rect_mem c).2.2.2).ne' (by linarith [hzq.symm.trans hzq']))⟩

/-- The place of a leg on the base of a rectangle. -/
def seamFoot (T : StraightData (P.algebra a).obj) (c : T.Coupon) (r : T.Ribbon) : ℝ :=
  (T.place r - (T.rect c).1.1) / ((T.rect c).1.2 - (T.rect c).1.1)

/-- **A leg leaves its rectangle across the base, framed on the front.** -/
theorem seamStrand_leg (c : T.Coupon) (top : Bool) {r : T.Ribbon}
    (hr : r ∈ cond top (T.above c) (T.below c)) :
    seamFoot P T c r ∈ Ioo (0 : ℝ) 1 ∧
    seamStrand P a T r (level (!top)) = seamSquare P a T c (seamFoot P T c r, level top) ∧
    ∃ (α : ℝ) (β : ℝ) (v₁ v₂ : EuclideanSpace ℝ (Fin (2 + 1))),
      v₁ = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (seamSquare P a T c) (seamFoot P T c r, level top)
        ((1 : ℝ), (0 : ℝ)) ∧
      v₂ = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (seamSquare P a T c) (seamFoot P T c r, level top)
        ((0 : ℝ), (1 : ℝ)) ∧
      0 < β ∧
      (-outward (!top)) • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (seamStrand P a T r) (Icc 0 1)
          (level (!top)) (1 : ℝ) : EuclideanSpace ℝ (Fin (2 + 1))) =
        α • v₁ + (β * outward top) • v₂ ∧
      ∃ φ : ℝ × ℝ × ℝ → (BordismB.cylinder S.surface).carrier,
        φ 0 = seamStrand P a T r (level (!top)) ∧
        MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ∧
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
          (BordismB.cylinder S.surface).orientation φ 0 ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = v₁ ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((0 : ℝ), (1 : ℝ), (0 : ℝ)) = v₂ ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((0 : ℝ), (0 : ℝ), (1 : ℝ)) =
          seamFraming P a T r (seamTime P a T r (level (!top))) := by
  set z : ℝ := cond top (T.rect c).2.2 (T.rect c).2.1 with hz
  set w := (T.rect c).1.2 - (T.rect c).1.1
  set h := (T.rect c).2.2 - (T.rect c).2.1
  have hw : 0 < w := sub_pos.2 (T.rect_mem c).2.1
  have hh : 0 < h := sub_pos.2 (T.rect_mem c).2.2.2
  obtain ⟨hzt, hplace, hth⟩ : seamTime P a T r (level (!top)) = seamAngle z ∧
      T.place r ∈ Ioo (T.rect c).1.1 (T.rect c).1.2 ∧
        (seamAngle z < 1 ∧ z ∈ Ioo (0 : ℝ) 1) := by
    obtain ⟨h0, h1⟩ := hT.rect_level c
    have hlt := (T.rect_mem c).2.2.2
    have hzm : z ∈ Ioo (0 : ℝ) 1 := by
      cases top <;> simp only [hz, cond] <;> constructor <;> linarith
    refine ⟨?_, ?_, by simp only [seamAngle]; linarith [hzm.2], hzm⟩
    · rw [seamTime_level]
      cases top
      · simp only [cond] at hr
        have hnb : ¬ 1 < (T.rect c).2.1 := by linarith
        simp [seamEnd, hnb, hz, (T.below_end c r hr).1]
      · simp only [cond] at hr
        simp [hz, (T.above_end c r hr).1]
    · cases top <;> simp only [cond] at hr
      exacts [(T.below_end c r hr).2, (T.above_end c r hr).2]
  have hfoot : seamFoot P T c r ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.2 hplace.1) hw, (div_lt_one hw).2 (by simp only [w]; linarith [hplace.2])⟩
  have hq : ((seamFoot P T c r, level top) : ℝ × ℝ) ∈ unitSquare :=
    ⟨Ioo_subset_Icc_self hfoot, RibbonGraphB.level_mem_Icc top⟩
  set p : ℝ × ℝ × ℝ := (1 / 2, T.place r, z) with hpdef
  have hsq : T.sketch.cubeSquare 0 1 c (seamFoot P T c r, level top) = p := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show (T.rect c).1.1 + w * seamFoot P T c r = T.place r
      rw [seamFoot, mul_div_cancel₀ _ hw.ne']
      ring
    · cases top <;> simp [GraphSketch.cubeSquare, hpdef, hz, level]
  have hp : p ∈ seamDomain := hsq ▸ cubeSquare_mem_seamDomain P hT c hq
  have hz2 : z ∈ Ico (-1 : ℝ) 2 := ⟨by linarith [hth.2.1], by linarith [hth.2.2]⟩
  obtain ⟨hpt, hfr⟩ := seamCurve_eq_seamColumn P hT r hz2.2.le
  let L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (seamColumn P a) p
  have hv : ∀ v : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (seamSquare P a T c)
      (seamFoot P T c r, level top) v : EuclideanSpace ℝ (Fin (2 + 1))) =
        L (0, w * v.1, h * v.2) := fun v => by
    rw [mfderiv_seamSquare P hT c hq v, hsq]
    rfl
  set k := seamEnd P a T r - seamAngle (T.levels r).1
  have hk : 0 < k := seamTime_length_pos P hT r
  have hvel : (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (seamStrand P a T r) (Icc 0 1)
      (level (!top)) (1 : ℝ) : EuclideanSpace ℝ (Fin (2 + 1))) = (k * (10 / 3)) • L (0, 0, 1) := by
    rw [mfderivWithin_seamStrand P hT r (RibbonGraphB.level_mem_Icc _) (Or.inl (hzt ▸ hth.1)), hzt,
      show L (0, 0, 1) = _ from seamCurve_velocity P hT r hz2, smul_smul]
    congr 1
    ring
  refine ⟨hfoot, ?_, 0, k * (10 / 3) / h, _, _, rfl, rfl, by positivity, ?_, ?_⟩
  · simp only [seamStrand, seamSquare]
    rw [hzt, hpt, hsq]
  · rw [hv, hv, zero_smul, zero_add, hvel]
    refine ((smul_smul (-outward (!top)) (k * (10 / 3)) (L (0, 0, 1))).trans
      (map_smul L _ _).symm).trans (Eq.trans (congrArg L ?_) (map_smul L _ _))
    cases top <;> simp [outward] <;> field_simp
  have hdet : 0 < RibbonGraphB.det3 ((0 : ℝ), w, (0 : ℝ)) (0, 0, h) (1, 0, 0) := by
    simp [RibbonGraphB.det3]
    positivity
  set f := RibbonGraphB.frameMap ((0 : ℝ), w, (0 : ℝ)) (0, 0, h) (1, 0, 0) with hf
  set A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun u => p + f u
  have hA0 : A 0 = p := by simp [A]
  have hA : HasFDerivAt A f 0 := f.hasFDerivAt.const_add p
  have hP : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (seamColumn P a) (A 0) :=
    hA0.symm ▸ (isSpaceChart_seamColumn P a).mdifferentiableAt hp
  have hd : ∀ u, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (seamColumn P a ∘ A) 0 u = L (f u) :=
    fun u => by
    rw [mfderiv_comp_apply 0 hP hA.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
      hA.fderiv, hA0]
    rfl
  refine ⟨seamColumn P a ∘ A, ?_, hP.comp 0 hA.differentiableAt.mdifferentiableAt,
    Manifold.Orientation.PreservesAt.comp (g := seamColumn P a) (f := A)
      (hA0.symm ▸ (isSpaceChart_seamColumn P a).preservesAt p hp)
      (RibbonGraphB.preservesAt_add_frameMap p hdet 0)
      hP hA.differentiableAt.mdifferentiableAt, ?_, ?_, ?_⟩
  · simp only [Function.comp_apply, hA0, seamStrand]
    rw [hzt, hpt]
  · refine (hd _).trans (Eq.trans (congrArg L ?_) (hv _).symm)
    simp [hf, RibbonGraphB.frameMap_apply]
  · refine (hd _).trans (Eq.trans (congrArg L ?_) (hv _).symm)
    simp [hf, RibbonGraphB.frameMap_apply]
  · rw [hzt, hfr]
    refine (hd _).trans (Eq.trans (congrArg L ?_) (mfderiv_seamColumn_depth P a hp))
    simp [hf, RibbonGraphB.frameMap_apply]

end FieldTheoryResults.RTDefect

end
