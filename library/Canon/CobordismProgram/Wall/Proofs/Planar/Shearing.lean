import Canon.CobordismProgram.Wall.Proofs.Planar.Excision
import Canon.CobordismProgram.Wall.Proofs.Slices.RisingSides
import Mathlib.Topology.UrysohnsLemma

/-!
# Planar walls which are crossed or rise at each point

In the planar part a frame whose first vector is tangent to the wall is crossed by the last time
where that vector moves it, and elsewhere the wall rises.  Shearing the first vector along the
second makes it tangent to the wall and keeps all that is asked of planar frames, of crossed and of
rising ones.  So the planar surfaces whose walls are at each point crossed or rising include by a
weak equivalence at every index in the planar ones.

## Main definitions

* `CobordismProgram.Walls.Planar.upperValues`: the plane off the closed downward ray.
* `CobordismProgram.Walls.Planar.crossedPoint`, `splitPlanarSide`, `risingPlanarSide`.
* `CobordismProgram.Walls.Planar.shearField σ f`: the shear of the frames by a function.

## Main results

* `CobordismProgram.Walls.Planar.isWeakEquivalence_splitPlanarSide`.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismLow (Opens.fieldBord Opens.value Local.Index)
open CobordismLow.DimensionOne (pullField pullFamily pullPoint)
open CobordismLow.Tower (PointProperty IsPointProperty)
open CobordismGeneral.Slices (lastTimes)
open CobordismProgram.Excision (Side IsAdmissible sideSub mem_pull_sideSub)
open scoped Topology Matrix

noncomputable section

namespace CobordismProgram.Walls.Planar

open CobordismLow

variable {m : ℕ} {k : Fin 2 → ℕ} {a b : SimplexCategory}

/-- The plane off the closed downward ray. -/
def upperValues : Set (Fin 2 → ℝ) := {b | b 0 ≠ 0 ∨ 0 < b 1}

/-- The plane off the closed downward ray is open. -/
theorem isOpen_upperValues : IsOpen upperValues :=
  (isOpen_ne_fun (continuous_apply 0) continuous_const).union
    (isOpen_lt continuous_const (continuous_apply 1))

/-- The two determinants of the times agree. -/
theorem timesDet_eq (w : Fin 2 → Ambient 2) :
    timesDet w = planeDet (timesRow 0 w) (lastTimes w) :=
  rfl

/-- At the points of the wall the last time crosses it regularly. -/
def crossedPoint : PointProperty (frameType 2 2) := fun _ _ _ σ p ↦
  p.1.1.1 0 = 0 → IsRegularPair (lastTimes (Opens.value σ p)) (wallDiff (Opens.value σ p))

/-- Being crossed is a condition at the points. -/
theorem isPointProperty_crossedPoint : IsPointProperty crossedPoint :=
  isPointProperty_onWall (C := {w | IsRegularPair (lastTimes w) (wallDiff w)})
    (isOpen_setOf_isRegularPair.preimage
      (((Walls.continuous_timesRow (Fin.last 1)).prodMk Walls.continuous_wallDiff)))

/-- In the plane a frame is crossed when the first vector has at the last time the sign it has
along the wall, with a positive second one. -/
theorem isRegularPair_iff {w : Fin 2 → Ambient 2} :
    IsRegularPair (lastTimes w) (wallDiff w) ↔
      0 < wallDiff w 1 ∧ 0 < lastTimes w 0 * wallSlope w := by
  simp only [IsRegularPair, wallSlope, dotProduct, show Fin.last 1 = (1 : Fin 2) from rfl]
  erw [Fin.sum_univ_two, Fin.sum_univ_two]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> nlinarith

/-- **Planar walls which are crossed or rise at each point.** -/
def splitPlanarSide : Side (frameType 2 2) where
  everywhere _ _ _ σ p :=
    planarRegionSide.everywhere σ p ∧ (crossedPoint σ p ∨ risingPoint σ p)
  overCut := wallCrossing
  isPointProperty_everywhere :=
    { congr := fun h ↦ and_congr (planarRegionSide.isPointProperty_everywhere.congr h)
        (or_congr (isPointProperty_crossedPoint.congr h) (isPointProperty_risingPoint.congr h))
      isOpen := fun σ ↦ (planarRegionSide.isPointProperty_everywhere.isOpen σ).inter
        ((isPointProperty_crossedPoint.isOpen σ).union (isPointProperty_risingPoint.isOpen σ)) }
  isPointProperty_overCut := isPointProperty_wallCrossing

/-- **Planar walls which rise.** -/
def risingPlanarSide : Side (frameType 2 2) where
  everywhere _ _ _ σ p := planarRegionSide.everywhere σ p ∧ risingPoint σ p
  overCut := wallCrossing
  isPointProperty_everywhere :=
    { congr := fun h ↦ and_congr (planarRegionSide.isPointProperty_everywhere.congr h)
        (isPointProperty_risingPoint.congr h)
      isOpen := fun σ ↦ (planarRegionSide.isPointProperty_everywhere.isOpen σ).inter
        (isPointProperty_risingPoint.isOpen σ) }
  isPointProperty_overCut := isPointProperty_wallCrossing

/-- Planar walls which are crossed or rise are planar. -/
theorem sideSub_splitPlanarSide_le : sideSub splitPlanarSide ≤ sideSub planarRegionSide :=
  fun _ _ _ h ↦ ⟨fun p ↦ (h.1 p).1, h.2⟩

/-- The first vector of a frame sheared along the second. -/
def shearedFrame (w : Fin 2 → Ambient 2) (c : ℝ) : Fin 2 → Ambient 2 := ![w 0 - c • w 1, w 1]

/-- The shear is continuous. -/
theorem continuous_shearedFrame :
    Continuous fun z : (Fin 2 → Ambient 2) × ℝ ↦ shearedFrame z.1 z.2 :=
  continuous_pi (Fin.forall_fin_two.2
    ⟨((continuous_apply 0).comp continuous_fst).sub
      (continuous_snd.smul ((continuous_apply 1).comp continuous_fst)),
      ((continuous_apply 1).comp continuous_fst :
        Continuous fun z : (Fin 2 → Ambient 2) × ℝ ↦ z.1 1)⟩)

/-- Sheared frames are admissible. -/
theorem isAdmissible_shearedFrame {W : Submodule ℝ (Ambient 2)} {w : Fin 2 → Ambient 2}
    (h : (frameType 2 2).IsAdmissible W w) (c : ℝ) :
    (frameType 2 2).IsAdmissible W (shearedFrame w c) := by
  refine ⟨?_, Fin.forall_fin_two.2 ⟨sub_mem (h.2 0) (W.smul_mem c (h.2 1)), h.2 1⟩⟩
  have hl : LinearIndependent ℝ ![w 0, w 1] := by
    convert (h.1 : LinearIndependent ℝ w)
    exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  refine LinearIndependent.pair_iff.2 fun s t hst ↦ ?_
  obtain ⟨hs, ht⟩ := LinearIndependent.pair_iff.1 hl s (t - s * c) (by
    rw [← hst]
    module)
  exact ⟨hs, by rw [hs, zero_mul, sub_zero] at ht; exact ht⟩


/-- A family with its frames sheared by a function. -/
def shearField (σ : StructuredFamily (fieldStructure (frameType 2 2)) m k a)
    (f : C(σ.family.total, ℝ)) : StructuredFamily (fieldStructure (frameType 2 2)) m k a :=
  let φ : TangentField (frameType 2 2) σ.family.total := σ.str
  ⟨σ.family,
    { value := fun p ↦ shearedFrame (Opens.value σ p) (f p)
      continuous_value := continuous_shearedFrame.comp ((continuous_frame σ).prodMk f.continuous)
      isAdmissible := fun p ↦ isAdmissible_shearedFrame (φ.isAdmissible p) (f p) }⟩

section Sheared

variable (w : Fin 2 → Ambient 2) (c : ℝ)

/-- The last times of a sheared frame. -/
theorem lastTimes_shearedFrame :
    lastTimes (shearedFrame w c) 0 = lastTimes w 0 - c * lastTimes w 1 ∧
      lastTimes (shearedFrame w c) 1 = lastTimes w 1 := by
  simp [lastTimes, shearedFrame]

/-- The first coordinates of a sheared frame. -/
theorem wallDiff_shearedFrame :
    wallDiff (shearedFrame w c) 0 = wallDiff w 0 - c * wallDiff w 1 ∧
      wallDiff (shearedFrame w c) 1 = wallDiff w 1 := by
  simp [wallDiff, wallCoord, shearedFrame]

/-- The first times of a sheared frame. -/
theorem timesRow_shearedFrame :
    timesRow 0 (shearedFrame w c) 0 = timesRow 0 w 0 - c * timesRow 0 w 1 ∧
      timesRow 0 (shearedFrame w c) 1 = timesRow 0 w 1 := by
  simp [timesRow, shearedFrame]

/-- Shearing keeps the determinant of the times. -/
theorem timesDet_shearedFrame : timesDet (shearedFrame w c) = timesDet w := by
  simp [timesDet, shearedFrame]
  ring

/-- Shearing keeps the slope along the wall. -/
theorem wallSlope_shearedFrame : wallSlope (shearedFrame w c) = wallSlope w := by
  simp only [wallSlope, lastTimes_shearedFrame, wallDiff_shearedFrame]
  ring

/-- Shearing keeps the rise. -/
theorem planeDet_shearedFrame :
    planeDet (timesRow 0 (shearedFrame w c)) (wallDiff (shearedFrame w c)) =
      planeDet (timesRow 0 w) (wallDiff w) := by
  simp only [planeDet, timesRow_shearedFrame, wallDiff_shearedFrame]
  ring

variable {w} {r : ℝ}

/-- Shearing towards the tangent of the wall keeps the sign of the first vector along it. -/
theorem pos_mul_wallSlope_shearedFrame (hr : r ∈ Icc (0 : ℝ) 1) (hd : 0 < wallDiff w 1)
    (h : 0 < lastTimes w 0 * wallSlope w) :
    0 < lastTimes (shearedFrame w (r * (wallDiff w 0 / wallDiff w 1))) 0 * wallSlope w := by
  have e : lastTimes (shearedFrame w (r * (wallDiff w 0 / wallDiff w 1))) 0 * wallSlope w *
      wallDiff w 1 = (1 - r) * (lastTimes w 0 * wallSlope w * wallDiff w 1) +
        r * (wallSlope w * wallSlope w) := by
    rw [(lastTimes_shearedFrame _ _).1]
    field_simp
    simp only [wallSlope]
    ring
  refine (pos_iff_pos_of_mul_pos (b := wallDiff w 1) ?_).2 hd
  rw [e]
  rcases hr.2.eq_or_lt with h1 | h1
  · rw [h1, sub_self, zero_mul, zero_add, one_mul]
    exact mul_self_pos.2 (right_ne_zero_of_mul h.ne')
  · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (mul_pos h hd))
      (mul_nonneg hr.1 (mul_self_nonneg _))

/-- Shearing towards the tangent of the wall keeps frames good. -/
theorem isGoodFrame_shearedFrame (hr : r ∈ Icc (0 : ℝ) 1) (hd : 0 < wallDiff w 1)
    (h : IsGoodFrame w) : IsGoodFrame (shearedFrame w (r * (wallDiff w 0 / wallDiff w 1))) := by
  rw [IsGoodFrame, wallSlope_shearedFrame, (lastTimes_shearedFrame _ _).2]
  exact h.imp id (pos_mul_wallSlope_shearedFrame hr hd)

/-- Shearing towards the tangent of the wall keeps frames crossed. -/
theorem isRegularPair_shearedFrame (hr : r ∈ Icc (0 : ℝ) 1)
    (h : IsRegularPair (lastTimes w) (wallDiff w)) :
    IsRegularPair (lastTimes (shearedFrame w (r * (wallDiff w 0 / wallDiff w 1))))
      (wallDiff (shearedFrame w (r * (wallDiff w 0 / wallDiff w 1)))) := by
  obtain ⟨hd, hX⟩ := isRegularPair_iff.1 h
  refine isRegularPair_iff.2 ⟨by rwa [(wallDiff_shearedFrame _ _).2], ?_⟩
  rw [wallSlope_shearedFrame]
  exact pos_mul_wallSlope_shearedFrame hr hd hX

/-- A planar frame tangent to the wall in its first vector is crossed or rises. -/
theorem crossed_or_rising_of_tangent (hd : 0 < wallDiff w 1) (hd₀ : wallDiff w 0 = 0)
    (hg : IsGoodFrame w) (hdet : 0 < timesDet w) :
    IsRegularPair (lastTimes w) (wallDiff w) ∨ 0 < planeDet (timesRow 0 w) (wallDiff w) := by
  rcases eq_or_ne (lastTimes w 0) 0 with hb | hb
  · refine Or.inr ?_
    have hb₁ : 0 < lastTimes w 1 := hg.resolve_right fun h ↦ by simp [hb] at h
    rw [timesDet_eq] at hdet
    simp only [planeDet, hd₀, mul_zero, sub_zero, hb] at hdet ⊢
    exact mul_pos ((pos_iff_pos_of_mul_pos hdet).2 hb₁) hd
  · refine Or.inl (isRegularPair_iff.2 ⟨hd, ?_⟩)
    have e : lastTimes w 0 * wallSlope w = lastTimes w 0 * lastTimes w 0 * wallDiff w 1 := by
      simp only [wallSlope, hd₀]
      ring
    rw [e]
    exact mul_pos (mul_self_pos.2 hb) hd

end Sheared

/-- The coefficient of a shear which makes the first vector tangent to the wall and keeps the last
times upper, chosen along the family. -/
theorem exists_shearFunction (x : StructuredFamily (fieldStructure (frameType 2 2)) m k b)
    (hx : IsAdmissible planarRegionSide x) :
    ∃ f : C(x.family.total, ℝ),
      (∀ p : x.family.total, p.1.1.1 0 = 0 →
        f p = wallDiff (frame x p) 0 / wallDiff (frame x p) 1) ∧
      ∀ p : x.family.total, ∀ r ∈ Icc (0 : ℝ) 1,
        IsUpperFrame (shearedFrame (frame x p) (r * f p)) := by
  set T := x.family.total
  have hwall : Continuous fun p : T ↦ p.1.1.1 0 := by fun_prop
  let W : Set T := {p | p.1.1.1 0 = 0}
  have hW : IsClosed W := isClosed_eq hwall continuous_const
  let O : Set T := {p | 0 < wallDiff (frame x p) 1 ∧ ∀ r ∈ Icc (0 : ℝ) 1,
    IsUpperFrame (shearedFrame (frame x p) (r * (wallDiff (frame x p) 0 / wallDiff (frame x p) 1)))}
  have hO : IsOpen O := by
    refine isOpen_iff_mem_nhds.2 fun p hp ↦ ?_
    have h₁ : ∀ᶠ q in 𝓝 p, 0 < wallDiff (frame x q) 1 :=
      ((continuous_wallDiff 1).comp (continuous_frame x)).continuousAt.eventually_const_lt hp.1
    refine h₁.and ((isCompact_Icc.eventually_forall_of_forall_eventually fun r hr ↦ ?_))
    have hc : ContinuousAt (fun q : T × ℝ ↦ lastTimes (shearedFrame (frame x q.1)
        (q.2 * (wallDiff (frame x q.1) 0 / wallDiff (frame x q.1) 1)))) (p, r) := by
      refine ((Walls.continuous_timesRow (Fin.last 1)).comp
        continuous_shearedFrame).continuousAt.comp (f := fun q : T × ℝ ↦ (frame x q.1,
          q.2 * (wallDiff (frame x q.1) 0 / wallDiff (frame x q.1) 1))) ?_
      have hf : Continuous fun q : T × ℝ ↦ frame x q.1 := (continuous_frame x).comp continuous_fst
      exact hf.continuousAt.prodMk (continuous_snd.continuousAt.mul
        (((continuous_wallDiff 0).comp hf).continuousAt.div
          ((continuous_wallDiff 1).comp hf).continuousAt hp.1.ne'))
    exact hc.eventually_mem (isOpen_upperValues.mem_nhds (hp.2 r hr))
  have hWO : W ⊆ O := fun p hp ↦
    ⟨(hx.1 p).1.1 hp, fun r hr ↦
      (isGoodFrame_shearedFrame hr ((hx.1 p).1.1 hp) ((hx.1 p).2.2.2 hp)).isUpperFrame⟩
  have : TopologicalSpace.MetrizableSpace (Point 2 b.len) :=
    inferInstanceAs (TopologicalSpace.MetrizableSpace (Ambient 2 × Canon.TopologicalSimplex b.len))
  obtain ⟨χ, hχ₀, hχ₁, hχ⟩ := exists_continuous_zero_one_of_isClosed hO.isClosed_compl hW
    (disjoint_compl_left_iff_subset.2 hWO)
  have hpos : ∀ p : T, 0 < max (wallDiff (frame x p) 1) 0 + max (1 - 2 * χ p) 0 := fun p ↦ by
    by_cases h : p ∈ O
    · exact add_pos_of_pos_of_nonneg (lt_max_of_lt_left h.1) (le_max_right _ _)
    · refine add_pos_of_nonneg_of_pos (le_max_right _ _) (lt_max_of_lt_left ?_)
      simp [hχ₀ h]
  refine ⟨⟨fun p ↦ max 0 (2 * χ p - 1) * wallDiff (frame x p) 0 /
    (max (wallDiff (frame x p) 1) 0 + max (1 - 2 * χ p) 0), ?_⟩, fun p hp ↦ ?_, fun p r hr ↦ ?_⟩
  · exact (((continuous_const.max ((continuous_const.mul χ.continuous).sub continuous_const))).mul
      ((continuous_wallDiff 0).comp (continuous_frame x))).div
        ((((continuous_wallDiff 1).comp (continuous_frame x)).max continuous_const).add
          ((continuous_const.sub (continuous_const.mul χ.continuous)).max continuous_const))
        fun p ↦ (hpos p).ne'
  · have hd := (hWO hp).1
    simp [hχ₁ hp, max_eq_left hd.le]
    norm_num
  · change IsUpperFrame (shearedFrame _ (r * (_ / _)))
    rcases le_total (χ p) (1 / 2) with h | h
    · rw [max_eq_left (by linarith : 2 * χ p - 1 ≤ 0), zero_mul, zero_div, mul_zero]
      rw [show shearedFrame (frame x p) 0 = frame x p from
        funext (Fin.forall_fin_two.2 ⟨by simp [shearedFrame], rfl⟩)]
      exact (hx.1 p).2.2.1
    · have hp : p ∈ O := by_contra fun hp ↦ by
        rw [hχ₀ hp] at h
        norm_num at h
      rw [max_eq_left hp.1.le, max_eq_right (by linarith : 1 - 2 * χ p ≤ 0), add_zero,
        mul_div_assoc, ← mul_assoc]
      refine hp.2 _ ⟨mul_nonneg hr.1 (le_max_left _ _), mul_le_one₀ hr.2 (le_max_left _ _)
        (max_le zero_le_one (by linarith [(hχ p).2]))⟩

/-- The shear by a multiple of a function at each stage. -/
def shearSweep (x : StructuredFamily (fieldStructure (frameType 2 2)) m k b)
    (f : C(x.family.total, ℝ))
    (w : C(Canon.TopologicalSimplex a.len, unitInterval × Canon.TopologicalSimplex b.len)) :
    StructuredFamily (fieldStructure (frameType 2 2)) m k a :=
  shearField (pullField (ContinuousMap.snd.comp w) x)
    ⟨fun p ↦ ((w p.1.2).1 : ℝ) * f (pullPoint (ContinuousMap.snd.comp w) x.family p),
      (continuous_subtype_val.comp (continuous_fst.comp (w.continuous.comp
        (continuous_snd.comp continuous_subtype_val)))).mul (f.continuous.comp
          (DimensionOne.continuous_pullPoint _ _))⟩

/-- A split planar point of a member is one of the family. -/
theorem splitPlanar_of_atParam {x : StructuredFamily (fieldStructure (frameType 2 2)) m k b}
    (p : x.family.total)
    (h : IsAdmissible splitPlanarSide (CobordismLow.Generic.atParam x p.1.2)) :
    splitPlanarSide.everywhere x p := by
  have hmem : ((p.1.1, stdSimplex.vertex 0) : Point 2 0) ∈
      (CobordismLow.Generic.atParam x p.1.2).family.total := by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
    exact mem_iUnion.2 ⟨β, hβ⟩
  exact (splitPlanarSide.isPointProperty_everywhere.congr (CobordismLow.Tower.isAlikeAt_of_isPiece
    (CobordismLow.Stage.isPiece_pullField 0 x (ContinuousMap.const _ p.1.2)) ⟨_, hmem⟩)).1
      (h.1 ⟨_, hmem⟩)

/-- **Planar walls can be made crossed or rising at each point.** -/
theorem isWeakEquivalence_splitPlanarSide (d : Local.Index 2) :
    HigherCat.IsWeakEquivalence
      ((Local.Sub.homOfLE sideSub_splitPlanarSide_le).app d) := by
  have := CobordismProgram.Strata.kanComplex_sideSub splitPlanarSide d
  have := CobordismProgram.Strata.kanComplex_sideSub planarRegionSide d
  refine (Stage.fieldPullbacks (frameType 2 2)).isWeakEquivalence_homOfLE_of_deformations
    sideSub_splitPlanarSide_le (fun {_ _ _} u {_} h ↦ mem_pull_sideSub _ u h) fun {l} x hxS hx ↦ ?_
  let x' : StructuredFamily (fieldStructure (frameType 2 2)) _ _ ⦋l⦌ := x
  obtain ⟨f, hf₁, hf₂⟩ := exists_shearFunction x' hxS
  have hB : ∀ {a : ℕ} (w : C(Canon.TopologicalSimplex a, unitInterval ×
      Canon.TopologicalSimplex l)),
      IsAdmissible planarRegionSide (shearSweep (a := ⦋a⦌) x' f w) := by
    intro a w
    have hy := mem_pull_sideSub planarRegionSide (l := l) (ContinuousMap.snd.comp w) hxS
    refine ⟨fun p ↦ ?_, fun i j p hp ↦ hy.2 i j p hp⟩
    let p₀ := pullPoint (b := ⦋l⦌) (ContinuousMap.snd.comp w) x'.family p
    have hr : ((w p.1.2).1 : ℝ) ∈ Icc (0 : ℝ) 1 := (w p.1.2).1.2
    have hval : frame (shearSweep (a := ⦋a⦌) x' f w) p =
        shearedFrame (frame x' p₀) ((w p.1.2).1 * f p₀) := rfl
    have hdet : 0 < timesDet (frame (shearSweep (a := ⦋a⦌) x' f w) p) := by
      rw [hval, timesDet_shearedFrame]
      exact (hxS.1 p₀).2.1
    have hgood : p.1.1.1 0 = 0 → IsGoodFrame (frame (shearSweep (a := ⦋a⦌) x' f w) p) := by
      intro h0
      rw [hval, hf₁ p₀ h0]
      exact isGoodFrame_shearedFrame hr ((hxS.1 p₀).1.1 h0) ((hxS.1 p₀).2.2.2 h0)
    refine ⟨⟨fun h0 ↦ ?_, fun h0 ↦ ⟨hdet, hgood h0⟩⟩, hdet, ?_, hgood⟩
    · rw [hval, (wallDiff_shearedFrame _ _).2]
      exact (hxS.1 p₀).1.1 h0
    · change IsUpperFrame (frame (shearSweep (a := ⦋a⦌) x' f w) p)
      rw [hval]
      exact hf₂ p₀ _ hr
  refine ⟨fun {a} w ↦ shearSweep (a := ⦋a⦌) x' f w, fun {a a'} α w ↦ ?_, fun {a} u ↦ ?_,
    hB, fun {a} w hw ↦ ?_⟩
  · refine ((Stage.fieldPullbacks (frameType 2 2)).pull_map α _).symm.trans ?_
    exact StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl
  · refine StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ ?_
    change shearedFrame _ ((0 : ℝ) * _) = _
    rw [zero_mul]
    exact funext (Fin.forall_fin_two.2 ⟨by simp [shearedFrame]; rfl, rfl⟩)
  · refine ⟨fun p ↦ ⟨(hB w).1 p, ?_⟩, (hB w).2⟩
    let p₀ := pullPoint (b := ⦋l⦌) (ContinuousMap.snd.comp w) x'.family p
    have hval : frame (shearSweep (a := ⦋a⦌) x' f w) p =
        shearedFrame (frame x' p₀) ((w p.1.2).1 * f p₀) := rfl
    by_cases h0 : p.1.1.1 0 = 0
    swap
    · exact Or.inl fun h ↦ absurd h h0
    have hd : 0 < wallDiff (frame x' p₀) 1 := (hxS.1 p₀).1.1 h0
    suffices h : IsRegularPair (lastTimes (frame (shearSweep (a := ⦋a⦌) x' f w) p))
        (wallDiff (frame (shearSweep (a := ⦋a⦌) x' f w) p)) ∨
        0 < planeDet (timesRow 0 (frame (shearSweep (a := ⦋a⦌) x' f w) p))
          (wallDiff (frame (shearSweep (a := ⦋a⦌) x' f w) p)) from
      h.imp (fun h _ ↦ h) fun h _ ↦ h
    rw [hval, hf₁ p₀ h0]
    rcases hw p.1.2 with h₁ | h₁
    · have hr1 : ((w p.1.2).1 : ℝ) = 1 := congrArg Subtype.val h₁
      have hr : ((w p.1.2).1 : ℝ) ∈ Icc (0 : ℝ) 1 := (w p.1.2).1.2
      refine crossed_or_rising_of_tangent (by rwa [(wallDiff_shearedFrame _ _).2]) ?_
        (isGoodFrame_shearedFrame hr hd ((hxS.1 p₀).2.2.2 h0))
        (by rw [timesDet_shearedFrame]; exact (hxS.1 p₀).2.1)
      rw [(wallDiff_shearedFrame _ _).1, hr1, one_mul, div_mul_cancel₀ _ hd.ne', sub_self]
    · have hsplit : splitPlanarSide.everywhere x' p₀ := splitPlanar_of_atParam p₀
        (CobordismProgram.Strata.atParam_mem_of_boundary
          (fun {_ _ _} u {_} h ↦ mem_pull_sideSub splitPlanarSide u h) x hx (w p.1.2).2 h₁)
      rcases hsplit.2 with h | h
      · exact Or.inl (isRegularPair_shearedFrame (w p.1.2).1.2 (h h0))
      · exact Or.inr (by rw [planeDet_shearedFrame]; exact h h0)

end CobordismProgram.Walls.Planar
