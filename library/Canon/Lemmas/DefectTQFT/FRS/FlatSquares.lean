/-
Squares and segments in the flat disc.
-/
import Canon.Lemmas.DefectTQFT.FRS.FlatCut
import Canon.RibbonGraph.Graph
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Squares and segments in the flat disc

Maps into the disc given in its coordinates, with their differentials, and the two squares about
the centre of which one turns with the orientation and the other against it.

## Main definitions

* `DefectTQFT.FlatDisc.bareSheet M`: the flat disc without insertions.
* `DefectTQFT.FlatDisc.upright`, `DefectTQFT.FlatDisc.mirror`: the two squares.
* `DefectTQFT.FlatDisc.segment x`: the segment over `x` from below up to the upright square.

## Main results

* `DefectTQFT.FlatDisc.flatDeriv_comp`: the differential of such a map in the coordinates.
* `DefectTQFT.FlatDisc.not_isPositivePair_mirror`: the mirrored square is negative at its corner.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory MonObj Set Filter BordismB DefectTQFT.FRS

noncomputable section

universe w v u

namespace DefectTQFT.FlatDisc

section Sheet

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A]

/-- The flat disc without insertions, its boundary labelled by the module `M`. -/
def bareSheet (M : Mod C A) : WorldSheet k A where
  carrier := Carrier
  orientation := planarDisc.orientation
  Bulk := Empty
  bulkPt := Empty.elim
  bulkPt_interior b := b.elim
  bulkPt_injective b := b.elim
  bulkVec b := b.elim
  bulkVec_ne_zero b := b.elim
  bulkLeft := Empty.elim
  bulkRight := Empty.elim
  bulkField b := b.elim
  bulkField_mem b := b.elim
  Bdry := Empty
  bdryPt := Empty.elim
  bdryPt_boundary b := b.elim
  bdryPt_injective b := b.elim
  bdryVec b := b.elim
  bdryVec_ne_zero b := b.elim
  bdryVec_tangent b := b.elim
  bdryColour := Empty.elim
  bdrySource := Empty.elim
  bdryTarget := Empty.elim
  bdryField b := b.elim
  bdryField_mem b := b.elim
  segmentLabel _ := M
  isLocallyConstant_segmentLabel := IsLocallyConstant.const M
  segmentLabel_near b := b.elim

end Sheet

theorem mfderivWithin_flatPt_comp_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ × ℝ} {s : Set E} (hg : ContDiff ℝ ∞ g) (hs : MapsTo g s disc) :
    ContMDiffOn 𝓘(ℝ, E) (𝓡∂ 2) ∞ (fun x => flatPt (g x)) s :=
  contMDiffOn_flatPt.comp hg.contMDiff.contMDiffOn hs

/-- In the coordinates the differential is that of the map into the plane. -/
theorem flatDeriv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ × ℝ}
    {s : Set E} (hg : ContDiff ℝ ∞ g) (hs : MapsTo g s disc) {x : E} (hx : x ∈ s)
    (hu : UniqueDiffWithinAt ℝ s x) (v : E) :
    flatDeriv (mfderivWithin 𝓘(ℝ, E) (𝓡∂ 2) (fun x => flatPt (g x)) s x v) = fderiv ℝ g x v := by
  have hd : MDifferentiableWithinAt 𝓘(ℝ, E) (𝓡∂ 2) (fun x => flatPt (g x)) s x :=
    (mfderivWithin_flatPt_comp_mem hg hs x hx).mdifferentiableWithinAt (by simp)
  have h := DFunLike.congr_fun (mfderiv_comp_mfderivWithin x
    (contMDiff_flatCoord.mdifferentiable (by simp) _) hd hu.uniqueMDiffWithinAt) v
  have he : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) (flatCoord ∘ fun x => flatPt (g x)) s x =
      fderiv ℝ g x :=
    mfderivWithin_eq_fderivWithin.trans ((fderivWithin_congr'
      (fun y hy => flatCoord_flatPt (hs hy)) hx).trans
        ((hg.differentiable (by simp) x).fderivWithin hu))
  rw [he] at h
  exact h.symm

/-- The square about the centre that turns with the orientation, in coordinates. -/
def uprightMap : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (4⁻¹ : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- The square about the centre that turns against the orientation, in coordinates. -/
def mirrorMap : ℝ × ℝ →L[ℝ] ℝ × ℝ := (4⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ)

/-- The square that turns with the orientation. -/
def upright (q : ℝ × ℝ) : Carrier := flatPt (uprightMap q)

/-- The square that turns against the orientation. -/
def mirror (q : ℝ × ℝ) : Carrier := flatPt (mirrorMap q)

theorem uprightMap_apply (q : ℝ × ℝ) : uprightMap q = (q.2 / 4, q.1 / 4) := by
  simp [uprightMap, div_eq_inv_mul]

theorem mirrorMap_apply (q : ℝ × ℝ) : mirrorMap q = (q.1 / 4, q.2 / 4) := by
  simp [mirrorMap, div_eq_inv_mul, Prod.ext_iff]

theorem quarter_sq {q : ℝ × ℝ} (hq : q ∈ RibbonGraphB.unitSquare) :
    (q.1 / 4) ^ 2 + (q.2 / 4) ^ 2 < 1 := by
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hq
  nlinarith

theorem mapsTo_uprightMap : MapsTo uprightMap RibbonGraphB.unitSquare disc := fun q hq => by
  rw [uprightMap_apply]
  show (q.2 / 4) ^ 2 + (q.1 / 4) ^ 2 ≤ 1
  linarith [quarter_sq hq]

theorem mapsTo_mirrorMap : MapsTo mirrorMap RibbonGraphB.unitSquare disc := fun q hq => by
  rw [mirrorMap_apply]
  exact le_of_lt (a := (q.1 / 4) ^ 2 + (q.2 / 4) ^ 2) (quarter_sq hq)

theorem uniqueDiff_square {q : ℝ × ℝ} (hq : q ∈ RibbonGraphB.unitSquare) :
    UniqueDiffWithinAt ℝ RibbonGraphB.unitSquare q :=
  ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq

theorem flatDeriv_upright {q : ℝ × ℝ} (hq : q ∈ RibbonGraphB.unitSquare) (v : ℝ × ℝ) :
    flatDeriv (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) upright RibbonGraphB.unitSquare q v) =
      (v.2 / 4, v.1 / 4) := by
  refine (flatDeriv_comp uprightMap.contDiff mapsTo_uprightMap hq (uniqueDiff_square hq) v).trans ?_
  rw [uprightMap.fderiv, uprightMap_apply]

theorem flatDeriv_mirror {q : ℝ × ℝ} (hq : q ∈ RibbonGraphB.unitSquare) (v : ℝ × ℝ) :
    flatDeriv (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) mirror RibbonGraphB.unitSquare q v) =
      (v.1 / 4, v.2 / 4) := by
  refine (flatDeriv_comp mirrorMap.contDiff mapsTo_mirrorMap hq (uniqueDiff_square hq) v).trans ?_
  rw [mirrorMap.fderiv, mirrorMap_apply]

/-- The mirrored square is negative, its sides taken in the other order positive. -/
theorem isPositivePair_mirror {q : ℝ × ℝ} (hq : q ∈ RibbonGraphB.unitSquare) :
    IsPositivePair planarDisc.orientation (mirror q)
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) mirror RibbonGraphB.unitSquare q (0, 1))
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) mirror RibbonGraphB.unitSquare q (1, 0)) := by
  rw [isPositivePair_iff, flatDeriv_mirror hq, flatDeriv_mirror hq]
  norm_num

/-- The mirrored square is not positive. -/
theorem not_isPositivePair_mirror {q : ℝ × ℝ} (hq : q ∈ RibbonGraphB.unitSquare) :
    ¬ IsPositivePair planarDisc.orientation (mirror q)
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) mirror RibbonGraphB.unitSquare q (1, 0))
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) mirror RibbonGraphB.unitSquare q (0, 1)) := by
  rw [isPositivePair_iff, flatDeriv_mirror hq, flatDeriv_mirror hq]
  norm_num

/-- The upright square is positive. -/
theorem isPositivePair_upright {q : ℝ × ℝ} (hq : q ∈ RibbonGraphB.unitSquare) :
    IsPositivePair planarDisc.orientation (upright q)
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) upright RibbonGraphB.unitSquare q (1, 0))
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) upright RibbonGraphB.unitSquare q (0, 1)) := by
  rw [isPositivePair_iff, flatDeriv_upright hq, flatDeriv_upright hq]
  norm_num

theorem upright_interior {q : ℝ × ℝ} (hq : q ∈ RibbonGraphB.unitSquare) :
    upright q ∈ (𝓡∂ 2).interior Carrier := by
  rw [mem_interior_iff, upright, flatCoord_flatPt (mapsTo_uprightMap hq), uprightMap_apply]
  linarith [quarter_sq hq]

theorem mirror_interior {q : ℝ × ℝ} (hq : q ∈ RibbonGraphB.unitSquare) :
    mirror q ∈ (𝓡∂ 2).interior Carrier := by
  rw [mem_interior_iff, mirror, flatCoord_flatPt (mapsTo_mirrorMap hq), mirrorMap_apply]
  exact quarter_sq hq

theorem mirror_injOn : InjOn mirror RibbonGraphB.unitSquare := fun q hq q' hq' h => by
  have := flatPt_injOn (mapsTo_mirrorMap hq) (mapsTo_mirrorMap hq') h
  rw [mirrorMap_apply, mirrorMap_apply, Prod.mk.injEq] at this
  exact Prod.ext (by linarith [this.1]) (by linarith [this.2])

theorem upright_injOn : InjOn upright RibbonGraphB.unitSquare := fun q hq q' hq' h => by
  have := flatPt_injOn (mapsTo_uprightMap hq) (mapsTo_uprightMap hq') h
  rw [uprightMap_apply, uprightMap_apply, Prod.mk.injEq] at this
  exact Prod.ext (by linarith [this.2]) (by linarith [this.1])

/-- The segment over `x` that comes up to the bottom base of the upright square. -/
def segmentMap (x s : ℝ) : ℝ × ℝ := ((s - 1) / 4, x / 4)

/-- The segment in the disc. -/
def segment (x s : ℝ) : Carrier := flatPt (segmentMap x s)

theorem contDiff_segmentMap (x : ℝ) : ContDiff ℝ ∞ (segmentMap x) := by
  unfold segmentMap
  fun_prop

theorem mapsTo_segmentMap {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    MapsTo (segmentMap x) (Icc 0 1) disc := fun s hs => by
  show ((s - 1) / 4) ^ 2 + (x / 4) ^ 2 ≤ 1
  nlinarith [hx.1, hx.2, hs.1, hs.2]

theorem contMDiffOn_segment {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (segment x) (Icc 0 1) :=
  mfderivWithin_flatPt_comp_mem (contDiff_segmentMap x) (mapsTo_segmentMap hx)

theorem flatDeriv_segment {x s : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    flatDeriv (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (segment x) (Icc 0 1) s (1 : ℝ)) =
      ((1 / 4, 0) : ℝ × ℝ) := by
  refine (flatDeriv_comp (contDiff_segmentMap x) (mapsTo_segmentMap hx) hs
    (uniqueDiffOn_Icc zero_lt_one s hs) 1).trans ?_
  rw [fderiv_apply_one_eq_deriv]
  exact ((((hasDerivAt_id s).sub_const 1).div_const 4).prodMk (hasDerivAt_const s (x / 4))).deriv

theorem segment_injective {x x' s s' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (h : segment x s = segment x' s') :
    x = x' ∧ s = s' := by
  have := flatPt_injOn (mapsTo_segmentMap hx hs) (mapsTo_segmentMap hx' hs') h
  simp only [segmentMap, Prod.mk.injEq] at this
  exact ⟨by linarith [this.2], by linarith [this.1]⟩

theorem segment_one (x : ℝ) : segment x 1 = upright (x, 0) := by
  rw [segment, upright, uprightMap_apply]
  simp [segmentMap]

theorem segment_eq_upright {x s : ℝ} {q : ℝ × ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) (hq : q ∈ RibbonGraphB.unitSquare) (h : segment x s = upright q) :
    s = 1 ∧ q.2 = 0 := by
  have := flatPt_injOn (mapsTo_segmentMap hx hs) (mapsTo_uprightMap hq) h
  simp only [segmentMap, uprightMap_apply, Prod.mk.injEq] at this
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hq
  exact ⟨by linarith [this.1, hs.2], by linarith [this.1, hs.2]⟩

/-- The velocity of a segment is a quarter of the upward side of the square at its end. -/
theorem velocity_segment_one {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    tangentCoord (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (segment x) (Icc 0 1) 1 (1 : ℝ)) =
      tangentCoord (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) upright RibbonGraphB.unitSquare (x, 0)
        (0, 1)) := by
  have hq : ((x, 0) : ℝ × ℝ) ∈ RibbonGraphB.unitSquare := ⟨hx, le_rfl, zero_le_one⟩
  have key : ∀ (p p' : Carrier) (u : TangentSpace (𝓡∂ 2) p) (w : TangentSpace (𝓡∂ 2) p'),
      p = p' → flatDeriv u = flatDeriv w → tangentCoord u = tangentCoord w := by
    rintro p p' u w rfl h
    obtain ⟨L, hL, -⟩ := preserves_planarDiscVal p
    refine congrArg tangentCoord (L.injective ?_)
    rw [hL, hL, ← toComplex_ofComplex (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) planarDiscVal p u),
      ← toComplex_ofComplex (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) planarDiscVal p w)]
    exact congrArg toComplex ((flatDeriv_eq u).symm.trans (h.trans (flatDeriv_eq w)))
  refine key _ _ _ _ (segment_one x) ?_
  rw [flatDeriv_segment hx ⟨zero_le_one, le_rfl⟩, flatDeriv_upright hq]
  simp

end DefectTQFT.FlatDisc

end
