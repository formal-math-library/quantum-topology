/-
The thickened collar over a boundary circle.
-/
import Canon.Bridge.Proofs.Skein.Marked.Sweep.Setting
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The thickened collar

The coordinates (angle, depth, height) of a thickened collar of a straightened tangle are smooth
with bijective differentials up to the wall, and the other components meet them in radial lines.

## Main definitions and results

* `Skein.MarkedBridge.collarMap`, `Skein.MarkedBridge.collarDomain`.
* `Skein.MarkedBridge.IsCollarStrip`: a smooth strip immersive up to the boundary line.
* `Skein.MarkedBridge.IsCollarStrip.bijective_collarMap`.
* `Skein.MarkedBridge.IsStraightened.eq_end_of_wallMap_mem_otherSet`: the other components over
  the collar.
-/

noncomputable section

open Set Filter Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface}

/-- The coordinates (angle, depth, height) of a thickened collar. -/
def collarMap (π : ℝ × ℝ → S.carrier) (q : (ℝ × ℝ) × ℝ) : S.carrier × ℝ :=
  (π q.1, q.2)

/-- The domain of the coordinates of a thickened collar. -/
def collarDomain : Set ((ℝ × ℝ) × ℝ) := stripDomain ×ˢ univ

/-- The point of the coordinates at depth `r` over `y`. -/
def collarPoint (r : ℝ) (y : ℝ × ℝ) : (ℝ × ℝ) × ℝ := ((y.1, r), y.2)

theorem collarPoint_mem {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 2) (y : ℝ × ℝ) :
    collarPoint r y ∈ collarDomain :=
  ⟨⟨trivial, hr⟩, trivial⟩

theorem uniqueDiffOn_stripDomain : UniqueDiffOn ℝ stripDomain :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Ico 0 2)

theorem uniqueDiffOn_collarDomain : UniqueDiffOn ℝ collarDomain :=
  uniqueDiffOn_stripDomain.prod uniqueDiffOn_univ

variable {π : ℝ × ℝ → S.carrier} {α : Canon.Skein.StatedTangle S.punctured} {δ : ℝ}
  {x : α.End → ℝ × ℝ}

variable (S) in
/-- A smooth strip along a boundary circle with injective differentials along the circle and
velocity in depth transverse to it. -/
structure IsCollarStrip (π : ℝ × ℝ → S.carrier) : Prop where
  strip : IsBoundaryStrip S π
  smooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ π stripDomain
  inward : ∀ θ, depthVelocity π θ 0 ≠ 0
  immersive : ∀ θ : ℝ, Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) π stripDomain (θ, 0))

namespace IsCollarStrip

variable (h : IsCollarStrip S π)
include h

/-- The differentials are bijective on the whole strip. -/
theorem bijective_mfderivWithin {p : ℝ × ℝ} (hp : p ∈ stripDomain) :
    Function.Bijective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) π stripDomain p) := by
  set D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) π stripDomain p
  have hD : Function.Injective D := by
    rcases hp.2.1.eq_or_lt with h0 | h0
    · show Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) π stripDomain p)
      rw [show p = (p.1, 0) from Prod.ext rfl h0.symm]
      exact h.immersive p.1
    · have hn : stripDomain ∈ 𝓝 p := mem_of_superset
        ((isOpen_Ioo.preimage continuous_snd).mem_nhds (⟨h0, hp.2.2⟩ : p.2 ∈ Ioo 0 2))
        fun z hz => ⟨trivial, hz.1.le, hz.2⟩
      show Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) π stripDomain p)
      rw [mfderivWithin_of_mem_nhds hn]
      exact ((h.strip.isLocalDiffeomorphAt p ⟨h0, hp.2.2⟩).mfderivToContinuousLinearEquiv
        (by simp)).injective
  exact ⟨hD, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) (by simp)).1 hD⟩

/-- The coordinates are smooth. -/
theorem contMDiffOn_collarMap :
    ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × ℝ) thickeningModel ∞ (collarMap π) collarDomain :=
  (h.smooth.comp contDiff_fst.contMDiff.contMDiffOn fun _ hq => hq.1).prodMk
    contDiff_snd.contMDiff.contMDiffOn

/-- The differential of the coordinates. -/
theorem mfderivWithin_collarMap {q : (ℝ × ℝ) × ℝ} (hq : q ∈ collarDomain)
    (v : (ℝ × ℝ) × ℝ) :
    (mfderivWithin 𝓘(ℝ, (ℝ × ℝ) × ℝ) thickeningModel (collarMap π) collarDomain q v :
        EuclideanSpace ℝ (Fin 2) × ℝ) =
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) π stripDomain q.1 v.1, v.2) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) collarDomain q :=
    (uniqueDiffOn_collarDomain q hq).uniqueMDiffWithinAt
  have h1 : HasMFDerivWithinAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡∂ 2) (π ∘ Prod.fst) collarDomain q
      ((mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) π stripDomain q.1).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)) :=
    ((h.smooth q.1 hq.1).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.comp q
      hasFDerivAt_fst.hasMFDerivAt.hasMFDerivWithinAt fun _ hh => hh.1
  have h2 : HasMFDerivWithinAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ) (Prod.snd : (ℝ × ℝ) × ℝ → ℝ) collarDomain q
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) :=
    hasFDerivAt_snd.hasMFDerivAt.hasMFDerivWithinAt
  rw [show collarMap π = fun q => ((π ∘ Prod.fst) q, q.2) from rfl,
    (h1.prodMk h2).mfderivWithin hu]
  rfl

/-- The coordinates have bijective differentials up to the wall. -/
theorem bijective_collarMap {q : (ℝ × ℝ) × ℝ} (hq : q ∈ collarDomain) :
    Function.Bijective
      (mfderivWithin 𝓘(ℝ, (ℝ × ℝ) × ℝ) thickeningModel (collarMap π) collarDomain q) := by
  have he : (fun v => (mfderivWithin 𝓘(ℝ, (ℝ × ℝ) × ℝ) thickeningModel (collarMap π) collarDomain
      q v : EuclideanSpace ℝ (Fin 2) × ℝ)) =
      Prod.map (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) π stripDomain q.1) id :=
    funext fun v => h.mfderivWithin_collarMap hq v
  show Function.Bijective fun v =>
    (mfderivWithin 𝓘(ℝ, (ℝ × ℝ) × ℝ) thickeningModel (collarMap π) collarDomain q v :
      EuclideanSpace ℝ (Fin 2) × ℝ)
  rw [he]
  exact (h.bijective_mfderivWithin hq.1).prodMap Function.bijective_id

end IsCollarStrip

namespace IsStraightened

variable (hs : IsStraightened π α δ x)
include hs

/-- The strip of a straightened tangle is a collar strip. -/
theorem isCollarStrip : IsCollarStrip S π :=
  ⟨hs.strip, hs.smooth, hs.inward, hs.immersive⟩

/-- Two points over the collar are equal when they have one depth and differ by whole turns. -/
theorem wallMap_eq_iff {r r' : ℝ} (hr : r ∈ Ico (0 : ℝ) 2) (hr' : r' ∈ Ico (0 : ℝ) 2)
    (y y' : ℝ × ℝ) :
    wallMap π r y = wallMap π r' y' ↔ r = r' ∧ ∃ k : ℤ, y' = y + ((k : ℝ), 0) := by
  simp only [wallMap, Prod.mk.injEq, hs.strip.eq_iff (y.1, r) ⟨trivial, hr⟩ (y'.1, r')
    ⟨trivial, hr'⟩]
  constructor
  · rintro ⟨⟨h, k, hk⟩, h'⟩
    exact ⟨h, k, Prod.ext hk (by simp [h'])⟩
  · rintro ⟨h, k, rfl⟩
    exact ⟨⟨h, k, rfl⟩, by simp⟩

/-- Positive depths lie over the interior. -/
theorem isInteriorPoint_wallMap {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 2) (y : ℝ × ℝ) :
    (𝓡∂ 2).IsInteriorPoint (wallMap π r y).1 := by
  refine ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint _).resolve_right fun h => hr.1.ne' ?_
  exact (hs.strip.mem_boundary_iff (y.1, r) ⟨trivial, hr.1.le, hr.2⟩).1 h

/-- An end over the circle is the point of its line on the wall. -/
theorem arcCurve_end {p : α.End} (hp : p ∈ collarEnds π α) :
    arcCurve α p.1 (endTime p.2) = wallMap π 0 (x p) := by
  have h := hs.straight p hp 0 ⟨le_rfl, by linarith [hs.pos]⟩
  rcases p with ⟨j, _ | _⟩ <;> simpa [endTime] using h

/-- Over the collar the other components are the lines of their ends. -/
theorem eq_end_of_wallMap_mem_otherSet {i : Fin α.numArcs} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    {y : ℝ × ℝ} (hy : y.2 ∈ Ioo (0 : ℝ) 1) (h : wallMap π r y ∈ otherSet α i) :
    ∃ p ∈ collarEnds π α, p.1 ≠ i ∧ ∃ k : ℤ, y = x p + ((k : ℝ), 0) := by
  have hr2 : r ∈ Ico (0 : ℝ) 2 := ⟨hr.1, hr.2.trans_lt one_lt_two⟩
  have hc : (wallMap π r y).1 ∈ closedCollar π := ⟨(y.1, r), ⟨trivial, hr⟩, rfl⟩
  rcases h with (h | h) | h
  · obtain ⟨j, t, ht⟩ := mem_iUnion.1 h
    exact absurd (by rw [← ht] at hc; exact hc) (hs.loop_collar j t)
  · obtain ⟨j, hj, t, ht, he⟩ := mem_iUnion₂.1 h
    rw [← he] at hc
    obtain ⟨b, hb, hτ⟩ := hs.arc_collar j t ht hc
    set τ : ℝ := cond b (1 - t) t
    have hτ0 : 0 ≤ τ := by cases b <;> simp [τ, ht.1, ht.2]
    have hst := hs.straight (j, b) hb τ ⟨hτ0, by linarith [hs.pos]⟩
    rw [show cond b (1 - τ) τ = t by cases b <;> simp [τ], he,
      hs.wallMap_eq_iff hr2 ⟨div_nonneg hτ0 hs.pos.le, by
        rw [div_lt_iff₀ hs.pos]; linarith [hs.pos]⟩] at hst
    obtain ⟨k, hk⟩ := hst.2
    refine ⟨(j, b), hb, hj, -k, ?_⟩
    rw [hk]
    ext <;> simp
  · exact absurd hy h.2

omit hs in
/-- The other components and the outside heights form a closed set. -/
theorem isClosed_otherSet (α : Canon.Skein.StatedTangle S.punctured) (i : Fin α.numArcs) :
    IsClosed (otherSet α i) := by
  have hproj : Continuous fun q : FramedPoint S.punctured => inclMap S.punctured q.proj :=
    (contMDiff_inclMap (U := S.punctured)).continuous.comp
      (FiberBundle.continuous_proj _ _)
  refine (IsClosed.union (isClosed_iUnion_of_finite fun j => ?_)
    (isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => ?_)).union
    (isClosed_univ.prod isOpen_Ioo.isClosed_compl)
  · exact (Function.Periodic.compact_of_continuous
      (f := fun t => inclMap S.punctured (α.loop j t).proj)
      (fun t => congrArg (fun q => inclMap S.punctured q.proj)
        (α.isTangleBand.loops.periodic j t)) one_ne_zero
      (hproj.comp (α.isTangleBand.loops.smooth j).continuous)).isClosed
  · exact (isCompact_Icc.image_of_continuousOn
      (hproj.comp_continuousOn (α.isTangleBand.smooth j).continuousOn)).isClosed

end IsStraightened

end Skein.MarkedBridge
