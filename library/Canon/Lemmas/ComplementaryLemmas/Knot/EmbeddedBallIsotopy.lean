/-
A motion of a ball that fixes its boundary, carried over to an embedded copy of the ball and
extended by the identity, for the tests about local moves.
-/
import Canon.Lemmas.Jordan.Arc
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Motions supported in an embedded ball

* `ComplementaryLemmas.EmbeddedBall.isOpen_image_ball`: a smooth embedding of a closed ball of three-space
  takes the open ball to an open set.
* `ComplementaryLemmas.EmbeddedBall.exists_extension`: a continuous motion of a closed ball that fixes the
  sphere gives one of every larger ball, supported in an embedded copy of the first ball.
-/

open Set Metric
open scoped ContDiff

namespace ComplementaryLemmas.EmbeddedBall

variable {c d : EuclideanSpace ℝ (Fin 3)} {r s : ℝ}
  {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- A smooth map of a closed ball whose derivative is invertible takes the open ball to an open
set. -/
theorem isOpen_image_ball (hf : ContDiffOn ℝ ∞ f (closedBall c r))
    (hdet : ∀ x ∈ closedBall c r, 0 < (fderivWithin ℝ f (closedBall c r) x).det) :
    IsOpen (f '' ball c r) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  have hn : closedBall c r ∈ nhds x :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall
  have hc : ContDiffAt ℝ ∞ f x := hf.contDiffAt hn
  have hd := hdet x (ball_subset_closedBall hx)
  rw [fderivWithin_of_mem_nhds hn] at hd
  have hs : HasStrictFDerivAt f
      (((fderiv ℝ f x).toContinuousLinearEquivOfDetNeZero hd.ne' :
        EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) x := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact hc.hasStrictFDerivAt (by simp)
  rw [← hs.map_nhds_eq_of_equiv]
  exact Filter.image_mem_map (isOpen_ball.mem_nhds hx)

/-- A continuous motion of the closed ball `B` that starts at the identity and fixes the sphere is
carried over by a smooth embedding of `B` in the interior of a ball `D`, and extended by the
identity, to a motion of `D` of the same kind. -/
theorem exists_extension (hf : ContDiffOn ℝ ∞ f (closedBall c r)) (hinj : InjOn f (closedBall c r))
    (hdet : ∀ x ∈ closedBall c r, 0 < (fderivWithin ℝ f (closedBall c r) x).det)
    (hmaps : MapsTo f (closedBall c r) (ball d s))
    {h : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hh : ContinuousOn h (closedBall c r ×ˢ Icc (0 : ℝ) 1))
    (hbij : ∀ v ∈ Icc (0 : ℝ) 1, BijOn (fun x => h (x, v)) (closedBall c r) (closedBall c r))
    (h0 : ∀ x ∈ closedBall c r, h (x, 0) = x)
    (hfix : ∀ v ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphere c r, h (x, v) = x) :
    ∃ H : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3),
      ContinuousOn H (closedBall d s ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, BijOn (fun x => H (x, v)) (closedBall d s) (closedBall d s)) ∧
      (∀ x, H (x, 0) = x) ∧ (∀ v ∈ Icc (0 : ℝ) 1, ∀ x ∉ f '' ball c r, H (x, v) = x) ∧
      ∀ v, ∀ x ∈ closedBall c r, H (f x, v) = f (h (x, v)) := by
  classical
  set g := Function.invFunOn f (closedBall c r) with hg
  have hgf : ∀ x ∈ closedBall c r, g (f x) = x := fun x hx => hinj.leftInvOn_invFunOn hx
  set H : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) := fun p =>
    if p.1 ∈ f '' closedBall c r then f (h (g p.1, p.2)) else p.1 with hH
  have hHf : ∀ v, ∀ x ∈ closedBall c r, H (f x, v) = f (h (x, v)) := fun v x hx => by
    simp only [hH]
    rw [if_pos (mem_image_of_mem f hx), hgf x hx]
  have hHo : ∀ v ∈ Icc (0 : ℝ) 1, ∀ x ∉ f '' ball c r, H (x, v) = x := by
    intro v hv x hx
    by_cases hx' : x ∈ f '' closedBall c r
    · obtain ⟨y, hy, rfl⟩ := hx'
      have hy' : y ∈ sphere c r := by
        have h1 : y ∉ ball c r := fun hb => hx (mem_image_of_mem f hb)
        exact le_antisymm hy (not_lt.1 h1)
      rw [hHf v y hy, hfix v hv y hy']
    · simp only [hH]
      rw [if_neg hx']
  have hHn : ∀ v, ∀ x ∉ f '' closedBall c r, H (x, v) = x := fun v x hx => by
    simp only [hH]
    rw [if_neg hx]
  refine ⟨H, ?_, fun v hv => ⟨?_, ?_, ?_⟩, fun x => ?_, hHo, hHf⟩
  · have h1 : ContinuousOn H ((f '' closedBall c r) ×ˢ Icc (0 : ℝ) 1) := by
      have hgc : ContinuousOn g (f '' closedBall c r) :=
        Jordan.continuousOn_invFunOn (isCompact_closedBall c r) hf.continuousOn hinj
      have hgm : MapsTo g (f '' closedBall c r) (closedBall c r) := by
        rintro _ ⟨x, hx, rfl⟩
        rw [hgf x hx]
        exact hx
      have h2 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (g p.1, p.2))
          ((f '' closedBall c r) ×ˢ Icc (0 : ℝ) 1) :=
        (hgc.comp continuousOn_fst fun p hp => hp.1).prodMk continuousOn_snd
      refine (hf.continuousOn.comp (hh.comp h2 fun p hp => ⟨hgm hp.1, hp.2⟩) fun p hp =>
        (hbij p.2 hp.2).mapsTo (hgm hp.1)).congr fun p hp => ?_
      simp only [hH]
      rw [if_pos hp.1]
      rfl
    have h3 : ContinuousOn H ((closedBall d s \ f '' ball c r) ×ˢ Icc (0 : ℝ) 1) :=
      continuousOn_fst.congr fun p hp => hHo p.2 hp.2 p.1 hp.1.2
    have hcl : IsClosed (f '' closedBall c r) :=
      ((isCompact_closedBall c r).image_of_continuousOn hf.continuousOn).isClosed
    refine (h1.union_of_isClosed h3 (hcl.prod isClosed_Icc) ((isClosed_closedBall.sdiff
      (isOpen_image_ball hf hdet)).prod isClosed_Icc)).mono fun p hp => ?_
    by_cases hp' : p.1 ∈ f '' ball c r
    · exact Or.inl ⟨image_mono ball_subset_closedBall hp', hp.2⟩
    · exact Or.inr ⟨⟨hp.1, hp'⟩, hp.2⟩
  · intro x hx
    by_cases hx' : x ∈ f '' closedBall c r
    · obtain ⟨y, hy, rfl⟩ := hx'
      show H (f y, v) ∈ closedBall d s
      rw [hHf v y hy]
      exact ball_subset_closedBall (hmaps ((hbij v hv).mapsTo hy))
    · show H (x, v) ∈ closedBall d s
      rwa [hHn v x hx']
  · intro x hx y hy hxy
    have hxy' : H (x, v) = H (y, v) := hxy
    by_cases hx' : x ∈ f '' closedBall c r <;> by_cases hy' : y ∈ f '' closedBall c r
    · obtain ⟨x, hx1, rfl⟩ := hx'
      obtain ⟨y, hy1, rfl⟩ := hy'
      rw [hHf v x hx1, hHf v y hy1] at hxy'
      rw [(hbij v hv).injOn hx1 hy1
        (hinj ((hbij v hv).mapsTo hx1) ((hbij v hv).mapsTo hy1) hxy')]
    · obtain ⟨x, hx1, rfl⟩ := hx'
      rw [hHf v x hx1, hHn v y hy'] at hxy'
      exact absurd ⟨_, (hbij v hv).mapsTo hx1, hxy'⟩ hy'
    · obtain ⟨y, hy1, rfl⟩ := hy'
      rw [hHf v y hy1, hHn v x hx'] at hxy'
      exact absurd ⟨_, (hbij v hv).mapsTo hy1, hxy'.symm⟩ hx'
    · rwa [hHn v x hx', hHn v y hy'] at hxy'
  · intro y hy
    by_cases hy' : y ∈ f '' closedBall c r
    · obtain ⟨z, hz, rfl⟩ := hy'
      obtain ⟨w, hw, hwz⟩ := (hbij v hv).surjOn hz
      refine ⟨f w, ball_subset_closedBall (hmaps hw), ?_⟩
      show H (f w, v) = f z
      rw [hHf v w hw]
      exact congrArg f hwz
    · exact ⟨y, hy, hHn v y hy'⟩
  · by_cases hx' : x ∈ f '' closedBall c r
    · obtain ⟨y, hy, rfl⟩ := hx'
      rw [hHf 0 y hy, h0 y hy]
    · exact hHn 0 x hx'

end ComplementaryLemmas.EmbeddedBall
