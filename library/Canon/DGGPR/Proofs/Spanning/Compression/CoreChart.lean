/-
Coordinates about the new core of a surgered cylinder.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.DGGPR.Proofs.Spanning.Compression.Surgery
import Canon.Lemmas.RibbonGraph.SpaceChart
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Orientation
import Canon.RibbonGraph.SpaceOrientation

/-!
# Coordinates about the new core

Space, read as the angle along the core and two coordinates across it, covers a neighbourhood of
the new core with its orientation.  Off the axis it is the cylinder: the point at the angle `φ` and
the distance `r` lies over the height `r cos φ` of the band, at the time of `r sin φ`.

## Main definitions

* `DGGPR.Spanning.BandSurgery.coreMap`.

## Main results

* `DGGPR.Spanning.BandSurgery.coreMap_eq_carry`.
-/

open scoped Manifold ContDiff Topology Real
open Set Function BordismB

noncomputable section

universe u

namespace DGGPR.Spanning.BandSurgery

variable {C : Type u} {S : DecoratedSurface C} (B : BandSurgery S)

/-- The sense of the time in the tube, as a number. -/
def sense : ℝ :=
  ((B.sign : ℤ) : ℝ)

theorem sense_mul_self : B.sense * B.sense = 1 := by
  rcases Int.units_eq_one_or B.sign with h | h <;> simp [sense, h]

theorem sense_ne_zero : B.sense ≠ 0 := fun h => by
  simpa [h] using B.sense_mul_self

/-- The turn of space that makes the time increase with the angle. -/
def turn (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (B.sense * p.1, p.2.1, B.sense * p.2.2)

theorem contDiff_turn : ContDiff ℝ ∞ B.turn := by
  unfold turn
  fun_prop

theorem preservesAt_turn (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation) B.turn p := by
  refine RibbonGraphB.preservesAt_space_of_det3_pos ?_
  have h : HasFDerivAt B.turn ((B.sense • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        (B.sense • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p :=
    (hasFDerivAt_fst.const_mul B.sense).prodMk
      ((hasFDerivAt_fst.comp p hasFDerivAt_snd).prodMk
        ((hasFDerivAt_snd.comp p hasFDerivAt_snd).const_mul B.sense))
  rw [h.fderiv]
  simp [RibbonGraphB.det3, B.sense_mul_self]

/-- The point at the angle `p.1` along the new core and the coordinates `p.2` across it, the
angle running so that the time increases with it. -/
def coreMap (p : ℝ × ℝ × ℝ) : B.manifold.carrier :=
  ofOtherDiffeomorph B.surgered
    ((B.newTube 0 ∘ Canon.discConj) (Canon.solidTorusCoord (Skein.ofCoords3 (B.turn p))))

theorem coreMap_apply (p : ℝ × ℝ × ℝ) :
    B.coreMap p =
      B.coreTube (Circle.exp (B.sense * p.1), ⟨p.2.1, -(B.sense * p.2.2)⟩) := by
  simp only [coreMap, coreTube, turn, Function.comp_apply, Canon.solidTorusCoord,
    Skein.ofCoords3_apply]
  rfl

theorem isOrientedTube_conj :
    Canon.IsOrientedTube B.surgered.orientation (Canon.coreCircle (B.newTube 0 ∘ Canon.discConj))
      (B.newTube 0 ∘ Canon.discConj) :=
  B.isSurgery.isFramedLinkTubes_newTube.tube 0

theorem contMDiff_coreMap :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ B.coreMap :=
  (ofOtherDiffeomorph B.surgered).contMDiff.comp
    ((B.isOrientedTube_conj.isLocalDiffeomorph.contMDiff.comp
      (Canon.TubeGluing.isLocalDiffeomorph_solidTorusCoord).contMDiff).comp
        (Skein.ofCoords3.contMDiff.comp B.contDiff_turn.contMDiff))

/-- The coordinates preserve the orientations. -/
theorem preservesAt_coreMap (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
      B.manifold.orientation B.coreMap p := by
  set f : EuclideanSpace ℝ (Fin 3) → B.surgered.carrier :=
    (B.newTube 0 ∘ Canon.discConj) ∘ Canon.solidTorusCoord
  have h1 : (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.ofOther B.surgered.orientation) f (Skein.ofCoords3 (B.turn p)) := by
    refine (Manifold.Orientation.preservesAt_iff_other _ _ _ _).2 ?_
    have h := B.isOrientedTube_conj.preservesOrientationAt_coord (Skein.ofCoords3 (B.turn p))
    rw [← Manifold.Orientation.toOther_euclidean] at h
    exact h
  have h2 : (Manifold.Orientation.ofOther B.surgered.orientation).PreservesAt
      B.manifold.orientation (ofOtherDiffeomorph B.surgered) (f (Skein.ofCoords3 (B.turn p))) :=
    Manifold.ModelChange.preserves_equiv
      (Manifold.contMDiffOn_euclideanProdHalfSpace collarCoords collarCoords_inr_zero 1 _)
      (Manifold.contMDiffOn_euclideanProdHalfSpace_symm collarCoords collarCoords_inr_zero 1 _)
      (Manifold.Orientation.ofOther B.surgered.orientation) _
  have hf : MDifferentiableAt (𝓡 3) (Canon.collarModel 2) f (Skein.ofCoords3 (B.turn p)) :=
    B.isOrientedTube_conj.mdifferentiableAt_coord _
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) Skein.ofCoords3 (B.turn p) :=
    Skein.ofCoords3.contMDiff.mdifferentiableAt (n := ∞) (by simp)
  have hd : MDifferentiableAt (𝓡 3) (𝓡∂ (2 + 1))
      (ofOtherDiffeomorph B.surgered ∘ f) (Skein.ofCoords3 (B.turn p)) :=
    ((ofOtherDiffeomorph B.surgered).mdifferentiable (by simp) _).comp _ hf
  exact ((h2.comp h1 ((ofOtherDiffeomorph B.surgered).mdifferentiable (by simp) _) hf).comp
    (RibbonGraphB.preserves_ofCoords3 _) hd hc).comp (B.preservesAt_turn p)
    (hd.comp _ hc) (B.contDiff_turn.contMDiff.mdifferentiableAt (by simp))

/-- Two coordinate triples of one point differ by full turns along the core. -/
theorem coreMap_eq_iff {p q : ℝ × ℝ × ℝ} :
    B.coreMap p = B.coreMap q ↔
      (∃ m : ℤ, B.sense * p.1 = B.sense * q.1 + m * (2 * π)) ∧ p.2 = q.2 := by
  rw [B.coreMap_apply, B.coreMap_apply, coreTube, coreTube]
  refine (ofOtherDiffeomorph B.surgered).injective.eq_iff.trans ?_
  rw [
    (B.isSurgery.gluing.newTube_isOpenEmbedding 0).injective.eq_iff, Prod.mk.injEq,
    Circle.exp_eq_exp, Complex.mk.injEq]
  simp only [neg_inj, Prod.ext_iff, mul_right_inj' B.sense_ne_zero]

/-- **Off the axis the coordinates are the cylinder over the band.** -/
theorem coreMap_eq_carry (φ : ℝ) {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    B.coreMap (φ, a, b) = B.carry (cylinderSwap S.surface
      (B.band ((Complex.mk a (-(B.sense * b))).arg / (2 * π),
          Real.cos φ * ‖Complex.mk a b‖),
        Canon.middleTime (Real.sin φ * ‖Complex.mk a b‖))) := by
  set x : ℂ := ⟨a, -(B.sense * b)⟩ with hx
  have hx0 : x ≠ 0 := fun e => by
    rcases h with h | h
    · exact h (congrArg Complex.re e)
    · exact h ((mul_eq_zero.1 (neg_eq_zero.1 (congrArg Complex.im e))).resolve_left
        B.sense_ne_zero)
  have hsg := B.sense_mul_self
  have hn : ‖x‖ = ‖Complex.mk a b‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
    congr 1
    simp only [hx]
    linear_combination b ^ 2 * hsg
  set q : Circle × ℂ := (Circle.exp (B.sense * φ), x) with hq
  set e := Canon.exchangeCircles q with he
  have hg : B.glue (B.tube e) = B.newTube 0 q := by
    have h1 := B.isSurgery.gluing.gluing 0 e.1 e.2 (Canon.exchangeCircles_snd_ne_zero hx0)
    rw [Prod.mk.eta, he, Canon.exchangeCircles_exchangeCircles hx0] at h1
    exact h1
  have hc : e = Canon.Link.tubeCover
      (x.arg / (2 * π), (‖x‖ : ℂ) * Circle.exp (B.sense * φ)) := by
    rw [he, Canon.exchangeCircles, Canon.Link.tubeCover]
    congr 2
    field_simp
    rfl
  have hcos : Real.cos (B.sense * φ) = Real.cos φ := by
    rcases Int.units_eq_one_or B.sign with h' | h' <;> simp [sense, h']
  have hsin : B.sense * Real.sin (B.sense * φ) = Real.sin φ := by
    rcases Int.units_eq_one_or B.sign with h' | h' <;> simp [sense, h']
  have hre : ((‖x‖ : ℂ) * Circle.exp (B.sense * φ)).re = Real.cos φ * ‖Complex.mk a b‖ := by
    rw [Complex.re_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, hn, hcos, mul_comm]
  have him : ((B.sign : ℤ) : ℝ) * ((‖x‖ : ℂ) * Circle.exp (B.sense * φ)).im =
      Real.sin φ * ‖Complex.mk a b‖ := by
    rw [Complex.im_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, hn, ← hsin, sense]
    ring
  have ht := B.tube_apply (x.arg / (2 * π), (‖x‖ : ℂ) * Circle.exp (B.sense * φ))
  rw [← hc, hre, him] at ht
  rw [B.coreMap_apply, coreTube, carry, Diffeomorph.symm_apply_apply, ← ht, hg]

/-- The vertical segments over points off the core of the band miss the axis. -/
theorem coreMap_axis_ne_carry (φ : ℝ) {x : (cylinder S.surface).carrier}
    (hx : x ∈ B.exterior) :
    B.coreMap (φ, 0) ≠ B.carry x := fun e => by
  have h := B.image_carry.le (mem_image_of_mem B.carry hx)
  exact h ⟨Circle.exp (B.sense * φ), by rw [← e, B.coreMap_apply]; simp; rfl⟩

end DGGPR.Spanning.BandSurgery

end
