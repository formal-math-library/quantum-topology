/-
Discs in the flat part of the top sheet of the standard handlebody.
-/
import Canon.DGGPR.Proofs.Spanning.Finger.Squash
import Canon.DGGPR.StateSpace.Proofs.Model.TopSheet

/-!
# Discs in the top sheet

A disc of the top sheet has a centre and two half axes, one along each coordinate, within the
flat rectangle.  The plane is squashed onto it after a scaling, the first direction going down the
second coordinate and the second direction up the first one, so that orientations are kept.

## Main definitions

* `FieldTheoryResults.DGGPR.TopDisc`, `FieldTheoryResults.DGGPR.TopDisc.map`: the discs.

## Main results

* `FieldTheoryResults.DGGPR.squash_eq`, `FieldTheoryResults.DGGPR.hasFDerivAt_squash`: the squash of the plane.
* `FieldTheoryResults.DGGPR.TopDisc.preservesAt_map`: discs keep the orientation.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open BordismB RibbonGraphB Set Filter Function
open DGGPR.Finger (squash E2)
open DGGPR.StateSpace

noncomputable section

namespace FieldTheoryResults.DGGPR

/-- The squash of the plane, as a formula. -/
theorem squash_eq {r : ℝ} (hr : 0 < r) (x : E2) :
    squash r x = (r * (√(1 + ‖x‖ ^ 2))⁻¹) • x := by
  rw [mul_smul]
  simp [squash, OpenPartialHomeomorph.univBall, OpenPartialHomeomorph.univUnitBall, hr]

/-- Across a radius the squash is a scaling. -/
theorem fderiv_squash_of_inner_eq_zero {r : ℝ} (hr : 0 < r) {x v : E2}
    (hxv : ⟪x, v⟫ = 0) :
    fderiv ℝ (squash r) x v = (r * (√(1 + ‖x‖ ^ 2))⁻¹) • v := by
  have hn : HasFDerivAt (fun x : E2 => 1 + ‖x‖ ^ 2) ((2 : ℕ) • innerSL ℝ x) x := by
    simpa using ((hasFDerivAt_id x).norm_sq.const_add 1)
  have hs : HasFDerivAt (fun x : E2 => (r * (√(1 + ‖x‖ ^ 2))⁻¹) • x) _ x :=
    (((hasDerivAt_inv (Real.sqrt_ne_zero'.2 (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2))
      ).comp_hasFDerivAt x (hn.sqrt (by positivity))).const_mul r).smul (hasFDerivAt_id x)
  rw [show (squash r : E2 → E2) = fun x => (r * (√(1 + ‖x‖ ^ 2))⁻¹) • x from
    funext (squash_eq hr), hs.fderiv]
  simp [hxv]

/-- A disc of the top sheet, by its centre and half axes. -/
structure TopDisc where
  /-- The centre. -/
  centre : ℝ × ℝ
  /-- The half axis along the first coordinate. -/
  wide : ℝ
  /-- The half axis along the second coordinate. -/
  high : ℝ
  /-- The scaling before the squash. -/
  stretch : ℝ
  wide_pos : 0 < wide
  high_pos : 0 < high
  stretch_pos : 0 < stretch
  abs_add_lt : |centre.1| + wide < 5 / 4
  abs_sub_add_lt : |centre.2 - 5 / 2| + high < 1 / 2

namespace TopDisc

variable (g : ℕ) (D : TopDisc)

/-- The plane moved into the rectangle. -/
def place (v : E2) : ℝ × ℝ :=
  (D.centre.1 + D.wide * squash 1 (D.stretch • v) 1,
    D.centre.2 - D.high * squash 1 (D.stretch • v) 0)

/-- **The disc.** -/
def map (v : E2) : (Handlebody.surface g).carrier :=
  topPoint g (D.place v)

theorem abs_place_sub_lt (v : E2) :
    |(D.place v).1 - D.centre.1| < D.wide ∧ |(D.place v).2 - D.centre.2| < D.high := by
  have h : ∀ i : Fin 2, |squash 1 (D.stretch • v) i| < 1 := fun i =>
    lt_of_le_of_lt (PiLp.norm_apply_le (squash 1 (D.stretch • v)) i)
      (mem_ball_zero_iff.1 (DGGPR.Finger.squash_mem_ball one_pos _))
  constructor
  · simpa [place, abs_mul, abs_of_pos D.wide_pos] using
      mul_lt_mul_of_pos_left (h 1) D.wide_pos
  · simpa [place, abs_mul, abs_of_pos D.high_pos] using
      mul_lt_mul_of_pos_left (h 0) D.high_pos

theorem place_mem (v : E2) : D.place v ∈ topRegion := by
  obtain ⟨h1, h2⟩ := D.abs_place_sub_lt v
  obtain ⟨a1, a2⟩ := abs_lt.1 h1
  obtain ⟨b1, b2⟩ := abs_lt.1 h2
  have := D.abs_add_lt
  have := D.abs_sub_add_lt
  have := le_abs_self D.centre.1
  have := neg_abs_le D.centre.1
  have := le_abs_self (D.centre.2 - 5 / 2)
  have := neg_abs_le (D.centre.2 - 5 / 2)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem contDiff_place : ContDiff ℝ ∞ D.place := by
  have hs : ContDiff ℝ ∞ fun v : E2 => squash 1 (D.stretch • v) :=
    (DGGPR.Finger.contDiff_squash 1).comp (contDiff_id.const_smul D.stretch)
  exact (contDiff_const.add (contDiff_const.mul
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hs))).prodMk
    (contDiff_const.sub (contDiff_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hs)))

theorem injective_place : Function.Injective D.place := fun v w h => by
  simp only [place, Prod.mk.injEq, add_right_inj, sub_right_inj, mul_eq_mul_left_iff,
    D.wide_pos.ne', D.high_pos.ne', or_false] at h
  refine smul_right_injective E2 D.stretch_pos.ne' (DGGPR.Finger.injective_squash 1 ?_)
  ext i
  fin_cases i
  exacts [h.2, h.1]

theorem fderiv_place (v w : E2) :
    fderiv ℝ D.place v w =
      (D.wide * fderiv ℝ (squash 1) (D.stretch • v) (D.stretch • w) 1,
        -(D.high * fderiv ℝ (squash 1) (D.stretch • v) (D.stretch • w) 0)) := by
  have hs : HasFDerivAt (fun v : E2 => squash 1 (D.stretch • v))
      ((fderiv ℝ (squash 1) (D.stretch • v)).comp (D.stretch • ContinuousLinearMap.id ℝ E2)) v :=
    ((DGGPR.Finger.contDiff_squash 1).differentiable (by simp) _).hasFDerivAt.comp v
      ((hasFDerivAt_id v).const_smul D.stretch)
  have H : HasFDerivAt D.place _ v :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp v hs).const_mul
      D.wide).const_add D.centre.1).prodMk
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp v hs).const_mul
      D.high).const_sub D.centre.2)
  rw [H.fderiv]
  simp

theorem place_zero : D.place 0 = D.centre := by
  simp [place, DGGPR.Finger.squash_zero]

theorem map_zero : D.map g 0 = topPoint g D.centre := by
  rw [map, place_zero]

theorem contMDiff_map : ContMDiff (𝓡 2) (𝓡 2) ∞ (D.map g) := fun v =>
  (contMDiffAt_topPoint g (D.place_mem v)).comp v D.contDiff_place.contMDiff.contMDiffAt

theorem injective_map : Function.Injective (D.map g) := fun v w h =>
  D.injective_place (injOn_topPoint g (D.place_mem v) (D.place_mem w) h)

/-- Two discs with far centres do not meet. -/
theorem map_ne_map {D' : TopDisc} (h : D.wide + D'.wide ≤ |D.centre.1 - D'.centre.1|) (v w : E2) :
    D.map g v ≠ D'.map g w := fun e => by
  have e' := congrArg Prod.fst (injOn_topPoint g (D.place_mem v) (D'.place_mem w) e)
  have h1 := (D.abs_place_sub_lt v).1
  have h2 := (D'.abs_place_sub_lt w).1
  rw [← e'] at h2
  have := abs_sub_le D.centre.1 (D.place v).1 D'.centre.1
  rw [abs_sub_comm D.centre.1 (D.place v).1] at this
  linarith

theorem mfderiv_map (v w : E2) :
    @Eq E2 (mfderiv (𝓡 2) (𝓡 2) (D.map g) v w)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (topPoint g) (D.place v) (fderiv ℝ D.place v w)) := by
  have h := mfderiv_comp v ((contMDiffAt_topPoint g (D.place_mem v)).mdifferentiableAt (by simp))
    (D.contDiff_place.contMDiff.mdifferentiableAt (by simp) : MDifferentiableAt (𝓡 2)
      𝓘(ℝ, ℝ × ℝ) D.place v)
  refine (congrArg (fun L => L w) h).trans ?_
  rw [mfderiv_eq_fderiv]
  rfl

/-- **Discs keep the orientation.** -/
theorem preservesAt_map (v : E2) :
    (Manifold.Orientation.euclidean 2).PreservesAt (Handlebody.surface g).orientation
      (D.map g) v := by
  have hp : (Manifold.Orientation.euclidean 2).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) Canon.Skein.Torus.planeOrientation) D.place v := by
    have hs := DGGPR.Finger.det_fderiv_squash_pos one_pos (D.stretch • v)
    refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 2)
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) (by simp)
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (Module.Basis.finTwoProd ℝ)
      (Module.Basis.orientation_reindex _ _).symm rfl ?_
    rw [ContinuousLinearMap.det, ←
      LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
      Matrix.det_fin_two] at hs
    simp [LinearMap.toMatrix_apply] at hs
    have hpos := mul_pos (mul_pos D.wide_pos D.high_pos)
      (mul_pos (mul_pos D.stretch_pos D.stretch_pos) (sub_pos.2 hs))
    have hfun : (fun i => mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) D.place v
        ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i)) =
        fun i => fderiv ℝ D.place v (EuclideanSpace.single i 1) := by
      funext i
      rw [mfderiv_eq_fderiv, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      rfl
    refine lt_of_lt_of_eq ?_ (congrArg (Module.Basis.finTwoProd ℝ).det hfun).symm
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    simp [Module.Basis.toMatrix_apply, D.fderiv_place]
    linarith
  exact (preservesAt_topPoint g (D.place_mem v)).comp hp
    ((contMDiffAt_topPoint g (D.place_mem v)).mdifferentiableAt (by simp))
    (D.contDiff_place.contMDiff.mdifferentiableAt (by simp))

end TopDisc

end FieldTheoryResults.DGGPR

end
