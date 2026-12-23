/-
Two diagrams over two circles that a turn of the outer sphere makes equal.
-/
import Canon.Lasagna.Theory
import Canon.Lemmas.Lasagna.CableBraid.Model.Transfer
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Circles
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Models.LasagnaBall.Radial
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Tubes that exchange two circles

Two circles of the 3-sphere are exchanged by the antipodal map, which is the end of the turn
`x ↦ e^(iθ) x`, `0 ≤ θ ≤ π`, of `ℝ⁴ = ℂ²`.  Turning the spheres between the radii `1/2` and `1` by
angles that grow from `0` to `π` carries the two tubes of the radial diagram to tubes that exchange
the circles.

## Main definitions

* `Lasagna.Exchange.circles`: the two circles.
* `Lasagna.Exchange.shells t`: the turned spheres at the time `t`.
-/

open scoped Manifold ContDiff
open Metric Set Module

noncomputable section

namespace Lasagna.Exchange

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The turn of `ℝ⁴ = ℂ²` by the angle `θ`. -/
def turn (θ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1,
    Real.cos θ * x 2 - Real.sin θ * x 3, Real.sin θ * x 2 + Real.cos θ * x 3]

theorem norm_turn (θ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ‖turn θ x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Fin.sum_univ_four, turn, Real.norm_eq_abs, sq_abs]
  simp
  linear_combination (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * Real.sin_sq_add_cos_sq θ

theorem turn_turn (θ φ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    turn θ (turn φ x) = turn (θ + φ) x := by
  ext i
  fin_cases i <;> simp [turn, Real.cos_add, Real.sin_add] <;> ring

theorem turn_zero (x : EuclideanSpace ℝ (Fin 4)) : turn 0 x = x := by
  ext i
  fin_cases i <;> simp [turn]

theorem turn_pi (x : EuclideanSpace ℝ (Fin 4)) : turn Real.pi x = -x := by
  ext i
  fin_cases i <;> simp [turn]

/-- The angle by which the sphere through `x` is turned at the time `t`. -/
def angle (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  t * (Real.pi * Real.smoothTransition (4 * ‖x‖ ^ 2 - 2))

theorem contDiff_turn_angle (c : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) => turn (c * angle p.1 p.2) p.2 := by
  have h : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) => c * angle p.1 p.2 :=
    contDiff_const.mul (contDiff_fst.mul (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_snd.norm_sq ℝ)).sub contDiff_const))))
  have hx : ∀ i : Fin 4, ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) => p.2 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp only [turn]
  · exact (h.cos.mul (hx 0)).sub (h.sin.mul (hx 1))
  · exact (h.sin.mul (hx 0)).add (h.cos.mul (hx 1))
  · exact (h.cos.mul (hx 2)).sub (h.sin.mul (hx 3))
  · exact (h.sin.mul (hx 2)).add (h.cos.mul (hx 3))

theorem turn_angle_turn {c d : ℝ} (h : c + d = 0) (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    turn (c * angle t (turn (d * angle t x) x)) (turn (d * angle t x) x) = x := by
  rw [show angle t (turn (d * angle t x) x) = angle t x by rw [angle, norm_turn, angle],
    turn_turn, ← add_mul, h, zero_mul, turn_zero]

/-- The turned spheres: those of radius at most `1/2` rest, and at the time `1` those of radius
near `1` are turned into their antipodes. -/
def shells (t : ℝ) : EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4) where
  toFun x := turn (1 * angle t x) x
  invFun x := turn (-1 * angle t x) x
  left_inv := turn_angle_turn (neg_add_cancel 1) t
  right_inv := turn_angle_turn (add_neg_cancel 1) t
  contMDiff_toFun := ((contDiff_turn_angle 1).comp (contDiff_prodMk_right t)).contMDiff
  contMDiff_invFun := ((contDiff_turn_angle (-1)).comp (contDiff_prodMk_right t)).contMDiff

theorem shells_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    shells t x = turn (1 * angle t x) x := rfl

theorem norm_shells (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ‖shells t x‖ = ‖x‖ := norm_turn _ _

theorem shells_zero (x : EuclideanSpace ℝ (Fin 4)) : shells 0 x = x := by
  rw [shells_apply, angle, zero_mul, mul_zero, turn_zero]

theorem shells_eq_self (t : ℝ) {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ ≤ 1 / 2) :
    shells t x = x := by
  rw [shells_apply, angle, Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg x]),
    mul_zero, mul_zero, mul_zero, turn_zero]

theorem shells_one {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) : shells 1 x = -x := by
  rw [shells_apply, angle, Real.smoothTransition.one_of_one_le (by rw [hx]; norm_num), one_mul,
    one_mul, mul_one, turn_pi]

/-- Two circles that the antipodal map exchanges, framings included. -/
def circles : AxisCircles 2 where
  height := ![4 / 5, -(4 / 5)]
  radius _ := 3 / 5
  sense _ := 1
  field := ![1, -1]
  radius_pos' _ := by norm_num
  sense_eq' _ := Or.inl rfl
  field_ne' i := by fin_cases i <;> simp
  sq_add_sq' i := by fin_cases i <;> norm_num
  height_injective' i j h := by fin_cases i <;> fin_cases j <;> norm_num at h <;> rfl

/-- The antipodal map of the sphere. -/
def antipode : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨Equiv.neg _, contMDiff_neg_sphere, contMDiff_neg_sphere⟩

theorem antipode_sweep (i : Fin 2) (t s : ℝ) :
    antipode (circles.sweep i (t, s)) = circles.sweep i.rev (t + Real.pi, s) := by
  refine Subtype.ext ?_
  change -circles.sweepFun i (t, s) = circles.sweepFun i.rev (t + Real.pi, s)
  ext j
  fin_cases i <;> fin_cases j <;> simp [AxisCircles.sweepFun, AxisCircles.point, circles]

theorem tangentMap_antipode {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : F → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hf : MDifferentiable 𝓘(ℝ, F) (𝓡 3) f)
    (hg : MDifferentiable 𝓘(ℝ, F) (𝓡 3) g) {c : F} (h : ∀ x, antipode (f x) = g (x + c)) (x v : F) :
    tangentMap (𝓡 3) (𝓡 3) antipode (tangentMap 𝓘(ℝ, F) (𝓡 3) f ⟨x, v⟩) =
      tangentMap 𝓘(ℝ, F) (𝓡 3) g ⟨x + c, v⟩ := by
  have hc : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, F) (fun y => y + c) x (ContinuousLinearMap.id ℝ F) :=
    ((hasFDerivAt_id x).add_const c).hasMFDerivAt
  rw [← tangentMap_comp_at _ (antipode.mdifferentiable (by simp) _) (hf _),
    show antipode ∘ f = g ∘ (· + c) from funext h,
    tangentMap_comp_at _ (hg _) hc.mdifferentiableAt]
  exact congrArg _ (Bundle.TotalSpace.ext rfl (heq_of_eq (DFunLike.congr_fun hc.mfderiv v)))

/-- The antipodal map exchanges the circles, with their framings. -/
theorem isMappedTo_antipode : circles.link.IsMappedTo antipode circles.link := by
  have h1 : ∀ (i : Fin 2) (t a : ℝ), tangentMap (𝓡 3) (𝓡 3) antipode
      ⟨circles.curve i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (circles.curve i) t (1 : ℝ)⟩ =
        ⟨circles.curve i.rev (t + Real.pi),
          a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (circles.curve i.rev) (t + Real.pi) (1 : ℝ)⟩ := fun i t a => by
    have hd : ∀ j, MDifferentiable 𝓘(ℝ, ℝ) (𝓡 3) (circles.curve j) := fun j =>
      (circles.contMDiff_curve j).mdifferentiable (by simp)
    have he : ∀ j u, (⟨circles.curve j u, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (circles.curve j) u (1 : ℝ)⟩ :
        TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
          tangentMap 𝓘(ℝ, ℝ) (𝓡 3) (circles.curve j) ⟨u, a⟩ := fun j u =>
      Bundle.TotalSpace.ext rfl (heq_of_eq ((map_smul _ a _).symm.trans
        (congrArg _ (mul_one a))))
    rw [he, he]
    exact tangentMap_antipode (hd i) (hd i.rev) (fun u => antipode_sweep i u 0) t a
  have h2 : ∀ (i : Fin 2) (t : ℝ), tangentMap (𝓡 3) (𝓡 3) antipode (circles.fieldVector i t) =
      circles.fieldVector i.rev (t + Real.pi) := fun i t => by
    have hd : ∀ j, MDifferentiable 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (circles.sweep j) := fun j =>
      (circles.contMDiff_sweep j).mdifferentiable (by simp)
    refine (tangentMap_antipode (hd i) (hd i.rev) (c := (Real.pi, 0)) (fun u => ?_) _ _).trans ?_
    · rw [← Prod.mk.eta (p := u), antipode_sweep, Prod.mk_add_mk, add_zero]
    · rw [AxisCircles.fieldVector, Prod.mk_add_mk, add_zero]
  constructor
  · ext v
    constructor
    · rintro ⟨_, ⟨i, t, a, ha, rfl⟩, rfl⟩
      exact ⟨i.rev, t + Real.pi, a, ha, h1 i t a⟩
    · rintro ⟨i, t, a, ha, rfl⟩
      exact ⟨_, ⟨i.rev, t - Real.pi, a, ha, rfl⟩, (h1 i.rev (t - Real.pi) a).trans
        (by rw [Fin.rev_rev, sub_add_cancel])⟩
  · ext v
    constructor
    · rintro ⟨_, ⟨i, t, rfl⟩, rfl⟩
      exact ⟨i.rev, t + Real.pi, h2 i t⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨_, ⟨i.rev, t - Real.pi, rfl⟩, (h2 i.rev (t - Real.pi)).trans
        (by rw [Fin.rev_rev, sub_add_cancel])⟩

variable {D D' : Diagram (fun _ : Unit => circles.link) circles.link}

/-- The ball of radius `1/2` rests. -/
theorem shells_eq_self_of_mem
    (hb : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (D.ball ()).toFun p = (1 / 2 : ℝ) • p)
    (t : ℝ) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ (D.ball ()).image) : shells t x = x := by
  obtain ⟨p, hp, rfl⟩ := hx
  refine shells_eq_self t ?_
  rw [hb p hp, norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith [mem_closedBall_zero_iff.1 hp]

/-- **The turned diagram**: the turned spheres carry a diagram over the circles with the ball of
radius `1/2` to another one with this ball. -/
theorem exists_turned
    (hb : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (D.ball ()).toFun p = (1 / 2 : ℝ) • p) :
    ∃ D' : Diagram (fun _ : Unit => circles.link) circles.link,
      D'.ball = D.ball ∧ D'.surface = D.surface.push (shells 1) := by
  have hs : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      shells 1 ((D.ball ()).sphereMap p) = (D.ball ()).sphereMap p :=
    fun p => shells_eq_self_of_mem hb 1 ⟨p, sphere_subset_closedBall p.2, rfl⟩
  have h1 : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, shells 1 p = antipode p := fun p =>
    shells_one (norm_eq_of_mem_sphere p)
  refine ⟨{
    ball := D.ball
    surface := D.surface.push (shells 1)
    disjoint' := D.disjoint'
    inter_image' := fun _ => ?_
    crosses' := fun _ => ?_
    image_subset' := D.image_subset'
    carrier_subset' := ?_
    crosses_standard' := ?_
    boundary_eq' := ?_ }, rfl, rfl⟩
  · have hi : shells 1 '' (D.ball ()).image = (D.ball ()).image :=
      (image_congr fun x hx => shells_eq_self_of_mem hb 1 hx).trans (image_id' _)
    change shells 1 '' D.surface.carrier ∩ (D.ball ()).image = _
    conv_lhs => rw [← hi]
    rw [← image_inter (f := ⇑(shells 1)) (shells 1).injective, D.inter_image' (), image_image]
    exact image_congr fun p _ => hs p
  · exact (D.crosses' ()).symm_push_sphere (Φ := (shells 1).symm)
      (Ξ := Diffeomorph.refl (𝓡 3) _ ∞) one_half_pos
      (fun p => (shells 1).toEquiv.symm_apply_eq.2 (shells_eq_self 1 (by
        rw [norm_smul, norm_eq_of_mem_sphere]; norm_num)).symm)
      (fun x => norm_turn _ x) hb ⟨by simp [tangentMap_id], by simp [tangentMap_id]⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff, norm_shells]
    exact mem_closedBall_zero_iff.1 (D.carrier_subset' hx)
  · exact D.crosses_standard'.symm_push_sphere (Φ := (shells 1).symm) (Ξ := antipode) one_pos
      (fun p => (shells 1).toEquiv.symm_apply_eq.2 (by
        rw [one_smul, one_smul]
        exact ((h1 (antipode p)).trans (congrArg Subtype.val (neg_neg p))).symm))
      (fun x => norm_turn _ x) (fun p _ => (one_smul ℝ p).symm) isMappedTo_antipode
  · change shells 1 '' D.surface.boundary = _
    rw [D.boundary_eq', image_union, image_iUnion]
    refine congrArg₂ (· ∪ ·) ?_ (iUnion_congr fun _ => ?_)
    · conv_rhs => rw [OrientedFramedLink.carrier_eq_image isMappedTo_antipode]
      rw [image_image, image_image]
      exact image_congr fun p _ => h1 p
    · rw [image_image]
      exact image_congr fun p _ => hs p

/-- The points of the radial diagram over the circles are off the plane `x₀ = 0`. -/
theorem apply_zero_ne_of_isRadial (h : D.IsRadial) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ D.surface.carrier) :
    x 0 ≠ 0 := by
  obtain ⟨r, hr, -, -, hc, -⟩ := h
  rw [hc] at hx
  obtain ⟨p, hp, t, ht, rfl⟩ := hx
  obtain ⟨i, u, hu⟩ := (circles.carrier_link).subset (mem_image_of_mem _ hp)
  rw [hu]
  have h0 := (hr.trans_le ht.1).ne'
  fin_cases i <;> simp [AxisCircles.point, circles, h0]

/-- **The tubes exchange the circles**, so the turned diagram is not isotopic rel boundary to the
radial one. -/
theorem not_isIsotopicRel (h : D.IsRadial)
    (hb : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (D.ball ()).toFun p = (1 / 2 : ℝ) • p)
    (hS : D'.surface = D.surface.push (shells 1)) : ¬ D.IsIsotopicRel D' := by
  rintro ⟨-, F, -, -, -, hF, hc, -⟩
  let q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := circles.curve 0 0
  have hq : q ∈ circles.link.carrier := ⟨_, ⟨0, 0, 1, one_pos, rfl⟩, rfl⟩
  have hq0 : (q : EuclideanSpace ℝ (Fin 4)) 0 = 4 / 5 :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) (circles.coe_sweep_zero 0 0)
  have hbq : (D.ball ()).sphereMap q = (1 / 2 : ℝ) • (q : EuclideanSpace ℝ (Fin 4)) :=
    hb q (sphere_subset_closedBall q.2)
  have hseg : ∀ t ∈ Icc (1 / 2 : ℝ) 1, t • (q : EuclideanSpace ℝ (Fin 4)) ∈ D.surface.carrier := by
    obtain ⟨r, -, -, hr, hcar, -⟩ := h
    have e := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0)
      ((hr q (sphere_subset_closedBall q.2)).symm.trans hbq)
    obtain rfl : r = 1 / 2 := by
      simp only [PiLp.smul_apply, hq0, smul_eq_mul] at e
      linarith
    exact fun t ht => hcar ▸ ⟨q, hq, t, ht, rfl⟩
  let g : ℝ → ℝ := fun t => (shells 1).symm (F 1 (t • (q : EuclideanSpace ℝ (Fin 4)))) 0
  have hg : Continuous g :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp ((shells 1).symm.continuous.comp
      ((F 1).continuous.comp (continuous_id.smul continuous_const)))
  have hend : g 1 = -(4 / 5) := by
    have e : (shells 1).symm (q : EuclideanSpace ℝ (Fin 4)) = -q :=
      (shells 1).toEquiv.symm_apply_eq.2
      ((shells_one ((norm_neg _).trans (norm_eq_of_mem_sphere q))).trans (neg_neg _)).symm
    simp only [g, one_smul, (hF 1 q).1, e, PiLp.neg_apply, hq0]
  have hstart : g (1 / 2) = 1 / 2 * (4 / 5) := by
    have e : (shells 1).symm ((1 / 2 : ℝ) • (q : EuclideanSpace ℝ (Fin 4))) =
        (1 / 2 : ℝ) • (q : EuclideanSpace ℝ (Fin 4)) :=
      (shells 1).toEquiv.symm_apply_eq.2 (shells_eq_self 1 (by
        rw [norm_smul, norm_eq_of_mem_sphere]; norm_num)).symm
    simp only [g, ← hbq, (hF 1 q).2]
    simp only [hbq, e, PiLp.smul_apply, hq0, smul_eq_mul]
  obtain ⟨t, ht, h0⟩ := intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 1) hg.continuousOn
    (show (0 : ℝ) ∈ Icc (g 1) (g (1 / 2)) by rw [hend, hstart]; constructor <;> norm_num)
  have hm : F 1 (t • (q : EuclideanSpace ℝ (Fin 4))) ∈ shells 1 '' D.surface.carrier := by
    rw [show shells 1 '' D.surface.carrier = D'.surface.carrier by rw [hS]; rfl, ← hc]
    exact mem_image_of_mem _ (hseg t ht)
  obtain ⟨x, hx, e⟩ := hm
  refine apply_zero_ne_of_isRadial h hx (Eq.trans ?_ h0)
  rw [← (shells 1).symm_apply_apply x, e]

end Lasagna.Exchange

end
