/-
Powers of the twist in the collars of the legs of a pair of pants, in a standard model.
-/
import Canon.Lemmas.Bordism.CircleBalanceTwists
import Canon.Lemmas.BordismPresentation.Model.BubbleDiffeo
import Canon.Lemmas.BordismPresentation.Model.BubbleTorus

/-!
# Twists in the collars of the legs

`BordismPresentation.Model.legsDiffeo` puts two isomorphisms of the cylinder into the collars of
the legs of a pair of pants.  When they rotate the circle at each height by integer multiples of
one profile, in a standard model they are radial turns about the two centres.

## Main definitions

* `BordismPresentation.Model.legRadius u`: the radius at which the height `u` of a cylinder glued
  to a leg lies.

## Main results

* `BordismPresentation.Model.exists_legProfile`: a Dehn twist with such a profile.
* `BordismPresentation.Model.legsDiffeo_eq_radialTurn`: the formula in the model.
-/

open Set Filter
open scoped Manifold ContDiff Topology
open Manifold (halfLineMk halfLineMap)
open SmoothReparam (shrink step)
open Unoriented.BordismB (stdReparam isCylinderReparam_stdReparam)
open BordismB BordismB.PlanarBalance BordismB.TwoBordism

noncomputable section

namespace BordismPresentation.Model

/-- The radius in a standard model of the height `u` of a cylinder glued to a leg. -/
def legRadius (u : ℝ) : ℝ :=
  (1 + Real.arctan (shrink 1 (stdReparam u)) / Real.pi) / 12

/-- The radius of a leg is smooth. -/
theorem contDiff_legRadius : ContDiff ℝ ∞ legRadius :=
  ((contDiff_const.add (Real.contDiff_arctan.div_const _)).div_const _).comp
    ((SmoothReparam.contDiff_shrink 1).comp isCylinderReparam_stdReparam.contDiff)

/-- The radius of a leg starts at `1/12`. -/
theorem legRadius_zero : legRadius 0 = 1 / 12 := by
  simp only [legRadius, isCylinderReparam_stdReparam.apply_zero, SmoothReparam.shrink_zero one_pos,
    Real.arctan_zero, zero_div, add_zero]

/-- The radius of a leg increases with the parameter. -/
theorem monotone_legRadius : Monotone legRadius := fun p q hpq => by
  simp only [legRadius]
  gcongr
  exact (SmoothReparam.strictMono_shrink one_pos).monotone
    (isCylinderReparam_stdReparam.strictMono.monotone hpq)

/-- The radius of a leg ends strictly between `1/12` and `1/8`. -/
theorem legRadius_one_mem : 1 / 12 < legRadius 1 ∧ legRadius 1 < 1 / 8 := by
  have h0 := SmoothReparam.shrink_nonneg (δ := 1) one_pos (zero_le_one)
  have hp : 0 < shrink 1 1 := (SmoothReparam.shrink_zero one_pos).symm.trans_lt
    (SmoothReparam.strictMono_shrink one_pos zero_lt_one)
  have e := arctan_div_pi_mem h0 (SmoothReparam.shrink_lt one_pos 1)
  have := div_pos (Real.arctan_pos.2 hp) Real.pi_pos
  simp only [legRadius, isCylinderReparam_stdReparam.apply_one]
  constructor <;> linarith

/-- **A Dehn twist for the legs**: a profile, `0` near the radius `1 / 12` and `1` from the
radius `legRadius 1`, and a Dehn twist of the cylinder which rotates the height `u` by its value
at `legRadius u`. -/
theorem exists_legProfile :
    ∃ (G : ℝ → ℝ) (a : ℝ) (D : CollarDiffeo (cylinder circle) (cylinder circle)),
      ContDiff ℝ ∞ G ∧ 1 / 12 < a ∧ a ≤ 1 / 8 ∧ (∀ r ≤ a, G r = 0) ∧
      (∀ r, legRadius 1 ≤ r → G r = 1) ∧ (Class.ofDiffeo D).IsDehnTwist ∧
      ∀ (u : Icc (0 : ℝ) 1) (w : Circle), D ((cylinderDiffeomorph circle).symm (u, w)) =
        (cylinderDiffeomorph circle).symm
          (u, Circle.exp (2 * Real.pi * G (legRadius u)) * w) := by
  obtain ⟨h1, h2⟩ := legRadius_one_mem
  let a := (3 / 12 + legRadius 1) / 4
  let b := (1 / 12 + legRadius 1) / 2
  have hab : a < b := by simp only [a, b]; linarith
  let G := step a b
  have hG0 : ∀ r ≤ a, G r = 0 := fun r hr => SmoothReparam.step_of_le hab hr
  have hG1 : ∀ r, b ≤ r → G r = 1 := fun r hr => SmoothReparam.step_of_ge hab hr
  have ha : 1 / 12 < a ∧ b < legRadius 1 := by simp only [a, b]; constructor <;> linarith
  obtain ⟨D, hD, hDt⟩ :=
    exists_twist_of_profile ((SmoothReparam.contDiff_step a b).comp contDiff_legRadius)
      (by
        filter_upwards [contDiff_legRadius.continuous.continuousAt.eventually_lt continuousAt_const
          (legRadius_zero.symm ▸ ha.1 : legRadius 0 < a)] with u hu
        exact hG0 _ hu.le)
      (by
        filter_upwards [continuousAt_const.eventually_lt
          contDiff_legRadius.continuous.continuousAt ha.2] with u hu
        exact hG1 _ hu.le)
  exact ⟨G, a, D, SmoothReparam.contDiff_step _ _, ha.1, by linarith [hab, ha.2, h2], hG0,
    fun r hr => hG1 r (le_trans ha.2.le hr), hDt, hD⟩

/-- A full number of negative turns by `1 - G` is the same number of turns by `G`. -/
theorem radialTurn_int (c : ℂ) (G : ℝ → ℝ) (k : ℤ) (z : ℂ) :
    radialTurn c G (-(2 * Real.pi * k), z) =
      c + (Circle.exp (2 * Real.pi * k * G ‖z - c‖) : ℂ) * (z - c) := by
  have e : Circle.exp (-(2 * Real.pi * k) * (1 - G ‖z - c‖)) =
      Circle.exp (2 * Real.pi * k * G ‖z - c‖) := by
    rw [show 2 * Real.pi * k * G ‖z - c‖ =
        -(2 * Real.pi * k) * (1 - G ‖z - c‖) + k * (2 * Real.pi) by ring, Circle.exp_add,
      Circle.exp_int_mul_two_pi, mul_one]
  rw [← e, Circle.coe_exp]
  rfl

/-- **Twists in the collars of the legs, in the model**: if `px` and `py` rotate the height `u`
by `i` and by `j` times the profile at `legRadius u`, then `legsDiffeo m px py` is a radial turn
about each centre. -/
theorem legsDiffeo_eq_radialTurn {m : BordismB (circle.sum circle) circle} {ι : m.carrier → ℂ}
    (h : IsStandardPants m ι) {G : ℝ → ℝ} (hG : ∀ r, legRadius 1 ≤ r → G r = 1) {i j : ℤ}
    {px py : CollarDiffeo (cylinder circle) (cylinder circle)}
    (hx : ∀ (u : Icc (0 : ℝ) 1) (w : Circle), px ((cylinderDiffeomorph circle).symm (u, w)) =
      (cylinderDiffeomorph circle).symm
        (u, Circle.exp (2 * Real.pi * i * G (legRadius u)) * w))
    (hy : ∀ (u : Icc (0 : ℝ) 1) (w : Circle), py ((cylinderDiffeomorph circle).symm (u, w)) =
      (cylinderDiffeomorph circle).symm
        (u, Circle.exp (2 * Real.pi * j * G (legRadius u)) * w))
    (x : m.carrier) :
    ι (legsDiffeo m px py x) = radialTurn (-1 / 4) G (-(2 * Real.pi * i),
      radialTurn (1 / 4) G (-(2 * Real.pi * j), ι x)) := by
  let U := leftUnitDiffeo m 1 one_pos
  let e := cylinderSumIso circle circle
  let c₁ := (cylinderDiffeomorph circle).symm
  let c₂ := (cylinderDiffeomorph (circle.sum circle)).symm
  let D₂ := e.symm.trans ((px.sum py).trans e)
  have hl : ∀ (u : Icc (0 : ℝ) 1) (v : Circle), e (Sum.inl (c₁ (u, v))) = c₂ (u, Sum.inl v) :=
    fun u v => (cylinderSumIso_inl circle circle _).trans
      (congrArg (fun q : Icc (0 : ℝ) 1 × Circle => c₂ (q.1, Sum.inl q.2))
        ((cylinderDiffeomorph circle).apply_symm_apply (u, v)))
  have hr : ∀ (u : Icc (0 : ℝ) 1) (v : Circle), e (Sum.inr (c₁ (u, v))) = c₂ (u, Sum.inr v) :=
    fun u v => (cylinderSumIso_inr circle circle _).trans
      (congrArg (fun q : Icc (0 : ℝ) 1 × Circle => c₂ (q.1, Sum.inr q.2))
        ((cylinderDiffeomorph circle).apply_symm_apply (u, v)))
  have hD₂ : ∀ (u : Icc (0 : ℝ) 1) (w : Circle),
      D₂ (c₂ (u, Sum.inl w)) =
          c₂ (u, Sum.inl (Circle.exp (2 * Real.pi * i * G (legRadius u)) * w)) ∧
        D₂ (c₂ (u, Sum.inr w)) =
          c₂ (u, Sum.inr (Circle.exp (2 * Real.pi * j * G (legRadius u)) * w)) := fun u w =>
    ⟨((congrArg D₂ (hl u w).symm).trans
        (congrArg (fun z => e (px.sum py z)) (e.symm_apply_apply _))).trans
          ((congrArg (fun z => e (Sum.inl z)) (hx u w)).trans (hl u _)),
      ((congrArg D₂ (hr u w).symm).trans
        (congrArg (fun z => e (px.sum py z)) (e.symm_apply_apply _))).trans
          ((congrArg (fun z => e (Sum.inr z)) (hy u w)).trans (hr u _))⟩
  have hcyl : ∀ (u : Icc (0 : ℝ) 1) (w : Circle),
      ι (U (glueL (cylinder (circle.sum circle)) m (c₂ (u, Sum.inl w)))) =
        -1 / 4 + (legRadius u : ℂ) * w ∧
      ι (U (glueL (cylinder (circle.sum circle)) m (c₂ (u, Sum.inr w)))) =
        1 / 4 + (legRadius u : ℂ) * w := fun u w => by
    have hs := halfLineCoord_shrink_mk (isCylinderReparam_stdReparam.nonneg u.2.1)
    constructor <;> rw [leftUnitDiffeo_glueL, Diffeomorph.apply_symm_apply]
    · refine (h.2.2.1 (halfLineMap (shrink 1) (halfLineMk (stdReparam u)), w)).trans ?_
      change -1 / 4 +
        (((1 + Real.arctan (Manifold.halfLineCoord _) / Real.pi) / 12 : ℝ) : ℂ) * _ = _
      rw [hs]
      rfl
    · refine (h.2.2.2.1 (halfLineMap (shrink 1) (halfLineMk (stdReparam u)), w)).trans ?_
      change 1 / 4 + (((1 + Real.arctan (Manifold.halfLineCoord _) / Real.pi) / 12 : ℝ) : ℂ) * _ = _
      rw [hs]
      rfl
  obtain ⟨h12, h18⟩ := legRadius_one_mem
  have hfar : ∀ (c : ℂ) (a : ℝ) z, legRadius 1 ≤ ‖z - c‖ → radialTurn c G (a, z) = z :=
    fun c a z hz => radialTurn_of_one (hG _ hz) _
  have hpos : ∀ u : Icc (0 : ℝ) 1, 0 ≤ legRadius u ∧ legRadius u ≤ legRadius 1 := fun u =>
    ⟨by linarith [monotone_legRadius u.2.1, legRadius_zero], monotone_legRadius u.2.2⟩
  have hnorm : ∀ (c : ℂ) (u : Icc (0 : ℝ) 1) (w : Circle),
      ‖c + (legRadius u : ℂ) * w - c‖ = legRadius u := fun c u w => by
    rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hpos u).1]
  have hturn : ∀ (c : ℂ) (k : ℤ) (u : Icc (0 : ℝ) 1) (w : Circle),
      radialTurn c G (-(2 * Real.pi * k), c + (legRadius u : ℂ) * w) =
        c + (legRadius u : ℂ) *
          (Circle.exp (2 * Real.pi * k * G (legRadius u)) * w : Circle) := fun c k u w => by
    rw [radialTurn_int, hnorm, add_sub_cancel_left, Circle.coe_mul]
    ring
  let T : ℂ → ℂ := fun z => radialTurn (-1 / 4) G (-(2 * Real.pi * i),
    radialTurn (1 / 4) G (-(2 * Real.pi * j), z))
  have hge : ∀ x, 1 / 12 ≤ ‖ι x - -1 / 4‖ ∧ 1 / 12 ≤ ‖ι x - 1 / 4‖ := fun x => by
    obtain ⟨-, h1, h2⟩ := h.2.1.le (mem_range_self x)
    exact ⟨by rwa [show ι x - -1 / 4 = ι x + 1 / 4 by ring], h2⟩
  obtain ⟨y, rfl⟩ : ∃ y, U y = x := U.toDiffeomorph.surjective x
  change ι (U (glueDiffeo D₂ (CollarDiffeo.refl m) (U.symm (U y)))) = _
  rw [U.symm_apply_apply]
  -- a point near a leg comes from a cylinder
  have hnear : ∀ (c : ℂ) (s : Circle → (circle.sum circle).carrier),
      (∀ (u : Icc (0 : ℝ) 1) (w : Circle),
        ι (U (glueL (cylinder (circle.sum circle)) m (c₂ (u, s w)))) = c + (legRadius u : ℂ) * w) →
      1 / 12 ≤ ‖ι (U y) - c‖ → ‖ι (U y) - c‖ ≤ legRadius 1 →
      ∃ (u : Icc (0 : ℝ) 1) (w : Circle),
        y = glueL (cylinder (circle.sum circle)) m (c₂ (u, s w)) := fun c s hs h1 h2 => by
    obtain ⟨u, hu, hru⟩ :=
      intermediate_value_Icc zero_le_one contDiff_legRadius.continuous.continuousOn
        (show ‖ι (U y) - c‖ ∈ Icc (legRadius 0) (legRadius 1) from ⟨legRadius_zero.symm ▸ h1, h2⟩)
    obtain ⟨w, hw⟩ := exists_eq_centre_add c (ι (U y))
    rw [← hru] at hw
    exact ⟨⟨u, hu⟩, w, U.toDiffeomorph.injective (h.1.1 (hw.trans (hs ⟨u, hu⟩ w).symm))⟩
  by_cases h1 : ‖ι (U y) - -1 / 4‖ ≤ legRadius 1
  · obtain ⟨u, w, rfl⟩ := hnear _ Sum.inl (fun u w => (hcyl u w).1) (hge _).1 h1
    rw [glueDiffeo_glueL]
    refine (congrArg (fun q => ι (U (glueL _ m q))) (hD₂ u w).1).trans
      ((hcyl _ _).1.trans (Eq.trans ?_ (congrArg T (hcyl u w).1).symm))
    have h' := far_of_near (z := -1 / 4 + (legRadius u : ℂ) * (w : ℂ)) (r := 1 / 8)
      ((hnorm _ u w).le.trans (by linarith [(hpos u).2]))
    simp only [T]
    rw [hfar (1 / 4) _ _ (by linarith), hturn]
  by_cases h2 : ‖ι (U y) - 1 / 4‖ ≤ legRadius 1
  · obtain ⟨u, w, rfl⟩ := hnear _ Sum.inr (fun u w => (hcyl u w).2) (hge _).2 h2
    rw [glueDiffeo_glueL]
    refine (congrArg (fun q => ι (U (glueL _ m q))) (hD₂ u w).2).trans
      ((hcyl _ _).2.trans (Eq.trans ?_ (congrArg T (hcyl u w).2).symm))
    have h' := far_of_near' (z := 1 / 4 + (legRadius u : ℂ) *
      ((Circle.exp (2 * Real.pi * j * G (legRadius u)) * w : Circle) : ℂ)) (r := 1 / 8)
      ((hnorm _ u _).le.trans (by linarith [(hpos u).2]))
    simp only [T]
    rw [hturn, hfar (-1 / 4) _ _ (by linarith)]
  rw [hfar (1 / 4) _ _ (not_le.1 h2).le, hfar _ _ _ (not_le.1 h1).le]
  rcases glue_cases (cylinder (circle.sum circle)) m y with ⟨q, rfl⟩ | ⟨p, rfl⟩
  · obtain ⟨⟨u, w⟩, rfl⟩ := c₂.surjective q
    rcases w with w | w
    · exact absurd (le_of_eq_of_le ((congrArg (fun z => ‖z - -1 / 4‖) (hcyl u w).1).trans
        (hnorm _ u w)) (hpos u).2) h1
    · exact absurd (le_of_eq_of_le ((congrArg (fun z => ‖z - 1 / 4‖) (hcyl u w).2).trans
        (hnorm _ u w)) (hpos u).2) h2
  · rw [glueDiffeo_glueR]
    rfl

/-- The inverse of a rotation by `k` times a profile is the rotation by `-k` times it. -/
theorem symm_rotate {D : CollarDiffeo (cylinder circle) (cylinder circle)} {g : ℝ → ℝ} {k : ℤ}
    (hD : ∀ (u : Icc (0 : ℝ) 1) (w : Circle), D ((cylinderDiffeomorph circle).symm (u, w)) =
      (cylinderDiffeomorph circle).symm (u, Circle.exp (2 * Real.pi * k * g u) * w))
    (u : Icc (0 : ℝ) 1) (w : Circle) :
    D.symm ((cylinderDiffeomorph circle).symm (u, w)) =
      (cylinderDiffeomorph circle).symm
        (u, Circle.exp (2 * Real.pi * (-k : ℤ) * g u) * w) := by
  let w' : Circle := Circle.exp (2 * Real.pi * (-k : ℤ) * g u) * w
  have e : D ((cylinderDiffeomorph circle).symm (u, w')) =
      (cylinderDiffeomorph circle).symm (u, w) := by
    rw [hD, ← mul_assoc, ← Circle.exp_add]
    push_cast
    rw [show 2 * Real.pi * k * g u + 2 * Real.pi * -k * g u = 0 by ring, Circle.exp_zero, one_mul]
  exact (congrArg D.symm e).symm.trans (D.symm_apply_apply _)

end BordismPresentation.Model
