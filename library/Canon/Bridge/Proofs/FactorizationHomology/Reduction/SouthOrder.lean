/-
Discs on the way from east to west through the south keep their order along common rays.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PolarPaths

/-!
# Order along rays on the way through the south

A disc carried from east to west through the south turns with its position: at every time there is
an angle in whose direction points of the disc on a common ray lie farther from the origin.

* `FactorizationHomology.Bridge.OrderedAt`: this property.
* `southAngle`, `orderedAt_southShift`: the angle along the way through the south.
-/

universe u

open CategoryTheory Set Topology
open scoped unitInterval ContDiff Real

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface IncreasingMap

/-- Of two points of the disc on a common ray, the one farther in the direction of the angle is
farther from the origin. -/
def OrderedAt (θ : ℝ) (g : Surface.plane.{u} false ⟶ puncturedPlane) : Prop :=
  ∀ z w : ℂ, 0 < ((z - w) * Complex.exp (-(θ * Complex.I))).re → ∀ k : ℝ, 0 < k →
    planeComplexMap (g ≫ puncturedIncl) w = k • planeComplexMap (g ≫ puncturedIncl) z → k < 1

variable {θ : ℝ} {g : Surface.plane.{u} false ⟶ puncturedPlane}

theorem OrderedAt.of_map {F : ℂ → ℂ} (hF : planeComplexMap (g ≫ puncturedIncl) = F)
    (h : ∀ z w : ℂ, 0 < ((z - w) * Complex.exp (-(θ * Complex.I))).re →
      ∀ k : ℝ, 0 < k → F w = k • F z → k < 1) : OrderedAt θ g := by
  subst hF
  exact h

theorem OrderedAt.turned (h : OrderedAt θ g) (c : ℝ) : OrderedAt (θ + c) (turned g c) := by
  intro z w hzw k hk e
  rw [planeComplexMap_turned, planeComplexMap_turned, Complex.real_smul, mul_left_comm,
    ← Complex.real_smul] at e
  refine h _ _ ?_ k hk (mul_left_cancel₀ (Complex.exp_ne_zero _) e)
  have he : Complex.exp (-(((θ + c : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (-((c : ℂ) * Complex.I)) * Complex.exp (-((θ : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  rw [he, ← mul_assoc] at hzw
  rwa [← mul_sub, mul_comm (Complex.exp _) (z - w)]

theorem OrderedAt.planeRot_comp (h : OrderedAt θ g) (a : ℝ) :
    OrderedAt (θ - a) (planeRot a ≫ g) := by
  refine .of_map (F := fun z => planeComplexMap (g ≫ puncturedIncl)
    (Complex.exp (a * Complex.I) * z)) ?_ fun z w hzw k hk e => h _ _ ?_ k hk e
  · funext z
    rw [Category.assoc, planeComplexMap_comp, Function.comp_apply, planeComplexMap_planeRot]
  have he : Complex.exp (-(((θ - a : ℝ) : ℂ) * Complex.I)) =
      Complex.exp ((a : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  rw [he, ← mul_assoc] at hzw
  rwa [← mul_sub, mul_comm (Complex.exp _) (z - w)]

theorem exp_neg_neg_pi_mul_I : Complex.exp (-(((-π : ℝ) : ℂ) * Complex.I)) = -1 := by
  push_cast
  rw [neg_mul, neg_neg, Complex.exp_pi_mul_I]

theorem OrderedAt.planeProd_comp (h : OrderedAt (-π) g) (a : IncreasingMap) :
    OrderedAt (-π) (planeProd a IncreasingMap.id ≫ g) := by
  refine .of_map (F := fun z => planeComplexMap (g ≫ puncturedIncl) ⟨a z.re, z.im⟩) ?_
    fun z w hzw k hk e => h _ _ ?_ k hk e
  · funext z
    rw [Category.assoc, planeComplexMap_comp, Function.comp_apply, planeComplexMap_planeProd]
    rfl
  rw [exp_neg_neg_pi_mul_I] at hzw ⊢
  simp only [mul_neg, mul_one, Complex.neg_re, Complex.sub_re] at hzw ⊢
  linarith [a.strictMono (show z.re < w.re by linarith)]

theorem re_lt_of_orderedAt_zero {z w : ℂ}
    (h : 0 < ((z - w) * Complex.exp (-(((0 : ℝ) : ℂ) * Complex.I))).re) : w.re < z.re := by
  simpa using h

theorem orderedAt_sectorHom (d : SectorData) : OrderedAt 0 d.hom.{u} := by
  refine .of_map (F := d.map) (by rw [SectorData.hom_incl, planeComplexMap_complexPlaneHom])
    fun z w hzw k hk e => ?_
  have hre := re_lt_of_orderedAt_zero hzw
  have hr : Complex.exp (d.polar w) = Complex.exp ((Real.log k : ℂ) + d.polar z) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hk, ← Complex.real_smul]
    exact e
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hr
  have hi := congrArg Complex.im hn
  have hrad := congrArg Complex.re hn
  simp [SectorData.polar] at hi hrad
  have hn0 : (n : ℝ) = 0 := by
    have h3 := d.narrow z.im w.im
    have h4 := d.narrow w.im z.im
    have : |(n : ℝ)| < 1 := abs_lt.2 ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  rw [hn0, zero_mul, add_zero] at hi
  rw [d.angle.injective hi] at hrad
  by_contra hk1
  linarith [d.radial.strictMono hre, Real.log_nonneg (not_lt.1 hk1)]

theorem orderedAt_eastShear (s : I) : OrderedAt 0 (eastShear.{u} s) := by
  refine .of_map (F := eastMap s) ?_ fun z w hzw k hk e => ?_
  · dsimp only [eastShear, DFunLike.coe]
    rw [liftPunctured_incl, planeComplexMap_complexPlaneHom]
  have he := congrArg Complex.re e
  simp [eastMap, -IncreasingMap.mix_apply] at he
  have hlt :=
    (IncreasingMap.mix s beyond IncreasingMap.exp).strictMono (re_lt_of_orderedAt_zero hzw)
  have h0 := lt_mix (t := s) (a := beyond) (b := IncreasingMap.exp) (x := z.re) (A := (0 : ℝ))
    (B := (0 : ℝ)) (zero_lt_two.trans (two_lt_beyond _)) (IncreasingMap.exp_pos _)
  nlinarith

/-- Order along two paths of discs gives order along their composite. -/
theorem orderedAt_trans {a b c : Surface.plane.{u} false ⟶ puncturedPlane} {x y z : ℝ}
    {p : Path a b} {q : Path b c} {p' : Path x y} {q' : Path y z}
    (hp : ∀ t, OrderedAt (p' t) (p t)) (hq : ∀ t, OrderedAt (q' t) (q t)) (t : I) :
    OrderedAt ((p'.trans q') t) ((p.trans q) t) := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  exacts [hp _, hq _]

theorem orderedAt_eastPath (t : I) : OrderedAt 0 (eastPath.{u} t) := by
  have h := orderedAt_trans (p := eastShear.{u}) (q := SectorData.straight eastData eastRound)
    (p' := Path.refl (0 : ℝ)) (q' := Path.refl 0) (fun s => orderedAt_eastShear s)
    (fun s => orderedAt_sectorHom (SectorData.mix s eastData eastRound)) t
  rw [Path.refl_trans_refl] at h
  exact h

theorem orderedAt_westPath (t : I) : OrderedAt (-π) (westPath.{u} t) := by
  have h := (orderedAt_sectorHom.{u}
    (SectorData.mix t westData (eastRound.shift π))).planeRot_comp π
  rwa [zero_sub] at h

theorem orderedAt_westAttachPath (t : I) : OrderedAt (-π) (westAttachPath.{u} t) := by
  have h := ((orderedAt_sectorHom.{u} westData).planeRot_comp π)
  rw [zero_sub, ← punctureCollar_eq] at h
  exact h.planeProd_comp _

/-- The angle along the way from east to west through the south. -/
def southAngle : Path (0 : ℝ) (-π) :=
  (((Path.refl (-π)).trans (Path.refl (-π))).trans
    ((⟨⟨fun t : I => -(π * (1 - (t : ℝ))), by fun_prop⟩, by simp, by simp⟩ :
      Path (-π) (0 : ℝ)).trans (Path.refl 0))).symm

theorem orderedAt_turned_eastDisc (v : ℝ) :
    OrderedAt (-(π * (1 - v))) (turned eastDisc.{u} ((1 - v) * π + v * (2 * π))) := by
  have h := (orderedAt_sectorHom.{u} eastRound).turned ((1 - v) * π + v * (2 * π))
  have e : (0 : ℝ) + ((1 - v) * π + v * (2 * π)) = -(π * (1 - v)) + 2 * π := by ring
  rw [e] at h
  intro z w hzw
  refine h z w ?_
  have e' : Complex.exp (-(((-(π * (1 - v)) + 2 * π : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (-(((-(π * (1 - v)) : ℝ) : ℂ) * Complex.I)) :=
    Complex.exp_eq_exp_iff_exists_int.2 ⟨-1, by push_cast; ring⟩
  rw [e']
  exact hzw

theorem orderedAt_southShift (t : I) : OrderedAt (southAngle t) (southShift.{u}.symm t) := by
  rw [Path.symm_apply, southAngle, Path.symm_apply, southShift]
  refine orderedAt_trans (p := westAttachPath.{u}.trans westPath)
    (q := ((turnPath eastDisc π (2 * π)).cast rfl (turned_two_pi eastDisc).symm).trans
      eastPath.symm) (orderedAt_trans orderedAt_westAttachPath orderedAt_westPath) ?_
    (unitInterval.symm t)
  refine orderedAt_trans (fun v => ?_) fun v => ?_
  · rw [Path.cast_coe, turnPath_apply]
    exact orderedAt_turned_eastDisc v
  · exact orderedAt_eastPath (unitInterval.symm v)

end FactorizationHomology.Bridge

end
