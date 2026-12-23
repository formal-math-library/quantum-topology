/-
Isotopies of the plane keep the direction of circles.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Circles
import Canon.Lemmas.Jordan.CurveIsotopy
import Canon.Lemmas.Topology.Isotopy
import Canon.Lemmas.Topology.TorusUntwist

/-!
# Isotopies of the plane keep the direction of circles

An isotopy of the plane whose end carries a round circle onto a round circle keeps the direction of
the circle: its end is read there as an increasing function of the angle.

## Main results

* `BarNatan.HoledDisc.exists_angle_map`
-/

open Set Metric Topology Homeomorph
open scoped Real

noncomputable section

namespace BarNatan

/-- A homeomorphism of the plane that is isotopic to the identity keeps the direction of a round
circle that it carries onto a round circle. -/
theorem degree_eq_one_of_isotopicB {h : ℂ ≃ₜ ℂ} (hh : (Homeomorph.refl ℂ).IsotopicB h) {m m' : ℂ}
    {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') {f : C(Circle, Circle)}
    (hf : ∀ u : Circle, h (m + r * u) = m' + r' * f u) (hm : h m ∈ ball m' r') :
    Circle.degree f = 1 := by
  obtain ⟨H, h₀, h₁, hH⟩ := isotopic_iff.1 hh
  have hr₀ : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hne : ∀ p : unitInterval × Circle, H (p.1, m + r * p.2) - H (p.1, m) ≠ 0 := fun p hp => by
    have h2 := (hH p.1).injective (sub_eq_zero.1 hp)
    exact mul_ne_zero hr₀ p.2.coe_ne_zero (by simpa using h2)
  have hne' : ∀ p : unitInterval × Circle,
      m' + r' * f p.2 - ((1 - (p.1 : ℝ) : ℝ) • h m + (p.1 : ℝ) • m') ≠ 0 := fun p hp => by
    have h2 : (1 - (p.1 : ℝ) : ℝ) • h m + (p.1 : ℝ) • m' ∈ ball m' r' :=
      convex_ball m' r' hm (mem_ball_self hr') (sub_nonneg.2 p.1.2.2) p.1.2.1 (by ring)
    rw [← sub_eq_zero.1 hp, mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Circle.norm_coe,
      mul_one, Complex.norm_real, Real.norm_of_nonneg hr'.le] at h2
    exact lt_irrefl _ h2
  let g : C(Circle, Circle) := ⟨fun u => Jordan.dir (m' + r' * f u - h m),
    Jordan.continuousOn_dir.comp_continuous (by fun_prop) fun u => by
      simpa using hne' (0, u)⟩
  have hg₀ : (ContinuousMap.id Circle).Homotopic g := ⟨{
    toFun := fun p => Jordan.dir (H (p.1, m + r * p.2) - H (p.1, m))
    continuous_toFun := Jordan.continuousOn_dir.comp_continuous (by fun_prop) hne
    map_zero_left := fun u => by
      rw [h₀, h₀]
      simpa using Jordan.dir_ofReal_mul hr u
    map_one_left := fun u => by rw [h₁, h₁, hf]; rfl }⟩
  have hg₁ : g.Homotopic f := ⟨{
    toFun := fun p => Jordan.dir (m' + r' * f p.2 - ((1 - (p.1 : ℝ) : ℝ) • h m + (p.1 : ℝ) • m'))
    continuous_toFun := Jordan.continuousOn_dir.comp_continuous (by fun_prop) hne'
    map_zero_left := fun u => by simp [g]
    map_one_left := fun u => by simpa using Jordan.dir_ofReal_mul hr' (f u) }⟩
  rw [← Circle.degree_eq_of_homotopic (hg₀.trans hg₁), Circle.degree_id]

/-- A homeomorphism of the plane that is isotopic to the identity and carries the circle of one disc
onto that of another, base point on base point, is read there as an increasing function of the
angle. -/
theorem HoledDisc.exists_angle_map {ι : Type} {H H' : HoledDisc ι} {h : ℂ ≃ₜ ℂ}
    (hh : (Homeomorph.refl ℂ).IsotopicB h) {c : Option ι}
    (hc : h '' closedBall (c.elim 0 H.centre) (c.elim 1 H.radius) =
      closedBall (c.elim 0 H'.centre) (c.elim 1 H'.radius)) (h₀ : h (H.point c 0) = H'.point c 0) :
    ∃ g : ℝ ≃o ℝ, g 0 = 0 ∧ (∀ θ, g (θ + 2 * π) = g θ + 2 * π) ∧
      ∀ θ, h (H.point c θ) = H'.point c (g θ) := by
  have hr : ∀ H : HoledDisc ι, 0 < c.elim 1 H.radius := fun H => c.rec one_pos H.radius_pos
  have hrange : ∀ H : HoledDisc ι,
      range (H.circleMap c) = frontier (closedBall (c.elim 0 H.centre) (c.elim 1 H.radius)) :=
    fun H => by
      rw [frontier_closedBall _ (hr H).ne']
      cases c with
      | none => exact H.range_circleMap_none
      | some i => exact H.range_circleMap_some i
  have hb : h (c.elim 0 H.centre) ∈ ball (c.elim 0 H'.centre) (c.elim 1 H'.radius) := by
    rw [← interior_closedBall _ (hr H').ne', ← hc, ← h.image_interior,
      interior_closedBall _ (hr H).ne']
    exact mem_image_of_mem _ (mem_ball_self (hr H))
  obtain ⟨f, hf⟩ := exists_circle_homeomorph (H := H) (H' := H') (c := c) h.continuous.continuousOn
    h.injective.injOn (by
      rw [hrange, hrange, ← hc, ← h.image_frontier]
      exact mapsTo_image _ _)
  obtain ⟨L, hL, hLm, hLf, hLs⟩ := Circle.exists_strictMono_lift f
    (degree_eq_one_of_isotopicB hh (hr H) (hr H') hf hb)
  obtain ⟨a, ha⟩ := Circle.exp_surjective (H.start c)
  have h₁ : Circle.exp (L a) = H'.start c := by
    rw [H.point_eq, H'.point_eq, hf, Circle.exp_zero, mul_one, mul_one] at h₀
    rw [hLf, ha]
    exact H'.injective_circleMap c h₀
  have hg : StrictMono fun θ => L (a + θ) - L a := fun θ θ' hθ =>
    sub_lt_sub_right (hLm (by linarith)) _
  have hgs : Function.Surjective fun θ => L (a + θ) - L a :=
    Circle.surjective_of_add_int_mul_two_pi (by fun_prop) fun θ k => by
      simp only [← add_assoc, hLs]
      ring
  refine ⟨hg.orderIsoOfSurjective _ hgs, ?_, fun θ => ?_, fun θ => ?_⟩
  · simp
  · change L (a + (θ + 2 * π)) - L a = L (a + θ) - L a + 2 * π
    have := hLs (a + θ) 1
    rw [Int.cast_one, one_mul] at this
    rw [← add_assoc, this, add_sub_right_comm]
  · change _ = H'.point c (L (a + θ) - L a)
    rw [H.point_eq, H'.point_eq, hf, Circle.exp_sub, h₁, mul_div_cancel, hLf, Circle.exp_add, ha]

/-- A homeomorphism of the plane that is isotopic to the identity and keeps the unit disc and the
point `1` is read on the unit circle as an increasing function of the angle. -/
theorem exists_orderIso_of_isotopicB {h : ℂ ≃ₜ ℂ} (hh : (Homeomorph.refl ℂ).IsotopicB h)
    (hB : h '' closedBall 0 1 = closedBall 0 1) (h1 : h 1 = 1) :
    ∃ g : ℝ ≃o ℝ, g 0 = 0 ∧ (∀ θ, g (θ + 2 * π) = g θ + 2 * π) ∧
      ∀ θ, h (Circle.exp θ) = Circle.exp (g θ) := by
  let H : HoledDisc Empty :=
    ⟨Empty.elim, Empty.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim, 1⟩
  have hH : ∀ θ, H.point none θ = Circle.exp θ := fun θ => by simp [HoledDisc.point, H]
  obtain ⟨g, hg0, hg1, hg⟩ := HoledDisc.exists_angle_map (H := H) (H' := H) (c := none) hh
    (by simpa using hB) (by rw [hH, Circle.exp_zero, Circle.coe_one, h1])
  exact ⟨g, hg0, hg1, fun θ => by rw [← hH, hg, hH]⟩

end BarNatan
