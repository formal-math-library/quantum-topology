/-
The circles of a disc with holes.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Basic
import Canon.Lemmas.Jordan.CurveTheorem
import Canon.Lemmas.Topology.CircleMaps

/-!
# The circles of a disc with holes

## Main definitions and results

* `BarNatan.HoledDisc.circleMap`: the circles, parametrised by the unit circle.
* `BarNatan.HoledDisc.exists_circle_homeomorph`: injective maps between circles of two discs.
-/

open Set Metric Topology
open scoped Real

noncomputable section

namespace BarNatan.HoledDisc

variable {ι : Type} (H : HoledDisc ι)

/-- The circle `c`, parametrised by the directions from its centre. -/
def circleMap (c : Option ι) (u : Circle) : ℂ := c.elim 0 H.centre + c.elim 1 H.radius * u

theorem point_eq (c : Option ι) (θ : ℝ) :
    H.point c θ = H.circleMap c (H.start c * Circle.exp θ) := rfl

theorem radius_ne_zero (c : Option ι) : ((c.elim 1 H.radius : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (c.rec one_ne_zero fun i => (H.radius_pos i).ne')

theorem continuous_circleMap (c : Option ι) : Continuous (H.circleMap c) :=
  continuous_const.add (continuous_const.mul continuous_subtype_val)

theorem injective_circleMap (c : Option ι) : Function.Injective (H.circleMap c) := fun _ _ h =>
  Circle.coe_injective (mul_left_cancel₀ (H.radius_ne_zero c) (add_left_cancel h))

theorem isJordanCurve_range_circleMap (c : Option ι) :
    Jordan.IsJordanCurve (range (H.circleMap c)) :=
  ⟨_, H.continuous_circleMap c, H.injective_circleMap c, rfl⟩

theorem range_circleMap_none : range (H.circleMap none) = sphere 0 1 := by
  ext z
  refine ⟨?_, fun hz => ⟨⟨z, hz⟩, ?_⟩⟩
  · rintro ⟨u, rfl⟩
    simpa [circleMap] using u.norm_coe
  · simp [circleMap]

theorem range_circleMap_some (i : ι) :
    range (H.circleMap (some i)) = sphere (H.centre i) (H.radius i) := by
  have hr := H.radius_pos i
  ext z
  rw [mem_sphere_iff_norm]
  refine ⟨?_, fun hz => ⟨⟨(z - H.centre i) / H.radius i, ?_⟩, ?_⟩⟩
  · rintro ⟨u, rfl⟩
    simpa [circleMap, abs_of_pos hr, hr.ne'] using u.norm_coe
  · rw [Submonoid.unitSphere, ← SetLike.mem_coe]
    simp [hz, abs_of_pos hr, hr.ne']
  · simp only [circleMap, Option.elim_some]
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne'), add_sub_cancel]

theorem range_point (c : Option ι) : range (H.point c) = range (H.circleMap c) := by
  refine Subset.antisymm (range_subset_iff.2 fun θ => ⟨_, (H.point_eq c θ).symm⟩) ?_
  rintro _ ⟨u, rfl⟩
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective ((H.start c)⁻¹ * u)
  exact ⟨θ, by rw [point_eq, hθ, mul_inv_cancel_left]⟩

theorem continuous_point (c : Option ι) : Continuous (H.point c) :=
  (H.continuous_circleMap c).comp (continuous_const.mul Circle.exp.continuous)

theorem point_eq_point_iff {c : Option ι} {θ θ' : ℝ} :
    H.point c θ = H.point c θ' ↔ ∃ m : ℤ, θ = θ' + m * (2 * π) := by
  rw [point_eq, point_eq, (H.injective_circleMap c).eq_iff, mul_right_inj, Circle.exp_eq_exp]

theorem injOn_point (c : Option ι) : InjOn (H.point c) (Ico 0 (2 * π)) := fun θ hθ θ' hθ' h => by
  obtain ⟨m, hm⟩ := H.point_eq_point_iff.1 h
  have h2 : (2 * π) * m < 2 * π * 1 := by linarith [hθ.2, hθ'.1]
  have h3 : 2 * π * (-1) < (2 * π) * m := by linarith [hθ.1, hθ'.2]
  have h4 := lt_of_mul_lt_mul_left h2 Real.two_pi_pos.le
  have h5 := lt_of_mul_lt_mul_left h3 Real.two_pi_pos.le
  have h6 : m < 1 := by exact_mod_cast h4
  have h7 : -1 < m := by exact_mod_cast h5
  obtain rfl : m = 0 := by omega
  simpa using hm

theorem exists_point_eq {c : Option ι} {z : ℂ} (hz : z ∈ range (H.circleMap c)) :
    ∃ θ ∈ Ico 0 (2 * π), H.point c θ = z := by
  rw [← range_point] at hz
  obtain ⟨θ, rfl⟩ := hz
  refine ⟨toIcoMod Real.two_pi_pos 0 θ, by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 θ,
    H.point_eq_point_iff.2 ⟨-toIcoDiv Real.two_pi_pos 0 θ, ?_⟩⟩
  rw [toIcoMod, zsmul_eq_mul]
  push_cast
  ring

theorem isClosed_surface [Finite ι] : IsClosed H.surface :=
  isClosed_closedBall.sdiff (isOpen_iUnion fun _ => isOpen_ball)

theorem inner_subset_surface : H.inner ⊆ H.surface := fun _ hz =>
  ⟨ball_subset_closedBall hz.1, fun h => hz.2 (iUnion_mono (fun _ => ball_subset_closedBall) h)⟩

theorem sphere_subset_surface (i : ι) : sphere (H.centre i) (H.radius i) ⊆ H.surface :=
  fun z hz => by
    refine ⟨ball_subset_closedBall (H.closedBall_subset i (sphere_subset_closedBall hz)),
      fun h => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    rcases eq_or_ne i j with rfl | hij
    · exact (mem_ball.1 hj).ne (mem_sphere.1 hz)
    · exact (H.pairwise_disjoint hij).le_bot
        ⟨sphere_subset_closedBall hz, ball_subset_closedBall hj⟩

theorem range_circleMap_subset_surface (c : Option ι) : range (H.circleMap c) ⊆ H.surface := by
  cases c with
  | none =>
    rw [range_circleMap_none]
    refine fun z hz => ⟨sphere_subset_closedBall hz, fun h => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact (mem_ball.1 (H.closedBall_subset i (ball_subset_closedBall hi))).ne (mem_sphere.1 hz)
  | some i => exact (H.range_circleMap_some i).subset.trans (H.sphere_subset_surface i)

variable {H} in
/-- A continuous injective map of one circle into another is a homeomorphism of the circle. -/
theorem exists_circle_homeomorph {H' : HoledDisc ι} {c : Option ι} {F : ℂ → ℂ}
    (hF : ContinuousOn F (range (H.circleMap c))) (hinj : InjOn F (range (H.circleMap c)))
    (hm : MapsTo F (range (H.circleMap c)) (range (H'.circleMap c))) :
    ∃ f : Circle ≃ₜ Circle, ∀ u, F (H.circleMap c u) = H'.circleMap c (f u) := by
  choose f hf using fun u => hm (mem_range_self (f := H.circleMap c) u)
  have hc : Continuous f := by
    rw [((H'.continuous_circleMap c).isClosedEmbedding
      (H'.injective_circleMap c)).isEmbedding.continuous_iff, show H'.circleMap c ∘ f =
        fun u => F (H.circleMap c u) from funext hf]
    exact hF.comp_continuous (H.continuous_circleMap c) fun u => mem_range_self u
  have hi : Function.Injective f := fun u v huv => H.injective_circleMap c
    (hinj (mem_range_self u) (mem_range_self v) (by rw [← hf, ← hf, huv]))
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f
    ⟨hi, Circle.surjective_of_continuous_of_injective hc hi⟩) hc, fun u => (hf u).symm⟩

end BarNatan.HoledDisc
