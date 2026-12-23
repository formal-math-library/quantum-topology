/-
The degree of a field twisted along the core of the surgery framed by zero.
-/
import Canon.Lemmas.EulerStructure.TubeTwist
import Canon.Lemmas.EulerStructure.ZeroSurgery.Classify

/-!
# Twisting along the new core

In the surgery along the great circle framed by `0` a field which runs against the new core is
twisted along it.  The twisted field is the same on the exterior and has the degree `0` instead of
`-1` on the meridian disc, so its degree on the meridian sphere is greater by one.

## Main results

* `Manifold3.ZeroSurgery.hasSphereDegree_twist`: the degree of a twisted field.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter PoleDegree EulerVect ComplexConjugate SmoothEulerStructure

noncomputable section

namespace Manifold3.ZeroSurgery

open Knot.SphereTube ChargeDetermined UnknotCharge IsChargeStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {K : Knot.Link (𝓡 3) M 1} {T' : Knot.Tube K}
  {u v : ∀ x : M, TangentSpace (𝓡 3) x}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The coordinates of a twist. -/
theorem coords_twist (h : IsTwistOn univ T' u v) :
    IsStraight T' u ∧ ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → T'.coords 0 v p = twistCoords p.2 := by
  refine ⟨fun p hp => T'.coords_of_eq 0 (h.2.1 p.1 p.2 hp).1, fun p hp => ?_⟩
  rw [twistCoords_eq]
  exact T'.coords_of_eq 0 (h.2.1 p.1 p.2 hp).2

/-- The inner half of a twisted field has the degree `0`. -/
theorem hasPoleDegree_innerReading_twist (hv : IsRelativeVectorField (𝓡 3) v)
    (h : IsTwistOn univ T' u v) : HasPoleDegree (innerReading T' v 1) 0 := by
  have hc : Continuous (innerReading T' v 1) := by
    have hp : Continuous fun ζ : ℂ => ((0 : ℝ), ((1 : ℝ) : ℂ) * ζ) :=
      continuous_const.prodMk (continuous_const.mul continuous_id)
    have h1 : Continuous fun ζ : ℂ => T'.coords 0 v (0, ((1 : ℝ) : ℂ) * ζ) := by
      rw [← continuousOn_univ]
      exact T'.continuousOn_coords 0 (F := fun _ => v) hp.continuousOn
        (hv.1.comp ((T'.continuous 0).comp hp)).continuousOn
    have h2 : Continuous fun ζ : ℂ =>
        (((1 : ℝ) : ℂ) * ζ, T'.coords 0 v (0, ((1 : ℝ) : ℂ) * ζ)) :=
      (continuous_const.mul continuous_id).prodMk h1
    exact (continuous_frameChange.comp h2).congr fun _ => rfl
  have he : ∀ ζ ∈ closedBall (0 : ℂ) 1, innerReading T' v 1 ζ =
      ((1 - 2 * ‖ζ‖ ^ 2) * Real.cos (Real.pi * ‖ζ‖),
        (((Real.pi * Real.sinc (Real.pi * ‖ζ‖) : ℝ) : ℂ) +
          ((‖ζ‖ * Real.cos (Real.pi * ‖ζ‖) : ℝ) : ℂ) * Complex.I) * ζ) := fun ζ hζ => by
    rw [mem_closedBall_zero_iff] at hζ
    rw [innerReading, Complex.ofReal_one, one_mul, (coords_twist h).2 (0, ζ) hζ, twistCoords]
    have him : (conj ζ * (((Real.pi * Real.sinc (Real.pi * ‖ζ‖) : ℝ) : ℂ) * ζ)).im = 0 := by
      simp
      ring
    simp only [frameChange, min_eq_left hζ, max_eq_left hζ, him]
    refine Prod.ext ?_ ?_
    · dsimp only
      ring
    · dsimp only
      push_cast
      ring
  generalize innerReading T' v 1 = f at hc he ⊢
  have h0 : 0 < (f 0).1 := by
    rw [he 0 (by simp)]
    simp
  have key := hasPoleDegree_model (m := fun ζ => (f ζ).1) (k := fun ζ => (f ζ).2)
    hc.fst.continuousOn hc.snd.continuousOn (fun ζ hζ hne t ht e => ?_) h0.ne'
  · rwa [if_pos h0] at key
  · rw [he ζ hζ] at e
    rw [mem_closedBall_zero_iff] at hζ
    have hr : 0 < ‖ζ‖ := norm_pos_iff.2 hne
    set S := Real.pi * Real.sinc (Real.pi * ‖ζ‖) with hS
    set C := Real.cos (Real.pi * ‖ζ‖) with hC
    have e' : (((1 - t) * S + t : ℝ) : ℂ) + (((1 - t) * (‖ζ‖ * C) : ℝ) : ℂ) * Complex.I = 0 := by
      refine (mul_eq_zero.1 (?_ : ((((1 - t) * S + t : ℝ) : ℂ) +
        (((1 - t) * (‖ζ‖ * C) : ℝ) : ℂ) * Complex.I) * ζ = 0)).resolve_right hne
      push_cast at e ⊢
      linear_combination e
    have h1 := congrArg Complex.re e'
    have h2 := congrArg Complex.im e'
    simp [-mul_eq_zero] at h1 h2
    have hS0 : S * ‖ζ‖ = Real.sin (Real.pi * ‖ζ‖) := by
      rw [hS, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hr.ne')]
      field_simp
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hr.le)
      (mul_le_of_le_one_right Real.pi_pos.le hζ)
    have ht0 : t = 0 := by nlinarith [ht.1, ht.2]
    subst ht0
    norm_num at h1 h2
    rcases h2 with h2 | h2
    · exact hne h2
    · rw [h1, zero_mul] at hS0
      have h3 := Real.sin_sq_add_cos_sq (Real.pi * ‖ζ‖)
      rw [← hS0, ← hC, h2] at h3
      norm_num at h3

variable (hφ : IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) 0 1 o φ)
  (hT' : IsNewTube φ T')

include hφ hT' in
/-- A twist along the core does not change the field on the exterior. -/
theorem exteriorDisc_twist (h : IsTwistOn univ T' u v) :
    exteriorDisc (pullBack φ v) = exteriorDisc (pullBack φ u) := by
  funext ζ
  set y := exteriorPoint (1, ζ)
  have hy : y ∈ (tube 0).exterior := exteriorPoint_mem _
  have hyc := (tube 0).exterior_subset_coe_complement hy
  have hvu : v (φ y) = u (φ y) := by
    by_cases hm : φ y ∈ T'.closedTube
    · obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, e⟩ := mem_iUnion.1 hm
      obtain rfl := Subsingleton.elim i 0
      rw [mem_closedBall_zero_iff] at hw
      have h1 := (mem_exterior_tube_iff 0 y).1 hy
      have hone : ‖w‖ = 1 := by
        refine le_antisymm hw (not_lt.1 fun hlt => ?_)
        have hw0 : w ≠ 0 := fun h0 => by
          have := hφ.1
          exact core_notMem_image (range_eq_complement hφ hT') 0 t
            ⟨y, hyc, by rw [← e, h0]⟩
        obtain ⟨a, θ, he⟩ := SurgeryData.exists_exp_eq hw0
        rw [← he, hT'] at e
        rw [← hφ.injOn ((tube 0).mem_complement 0 _ (Complex.exp_ne_zero _)) hyc e, sndSq_tube]
          at h1
        have hn : ‖Complex.exp ((a : ℂ) + (t : ℂ) * Complex.I)‖ = ‖w‖ := by
          rw [← he]
          simp [Complex.norm_exp]
        dsimp only at h1
        rw [hn, le_div_iff₀ (by positivity)] at h1
        nlinarith [norm_nonneg w]
      obtain ⟨hu, hv⟩ := h.2.1 t w hw
      rw [← e, hu, hv, hone]
      simp
    · exact h.2.2 _ (mem_univ _) hm
  simp only [exteriorDisc, pullBack, y] at hvu ⊢
  rw [hvu]

include hφ hT' in
/-- **A twist along the new core raises the degree by one.** -/
theorem hasSphereDegree_twist (hu : IsRelativeVectorField (𝓡 3) u)
    (hv : IsRelativeVectorField (𝓡 3) v) (h : IsTwistOn univ T' u v) {d : ℤ}
    (hd : HasSphereDegree φ T' 1 u d) : HasSphereDegree φ T' 1 v (d + 1) := by
  have hdisc := exists_degree_straight hφ hT' hu (coords_twist h).1 hd
  obtain ⟨d', hd'⟩ := exists_hasSphereDegree hφ hT' hv le_rfl
  have ho : HasPoleDegree (outerReading φ v 1) (-(d + 1)) := by
    refine hasPoleDegree_outerReading ?_
    simpa [exteriorDisc_twist hφ hT' h, outerScale, show (2 : ℝ) / (1 + 1) = 1 by norm_num]
      using hdisc
  have := hd'.eq_sub hφ hT' hv.2.1 le_rfl (hasPoleDegree_innerReading_twist hv h) ho
  rwa [show d + 1 = d' by omega]

end Manifold3.ZeroSurgery
