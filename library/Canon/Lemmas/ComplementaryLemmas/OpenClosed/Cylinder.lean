/-
A disc with one round hole is a cylinder.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenClosed.FilledHoles
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# A disc with one round hole

The round circles between the circle about the hole and the unit circle sweep out the disc with
one hole, so it is homeomorphic to the product of the circle and the interval.  As an enumerated
surface it is an identity of the sewing category.

## Main results

* `ComplementaryLemmas.DiscHoles.nonempty_homeomorph`
* `ComplementaryLemmas.DiscHoles.isIdentity_surface`
-/

open Set Topology

noncomputable section

namespace ComplementaryLemmas.DiscHoles

variable (D : DiscHoles 1)

/-- The point with the direction `u` on the circle at the time `t`, between the circle about the
hole at the time `0` and the unit circle at the time `1`. -/
def sweep (p : Circle × unitInterval) : ℂ :=
  (1 - (p.2 : ℝ) : ℝ) * D.centre 0 + (D.radius 0 + (1 - D.radius 0) * p.2 : ℝ) * (p.1 : ℂ)

/-- The radius of the circle at the time `t`. -/
theorem sweepRadius_pos (t : unitInterval) : 0 < D.radius 0 + (1 - D.radius 0) * (t : ℝ) := by
  have h1 := D.radius_pos 0
  have h2 := D.norm_add_lt 0
  have h3 := norm_nonneg (D.centre 0)
  have h4 := mul_nonneg (show (0 : ℝ) ≤ 1 - D.radius 0 by linarith) t.2.1
  linarith

/-- The circles lie in the disc with the hole. -/
theorem sweep_mem (p : Circle × unitInterval) : D.sweep p ∈ D.region := by
  have h0 := D.radius_pos 0
  have h2 := D.norm_add_lt 0
  obtain ⟨u, t⟩ := p
  have ht := t.2
  have hr := D.sweepRadius_pos t
  have hu : ‖((D.radius 0 + (1 - D.radius 0) * t : ℝ) : ℂ) * (u : ℂ)‖ =
      D.radius 0 + (1 - D.radius 0) * t := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  refine ⟨?_, Fin.forall_fin_one.2 ?_⟩
  · have h := norm_add_le (((1 - (t : ℝ) : ℝ) : ℂ) * D.centre 0)
      (((D.radius 0 + (1 - D.radius 0) * t : ℝ) : ℂ) * (u : ℂ))
    rw [hu, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 ht.2)] at h
    have h3 := mul_le_mul_of_nonneg_left h2.le (sub_nonneg.2 ht.2)
    change ‖D.sweep (u, t)‖ ≤ 1
    rw [sweep]
    nlinarith
  · have h : D.sweep (u, t) - D.centre 0 =
        ((D.radius 0 + (1 - D.radius 0) * t : ℝ) : ℂ) * (u : ℂ) - ((t : ℝ) : ℂ) * D.centre 0 := by
      rw [sweep]
      push_cast
      ring
    have h3 := norm_sub_norm_le (((D.radius 0 + (1 - D.radius 0) * t : ℝ) : ℂ) * (u : ℂ))
      (((t : ℝ) : ℂ) * D.centre 0)
    rw [← h, hu, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1] at h3
    have h4 := mul_le_mul_of_nonneg_left h2.le ht.1
    linarith

/-- The circles are disjoint. -/
theorem injective_sweep : Function.Injective D.sweep := by
  have key : ∀ (u v : Circle) (s t : unitInterval), s < t → D.sweep (u, s) ≠ D.sweep (v, t) := by
    intro u v s t hst h
    have h2 := D.norm_add_lt 0
    have h1 : (((t : ℝ) - s : ℝ) : ℂ) * D.centre 0 =
        ((D.radius 0 + (1 - D.radius 0) * t : ℝ) : ℂ) * (v : ℂ) -
          ((D.radius 0 + (1 - D.radius 0) * s : ℝ) : ℂ) * (u : ℂ) := by
      simp only [sweep] at h
      push_cast at h ⊢
      linear_combination h
    have h3 := norm_sub_norm_le (((D.radius 0 + (1 - D.radius 0) * t : ℝ) : ℂ) * (v : ℂ))
      (((D.radius 0 + (1 - D.radius 0) * s : ℝ) : ℂ) * (u : ℂ))
    have hst' : (s : ℝ) < t := hst
    rw [← h1, norm_mul, norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, Complex.norm_real,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sub_pos.2 hst').le,
      Real.norm_of_nonneg (D.sweepRadius_pos t).le,
      Real.norm_of_nonneg (D.sweepRadius_pos s).le] at h3
    nlinarith
  rintro ⟨u, s⟩ ⟨v, t⟩ h
  rcases lt_trichotomy s t with hst | rfl | hst
  · exact absurd h (key u v s t hst)
  · have hr : ((D.radius 0 + (1 - D.radius 0) * s : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (D.sweepRadius_pos s).ne'
    exact Prod.ext (Subtype.ext (mul_left_cancel₀ hr (add_left_cancel h))) rfl
  · exact absurd h.symm (key v u t s hst)

/-- The circles cover the disc with the hole. -/
theorem exists_sweep_eq {z : ℂ} (hz : z ∈ D.region) : ∃ p, D.sweep p = z := by
  let f : unitInterval → ℝ := fun t =>
    ‖z - (1 - (t : ℝ) : ℝ) * D.centre 0‖ - (D.radius 0 + (1 - D.radius 0) * t)
  have hf : Continuous f := by fun_prop
  have h0 : 0 ≤ f 0 := by simpa [f] using hz.2 0
  have h1 : f 1 ≤ 0 := by simpa [f] using hz.1
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨1, h1⟩ ⟨0, h0⟩
  have hr := D.sweepRadius_pos t
  have hn : ‖z - (1 - (t : ℝ) : ℝ) * D.centre 0‖ = D.radius 0 + (1 - D.radius 0) * t :=
    sub_eq_zero.1 ht
  have hr' : ((D.radius 0 + (1 - D.radius 0) * t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  refine ⟨(⟨(z - (1 - (t : ℝ) : ℝ) * D.centre 0) / (D.radius 0 + (1 - D.radius 0) * t : ℝ),
    mem_sphere_zero_iff_norm.2 ?_⟩, t), ?_⟩
  · rw [norm_div, hn, Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne']
  · change (1 - (t : ℝ) : ℝ) * D.centre 0 + (D.radius 0 + (1 - D.radius 0) * t : ℝ) *
      ((z - (1 - (t : ℝ) : ℝ) * D.centre 0) / (D.radius 0 + (1 - D.radius 0) * t : ℝ)) = z
    rw [mul_div_cancel₀ _ hr', add_sub_cancel]

/-- **A disc with one round hole is a cylinder.** -/
theorem nonempty_homeomorph : Nonempty (D.region ≃ₜ Circle × unitInterval) := by
  have hc : Continuous fun p : Circle × unitInterval => (⟨D.sweep p, D.sweep_mem p⟩ : D.region) :=
    Continuous.subtype_mk (by unfold sweep; fun_prop) _
  have hb : Function.Bijective
      fun p : Circle × unitInterval => (⟨D.sweep p, D.sweep_mem p⟩ : D.region) :=
    ⟨fun p q h => D.injective_sweep (congrArg Subtype.val h), fun z =>
      let ⟨p, hp⟩ := D.exists_sweep_eq z.2
      ⟨p, Subtype.ext hp⟩⟩
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hb) hc).symm⟩

open OpenClosedTopologicalFieldTheory

universe w

/-- The disc with one hole is an identity of the sewing category. -/
theorem isIdentity_surface (L : Type w) {a : Fin 1 → Option (L × L)} (ha : a 0 = none) :
    IsIdentity (D.surface L) a (D.inc L) (D.out L) := by
  refine ⟨fun _ => univ, fun _ => isClopen_univ, fun i j h => absurd (Subsingleton.elim i j) h,
    iUnion_const _, fun i => ⟨subset_univ _, subset_univ _, ?_⟩⟩
  rw [Subsingleton.elim i 0, ha]
  exact ⟨(Homeomorph.Set.univ _).trans D.nonempty_homeomorph.some⟩

end ComplementaryLemmas.DiscHoles

end
