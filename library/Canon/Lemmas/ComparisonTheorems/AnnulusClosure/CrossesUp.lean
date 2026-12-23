import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.Induction
import Canon.Lemmas.Homfly.FramedSkein.Spanning.Annulus

/-!
# Links of the annulus which cross a radius in one direction

Take a link in the thickened annulus the shadow of which has no double point over a radius of the
annulus and crosses it in the positive direction only.  It lies in every subalgebra of the skein
algebra which contains the closed braids of the words `σ₁ ⋯ σ_m`.

## Main results

* `ComparisonTheorems.AnnulusClosure.nonneg_of_crossesUp`: a closed curve with this property does not
  wind backwards.
* `ComparisonTheorems.AnnulusClosure.mk_mem_of_crossesUp`: the statement above.
-/

open Set Function Filter Real Skein Homfly Homfly.FramedAnnulus
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComparisonTheorems.AnnulusClosure

/-- The curve `c` moves across the radius at the point `w` of the circle in the positive
direction. -/
def CrossesUp (w : Circle) (c : ℝ → Circle × ℝ) (s : ℝ) : Prop :=
  0 < deriv (fun t => ((w⁻¹ * (c t).1 : Circle) : ℂ).im) s

/-- The direction does not depend on the parameter. -/
theorem CrossesUp.congr {w : Circle} {c c' : ℝ → Circle × ℝ} {s q r : ℝ} (hr : 0 < r)
    (h : ∀ᶠ u in 𝓝 s, c u = c' (q + r * u)) (hc : CrossesUp w c' (q + r * s)) :
    CrossesUp w c s := by
  set f : ℝ → ℝ := fun t => ((w⁻¹ * (c' t).1 : Circle) : ℂ).im
  have h1 : (fun t => ((w⁻¹ * (c t).1 : Circle) : ℂ).im) =ᶠ[𝓝 s] fun t => f (q + r * t) :=
    h.mono fun u hu => by simp only [hu, f]
  rw [CrossesUp, h1.deriv_eq, deriv_comp_mul_left r (fun x => f (q + x)), deriv_comp_const_add]
  exact mul_pos hr hc

/-- A closed curve of the annulus which crosses a radius in the positive direction only does not
wind backwards. -/
theorem nonneg_of_crossesUp {w : Circle} {c : ℝ → Circle × ℝ} {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    {k : ℤ} (huper : ∀ t, u (t + 1) = u t + k) (hlift : ∀ t, Circle.exp (2 * π * u t) = (c t).1)
    (hup : ∀ s, (c s).1 = w → CrossesUp w c s) : 0 ≤ k := by
  by_contra! hk
  obtain ⟨θ', hθ'⟩ := Circle.exp_surjective w
  obtain ⟨θ, rfl⟩ : ∃ θ, θ' = 2 * π * θ := ⟨θ' / (2 * π), by field_simp⟩
  have hd := hu.differentiable (by simp)
  have hpos : ∀ (t : ℝ) (m : ℤ), u t = θ + m → 0 < deriv u t := fun t m ht => by
    have h := hup t (by
      rw [← hlift, ← hθ', Circle.exp_eq_exp]
      exact ⟨m, by rw [ht]; ring⟩)
    have he : (fun t => ((w⁻¹ * (c t).1 : Circle) : ℂ).im) =
        fun t => sin (2 * π * (u t - θ)) := by
      funext t
      rw [← hlift, ← hθ', ← Circle.exp_neg, ← Circle.exp_add, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_im]
      ring_nf
    have h' := ((((hd t).hasDerivAt.sub_const θ).const_mul (2 * π)).sin).deriv
    rw [CrossesUp, he, h', ht, add_sub_cancel_left, mul_comm (2 * π) (m : ℝ),
      Real.cos_int_mul_two_pi, one_mul] at h
    exact pos_of_mul_pos_right h Real.two_pi_pos.le
  obtain ⟨t, -, ht⟩ : θ + ⌊u 0 - θ⌋ ∈ u '' Icc 0 1 := by
    refine intermediate_value_Icc' zero_le_one hu.continuous.continuousOn ⟨?_, ?_⟩
    · have h1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
      have h2 := huper 0
      rw [zero_add] at h2
      linarith [Int.lt_floor_add_one (u 0 - θ)]
    · linarith [Int.floor_le (u 0 - θ)]
  have hle := image_le_of_deriv_right_lt_deriv_boundary (f := fun x => -u x)
    (f' := fun x => -deriv u x) (a := t) (b := t + 1) (B := fun _ => -(θ + ⌊u 0 - θ⌋))
    (B' := fun _ => 0) hu.continuous.neg.continuousOn
    (fun x _ => (hd x).hasDerivAt.neg.hasDerivWithinAt) (by simp [ht])
    (fun x => hasDerivAt_const _ _)
    (fun x _ hx => neg_neg_of_pos (hpos x _ (neg_injective hx))) (right_mem_Icc.2 (by linarith))
  have h1 : (k : ℝ) < 0 := by exact_mod_cast hk
  simp only [huper, ht] at hle
  linarith

variable {R : Type*} [CommRing R] {a z δ : R} {n : ℕ}

/-- **Links which cross a radius in one direction.**  If the shadow of a link in the thickened
annulus crosses a radius in the positive direction only and has no double point over it, the link
lies in every subalgebra which contains the closed braids of the words `σ₁ ⋯ σ_m`. -/
theorem mk_mem_of_crossesUp (ha : IsUnit a)
    {A : Subalgebra R (FramedSkeinAlgebra Skein.annulusOrientation a z δ)}
    (hA : ∀ m, closure a z δ (Braid.ascendingWord m) ∈ A) (w : Circle)
    {b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ}
    (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b)
    (hd : Goldman.IsDiagram ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Goldman.coreShadow b))
    (hdouble : ∀ x ∈ Goldman.doublePoints (Goldman.coreShadow b), x.1 ≠ w)
    (hup : ∀ i s, (Goldman.coreShadow b i s).1 = w → CrossesUp w (Goldman.coreShadow b i) s) :
    FramedSkein.mk (thickenedOrientation Skein.annulusOrientation) a z δ b hb ∈ A := by
  refine mk_mem_of_knots_of_local ha (by simp) (C := {x : Circle × ℝ | x.1 = w})
    (isClosed_eq continuous_fst continuous_const) (P := CrossesUp w)
    (fun c c' s q r hr h => CrossesUp.congr hr h) (fun γ h hγ => ?_) hb hd
    (disjoint_left.2 hdouble) hup
  obtain ⟨k, u, hu, huper, hlift⟩ := exists_lift (h.contMDiff 0) (h.periodic 0)
  refine exists_mk_liftBands_mem_of_lift ha (k := k) ?_ h hu huper hlift
  rcases (nonneg_of_crossesUp hu huper hlift hγ).eq_or_lt with rfl | hk
  · obtain ⟨b, hb, hb0, he⟩ := exists_windingCore_zero (a := a) (z := z) (δ := δ)
    exact ⟨b, hb, hb0, by rw [he]; exact Submodule.smul_mem _ δ (one_mem A)⟩
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = ((m + 1 : ℕ) : ℤ) := ⟨k.natAbs - 1, by omega⟩
    exact exists_windingCore_of_closure ha m (hA m)

end ComparisonTheorems.AnnulusClosure
