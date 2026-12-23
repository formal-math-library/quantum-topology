/-
The families over the triangle that agree near the corners with given paths.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFamilyMono

/-!
# Families compatible with the paths near the corners

The ends of the triangle of corner size `T` form, as `T` grows, bases of the neighbourhoods of the
three corners.  So the families over the triangle of some corner size, and then of every larger
one, are the smooth families of nearly symmetric structures that agree near each corner with the
path of that corner; how far from the corners they agree does not matter.

## Main results

* `FloerAnalysis.eventually_isTriangleFamily_iff`: the statement.
-/

open Filter HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

/-- The incoming ends, turned by the rotation that carries the corner `v` to `-i`, are a basis of
the neighbourhoods of `v` in the punctured triangle. -/
theorem eventually_nhdsWithin_corner_iff {u v : ℂ} (hu : ‖u‖ = 1) (huv : u * v = -Complex.I)
    {p : ℂ → Prop} : (∀ᶠ z in 𝓝[puncturedTriangle] v, p z) ↔
      ∀ᶠ T in atTop, ∀ z ∈ puncturedTriangle, u * z ∈ incomingEnd T → p z := by
  constructor
  · intro h
    obtain ⟨ε, hε, hp⟩ := Metric.mem_nhdsWithin_iff.1 h
    filter_upwards [(Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop Real.pi_pos)).eventually_gt_atTop (2 / ε)] with T hT z hz he
    refine hp ⟨mem_ball_iff_norm.2 (not_le.1 fun hn => ?_), hz⟩
    have he' : Real.exp (Real.pi * T) * ‖1 - Complex.I * (u * z)‖ < ‖1 + Complex.I * (u * z)‖ := he
    rw [show (1 : ℂ) - Complex.I * (u * z) = -Complex.I * (u * (z - v)) by
      linear_combination Complex.I_mul_I - Complex.I * huv, norm_mul, norm_neg, Complex.norm_I,
      one_mul, norm_mul, hu, one_mul] at he'
    have h2 : ‖1 + Complex.I * (u * z)‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul, norm_mul, Complex.norm_I, hu, one_mul, one_mul]
      linarith [mem_closedBall_zero_iff.1 hz.1]
    have h3 := mul_le_mul hT.le hn hε.le (Real.exp_pos _).le
    rw [div_mul_cancel₀ _ hε.ne'] at h3
    exact absurd (h3.trans_lt he') h2.not_gt
  · intro h
    obtain ⟨T, hT⟩ := h.exists
    have ho : IsOpen (incomingEnd T) := isOpen_lt (by fun_prop) (by fun_prop)
    have hm : u * v ∈ incomingEnd T := by
      rw [huv]
      show _ * ‖_‖ < ‖_‖
      norm_num [mul_neg, Complex.I_mul_I]
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((ho.preimage (continuous_const_mul u)).mem_nhds hm)] using hT

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {J : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- **Compatible near the corners.**  A family over the punctured triangle is, for all large corner
sizes, a family over the triangle for three paths exactly when it is a smooth family of structures
nearly symmetric for the three families of curves that agrees near each corner with the path of
that corner, in the strip coordinate there. -/
theorem eventually_isTriangleFamily_iff :
    (∀ᶠ T in atTop, IsTriangleFamily a b c B V g Jab Jbc Jac T J) ↔
      ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
          (fun p : ℂ × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
            (⟨p.2.1, J p.1 p.2.1 p.2.2⟩ :
              TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
          (puncturedTriangle ×ˢ Set.univ) ∧
        (∀ z ∈ puncturedTriangle,
          IsNearlySymmetric a b B V g (J z) ∧ IsNearlySymmetric b c B V g (J z)) ∧
        (∀ᶠ z in 𝓝[puncturedTriangle] (-Complex.I), J z = Jab (stripCoordinate z)) ∧
        (∀ᶠ z in 𝓝[puncturedTriangle] (-1), J z = Jbc (stripCoordinate (Complex.I * z))) ∧
        ∀ᶠ z in 𝓝[puncturedTriangle] Complex.I, J z = Jac (stripCoordinate z) := by
  have ho : ∀ T z, z ∈ outgoingEnd T ↔ -1 * z ∈ incomingEnd T := fun T z => by
    show _ * ‖_‖ < ‖_‖ ↔ _ * ‖_‖ < ‖_‖
    rw [show (1 : ℂ) - Complex.I * (-1 * z) = 1 + Complex.I * z by ring,
      show (1 : ℂ) + Complex.I * (-1 * z) = 1 - Complex.I * z by ring]
  rw [eventually_nhdsWithin_corner_iff norm_one (one_mul _),
    eventually_nhdsWithin_corner_iff Complex.norm_I (mul_neg_one _),
    eventually_nhdsWithin_corner_iff (by rw [norm_neg, norm_one]) (neg_one_mul Complex.I)]
  simp only [IsTriangleFamily, eventually_and, eventually_const, one_mul, ho]

end FloerAnalysis
