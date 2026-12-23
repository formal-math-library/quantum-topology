/-
The torus link `T(2, 2)` is the Hopf link of the two coordinate circles of the 3-sphere.
-/
import Canon.Knot.Torus
import Canon.Lemmas.Knot.SphereCurveFamily

/-!
# The torus link `T(2, 2)` is the Hopf link

In `S³ ⊂ ℂ²` the two coordinate circles `z₂ = 0` and `z₁ = 0`, both run counterclockwise, form a
Hopf link.  The rotations `(z₁, z₂) ↦ (cos β z₁ - sin β z₂, sin β z₁ + cos β z₂)` of `ℂ²`, for
`β` from `0` to `π / 4`, carry it onto the two great circles `z₂ = z₁` and `z₂ = -z₁`, which are
the two components of the torus link `T(2, 2)`.

## Main definitions and results

* `Knot.TorusHopf.coordinateHopf`: the link of the two coordinate circles.
* `Knot.TorusHopf.coordinateHopf_isotopic_torusLink`: it is isotopic to `Knot.torusLink 2 2`, with
  labels and orientations.
-/

open Real
open scoped Manifold ContDiff

noncomputable section

namespace Knot

namespace TorusHopf

/-- The two great circles obtained from the coordinate circles `t ↦ (e^{it}, 0)` and
`t ↦ (0, e^{it})` of `ℂ²` by the rotation of angle `β = u π / 4` that mixes the two coordinates,
the second one with its parameter shifted by `-u π / 2`: the curves
`t ↦ (cos β e^{it}, sin β e^{it})` and `t ↦ (-sin β e^{i(t - uπ/2)}, cos β e^{i(t - uπ/2)})`. -/
def family (u : ℝ) (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  if i = 0 then torusPoint (cos (u * (π / 4))) (sin (u * (π / 4))) t t
  else torusPoint (-sin (u * (π / 4))) (cos (u * (π / 4))) (t - u * (π / 2)) (t - u * (π / 2))

theorem family_zero_apply (u t : ℝ) :
    family u 0 t = torusPoint (cos (u * (π / 4))) (sin (u * (π / 4))) t t := rfl

theorem family_one_apply (u t : ℝ) :
    family u 1 t = torusPoint (-sin (u * (π / 4))) (cos (u * (π / 4))) (t - u * (π / 2))
      (t - u * (π / 2)) := rfl

/-- For `u` in `[0, 1]` the angle `u π / 4` has positive cosine. -/
theorem cos_pos_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : 0 < cos (u * (π / 4)) := by
  apply cos_pos_of_mem_Ioo
  constructor
  · nlinarith [hu.1, pi_pos]
  · nlinarith [hu.2, pi_pos]

/-- The family is smooth in the parameter and the time. -/
theorem contDiff_family_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 2) :
    ContDiff ℝ ∞ fun x => family (f x) i (g x) := by
  have hβ : ContDiff ℝ ∞ fun x => f x * (π / 4) := hf.mul contDiff_const
  have hθ : ContDiff ℝ ∞ fun x => g x - f x * (π / 2) := hg.sub (hf.mul contDiff_const)
  fin_cases i
  · exact torusPoint.contDiff (contDiff_cos.comp hβ) (contDiff_sin.comp hβ) hg hg
  · exact torusPoint.contDiff (contDiff_sin.comp hβ).neg (contDiff_cos.comp hβ) hθ hθ

/-- The family is jointly smooth. -/
theorem contDiff_family (i : Fin 2) : ContDiff ℝ ∞ fun p : ℝ × ℝ => family p.1 i p.2 :=
  contDiff_family_comp contDiff_fst contDiff_snd i

/-- Each curve of the family is smooth. -/
theorem contDiff_family_curve (u : ℝ) (i : Fin 2) : ContDiff ℝ ∞ (family u i) :=
  contDiff_family_comp contDiff_const contDiff_id i

/-- The curves of the family lie on the unit sphere. -/
theorem family_mem_sphere (u : ℝ) (i : Fin 2) (t : ℝ) :
    family u i t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  have h := sin_sq_add_cos_sq (u * (π / 4))
  fin_cases i
  · exact torusPoint.mem_sphere _ _ (by linarith)
  · exact torusPoint.mem_sphere _ _ (by linarith [neg_sq (sin (u * (π / 4)))])

/-- The curves of the family have period `2π`. -/
theorem family_periodic (u : ℝ) (i : Fin 2) : Function.Periodic (family u i) (2 * π) := by
  intro t
  have key : ∀ r₁ r₂ θ : ℝ, torusPoint r₁ r₂ (θ + 2 * π) (θ + 2 * π) = torusPoint r₁ r₂ θ θ := by
    intro r₁ r₂ θ
    have h := torusPoint.add_int_mul_two_pi r₁ r₂ θ θ 1 1
    simpa using h
  fin_cases i
  · exact key _ _ t
  · show torusPoint _ _ (t + 2 * π - u * (π / 2)) (t + 2 * π - u * (π / 2)) = _
    have e : t + 2 * π - u * (π / 2) = t - u * (π / 2) + 2 * π := by ring
    rw [e]
    exact key _ _ _

/-- The velocity of the curves of the family vanishes nowhere, for `u` in `[0, 1]`. -/
theorem deriv_family_ne_zero {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (i : Fin 2) (t : ℝ) :
    deriv (family u i) t ≠ 0 := by
  have hc := (cos_pos_of_mem_Icc hu).ne'
  have h1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
  have h2 : HasDerivAt (fun s : ℝ => s - u * (π / 2)) 1 t := (hasDerivAt_id t).sub_const _
  fin_cases i
  · exact torusPoint.deriv_ne_zero h1 h1 (Or.inl (by simpa using hc))
  · exact torusPoint.deriv_ne_zero h2 h2 (Or.inr (by simpa using hc))

/-- For `u` in `[0, 1]`, the two curves of the family are disjoint and each is injective modulo
its period. -/
theorem family_injective {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) {i j : Fin 2} {s t : ℝ}
    (h : family u i s = family u j t) : i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  have hc := (cos_pos_of_mem_Icc hu).ne'
  have hβ := sin_sq_add_cos_sq (u * (π / 4))
  -- a point of the first circle is never on the second
  have hne : ∀ a b : ℝ, torusPoint (cos (u * (π / 4))) (sin (u * (π / 4))) a a ≠
      torusPoint (-sin (u * (π / 4))) (cos (u * (π / 4))) b b := by
    intro a b hab
    rw [euclidean_four_ext_iff] at hab
    simp only [torusPoint.apply_zero, torusPoint.apply_one, torusPoint.apply_two,
      torusPoint.apply_three] at hab
    obtain ⟨h0, h1, h2, h3⟩ := hab
    have hca : cos a = 0 := by
      have : cos a * (sin (u * (π / 4)) ^ 2 + cos (u * (π / 4)) ^ 2) = 0 := by
        linear_combination cos (u * (π / 4)) * h0 + sin (u * (π / 4)) * h2
      rwa [hβ, mul_one] at this
    have hsa : sin a = 0 := by
      have : sin a * (sin (u * (π / 4)) ^ 2 + cos (u * (π / 4)) ^ 2) = 0 := by
        linear_combination cos (u * (π / 4)) * h1 + sin (u * (π / 4)) * h3
      rwa [hβ, mul_one] at this
    have := sin_sq_add_cos_sq a
    rw [hca, hsa] at this
    norm_num at this
  fin_cases i <;> fin_cases j
  · refine ⟨rfl, ?_⟩
    have h' : torusPoint (cos (u * (π / 4))) (sin (u * (π / 4))) s s
        = torusPoint (cos (u * (π / 4))) (sin (u * (π / 4))) t t := h
    exact (torusPoint.eq_iff.1 h').1.resolve_left hc
  · exact absurd h (hne _ _)
  · exact absurd h.symm (hne _ _)
  · refine ⟨rfl, ?_⟩
    have h' : torusPoint (-sin (u * (π / 4))) (cos (u * (π / 4))) (s - u * (π / 2))
        (s - u * (π / 2)) = torusPoint (-sin (u * (π / 4))) (cos (u * (π / 4)))
        (t - u * (π / 2)) (t - u * (π / 2)) := h
    obtain ⟨l, hl⟩ := (torusPoint.eq_iff.1 h').2.resolve_left hc
    exact ⟨l, by rw [← hl]; ring⟩

/-- The Hopf link of the two coordinate circles of `S³ ⊂ ℂ²`: the circles `t ↦ (e^{it}, 0)` and
`t ↦ (0, e^{it})`, in this order. -/
def coordinateHopf : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 :=
  Link.ofSphereCurve (family 0) (contDiff_family_curve 0)
    (family_mem_sphere 0) (family_periodic 0)
    (deriv_family_ne_zero ⟨le_rfl, zero_le_one⟩)
    (fun _ _ _ _ h => family_injective ⟨le_rfl, zero_le_one⟩ h)

/-- The first component of `coordinateHopf` is the circle `t ↦ (e^{it}, 0)`. -/
theorem coordinateHopf_zero (t : ℝ) :
    (coordinateHopf 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[cos t, sin t, 0, 0] := by
  show family 0 0 t = _
  rw [family_zero_apply, euclidean_four_ext_iff]
  simp

/-- The second component of `coordinateHopf` is the circle `t ↦ (0, e^{it})`. -/
theorem coordinateHopf_one (t : ℝ) :
    (coordinateHopf 1 t : EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, cos t, sin t] := by
  show family 0 1 t = _
  rw [family_one_apply, euclidean_four_ext_iff]
  simp

/-- The components of the torus link `T(2, 2)`: the curves
`t ↦ (e^{i(t + kπ/2)}, e^{i(t - kπ/2)}) / √2`. -/
theorem torusCurve_two_two (k : ℕ) (t : ℝ) :
    torusCurve 2 2 k t = torusPoint (1 / √2) (1 / √2) (t + k * (π / 2)) (t - k * (π / 2)) := by
  have hg : Int.gcd 2 2 = 2 := by decide
  unfold torusCurve
  rw [hg]
  congr 1
  · norm_num
    ring
  · norm_num
    ring

theorem cos_pi_div_four_eq : cos (π / 4) = 1 / √2 := by
  rw [cos_pi_div_four, div_eq_div_iff (by norm_num) (by positivity)]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem sin_pi_div_four_eq : sin (π / 4) = 1 / √2 := by
  rw [sin_pi_div_four, div_eq_div_iff (by norm_num) (by positivity)]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- At `u = 1` the first curve of the family is the first component of `T(2, 2)`. -/
theorem family_one_zero (t : ℝ) : family 1 0 t = torusCurve 2 2 0 t := by
  rw [family_zero_apply, torusCurve_two_two, one_mul, cos_pi_div_four_eq, sin_pi_div_four_eq]
  simp

/-- At `u = 1` the second curve of the family is the second component of `T(2, 2)`. -/
theorem family_one_one (t : ℝ) : family 1 1 t = torusCurve 2 2 1 t := by
  rw [family_one_apply, torusCurve_two_two, one_mul, one_mul, cos_pi_div_four_eq,
    sin_pi_div_four_eq, euclidean_four_ext_iff]
  simp only [torusPoint.apply_zero, torusPoint.apply_one, torusPoint.apply_two,
    torusPoint.apply_three, Nat.cast_one, one_mul]
  rw [cos_add_pi_div_two, sin_add_pi_div_two, cos_sub_pi_div_two, sin_sub_pi_div_two]
  exact ⟨by ring, by ring, trivial, trivial⟩

/-- **The torus link `T(2, 2)` is the Hopf link.**  The link of the two coordinate circles of
`S³ ⊂ ℂ²` is isotopic to the torus link `T(2, 2)`, with the labels and the orientations of the
components. -/
theorem coordinateHopf_isotopic_torusLink : coordinateHopf.IsotopicB (torusLink 2 2) := by
  refine Link.isotopic_of_sphereCurveFamily _ _ family contDiff_family ?_ ?_ ?_ ?_ ?_ ?_
  · intro u _ i t
    exact family_mem_sphere u i t
  · intro u _ i
    exact family_periodic u i
  · intro u hu i t
    exact deriv_family_ne_zero hu i t
  · intro u hu i j s t h
    exact family_injective hu h
  · intro i t
    rfl
  · intro i t
    fin_cases i
    · exact family_one_zero t
    · exact family_one_one t

end TorusHopf

end Knot
