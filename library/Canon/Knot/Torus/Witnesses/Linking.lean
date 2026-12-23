/-
The linking number of the two components of the torus link `T(2, 2)`.
-/
import Canon.Knot.Torus.Witnesses.Hopf
import Canon.Lemmas.Knot.SphereLinkingNumber

/-!
# The torus link `T(2, 2)` is the positive Hopf link

The two components of the torus link `T(2, 2)` have linking number `+1`.  The proof goes through
the link of the two coordinate circles of `S³ ⊂ ℂ²`, which is isotopic to `T(2, 2)`
(`Knot.TorusHopf.coordinateHopf_isotopic_torusLink`): the curves
`t ↦ (cos φ e^{it}, sin φ e^{it})`, for `φ` from `π/4` to `π/2`, move the parallel
`t ↦ (e^{it}, e^{it}) / √2` of the circle `t ↦ (e^{it}, 0)` onto the circle `t ↦ (0, e^{it})`
without meeting the first circle, and the circle with its parallel has linking number `1`.

* `Knot.TorusHopf.sphereLinkingNumber_coordinateHopf`: the coordinate circles have linking
  number `1`.
* `Knot.TorusHopf.sphereLinkingNumber_torusLink_two_two`: the components of `T(2, 2)` have linking
  number `1`.
* `Knot.TorusHopf.sphereLinkingNumber_windingLink`: the great circle `t ↦ (e^{it}, 0)` and the
  torus knot `T(k, 1)` have linking number `k`.
-/

open Real
open scoped Manifold ContDiff

noncomputable section

namespace Knot

namespace TorusHopf

/-- The circle `t ↦ (e^{it}, 0)` together with the circle `t ↦ (cos φ e^{it}, sin φ e^{it})` for
`φ = (1 + u) π / 4`. -/
def parallelFamily (u : ℝ) (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  if i = 0 then torusPoint 1 0 (((1 : ℤ) : ℝ) * t + 0) (((0 : ℤ) : ℝ) * t + 0)
  else torusPoint (cos ((1 + u) * (π / 4))) (sin ((1 + u) * (π / 4)))
    (((1 : ℤ) : ℝ) * t + 0) (((1 : ℤ) : ℝ) * t + 0)

/-- For `u` in `[0, 1]` the angle `(1 + u) π / 4` has positive sine. -/
theorem sin_pos_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 < sin ((1 + u) * (π / 4)) := by
  apply sin_pos_of_pos_of_lt_pi
  · nlinarith [hu.1, pi_pos]
  · nlinarith [hu.2, pi_pos]

theorem contDiff_parallelFamily (i : Fin 2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => parallelFamily p.1 i p.2 := by
  fin_cases i
  · exact torusPoint.contDiff contDiff_const contDiff_const (by fun_prop) (by fun_prop)
  · exact torusPoint.contDiff (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

theorem contDiff_parallelFamily_curve (u : ℝ) (i : Fin 2) : ContDiff ℝ ∞ (parallelFamily u i) := by
  fin_cases i
  · exact torusPoint.contDiff contDiff_const contDiff_const (by fun_prop) (by fun_prop)
  · exact torusPoint.contDiff contDiff_const contDiff_const (by fun_prop) (by fun_prop)

theorem parallelFamily_mem_sphere (u : ℝ) (i : Fin 2) (t : ℝ) :
    parallelFamily u i t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  fin_cases i
  · exact torusPoint.mem_sphere _ _ (by norm_num)
  · exact torusPoint.mem_sphere _ _ (cos_sq_add_sin_sq _)

theorem parallelFamily_periodic (u : ℝ) (i : Fin 2) :
    Function.Periodic (parallelFamily u i) (2 * π) := by
  fin_cases i
  · exact torusPoint.periodic_affine _ _ 1 0 0 0
  · exact torusPoint.periodic_affine _ _ 1 1 0 0

theorem deriv_parallelFamily_ne_zero {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (i : Fin 2) (t : ℝ) :
    deriv (parallelFamily u i) t ≠ 0 := by
  have hf : ∀ a : ℤ, HasDerivAt (fun s : ℝ => (a : ℝ) * s + 0) (a : ℝ) t := fun a => by
    simpa using ((hasDerivAt_id t).const_mul (a : ℝ)).add_const 0
  fin_cases i
  · exact torusPoint.deriv_ne_zero (hf 1) (hf 0) (Or.inl (by norm_num))
  · refine torusPoint.deriv_ne_zero (hf 1) (hf 1) (Or.inr ?_)
    simpa using (sin_pos_of_mem_Icc hu).ne'

theorem parallelFamily_injective {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) {i j : Fin 2} {s t : ℝ}
    (h : parallelFamily u i s = parallelFamily u j t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  have hs := (sin_pos_of_mem_Icc hu).ne'
  have key : ∀ a b : ℝ, torusPoint 1 0 (((1 : ℤ) : ℝ) * a + 0) (((0 : ℤ) : ℝ) * a + 0)
      ≠ torusPoint (cos ((1 + u) * (π / 4))) (sin ((1 + u) * (π / 4)))
        (((1 : ℤ) : ℝ) * b + 0) (((1 : ℤ) : ℝ) * b + 0) := by
    intro a b hab
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 2) hab
    have h3 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) hab
    simp only [torusPoint.apply_two, torusPoint.apply_three, zero_mul] at h2 h3
    have hc := (mul_eq_zero.1 h2.symm).resolve_left hs
    have hsn := (mul_eq_zero.1 h3.symm).resolve_left hs
    have := cos_sq_add_sin_sq (((1 : ℤ) : ℝ) * b + 0)
    rw [hc, hsn] at this
    norm_num at this
  fin_cases i <;> fin_cases j
  · obtain ⟨k, hk⟩ := (torusPoint.eq_iff.1 h).1.resolve_left one_ne_zero
    exact ⟨rfl, k, by rw [← hk]; push_cast; ring⟩
  · exact absurd h (key s t)
  · exact absurd h.symm (key t s)
  · obtain ⟨k, hk⟩ := (torusPoint.eq_iff.1 h).2.resolve_left hs
    exact ⟨rfl, k, by rw [← hk]; push_cast; ring⟩

/-- The circle `t ↦ (e^{it}, 0)` with its parallel `t ↦ (e^{it}, e^{it}) / √2`. -/
def parallelHopf : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 :=
  Link.ofSphereCurve (parallelFamily 0) (contDiff_parallelFamily_curve 0)
    (parallelFamily_mem_sphere 0) (parallelFamily_periodic 0)
    (deriv_parallelFamily_ne_zero ⟨le_rfl, zero_le_one⟩)
    (fun _ _ _ _ h => parallelFamily_injective ⟨le_rfl, zero_le_one⟩ h)

/-- The circle `t ↦ (e^{it}, 0)` with its parallel is isotopic to the link of the two coordinate
circles. -/
theorem parallelHopf_isotopic_coordinateHopf : parallelHopf.IsotopicB coordinateHopf := by
  refine Link.isotopic_of_sphereCurveFamily _ _ parallelFamily contDiff_parallelFamily ?_ ?_ ?_ ?_
    ?_ ?_
  · intro u _ i t
    exact parallelFamily_mem_sphere u i t
  · intro u _ i
    exact parallelFamily_periodic u i
  · intro u hu i t
    exact deriv_parallelFamily_ne_zero hu i t
  · intro u hu i j s t h
    exact parallelFamily_injective hu h
  · intro i t
    rfl
  · intro i t
    fin_cases i
    · show parallelFamily 1 0 t = (coordinateHopf 0 t : EuclideanSpace ℝ (Fin 4))
      rw [coordinateHopf_zero]
      simp [parallelFamily, torusPoint]
    · show parallelFamily 1 1 t = (coordinateHopf 1 t : EuclideanSpace ℝ (Fin 4))
      rw [coordinateHopf_one]
      have e : (1 + 1 : ℝ) * (π / 4) = π / 2 := by ring
      simp [parallelFamily, torusPoint, e]

/-- The two coordinate circles `t ↦ (e^{it}, 0)` and `t ↦ (0, e^{it})` of `S³ ⊂ ℂ²` have linking
number `1`. -/
theorem sphereLinkingNumber_coordinateHopf : coordinateHopf.sphereLinkingNumber 0 1 = 1 := by
  rw [← parallelHopf_isotopic_coordinateHopf.sphereLinkingNumber_eq]
  have h4 : cos (π / 4) = (√2)⁻¹ := by rw [cos_pi_div_four_eq, one_div]
  have h4' : sin (π / 4) = (√2)⁻¹ := by rw [sin_pi_div_four_eq, one_div]
  refine Link.sphereLinkingNumber_greatCircle_parallel 1 parallelHopf ?_ ?_
  · intro t
    show parallelFamily 0 0 t = _
    simp [parallelFamily, torusPoint]
  · intro t
    show parallelFamily 0 1 t = _
    rw [euclidean_four_ext_iff]
    simp [parallelFamily, torusPoint, h4, h4']

/-- The two components of the torus link `T(2, 2)` have linking number `1`: it is the positive
Hopf link. -/
theorem sphereLinkingNumber_torusLink_two_two :
    (torusLink 2 2).sphereLinkingNumber ⟨0, by decide⟩ ⟨1, by decide⟩ = 1 := by
  rw [← sphereLinkingNumber_coordinateHopf]
  exact (coordinateHopf_isotopic_torusLink.sphereLinkingNumber_eq 0 1).symm

/-! ### The torus knot `T(k, 1)` and the circle it winds around -/

/-- The great circle `t ↦ (e^{it}, 0)` together with the curve `t ↦ (e^{it}, e^{ikt}) / √2`. -/
def windingFamily (k : ℤ) (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  if i = 0 then torusPoint 1 0 (((1 : ℤ) : ℝ) * t + 0) (((0 : ℤ) : ℝ) * t + 0)
  else torusPoint (1 / √2) (1 / √2) (((1 : ℤ) : ℝ) * t + 0) (((k : ℤ) : ℝ) * t + 0)

theorem contDiff_windingFamily (k : ℤ) (i : Fin 2) : ContDiff ℝ ∞ (windingFamily k i) := by
  fin_cases i
  · exact torusPoint.contDiff contDiff_const contDiff_const (by fun_prop) (by fun_prop)
  · exact torusPoint.contDiff contDiff_const contDiff_const (by fun_prop) (by fun_prop)

theorem windingFamily_mem_sphere (k : ℤ) (i : Fin 2) (t : ℝ) :
    windingFamily k i t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  fin_cases i
  · exact torusPoint.mem_sphere _ _ (by norm_num)
  · exact torusPoint.mem_sphere _ _ (by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num)

theorem windingFamily_periodic (k : ℤ) (i : Fin 2) :
    Function.Periodic (windingFamily k i) (2 * π) := by
  fin_cases i
  · exact torusPoint.periodic_affine _ _ 1 0 0 0
  · exact torusPoint.periodic_affine _ _ 1 k 0 0

theorem deriv_windingFamily_ne_zero (k : ℤ) (i : Fin 2) (t : ℝ) :
    deriv (windingFamily k i) t ≠ 0 := by
  have hf : ∀ a : ℤ, HasDerivAt (fun s : ℝ => (a : ℝ) * s + 0) (a : ℝ) t := fun a => by
    simpa using ((hasDerivAt_id t).const_mul (a : ℝ)).add_const 0
  fin_cases i
  · exact torusPoint.deriv_ne_zero (hf 1) (hf 0) (Or.inl (by norm_num))
  · exact torusPoint.deriv_ne_zero (hf 1) (hf k) (Or.inl (by simp))

theorem windingFamily_injective (k : ℤ) {i j : Fin 2} {s t : ℝ}
    (h : windingFamily k i s = windingFamily k j t) :
    i = j ∧ ∃ m : ℤ, s - t = m * (2 * π) := by
  have hs : (1 / √2 : ℝ) ≠ 0 := by positivity
  have key : ∀ a b : ℝ, torusPoint 1 0 (((1 : ℤ) : ℝ) * a + 0) (((0 : ℤ) : ℝ) * a + 0)
      ≠ torusPoint (1 / √2) (1 / √2) (((1 : ℤ) : ℝ) * b + 0) (((k : ℤ) : ℝ) * b + 0) := by
    intro a b hab
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 2) hab
    have h3 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) hab
    simp only [torusPoint.apply_two, torusPoint.apply_three, zero_mul] at h2 h3
    have hc := (mul_eq_zero.1 h2.symm).resolve_left hs
    have hsn := (mul_eq_zero.1 h3.symm).resolve_left hs
    have := cos_sq_add_sin_sq (((k : ℤ) : ℝ) * b + 0)
    rw [hc, hsn] at this
    norm_num at this
  fin_cases i <;> fin_cases j
  · obtain ⟨m, hm⟩ := (torusPoint.eq_iff.1 h).1.resolve_left one_ne_zero
    exact ⟨rfl, m, by rw [← hm]; push_cast; ring⟩
  · exact absurd h (key s t)
  · exact absurd h.symm (key t s)
  · obtain ⟨m, hm⟩ := (torusPoint.eq_iff.1 h).1.resolve_left hs
    exact ⟨rfl, m, by rw [← hm]; push_cast; ring⟩

/-- The link formed by the great circle `t ↦ (e^{it}, 0)` and the torus knot `T(k, 1)`, the curve
`t ↦ (e^{it}, e^{ikt}) / √2`. -/
def windingLink (k : ℤ) : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 :=
  Link.ofSphereCurve (windingFamily k) (contDiff_windingFamily k) (windingFamily_mem_sphere k)
    (windingFamily_periodic k) (deriv_windingFamily_ne_zero k)
    (fun _ _ _ _ h => windingFamily_injective k h)

/-- The first component of `windingLink k` is the great circle `t ↦ (e^{it}, 0)`. -/
theorem windingLink_zero (k : ℤ) (t : ℝ) :
    (windingLink k 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[cos t, sin t, 0, 0] := by
  show windingFamily k 0 t = _
  simp [windingFamily, torusPoint]

/-- The second component of `windingLink k` is the torus knot `T(k, 1)`. -/
theorem windingLink_component_one (k : ℤ) (h : Int.gcd k 1 = 1) :
    (windingLink k).component 1 = torusKnot k 1 h := by
  refine Link.ext fun i t => Subtype.ext ?_
  obtain rfl : i = 0 := Subsingleton.elim _ _
  show windingFamily k 1 t = torusCurve k 1 0 t
  simp [windingFamily, torusCurve, h]

/-- The great circle `t ↦ (e^{it}, 0)` and the torus knot `T(k, 1)` have linking number `k`. -/
theorem sphereLinkingNumber_windingLink (k : ℤ) :
    (windingLink k).sphereLinkingNumber 0 1 = k := by
  refine Link.sphereLinkingNumber_greatCircle_parallel k (windingLink k) (windingLink_zero k) ?_
  intro t
  show windingFamily k 1 t = _
  rw [euclidean_four_ext_iff]
  simp [windingFamily, torusPoint]

end TorusHopf

end Knot
