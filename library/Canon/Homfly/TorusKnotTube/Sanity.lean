/-
Tests of the tubes around torus knots.
-/
import Canon.Homfly.TorusKnotTube
import Canon.Lemmas.Homfly.Satellite.TorusTubeMeridional
import Canon.Lemmas.Homfly.Satellite.TorusTubeValue

/-!
# Tests of `Homfly.Annulus.IsTorusKnotTube`

Examples for every coprime `m ≥ 1` and `n`, maps and parameters without tubes, the points at
which a tube starts and passes the quarter turn, and the side of the framing all along the knot.
-/

noncomputable section

namespace Homfly.Annulus.TorusKnotTubeSanity

open Set
open Braid.ClosedBraid (cyl)

/-- The torus `T(1, n)`, for every `n`, has a tube; among them the full twist `T(1, 1)`. -/
theorem exists_one : ∀ n : ℤ, ∃ E, IsTorusKnotTube 1 n E := by
  intro n
  obtain ⟨E, hE, hcore⟩ := exists_embedding_meridional n one_ne_zero
  refine ⟨E, hE, fun t => ?_⟩
  obtain ⟨h1, e, b, he, h2⟩ := hcore t
  have hfun : (fun u : ℝ => torusPoint ((1 : ℕ) * u) (n * u)) = torusCurve n := by
    funext u
    simp [torusPoint, torusCurve]
  refine ⟨by simpa [torusPoint, torusCurve] using h1, e, b, he, ?_⟩
  rw [h2, hfun, Nat.cast_one, one_mul, one_smul,
    show deriv (torusPoint t) (n * t) = torusTangent n t from deriv_cyl_torus t _]

/-- The identity is no tube of a torus knot: the knot does not run on the core. -/
theorem not_id : ∀ (m : ℕ) (n : ℤ),
    ¬ IsTorusKnotTube m n (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) := by
  intro m n h
  have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) (h.2 0).1
  simp [torusPoint, cyl] at this

/-- Every tube starts on the top of the torus: `φ = 0` is the highest point of the meridian, from
which growing `φ` leads outwards. -/
theorem start_top : ∀ (m : ℕ) (n : ℤ) (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
    IsTorusKnotTube m n E → E (cyl (3 / 2, 0) 0) = !₂[3 / 2, 0, 1 / 4] := by
  intro m n E h
  rw [(h.2 0).1]
  simp [torusPoint, cyl]

/-- After a quarter of the core a tube of `T(2, 1)` is at half a turn along the core and a quarter
turn about it, on the outer side: at `(-7/4, 0, 0)`. -/
theorem quarter_two_one : ∀ E, IsTorusKnotTube 2 1 E →
    E (cyl (3 / 2, 0) (Real.pi / 2)) = !₂[-(7 / 4), 0, 0] := by
  intro E h
  have h2 : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
  rw [(h.2 (Real.pi / 2)).1]
  simp [torusPoint, cyl, h2]
  norm_num

/-- For `n = 1` a tube of `T(1, 1)` goes, after a quarter turn, over the outer side: right-handed
winding about the core. -/
theorem quarter_one_one : ∀ E, IsTorusKnotTube 1 1 E →
    E (cyl (3 / 2, 0) (Real.pi / 2)) = !₂[0, 7 / 4, 0] := by
  intro E h
  rw [(h.2 (Real.pi / 2)).1]
  simp [torusPoint, cyl]
  norm_num

/-- The tube of `T(1, 0)` carries the vertical direction at the starting point to the outward
horizontal side, that of the tangent of the torus at the top. -/
theorem framing_one_zero : ∀ E, IsTorusKnotTube 1 0 E →
    0 < fderiv ℝ E (cyl (3 / 2, 0) 0) vertical 0 ∧
      fderiv ℝ E (cyl (3 / 2, 0) 0) vertical 2 = 0 := by
  intro E h
  obtain ⟨-, e, b, he, hd⟩ := h.2 0
  have hf : (fun u : ℝ => torusPoint ((1 : ℕ) * u) ((0 : ℤ) * u)) = torusCurve 0 := by
    funext u
    simp [torusPoint, torusCurve]
  have hc : HasDerivAt (torusCurve 0) !₂[0, 3 / 2, 0] 0 := by
    refine hasDerivAt_of_coord fun i => ?_
    fin_cases i <;> simp [torusCurve, cyl]
    exacts [by simpa using (Real.hasDerivAt_cos 0).const_mul (3 / 2 : ℝ),
      by simpa using (Real.hasDerivAt_sin 0).const_mul (3 / 2 : ℝ), hasDerivAt_const _ _]
  rw [hd, hf, hc.deriv, show ∀ θ φ, deriv (torusPoint θ) φ = _ from deriv_cyl_torus]
  simp
  linarith

/-- A tube is injective on the thickened annulus and stays in it. -/
theorem embedding : ∀ m n E, IsTorusKnotTube m n E →
    InjOn E (thickening region) ∧ MapsTo E (thickening region) (thickening region) := by
  intro m n E h
  exact ⟨fun p hp q hq e => (h.1.eq_imp 0 0 p hp q hq e).2, h.1.mapsTo 0⟩

/-- All along the tube of `T(1, 0)` the vertical direction goes to the outward horizontal side. -/
theorem framing_one_zero_everywhere : ∀ E, IsTorusKnotTube 1 0 E → ∀ t : ℝ,
    0 < Real.cos t * fderiv ℝ E (cyl (3 / 2, 0) t) vertical 0 +
        Real.sin t * fderiv ℝ E (cyl (3 / 2, 0) t) vertical 1 ∧
      fderiv ℝ E (cyl (3 / 2, 0) t) vertical 2 = 0 := by
  intro E h t
  obtain ⟨-, e, b, he, hd⟩ := h.2 t
  have hf : (fun u : ℝ => torusPoint ((1 : ℕ) * u) ((0 : ℤ) * u)) = torusCurve 0 := by
    funext u
    simp [torusPoint, torusCurve]
  have hc : HasDerivAt (torusCurve 0)
      !₂[3 / 2 * -Real.sin t, 3 / 2 * Real.cos t, 0] t := by
    refine hasDerivAt_of_coord fun i => ?_
    fin_cases i <;> simp [torusCurve, cyl]
    exacts [by simpa using (Real.hasDerivAt_cos t).const_mul (3 / 2 : ℝ),
      by simpa using (Real.hasDerivAt_sin t).const_mul (3 / 2 : ℝ), hasDerivAt_const _ _]
  rw [hd, hf, hc.deriv, show ∀ θ φ, deriv (torusPoint θ) φ = _ from deriv_cyl_torus]
  simp
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- After a quarter turn of `T(1, 1)`, on the outer side, the vertical direction has no radial
part and goes downwards from the knot along the torus. -/
theorem framing_one_one : ∀ E, IsTorusKnotTube 1 1 E →
    fderiv ℝ E (cyl (3 / 2, 0) (Real.pi / 2)) vertical 1 = 0 ∧
      7 * fderiv ℝ E (cyl (3 / 2, 0) (Real.pi / 2)) vertical 2 <
        fderiv ℝ E (cyl (3 / 2, 0) (Real.pi / 2)) vertical 0 := by
  intro E h
  obtain ⟨-, e, b, he, hd⟩ := h.2 (Real.pi / 2)
  have hc : HasDerivAt (fun u : ℝ => torusPoint ((1 : ℕ) * u) ((1 : ℤ) * u))
      !₂[-(7 / 4), 0, -(1 / 4)] (Real.pi / 2) := by
    have hs := ((Real.hasDerivAt_sin (Real.pi / 2)).div_const 4).const_add (3 / 2 : ℝ)
    refine hasDerivAt_of_coord fun i => ?_
    fin_cases i <;> simp [torusPoint, cyl]
    · have h0 := hs.fun_mul (Real.hasDerivAt_cos (Real.pi / 2))
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two] at h0
      norm_num at h0
      exact h0
    · simpa using hs.fun_mul (Real.hasDerivAt_sin (Real.pi / 2))
    · simpa [neg_div] using (Real.hasDerivAt_cos (Real.pi / 2)).div_const 4
  rw [hd, hc.deriv, show ∀ θ φ, deriv (torusPoint θ) φ = _ from deriv_cyl_torus]
  simp
  linarith

/-- A curve that is run twice, `T(2, 0)`, has no tube. -/
theorem not_two_zero : ∀ E, ¬ IsTorusKnotTube 2 0 E := by
  intro E h
  have hp : ∀ t : ℝ, cyl (3 / 2, 0) t ∈ thickening region := fun t => by
    rw [mem_thickening_region_axisDist, axisDist_cyl (by norm_num)]
    norm_num
  have e : E (cyl (3 / 2, 0) 0) = E (cyl (3 / 2, 0) Real.pi) := by
    rw [(h.2 0).1, (h.2 Real.pi).1]
    simp [torusPoint, cyl]
  have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0)
    (h.1.eq_imp 0 0 _ (hp 0) _ (hp Real.pi) e).2
  simp [cyl] at this
  norm_num at this

/-- Every torus knot `T(m, n)`, with `m ≥ 1` and `n` coprime to it, has a tube. -/
theorem exists_coprime : ∀ (m : ℕ) (n : ℤ), 0 < m → IsCoprime (m : ℤ) n →
    ∃ E, IsTorusKnotTube m n E :=
  fun _ _ hm h => ⟨_, isTorusKnotTube_torusTube hm h⟩

/-- The right-handed trefoil `T(2, 3)` has a tube; it starts on the top and is, at a quarter of
the core, on the inner side, at `(-5/4, 0, 0)`. -/
theorem trefoil : ∃ E, IsTorusKnotTube 2 3 E ∧ E (cyl (3 / 2, 0) 0) = !₂[3 / 2, 0, 1 / 4] ∧
    E (cyl (3 / 2, 0) (Real.pi / 2)) = !₂[-(5 / 4), 0, 0] := by
  obtain ⟨E, h⟩ := exists_coprime 2 3 two_pos (Int.isCoprime_iff_gcd_eq_one.2 rfl)
  refine ⟨E, h, start_top 2 3 E h, ?_⟩
  have h2 : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
  have h3 : (3 : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi := by ring
  rw [(h.2 (Real.pi / 2)).1]
  simp [torusPoint, cyl, h2, h3, Real.sin_add, Real.cos_add]
  norm_num

/-- Handedness: along any tube of `T(2, 1)` the core goes to `x v⁻¹` times the closure of the one
positive crossing of two strands, and along one of `T(2, -1)` to `(x v⁻¹)⁻¹` times that of the
negative crossing. -/
theorem core_two : ∀ {R : Type} [CommRing R] (x v : Rˣ) (z : R) (n : ℤ), n = 1 ∨ n = -1 →
    ∀ E (h : IsTorusKnotTube 2 n E),
      ClosedSkein.pushMap h.1 x v z (fun _ => braidClosure x v z (1 : Braid.BraidGroup 1)) =
        (((x * v⁻¹) ^ n : Rˣ) : R) •
          braidClosure x v z ((Braid.BraidGroup.σ 0 : Braid.BraidGroup 2) ^ n) := by
  intro R _ x v z n hn E h
  rw [h.pushMap_braidClosure two_pos (by rcases hn with rfl | rfl <;> decide) h.1, map_one,
    mul_one, Nat.cast_one, mul_one, one_mul, Braid.torusBraid_two]
  exact congrArg _ (congrArg _ (mul_one _))

end Homfly.Annulus.TorusKnotTubeSanity

end
