/-
The pole degree of a field of the exterior of the great circle on the disc that spans it.
-/
import Canon.Lemmas.EulerStructure.ExteriorSpinor

/-!
# The degree of the fields of the exterior of the great circle

The disc `z₂ / |z₂| = 1` of the exterior of the standard tube of the great circle spans the
parallel of the circle.  A relative field read in the quaternion frame has a pole degree on it,
which depends on its homology class alone, and passing to the opposite changes `n` to `1 - n`.

## Main results

* `Manifold3.ChargeDetermined.exists_exterior_degree`: a relative field has a degree.
* `Manifold3.ChargeDetermined.exterior_degree_congr`: homologous fields have the same degree.
* `Manifold3.ChargeDetermined.exterior_degree_opposite`: the degree of the opposite.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Metric PoleDegree

noncomputable section

namespace Manifold3.ChargeDetermined

open Knot.SphereTube UnknotCharge IsChargeStructure

/-- A field on the disc `z₂ / |z₂| = 1` of the exterior, in the quaternion frame. -/
def exteriorDisc (u : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x)
    (ζ : ℂ) : ℝ × ℂ :=
  fieldCoord (exteriorPoint (1, ζ)) (u (exteriorPoint (1, ζ)))

variable {u v : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x}

/-- The radius in the disc coordinate of the collar torus at the height `s`. -/
def collarRadius (s : ℝ) : ℝ := Real.sqrt (2 / (1 + (1 + s / 2) ^ 2))

/-- The collar starts at the radius `1`. -/
theorem collarRadius_zero : collarRadius 0 = 1 := by norm_num [collarRadius]

/-- The radii of the collar lie in the unit interval. -/
theorem collarRadius_mem {s : ℝ} (hs : 0 ≤ s) : collarRadius s ∈ Icc (0 : ℝ) 1 := by
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 ?_⟩
  rw [div_le_one (by positivity)]
  nlinarith

/-- Every radius from that of the inner end of the collar to `1` is that of a torus of the
collar. -/
theorem exists_collarRadius_eq {r : ℝ} (h1 : collarRadius 1 ≤ r) (h2 : r ≤ 1) :
    ∃ s ∈ Icc (0 : ℝ) 1, collarRadius s = r := by
  have hr : 0 < r := lt_of_lt_of_le (Real.sqrt_pos.2 (by norm_num)) h1
  have hr2 : 8 / 13 ≤ r ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [Real.sq_sqrt (by norm_num)] at this
    norm_num at this ⊢
    linarith
  have hq1 : 1 ≤ 2 / r ^ 2 - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    nlinarith
  have hq2 : 2 / r ^ 2 - 1 ≤ 9 / 4 := by
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    nlinarith
  set ρ := Real.sqrt (2 / r ^ 2 - 1) with hρ
  have hρ1 : 1 ≤ ρ := Real.one_le_sqrt.2 hq1
  have hρ2 : ρ ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, hq2.trans (by norm_num)⟩
  refine ⟨2 * ρ - 2, ⟨by linarith, by linarith⟩, ?_⟩
  have he : 1 + (1 + (2 * ρ - 2) / 2) ^ 2 = 2 / r ^ 2 := by
    rw [show 1 + (2 * ρ - 2) / 2 = ρ by ring, hρ, Real.sq_sqrt (by linarith)]
    ring
  rw [collarRadius, he, div_div_eq_mul_div, mul_div_cancel_left₀ _ two_ne_zero,
    Real.sqrt_sq hr.le]

/-- The collar of the exterior in the coordinates of the parametrization. -/
theorem collar_eq_exteriorPoint (φ θ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    collar (tube 0) 0 1 (φ, θ, s) = exteriorPoint (Circle.exp θ, collarRadius s * rim φ) := by
  have hr := collarRadius_mem hs
  have hret : CircleLog.retract ((collarRadius s : ℂ) * rim φ) = collarRadius s * rim φ :=
    CircleLog.retract_of_mem (mem_closedBall_zero_iff.2 (by
      rw [norm_mul, norm_rim, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1]
      exact hr.2))
  refine Subtype.ext ?_
  rw [← UnknotSurgery.ofCoords_zCoord_wCoord ((collar (tube 0) 0 1 (φ, θ, s) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))]
  change UnknotSurgery.ofCoords (zCoord (tubeFun 0 _)) (wCoord (tubeFun 0 _)) =
    UnknotSurgery.ofCoords _ _
  rw [zCoord_tubeFun, wCoord_tubeFun, hret]
  set ρ := 1 + 1 * s / 2 with hρ
  have hρ0 : 0 ≤ ρ := by rw [hρ]; linarith
  have hn : ‖((ρ : ℝ) : ℂ) * Complex.exp (θ * Complex.I)‖ = ρ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hρ0]
  have hR : rho (φ, (ρ : ℂ) * Complex.exp (θ * Complex.I)) = Real.sqrt (1 + ρ ^ 2) := by
    unfold rho
    rw [hn]
  have hr' : collarRadius s = Real.sqrt 2 / Real.sqrt (1 + ρ ^ 2) := by
    rw [collarRadius, hρ, one_mul, Real.sqrt_div zero_le_two]
  congr 1
  · rw [hR, hr', rim]
    have : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 two_pos).ne'
    push_cast
    field_simp
  · rw [hR, norm_mul, norm_rim, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1]
    have hsq : 1 - collarRadius s ^ 2 / 2 = ρ ^ 2 / (1 + ρ ^ 2) := by
      rw [hr', div_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by positivity)]
      field_simp
      ring
    rw [hsq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hρ0, Circle.coe_exp]
    simp only [twist, Int.cast_zero, zero_mul, Complex.exp_zero, one_mul]
    push_cast
    ring

/-- The boundary torus in the coordinates of the parametrization. -/
theorem collar_zero (φ θ : ℝ) :
    collar (tube 0) 0 1 (φ, θ, 0) = exteriorPoint (Circle.exp θ, rim φ) := by
  rw [collar_eq_exteriorPoint φ θ le_rfl, collarRadius_zero, Complex.ofReal_one, one_mul]

/-- A vector of the collar chart is that of a field with constant profiles. -/
theorem mfderiv_collar_eq (p : ℝ × ℝ × ℝ) (hp : 0 ≤ p.2.2) (w : ℝ × ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (collar (tube 0) 0 1) p w =
      torusField (fun _ => w.1) (fun _ => w.2.2 / (2 + p.2.2)) (fun _ => w.2.1)
        (collar (tube 0) 0 1 p) := by
  rw [collar_eq_polar]
  dsimp only
  rw [torusField_polar _ _ _ 0 (by norm_num : (1 : ℝ) / 2 ≠ 0)]
  congr 1
  refine Prod.ext rfl (Prod.ext (by simp) ?_)
  have : (2 : ℝ) + p.2.2 ≠ 0 := by linarith
  simp only
  field_simp

/-- A field directed outside is not vertical on the boundary circle. -/
theorem exteriorDisc_snd_ne_zero {A : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : IsOutwardOn {collar (tube 0) 0 1} A u) (φ : ℝ) (hA : exteriorPoint (1, rim φ) ∈ A) :
    (exteriorDisc u (rim φ)).2 ≠ 0 := by
  have he : collar (tube 0) 0 1 (φ, 0, 0) = exteriorPoint (1, rim φ) := by
    rw [collar_zero, Circle.exp_zero]
  obtain ⟨w, hw, hneg⟩ := h.2 _ (mem_singleton _) (φ, 0, 0) rfl (by rwa [he])
  rw [mfderiv_collar_eq _ le_rfl] at hw
  rw [exteriorDisc, ← he, hw, fieldCoord_torusField, he]
  refine mul_ne_zero (fun h0 => ?_) (mul_ne_zero ?_ ?_)
  · have := congrArg Complex.re h0
    simp at this
    linarith
  · exact wCoord_ne_zero_of_mem (exteriorPoint_mem _)
  · rw [map_ne_zero, zCoord_exteriorPoint, CircleLog.retract_of_mem (rim_mem φ)]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (inv_pos.2 (Real.sqrt_pos.2 two_pos)).ne')
      (norm_ne_zero_iff.1 (by rw [norm_rim]; exact one_ne_zero))

/-- A relative field has continuous coordinates on the exterior. -/
theorem continuous_exteriorCoeff (h : IsRelativeOn {collar (tube 0) 0 1} (tube 0).exterior u) :
    Continuous fun p : Circle × ℂ => fieldCoord (exteriorPoint p) (u (exteriorPoint p)) := by
  rw [← continuousOn_univ]
  exact continuousOn_fieldCoord_comp (F := fun _ => u) continuous_exteriorPoint.continuousOn
    (h.1.comp continuous_exteriorPoint.continuousOn fun p _ => exteriorPoint_mem p)

/-- A relative field has non-zero coordinates on the exterior. -/
theorem exteriorCoeff_ne_zero (h : IsRelativeOn {collar (tube 0) 0 1} (tube 0).exterior u)
    (p : Circle × ℂ) : fieldCoord (exteriorPoint p) (u (exteriorPoint p)) ≠ 0 :=
  fun e => h.2.1 _ (exteriorPoint_mem p) (fieldCoord_eq_zero_iff.1 e)

/-- A relative field is continuous on the spanning disc. -/
theorem continuous_exteriorDisc (h : IsRelativeOn {collar (tube 0) 0 1} (tube 0).exterior u) :
    Continuous (exteriorDisc u) :=
  (continuous_exteriorCoeff h).comp (continuous_const.prodMk continuous_id)

/-- A relative field has a degree. -/
theorem exists_exterior_degree (h : IsRelativeOn {collar (tube 0) 0 1} (tube 0).exterior u) :
    ∃ n, HasPoleDegree (exteriorDisc u) n :=
  exists_hasPoleDegree (continuous_exteriorDisc h).continuousOn
    (fun _ _ => exteriorCoeff_ne_zero h _)
    fun φ => exteriorDisc_snd_ne_zero h.2 φ (exteriorPoint_mem _)

/-- Homologous fields have the same degree. -/
theorem exterior_degree_congr {n : ℤ}
    (h : HomologousOn {collar (tube 0) 0 1} (tube 0).exterior u v)
    (hu : HasPoleDegree (exteriorDisc u) n) : HasPoleDegree (exteriorDisc v) n := by
  set x := exteriorPoint (Circle.exp Real.pi, 0) with hx
  have hxE : x ∈ (tube 0).exterior := exteriorPoint_mem _
  obtain ⟨F, hF, hout, h01⟩ := h.2.2 x hxE
  have hA : ∀ ζ : ℂ, exteriorPoint (1, ζ) ∈ connectedComponentIn (tube 0).exterior x \ {x} := by
    refine fun ζ => ⟨isPreconnected_exterior.subset_connectedComponentIn hxE subset_rfl
      (exteriorPoint_mem _), fun e => ?_⟩
    have e' := congrArg (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (wCoord y).re)
      (mem_singleton_iff.1 e)
    simp only [hx, wCoord_exteriorPoint, Circle.coe_exp, Circle.coe_one, mul_one,
      Complex.ofReal_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_pi] at e'
    have h1 : ‖CircleLog.retract ζ‖ ≤ 1 := mem_closedBall_zero_iff.1 (CircleLog.retract_mem ζ)
    have h2 : 0 < Real.sqrt (1 - ‖CircleLog.retract ζ‖ ^ 2 / 2) :=
      Real.sqrt_pos.2 (by nlinarith [norm_nonneg (CircleLog.retract ζ)])
    nlinarith [Real.sqrt_nonneg (1 - ‖CircleLog.retract (0 : ℂ)‖ ^ 2 / 2)]
  refine hasPoleDegree_homotopy (F := fun p : ℝ × ℂ => exteriorDisc (F p.1) p.2) ?_ ?_
    (fun t ht φ => exteriorDisc_snd_ne_zero (hout t ht) φ (hA _)) ?_ ?_ hu
  · exact continuousOn_fieldCoord_comp (F := fun p : ℝ × ℂ => F p.1)
      (continuous_exteriorPoint.comp_continuousOn (continuousOn_const.prodMk continuousOn_snd))
      (hF.comp (continuousOn_fst.prodMk (continuous_exteriorPoint.comp_continuousOn
        (continuousOn_const.prodMk continuousOn_snd))) fun p hp => ⟨hp.1, hA _⟩)
  · exact fun p hp e => (hout p.1 hp.1).1 _ (hA p.2) (fieldCoord_eq_zero_iff.1 e)
  · intro ζ _
    simp only [exteriorDisc, (h01 _ (hA ζ)).1]
  · intro ζ _
    simp only [exteriorDisc, (h01 _ (hA ζ)).2]

/-- The second coordinate of a horizontal field turns `-1` times along the boundary circle of a
disc `r ≤ 1`. -/
theorem winds_horizontal {r b : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (hb : b ≠ 0) :
    Winds (fun φ => (b : ℂ) * (wCoord (exteriorPoint (1, (r : ℂ) * rim φ)) *
      conj (zCoord (exteriorPoint (1, (r : ℂ) * rim φ))))) (-1) := by
  have hret : ∀ φ, CircleLog.retract ((r : ℂ) * rim φ) = r * rim φ := fun φ =>
    CircleLog.retract_of_mem (mem_closedBall_zero_iff.2 (by
      rw [norm_mul, norm_rim, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact hr.2))
  set K : ℝ := b * Real.sqrt (1 - r ^ 2 / 2) * ((Real.sqrt 2)⁻¹ * r) with hK
  have hK0 : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (mul_ne_zero
    (mul_ne_zero hb (Real.sqrt_pos.2 (by nlinarith [hr.1, hr.2])).ne')
    (mul_ne_zero (inv_ne_zero (Real.sqrt_pos.2 two_pos).ne') hr.1.ne'))
  have h := (winds_of_ne_zero (g := fun _ => (K : ℂ)) continuousOn_const fun _ _ => hK0).mul
    winds_rim.conj
  rw [zero_add] at h
  convert h using 1
  funext φ
  rw [wCoord_exteriorPoint, zCoord_exteriorPoint]
  simp only [hret, map_mul, Complex.conj_ofReal, norm_mul, norm_rim, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hr.1.le, Circle.coe_one, hK]
  push_cast
  ring

/-- The degree does not change when the disc is shrunk to the inner end of the collar, if the
field does not point to the negative pole in the collar. -/
theorem degree_shrink (h : IsRelativeOn {collar (tube 0) 0 1} (tube 0).exterior u)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ φ,
      len (exteriorDisc u (collarRadius s * rim φ)) +
        (exteriorDisc u (collarRadius s * rim φ)).1 ≠ 0) {n : ℤ} :
    (HasPoleDegree (exteriorDisc u) n →
      HasPoleDegree (fun ζ => exteriorDisc u (collarRadius 1 * ζ)) n) ∧
    (HasPoleDegree (fun ζ => exteriorDisc u (collarRadius 1 * ζ)) n →
      HasPoleDegree (exteriorDisc u) n) := by
  set r₀ := collarRadius 1
  have hr0 : r₀ ≤ 1 := (collarRadius_mem zero_le_one).2
  have key : ∀ a b : ℝ, r₀ ≤ a → a ≤ 1 → r₀ ≤ b → b ≤ 1 → ∀ m : ℤ,
      HasPoleDegree (fun ζ => exteriorDisc u (a * ζ)) m →
      HasPoleDegree (fun ζ => exteriorDisc u (b * ζ)) m := by
    intro a b ha ha' hb' hb'' m hm
    refine hasPoleDegree_homotopy_of_not_south_rim
      (F := fun p : ℝ × ℂ => exteriorDisc u (((1 - p.1) * a + p.1 * b : ℝ) * p.2))
      ((continuous_exteriorDisc h).comp
        ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_snd)).continuousOn
      (fun _ _ => exteriorCoeff_ne_zero h _) (fun t ht φ => ?_) (fun ζ _ => by simp)
      (fun ζ _ => by simp) hm
    obtain ⟨s, hs, hse⟩ := exists_collarRadius_eq (r := (1 - t) * a + t * b)
      (by nlinarith [ht.1, ht.2]) (by nlinarith [ht.1, ht.2])
    dsimp only
    rw [← hse]
    exact hb s hs φ
  have e : (fun ζ : ℂ => exteriorDisc u (((1 : ℝ) : ℂ) * ζ)) = exteriorDisc u := by
    funext ζ
    rw [Complex.ofReal_one, one_mul]
  exact ⟨fun hn => key 1 r₀ hr0 le_rfl le_rfl hr0 n (by rw [e]; exact hn), fun hn => by
    have := key r₀ 1 le_rfl hr0 hr0 le_rfl n hn
    rwa [e] at this⟩

/-- **Passing to the opposite changes the degree `n` to `1 - n`.** -/
theorem exterior_degree_opposite
    (h : IsOppositeOn {collar (tube 0) 0 1} (tube 0).exterior u v)
    (hu : IsRelativeOn {collar (tube 0) 0 1} (tube 0).exterior u)
    (hv : IsRelativeOn {collar (tube 0) 0 1} (tube 0).exterior v) {n : ℤ}
    (hn : HasPoleDegree (exteriorDisc u) n) : HasPoleDegree (exteriorDisc v) (1 - n) := by
  have hcol : ∀ s ∈ Icc (0 : ℝ) 1, ∀ φ,
      exteriorDisc u (collarRadius s * rim φ) =
        (0, ((-(1 / (2 + s)) : ℝ) : ℂ) * (wCoord (exteriorPoint (1, collarRadius s * rim φ)) *
          conj (zCoord (exteriorPoint (1, collarRadius s * rim φ))))) ∧
      0 ≤ (exteriorDisc v (collarRadius s * rim φ)).1 := by
    intro s hs φ
    have he : collar (tube 0) 0 1 (φ, 0, s) = exteriorPoint (1, collarRadius s * rim φ) := by
      rw [collar_eq_exteriorPoint φ 0 hs.1, Circle.exp_zero]
    obtain ⟨h1, h2⟩ := h.1 _ (mem_singleton _) (φ, 0, s) hs
    rw [h1] at h2
    set d := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (collar (tube 0) 0 1) (φ, 0, s) with hd
    replace h2 := h2.trans ((congrArg₂ (· + ·) (d.map_smul _ _) (d.map_smul _ _)).symm.trans
      (d.map_add _ _).symm)
    rw [hd] at h1 h2
    replace h1 := h1.trans (mfderiv_collar_eq _ hs.1 _)
    replace h2 := h2.trans ((congrArg _ (show
      Real.cos (Real.pi * s) • ((0, 0, -1) : ℝ × ℝ × ℝ) +
        Real.sin (Real.pi * s) • ((1, 0, 0) : ℝ × ℝ × ℝ) =
          (Real.sin (Real.pi * s), 0, -Real.cos (Real.pi * s)) by simp)).trans
      (mfderiv_collar_eq _ hs.1 _))
    unfold exteriorDisc
    rw [← he, h1, h2, fieldCoord_torusField, fieldCoord_torusField, he]
    refine ⟨?_, ?_⟩
    · simp [neg_div]
    · simp only [sndSq_exteriorPoint, zero_mul, sub_zero]
      have h1 : ‖CircleLog.retract ((collarRadius s : ℂ) * rim φ)‖ ≤ 1 :=
        mem_closedBall_zero_iff.1 (CircleLog.retract_mem _)
      have := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hs.1)
        (mul_le_of_le_one_right Real.pi_pos.le hs.2)
      nlinarith [norm_nonneg (CircleLog.retract ((collarRadius s : ℂ) * rim φ))]
  set r₀ := collarRadius 1 with hr₀
  have hr : r₀ ∈ Ioc (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.2 (by norm_num), (collarRadius_mem zero_le_one).2⟩
  have h1 := ((degree_shrink hu fun s hs φ => not_south_of_snd_ne_zero (by
    rw [(hcol s hs φ).1]
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 ?_) (mul_ne_zero
      (wCoord_ne_zero_of_mem (exteriorPoint_mem _)) ?_)
    · have : 0 < 1 / (2 + s) := one_div_pos.2 (by linarith [hs.1])
      linarith
    · rw [map_ne_zero, zCoord_exteriorPoint, CircleLog.retract_of_mem (mem_closedBall_zero_iff.2
        (by rw [norm_mul, norm_rim, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (collarRadius_mem hs.1).1]; exact (collarRadius_mem hs.1).2))]
      refine mul_ne_zero (Complex.ofReal_ne_zero.2 (inv_pos.2 (Real.sqrt_pos.2 two_pos)).ne')
        (mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 ?_).ne')
          (norm_ne_zero_iff.1 (by rw [norm_rim]; exact one_ne_zero)))
      positivity)).1 hn)
  have h2 := hasPoleDegree_neg
    ((continuous_exteriorDisc hu).comp (continuous_const.mul continuous_id)).continuousOn
    (fun _ _ => exteriorCoeff_ne_zero hu _) h1
    (fun φ => by simp [(hcol 1 ⟨zero_le_one, le_rfl⟩ φ).1])
    (m := -1) (by
      have := winds_horizontal hr (b := -(1 / (2 + 1))) (by norm_num)
      convert this using 1
      funext φ
      simp [(hcol 1 ⟨zero_le_one, le_rfl⟩ φ).1, hr₀])
  have heq : ∀ ζ ∈ closedBall (0 : ℂ) 1,
      exteriorDisc v (r₀ * ζ) = -exteriorDisc u (r₀ * ζ) := by
    intro ζ hζ
    have hζ1 := mem_closedBall_zero_iff.1 hζ
    have hneg : v (exteriorPoint (1, r₀ * ζ)) = -u (exteriorPoint (1, r₀ * ζ)) := by
      by_cases hc : ∀ c ∈ ({collar (tube 0) 0 1} :
          Set (ℝ × ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)), ∀ p : ℝ × ℝ × ℝ,
          p.2.2 ∈ Icc (0 : ℝ) 1 → exteriorPoint (1, r₀ * ζ) ≠ c p
      · exact h.2 _ (exteriorPoint_mem _) hc
      · push Not at hc
        obtain ⟨c, hc', p, hp, hpe⟩ := hc
        rw [mem_singleton_iff] at hc'
        subst hc'
        have hq := congrArg (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => sndSq y)
          (hpe.trans (collar_eq_exteriorPoint p.1 p.2.1 hp.1))
        have hm : ‖(r₀ : ℂ) * ζ‖ = r₀ * ‖ζ‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
        have hm' : ‖(collarRadius p.2.2 : ℂ) * rim p.1‖ = collarRadius p.2.2 := by
          rw [norm_mul, norm_rim, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (collarRadius_mem hp.1).1]
        simp only [sndSq_exteriorPoint] at hq
        rw [CircleLog.retract_of_mem (mem_closedBall_zero_iff.2 (by
            rw [hm]; exact mul_le_one₀ hr.2 (norm_nonneg _) hζ1)),
          CircleLog.retract_of_mem (mem_closedBall_zero_iff.2 (by
            rw [hm']; exact (collarRadius_mem hp.1).2)), hm, hm'] at hq
        have hle : collarRadius p.2.2 ^ 2 ≤ r₀ ^ 2 := by
          rw [show collarRadius p.2.2 ^ 2 = (r₀ * ‖ζ‖) ^ 2 by linarith]
          exact pow_le_pow_left₀ (mul_nonneg hr.1.le (norm_nonneg _))
            (mul_le_of_le_one_right hr.1.le hζ1) 2
        rw [hr₀, collarRadius, collarRadius, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by norm_num), div_le_div_iff₀ (by positivity) (by norm_num)] at hle
        have h1' : p.2.2 = 1 := le_antisymm hp.2 (by nlinarith [hp.1])
        obtain ⟨-, hū⟩ := h.1 _ (mem_singleton _) p hp
        rw [hpe, hū, h1', mul_one, Real.cos_pi, Real.sin_pi, neg_one_smul, zero_smul, add_zero]
    unfold exteriorDisc
    rw [hneg, map_neg]
  obtain ⟨S, hS, hSx, hw⟩ := h2
  refine (degree_shrink hv fun s hs φ => ?_).2 ⟨S, hS, fun ζ hζ => ?_, ?_⟩
  · have := (hcol s hs φ).2
    have := len_pos (exteriorCoeff_ne_zero hv (1, (collarRadius s : ℂ) * rim φ))
    unfold exteriorDisc at *
    linarith
  · refine ⟨?_, (hSx ζ hζ).2⟩
    change IsSpinor (exteriorDisc v (r₀ * ζ)) _
    rw [heq ζ hζ]
    exact (hSx ζ hζ).1
  · convert hw using 1
    ring

end Manifold3.ChargeDetermined
