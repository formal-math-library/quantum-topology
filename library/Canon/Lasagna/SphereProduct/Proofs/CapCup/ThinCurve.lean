/-
The edge of a thin disc as a curve.
-/
import Canon.Lasagna.SphereProduct.Proofs.CapCup.ThinCircle

/-!
# The edge of a thin disc as a curve

The boundary of a thin disc in the band of a solid torus is the curve of the angles `bend` and the
distances `reach` from the middle line.

## Main results

* `StatementNotions.LikePair.IsThinCircle.mem_tangents_iff`: the directions of a thin circle.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Lasagna
open Lasagna.LevelSheet (Slice)

noncomputable section

namespace StatementNotions.LikePair

/-- The sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {s b : ℝ}

/-- The point of the unit circle over a point of the edge, in the chart of the thin disc. -/
def discEdge (s t : ℝ) : ℂ :=
  ⟨-(s * Real.cos t) / √(s ^ 2 + Real.sin t ^ 2),
    √(1 + s ^ 2) * Real.sin t / √(s ^ 2 + Real.sin t ^ 2)⟩

theorem sq_sqrt_add_sin (s t : ℝ) : √(s ^ 2 + Real.sin t ^ 2) ^ 2 = s ^ 2 + Real.sin t ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem sqrt_add_sin_pos (hs : 0 < s) (t : ℝ) : 0 < √(s ^ 2 + Real.sin t ^ 2) :=
  Real.sqrt_pos.2 (by positivity)

/-- The angle at a point of the edge. -/
theorem angle_discEdge (hs : 0 < s) (t : ℝ) :
    b + Real.pi + 2 * Real.arctan (s⁻¹ * (discEdge s t).re) = bend s b t := by
  have h := abs_lt.1 (abs_cos_div_lt_one hs t)
  have h₀ : 0 < √(1 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h₁ : √(1 - (Real.cos t / √(1 + s ^ 2)) ^ 2) =
      √(s ^ 2 + Real.sin t ^ 2) / √(1 + s ^ 2) := by
    rw [← Real.sqrt_div (by positivity), div_pow, sq_sqrt_one_add]
    congr 1
    field_simp
    linarith [Real.sin_sq_add_cos_sq t]
  have h₂ := sqrt_add_sin_pos hs t
  rw [bend, Real.arccos, Real.arcsin_eq_arctan h, h₁, show s⁻¹ * (discEdge s t).re =
    -(Real.cos t / √(1 + s ^ 2) / (√(s ^ 2 + Real.sin t ^ 2) / √(1 + s ^ 2))) by
      rw [discEdge]; field_simp, Real.arctan_neg]
  ring

/-- The distance from the middle at a point of the edge. -/
theorem div_discRoot_discEdge (hs : 0 < s) (hs1 : s < 1) (b t : ℝ) :
    (discEdge s t).im / discRoot s b (discEdge s t).re = reach s t := by
  have h₀ : 0 < √(1 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h₁ := sqrt_add_sin_pos hs t
  have h₂ : 0 < rate s (Real.sin t ^ 2) :=
    rate_pos hs hs1 (by nlinarith [sq_nonneg s, sq_nonneg (Real.sin t)])
  have h₃ := Real.sqrt_pos.2 h₂
  have h₄ : discRoot s b (discEdge s t).re =
      √(1 + s ^ 2) / √(s ^ 2 + Real.sin t ^ 2) / √(rate s (Real.sin t ^ 2)) := by
    rw [discRoot, angle_discEdge hs, gap_bend hs, ← Real.sqrt_sq (show 0 ≤ √(1 + s ^ 2) /
      √(s ^ 2 + Real.sin t ^ 2) / √(rate s (Real.sin t ^ 2)) by positivity)]
    congr 1
    rw [div_pow, div_pow, Real.sq_sqrt h₂.le, sq_sqrt_one_add, discEdge]
    congr 1
    field_simp
    rw [sq_sqrt_add_sin]
    linarith [Real.sin_sq_add_cos_sq t]
  rw [h₄, discEdge, reach]
  field_simp

/-- The edge is on the unit circle. -/
theorem norm_discEdge (hs : 0 < s) (t : ℝ) : ‖discEdge s t‖ ^ 2 - 1 = 0 := by
  have h₁ := sqrt_add_sin_pos hs t
  rw [Complex.sq_norm, Complex.normSq_apply, discEdge]
  field_simp
  rw [sq_sqrt_add_sin, sq_sqrt_one_add]
  linear_combination s ^ 2 * Real.sin_sq_add_cos_sq t

/-- The edge has all points of the unit circle. -/
theorem exists_discEdge_eq (hs : 0 < s) {w : ℂ} (hw : ‖w‖ ^ 2 - 1 = 0) : ∃ t, discEdge s t = w := by
  have h₀ : 0 < √(1 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [Complex.sq_norm, Complex.normSq_apply] at hw
  set z : ℂ := ⟨-(w.re / s), w.im / √(1 + s ^ 2)⟩ with hz
  have hz2 : s ^ 2 * ‖z‖ ^ 2 + z.im ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hz]
    field_simp
    rw [sq_sqrt_one_add]
    linear_combination (1 + s ^ 2) * hw
  have hz0 : z ≠ 0 := by
    rintro h
    rw [h] at hz2
    simp at hz2
  have hn := norm_pos_iff.2 hz0
  have hN : √(s ^ 2 + Real.sin z.arg ^ 2) = ‖z‖⁻¹ := by
    rw [← Real.sqrt_sq (inv_nonneg.2 hn.le), Complex.sin_arg]
    congr 1
    field_simp
    linarith
  refine ⟨z.arg, ?_⟩
  rw [discEdge, hN, Complex.sin_arg, Complex.cos_arg hz0]
  refine Complex.ext ?_ ?_
  · show -(s * (-(w.re / s) / ‖z‖)) / ‖z‖⁻¹ = w.re
    field_simp
  · show √(1 + s ^ 2) * (w.im / √(1 + s ^ 2) / ‖z‖) / ‖z‖⁻¹ = w.im
    field_simp

/-- The edge runs clockwise. -/
theorem exists_hasDerivAt_discEdge (hs : 0 < s) (t : ℝ) : ∃ u : ℂ, HasDerivAt (discEdge s) u t ∧
    (discEdge s t).re * u.re + (discEdge s t).im * u.im = 0 ∧
      0 < (discEdge s t).im * u.re - (discEdge s t).re * u.im := by
  set N := √(s ^ 2 + Real.sin t ^ 2) with hN
  have hN0 : 0 < N := sqrt_add_sin_pos hs t
  have hN2 : N ^ 2 = s ^ 2 + Real.sin t ^ 2 := sq_sqrt_add_sin s t
  have h₀ : 0 < √(1 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h₁ : HasDerivAt (fun t => s ^ 2 + Real.sin t ^ 2) (2 * Real.sin t * Real.cos t) t :=
    (((Real.hasDerivAt_sin t).pow 2).const_add (s ^ 2)).congr_deriv (by ring)
  have hd := h₁.sqrt (by positivity)
  rw [← hN] at hd
  have hx : HasDerivAt (fun t => -(s * Real.cos t) / √(s ^ 2 + Real.sin t ^ 2))
      (s * (1 + s ^ 2) * Real.sin t / N ^ 3) t :=
    (((Real.hasDerivAt_cos t).const_mul s).fun_neg.div hd hN0.ne').congr_deriv (by
      rw [← hN]
      field_simp
      rw [hN2]
      linear_combination Real.sin t * Real.sin_sq_add_cos_sq t)
  have hy : HasDerivAt (fun t => √(1 + s ^ 2) * Real.sin t / √(s ^ 2 + Real.sin t ^ 2))
      (√(1 + s ^ 2) * s ^ 2 * Real.cos t / N ^ 3) t :=
    (((Real.hasDerivAt_sin t).const_mul √(1 + s ^ 2)).div hd hN0.ne').congr_deriv (by
      rw [← hN]
      field_simp
      rw [hN2]
      ring)
  refine ⟨⟨_, _⟩, (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t
    (hx.prodMk hy), ?_, ?_⟩
  · simp only [discEdge, ← hN]
    field_simp
    rw [sq_sqrt_one_add]
    ring
  · have e : √(1 + s ^ 2) * Real.sin t / N * (s * (1 + s ^ 2) * Real.sin t / N ^ 3) -
        -(s * Real.cos t) / N * (√(1 + s ^ 2) * s ^ 2 * Real.cos t / N ^ 3) =
        s * √(1 + s ^ 2) / N ^ 2 := by
      field_simp
      rw [hN2]
      linear_combination s ^ 2 * Real.sin_sq_add_cos_sq t
    simp only [discEdge, ← hN]
    rw [e]
    positivity

variable {m : ℕ} {L : Knot.Link (𝓡 3) S3 m} {T : Knot.Tube L} {j : Fin m} {c r : ℝ}
  {R Z : SphereLink}

/-- The edge in the chart of the thin disc. -/
theorem discChart_discEdge (hs : 0 < s) (hs1 : s < 1) (t : ℝ) :
    discChart T j s b c r (discEdge s t, 0) = T j (bend s b t, (c + r * reach s t : ℝ)) := by
  rw [← div_discRoot_discEdge hs hs1 b, ← angle_discEdge hs]
  show T j (_, ⟨c + r / discRoot s b (discEdge s t).re * (discEdge s t).im, 0⟩) = T j (_, ⟨_, _⟩)
  rw [div_mul_eq_mul_div, mul_div_assoc]
  rfl

/-- **The directions of a thin circle** are those of `R` and of the edge of the thin disc. -/
theorem IsThinCircle.mem_tangents_iff (h : IsThinCircle T j s b c r R Z) (hs : 0 < s) (hs1 : s < 1)
    (hR : ∀ p, T j p ∉ R.carrier) (v : TangentBundle (𝓡 3) S3) :
    v ∈ Z.tangents ↔ v ∈ R.tangents ∨ ∃ t a : ℝ, 0 < a ∧
      v = ⟨T j (bend s b t, (c + r * reach s t : ℝ)), a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
        (fun t => T j (bend s b t, (c + r * reach s t : ℝ))) t (1 : ℝ)⟩ := by
  have hcurve : (fun t => T j (bend s b t, (c + r * reach s t : ℝ))) =
      discChart T j s b c r ∘ fun t => (discEdge s t, (0 : ℝ)) :=
    funext fun t => (discChart_discEdge hs hs1 t).symm
  have hvel : ∀ t, ∃ u : ℂ, fderiv ℝ (fun w : ℂ => ‖w‖ ^ 2 - 1) (discEdge s t) u = 0 ∧
      0 < fderiv ℝ (fun w : ℂ => ‖w‖ ^ 2 - 1) (discEdge s t) (Complex.I * u) ∧ ∀ a : ℝ,
        (⟨T j (bend s b t, (c + r * reach s t : ℝ)), a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
          (fun t => T j (bend s b t, (c + r * reach s t : ℝ))) t (1 : ℝ)⟩ :
            TangentBundle (𝓡 3) S3) = tangentMap 𝓘(ℝ, Slice) (𝓡 3) (discChart T j s b c r)
              (⟨(discEdge s t, (0 : ℝ)), (a • u, (0 : ℝ))⟩ : TangentBundle 𝓘(ℝ, Slice) Slice) :=
    fun t => by
    obtain ⟨u, hu, h₁, h₂⟩ := exists_hasDerivAt_discEdge hs t
    refine ⟨u, ?_, ?_, fun a => ?_⟩
    · rw [SphereLink.fderiv_circle, h₁, mul_zero]
    · rw [SphereLink.fderiv_circle]
      simp
      linarith
    · have hpair := hu.prodMk (hasDerivAt_const t (0 : ℝ))
      have hd := mfderiv_comp_apply t (((contMDiff_discChart T j (b := b) (c := c) (r := r) hs
        hs1).mdifferentiable (by simp)) (discEdge s t, (0 : ℝ)))
        hpair.differentiableAt.mdifferentiableAt (1 : ℝ)
      rw [← hcurve, mfderiv_eq_fderiv] at hd
      have hd' : fderiv ℝ (fun t => (discEdge s t, (0 : ℝ))) t 1 = (u, 0) := by
        rw [fderiv_apply_one_eq_deriv, hpair.deriv]
      refine Bundle.TotalSpace.ext (discChart_discEdge hs hs1 t).symm (heq_of_eq ?_)
      refine ((congrArg (a • ·) (hd.trans (congrArg _ hd'))).trans
        ((mfderiv 𝓘(ℝ, Slice) (𝓡 3) (discChart T j s b c r) (discEdge s t, (0 : ℝ))).map_smul a
          ((u, 0) : Slice)).symm).trans (congrArg _ ?_)
      exact Prod.ext rfl (smul_zero a)
  constructor
  · intro hv
    by_cases hq : v.proj ∈ range (discChart T j s b c r)
    · obtain ⟨w, u, -, hw, hu, hpos, rfl⟩ :=
        (h.isPlanarLevel.mem_tangents v (by simpa using hq)).1 hv
      obtain ⟨t, rfl⟩ := exists_discEdge_eq hs hw
      obtain ⟨u', h₁, h₂, h₃⟩ := hvel t
      obtain ⟨a, ha, rfl⟩ := SphereLink.exists_pos_mul_eq h₁ h₂ hu hpos
      exact Or.inr ⟨t, a, ha, (h₃ a).symm⟩
    · exact Or.inl ((h.mem_iff v hq).1.1 hv)
  · rintro (hv | ⟨t, a, ha, rfl⟩)
    · exact (h.mem_iff v fun ⟨p, hp⟩ => hR _ ⟨v, hv, hp.symm⟩).1.2 hv
    · obtain ⟨u, h₁, h₂, h₃⟩ := hvel t
      rw [h₃]
      refine (h.isPlanarLevel.mem_tangents _ (mem_image_of_mem _ (mem_univ _))).2
        ⟨discEdge s t, a • u, mem_univ _, norm_discEdge hs t,
          by rw [map_smul, h₁, smul_zero], ?_, rfl⟩
      rw [mul_smul_comm, map_smul, smul_eq_mul]
      exact mul_pos ha h₂

end StatementNotions.LikePair

end
