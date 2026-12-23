/-
The standard tube around the boundary circle of a flat disc.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.Radius
import Canon.Bridge.Proofs.Kirby.DotTorus

/-!
# The standard tube of a dot

The plane is carried onto the disc of radius `ρ > ε` so that the unit disc goes onto the disc of
radius `ε`; over it the circle `{w = c}` of the sphere gets a tube whose solid torus is
`{x | ‖w - c‖ ≤ ε}`.

## Main definitions

* `Kirby.dotDisc`, `Kirby.dotPoint`.

## Main results

* `Kirby.exists_dotPoint_eq`, `Kirby.injective_fderiv_dotPoint`.
-/

open Set Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace Kirby

variable {ε ρ : ℝ} {c z : ℂ}

/-- A diffeomorphism of the plane onto the disc of radius `ρ` carrying the unit disc onto the disc
of radius `ε < ρ`. -/
def dotDisc (ε ρ : ℝ) (z : ℂ) : ℂ := columnDisc (ρ / √2) ((√((ρ / ε) ^ 2 - 1))⁻¹ • z)

/-- The parameter of the disc is positive. -/
theorem sq_div_sub_one_pos (hε : 0 < ε) (hρ : ε < ρ) : 0 < (ρ / ε) ^ 2 - 1 := by
  have : 1 < ρ / ε := (one_lt_div hε).2 hρ
  nlinarith

/-- The formula of the disc. -/
theorem dotDisc_eq (hε : 0 < ε) (hρ : ε < ρ) (z : ℂ) :
    dotDisc ε ρ z = (ρ / √((ρ / ε) ^ 2 - 1 + ‖z‖ ^ 2)) • z := by
  have hN := sq_div_sub_one_pos hε hρ
  rw [dotDisc, columnDisc]
  set N := (ρ / ε) ^ 2 - 1
  clear_value N
  have hs : 0 < √N := Real.sqrt_pos.2 hN
  rw [smul_smul, norm_smul, norm_inv, Real.norm_of_nonneg hs.le,
    show 1 + ((√N)⁻¹ * ‖z‖) ^ 2 = (N + ‖z‖ ^ 2) / N by
      rw [mul_pow, inv_pow, Real.sq_sqrt hN.le]; field_simp,
    Real.sqrt_div (by positivity)]
  congr 1
  have h2 : 0 < √(2 : ℝ) := Real.sqrt_pos.2 two_pos
  field_simp

/-- The norm of a point of the disc. -/
theorem norm_dotDisc (hε : 0 < ε) (hρ : ε < ρ) (z : ℂ) :
    ‖dotDisc ε ρ z‖ = ρ * ‖z‖ / √((ρ / ε) ^ 2 - 1 + ‖z‖ ^ 2) := by
  rw [dotDisc_eq hε hρ, norm_smul_of_nonneg (div_nonneg (hε.trans hρ).le (Real.sqrt_nonneg _)),
    div_mul_eq_mul_div]

/-- The plane goes into the disc of radius `ρ`. -/
theorem norm_dotDisc_lt (hε : 0 < ε) (hρ : ε < ρ) (z : ℂ) : ‖dotDisc ε ρ z‖ < ρ := by
  refine (norm_columnDisc_lt (div_pos (hε.trans hρ) (by positivity)) _).trans_eq ?_
  rw [div_mul_cancel₀]
  positivity

/-- The unit disc goes onto the disc of radius `ε`. -/
theorem norm_dotDisc_le_iff (hε : 0 < ε) (hρ : ε < ρ) (z : ℂ) :
    ‖dotDisc ε ρ z‖ ≤ ε ↔ ‖z‖ ≤ 1 := by
  have hρ0 : 0 < ρ := hε.trans hρ
  have hN := sq_div_sub_one_pos hε hρ
  have hne : (ρ / ε) ^ 2 * ε ^ 2 = ρ ^ 2 := by field_simp
  set N := (ρ / ε) ^ 2 - 1 with hNdef
  have hA : 0 < N + ‖z‖ ^ 2 := by positivity
  rw [norm_dotDisc hε hρ, div_le_iff₀ (Real.sqrt_pos.2 hA),
    ← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow, Real.sq_sqrt hA.le]
  have hd : 0 < ρ ^ 2 - ε ^ 2 := by nlinarith
  have key : ε ^ 2 * (N + ‖z‖ ^ 2) = ρ ^ 2 - ε ^ 2 + ε ^ 2 * ‖z‖ ^ 2 := by
    rw [hNdef]; linear_combination hne
  rw [key]
  constructor
  · intro h
    by_contra hz
    have h2 : (1 : ℝ) < ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    nlinarith [mul_pos hd (sub_pos.2 h2)]
  · intro h
    nlinarith [norm_nonneg z, mul_le_mul h h (norm_nonneg z) zero_le_one]

/-- The plane goes onto the disc of radius `ρ`. -/
theorem exists_dotDisc_eq (hε : 0 < ε) (hρ : ε < ρ) {v : ℂ} (hv : ‖v‖ < ρ) :
    ∃ z, dotDisc ε ρ z = v := by
  have hρ0 : 0 < ρ := hε.trans hρ
  have hN := sq_div_sub_one_pos hε hρ
  set N := (ρ / ε) ^ 2 - 1 with hNdef
  have hd : 0 < ρ ^ 2 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  have hs : 0 < √(ρ ^ 2 - ‖v‖ ^ 2) := Real.sqrt_pos.2 hd
  refine ⟨(√N / √(ρ ^ 2 - ‖v‖ ^ 2)) • v, ?_⟩
  rw [dotDisc_eq hε hρ, ← hNdef, norm_smul_of_nonneg (by positivity), smul_smul, mul_pow]
  clear_value N
  rw [div_pow,
    Real.sq_sqrt hN.le, Real.sq_sqrt hd.le,
    show N + N / (ρ ^ 2 - ‖v‖ ^ 2) * ‖v‖ ^ 2 = N * ρ ^ 2 / (ρ ^ 2 - ‖v‖ ^ 2) by field_simp; ring,
    Real.sqrt_div (by positivity), Real.sqrt_mul hN.le, Real.sqrt_sq hρ0.le]
  rw [show ρ / (√N * ρ / √(ρ ^ 2 - ‖v‖ ^ 2)) * (√N / √(ρ ^ 2 - ‖v‖ ^ 2)) = 1 by
    have : 0 < √N := Real.sqrt_pos.2 hN
    field_simp, one_smul]

/-- The disc is smooth. -/
theorem contDiff_dotDisc (ε ρ : ℝ) : ContDiff ℝ ∞ (dotDisc ε ρ) :=
  (contDiff_columnDisc _).comp (contDiff_id.const_smul _)

/-- The disc is injective. -/
theorem injective_dotDisc (hε : 0 < ε) (hρ : ε < ρ) : Injective (dotDisc ε ρ) :=
  fun _ _ e => smul_right_injective ℂ (inv_ne_zero (Real.sqrt_pos.2 (sq_div_sub_one_pos hε hρ)).ne')
    (injective_columnDisc (div_pos (hε.trans hρ) (by positivity)) e)

/-- The differential of the disc is injective. -/
theorem injective_fderiv_dotDisc (hε : 0 < ε) (hρ : ε < ρ) (z : ℂ) :
    Injective (fderiv ℝ (dotDisc ε ρ) z) := by
  have h := ((contDiff_columnDisc (ρ / √2)).differentiable (by simp)
    ((√((ρ / ε) ^ 2 - 1))⁻¹ • z)).hasFDerivAt.comp z
      (((√((ρ / ε) ^ 2 - 1))⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt
  intro u v e
  rw [(show HasFDerivAt (dotDisc ε ρ) _ z from h).fderiv] at e
  exact smul_right_injective ℂ (inv_ne_zero (Real.sqrt_pos.2 (sq_div_sub_one_pos hε hρ)).ne')
    (injective_fderiv_columnDisc (div_pos (hε.trans hρ) (by positivity)) _ e)

/-! ### The tube -/

/-- The tube around the circle `w = c` of the sphere. -/
def dotPoint (c : ℂ) (ε ρ : ℝ) (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  overDisc ((Circle.exp p.1 : ℂ), c + dotDisc ε ρ p.2)

/-- The second coordinate of a point of the tube. -/
theorem secondCoord_dotPoint (c : ℂ) (ε ρ : ℝ) (p : ℝ × ℂ) :
    secondCoord (dotPoint c ε ρ p) = c + dotDisc ε ρ p.2 :=
  secondCoord_overDisc _

/-- The discs of the tube lie over the open unit disc. -/
theorem norm_dot_lt (hε : 0 < ε) (hρ : ε < ρ) (hc : ‖c‖ + ρ < 1) (z : ℂ) :
    ‖c + dotDisc ε ρ z‖ < 1 :=
  (norm_add_le _ _).trans_lt (by linarith [norm_dotDisc_lt hε hρ z])

/-- The tube lies in the sphere. -/
theorem norm_dotPoint (hε : 0 < ε) (hρ : ε < ρ) (hc : ‖c‖ + ρ < 1) (p : ℝ × ℂ) :
    ‖dotPoint c ε ρ p‖ = 1 :=
  norm_overDisc_circle _ (norm_dot_lt hε hρ hc _).le

/-- The tube is smooth. -/
theorem contDiff_dotPoint (hε : 0 < ε) (hρ : ε < ρ) (hc : ‖c‖ + ρ < 1) :
    ContDiff ℝ ∞ (dotPoint c ε ρ) := by
  have he : ContDiff ℝ ∞ fun p : ℝ × ℂ => (Circle.exp p.1 : ℂ) := by
    simp only [Circle.coe_exp]
    exact ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  exact ContDiffAt.comp (g := overDisc) p
    (contDiffAt_overDisc (q := ((Circle.exp p.1 : ℂ), c + dotDisc ε ρ p.2))
      (norm_dot_lt hε hρ hc _))
    (he.prodMk (contDiff_const.add ((contDiff_dotDisc ε ρ).comp contDiff_snd))).contDiffAt

/-- The tube is injective up to the period. -/
theorem eq_of_dotPoint_eq (hε : 0 < ε) (hρ : ε < ρ) (hc : ‖c‖ + ρ < 1) {p q : ℝ × ℂ}
    (e : dotPoint c ε ρ p = dotPoint c ε ρ q) :
    p.2 = q.2 ∧ ∃ n : ℤ, p.1 - q.1 = n * (2 * Real.pi) := by
  have h := overDisc_injOn (q := ((Circle.exp p.1 : ℂ), c + dotDisc ε ρ p.2))
    (norm_dot_lt hε hρ hc _) e
  simp only [Prod.mk.injEq, add_right_inj] at h
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.ext h.1)
  exact ⟨injective_dotDisc hε hρ h.2, n, by linarith⟩

/-- The differential of the tube is injective. -/
theorem injective_fderiv_dotPoint (hε : 0 < ε) (hρ : ε < ρ) (hc : ‖c‖ + ρ < 1) (p : ℝ × ℂ) :
    Injective (fderiv ℝ (dotPoint c ε ρ) p) := by
  have hF := ((contDiff_dotPoint hε hρ hc).differentiable (by simp) p).hasFDerivAt
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hb : v.2 = 0 := by
    have h1 := (DottedCircle.contDiff_secondCoord.differentiable (by simp)
      (dotPoint c ε ρ p)).hasFDerivAt.comp p hF
    have h2 := (((contDiff_dotDisc ε ρ).differentiable (by simp) p.2).hasFDerivAt.comp p
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ))).const_add c
    have he : secondCoord ∘ dotPoint c ε ρ = fun q : ℝ × ℂ => c + dotDisc ε ρ q.2 :=
      funext (secondCoord_dotPoint c ε ρ)
    rw [he] at h1
    have h3 := DFunLike.congr_fun (h1.unique h2) v
    simp only [ContinuousLinearMap.comp_apply, hv, map_zero] at h3
    exact injective_fderiv_dotDisc hε hρ p.2 (h3.symm.trans (map_zero _).symm)
  obtain ⟨s, b⟩ := v
  obtain rfl : b = 0 := hb
  have hs : HasDerivAt (fun u : ℝ => ((p.1 + u * s, p.2) : ℝ × ℂ)) ((s, 0) : ℝ × ℂ) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const s).const_add p.1).prodMk
      (hasDerivAt_const (0 : ℝ) p.2)
  have h1 := hF.comp_hasDerivAt_of_eq (0 : ℝ) hs (by simp)
  rw [hv] at h1
  set k : ℝ := √(1 - ‖c + dotDisc ε ρ p.2‖ ^ 2)
  have hk : 0 < k := Real.sqrt_pos.2 (by
    nlinarith [norm_dot_lt hε hρ hc p.2, norm_nonneg (c + dotDisc ε ρ p.2)])
  have hre : ∀ u : ℝ, dotPoint c ε ρ (p.1 + u * s, p.2) 0 = k * Real.cos (p.1 + u * s) ∧
      dotPoint c ε ρ (p.1 + u * s, p.2) 1 = k * Real.sin (p.1 + u * s) := fun u => by
    simp only [dotPoint, overDisc, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    exact ⟨rfl, rfl⟩
  have harg : HasDerivAt (fun u : ℝ => p.1 + u * s) s 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const s).const_add p.1
  have hproj : ∀ i : Fin 4, HasDerivAt (fun u : ℝ => dotPoint c ε ρ (p.1 + u * s, p.2) i) 0 0 :=
    fun i => by
      simpa [Function.comp_def] using
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have hcos := ((hproj 0).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u =>
    (hre u).1.symm)).unique (((Real.hasDerivAt_cos _).comp (0 : ℝ) harg).const_mul k)
  have hsin := ((hproj 1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u =>
    (hre u).2.symm)).unique (((Real.hasDerivAt_sin _).comp (0 : ℝ) harg).const_mul k)
  simp only [zero_mul, add_zero] at hcos hsin
  have hsc := Real.sin_sq_add_cos_sq p.1
  have : k * s = 0 := by
    linear_combination (Real.sin p.1) * hcos - (Real.cos p.1) * hsin - (k * s) * hsc
  exact Prod.ext ((mul_eq_zero.1 this).resolve_left hk.ne') rfl

/-- The solid torus of the tube is the closed neighbourhood of the circle. -/
theorem exists_dotPoint_eq (hε : 0 < ε) (hρ : ε < ρ) (hc : ‖c‖ + ρ < 1)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) (hw : ‖secondCoord x - c‖ ≤ ε) :
    ∃ t z, ‖z‖ ≤ 1 ∧ dotPoint c ε ρ (t, z) = x := by
  have hw1 : ‖secondCoord x‖ < 1 := by linarith [norm_sub_norm_le (secondCoord x) c]
  obtain ⟨ζ, -, hζ⟩ := exists_overDisc_eq hx.le
  have hζ1 : ‖ζ‖ = 1 :=
    (norm_overDisc_eq_one_iff (q := (ζ, secondCoord x)) hw1).1 (by rw [hζ, hx])
  obtain ⟨z, hz⟩ := exists_dotDisc_eq hε hρ (hw.trans_lt hρ)
  refine ⟨Complex.arg ζ, z, (norm_dotDisc_le_iff hε hρ z).1 (hz ▸ hw), ?_⟩
  have he : (Circle.exp (Complex.arg ζ) : ℂ) = ζ := by
    have := Complex.norm_mul_exp_arg_mul_I ζ
    rw [hζ1, Complex.ofReal_one, one_mul] at this
    rw [Circle.coe_exp, this]
  rw [dotPoint, hz, add_sub_cancel, he, hζ]

end Kirby

end
