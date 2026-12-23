/-
Complex coordinates of 4-space, fibred maps and cones.
-/
import Canon.Kirby.Dotted
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Maps of 4-space fibred over the second coordinate

In the coordinates `(z, w)` of `ℝ⁴ = ℂ²`, a map `Φ` of the unit disc gives the map
`(z, w) ↦ (√((1 - ‖Φ w‖²) / (1 - ‖w‖²)) z, Φ w)`, which keeps the ball and its sphere and carries
the flat disc over `w` onto the flat disc over `Φ w`.  The cone of a map of the sphere is the
homogeneous map of degree one that extends it.

## Main definitions and results

* `Kirby.Straightening.fibreMap`, `Kirby.Straightening.fibreMap_fibreMap`
* `Kirby.Straightening.cone`, `Kirby.Straightening.continuous_cone`
-/

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff

namespace Kirby

/-- The first complex coordinate `z = x₀ + i x₁` of a point of 4-space. -/
def firstCoord (p : EuclideanSpace ℝ (Fin 4)) : ℂ := ⟨p 0, p 1⟩

namespace Straightening

/-- The point of 4-space with coordinates `(z, w)`. -/
def join (z w : ℂ) : EuclideanSpace ℝ (Fin 4) := !₂[z.re, z.im, w.re, w.im]

/-- The first coordinate of a joined point. -/
@[simp] theorem firstCoord_join (z w : ℂ) : firstCoord (join z w) = z := by
  simp [firstCoord, join]

/-- The second coordinate of a joined point. -/
@[simp] theorem secondCoord_join (z w : ℂ) : secondCoord (join z w) = w := by
  simp [secondCoord, join]

/-- A point is given by its two coordinates. -/
@[simp] theorem join_coords (p : EuclideanSpace ℝ (Fin 4)) :
    join (firstCoord p) (secondCoord p) = p := by
  ext i
  fin_cases i <;> simp [firstCoord, secondCoord, join]

/-- Two points with the same coordinates are equal. -/
theorem ext_coords {p q : EuclideanSpace ℝ (Fin 4)} (h1 : firstCoord p = firstCoord q)
    (h2 : secondCoord p = secondCoord q) : p = q := by
  rw [← join_coords p, ← join_coords q, h1, h2]

/-- The squared length is the sum of those of the coordinates. -/
theorem norm_sq_eq (p : EuclideanSpace ℝ (Fin 4)) :
    ‖p‖ ^ 2 = ‖firstCoord p‖ ^ 2 + ‖secondCoord p‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [firstCoord, secondCoord, Real.norm_eq_abs, sq_abs]
  ring

/-- The squared length of a point given by coordinates. -/
theorem norm_sq_join (z w : ℂ) : ‖join z w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [norm_sq_eq, firstCoord_join, secondCoord_join]

/-- The first coordinate is smooth. -/
theorem contDiff_firstCoord : ContDiff ℝ ∞ firstCoord := by
  have h : firstCoord =
      fun p => Complex.ofRealCLM (p 0) + Complex.ofRealCLM (p 1) * Complex.I := by
    funext p; apply Complex.ext <;> simp [firstCoord]
  rw [h]
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_piLp_apply 2)).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_piLp_apply 2)).mul contDiff_const)

/-- The second coordinate is smooth. -/
theorem contDiff_secondCoord : ContDiff ℝ ∞ secondCoord := by
  have h : secondCoord =
      fun p => Complex.ofRealCLM (p 2) + Complex.ofRealCLM (p 3) * Complex.I := by
    funext p; apply Complex.ext <;> simp [secondCoord]
  rw [h]
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_piLp_apply 2)).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_piLp_apply 2)).mul contDiff_const)

/-- The point depends smoothly on its coordinates. -/
theorem contDiff_join : ContDiff ℝ ∞ fun q : ℂ × ℂ => join q.1 q.2 := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  exacts [Complex.reCLM.contDiff.comp contDiff_fst, Complex.imCLM.contDiff.comp contDiff_fst,
    Complex.reCLM.contDiff.comp contDiff_snd, Complex.imCLM.contDiff.comp contDiff_snd]

/-- The first coordinate is continuous. -/
theorem continuous_firstCoord : Continuous firstCoord := contDiff_firstCoord.continuous

/-- The second coordinate is continuous. -/
theorem continuous_secondCoord' : Continuous secondCoord := contDiff_secondCoord.continuous

/-- The point depends continuously on its coordinates. -/
theorem continuous_join : Continuous fun q : ℂ × ℂ => join q.1 q.2 := contDiff_join.continuous

/-- A continuity criterion for maps given by coordinates. -/
theorem continuousOn_join {X : Type*} [TopologicalSpace X] {f g : X → ℂ} {s : Set X}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => join (f x) (g x)) s :=
  continuous_join.comp_continuousOn (hf.prodMk hg)

/-! ### Fibred maps -/

/-- The factor by which a fibre of the ball over `w` is stretched. -/
def stretch (Φ : ℂ → ℂ) (w : ℂ) : ℝ :=
  if ‖w‖ < 1 then √((1 - ‖Φ w‖ ^ 2) / (1 - ‖w‖ ^ 2)) else 1

/-- The map of 4-space over the map `Φ` of the second coordinate. -/
def fibreMap (Φ : ℂ → ℂ) (p : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  join (stretch Φ (secondCoord p) • firstCoord p) (Φ (secondCoord p))

/-- A fibre map acts on the second coordinate. -/
@[simp] theorem secondCoord_fibreMap (Φ : ℂ → ℂ) (p : EuclideanSpace ℝ (Fin 4)) :
    secondCoord (fibreMap Φ p) = Φ (secondCoord p) := secondCoord_join _ _

variable {Φ Ψ : ℂ → ℂ}

/-- A point of the open disc that is fixed has stretch one. -/
theorem stretch_of_eq {w : ℂ} (h : Φ w = w) : stretch Φ w = 1 := by
  unfold stretch
  split_ifs with hw
  · rw [h, div_self, Real.sqrt_one]
    nlinarith [norm_nonneg w]
  · rfl

/-- Where `Φ` is the identity, so is the map over it. -/
theorem fibreMap_of_eq {p : EuclideanSpace ℝ (Fin 4)} (h : Φ (secondCoord p) = secondCoord p) :
    fibreMap Φ p = p := by
  simp [fibreMap, stretch_of_eq h, h]

/-- The map over `Φ` keeps the comparison of the length with one. -/
theorem norm_fibreMap_sub_one {p : EuclideanSpace ℝ (Fin 4)}
    (hw : ‖secondCoord p‖ < 1) (hΦ : ‖Φ (secondCoord p)‖ < 1) :
    ‖fibreMap Φ p‖ ^ 2 - 1 =
      (1 - ‖Φ (secondCoord p)‖ ^ 2) / (1 - ‖secondCoord p‖ ^ 2) * (‖p‖ ^ 2 - 1) := by
  have h1 : 0 < 1 - ‖secondCoord p‖ ^ 2 := by nlinarith [norm_nonneg (secondCoord p)]
  have h2 : 0 < 1 - ‖Φ (secondCoord p)‖ ^ 2 := by nlinarith [norm_nonneg (Φ (secondCoord p))]
  rw [fibreMap, norm_sq_join, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, stretch, if_pos hw,
    Real.sq_sqrt (div_pos h2 h1).le, norm_sq_eq p]
  field_simp
  ring

/-- The map over `Φ` keeps the open ball. -/
theorem norm_fibreMap_lt_one {p : EuclideanSpace ℝ (Fin 4)}
    (hΦ : ‖Φ (secondCoord p)‖ < 1) (hp : ‖p‖ < 1) : ‖fibreMap Φ p‖ < 1 := by
  have hw : ‖secondCoord p‖ < 1 := by
    nlinarith [norm_sq_eq p, norm_nonneg (secondCoord p), norm_nonneg p,
      sq_nonneg ‖firstCoord p‖]
  have h1 : 0 < 1 - ‖secondCoord p‖ ^ 2 := by nlinarith [norm_nonneg (secondCoord p)]
  have h2 : 0 < 1 - ‖Φ (secondCoord p)‖ ^ 2 := by nlinarith [norm_nonneg (Φ (secondCoord p))]
  have h := norm_fibreMap_sub_one hw hΦ
  nlinarith [mul_neg_of_pos_of_neg (div_pos h2 h1)
    (show ‖p‖ ^ 2 - 1 < 0 by nlinarith [norm_nonneg p]), norm_nonneg (fibreMap Φ p)]

/-- The map over `Φ` keeps the sphere, if `Φ` keeps the open disc and fixes its circle. -/
theorem norm_fibreMap_eq_one {p : EuclideanSpace ℝ (Fin 4)}
    (hΦ : ‖secondCoord p‖ < 1 → ‖Φ (secondCoord p)‖ < 1)
    (hΦ' : 1 ≤ ‖secondCoord p‖ → Φ (secondCoord p) = secondCoord p) (hp : ‖p‖ = 1) :
    ‖fibreMap Φ p‖ = 1 := by
  rcases lt_or_ge ‖secondCoord p‖ 1 with hw | hw
  · have h := norm_fibreMap_sub_one hw (hΦ hw)
    rw [hp, one_pow, sub_self, mul_zero, sub_eq_zero] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  · rw [fibreMap_of_eq (hΦ' hw), hp]

/-- The map over a left inverse undoes the map over `Φ`. -/
theorem fibreMap_fibreMap {p : EuclideanSpace ℝ (Fin 4)}
    (hinv : Ψ (Φ (secondCoord p)) = secondCoord p)
    (hΦ : ‖secondCoord p‖ < 1 → ‖Φ (secondCoord p)‖ < 1)
    (hΦ' : 1 ≤ ‖secondCoord p‖ → Φ (secondCoord p) = secondCoord p) :
    fibreMap Ψ (fibreMap Φ p) = p := by
  rcases lt_or_ge ‖secondCoord p‖ 1 with hw | hw
  · refine ext_coords ?_ ?_
    · have h1 : 0 < 1 - ‖secondCoord p‖ ^ 2 := by nlinarith [norm_nonneg (secondCoord p)]
      have h2 : 0 < 1 - ‖Φ (secondCoord p)‖ ^ 2 := by
        nlinarith [hΦ hw, norm_nonneg (Φ (secondCoord p))]
      simp only [fibreMap, firstCoord_join, secondCoord_join, stretch, hΦ hw, hw, if_true, hinv,
        smul_smul]
      rw [← Real.sqrt_mul (div_pos h1 h2).le, div_mul_div_cancel₀ h2.ne', div_self h1.ne',
        Real.sqrt_one, one_smul]
    · rw [secondCoord_fibreMap, secondCoord_fibreMap, hinv]
  · rw [fibreMap_of_eq (hΦ' hw), fibreMap_of_eq (by rw [← hΦ' hw, hinv]; exact (hΦ' hw).symm)]

/-- If `Φ` keeps the open disc and is the identity outside a smaller one, the stretch is
continuous where `Φ` is. -/
theorem continuousOn_stretch {s : Set ℂ} {a : ℝ} (ha : a < 1) (hs : IsOpen s)
    (hc : ContinuousOn Φ s)
    (hid : ∀ w ∈ s, a < ‖w‖ → Φ w = w) : ContinuousOn (stretch Φ) s := by
  intro w hw
  refine ContinuousAt.continuousWithinAt ?_
  have hcw := hc.continuousAt (hs.mem_nhds hw)
  rcases lt_or_ge ‖w‖ 1 with h | h
  · have hev : (fun v => √((1 - ‖Φ v‖ ^ 2) / (1 - ‖v‖ ^ 2))) =ᶠ[𝓝 w] stretch Φ := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with v hv
      exact (if_pos hv).symm
    refine (((continuousAt_const.sub (hcw.norm.pow 2)).div
      (continuousAt_const.sub (continuous_norm.continuousAt.pow 2)) ?_).sqrt).congr hev
    simp only [Pi.sub_apply, Pi.pow_apply]
    nlinarith [norm_nonneg w]
  · have hev : (fun _ => (1 : ℝ)) =ᶠ[𝓝 w] stretch Φ := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (ha.trans_le h),
        hs.mem_nhds hw] with v hv hvs
      exact (stretch_of_eq (hid v hvs hv)).symm
    exact continuousAt_const.congr hev

/-- The map over `Φ` is continuous over the set on which `Φ` is. -/
theorem continuousOn_fibreMap {s : Set ℂ} {a : ℝ} (ha : a < 1) (hs : IsOpen s)
    (hc : ContinuousOn Φ s)
    (hid : ∀ w ∈ s, a < ‖w‖ → Φ w = w) :
    ContinuousOn (fibreMap Φ) {p | secondCoord p ∈ s} :=
  continuousOn_join
    ((((continuousOn_stretch ha hs hc hid).comp continuous_secondCoord'.continuousOn
      fun _ hp => hp)).smul continuous_firstCoord.continuousOn)
    (hc.comp continuous_secondCoord'.continuousOn fun _ hp => hp)

/-- The map over a smooth `Φ` is smooth. -/
theorem contDiff_fibreMap {a : ℝ} (ha : a < 1) (hc : ContDiff ℝ ∞ Φ)
    (hball : ∀ w : ℂ, ‖w‖ < 1 → ‖Φ w‖ < 1) (hid : ∀ w : ℂ, a < ‖w‖ → Φ w = w) :
    ContDiff ℝ ∞ (fibreMap Φ) := by
  have hσ : ContDiff ℝ ∞ (stretch Φ) := contDiff_iff_contDiffAt.2 fun w => by
    rcases lt_or_ge ‖w‖ 1 with h | h
    · have hev : stretch Φ =ᶠ[𝓝 w] fun v => √((1 - ‖Φ v‖ ^ 2) / (1 - ‖v‖ ^ 2)) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with v hv
        exact if_pos hv
      have h1 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
      have h2 : 0 < 1 - ‖Φ w‖ ^ 2 := by nlinarith [norm_nonneg (Φ w), hball w h]
      exact (((contDiffAt_const.sub (hc.contDiffAt.norm_sq ℝ)).div
        (contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)) h1.ne').sqrt
          (div_pos h2 h1).ne').congr_of_eventuallyEq hev
    · have hev : stretch Φ =ᶠ[𝓝 w] fun _ => (1 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (ha.trans_le h)]
          with v hv
        exact stretch_of_eq (hid v hv)
      exact contDiffAt_const.congr_of_eventuallyEq hev
  exact contDiff_join.comp
    (((hσ.comp contDiff_secondCoord).smul contDiff_firstCoord).prodMk
      (hc.comp contDiff_secondCoord))

/-! ### Cones -/

/-- The homogeneous extension of a map of the unit sphere. -/
def cone (f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (p : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  ‖p‖ • f (‖p‖⁻¹ • p)

variable {f g : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}

/-- A nonzero point scaled to length one. -/
theorem norm_inv_smul {p : EuclideanSpace ℝ (Fin 4)} (hp : p ≠ 0) : ‖‖p‖⁻¹ • p‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hp)]

/-- The cone keeps lengths. -/
theorem norm_cone (hf : ∀ x, ‖x‖ = 1 → ‖f x‖ = 1) (p : EuclideanSpace ℝ (Fin 4)) :
    ‖cone f p‖ = ‖p‖ := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [cone]
  · rw [cone, norm_smul, hf _ (norm_inv_smul hp), norm_norm, mul_one]

/-- On positive multiples of points of the sphere the cone is the map. -/
theorem cone_smul {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) {s : ℝ} (hs : 0 ≤ s) :
    cone f (s • x) = s • f x := by
  rcases hs.eq_or_lt with rfl | hs'
  · simp [cone]
  · rw [cone, norm_smul, hx, mul_one, Real.norm_of_nonneg hs, inv_smul_smul₀ hs'.ne']

/-- On the sphere the cone is the map. -/
theorem cone_of_norm {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) : cone f x = f x := by
  simpa using cone_smul (f := f) hx zero_le_one

/-- The cone of an inverse inverts the cone. -/
theorem cone_cone (hf : ∀ x, ‖x‖ = 1 → ‖f x‖ = 1) (hgf : ∀ x, g (f x) = x)
    (p : EuclideanSpace ℝ (Fin 4)) : cone g (cone f p) = p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [cone]
  · have h1 : ‖‖p‖⁻¹ • p‖ = 1 := norm_inv_smul hp
    rw [show cone f p = ‖p‖ • f (‖p‖⁻¹ • p) from rfl, cone_smul (hf _ h1) (norm_nonneg _), hgf,
      smul_inv_smul₀ (norm_ne_zero_iff.2 hp)]

/-- The cone of a continuous map of the sphere to itself is continuous. -/
theorem continuous_cone (hc : Continuous f) (hf : ∀ x, ‖x‖ = 1 → ‖f x‖ = 1) :
    Continuous (cone f) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  rcases eq_or_ne p 0 with rfl | hp
  · rw [ContinuousAt, show cone f 0 = 0 by simp [cone], tendsto_zero_iff_norm_tendsto_zero]
    simpa [norm_cone hf] using (continuous_norm (E := EuclideanSpace ℝ (Fin 4))).tendsto 0
  · exact continuous_norm.continuousAt.smul (hc.continuousAt.comp
      ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hp)).smul continuousAt_id))

end Straightening

end Kirby

end
