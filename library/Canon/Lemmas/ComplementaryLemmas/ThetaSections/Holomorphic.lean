/-
The holomorphic sections of the theta line bundle of a circle in genus one.
-/
import Canon.AlgebraicTopology.TQFT.ChernSimons.Torus.Holomorphic
import Canon.Lemmas.ComplementaryLemmas.ThetaSections.Factor
import Mathlib.Analysis.Complex.Conformal

/-!
# Holomorphic theta functions of the circle group in genus one

For the circle group on a surface of genus one, with the twisting that corresponds to the form
`k x y`, a complex structure on the space of periods is the same as a point `σ` of the upper
half-plane. The holomorphic sections of the theta line bundle are, up to a fixed factor, the theta
functions of level `k` for the point `σ`. So they form a space of dimension `k`.

## Main results

* `ComplementaryLemmas.ChernSimons.quarterTurn`: the simplest complex structure.
* `ComplementaryLemmas.ChernSimons.holomorphicSections_eq_map`: the holomorphic sections are those of theta
  functions of level `k`.
* `ComplementaryLemmas.ChernSimons.finrank_holomorphicSections`: they form a space of dimension `k`.
-/

noncomputable section

open Complex Set ChernSimons TwistedSkyscraper
open scoped Real

namespace ComplementaryLemmas.ChernSimons

variable {L : Submodule ℤ ℝ} {τ : Twisting L} {k : ℕ} {σ : ℂ}

/-- The symplectic form on the periods of a circle bundle in genus one. -/
theorem periodForm_apply (hτ : τ.form 1 1 = k) (v w : Fin 1 × Fin 2 → ℝ) :
    periodForm τ v w = k * (v (0, 0) * w (0, 1) - v (0, 1) * w (0, 0)) := by
  rw [periodForm, Fin.sum_univ_one, form_apply hτ, form_apply hτ]
  ring

/-- The simplest complex structure on the periods: the quarter turn `(a, b) ↦ (-b, a)`. -/
def quarterTurn (hτ : τ.form 1 1 = k) (hk : 0 < k) : PositiveComplexStructure τ 1 where
  toEnd :=
    { toFun v i := if i.2 = 0 then -v (0, 1) else v (0, 0)
      map_add' v w := by
        ext i
        simp only [Pi.add_apply]
        split_ifs <;> ring
      map_smul' c v := by
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  mul_self := LinearMap.ext fun v => periods_ext (by simp) (by simp)
  form_map v w := by
    rw [periodForm_apply hτ, periodForm_apply hτ]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, if_true, one_ne_zero, if_false]
    ring
  form_pos v hv := by
    rw [periodForm_apply hτ]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, if_true, one_ne_zero, if_false]
    have h : v (0, 0) ≠ 0 ∨ v (0, 1) ≠ 0 := by
      by_contra! h
      exact hv (periods_ext h.1 h.2)
    have hk' : (0 : ℝ) < k := mod_cast hk
    refine mul_pos hk' ?_
    rcases h with h | h <;> nlinarith [mul_self_pos.2 h, mul_self_nonneg (v (0, 0)),
      mul_self_nonneg (v (0, 1))]

/-- The periods of the standard flat connection with periods `1` and `0`. -/
def firstPeriod : Fin 1 × Fin 2 → ℝ := Pi.single (0, 0) 1

/-- The first of these periods is `1`. -/
theorem firstPeriod_zero : firstPeriod (0, 0) = 1 := by simp [firstPeriod]

/-- The second of these periods is `0`. -/
theorem firstPeriod_one : firstPeriod (0, 1) = 0 := by simp [firstPeriod]

/-- The point of the upper half-plane that belongs to a complex structure on the periods. -/
def modulus (J : PositiveComplexStructure τ 1) : ℂ :=
  (I - J.toEnd firstPeriod (0, 0)) / J.toEnd firstPeriod (0, 1)

/-- The second period of the image of the first standard connection is positive. -/
theorem toEnd_firstPeriod_pos (hτ : τ.form 1 1 = k) (J : PositiveComplexStructure τ 1) :
    0 < J.toEnd firstPeriod (0, 1) := by
  have h := J.form_pos firstPeriod (fun h => one_ne_zero (α := ℝ)
    (firstPeriod_zero.symm.trans (congrFun h (0, 0))))
  rw [periodForm_apply hτ, firstPeriod_zero, firstPeriod_one, one_mul, zero_mul, sub_zero] at h
  exact (pos_iff_pos_of_mul_pos h).1 ((Nat.cast_nonneg k).lt_of_ne fun h' => by simp [← h'] at h)

/-- The point that belongs to a complex structure lies in the upper half-plane. -/
theorem modulus_im_pos (hτ : τ.form 1 1 = k) (J : PositiveComplexStructure τ 1) :
    0 < (modulus J).im := by
  rw [modulus, div_ofReal_im, sub_im, I_im, ofReal_im, sub_zero]
  exact one_div_pos.2 (toEnd_firstPeriod_pos hτ J)

/-- In the coordinate of the plane the complex structure is multiplication by `i`. -/
theorem planePoint_toEnd (hτ : τ.form 1 1 = k) (J : PositiveComplexStructure τ 1)
    (v : Fin 1 × Fin 2 → ℝ) :
    planePoint (modulus J) (J.toEnd v) = I * planePoint (modulus J) v := by
  have hr := toEnd_firstPeriod_pos hτ J
  have hv : v = (v (0, 0) - J.toEnd firstPeriod (0, 0) * (v (0, 1) / J.toEnd firstPeriod (0, 1))) •
      firstPeriod + (v (0, 1) / J.toEnd firstPeriod (0, 1)) • J.toEnd firstPeriod :=
    periods_ext (by simp [firstPeriod_zero]; ring) (by simp [firstPeriod_one, hr.ne'])
  have hJ : J.toEnd (J.toEnd firstPeriod) = -firstPeriod := LinearMap.congr_fun J.mul_self _
  have hP : planePoint (modulus J) (J.toEnd firstPeriod) = I := by
    have : (J.toEnd firstPeriod (0, 1) : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
    rw [planePoint_apply, modulus, mul_div_cancel₀ _ this]
    ring
  have hP' : planePoint (modulus J) firstPeriod = 1 := by
    simp [planePoint_apply, firstPeriod_zero, firstPeriod_one]
  rw [hv]
  simp only [map_add, map_smul, hJ, map_neg, hP, hP', real_smul, mul_add]
  linear_combination (-(((v (0, 1) / J.toEnd firstPeriod (0, 1) : ℝ) : ℂ))) * I_mul_I

/-- The derivative of the section of a function, for the connection of the theta line bundle. -/
theorem covariantDeriv_sectionMap (hτ : τ.form 1 1 = k) {θ : ℂ → ℂ} {v : Fin 1 × Fin 2 → ℝ}
    (hθ : DifferentiableAt ℝ θ (planePoint σ v)) (w : Fin 1 × Fin 2 → ℝ) :
    covariantDeriv τ (sectionMap k σ θ) v w = sectionFactor k σ v *
      (fderiv ℝ θ (planePoint σ v) (planePoint σ w) +
        2 * π * I * k * v (0, 1) * planePoint σ w * θ (planePoint σ v)) := by
  obtain ⟨f', hf, hf'⟩ := hasFDerivAt_sectionFactor (k := k) (σ := σ) v
  have h := hf.mul (hθ.hasFDerivAt.comp v (planePoint σ).hasFDerivAt)
  rw [covariantDeriv, show sectionMap k σ θ = fun v => sectionFactor k σ v * θ (planePoint σ v) from
    rfl, HasFDerivAt.fderiv (f := fun v => sectionFactor k σ v * θ (planePoint σ v)) h,
    periodForm_apply hτ]
  simp [hf', planePoint_apply]
  ring

/-- The point of the plane determines the periods. -/
theorem planePeriods_planePoint (hσ : 0 < σ.im) (v : Fin 1 × Fin 2 → ℝ) :
    planePeriods σ (planePoint σ v) = v := by
  refine periods_ext ?_ ?_ <;> simp [planePeriods, planePoint_apply, hσ.ne']

/-- The periods depend smoothly on the point of the plane. -/
theorem differentiable_planePeriods : Differentiable ℝ (planePeriods σ) := by
  refine differentiable_pi.2 fun i => ?_
  have h : Differentiable ℝ fun z : ℂ => z.im / σ.im := by
    simp only [div_eq_mul_inv]
    exact imCLM.differentiable.mul_const _
  unfold planePeriods
  split_ifs
  exacts [reCLM.differentiable.sub (h.mul_const _), h]

/-- Every function of the periods is the section of a function on the plane. -/
theorem exists_sectionMap_eq (hσ : 0 < σ.im) {f : (Fin 1 × Fin 2 → ℝ) → ℂ}
    (hf : Differentiable ℝ f) : ∃ θ, Differentiable ℝ θ ∧ sectionMap k σ θ = f := by
  refine ⟨fun z => (sectionFactor k σ (planePeriods σ z))⁻¹ * f (planePeriods σ z), ?_, ?_⟩
  · refine Differentiable.mul (Differentiable.inv (fun z => ?_) fun z => sectionFactor_ne_zero _)
      (hf.comp differentiable_planePeriods)
    obtain ⟨_, h, -⟩ := hasFDerivAt_sectionFactor (k := k) (σ := σ) (planePeriods σ z)
    exact h.differentiableAt.comp z (differentiable_planePeriods z)
  · ext v
    show sectionFactor k σ v * ((sectionFactor k σ (planePeriods σ (planePoint σ v)))⁻¹ *
      f (planePeriods σ (planePoint σ v))) = f v
    rw [planePeriods_planePoint hσ, mul_inv_cancel_left₀ (sectionFactor_ne_zero _)]

/-- The section determines the function on the plane. -/
theorem injective_sectionMap (hσ : 0 < σ.im) : Function.Injective (sectionMap k σ) := by
  intro θ θ' h
  ext z
  have h1 := congrFun h (planePeriods σ z)
  have h2 : sectionFactor k σ (planePeriods σ z) * θ (planePoint σ (planePeriods σ z)) =
    sectionFactor k σ (planePeriods σ z) * θ' (planePoint σ (planePeriods σ z)) := h1
  rw [planePoint_planePeriods hσ] at h2
  exact mul_left_cancel₀ (sectionFactor_ne_zero _) h2

/-- A section is holomorphic exactly when the function on the plane is. -/
theorem differentiable_iff_covariantDeriv (hτ : τ.form 1 1 = k) (J : PositiveComplexStructure τ 1)
    {θ : ℂ → ℂ} (hθ : Differentiable ℝ θ) : Differentiable ℂ θ ↔ ∀ v w,
      covariantDeriv τ (sectionMap k (modulus J) θ) v (J.toEnd w) =
        I * covariantDeriv τ (sectionMap k (modulus J) θ) v w := by
  have key : ∀ v w, covariantDeriv τ (sectionMap k (modulus J) θ) v (J.toEnd w) =
        I * covariantDeriv τ (sectionMap k (modulus J) θ) v w ↔
      fderiv ℝ θ (planePoint (modulus J) v) (I * planePoint (modulus J) w) =
        I * fderiv ℝ θ (planePoint (modulus J) v) (planePoint (modulus J) w) := fun v w => by
    rw [covariantDeriv_sectionMap hτ (hθ _), covariantDeriv_sectionMap hτ (hθ _),
      planePoint_toEnd hτ, mul_left_comm I, mul_right_inj' (sectionFactor_ne_zero _)]
    constructor <;> intro h <;> linear_combination h
  simp only [key]
  constructor
  · intro h v w
    rw [(h _).fderiv_restrictScalars ℝ]
    exact map_smul (fderiv ℂ θ _) I _
  · intro h z
    refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨hθ z, ?_⟩
    have := h (planePeriods (modulus J) z) (planePeriods (modulus J) 1)
    rwa [planePoint_planePeriods (modulus_im_pos hτ J), planePoint_planePeriods
      (modulus_im_pos hτ J), mul_one] at this

variable [DiscreteTopology L] [IsZLattice ℝ L]

/-- **The holomorphic sections are those of theta functions of level `k`.** -/
theorem holomorphicSections_eq_map (hL : ∀ x, x ∈ L ↔ ∃ n : ℤ, x = n) (hτ : τ.form 1 1 = k)
    (J : PositiveComplexStructure τ 1) :
    holomorphicSections J = (thetaFunctions k (modulus J)).map (sectionMap k (modulus J)) := by
  have hσ := modulus_im_pos hτ J
  ext f
  constructor
  · rintro ⟨hl, hf, hJ⟩
    obtain ⟨θ, hd, rfl⟩ := exists_sectionMap_eq (k := k) hσ hf
    refine ⟨θ, ⟨(differentiable_iff_covariantDeriv hτ J hd).2 hJ, fun z => ?_, fun z => ?_⟩, rfl⟩
    · have h := (sectionMap_add_iff hτ θ (fun i => if i.2 = 0 then 1 else 0)
        (planePeriods (modulus J) z)).1 (hl _ (fun i => (hL _).2 (by
          split_ifs
          exacts [⟨1, by simp⟩, ⟨0, by simp⟩])) _)
      rw [planePoint_planePeriods hσ] at h
      simpa using h
    · have h := (sectionMap_add_iff hτ θ (fun i => if i.2 = 0 then 0 else 1)
        (planePeriods (modulus J) z)).1 (hl _ (fun i => (hL _).2 (by
          split_ifs
          exacts [⟨0, by simp⟩, ⟨1, by simp⟩])) _)
      rw [planePoint_planePeriods hσ] at h
      simpa using h
  · rintro ⟨θ, hθ, rfl⟩
    have hd : Differentiable ℝ θ := hθ.1.restrictScalars ℝ
    exact ⟨fun l hl v => sectionMap_add_of_mem hL hτ hθ hl v, differentiable_sectionMap hd,
      (differentiable_iff_covariantDeriv hτ J hd).1 hθ.1⟩

/-- **The holomorphic theta functions of level `k` form a space of dimension `k`.** -/
theorem finrank_holomorphicSections (hL : ∀ x, x ∈ L ↔ ∃ n : ℤ, x = n) (hτ : τ.form 1 1 = k)
    (hk : k ≠ 0) (J : PositiveComplexStructure τ 1) :
    Module.finrank ℂ (holomorphicSections J) = k := by
  have hσ := modulus_im_pos hτ J
  rw [holomorphicSections_eq_map hL hτ J]
  exact ((thetaFunctions k (modulus J)).equivMapOfInjective _
    (injective_sectionMap hσ)).finrank_eq.symm.trans (finrank_thetaFunctions hk hσ)

end ComplementaryLemmas.ChernSimons
