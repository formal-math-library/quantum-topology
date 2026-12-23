/-
A constant form for which `ℝ^d` and `iℝ^d` are isotropic, in normal form.
-/
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Tori

/-!
# The normal form of a form with the two axes isotropic

A skew form on `ℂ^d` that vanishes on `ℝ^d` and on `iℝ^d` and is non-degenerate pairs the two
axes perfectly, so a real change of the imaginary coordinates alone carries it to the standard
form `∑ (x_k y'_k - y_k x'_k)`.

## Main definitions and results

* `FloerAnalysis.Continuation.standardForm d`: the standard form, invariant under `i`, positive on
  `(v, i v)`.
* `FloerAnalysis.Continuation.exists_normalForm`: the change of coordinates.
-/

open FloerAnalysis.TorusChart

noncomputable section

namespace FloerAnalysis.Continuation

variable {d : ℕ}

/-- The form `∑ (x_k y'_k - y_k x'_k)` on `ℂ^d`. -/
def standardForm (d : ℕ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ :=
  ∑ k, ((Complex.reCLM.comp (ContinuousLinearMap.proj k)).smulRight
      (Complex.imCLM.comp (ContinuousLinearMap.proj k)) -
    (Complex.imCLM.comp (ContinuousLinearMap.proj k)).smulRight
      (Complex.reCLM.comp (ContinuousLinearMap.proj k)))

/-- The value of the standard form. -/
theorem standardForm_apply (v w : Fin d → ℂ) :
    standardForm d v w = ∑ k, ((v k).re * (w k).im - (v k).im * (w k).re) := by
  simp [standardForm, sum_apply]

/-- The standard form is skew. -/
theorem standardForm_skew (v w : Fin d → ℂ) : standardForm d v w = -standardForm d w v := by
  rw [standardForm_apply, standardForm_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The standard form is invariant under `i`. -/
theorem standardForm_smul_I (v w : Fin d → ℂ) :
    standardForm d (Complex.I • v) (Complex.I • w) = standardForm d v w := by
  rw [standardForm_apply, standardForm_apply]
  exact Finset.sum_congr rfl fun k _ => by simp; ring

/-- The standard form is positive on `(v, i v)`. -/
theorem standardForm_pos {v : Fin d → ℂ} (hv : v ≠ 0) :
    0 < standardForm d v (Complex.I • v) := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hv
  rw [standardForm_apply]
  have he : ∀ j, (v j).re * ((Complex.I • v) j).im - (v j).im * ((Complex.I • v) j).re =
      Complex.normSq (v j) := fun j => by simp [Complex.normSq_apply]
  simp only [he]
  exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
    ⟨k, Finset.mem_univ k, Complex.normSq_pos.2 hk⟩

/-- The standard form vanishes on the vectors without imaginary part and on those without real
part. -/
theorem standardForm_eq_zero {v w : Fin d → ℂ}
    (h : coordIm d v = 0 ∧ coordIm d w = 0 ∨ coordRe d v = 0 ∧ coordRe d w = 0) :
    standardForm d v w = 0 := by
  rw [standardForm_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases h with ⟨hv, hw⟩ | ⟨hv, hw⟩
  · simp [coordIm_eq_zero_iff.1 hv k, coordIm_eq_zero_iff.1 hw k]
  · simp [coordRe_eq_zero_iff.1 hv k, coordRe_eq_zero_iff.1 hw k]

/-- **The normal form.** A non-degenerate skew form that vanishes on the real and on the imaginary
vectors is the standard one after a linear change of coordinates that preserves both. -/
theorem exists_normalForm {form : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ}
    (hskew : ∀ v w, form v w = -form w v)
    (ha : ∀ v v', coordIm d v = 0 → coordIm d v' = 0 → form v v' = 0)
    (hb : ∀ v v', coordRe d v = 0 → coordRe d v' = 0 → form v v' = 0)
    (hnd : ∀ w, w ≠ 0 → ∃ v, form v w ≠ 0) :
    ∃ P : (Fin d → ℂ) ≃L[ℝ] (Fin d → ℂ), (∀ v, coordIm d (P v) = 0 ↔ coordIm d v = 0) ∧
      (∀ v, coordRe d (P v) = 0 ↔ coordRe d v = 0) ∧
      ∀ v w, form (P v) (P w) = standardForm d v w := by
  set R : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℂ) :=
    LinearMap.pi fun k => Complex.ofRealCLM.toLinearMap ∘ₗ LinearMap.proj k with hR
  have hRapply : ∀ x k, R x k = (x k : ℂ) := fun x k => by simp [R]
  set Q : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℂ) :=
    LinearMap.pi fun k => ((Complex.I • Complex.ofRealCLM : ℝ →L[ℝ] ℂ)).toLinearMap ∘ₗ
      LinearMap.proj k with hQ
  have hQapply : ∀ y k, Q y k = Complex.I * (y k : ℂ) := fun y k => by simp [Q]
  have hRim : ∀ x, coordIm d (R x) = 0 := fun x =>
    coordIm_eq_zero_iff.2 fun k => by simp [hRapply]
  have hQre : ∀ y, coordRe d (Q y) = 0 := fun y =>
    coordRe_eq_zero_iff.2 fun k => by simp [hQapply]
  have hsplit : ∀ v, v = R (coordRe d v) + Q (coordIm d v) := fun v => funext fun k => by
    simp [hRapply, hQapply, coordRe, coordIm, mul_comm Complex.I, Complex.re_add_im]
  set M : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    LinearMap.pi fun k => (form (R (Pi.single k 1))).toLinearMap ∘ₗ Q with hM
  have hpair : ∀ x y, form (R x) (Q y) = ∑ k, x k * M y k := fun x y => by
    conv_lhs => rw [show x = ∑ k, x k • (Pi.single k (1 : ℝ) : Fin d → ℝ) by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]]
    simp [M, map_sum, sum_apply]
  have hMinj : Function.Injective M := (injective_iff_map_eq_zero M).2 fun y hy => by
    by_contra hne
    have hQy : Q y ≠ 0 := fun h => hne (funext fun k => by simpa [hQapply] using congrFun h k)
    obtain ⟨v, hv⟩ := hnd _ hQy
    refine hv ?_
    rw [hsplit v, map_add, add_apply, hb _ _ (hQre _) (hQre _), add_zero, hpair]
    simp [hy]
  set N := (LinearEquiv.ofInjectiveEndo M hMinj).symm with hN
  have hMN : ∀ y, M (N y) = y := fun y => (LinearEquiv.ofInjectiveEndo M hMinj).apply_symm_apply y
  set P₀ : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ) :=
    R ∘ₗ (coordRe d).toLinearMap + Q ∘ₗ N.toLinearMap ∘ₗ (coordIm d).toLinearMap with hP₀
  have hRre : ∀ x, coordRe d (R x) = x := fun x => funext fun k => by simp [coordRe, hRapply]
  have hQim : ∀ y, coordIm d (Q y) = y := fun y => funext fun k => by simp [coordIm, hQapply]
  have hre : ∀ v, coordRe d (P₀ v) = coordRe d v := fun v => by simp [P₀, hRre, hQre]
  have him : ∀ v, coordIm d (P₀ v) = N (coordIm d v) := fun v => by simp [P₀, hRim, hQim]
  have hinj : Function.Injective P₀ := (injective_iff_map_eq_zero P₀).2 fun v hv => by
    rw [hsplit v, ← hre v, N.map_eq_zero_iff.1 ((him v).symm.trans (by rw [hv, map_zero])), hv]
    simp
  refine ⟨(LinearEquiv.ofInjectiveEndo P₀ hinj).toContinuousLinearEquiv, fun v => ?_, fun v => ?_,
    fun v w => ?_⟩
  · show coordIm d (P₀ v) = 0 ↔ _
    rw [him, N.map_eq_zero_iff]
  · show coordRe d (P₀ v) = 0 ↔ _
    rw [hre]
  · show form (P₀ v) (P₀ w) = _
    simp only [P₀, LinearMap.add_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      LinearEquiv.coe_coe, map_add, add_apply, ha _ _ (hRim _) (hRim _),
      hb _ _ (hQre _) (hQre _), hskew (Q _) (R _), hpair, hMN, standardForm_apply,
      Finset.sum_sub_distrib, zero_add, add_zero]
    simp only [coordRe, coordIm, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Complex.reCLM_apply, Complex.imCLM_apply]
    rw [neg_add_eq_sub]
    congr 1
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _

end FloerAnalysis.Continuation
