/-
The almost complex structure of a framed tube as function of the gradient.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FrameStructure
import Canon.Lemmas.EmbeddedContact.Flat.Step

/-!
# The structure of a framed tube

Near a closed orbit of the Reeb field the contact form is given by a function `H`.  The Reeb field
and the almost complex structure of an orthonormal frame depend there only on `⟪z, ∇H⟫ / 2 - H` and
`∇H`, and the linearised structure only on the derivative of `∇H`.

## Main results

* `EmbeddedContact.Flat.tubeStructure_leftMul_eq`: the structure as function of these data.
* `EmbeddedContact.Flat.fderiv_tubeStructure_leftMul`: the linearised structure.
* `EmbeddedContact.Flat.IsFramedTube.eq_of_tubeData_eq`: frames and forms with equal data are equal.
-/

open Complex Filter Topology Set Manifold3 SeibergWitten.VortexSurface
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Flat

/-- The pair of `⟪z, ∇H⟫ / 2 - H` and `∇H`, where `∇H` is the gradient in the second variable. -/
def tubeData (H : ℝ × ℂ → ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (⟪p.2, gradient (fun w => H (p.1, w)) p.2⟫ / 2 - H p, gradient (fun w => H (p.1, w)) p.2)

/-- The denominator of the Reeb field in terms of the data. -/
theorem one_add_tubeData (H : ℝ × ℂ → ℝ) (p : ℝ × ℂ) : 1 + (tubeData H p).1 =
    1 - H p + ⟪p.2, gradient (fun w => H (p.1, w)) p.2⟫ / 2 := by
  rw [tubeData]
  ring

/-- The Reeb field in terms of the data. -/
theorem reebField_eq_smul (H : ℝ × ℂ → ℝ) (p : ℝ × ℂ) :
    reebField H p = (1 + (tubeData H p).1)⁻¹ • (1, I * (tubeData H p).2) := by
  rw [one_add_tubeData, reebField]
  rfl

/-- The Reeb field, as function of the data. -/
theorem contDiffAt_reebField {d : ℝ × ℂ} (hd : 1 + d.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun d : ℝ × ℂ => (1 + d.1)⁻¹ • ((1 : ℝ), I * d.2)) d :=
  ((contDiffAt_const.add contDiffAt_fst).inv hd).smul
    (contDiffAt_const.prodMk (contDiffAt_const.mul contDiffAt_snd))

/-- The almost complex structure of a framed tube with the Reeb vector `r`. -/
def reebStructure (r : ℝ × ℂ) : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ :=
  let a := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)
  let b := r.1⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℂ).comp (.snd ℝ ℝ (ℝ × ℂ))
  let w := (ContinuousLinearMap.snd ℝ ℝ ℂ).comp (.snd ℝ ℝ (ℝ × ℂ))
  (-b).prod ((r.1 • a).prod (a.smulRight r.2 + I • (w - b.smulRight r.2)))

theorem reebStructure_apply (r : ℝ × ℂ) (a b : ℝ) (w : ℂ) : reebStructure r (a, b, w) =
    (-(b / r.1), a * r.1, a * r.2 + I * (w - b / r.1 * r.2)) := by
  simp [reebStructure, div_eq_inv_mul, mul_comm]

/-- The structure depends smoothly on the Reeb vector. -/
theorem contDiffOn_reebStructure : ContDiffOn ℝ ∞ reebStructure {r | r.1 ≠ 0} := by
  refine contDiffOn_clm_apply.2 fun x => ?_
  obtain ⟨a, b, w⟩ := x
  simp only [reebStructure_apply]
  have h1 : ContDiffOn ℝ ∞ (fun r : ℝ × ℂ => b / r.1) {r | r.1 ≠ 0} :=
    contDiffOn_const.div contDiff_fst.contDiffOn fun r hr => hr
  have h2 : ContDiffOn ℝ ∞ (fun r : ℝ × ℂ => (b / r.1 : ℂ)) {r | r.1 ≠ 0} :=
    (ofRealCLM.contDiff.comp_contDiffOn h1).congr fun r _ => (ofReal_div b r.1).symm
  have h3 : ContDiffOn ℝ ∞ (fun r : ℝ × ℂ => r.2) {r | r.1 ≠ 0} := contDiff_snd.contDiffOn
  exact h1.neg.prodMk ((contDiffOn_const.mul contDiff_fst.contDiffOn).prodMk
    ((contDiffOn_const.mul h3).add (contDiffOn_const.mul (contDiffOn_const.sub (h2.mul h3)))))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {e e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ} {v v' : M → Fin 3 → ℝ}

/-- In a framed tube the denominator of the Reeb field does not vanish. -/
theorem IsFramedTube.tubeData_ne {T ρ : ℝ} {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (h : IsFramedTube e α T ρ Ψ H) {p : ℝ × ℂ} (hp : ‖p.2‖ < ρ) : 1 + (tubeData H p).1 ≠ 0 :=
  fun h0 => (he.linearIndependent (mem_univ (Ψ p))).ne_zero 0 (by
    refine (h.frame_zero p hp).trans ?_
    rw [reebField_eq_smul, h0, inv_zero, zero_smul]
    exact map_zero _)

/-- The data of a smooth function are smooth. -/
theorem contDiff_tubeData {H : ℝ × ℂ → ℝ} (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (tubeData H) :=
  (((contDiff_snd.inner ℝ (contDiff_gradient hH)).div_const 2).sub hH).prodMk (contDiff_gradient hH)

/-- The structure of a frame in a framed tube, in terms of the Reeb field. -/
theorem tubeStructure_leftMul_eq (h : IsReebFrame o he α v) {T ρ : ℝ} {Ψ : ℝ × ℂ → M}
    {H : ℝ × ℂ → ℝ} (hΨ : IsFramedTube e α T ρ Ψ H) {p : ℝ × ℂ} (hp : ‖p.2‖ < ρ) :
    tubeStructure (leftMul he v) Ψ p =
      reebStructure ((1 + (tubeData H p).1)⁻¹ • (1, I * (tubeData H p).2)) := by
  refine ContinuousLinearMap.ext fun w => ?_
  rw [← reebField_eq_smul]
  exact (tubeStructure_leftMul h hΨ hp w.1 w.2.1 w.2.2).trans (reebStructure_apply _ _ _ _).symm

/-- The structure, as function of the data. -/
theorem contDiffAt_reebStructure {d : ℝ × ℂ} (hd : 1 + d.1 ≠ 0) : ContDiffAt ℝ ∞
    (fun d : ℝ × ℂ => reebStructure ((1 + d.1)⁻¹ • ((1 : ℝ), I * d.2))) d := by
  have h1 : ((1 + d.1)⁻¹ • ((1 : ℝ), I * d.2)).1 ≠ 0 :=
    mul_ne_zero (inv_ne_zero hd) one_ne_zero
  exact (contDiffOn_reebStructure.contDiffAt ((isOpen_ne_fun continuous_fst
    continuous_const).mem_nhds h1)).comp d (contDiffAt_reebField hd)

/-- **The linearised structure** in a framed tube. -/
theorem fderiv_tubeStructure_leftMul (h : IsReebFrame o he α v) {T ρ : ℝ} {Ψ : ℝ × ℂ → M}
    {H : ℝ × ℂ → ℝ} (hΨ : IsFramedTube e α T ρ Ψ H) {p : ℝ × ℂ} (hp : ‖p.2‖ < ρ) (q : ℝ × ℂ) :
    (fderiv ℝ (tubeStructure (leftMul he v) Ψ) p q (0, 1, 0)).2.2 =
      (fderiv ℝ (tubeData H) p q).2 := by
  have hO : {p : ℝ × ℂ | ‖p.2‖ < ρ} ∈ 𝓝 p :=
    (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds hp
  have h1 : tubeStructure (leftMul he v) Ψ =ᶠ[𝓝 p] fun p =>
      reebStructure ((1 + (tubeData H p).1)⁻¹ • (1, I * (tubeData H p).2)) := by
    filter_upwards [hO] with q hq using tubeStructure_leftMul_eq h hΨ hq
  have hd := (contDiff_tubeData hΨ.contDiff).contDiffAt (x := p)
  have h2 : DifferentiableAt ℝ (tubeStructure (leftMul he v) Ψ) p :=
    (((contDiffAt_reebStructure (hΨ.tubeData_ne he hp)).comp p hd).differentiableAt
      (by simp)).congr_of_eventuallyEq h1
  have h3 := ((h2.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ), (0 : ℂ)) p)).snd).snd
  have h4 : (fun q => (tubeStructure (leftMul he v) Ψ q (0, 1, 0)).2.2) =ᶠ[𝓝 p]
      fun q => (tubeData H q).2 := by
    filter_upwards [hO] with q hq
    have hq' := hΨ.tubeData_ne he hq
    have hq'' : ((1 + (tubeData H q).1 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hq'
    rw [tubeStructure_leftMul h hΨ hq, reebField_eq_smul]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, real_smul, ofReal_inv,
      ofReal_zero, ofReal_one, zero_mul, zero_add, zero_sub, one_div, inv_inv]
    rw [mul_inv_cancel_left₀ hq'']
    linear_combination -(tubeData H q).2 * I_mul_I
  have h5 := ((hd.differentiableAt (by simp)).hasFDerivAt.snd).congr_of_eventuallyEq h4
  have h6 := DFunLike.congr_fun (h3.unique h5) q
  simpa using h6

/-- Where the data agree, so do the frames and the forms. -/
theorem IsFramedTube.eq_of_tubeData_eq (h : IsReebFrame o he α v) (h' : IsReebFrame o he' α' v')
    {T ρ : ℝ} {Ψ : ℝ × ℂ → M} {H K : ℝ × ℂ → ℝ} (hΨ : IsFramedTube e α T ρ Ψ H)
    (hΨ' : IsFramedTube e' α' T ρ Ψ K) {p : ℝ × ℂ} (hp : ‖p.2‖ < ρ)
    (hd : tubeData K p = tubeData H p) (hK : K p = H p) :
    (∀ k, e' k (Ψ p) = e k (Ψ p)) ∧ α' (Ψ p) = α (Ψ p) ∧ v' (Ψ p) = v (Ψ p) := by
  have h1 : reebField K p = reebField H p := by rw [reebField_eq_smul, reebField_eq_smul, hd]
  refine ⟨fun k => ?_, ?_, ?_⟩
  · fin_cases k
    · exact (hΨ'.frame_zero p hp).trans ((congrArg _ h1).trans (hΨ.frame_zero p hp).symm)
    · exact (hΨ'.frame_one p hp).trans (hΨ.frame_one p hp).symm
    · exact (hΨ'.frame_two p hp).trans (hΨ.frame_two p hp).symm
  · let A :=
      (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) (Ψ p)) ℝ (0 : Fin 1)).symm
    refine A.injective (ContinuousLinearMap.coe_injective
      ((he.toBasisAt (mem_univ (Ψ p))).ext fun k => ?_))
    obtain ⟨w, hw⟩ : ∃ w, e k (Ψ p) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ p w := by
      fin_cases k
      exacts [⟨_, hΨ.frame_zero p hp⟩, ⟨_, hΨ.frame_one p hp⟩, ⟨_, hΨ.frame_two p hp⟩]
    rw [he.toBasisAt_coe, hw]
    have h2 := hΨ'.form_apply p w hp
    rw [hK, ← hΨ.form_apply p w hp] at h2
    exact h2
  · rw [hΨ'.field_eq h' hp (one_add_tubeData K p ▸ hΨ'.tubeData_ne he' hp),
      hΨ.field_eq h hp (one_add_tubeData H p ▸ hΨ.tubeData_ne he hp)]

/-- The form on the frame, in a framed tube. -/
theorem IsFramedTube.form_frame {T ρ : ℝ} {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hΨ : IsFramedTube e α T ρ Ψ H) {p : ℝ × ℂ} (hp : ‖p.2‖ < ρ) :
    (fun k => α (Ψ p) fun _ => e k (Ψ p)) = ![1, -p.2.im / 2, p.2.re / 2] := by
  funext k
  fin_cases k
  · change α (Ψ p) (fun _ => e 0 (Ψ p)) = 1
    rw [hΨ.frame_zero p hp]
    exact (hΨ.isReebVector hp rfl (one_add_tubeData H p ▸ hΨ.tubeData_ne he hp)).1
  · change α (Ψ p) (fun _ => e 1 (Ψ p)) = _
    rw [hΨ.frame_one p hp]
    refine (hΨ.form_apply p (0, 1) hp).trans ?_
    simp
  · change α (Ψ p) (fun _ => e 2 (Ψ p)) = _
    rw [hΨ.frame_two p hp]
    refine (hΨ.form_apply p (0, I) hp).trans ?_
    simp

end EmbeddedContact.Flat
