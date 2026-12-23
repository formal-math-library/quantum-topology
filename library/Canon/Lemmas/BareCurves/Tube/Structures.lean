/-
The almost complex structures of the standard tube.
-/
import Canon.Lemmas.BareCurves.Tube.Basic
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.FurtherProofs.SkeinCount.EmbeddedField
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The product structures

## Main results

* `BareCurves.isSmoothFamily_productStructure`: the product structures are smooth families.
* `BareCurves.isTamed_productStructure`: they are tamed by the product forms.
* `BareCurves.isContinuousFamily_productForm`: the product forms are continuous families.
-/

open Filter Manifold Set SkeinCount TopologicalSpace
open scoped ComplexConjugate ContDiff Topology

noncomputable section

namespace BareCurves

theorem stretch_apply (l : ℝ) (w : ℂ) : stretch l w = ⟨-(l⁻¹ * w.im), l * w.re⟩ := by
  apply Complex.ext <;> simp [stretch, mul_comm]

/-- The stretched complex structures of the plane. -/
theorem stretch_stretch {l : ℝ} (hl : l ≠ 0) (w : ℂ) : stretch l (stretch l w) = -w := by
  apply Complex.ext <;> simp [stretch_apply, hl]

/-- The quadratic form of a stretched complex structure. -/
theorem im_conj_mul_stretch (l : ℝ) (w : ℂ) :
    (conj w * stretch l w).im = l * w.re ^ 2 + l⁻¹ * w.im ^ 2 := by
  simp [stretch_apply, Complex.mul_im]
  ring

variable {U : Opens (Fin 3 → ℂ)}

theorem productStructure_apply (l : ℝ) (ρ : ℝ → ℝ) (z : U) (v : Fin 3 → ℂ) :
    (productStructure l ρ z v : Fin 3 → ℂ) = ![z.1 0 * stretch l ((z.1 0)⁻¹ * v 0),
      stretch (ρ ‖z.1 0‖) (v 1), stretch (ρ ‖z.1 0‖) (v 2)] := by
  refine funext fun j => ?_
  fin_cases j <;> rfl

private theorem im_conj_mul_div (z v w : ℂ) :
    (conj v * w).im / ‖z‖ ^ 2 = (conj (z⁻¹ * v) * (z⁻¹ * w)).im := by
  have h : conj (z⁻¹ * v) * (z⁻¹ * w) = ((‖z‖ ^ 2)⁻¹ : ℝ) * (conj v * w) := by
    rw [map_mul, mul_mul_mul_comm, Complex.conj_mul', norm_inv]
    push_cast
    rw [inv_pow]
  rw [h, Complex.im_ofReal_mul, div_eq_inv_mul]

/-- The quadratic form of a product structure and a product form. -/
theorem IsProductForm.apply_productStructure {c c' : ℝ} {σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) U}
    (hσ : IsProductForm c c' σ) (l : ℝ) (ρ : ℝ → ℝ) {z : U} (hz : z.1 0 ≠ 0) (v : Fin 3 → ℂ) :
    σ.toFun z ![v, productStructure l ρ z v] =
      c * (l * ((z.1 0)⁻¹ * v 0).re ^ 2 + l⁻¹ * ((z.1 0)⁻¹ * v 0).im ^ 2) +
        c' * (ρ ‖z.1 0‖ * (v 1).re ^ 2 + (ρ ‖z.1 0‖)⁻¹ * (v 1).im ^ 2 +
          (ρ ‖z.1 0‖ * (v 2).re ^ 2 + (ρ ‖z.1 0‖)⁻¹ * (v 2).im ^ 2)) := by
  have h := congrFun (productStructure_apply l ρ z v)
  refine (hσ.2.2 z v _).trans ?_
  rw [h 0, h 1, h 2, ← im_conj_mul_stretch, ← im_conj_mul_stretch, ← im_conj_mul_stretch,
    im_conj_mul_div]
  simp [hz]

/-- The product structures preserve the product forms. -/
theorem IsProductForm.apply_productStructure_productStructure {c c' l : ℝ} {ρ : ℝ → ℝ} (hl : l ≠ 0)
    (hρ : ∀ x, ρ x ≠ 0) {σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) U} (hσ : IsProductForm c c' σ) {z : U}
    (hz : z.1 0 ≠ 0) (v w : Fin 3 → ℂ) :
    σ.toFun z ![productStructure l ρ z v, productStructure l ρ z w] = σ.toFun z ![v, w] := by
  have h := fun v => congrFun (productStructure_apply l ρ z v)
  have h1 {m : ℝ} (hm : m ≠ 0) (a b : ℂ) :
      (conj (stretch m a) * stretch m b).im = (conj a * b).im := by
    simp only [stretch_apply, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    field_simp
    ring
  refine (hσ.2.2 z _ _).trans (Eq.trans ?_ (hσ.2.2 z v w).symm)
  rw [h v 0, h v 1, h v 2, h w 0, h w 1, h w 2, im_conj_mul_div, im_conj_mul_div]
  simp [hz, h1 hl, h1 (hρ _)]

variable (hU : ∀ z ∈ U, z 0 ≠ 0)

include hU

/-- **The product structures are tamed** by the product forms. -/
theorem isTamed_productStructure {c c' l : ℝ} {ρ : ℝ → ℝ} (hl : 0 < l) (hρ : ∀ x, 0 < ρ x)
    {σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) U} (hσ : IsProductForm c c' σ)
    (hJ : IsAlmostComplexStructure (productStructure l ρ : EndoField (Fin 3 → ℂ) U)) :
    σ.IsTamed (productStructure l ρ) := by
  refine ⟨hJ, fun z v hv => ?_⟩
  have h1 (m : ℝ) (hm : 0 < m) (w : ℂ) : 0 ≤ m * w.re ^ 2 + m⁻¹ * w.im ^ 2 := by positivity
  have h2 (m : ℝ) (hm : 0 < m) (w : ℂ) (h : m * w.re ^ 2 + m⁻¹ * w.im ^ 2 ≤ 0) : w = 0 := by
    have h3 : 0 ≤ m * w.re ^ 2 := by positivity
    have h4 : 0 ≤ m⁻¹ * w.im ^ 2 := by positivity
    apply Complex.ext
    · simpa [hm.ne'] using (show m * w.re ^ 2 = 0 by linarith)
    · simpa [hm.ne'] using (show m⁻¹ * w.im ^ 2 = 0 by linarith)
  rw [hσ.apply_productStructure l ρ (hU z z.2) v]
  by_contra h
  have h3 := mul_nonneg hσ.1.le (h1 l hl ((z.1 0)⁻¹ * v 0))
  have h4 := mul_nonneg hσ.2.1.le (h1 _ (hρ ‖z.1 0‖) (v 1))
  have h5 := mul_nonneg hσ.2.1.le (h1 _ (hρ ‖z.1 0‖) (v 2))
  rw [mul_add c'] at h
  refine hv (funext fun j => ?_)
  fin_cases j
  · exact (mul_eq_zero.1 (h2 l hl ((z.1 0)⁻¹ * v 0)
      (nonpos_of_mul_nonpos_right (by linarith) hσ.1))).resolve_left (inv_ne_zero (hU z z.2))
  · exact h2 _ (hρ ‖z.1 0‖) (v 1) (nonpos_of_mul_nonpos_right (by linarith) hσ.2.1)
  · exact h2 _ (hρ ‖z.1 0‖) (v 2) (nonpos_of_mul_nonpos_right (by linarith) hσ.2.1)

/-- **The product forms are continuous families.** -/
theorem isContinuousFamily_productForm {c c' l : ℝ → ℝ} (hc : Continuous c) (hc' : Continuous c')
    (hl0 : ∀ t, 0 < l t) {ρ : ℝ → ℝ → ℝ} (hρ0 : ∀ t x, 0 < ρ t x)
    {σ : ℝ → SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) U} (hσ : ∀ t, IsProductForm (c t) (c' t) (σ t)) :
    IsContinuousFamily σ fun t => productStructure (l t) (ρ t) := by
  intro t K _ ε hε
  have h1 (b : ℝ → ℝ) (hb : Continuous b) (hb0 : 0 < b t) : ∀ᶠ s in 𝓝 t, |b s - b t| ≤ ε * b t := by
    filter_upwards [hb.continuousAt.eventually (Metric.closedBall_mem_nhds (b t) (mul_pos hε hb0))]
      with s hs using hs
  filter_upwards [h1 c hc (hσ t).1, h1 c' hc' (hσ t).2.1] with s hs hs' z _ v w
  have h2 (m : ℝ) (hm : 0 < m) (a b : ℂ) : |(conj a * b).im| ≤
      m * a.re ^ 2 + m⁻¹ * a.im ^ 2 + (m * b.re ^ 2 + m⁻¹ * b.im ^ 2) := by
    have h3 (x y : ℝ) : 0 ≤ m * x ^ 2 + m⁻¹ * y ^ 2 - 2 * (x * y) := by
      have h4 : m * x ^ 2 + m⁻¹ * y ^ 2 - 2 * (x * y) = m * (x - m⁻¹ * y) ^ 2 := by
        field_simp
        ring
      rw [h4]
      positivity
    have h5 : (conj a * b).im = a.re * b.im - a.im * b.re := by
      simp [Complex.mul_im]
      ring
    rw [h5, abs_le]
    constructor <;> nlinarith [h3 a.re b.im, h3 a.re (-b.im), h3 b.re a.im, h3 b.re (-a.im)]
  have h6 (b b' x y : ℝ) (hb : |b' - b| ≤ ε * b) (hxy : |x| ≤ y) :
      |b' * x - b * x| ≤ ε * (b * y) := by
    rw [← sub_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul hb hxy (abs_nonneg _) ((abs_nonneg _).trans hb)
  have hz := hU z z.2
  rw [(hσ t).apply_productStructure _ _ hz v, (hσ t).apply_productStructure _ _ hz w,
    (hσ t).2.2 z v w, (hσ s).2.2 z v w, im_conj_mul_div]
  have h7 := h6 (c t) (c s) _ _ hs (h2 (l t) (hl0 t) ((z.1 0)⁻¹ * v 0) ((z.1 0)⁻¹ * w 0))
  have h8 := h6 (c' t) (c' s) _ _ hs' (h2 _ (hρ0 t ‖z.1 0‖) (v 1) (w 1))
  have h9 := h6 (c' t) (c' s) _ _ hs' (h2 _ (hρ0 t ‖z.1 0‖) (v 2) (w 2))
  rw [abs_le] at h7 h8 h9 ⊢
  constructor <;> linarith

omit hU in
private theorem contDiffOn_stretch {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {s : Set V}
    {m : V → ℝ} {w : V → ℂ} (hm : ContDiffOn ℝ ∞ m s) (hm0 : ∀ q ∈ s, m q ≠ 0)
    (hw : ContDiffOn ℝ ∞ w s) : ContDiffOn ℝ ∞ (fun q => stretch (m q) (w q)) s := by
  have h (q : V) : stretch (m q) (w q) =
      (m q * (w q).re) • Complex.I - ((m q)⁻¹ * (w q).im) • (1 : ℂ) := by
    apply Complex.ext <;> simp [stretch_apply]
  simp only [h]
  exact ((hm.mul (Complex.reCLM.contDiff.comp_contDiffOn hw)).smul contDiffOn_const).sub
    (((hm.inv hm0).mul (Complex.imCLM.contDiff.comp_contDiffOn hw)).smul contDiffOn_const)

omit hU in
/-- The product structures as functions on the vector space. -/
private theorem exists_contDiffOn {l : ℝ → ℝ} (hl : ContDiff ℝ ∞ l) (hl0 : ∀ t, 0 < l t)
    {ρ : ℝ → ℝ → ℝ} (hρ : ContDiff ℝ ∞ fun q : ℝ × ℝ => ρ q.1 q.2) (hρ0 : ∀ t x, 0 < ρ t x) :
    ∃ B : ℝ × (Fin 3 → ℂ) → (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ, ContDiffOn ℝ ∞ B {q | q.2 0 ≠ 0} ∧
      ∀ t (z : U) v, B (t, z) v = productStructure (l t) (ρ t) z v := by
  let s : Set (ℝ × (Fin 3 → ℂ)) := {q | q.2 0 ≠ 0}
  let B (q : ℝ × (Fin 3 → ℂ)) : (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ := ContinuousLinearMap.pi fun j =>
    if j = 0 then q.2 0 • (stretch (l q.1)).comp ((q.2 0)⁻¹ • .proj 0)
      else (stretch (ρ q.1 ‖q.2 0‖)).comp (.proj j)
  have hBv (q : ℝ × (Fin 3 → ℂ)) (v : Fin 3 → ℂ) :
      B q v = ![q.2 0 * stretch (l q.1) ((q.2 0)⁻¹ * v 0),
        stretch (ρ q.1 ‖q.2 0‖) (v 1), stretch (ρ q.1 ‖q.2 0‖) (v 2)] := by
    refine funext fun j => ?_
    fin_cases j <;> rfl
  have h0 : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 3 → ℂ) => q.2 0) s :=
    ((contDiff_apply ℝ ℂ (0 : Fin 3)).comp contDiff_snd).contDiffOn
  have hρs : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 3 → ℂ) => ρ q.1 ‖q.2 0‖) s :=
    hρ.comp_contDiffOn (contDiffOn_fst.prodMk (h0.norm ℝ fun q hq => hq))
  have h1 (v : Fin 3 → ℂ) : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 3 → ℂ) =>
      q.2 0 * stretch (l q.1) ((q.2 0)⁻¹ * v 0)) s :=
    h0.mul (contDiffOn_stretch (hl.comp_contDiffOn contDiffOn_fst) (fun q _ => (hl0 _).ne')
      ((h0.inv fun q hq => hq).mul contDiffOn_const))
  have h2 (w : ℂ) : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 3 → ℂ) => stretch (ρ q.1 ‖q.2 0‖) w) s :=
    contDiffOn_stretch hρs (fun q _ => (hρ0 _ _).ne') contDiffOn_const
  refine ⟨B, contDiffOn_clm_apply.2 fun v => ?_, fun t z v => ?_⟩
  · simp only [hBv]
    refine contDiffOn_pi.2 fun j => ?_
    fin_cases j
    exacts [h1 v, h2 (v 1), h2 (v 2)]
  · exact (hBv _ _).trans (productStructure_apply _ _ _ _).symm

/-- **The product structures are smooth families.** -/
theorem isSmoothFamily_productStructure {l : ℝ → ℝ} (hl : ContDiff ℝ ∞ l) (hl0 : ∀ t, 0 < l t)
    {ρ : ℝ → ℝ → ℝ} (hρ : ContDiff ℝ ∞ fun q : ℝ × ℝ => ρ q.1 q.2) (hρ0 : ∀ t x, 0 < ρ t x)
    (t : ℝ) : IsSmoothFamily (fun t => productStructure (U := U) (l t) (ρ t)) t := by
  obtain ⟨B, hB, hB'⟩ := exists_contDiffOn (U := U) hl hl0 hρ hρ0
  have hs : IsOpen {q : ℝ × (Fin 3 → ℂ) | q.2 0 ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℂ))
      (𝓘(ℝ, Fin 3 → ℂ).prod 𝓘(ℝ, (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ)) ∞ fun q : ℝ × U =>
        Bundle.TotalSpace.mk' (E := fun x : U => TangentSpace 𝓘(ℝ, Fin 3 → ℂ) x →L[ℝ]
          TangentSpace 𝓘(ℝ, Fin 3 → ℂ) x) ((Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ) q.2
            (productStructure (l q.1) (ρ q.1) q.2) := by
    refine contMDiff_endomorphismField_family (e := fun _ : ℝ => (Subtype.val : U → Fin 3 → ℂ))
      (J := fun t => productStructure (l t) (ρ t)) (A := fun t z => B (t, z))
      (contMDiff_subtype_val.comp contMDiff_snd) (fun _ z => ?_) (fun q => ?_) fun t z v => ?_
    · rw [mfderiv_opens_subtype_val]
      exact Function.injective_id
    · exact (hB.contDiffAt (hs.mem_nhds (hU q.2 q.2.2))).contMDiffAt.comp q
        (contMDiff_fst.prodMk_space (contMDiff_subtype_val.comp contMDiff_snd) q)
    · rw [mfderiv_opens_subtype_val]
      exact (hB' t z v).symm
  refine ⟨univ, univ_mem, fun t _ => ⟨fun z => ?_, ?_⟩, h1.contMDiffOn⟩
  · have h2 := productStructure_apply (l t) (ρ t) z
    refine ContinuousLinearMap.ext fun v => funext fun j => (congrFun (h2 _) j).trans ?_
    have h3 := congrFun (h2 v)
    have hz := hU z z.2
    fin_cases j
    · refine (congrArg (fun w => z.1 0 * stretch (l t) ((z.1 0)⁻¹ * w)) (h3 0)).trans ?_
      change z.1 0 * stretch (l t) ((z.1 0)⁻¹ * (z.1 0 * stretch (l t) ((z.1 0)⁻¹ * v 0))) = -v 0
      rw [inv_mul_cancel_left₀ hz, stretch_stretch (hl0 t).ne', mul_neg, mul_inv_cancel_left₀ hz]
    · exact (congrArg (stretch _) (h3 1)).trans (stretch_stretch (hρ0 t _).ne' _)
    · exact (congrArg (stretch _) (h3 2)).trans (stretch_stretch (hρ0 t _).ne' _)
  · exact h1.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)

end BareCurves
